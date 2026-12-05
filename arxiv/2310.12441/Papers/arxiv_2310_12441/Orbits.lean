module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dengfa Liu, Hongbo Li, "Large-Plaintext
   Functional Bootstrapping in FHE with Small Bootstrapping Keys", arXiv:2310.12441 (v1),
   https://arxiv.org/abs/2310.12441. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Action.Pretransitive
public import Papers.arxiv_2310_12441.MonomialMatrix

import PaperLib.FieldTheory.Minpoly.Charpoly
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Faithful Action, Orbit Counting, and Transitivity on Monomial Indicator Vectors

Section 3 group-action and transitivity theory for `arXiv:2310.12441v1`: invariance, explicit
action formula, finiteness, and cardinality `2 * N * r` of `MMIV_r` under `MMPM_r`; faithfulness
and exact orbit-count formula for cyclic-block and block-diagonal representations; and the
matrix-similarity, permutation-similarity, and representation-equivalence characterizations of
transitivity of `Φ(ℤ_{2Nr})` on `MMIV_r`. All proofs hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_12441.instMulActionMmpmSubgroupMMIV`, `mmivEquiv`, `card_mmiv`: action of
  `MMPM_r` on `MMIV_r`, finiteness, and cardinality `2 * N * r`.
- `Papers.arxiv_2310_12441.instFaithfulSMulMmpmSubgroupMMIV`,
  `card_orbits_mmpmRep_of_isPermSimilar_sigmaBlockDiag`,
  `card_orbits_mmpmRep_of_eq_sigmaBlockDiag`: faithfulness and orbit-count formulas.
- `Papers.arxiv_2310_12441.charpoly_cyclicMonomialMatrix`, `isPretransitive_mmpmRep_mmiv_iff`,
  `isPretransitive_mmpmRep_mmiv_iff_isPermSimilar`,
  `isPretransitive_mmpmRep_mmiv_iff_areEquivalentReps`: transitivity criteria.

## Source correspondence

- `Large-Plaintext.tex:830-834, 1075-1231` (group-action definitions, `MMIV_r` closure, Lemma 5
  `\label{orbits}`, Theorem 1 `\label{ultimate}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_12441

open Matrix Polynomial

/-! ### 1. Action of `MMPM_r` on `MMIV_r`, Finiteness, and Cardinality -/

/-- Explicit action `(x ^ (u_i) δ_{i, φ(j)}) (x ^ k e_l) = x ^ (u_{φ(l)} + k) e_{φ(l)}` of a monic
monomial permutation matrix on a monomial indicator vector. -/
theorem mmpmMatrix_mulVec_monomial_single (N : ℕ) {r : ℕ} (u : Fin r → Fin (2 * N))
    (φ : Equiv.Perm (Fin r)) (k : ℕ) (l : Fin r) :
    (mmpmMatrix N u φ).mulVec (((negacyclicGen ℚ N) ^ k) • Pi.single l (1 : NegacyclicField N)) =
      ((negacyclicGen ℚ N) ^ ((u (φ l) : ℕ) + k)) • Pi.single (φ l) (1 : NegacyclicField N) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, mmpmMatrix_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single l (fun m _ hm ↦ by simp [hm])
    (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
  by_cases hi : i = φ l
  · subst hi; simp [pow_add]
  · simp [hi]

/-- The monic monomial indicator vector set `MMIV N r` is invariant under `mmpmSubgroup N r`. -/
theorem mmpmSubgroup_mulVec_mem_mmiv {N r : ℕ} [hN : Fact (IsPowerOfTwo N)]
    (g : mmpmSubgroup N r) {v : Fin r → NegacyclicField N} (hv : v ∈ MMIV N r) :
    g.1.val.mulVec v ∈ MMIV N r := by
  rcases (isMMPMMatrix_iff_exists_mmpmMatrix N r g.1.val).mp (mem_mmpmSubgroup_iff.mp g.2) with
    ⟨u, φ, hval⟩
  rcases mem_mmiv_iff.mp hv with ⟨k, l, rfl⟩
  rw [hval, mmpmMatrix_mulVec_monomial_single, mem_mmiv_iff]
  exact ⟨⟨((u (φ l) : ℕ) + (k : ℕ)) % (2 * N), Nat.mod_lt _ (by linarith [hN.out.pos])⟩, φ l,
    by rw [negacyclicGen_pow_mod_two_mul]⟩

/-- Canonical left group action of `mmpmSubgroup N r` on `MMIV N r` by matrix-vector product. -/
noncomputable scoped instance instMulActionMmpmSubgroupMMIV (N r : ℕ) [Fact (IsPowerOfTwo N)] :
    MulAction (mmpmSubgroup N r) (MMIV N r) where
  smul g v := ⟨g.1.val.mulVec v.1, mmpmSubgroup_mulVec_mem_mmiv g v.2⟩
  one_smul v := Subtype.ext (Matrix.one_mulVec v.1)
  mul_smul a b v := Subtype.ext (Matrix.mulVec_mulVec v.1 a.1.val b.1.val).symm

@[simp]
theorem coe_smul_mmiv {N r : ℕ} [Fact (IsPowerOfTwo N)] (g : mmpmSubgroup N r) (v : MMIV N r) :
    ((g • v : MMIV N r) : Fin r → NegacyclicField N) = g.1.val.mulVec v.1 := by rfl

/-- Explicit bijection between `Fin (2 * N) × Fin r` and `MMIV N r`. -/
noncomputable def mmivEquiv (N r : ℕ) [Fact (IsPowerOfTwo N)] : (Fin (2 * N) × Fin r) ≃ MMIV N r :=
  Equiv.ofBijective
    (fun p ↦ ⟨((negacyclicGen ℚ N) ^ (p.1 : ℕ)) • (Pi.single p.2 1 : Fin r → NegacyclicField N),
      mem_mmiv_iff.mpr ⟨p.1, p.2, rfl⟩⟩)
    ⟨fun p₁ p₂ hp ↦ by
        rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
        have hj₁ := congrFun (congrArg Subtype.val hp) j₁
        dsimp only at hj₁
        have hj : j₁ = j₂ := by_contra fun hne ↦ by
          simp only [Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, smul_eq_mul,
            mul_one, mul_zero] at hj₁
          exact negacyclicFieldGen_pow_ne_zero N (i₁ : ℕ) hj₁
        subst hj
        simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hj₁
        have hi : i₁ = i₂ := Fin.ext (by
          simpa [Nat.ModEq, Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] using
            (negacyclicFieldGen_pow_eq_iff N).mp hj₁)
        subst hi; rfl,
      fun ⟨v, hv⟩ ↦ by
        rcases mem_mmiv_iff.mp hv with ⟨i, j, hv'⟩; exact ⟨(i, j), Subtype.ext hv'.symm⟩⟩

/-- `MMIV N r` is finite. -/
instance instFiniteMMIV (N r : ℕ) [Fact (IsPowerOfTwo N)] : Finite (MMIV N r) :=
  Finite.of_equiv _ (mmivEquiv N r)

/-- Explicit cardinality `|MMIV_r| = 2 * N * r`. -/
theorem card_mmiv (N r : ℕ) [Fact (IsPowerOfTwo N)] : Nat.card (MMIV N r) = 2 * N * r := by
  rw [← Nat.card_congr (mmivEquiv N r), Nat.card_prod]; simp

/-! ### 2. Faithfulness and Orbit-Count Formula -/

/-- An element of `mmpmSubgroup N r` fixes every indicator vector in `MMIV N r` if and only if it
is the identity matrix. -/
theorem mmpmSubgroup_smul_mmiv_eq_self_iff {N r : ℕ} [hN : Fact (IsPowerOfTwo N)]
    (g : mmpmSubgroup N r) : (∀ v : MMIV N r, g • v = v) ↔ g = 1 := by
  refine ⟨fun hfix ↦ ?_, fun hg v ↦ by rw [hg, one_smul]⟩
  apply Subtype.ext; apply Units.ext; ext i j
  let ej : MMIV N r := ⟨((negacyclicGen ℚ N) ^ (0 : ℕ)) • Pi.single j (1 : NegacyclicField N),
    mem_mmiv_iff.mpr ⟨⟨0, by linarith [hN.out.pos]⟩, j, rfl⟩⟩
  simpa [ej, Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply, eq_comm] using
    congrFun (congrArg Subtype.val (hfix ej)) i

/-- The action of `mmpmSubgroup N r` on `MMIV N r` is faithful. -/
scoped instance instFaithfulSMulMmpmSubgroupMMIV (N r : ℕ) [Fact (IsPowerOfTwo N)] :
    FaithfulSMul (mmpmSubgroup N r) (MMIV N r) where
  eq_of_smul_eq_smul {g₁ g₂} h := inv_mul_eq_one.mp <|
    (mmpmSubgroup_smul_mmiv_eq_self_iff _).mp fun v ↦ by rw [mul_smul, inv_smul_eq_iff, (h v).symm]

/-- Any subgroup `H ≤ mmpmSubgroup N r` acts faithfully on `MMIV N r`. -/
theorem subgroup_smul_mmiv_eq_self_iff {N r : ℕ} [Fact (IsPowerOfTwo N)]
    {H : Subgroup (mmpmSubgroup N r)} (g : H) : (∀ v : MMIV N r, g • v = v) ↔ g = 1 :=
  ⟨fun h ↦ Subtype.ext ((mmpmSubgroup_smul_mmiv_eq_self_iff g.1).mp h),
    fun hg v ↦ by rw [hg, one_smul]⟩

/-- Faithfulness of the representation image `MonoidHom.range Φ` acting on `MMIV N r`. -/
theorem range_mmpmRep_smul_mmiv_eq_self_iff {N r q' : ℕ} [Fact (IsPowerOfTwo N)]
    (Φ : Multiplicative (ZMod q') →* mmpmSubgroup N r) (g : MonoidHom.range Φ) :
    (∀ v : MMIV N r, g • v = v) ↔ g = 1 := subgroup_smul_mmiv_eq_self_iff g

/-- Canonical element of `mmpmSubgroup N r` with underlying matrix `cyclicMonomialMatrix N u`. -/
noncomputable def cyclicBlockElem (N : ℕ) [Fact (IsPowerOfTwo N)] {r : ℕ}
    (u : Fin r → Fin (2 * N)) : mmpmSubgroup N r :=
  ⟨mmpmGL N u (cyclicPredPerm r).symm,
    mem_mmpmSubgroup_iff.mpr ((isMMPMMatrix_iff_exists_mmpmMatrix N r _).mpr
      ⟨u, (cyclicPredPerm r).symm, mmpmGL_val N u (cyclicPredPerm r).symm⟩)⟩

theorem cyclicBlockElem_def (N : ℕ) [Fact (IsPowerOfTwo N)] {r : ℕ} (u : Fin r → Fin (2 * N)) :
    cyclicBlockElem N u = ⟨mmpmGL N u (cyclicPredPerm r).symm,
      mem_mmpmSubgroup_iff.mpr ((isMMPMMatrix_iff_exists_mmpmMatrix N r _).mpr
        ⟨u, (cyclicPredPerm r).symm, mmpmGL_val N u (cyclicPredPerm r).symm⟩)⟩ := by rfl

@[simp]
theorem cyclicBlockElem_val (N : ℕ) [Fact (IsPowerOfTwo N)] {r : ℕ} (u : Fin r → Fin (2 * N)) :
    ((cyclicBlockElem N u : mmpmSubgroup N r) : GL (Fin r) (NegacyclicField N)).val =
      cyclicMonomialMatrix N u := by rw [cyclicBlockElem_def, mmpmGL_val, cyclicMonomialMatrix_def]

private lemma orderOf_mmpmSubgroup_val {N r : ℕ} [Fact (IsPowerOfTwo N)] (g : mmpmSubgroup N r) :
    orderOf g = orderOf g.1.val := by
  have hpow : ∀ m : ℕ, g ^ m = 1 ↔ g.1.val ^ m = 1 := fun m ↦
    ⟨fun h ↦ by simpa using congrArg (fun x : mmpmSubgroup N r ↦ x.1.val) h,
      fun h ↦ Subtype.ext (Units.ext (by simpa using h))⟩
  exact Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one ((hpow (orderOf g.1.val)).mpr (pow_orderOf_eq_one g.1.val)))
    (orderOf_dvd_of_pow_eq_one ((hpow (orderOf g)).mp (pow_orderOf_eq_one g)))

private lemma orderOf_cyclicMonomialMatrix_pos (N : ℕ) [Fact (IsPowerOfTwo N)] {r : ℕ}
    (u : Fin r → Fin (2 * N)) : 0 < orderOf (cyclicMonomialMatrix N u) := by
  rw [← cyclicBlockElem_val N u, ← orderOf_mmpmSubgroup_val]
  exact orderOf_pos_iff.mpr (isOfFinOrder_of_finite _)

private lemma cyclicPredPerm_iterate_ne_self' {r b : ℕ} (hb0 : 0 < b) (hblt : b < r)
    (j : Fin r) : (cyclicPredPerm r)^[b] j ≠ j := fun heq ↦ by
  have hval := (cyclicPredPerm_iterate_val b j).symm.trans (congrArg Fin.val heq)
  have hmod : j.val + b * (r - 1) ≡ j.val + 0 [MOD r] := by
    rw [Nat.ModEq, hval, add_zero, Nat.mod_eq_of_lt j.isLt]
  have hadd := (Nat.ModEq.add_left_cancel' j.val hmod).add_right b
  rw [show b * (r - 1) + b = b * r by
    calc b * (r - 1) + b = b * (r - 1 + 1) := by ring
      _ = b * r := by rw [show r - 1 + 1 = r by omega], zero_add] at hadd
  have hb_mod : b % r = 0 := by
    have : (b * r) % r = b % r := hadd; simpa [Nat.mul_mod_left] using this.symm
  rw [Nat.mod_eq_of_lt hblt] at hb_mod; omega

private lemma cyclicMonomialMatrix_pow_mulVec_ne_self {N r : ℕ} [Fact (IsPowerOfTwo N)]
    (u : Fin r → Fin (2 * N)) {d : ℕ} (hd0 : 0 < d)
    (hdlt : d < orderOf (cyclicMonomialMatrix N u))
    {v : Fin r → NegacyclicField N} (hv : v ∈ MMIV N r) :
    (cyclicMonomialMatrix N u ^ d).mulVec v ≠ v := by
  rcases mem_mmiv_iff.mp hv with ⟨i, j, rfl⟩
  have hr : 0 < r := j.pos
  intro heq
  let A := cyclicMonomialMatrix N u
  let s : NegacyclicField N := (negacyclicGen ℚ N) ^ (∑ t : Fin r, (u t : ℕ))
  have hAd : A ^ d = (s ^ (d / r)) • (A ^ (d % r)) := by
    calc A ^ d = (A ^ r) ^ (d / r) * A ^ (d % r) := by
          conv_lhs => rw [← Nat.div_add_mod d r]
          rw [pow_add, pow_mul]
      _ = ((s • (1 : Matrix (Fin r) (Fin r) (NegacyclicField N))) ^ (d / r)) * A ^ (d % r) := by
        rw [cyclicMonomialMatrix_pow_dim]
      _ = (s ^ (d / r)) • (A ^ (d % r)) := by rw [smul_pow, one_pow, smul_mul, one_mul]
  have hj := congrFun heq j
  change ((A ^ d).mulVec _) j = _ at hj
  rw [hAd, Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec, dotProduct,
    Finset.sum_eq_single j (fun m _ hm ↦ by simp [hm])
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)] at hj
  simp only [Pi.smul_apply, Pi.single_apply, ↓reduceIte, smul_eq_mul, mul_one,
    cyclicMonomialMatrix_pow, A] at hj
  by_cases hb0 : d % r = 0
  · rw [hb0] at hj
    simp only [Function.iterate_zero, id_eq, ↓reduceIte, Fin.sum_univ_zero, pow_zero,
      one_mul] at hj
    have hsa : s ^ (d / r) = 1 :=
      mul_right_cancel₀ (negacyclicFieldGen_pow_ne_zero N (i : ℕ)) (hj.trans (one_mul _).symm)
    have hdvd : orderOf (cyclicMonomialMatrix N u) ∣ d := by
      rw [orderOf_cyclicMonomialMatrix N hr u,
        show d = r * (d / r) by have := Nat.div_add_mod d r; omega]
      exact Nat.mul_dvd_mul_left r (orderOf_dvd_of_pow_eq_one hsa)
    exact absurd (Nat.le_of_dvd hd0 hdvd) (not_le.mpr hdlt)
  · simp only [cyclicPredPerm_iterate_ne_self' (Nat.pos_of_ne_zero hb0) (Nat.mod_lt d hr) j,
      ↓reduceIte, zero_mul, mul_zero] at hj
    exact negacyclicFieldGen_pow_ne_zero N (i : ℕ) hj.symm

/-- Every indicator vector in `MMIV N r` has orbit cardinality
`orderOf (cyclicMonomialMatrix N u)` under `Subgroup.zpowers (cyclicBlockElem N u)`. -/
theorem card_orbit_cyclicBlockElem {N r : ℕ} [Fact (IsPowerOfTwo N)]
    (u : Fin r → Fin (2 * N)) (v : MMIV N r) :
    Nat.card (MulAction.orbit (Subgroup.zpowers (cyclicBlockElem N u)) v) =
      orderOf (cyclicMonomialMatrix N u) := by
  let g₀ := cyclicBlockElem N u
  have hm_eq : orderOf g₀ = orderOf (cyclicMonomialMatrix N u) := by
    rw [orderOf_mmpmSubgroup_val, cyclicBlockElem_val]
  have hm_pos : 0 < orderOf (cyclicMonomialMatrix N u) := orderOf_cyclicMonomialMatrix_pos N u
  let e : Fin (orderOf (cyclicMonomialMatrix N u)) ≃ MulAction.orbit (Subgroup.zpowers g₀) v :=
    Equiv.ofBijective
      (fun t ↦ ⟨(g₀ ^ (t : ℕ)) • v, ⟨⟨g₀ ^ (t : ℕ), ⟨(t : ℕ), zpow_natCast g₀ t⟩⟩, rfl⟩⟩)
      ⟨fun t₁ t₂ ht ↦ by
          by_contra hne
          wlog hlt : t₁.val < t₂.val generalizing t₁ t₂
          · exact this t₂ t₁ ht.symm (Ne.symm hne)
              (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne (Ne.symm hne)))
          have hv_eq : (g₀ ^ (t₁ : ℕ)) • v = (g₀ ^ (t₂ : ℕ)) • v := congrArg Subtype.val ht
          rw [← show t₁.val + (t₂.val - t₁.val) = t₂.val by omega, pow_add, mul_smul] at hv_eq
          have hmat := congrArg Subtype.val ((MulAction.injective (g₀ ^ t₁.val)) hv_eq.symm)
          simp only [coe_smul_mmiv, Subgroup.coe_pow, Units.val_pow_eq_pow_val] at hmat
          rw [show g₀.1.val = cyclicMonomialMatrix N u from cyclicBlockElem_val N u] at hmat
          exact cyclicMonomialMatrix_pow_mulVec_ne_self u (by omega)
            (lt_of_le_of_lt (Nat.sub_le _ _) t₂.isLt) v.2 hmat,
        fun ⟨w, hw⟩ ↦ by
          rcases hw with ⟨⟨g, ⟨z, rfl⟩⟩, rfl⟩
          let m := orderOf (cyclicMonomialMatrix N u)
          have hm_z : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm_pos
          refine ⟨⟨(z % (m : ℤ)).toNat, by
            have := Int.emod_nonneg z hm_z.ne'; have := Int.emod_lt_of_pos z hm_z; omega⟩,
            Subtype.ext ?_⟩
          have hg_pow : g₀ ^ z = g₀ ^ (z % (m : ℤ)).toNat := by
            rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z hm_z.ne')]
            dsimp only [m]; rw [← hm_eq, zpow_mod_orderOf]
          change ((g₀ ^ (z % (m : ℤ)).toNat) • v : MMIV N r) = (g₀ ^ z) • v; rw [hg_pow]⟩
  rw [← Nat.card_congr e, Nat.card_fin]

/-- The multiplicative order of `cyclicMonomialMatrix N u` divides `2 * N * r`, and the cyclic
group generated by `cyclicBlockElem N u` partitions `MMIV N r` into
`2 * N * r / orderOf (cyclicMonomialMatrix N u)` orbits. -/
theorem orderOf_cyclicMonomialMatrix_dvd_and_card_orbits {N r : ℕ} [Fact (IsPowerOfTwo N)]
    (u : Fin r → Fin (2 * N)) :
    orderOf (cyclicMonomialMatrix N u) ∣ 2 * N * r ∧
      Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers (cyclicBlockElem N u)) (MMIV N r)) =
        2 * N * r / orderOf (cyclicMonomialMatrix N u) := by
  classical
  let H := Subgroup.zpowers (cyclicBlockElem N u)
  let m := orderOf (cyclicMonomialMatrix N u)
  have hm_pos : 0 < m := orderOf_cyclicMonomialMatrix_pos N u
  have _ : Finite (MulAction.orbitRel.Quotient H (MMIV N r)) := Quot.finite _
  cases nonempty_fintype (MulAction.orbitRel.Quotient H (MMIV N r))
  have hcard_eq : 2 * N * r = Nat.card (MulAction.orbitRel.Quotient H (MMIV N r)) * m := by
    calc 2 * N * r = Nat.card (MMIV N r) := (card_mmiv N r).symm
      _ = Nat.card (Σ ω : MulAction.orbitRel.Quotient H (MMIV N r), MulAction.orbit H ω.out) :=
        Nat.card_congr (MulAction.selfEquivSigmaOrbits H (MMIV N r))
      _ = ∑ ω : MulAction.orbitRel.Quotient H (MMIV N r), Nat.card (MulAction.orbit H ω.out) := by
        simp [Nat.card_sigma]
      _ = ∑ _ : MulAction.orbitRel.Quotient H (MMIV N r), m :=
        Finset.sum_congr rfl fun ω _ ↦ card_orbit_cyclicBlockElem u ω.out
      _ = Nat.card (MulAction.orbitRel.Quotient H (MMIV N r)) * m := by
        simp [Nat.card_eq_fintype_card]
  exact ⟨⟨Nat.card (MulAction.orbitRel.Quotient H (MMIV N r)), by linarith⟩,
    (Nat.div_eq_of_eq_mul_left hm_pos hcard_eq).symm⟩

/-- Single-block orbit-count formula on `MMIV N r`. -/
theorem card_orbits_cyclicBlockElem {N r : ℕ} [Fact (IsPowerOfTwo N)] (u : Fin r → Fin (2 * N)) :
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers (cyclicBlockElem N u)) (MMIV N r)) =
      2 * N * r / orderOf (cyclicMonomialMatrix N u) :=
  (orderOf_cyclicMonomialMatrix_dvd_and_card_orbits u).2

private noncomputable def permSigmaMMIVEquiv {N r h : ℕ} [Fact (IsPowerOfTwo N)]
    {dims : Fin h → ℕ} (hsum : ∑ k, dims k = r) (ψ : Equiv.Perm (Fin r)) :
    (Σ k : Fin h, MMIV N (dims k)) ≃ MMIV N r :=
  (Equiv.sigmaCongrRight fun k ↦ (mmivEquiv N (dims k)).symm).trans <|
    (⟨fun p ↦ (p.2.1, ⟨p.1, p.2.2⟩), fun q ↦ ⟨q.2.1, (q.1, q.2.2)⟩,
      fun ⟨_, ⟨_, _⟩⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩ :
      (Σ k : Fin h, Fin (2 * N) × Fin (dims k)) ≃ Fin (2 * N) × (Σ k : Fin h, Fin (dims k))).trans
    ((Equiv.prodCongr (Equiv.refl _) ((finSigmaFinEquiv.trans (finCongr hsum)).trans ψ)).trans
      (mmivEquiv N r))

private lemma coe_permSigmaMMIVEquiv_mmivEquiv {N r h : ℕ} [Fact (IsPowerOfTwo N)]
    {dims : Fin h → ℕ} (hsum : ∑ k, dims k = r) (ψ : Equiv.Perm (Fin r))
    (k : Fin h) (i : Fin (2 * N)) (j : Fin (dims k)) :
    ((permSigmaMMIVEquiv hsum ψ ⟨k, mmivEquiv N (dims k) (i, j)⟩ : MMIV N r) :
      Fin r → NegacyclicField N) = ((negacyclicGen ℚ N) ^ (i : ℕ)) •
        Pi.single (ψ (Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩))) (1 : NegacyclicField N) := by
  simp only [permSigmaMMIVEquiv, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
    Equiv.symm_apply_apply]; rfl

private lemma exists_nat_pow_of_mem_zpowers_finite {G : Type*} [Group G] [Finite G] {g x : G}
    (hx : x ∈ Subgroup.zpowers g) : ∃ m : ℕ, x = g ^ m := by
  rcases hx with ⟨z, rfl⟩
  have hm_z : (0 : ℤ) < (orderOf g : ℤ) :=
    Int.natCast_pos.mpr (orderOf_pos_iff.mpr (isOfFinOrder_of_finite g))
  exact ⟨(z % (orderOf g : ℤ)).toNat, by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z hm_z.ne'), zpow_mod_orderOf]⟩

/-- Orbit-count formula when `mmpmRepMatrix Φ 1` is permutation-similar to a block-diagonal
decomposition of cyclic monomial blocks. -/
theorem card_orbits_mmpmRep_of_isPermSimilar_sigmaBlockDiag {N r q' h : ℕ}
    [hN : Fact (IsPowerOfTwo N)] {dims : Fin h → ℕ}
    (hsum : ∑ k, dims k = r) (u : (k : Fin h) → Fin (dims k) → Fin (2 * N))
    (Φ : Multiplicative (ZMod q') →* mmpmSubgroup N r)
    (hPerm : IsPermSimilar (mmpmRepMatrix Φ 1)
      (Matrix.sigmaBlockDiag dims hsum (fun k ↦ cyclicMonomialMatrix N (u k)))) :
    Nat.card (MulAction.orbitRel.Quotient (MonoidHom.range Φ) (MMIV N r)) =
      ∑ k : Fin h, 2 * N * dims k / orderOf (cyclicMonomialMatrix N (u k)) := by
  classical
  rcases isPermSimilar_iff.mp hPerm with ⟨ψ, hψ⟩
  let ev := permSigmaMMIVEquiv (N := N) hsum ψ
  let g₁ : mmpmSubgroup N r := Φ (Multiplicative.ofAdd 1)
  have hg₁_one : ∀ (k : Fin h) (v : MMIV N (dims k)),
      g₁ • ev ⟨k, v⟩ = ev ⟨k, cyclicBlockElem N (u k) • v⟩ := by
    intro k v
    rcases (mmivEquiv N (dims k)).surjective v with ⟨⟨i, j⟩, rfl⟩
    let ρk := (cyclicPredPerm (dims k)).symm
    let i' : Fin (2 * N) :=
      ⟨((u k (ρk j) : ℕ) + (i : ℕ)) % (2 * N), Nat.mod_lt _ (by linarith [hN.out.pos])⟩
    have hblk : cyclicBlockElem N (u k) • mmivEquiv N (dims k) (i, j) =
        mmivEquiv N (dims k) (i', ρk j) := Subtype.ext <| by
      rw [coe_smul_mmiv, cyclicBlockElem_val, cyclicMonomialMatrix_def]
      change (mmpmMatrix N (u k) ρk).mulVec (((negacyclicGen ℚ N) ^ (i : ℕ)) • Pi.single j 1) =
        ((negacyclicGen ℚ N) ^ (i' : ℕ)) • Pi.single (ρk j) 1
      rw [mmpmMatrix_mulVec_monomial_single,
        ← negacyclicGen_pow_mod_two_mul ℚ N ((u k (ρk j) : ℕ) + (i : ℕ))]
    rw [hblk]; apply Subtype.ext
    rw [coe_smul_mmiv, coe_permSigmaMMIVEquiv_mmivEquiv, coe_permSigmaMMIVEquiv_mmivEquiv,
      show g₁.1.val = mmpmRepMatrix Φ 1 from (mmpmRepMatrix_def Φ 1).symm,
      Matrix.mulVec_smul, Matrix.mulVec_single_one]
    let eIdx : (Σ k : Fin h, Fin (dims k)) ≃ Fin r := finSigmaFinEquiv.trans (finCongr hsum)
    ext a
    rcases (eIdx.trans ψ).surjective a with ⟨⟨ka, ia⟩, rfl⟩
    change ((negacyclicGen ℚ N) ^ (i : ℕ)) *
        (mmpmRepMatrix Φ 1).submatrix ψ ψ
          (Fin.cast hsum (finSigmaFinEquiv ⟨ka, ia⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩)) =
      (((negacyclicGen ℚ N) ^ (i' : ℕ)) •
        Pi.single (ψ (Fin.cast hsum (finSigmaFinEquiv ⟨k, ρk j⟩))) (1 : NegacyclicField N))
        (ψ (Fin.cast hsum (finSigmaFinEquiv ⟨ka, ia⟩)))
    rw [hψ]
    by_cases hka : ka = k
    · subst hka
      rw [Matrix.sigmaBlockDiag_apply_same, cyclicMonomialMatrix_apply]
      have hiff_τ : (cyclicPredPerm (dims ka) ia = j) ↔ (ia = ρk j) :=
        (Equiv.eq_symm_apply (cyclicPredPerm (dims ka))).symm
      have hiff_idx : (ψ (Fin.cast hsum (finSigmaFinEquiv ⟨ka, ia⟩)) =
          ψ (Fin.cast hsum (finSigmaFinEquiv ⟨ka, ρk j⟩))) ↔ (ia = ρk j) :=
        ⟨fun heq ↦ eq_of_heq (Sigma.mk.inj ((eIdx.trans ψ).injective heq)).2,
          fun heq ↦ by rw [heq]⟩
      by_cases hia : ia = ρk j
      · subst hia
        have h1 : cyclicPredPerm (dims ka) (ρk j) = j :=
          (cyclicPredPerm (dims ka)).apply_symm_apply j
        simp only [h1, ↓reduceIte, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        rw [← pow_add, show (i : ℕ) + (u ka (ρk j) : ℕ) = (u ka (ρk j) : ℕ) + (i : ℕ) by omega,
          ← negacyclicGen_pow_mod_two_mul ℚ N ((u ka (ρk j) : ℕ) + (i : ℕ))]
      · simp [mt hiff_τ.mp hia, Pi.single_eq_of_ne (mt hiff_idx.mp hia)]
    · rw [Matrix.sigmaBlockDiag_apply_ne dims hsum _ hka ia j, mul_zero]
      have hne : ψ (Fin.cast hsum (finSigmaFinEquiv ⟨ka, ia⟩)) ≠
          ψ (Fin.cast hsum (finSigmaFinEquiv ⟨k, ρk j⟩)) := fun heq ↦
        hka (congrArg Sigma.fst ((eIdx.trans ψ).injective heq))
      simp [hne]
  have hg₁_pow : ∀ (m : ℕ) (k : Fin h) (v : MMIV N (dims k)),
      (g₁ ^ m) • ev ⟨k, v⟩ = ev ⟨k, (cyclicBlockElem N (u k) ^ m) • v⟩ := fun m k v ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_smul, ih, hg₁_one, ← mul_smul, ← pow_succ']
  have horb_iff : ∀ (k₁ k₂ : Fin h) (v₁ : MMIV N (dims k₁)) (v₂ : MMIV N (dims k₂)),
      MulAction.orbitRel (MonoidHom.range Φ) (MMIV N r) (ev ⟨k₁, v₁⟩) (ev ⟨k₂, v₂⟩) ↔
        ∃ hk : k₁ = k₂,
          MulAction.orbitRel (Subgroup.zpowers (cyclicBlockElem N (u k₂))) (MMIV N (dims k₂))
            (hk ▸ v₁) v₂ := by
    intro k₁ k₂ v₁ v₂; constructor
    · rintro ⟨⟨g, hg⟩, hsmul⟩
      rw [range_mmpmRep_eq_zpowers] at hg
      rcases exists_nat_pow_of_mem_zpowers_finite hg with ⟨m, rfl⟩
      change (g₁ ^ m) • ev ⟨k₂, v₂⟩ = ev ⟨k₁, v₁⟩ at hsmul
      have hinj := ev.injective ((hg₁_pow m k₂ v₂).symm.trans hsmul)
      have hk : k₁ = k₂ := (congrArg Sigma.fst hinj).symm
      subst hk
      exact ⟨rfl, ⟨⟨cyclicBlockElem N (u k₁) ^ m, ⟨m, zpow_natCast _ m⟩⟩,
        eq_of_heq (Sigma.mk.inj hinj).2⟩⟩
    · rintro ⟨rfl, ⟨⟨gk, hgk⟩, hv⟩⟩
      rcases exists_nat_pow_of_mem_zpowers_finite hgk with ⟨m, rfl⟩
      refine ⟨⟨g₁ ^ m, by rw [range_mmpmRep_eq_zpowers]; exact ⟨m, zpow_natCast g₁ m⟩⟩, ?_⟩
      change (g₁ ^ m) • ev ⟨k₁, v₂⟩ = ev ⟨k₁, v₁⟩
      rw [hg₁_pow]; exact congrArg (fun x ↦ ev ⟨k₁, x⟩) hv
  let Qk := fun k : Fin h ↦
    MulAction.orbitRel.Quotient (Subgroup.zpowers (cyclicBlockElem N (u k))) (MMIV N (dims k))
  let toQ : (Σ k : Fin h, Qk k) → MulAction.orbitRel.Quotient (MonoidHom.range Φ) (MMIV N r) :=
    fun ⟨k, q⟩ ↦ Quotient.liftOn' q (fun v ↦ Quotient.mk'' (ev ⟨k, v⟩))
      (fun v₁ v₂ hrel ↦ Quotient.eq''.mpr ((horb_iff k k v₁ v₂).mpr ⟨rfl, hrel⟩))
  rw [← Nat.card_congr (Equiv.ofBijective toQ
    ⟨fun ⟨k₁, q₁⟩ ⟨k₂, q₂⟩ heq ↦ by
        rcases Quotient.exists_rep q₁ with ⟨v₁, rfl⟩; rcases Quotient.exists_rep q₂ with ⟨v₂, rfl⟩
        rcases (horb_iff k₁ k₂ v₁ v₂).mp (Quotient.eq''.mp heq) with ⟨rfl, hrel⟩
        exact Sigma.ext rfl (heq_of_eq (Quotient.eq''.mpr hrel)),
      fun q ↦ by
        rcases Quotient.exists_rep q with ⟨w, rfl⟩; rcases ev.surjective w with ⟨⟨k, v⟩, rfl⟩
        exact ⟨⟨k, Quotient.mk'' v⟩, rfl⟩⟩), Nat.card_sigma]
  exact Finset.sum_congr rfl fun k _ ↦ card_orbits_cyclicBlockElem (u k)

/-- Orbit-count formula for a block-diagonal cyclic monomial representation
`mmpmRepMatrix Φ 1 = sigmaBlockDiag dims hsum (fun k ↦ cyclicMonomialMatrix N (u k))`. -/
theorem card_orbits_mmpmRep_of_eq_sigmaBlockDiag {N r q' h : ℕ} [Fact (IsPowerOfTwo N)]
    {dims : Fin h → ℕ} (hsum : ∑ k, dims k = r)
    (u : (k : Fin h) → Fin (dims k) → Fin (2 * N))
    (Φ : Multiplicative (ZMod q') →* mmpmSubgroup N r)
    (hΦ : mmpmRepMatrix Φ 1 =
      Matrix.sigmaBlockDiag dims hsum (fun k ↦ cyclicMonomialMatrix N (u k))) :
    Nat.card (MulAction.orbitRel.Quotient (MonoidHom.range Φ) (MMIV N r)) =
      ∑ k : Fin h, 2 * N * dims k / orderOf (cyclicMonomialMatrix N (u k)) :=
  card_orbits_mmpmRep_of_isPermSimilar_sigmaBlockDiag hsum u Φ (hΦ ▸ IsPermSimilar.refl _)

/-! ### 3. Characteristic Polynomial and Similarity Criterion for Transitivity -/

private lemma cyclicPredPerm_symm_iterate_val {r : ℕ} (t : ℕ) (i : Fin r) :
    (((cyclicPredPerm r).symm^[t] i : Fin r) : ℕ) = (i.val + t) % r := by
  induction t generalizing i with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih, cyclicPredPerm_symm_apply, Nat.mod_add_mod]; congr 1; ring

/-- Characteristic polynomial `X ^ r - C (x ^ (∑_i u_i))` of a positive-size cyclic monomial
matrix `cyclicMonomialMatrix N u`. -/
theorem charpoly_cyclicMonomialMatrix (N : ℕ) [Fact (IsPowerOfTwo N)] {r : ℕ} (hr : 0 < r)
    (u : Fin r → Fin (2 * N)) :
    (cyclicMonomialMatrix N u).charpoly =
      X ^ r - C ((negacyclicGen ℚ N) ^ (∑ i : Fin r, (u i : ℕ))) := by
  classical
  obtain rfl | hr2 : r = 1 ∨ 2 ≤ r := by omega
  · rw [Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq, pow_one]
    simp only [Fin.default_eq_zero, Fin.sum_univ_one, cyclicMonomialMatrix_apply,
      Subsingleton.elim (cyclicPredPerm 1 0) 0, ↓reduceIte]
  · obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
    let A := cyclicMonomialMatrix N u
    let τ := cyclicPredPerm (n + 2)
    let ρ : Equiv.Perm (Fin (n + 2)) := τ.symm
    have hτ_ne : ∀ i : Fin (n + 2), cyclicPredPerm (n + 2) i ≠ i :=
      cyclicPredPerm_iterate_ne_self' zero_lt_one (by omega)
    have hρ_ne : ∀ i : Fin (n + 2), ρ i ≠ i := fun i h ↦
      hτ_ne i (by simpa [ρ, τ] using congrArg τ h.symm)
    have h1_ne_ρ : (1 : Equiv.Perm (Fin (n + 2))) ≠ ρ := fun h ↦
      hρ_ne 0 (congrFun (congrArg DFunLike.coe h.symm) 0)
    rw [Matrix.charpoly, Matrix.det_apply]
    have hsub : ∀ σ : Equiv.Perm (Fin (n + 2)),
        σ ∉ ({1, ρ} : Finset (Equiv.Perm (Fin (n + 2)))) →
        Equiv.Perm.sign σ • (∏ i : Fin (n + 2), A.charmatrix (σ i) i) = 0 := by
      intro σ hσ_not
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hσ_not
      rcases hσ_not with ⟨hσ1, hσρ⟩
      suffices ∏ i : Fin (n + 2), A.charmatrix (σ i) i = 0 by rw [this, smul_zero]
      by_contra hprod
      have hmem : ∀ i : Fin (n + 2), σ i = i ∨ σ i = ρ i := fun i ↦ by
        have hMi := (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)
        by_cases hdiag : σ i = i
        · exact Or.inl hdiag
        · refine Or.inr (by_contra fun hnot ↦ hMi ?_)
          have hτi : cyclicPredPerm (n + 2) (σ i) ≠ i :=
            fun h ↦ hnot (by simpa [ρ, τ] using congrArg ρ h)
          rw [Matrix.charmatrix_apply_ne _ _ _ hdiag]; simp [A, cyclicMonomialMatrix_apply, hτi]
      have hex : ∃ i₀ : Fin (n + 2), σ i₀ ≠ i₀ := by
        by_contra hall; push Not at hall; exact hσ1 (Equiv.ext hall)
      rcases hex with ⟨i₀, hi₀⟩
      have hiter : ∀ t : ℕ, σ (ρ^[t] i₀) = ρ (ρ^[t] i₀) := fun t ↦ by
        induction t with
        | zero => exact (hmem i₀).resolve_left hi₀
        | succ t ih =>
          rw [Function.iterate_succ_apply']
          exact (hmem (ρ (ρ^[t] i₀))).resolve_left fun hfix ↦
            hρ_ne (ρ^[t] i₀) (σ.injective (hfix.trans ih.symm))
      apply hσρ; ext x
      let t := (x.val + (n + 2) - i₀.val) % (n + 2)
      have hx : ρ^[t] i₀ = x := Fin.ext <| by
        rw [cyclicPredPerm_symm_iterate_val]
        have hmod : i₀.val + t ≡ i₀.val + (x.val + (n + 2) - i₀.val) [MOD n + 2] :=
          (Nat.mod_modEq _ _).add_left _
        rw [hmod, show i₀.val + (x.val + (n + 2) - i₀.val) = x.val + (n + 2) by
          have := i₀.isLt; omega, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
      rw [← hx, hiter t]
    rw [← Finset.sum_subset (Finset.subset_univ {1, ρ}) (fun σ _ hnot ↦ hsub σ hnot),
      Finset.sum_pair h1_ne_ρ]
    have hterm1 : (Equiv.Perm.sign (1 : Equiv.Perm (Fin (n + 2)))) •
        (∏ i : Fin (n + 2), A.charmatrix ((1 : Equiv.Perm (Fin (n + 2))) i) i) = X ^ (n + 2) := by
      have hMii : ∀ i : Fin (n + 2), A.charmatrix i i = X := fun i ↦ by
        rw [Matrix.charmatrix_apply_eq]; simp [A, cyclicMonomialMatrix_apply, hτ_ne i]
      simp only [Equiv.Perm.coe_one, id_eq, hMii, Equiv.Perm.sign_one, one_smul, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have hterm2 : Equiv.Perm.sign ρ • (∏ i : Fin (n + 2), A.charmatrix (ρ i) i) =
        -C ((negacyclicGen ℚ N) ^ (∑ i : Fin (n + 2), (u i : ℕ))) := by
      have hMρ : ∀ i : Fin (n + 2), A.charmatrix (ρ i) i =
          -C ((negacyclicGen ℚ N) ^ (u (ρ i) : ℕ)) := fun i ↦ by
        rw [Matrix.charmatrix_apply_ne _ _ _ (hρ_ne i)]; simp [A, cyclicMonomialMatrix_apply, ρ, τ]
      have hprod_neg : (∏ i : Fin (n + 2), A.charmatrix (ρ i) i) =
          (-1 : (NegacyclicField N)[X]) ^ (n + 2) *
            C ((negacyclicGen ℚ N) ^ (∑ i : Fin (n + 2), (u i : ℕ))) := by
        simp_rw [hMρ, show ∀ i : Fin (n + 2),
          (-C ((negacyclicGen ℚ N) ^ (u (ρ i) : ℕ)) : (NegacyclicField N)[X]) =
            (-1) * C ((negacyclicGen ℚ N) ^ (u (ρ i) : ℕ)) by intro i; ring]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← map_prod, Equiv.prod_comp ρ (fun i ↦ (negacyclicGen ℚ N) ^ (u i : ℕ)),
          Finset.prod_pow_eq_pow_sum]
      have hrot : ρ = finRotate (n + 2) := by
        ext i; rw [cyclicPredPerm_symm_apply, finRotate_apply, Fin.val_add]; rfl
      have hsign : Equiv.Perm.sign ρ = (-1) ^ (n + 1) := by rw [hrot, sign_finRotate]; rfl
      rw [hsign, hprod_neg, Units.smul_def, zsmul_eq_mul]; push_cast
      rw [← mul_assoc, ← pow_add, show n + 1 + (n + 2) = 2 * (n + 1) + 1 by ring,
        pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul]
    rw [hterm1, hterm2, sub_eq_add_neg]

private noncomputable def negacyclicToComplex (N : ℕ) [hN : Fact (IsPowerOfTwo N)] :
    NegacyclicField N →+* ℂ :=
  AdjoinRoot.lift (algebraMap ℚ ℂ) (Complex.exp (Real.pi * Complex.I / (N : ℂ))) (by
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.out.pos.ne'
    simp only [eval₂_add, eval₂_X_pow, eval₂_one, ← Complex.exp_nat_mul]
    rw [show (N : ℂ) * (Real.pi * Complex.I / (N : ℂ)) = Real.pi * Complex.I by
      field_simp [hN_ne], Complex.exp_pi_mul_I, neg_add_cancel])

private lemma odd_of_orderOf_gen_pow_eq_two_mul {N E : ℕ} [hN : Fact (IsPowerOfTwo N)]
    (hord : orderOf ((negacyclicGen ℚ N) ^ E) = 2 * N) : ¬ 2 ∣ E := by
  rintro ⟨m, rfl⟩
  have hpow : (((negacyclicGen ℚ N) ^ (2 * m)) ^ N) = 1 := by
    rw [← pow_mul, show 2 * m * N = (2 * N) * m by ring, pow_mul, negacyclicGen_pow_two_mul,
      one_pow]
  linarith [hN.out.pos, Nat.le_of_dvd hN.out.pos (hord ▸ orderOf_dvd_of_pow_eq_one hpow)]

private lemma exists_coprime_and_modEq_two_mul {N r E : ℕ} [hN : Fact (IsPowerOfTwo N)]
    (hr : 0 < r) (hoddE : ¬ 2 ∣ E) :
    ∃ Z : ℕ, r.Coprime Z ∧ Z ≡ E [MOD 2 * N] := by
  obtain ⟨a, m, hm_odd, hr_eq⟩ := Nat.exists_eq_two_pow_mul_odd hr.ne'
  rcases isPowerOfTwo_iff.mp hN.out with ⟨kN, rfl⟩
  have h2m : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr fun ⟨c, hc⟩ ↦ by
    have := Nat.odd_iff.mp hm_odd; omega
  have h2Nm : (2 * 2 ^ kN).Coprime m := by
    rw [show 2 * 2 ^ kN = 2 ^ (kN + 1) by ring]; exact h2m.pow_left (kN + 1)
  obtain ⟨hZE_2N, hZ1_m⟩ := (Nat.chineseRemainder h2Nm E 1).property
  refine ⟨(Nat.chineseRemainder h2Nm E 1).val, ?_, hZE_2N⟩
  have h2Z : Nat.Coprime 2 _ := Nat.prime_two.coprime_iff_not_dvd.mpr fun hdvd ↦
    hoddE ((Nat.ModEq.dvd_iff (hZE_2N.of_dvd (dvd_mul_right 2 _)) dvd_rfl).mp hdvd)
  have hmZ : m.Coprime _ := Nat.coprime_iff_gcd_eq_one.mpr <| Nat.dvd_one.mp <|
    (Nat.ModEq.dvd_iff (hZ1_m.of_dvd (Nat.gcd_dvd_left m _)) dvd_rfl).mp (Nat.gcd_dvd_right m _)
  rw [hr_eq]; exact (h2Z.pow_left a).mul_left hmZ

private lemma sigmaBlockDiag_fin_one_eq_cyclic {N r : ℕ} {dims : Fin 1 → ℕ}
    (hsum : ∑ k : Fin 1, dims k = r) (u : (k : Fin 1) → Fin (dims k) → Fin (2 * N)) :
    Matrix.sigmaBlockDiag dims hsum (fun k ↦ cyclicMonomialMatrix N (u k)) =
      cyclicMonomialMatrix N (fun i ↦ u 0 (Fin.cast (by simpa using hsum.symm) i)) := by
  have h0 : dims 0 = r := by simpa using hsum
  rw [Matrix.sigmaBlockDiag_fin_one dims hsum]; ext a b
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, cyclicMonomialMatrix_apply,
    cyclicMonomialMatrix_apply]
  have hτ : (cyclicPredPerm (dims 0) ((finCongr h0).symm a) = (finCongr h0).symm b) ↔
      (cyclicPredPerm r a = b) := by
    simp only [Fin.ext_iff, cyclicPredPerm_apply]
    change (a.val + dims 0 - 1) % dims 0 = b.val ↔ (a.val + r - 1) % r = b.val; rw [h0]
  by_cases h2 : cyclicPredPerm r a = b
  · simp only [h2, hτ.mpr h2, ↓reduceIte]; rfl
  · simp only [h2, mt hτ.mp h2, ↓reduceIte]

private lemma isPretransitive_of_card_orbitRelQuotient_eq_one {G X : Type*} [Group G]
    [MulAction G X] [Finite X] (hcard : Nat.card (MulAction.orbitRel.Quotient G X) = 1) :
    MulAction.IsPretransitive G X := by
  have _ : Finite (MulAction.orbitRel.Quotient G X) := Quot.finite _
  obtain ⟨hsub, _⟩ := Nat.card_eq_one_iff_unique.mp hcard
  exact ⟨fun x y ↦ Quotient.eq''.mp (@Subsingleton.elim _ hsub (Quotient.mk'' y) (Quotient.mk'' x))⟩

private lemma exists_permSimilar_cyclic_of_isPretransitive {N r : ℕ} [hN : Fact (IsPowerOfTwo N)]
    (hr : 0 < r) (Φ : Multiplicative (ZMod (2 * N * r)) →* mmpmSubgroup N r)
    (htrans : MulAction.IsPretransitive (MonoidHom.range Φ) (MMIV N r)) :
    ∃ u : Fin r → Fin (2 * N),
      IsPermSimilar (mmpmRepMatrix Φ 1) (cyclicMonomialMatrix N u) ∧
        orderOf ((negacyclicGen ℚ N) ^ (∑ i : Fin r, (u i : ℕ))) = 2 * N := by
  have hmem : IsMMPMMatrix N r (mmpmRepMatrix Φ 1) := by
    rw [mmpmRepMatrix_def]; exact mem_mmpmSubgroup_iff.mp (Φ (Multiplicative.ofAdd 1)).2
  rcases exists_permSimilar_sigmaBlockDiag_cyclic N hr hmem with
    ⟨h, hh, dims, hdims, hsum, u', hPerm⟩
  have hQ_sub : Subsingleton (MulAction.orbitRel.Quotient (MonoidHom.range Φ) (MMIV N r)) :=
    ⟨fun q₁ q₂ ↦ by
      rcases Quotient.exists_rep q₁ with ⟨v₁, rfl⟩; rcases Quotient.exists_rep q₂ with ⟨v₂, rfl⟩
      exact Quotient.eq''.mpr (MulAction.exists_smul_eq (MonoidHom.range Φ) v₂ v₁)⟩
  have hcard1 : Nat.card (MulAction.orbitRel.Quotient (MonoidHom.range Φ) (MMIV N r)) = 1 :=
    Nat.card_eq_one_iff_unique.mpr
      ⟨hQ_sub, ⟨Quotient.mk'' (mmivEquiv N r (⟨0, by linarith [hN.out.pos]⟩, ⟨0, hr⟩))⟩⟩
  rw [card_orbits_mmpmRep_of_isPermSimilar_sigmaBlockDiag hsum u' Φ hPerm] at hcard1
  have hpos_term : ∀ k : Fin h,
      1 ≤ 2 * N * dims k / orderOf (cyclicMonomialMatrix N (u' k)) := fun k ↦ by
    obtain ⟨hdvd, _⟩ := orderOf_cyclicMonomialMatrix_dvd_and_card_orbits (u' k)
    have h2Nd_pos : 0 < 2 * N * dims k := by have := hN.out.pos; have := hdims k; positivity
    exact Nat.div_pos (Nat.le_of_dvd h2Nd_pos hdvd) (orderOf_cyclicMonomialMatrix_pos N (u' k))
  have hh_eq : h = 1 := le_antisymm
    (calc h = ∑ _ : Fin h, 1 := by simp
      _ ≤ ∑ k : Fin h, 2 * N * dims k / orderOf (cyclicMonomialMatrix N (u' k)) :=
        Finset.sum_le_sum fun k _ ↦ hpos_term k
      _ = 1 := hcard1) hh
  subst hh_eq
  have h0 : dims 0 = r := by simpa using hsum
  let u₀ : Fin r → Fin (2 * N) := fun i ↦ u' 0 (Fin.cast h0.symm i)
  refine ⟨u₀, sigmaBlockDiag_fin_one_eq_cyclic hsum u' ▸ hPerm, ?_⟩
  simp only [Fin.sum_univ_one] at hcard1
  obtain ⟨⟨c, hc⟩, _⟩ := orderOf_cyclicMonomialMatrix_dvd_and_card_orbits (u' 0)
  rw [hc, Nat.mul_div_right c (orderOf_cyclicMonomialMatrix_pos N (u' 0))] at hcard1
  have hord_formula := orderOf_cyclicMonomialMatrix N (hdims 0) (u' 0)
  rw [show orderOf (cyclicMonomialMatrix N (u' 0)) = 2 * N * r by rw [← h0, hc, hcard1, mul_one],
    ← (Fintype.sum_equiv (finCongr h0.symm) _ _ fun _ ↦ rfl :
      ∑ i : Fin r, (u₀ i : ℕ) = ∑ i : Fin (dims 0), (u' 0 i : ℕ)),
    h0, mul_comm (2 * N) r] at hord_formula
  exact Nat.eq_of_mul_eq_mul_left hr hord_formula.symm

/-- For `0 < r` and any representation `Φ : ℤ_{2Nr} →* MMPM_r`, the action of `Φ(ℤ_{2Nr})` on
`MMIV_r` is transitive if and only if `Φ(1)` is similar to a single cyclic monomial block
`cyclicMonomialMatrix N u` whose exponent-sum power `x ^ (∑_i u_i)` has order `2 * N`. -/
theorem isPretransitive_mmpmRep_mmiv_iff {N r : ℕ} [hN : Fact (IsPowerOfTwo N)] (hr : 0 < r)
    (Φ : Multiplicative (ZMod (2 * N * r)) →* mmpmSubgroup N r) :
    MulAction.IsPretransitive (MonoidHom.range Φ) (MMIV N r) ↔
      ∃ u : Fin r → Fin (2 * N),
        Matrix.IsSimilar (mmpmRepMatrix Φ 1) (cyclicMonomialMatrix N u) ∧
          orderOf ((negacyclicGen ℚ N) ^ (∑ i : Fin r, (u i : ℕ))) = 2 * N := by
  constructor
  · intro htrans
    rcases exists_permSimilar_cyclic_of_isPretransitive hr Φ htrans with ⟨u, hPerm, hord⟩
    exact ⟨u, hPerm.isSimilar, hord⟩
  · rintro ⟨u, hSim, hord⟩
    have hmem : IsMMPMMatrix N r (mmpmRepMatrix Φ 1) := by
      rw [mmpmRepMatrix_def]; exact mem_mmpmSubgroup_iff.mp (Φ (Multiplicative.ofAdd 1)).2
    rcases exists_permSimilar_sigmaBlockDiag_cyclic N hr hmem with
      ⟨h, hh, dims, hdims, hsum, u', hPerm⟩
    let y : NegacyclicField N := (negacyclicGen ℚ N) ^ (∑ i : Fin r, (u i : ℕ))
    let s : Fin h → NegacyclicField N :=
      fun k ↦ (negacyclicGen ℚ N) ^ (∑ i : Fin (dims k), (u' k i : ℕ))
    have hchar : (∏ k : Fin h, (X ^ dims k - C (s k) : (NegacyclicField N)[X])) =
        X ^ r - C y := by
      have h1 : (Matrix.sigmaBlockDiag dims hsum (fun k ↦ cyclicMonomialMatrix N (u' k))).charpoly =
          (cyclicMonomialMatrix N u).charpoly := (hPerm.symm.isSimilar.trans hSim).charpoly_eq
      rw [Matrix.sigmaBlockDiag_def, Matrix.charpoly_reindex, Matrix.charpoly_blockDiagonal',
        charpoly_cyclicMonomialMatrix N hr u] at h1
      simpa only [Finset.prod_congr rfl fun k _ ↦
        charpoly_cyclicMonomialMatrix N (hdims k) (u' k)] using h1
    obtain ⟨Z, hcop_rZ, hZE⟩ :=
      exists_coprime_and_modEq_two_mul (N := N) hr (odd_of_orderOf_gen_pow_eq_two_mul hord)
    let φ := negacyclicToComplex N
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.out.pos.ne'
    have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    let α : ℂ := Complex.exp (Real.pi * Complex.I * (Z : ℂ) / ((N : ℂ) * (r : ℂ)))
    have hα_pow_r : α ^ r = φ y := by
      rw [show y = (negacyclicGen ℚ N) ^ Z from ((negacyclicFieldGen_pow_eq_iff N).mpr hZE).symm,
        map_pow, show φ (negacyclicGen ℚ N) = Complex.exp (Real.pi * Complex.I / (N : ℂ)) by
          simp [φ, negacyclicToComplex, negacyclicGen_def],
        ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      congr 1; field_simp [hN_ne, hr_ne]
    have heval := congrArg (Polynomial.eval₂RingHom φ α) hchar
    simp only [map_prod, map_sub, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      Polynomial.eval₂_C, hα_pow_r, sub_self] at heval
    rcases Finset.prod_eq_zero_iff.mp heval with ⟨k₀, -, hk₀⟩
    have hs_pow : s k₀ ^ (2 * N) = 1 := by
      dsimp [s]; rw [← pow_mul, mul_comm, pow_mul, negacyclicGen_pow_two_mul, one_pow]
    have hα_one : α ^ (dims k₀ * (2 * N)) = 1 := by
      rw [pow_mul, sub_eq_zero.mp hk₀, ← map_pow, hs_pow, map_one]
    rw [← Complex.exp_nat_mul, show ((dims k₀ * (2 * N) : ℕ) : ℂ) *
        (Real.pi * Complex.I * (Z : ℂ) / ((N : ℂ) * (r : ℂ))) =
        (((Z * dims k₀ : ℕ) : ℂ) / (r : ℂ)) * (2 * ↑Real.pi * Complex.I) by
      push_cast; field_simp [hN_ne, hr_ne], Complex.exp_eq_one_iff] at hα_one
    rcases hα_one with ⟨mInt, hmInt⟩
    have h2piI_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul_z : ((Z * dims k₀ : ℕ) : ℤ) = mInt * (r : ℤ) := by
      exact_mod_cast (div_eq_iff hr_ne).mp (mul_right_cancel₀ h2piI_ne hmInt)
    have hr_le_dk : r ≤ dims k₀ := Nat.le_of_dvd (hdims k₀)
      (hcop_rZ.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp ⟨mInt, by linarith⟩))
    have hh_eq : h = 1 := by
      have herase : ∑ k ∈ Finset.univ.erase k₀, 1 ≤ ∑ k ∈ Finset.univ.erase k₀, dims k :=
        Finset.sum_le_sum fun k _ ↦ hdims k
      have hsplit_sum : dims k₀ + ∑ k ∈ Finset.univ.erase k₀, dims k = r := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hsum]
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k₀),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at herase
      omega
    subst hh_eq
    have h0 : dims 0 = r := by simpa using hsum
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, h0] at hchar
    have hs0_eq : s 0 = y := by simpa [hr.ne'] using congrArg (Polynomial.eval 0) hchar
    have hord_block : orderOf (cyclicMonomialMatrix N (u' 0)) = 2 * N * r := by
      rw [orderOf_cyclicMonomialMatrix N (hdims 0) (u' 0),
        show (negacyclicGen ℚ N) ^ (∑ i : Fin (dims 0), (u' 0 i : ℕ)) = y from hs0_eq, h0, hord]
      ring
    refine isPretransitive_of_card_orbitRelQuotient_eq_one ?_
    rw [card_orbits_mmpmRep_of_isPermSimilar_sigmaBlockDiag hsum u' Φ hPerm, Fin.sum_univ_one,
      hord_block, h0]
    exact Nat.div_self (by have := hN.out.pos; positivity)

/-- Permutation-similarity criterion for transitivity: the action of `Φ(ℤ_{2Nr})` on `MMIV_r` is
transitive if and only if `Φ(1)` is permutation-similar to a cyclic monomial block of full
exponent-sum order `2 * N`. -/
theorem isPretransitive_mmpmRep_mmiv_iff_isPermSimilar {N r : ℕ} [Fact (IsPowerOfTwo N)]
    (hr : 0 < r) (Φ : Multiplicative (ZMod (2 * N * r)) →* mmpmSubgroup N r) :
    MulAction.IsPretransitive (MonoidHom.range Φ) (MMIV N r) ↔
      ∃ u : Fin r → Fin (2 * N),
        IsPermSimilar (mmpmRepMatrix Φ 1) (cyclicMonomialMatrix N u) ∧
          orderOf ((negacyclicGen ℚ N) ^ (∑ i : Fin r, (u i : ℕ))) = 2 * N :=
  ⟨exists_permSimilar_cyclic_of_isPretransitive hr Φ,
    fun ⟨u, hPerm, hord⟩ ↦ (isPretransitive_mmpmRep_mmiv_iff hr Φ).mpr ⟨u, hPerm.isSimilar, hord⟩⟩

private lemma cyclicBlockElem_pow_two_mul_dim (N : ℕ) [Fact (IsPowerOfTwo N)] {r : ℕ}
    (u : Fin r → Fin (2 * N)) :
    (cyclicBlockElem N u) ^ (2 * N * r) = 1 := by
  apply Subtype.ext; apply Units.ext
  rw [Subgroup.coe_pow, Subgroup.coe_one, Units.val_pow_eq_pow_val, Units.val_one,
    cyclicBlockElem_val, mul_comm (2 * N) r, pow_mul, cyclicMonomialMatrix_pow_dim, smul_pow,
    one_pow, ← pow_mul, mul_comm _ (2 * N), pow_mul, negacyclicGen_pow_two_mul, one_pow, one_smul]

/-- Canonical cyclic-group representation `ℤ_{2Nr} →* MMPM_r` whose generator at `1` is
`cyclicMonomialMatrix N u`. -/
noncomputable def cyclicMonomialRep (N : ℕ) [hN : Fact (IsPowerOfTwo N)] {r : ℕ}
    (u : Fin r → Fin (2 * N)) :
    Multiplicative (ZMod (2 * N * r)) →* mmpmSubgroup N r :=
  if hr : 0 < r then
    { toFun x := (cyclicBlockElem N u) ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' x y := by
        have : NeZero (2 * N * r) := ⟨by linarith [Nat.mul_pos hN.out.pos hr]⟩
        simp only [toAdd_mul, ZMod.val_add]
        conv_rhs =>
          rw [← pow_add, ← Nat.div_add_mod ((Multiplicative.toAdd x).val +
            (Multiplicative.toAdd y).val) (2 * N * r)]
        rw [pow_add, pow_mul, cyclicBlockElem_pow_two_mul_dim, one_pow, one_mul] }
  else 1

@[simp]
theorem mmpmRepMatrix_cyclicMonomialRep_one (N : ℕ) [hN : Fact (IsPowerOfTwo N)] {r : ℕ}
    (u : Fin r → Fin (2 * N)) :
    mmpmRepMatrix (cyclicMonomialRep N u) 1 = cyclicMonomialMatrix N u := by
  by_cases hr : 0 < r
  · have : Fact (1 < 2 * N * r) := ⟨by nlinarith [hN.out.one_le]⟩
    rw [mmpmRepMatrix_def]
    simp only [cyclicMonomialRep, hr, ↓reduceDIte, MonoidHom.coe_mk, OneHom.coe_mk,
      toAdd_ofAdd, ZMod.val_one, pow_one, cyclicBlockElem_val]
  · have hr0 : r = 0 := by omega
    subst hr0; ext i; exact Fin.elim0 i

/-- Representation-equivalence criterion for transitivity: the action of `Φ(ℤ_{2Nr})` on `MMIV_r`
is transitive if and only if `mmpmLinearRep Φ` is equivalent to
`mmpmLinearRep (cyclicMonomialRep N u)` for some `u` with `orderOf (x ^ (∑_i u_i)) = 2 * N`. -/
theorem isPretransitive_mmpmRep_mmiv_iff_areEquivalentReps {N r : ℕ} [Fact (IsPowerOfTwo N)]
    (hr : 0 < r) (Φ : Multiplicative (ZMod (2 * N * r)) →* mmpmSubgroup N r) :
    MulAction.IsPretransitive (MonoidHom.range Φ) (MMIV N r) ↔
      ∃ u : Fin r → Fin (2 * N),
        AreEquivalentReps (mmpmLinearRep Φ) (mmpmLinearRep (cyclicMonomialRep N u)) ∧
          orderOf ((negacyclicGen ℚ N) ^ (∑ i : Fin r, (u i : ℕ))) = 2 * N := by
  rw [isPretransitive_mmpmRep_mmiv_iff hr Φ]
  refine exists_congr fun u ↦ and_congr_left fun _ ↦ ?_
  rw [areEquivalentReps_mmpmLinearRep_iff_isSimilar, mmpmRepMatrix_cyclicMonomialRep_one]

end Papers.arxiv_2310_12441

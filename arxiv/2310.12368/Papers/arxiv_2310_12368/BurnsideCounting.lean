module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yangjiang Wei, Yi Ming Zou, "Isomorphism
   classes of idempotent evolution algebras", arXiv:2310.12368,
   https://arxiv.org/abs/2310.12368, DOI: https://doi.org/10.1016/j.laa.2023.06.006. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12368.OrbitBijection
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Burnside Counting Formula over Finite Fields

Burnside orbit-counting identities for `G = S_n ⋊ T_n` acting on `X = GL_n(𝔽_q)`, group
cardinality formulas for `G` and `GL_n(𝔽_q)`, permutation-conjugation invariance of fixed-point
counts over arbitrary fields, the cycle-type correspondence between partitions of `n` and
conjugacy classes of `S_n`, the conjugacy-class size formula `c(μ) = n! / d(μ)`, the trivial
dimension-`1` base case, and the partition-indexed counting formula for `\mathcal{N}(n, 𝔽_q)` from
Section 2 of Yangjiang Wei and Yi Ming Zou, *Isomorphism classes of idempotent evolution algebras*
(`arXiv:2310.12368v1`, Linear Algebra Appl., 2023), formalized under standard Lean axioms.

## Main declarations

- **Burnside identities and group orders**: `finsum_card_fixedBy_monomialSemidirect`,
  `sum_card_fixedBy_monomialSemidirect`, `finsum_card_stabilizer_gl`, `sum_card_stabilizer_gl`,
  `card_orbits_rat_eq_finsum_stabilizer`, `card_orbits_rat_eq_finsum_fixedBy`,
  `card_monomialSemidirect`, `card_gl_fin`, `card_gl_fin_eq_pow_mul_prod`
- **Permutation conjugation of fixed-point sets**: `inr_inv_mul_monomialElem_mul_inr`,
  `permGL_conj_monomialElem`, `op_inr_smul_gl`, `mem_fixedBy_conj_perm_iff`,
  `fixedByConjPermEquiv`, `card_fixedBy_conj_perm`, `finsum_card_fixedBy_eq_of_isConj`,
  `sum_card_fixedBy_eq_of_isConj`
- **Partitions and conjugacy classes of `S_n`**: `fullCycleType_finRotate`,
  `fullCycleType_permOfLengths`, `fullCycleType_permOfPartition`, `partition_permOfPartition`,
  `isConj_iff_fullCycleType_eq`, `mem_conjClassOfPartition_iff_isConj`,
  `conjClassesPermEquivPartition`, `card_conjClassOfPartition_mul_eq`,
  `card_conjClassOfPartition`
- **Base case and general counting formula**: `numIsoClasses_zero`, `numIsoClasses_one`,
  `sum_partitionContribution_one`,
  `card_units_pow_mul_numIsoClasses_eq_sum_partitionContribution`,
  `numIsoClasses_eq_sum_partitionContribution`

## Source correspondence

- `main.tex` (`arXiv:2310.12368v1`):
  - Section 2: `finsum_card_fixedBy_monomialSemidirect`,
    `sum_card_fixedBy_monomialSemidirect`, `finsum_card_stabilizer_gl`, `sum_card_stabilizer_gl`,
    `card_orbits_rat_eq_finsum_stabilizer`, `card_orbits_rat_eq_finsum_fixedBy`,
    `card_monomialSemidirect`.
  - Section 2: `card_gl_fin`, `card_gl_fin_eq_pow_mul_prod`.
  - Section 2: `inr_inv_mul_monomialElem_mul_inr`, `permGL_conj_monomialElem`,
    `mem_fixedBy_conj_perm_iff`, `fixedByConjPermEquiv`, `card_fixedBy_conj_perm`.
  - Section 2: `fullCycleType_permOfLengths`,
    `fullCycleType_permOfPartition`, `partition_permOfPartition`,
    `mem_conjClassOfPartition_iff_isConj`, `conjClassesPermEquivPartition`,
    `card_conjClassOfPartition_mul_eq`, `card_conjClassOfPartition`.
  - Section 2:
    `finsum_card_fixedBy_eq_of_isConj`, `sum_card_fixedBy_eq_of_isConj`, `numIsoClasses_one`,
    `sum_partitionContribution_one`,
    `card_units_pow_mul_numIsoClasses_eq_sum_partitionContribution`,
    `numIsoClasses_eq_sum_partitionContribution`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2310_12368

open scoped BigOperators Matrix

/-! ### 1. Burnside's lemma and cardinalities of `G` and `GL_n(𝔽_q)` -/

section BurnsideAndGroupCards

/-- Bijection `(σ, t) ↦ monomialElem σ t` decomposing `MonomialSemidirect n R` as
`Equiv.Perm (Fin n) × (Fin n → Rˣ)`. -/
def monomialElemEquiv (n : ℕ) (R : Type u) [Monoid R] :
    Equiv.Perm (Fin n) × (Fin n → Rˣ) ≃ MonomialSemidirect n R where
  toFun p := monomialElem p.1 p.2
  invFun g := (g.right, (torusPermAut n R g.right).symm g.left)
  left_inv p := by
    rcases p with ⟨σ, t⟩
    ext : 1
    · simp
    · funext i; simp
  right_inv g := by
    ext <;> simp

@[simp]
theorem monomialElemEquiv_apply {n : ℕ} {R : Type u} [Monoid R]
    (p : Equiv.Perm (Fin n) × (Fin n → Rˣ)) :
    monomialElemEquiv n R p = monomialElem p.1 p.2 := by rfl

/-- Cardinality `|G| = n! (q - 1)^n` of `MonomialSemidirect n F` over a finite field `F`. -/
theorem card_monomialSemidirect (n : ℕ) (F : Type u) [Field F] [Fintype F] :
    Nat.card (MonomialSemidirect n F) = n.factorial * (Fintype.card F - 1) ^ n := by
  classical
  rw [← Nat.card_congr (monomialElemEquiv n F), Nat.card_prod]
  simp only [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_units]

theorem card_monomialSemidirect_pos (n : ℕ) (F : Type u) [Field F] [Finite F] :
    0 < Nat.card (MonomialSemidirect n F) := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [card_monomialSemidirect]
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  exact Nat.mul_pos (Nat.factorial_pos n) (Nat.pow_pos (by omega))

/-- Burnside fixed-point sum identity `∑_{g ∈ G} |X^g| = |X / G| * |G|` for `G = S_n ⋊ T_n` acting
on `X = GL_n(F)` over a finite field `F` (stated with `∑ᶠ`). -/
theorem finsum_card_fixedBy_monomialSemidirect (n : ℕ) (F : Type u) [Field F] [Finite F] :
    (∑ᶠ g : MonomialSemidirect n F,
        Nat.card (MulAction.fixedBy (GL (Fin n) F) (MulOpposite.op g))) =
      Nat.card (MulAction.orbitRel.Quotient (MonomialSemidirect n F)ᵐᵒᵖ (GL (Fin n) F)) *
        Nat.card (MonomialSemidirect n F) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype (MonomialSemidirect n F) := Fintype.ofEquiv _ (monomialElemEquiv n F)
  let _ : Fintype (MonomialSemidirect n F)ᵐᵒᵖ := Fintype.ofEquiv _ MulOpposite.opEquiv
  let G := (MonomialSemidirect n F)ᵐᵒᵖ
  let X := GL (Fin n) F
  rw [finsum_eq_sum_of_fintype]
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  simp only [← Nat.card_eq_fintype_card] at hburn
  rw [← Equiv.sum_comp MulOpposite.opEquiv
    (fun g : G ↦ Nat.card (MulAction.fixedBy X g))] at hburn
  rw [Nat.card_congr (MulOpposite.opEquiv (α := MonomialSemidirect n F))]
  exact hburn

/-- Burnside fixed-point sum identity `∑_{σ ∈ S_n} ∑_{t ∈ T_n} |X^{σ t}| = |X / G| * |G|` using
`Finset.univ` sums. -/
theorem sum_card_fixedBy_monomialSemidirect (n : ℕ) (F : Type u) [Field F] [Fintype F]
    [DecidableEq F] :
    (∑ σ : Equiv.Perm (Fin n), ∑ t : Fin n → Fˣ,
        Nat.card (MulAction.fixedBy (GL (Fin n) F) (MulOpposite.op (monomialElem σ t)))) =
      Nat.card (MulAction.orbitRel.Quotient (MonomialSemidirect n F)ᵐᵒᵖ (GL (Fin n) F)) *
        Nat.card (MonomialSemidirect n F) := by
  let _ : Fintype (MonomialSemidirect n F) := Fintype.ofEquiv _ (monomialElemEquiv n F)
  rw [← finsum_card_fixedBy_monomialSemidirect n F, finsum_eq_sum_of_fintype,
    ← Equiv.sum_comp (monomialElemEquiv n F), Fintype.sum_prod_type]
  rfl

private lemma sum_card_stabilizer_eq_sum_card_fixedBy {G X : Type*} [Group G] [MulAction G X]
    [Fintype G] [Fintype X] :
    (∑ x : X, Nat.card (MulAction.stabilizer G x)) =
      ∑ g : G, Nat.card (MulAction.fixedBy X g) := by
  classical
  simp only [Nat.card_eq_fintype_card, ← Fintype.card_sigma]
  refine Fintype.card_congr ?_
  calc (Σ x : X, MulAction.stabilizer G x)
      ≃ { xg : X × G // xg.2 • xg.1 = xg.1 } :=
        (Equiv.subtypeProdEquivSigmaSubtype
          fun (x : X) (g : G) ↦ g ∈ MulAction.stabilizer G x).symm
    _ ≃ { gx : G × X // gx.1 • gx.2 = gx.2 } :=
        (Equiv.prodComm X G).subtypeEquiv fun _ ↦ Iff.rfl
    _ ≃ (Σ g : G, MulAction.fixedBy X g) :=
        Equiv.subtypeProdEquivSigmaSubtype fun (g : G) (x : X) ↦ x ∈ MulAction.fixedBy X g

/-- Burnside stabilizer sum identity `∑_{A ∈ X} |G_A| = |X / G| * |G|` for `G = S_n ⋊ T_n` acting
on `X = GL_n(F)` over a finite field `F` (stated with `∑ᶠ`). -/
theorem finsum_card_stabilizer_gl (n : ℕ) (F : Type u) [Field F] [Finite F] :
    (∑ᶠ A : GL (Fin n) F, Nat.card (MulAction.stabilizer (MonomialSemidirect n F)ᵐᵒᵖ A)) =
      Nat.card (MulAction.orbitRel.Quotient (MonomialSemidirect n F)ᵐᵒᵖ (GL (Fin n) F)) *
        Nat.card (MonomialSemidirect n F) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype (MonomialSemidirect n F) := Fintype.ofEquiv _ (monomialElemEquiv n F)
  let _ : Fintype (MonomialSemidirect n F)ᵐᵒᵖ := Fintype.ofEquiv _ MulOpposite.opEquiv
  rw [finsum_eq_sum_of_fintype, sum_card_stabilizer_eq_sum_card_fixedBy,
    ← Equiv.sum_comp MulOpposite.opEquiv
      (fun g : (MonomialSemidirect n F)ᵐᵒᵖ ↦ Nat.card (MulAction.fixedBy (GL (Fin n) F) g)),
    ← finsum_eq_sum_of_fintype]
  exact finsum_card_fixedBy_monomialSemidirect n F

/-- Burnside stabilizer sum `∑_{A ∈ X} |G_A| = |X / G| * |G|` using `Finset.univ` sums. -/
theorem sum_card_stabilizer_gl (n : ℕ) (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    (∑ A : GL (Fin n) F, Nat.card (MulAction.stabilizer (MonomialSemidirect n F)ᵐᵒᵖ A)) =
      Nat.card (MulAction.orbitRel.Quotient (MonomialSemidirect n F)ᵐᵒᵖ (GL (Fin n) F)) *
        Nat.card (MonomialSemidirect n F) := by
  rw [← finsum_eq_sum_of_fintype, finsum_card_stabilizer_gl]

/-- Rational Burnside stabilizer formula `|X / G| = (1 / |G|) ∑_{A ∈ X} |G_A|`. -/
theorem card_orbits_rat_eq_finsum_stabilizer (n : ℕ) (F : Type u) [Field F] [Finite F] :
    (Nat.card (MulAction.orbitRel.Quotient (MonomialSemidirect n F)ᵐᵒᵖ (GL (Fin n) F)) : ℚ) =
      (∑ᶠ A : GL (Fin n) F,
        (Nat.card (MulAction.stabilizer (MonomialSemidirect n F)ᵐᵒᵖ A) : ℚ)) /
        (Nat.card (MonomialSemidirect n F) : ℚ) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hG : (Nat.card (MonomialSemidirect n F) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_monomialSemidirect_pos n F).ne'
  rw [finsum_eq_sum_of_fintype, eq_div_iff hG]
  exact_mod_cast (sum_card_stabilizer_gl n F).symm

/-- Rational Burnside fixed-point formula `|X / G| = (1 / |G|) ∑_{g ∈ G} |X^g|`. -/
theorem card_orbits_rat_eq_finsum_fixedBy (n : ℕ) (F : Type u) [Field F] [Finite F] :
    (Nat.card (MulAction.orbitRel.Quotient (MonomialSemidirect n F)ᵐᵒᵖ (GL (Fin n) F)) : ℚ) =
      (∑ᶠ g : MonomialSemidirect n F,
        (Nat.card (MulAction.fixedBy (GL (Fin n) F) (MulOpposite.op g)) : ℚ)) /
        (Nat.card (MonomialSemidirect n F) : ℚ) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype (MonomialSemidirect n F) := Fintype.ofEquiv _ (monomialElemEquiv n F)
  have hG : (Nat.card (MonomialSemidirect n F) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_monomialSemidirect_pos n F).ne'
  have hnat := finsum_card_fixedBy_monomialSemidirect n F
  rw [finsum_eq_sum_of_fintype] at hnat
  rw [finsum_eq_sum_of_fintype, eq_div_iff hG]
  exact_mod_cast hnat.symm

/-- Cardinality `|GL_n(F)| = ∏_{i = 0}^{n - 1} (q^n - q^i)` over a finite field `F` of size
`q`. -/
theorem card_gl_fin (n : ℕ) (F : Type u) [Field F] [Fintype F] :
    Nat.card (GL (Fin n) F) = ∏ i : Fin n, (Fintype.card F ^ n - Fintype.card F ^ (i : ℕ)) :=
  Matrix.card_GL_field n

private lemma add_choose_two_eq (n : ℕ) :
    n + n * (n - 1) / 2 = (n + 1) * n / 2 := by
  rcases n with _ | m
  · simp
  · have hev : 2 ∣ (m + 1) * m := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(2 * k + 1) * k, by ring⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
    obtain ⟨c, hc⟩ := hev
    have h2 : (m + 2) * (m + 1) = 2 * (m + 1 + c) := by
      calc (m + 2) * (m + 1) = 2 * (m + 1) + (m + 1) * m := by ring
        _ = 2 * (m + 1) + 2 * c := by rw [hc]
        _ = 2 * (m + 1 + c) := by ring
    rw [Nat.add_sub_cancel, hc, h2, Nat.mul_div_right _ (by omega),
      Nat.mul_div_right _ (by omega)]

/-- Factored cardinality formula `|GL_n(F)| = q^{n(n-1)/2} ∏_{i=1}^n (q^i - 1)` over a finite
field `F` of size `q`. -/
theorem card_gl_fin_eq_pow_mul_prod (n : ℕ) (F : Type u) [Field F] [Fintype F] :
    Nat.card (GL (Fin n) F) =
      Fintype.card F ^ (n * (n - 1) / 2) *
        ∏ i ∈ Finset.Icc 1 n, (Fintype.card F ^ i - 1) := by
  rw [card_gl_fin]
  set q : ℕ := Fintype.card F
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    have htail : (∏ i : Fin n, (q ^ (n + 1) - q ^ (i.succ : ℕ))) =
        q ^ n * ∏ i : Fin n, (q ^ n - q ^ (i : ℕ)) := by
      have hfactor : ∀ i : Fin n,
          q ^ (n + 1) - q ^ (i.succ : ℕ) = q * (q ^ n - q ^ (i : ℕ)) := fun i ↦ by
        rw [Fin.val_succ, pow_succ', pow_succ', Nat.mul_sub_left_distrib]
      simp_rw [hfactor]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [htail, ih, Fin.val_zero, pow_zero]
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem : n + 1 ∉ Finset.Icc 1 n := by simp [Finset.mem_Icc]
    rw [hIcc, Finset.prod_insert hnotMem]
    calc (q ^ (n + 1) - 1) * (q ^ n * (q ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.Icc 1 n, (q ^ i - 1)))
        = (q ^ n * q ^ (n * (n - 1) / 2)) *
            ((q ^ (n + 1) - 1) * ∏ i ∈ Finset.Icc 1 n, (q ^ i - 1)) := by ring
      _ = q ^ ((n + 1) * n / 2) *
            ((q ^ (n + 1) - 1) * ∏ i ∈ Finset.Icc 1 n, (q ^ i - 1)) := by
          rw [← pow_add, add_choose_two_eq]

end BurnsideAndGroupCards

/-! ### 2. Permutation conjugation of fixed-point sets over arbitrary fields -/

section ConjugationInvariance

variable {n : ℕ} {F : Type u} [Field F]

/-- Semidirect conjugation `(inr τ)⁻¹ * (σ t) * (inr τ) = (τ⁻¹ σ τ) τ(t)` in
`MonomialSemidirect n F`. -/
theorem inr_inv_mul_monomialElem_mul_inr (σ τ : Equiv.Perm (Fin n)) (t : Fin n → Fˣ) :
    (SemidirectProduct.inr τ : MonomialSemidirect n F)⁻¹ * monomialElem σ t *
        SemidirectProduct.inr τ =
      monomialElem (τ⁻¹ * σ * τ) (permActTorus τ t) := by
  rw [← map_inv]
  ext : 1
  · funext i
    simp [monomialElem_left, SemidirectProduct.mul_left, torusPermAut_apply, permActTorus_apply]
  · simp [monomialElem_right, mul_assoc]

/-- Matrix-group conjugation `(permGL τ)⁻¹ * monomialToGL (σ t) * permGL τ =
monomialToGL ((τ⁻¹ σ τ) τ(t))` in `GL_n(F)`. -/
theorem permGL_conj_monomialElem (σ τ : Equiv.Perm (Fin n)) (t : Fin n → Fˣ) :
    (permGL n F τ)⁻¹ * monomialToGL n F (monomialElem σ t) * permGL n F τ =
      monomialToGL n F (monomialElem (τ⁻¹ * σ * τ) (permActTorus τ t)) := by
  have hinr : ∀ π : Equiv.Perm (Fin n),
      permGL n F π = monomialToGL n F (SemidirectProduct.inr π) := fun π ↦ by
    have h1 : monomialElem π (1 : Fin n → Fˣ) = SemidirectProduct.inr π := by
      simp [monomialElem_def]
    simpa [h1] using (monomialToGL_monomialElem (R := F) π 1).symm
  rw [hinr τ, ← map_inv, ← map_mul, ← map_mul, inr_inv_mul_monomialElem_mul_inr]

/-- Pure permutation elements `SemidirectProduct.inr τ` act on `GL_n(F)` via matrix conjugation
`A ↦ P_τ⁻¹ A P_τ`. -/
theorem op_inr_smul_gl (τ : Equiv.Perm (Fin n)) (A : GL (Fin n) F) :
    MulOpposite.op (SemidirectProduct.inr τ : MonomialSemidirect n F) • A =
      (permGL n F τ)⁻¹ * A * permGL n F τ := by
  have h1 : (SemidirectProduct.inr τ : MonomialSemidirect n F) = monomialElem τ 1 := by
    simp [monomialElem_def]
  rw [h1, op_smul_gl_eq, monomialToGL_monomialElem, monomialSqGL_monomialElem]
  simp

/-- Over any field `F`, `A ∈ GL_n(F)` is fixed by `monomialElem σ t` if and only if
`(permGL n F τ)⁻¹ * A * permGL n F τ` is fixed by
`monomialElem (τ⁻¹ * σ * τ) (permActTorus τ t)`. -/
theorem mem_fixedBy_conj_perm_iff (σ τ : Equiv.Perm (Fin n)) (t : Fin n → Fˣ)
    (A : GL (Fin n) F) :
    A ∈ MulAction.fixedBy (GL (Fin n) F) (MulOpposite.op (monomialElem σ t)) ↔
      (permGL n F τ)⁻¹ * A * permGL n F τ ∈
        MulAction.fixedBy (GL (Fin n) F)
          (MulOpposite.op (monomialElem (τ⁻¹ * σ * τ) (permActTorus τ t))) := by
  let h : (MonomialSemidirect n F)ᵐᵒᵖ := MulOpposite.op (SemidirectProduct.inr τ)
  let g : (MonomialSemidirect n F)ᵐᵒᵖ := MulOpposite.op (monomialElem σ t)
  have hconj : h * g * h⁻¹ =
      MulOpposite.op (monomialElem (τ⁻¹ * σ * τ) (permActTorus τ t)) := by
    dsimp [h, g]
    rw [← MulOpposite.op_inv, ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← mul_assoc,
      inr_inv_mul_monomialElem_mul_inr]
  rw [← op_inr_smul_gl τ A, ← hconj, MulAction.mem_fixedBy, MulAction.mem_fixedBy]
  constructor
  · intro hgA
    calc (h * g * h⁻¹) • (h • A) = (h * g * (h⁻¹ * h)) • A := by simp [mul_smul, mul_assoc]
      _ = h • (g • A) := by simp [mul_smul]
      _ = h • A := by rw [hgA]
  · intro hhgA
    have hcalc : h • (g • A) = h • A := by
      calc h • (g • A) = (h * g * (h⁻¹ * h)) • A := by simp [mul_smul]
        _ = (h * g * h⁻¹) • (h • A) := by simp [mul_smul, mul_assoc]
        _ = h • A := hhgA
    exact MulAction.injective h hcalc

/-- Explicit bijection between the fixed-point sets of `monomialElem σ t` and
`monomialElem (τ⁻¹ * σ * τ) (permActTorus τ t)` on `GL_n(F)` over any field `F`. -/
def fixedByConjPermEquiv (σ τ : Equiv.Perm (Fin n)) (t : Fin n → Fˣ) :
    MulAction.fixedBy (GL (Fin n) F) (MulOpposite.op (monomialElem σ t)) ≃
      MulAction.fixedBy (GL (Fin n) F)
        (MulOpposite.op (monomialElem (τ⁻¹ * σ * τ) (permActTorus τ t))) where
  toFun x := ⟨(permGL n F τ)⁻¹ * x.1 * permGL n F τ, (mem_fixedBy_conj_perm_iff σ τ t x.1).mp x.2⟩
  invFun y := ⟨permGL n F τ * y.1 * (permGL n F τ)⁻¹, by
    have hy := (mem_fixedBy_conj_perm_iff (τ⁻¹ * σ * τ) τ⁻¹ (permActTorus τ t) y.1).mp y.2
    have hσ : (τ⁻¹)⁻¹ * (τ⁻¹ * σ * τ) * τ⁻¹ = σ := by group
    have ht : permActTorus τ⁻¹ (permActTorus τ t) = t := by
      funext i; simp [permActTorus_apply]
    rw [hσ, ht, map_inv, inv_inv] at hy
    exact hy⟩
  left_inv x := Subtype.ext <| by simp [mul_assoc]
  right_inv y := Subtype.ext <| by simp [mul_assoc]

/-- Over any field `F`, conjugating `σ` by `τ` and shifting `t` to `permActTorus τ t` preserves
`Nat.card` of the fixed-point set in `GL_n(F)`. -/
theorem card_fixedBy_conj_perm (σ τ : Equiv.Perm (Fin n)) (t : Fin n → Fˣ) :
    Nat.card (MulAction.fixedBy (GL (Fin n) F) (MulOpposite.op (monomialElem σ t))) =
      Nat.card (MulAction.fixedBy (GL (Fin n) F)
        (MulOpposite.op (monomialElem (τ⁻¹ * σ * τ) (permActTorus τ t)))) :=
  Nat.card_congr (fixedByConjPermEquiv σ τ t)

/-- If `σ` and `σ'` are conjugate in `S_n`, the torus-summed fixed-point counts `∑_{t ∈ T_n}
|X^{σ t}|` and `∑_{t ∈ T_n} |X^{σ' t}|` coincide over any finite field `F` (stated with `∑ᶠ`). -/
theorem finsum_card_fixedBy_eq_of_isConj [Finite F] {σ σ' : Equiv.Perm (Fin n)}
    (hconj : IsConj σ σ') :
    (∑ᶠ t : Fin n → Fˣ,
        Nat.card (MulAction.fixedBy (GL (Fin n) F) (MulOpposite.op (monomialElem σ t)))) =
      ∑ᶠ t : Fin n → Fˣ,
        Nat.card (MulAction.fixedBy (GL (Fin n) F) (MulOpposite.op (monomialElem σ' t))) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨c, rfl⟩ := isConj_iff.mp hconj
  let τ : Equiv.Perm (Fin n) := c⁻¹
  have hc : c * σ * c⁻¹ = τ⁻¹ * σ * τ := by simp [τ]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, hc]
  rw [← Equiv.sum_comp (torusPermAut n F τ).symm.toEquiv
    (fun s : Fin n → Fˣ ↦ Nat.card (MulAction.fixedBy (GL (Fin n) F)
      (MulOpposite.op (monomialElem (τ⁻¹ * σ * τ) s))))]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hact : ((torusPermAut n F τ).symm.toEquiv t) = permActTorus τ t := by
    funext i
    simp [torusPermAut_symm_apply, permActTorus_apply]
  rw [hact]
  exact card_fixedBy_conj_perm σ τ t

/-- `Finset.univ` sum form of torus-summed fixed-point invariance for conjugate permutations. -/
theorem sum_card_fixedBy_eq_of_isConj [Fintype F] [DecidableEq F] {σ σ' : Equiv.Perm (Fin n)}
    (hconj : IsConj σ σ') :
    (∑ t : Fin n → Fˣ,
        Nat.card (MulAction.fixedBy (GL (Fin n) F) (MulOpposite.op (monomialElem σ t)))) =
      ∑ t : Fin n → Fˣ,
        Nat.card (MulAction.fixedBy (GL (Fin n) F) (MulOpposite.op (monomialElem σ' t))) := by
  rw [← finsum_eq_sum_of_fintype, ← finsum_eq_sum_of_fintype]
  exact finsum_card_fixedBy_eq_of_isConj hconj

end ConjugationInvariance

/-! ### 3. Partition–conjugacy correspondence and conjugacy-class size -/

section PartitionConjugacy

/-- For `0 < m`, the cyclic permutation `finRotate m` has full cycle type `{m}`. -/
theorem fullCycleType_finRotate {m : ℕ} (hm : 0 < m) :
    (finRotate m).fullCycleType = {m} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Equiv.Perm.fullCycleType_of_forall_sameCycle (x := (0 : Fin (k + 1))), Fintype.card_fin]
  intro y
  refine ⟨(y.val : ℤ), ?_⟩
  rw [zpow_natCast, Equiv.Perm.coe_pow, ← finCycle_eq_finRotate_iterate, finCycle_apply, zero_add]

/-- For any list `l` of positive cycle lengths, `permOfLengths l` has full cycle type
`Multiset.ofList l`. -/
theorem fullCycleType_permOfLengths {l : List ℕ} (hl : ∀ m ∈ l, 0 < m) :
    (permOfLengths l).fullCycleType = Multiset.ofList l := by
  induction l with
  | nil =>
    have hempty : IsEmpty (Fin ([] : List ℕ).sum) := by
      change IsEmpty (Fin 0)
      infer_instance
    rw [Equiv.Perm.fullCycleType_of_isEmpty]
    rfl
  | cons m ms ih =>
    have hm : 0 < m := hl m List.mem_cons_self
    have hms : ∀ x ∈ ms, 0 < x := fun x hx ↦ hl x (List.mem_cons_of_mem m hx)
    rw [permOfLengths_cons]
    change (finSumFinEquiv.permCongr ((finRotate m).sumCongr (permOfLengths ms))).fullCycleType =
      Multiset.ofList (m :: ms)
    rw [Equiv.Perm.fullCycleType_permCongr]
    let σ : Equiv.Perm (Fin m ⊕ Fin ms.sum) := (finRotate m).sumCongr (permOfLengths ms)
    have hpres : ∀ x : Fin m ⊕ Fin ms.sum, (σ x).isLeft = true ↔ x.isLeft = true := by
      rintro (a | b) <;> simp [σ]
    change σ.fullCycleType = Multiset.ofList (m :: ms)
    rw [Equiv.Perm.fullCycleType_eq_add_subtypePerm σ (fun x ↦ x.isLeft = true) hpres]
    let eL : Fin m ≃ { x : Fin m ⊕ Fin ms.sum // x.isLeft = true } :=
      { toFun := fun a ↦ ⟨Sum.inl a, rfl⟩
        invFun := fun x ↦ match x with | ⟨Sum.inl a, _⟩ => a
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨x, hx⟩ ↦ by cases x with | inl _ => rfl | inr _ => cases hx }
    let eR : Fin ms.sum ≃ { x : Fin m ⊕ Fin ms.sum // ¬ x.isLeft = true } :=
      { toFun := fun b ↦ ⟨Sum.inr b, by simp⟩
        invFun := fun x ↦ match x with
          | ⟨Sum.inr b, _⟩ => b
          | ⟨Sum.inl _, hx⟩ => (hx rfl).elim
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨x, hx⟩ ↦ by
          cases x with
          | inl _ => exact (hx rfl).elim
          | inr _ => rfl }
    have hsubL : σ.subtypePerm hpres = eL.permCongr (finRotate m) := by
      ext ⟨x, hx⟩
      cases x with
      | inl a => rfl
      | inr _ => cases hx
    have hsubR : σ.subtypePerm (fun x ↦ not_congr (hpres x)) =
        eR.permCongr (permOfLengths ms) := by
      ext ⟨x, hx⟩
      cases x with
      | inl _ => exact (hx rfl).elim
      | inr b => rfl
    rw [hsubL, hsubR, Equiv.Perm.fullCycleType_permCongr, Equiv.Perm.fullCycleType_permCongr,
      fullCycleType_finRotate hm, ih hms]
    simp

/-- The canonical disjoint-cycle permutation `permOfPartition μ` has full cycle type `μ.parts`. -/
@[simp]
theorem fullCycleType_permOfPartition {n : ℕ} (μ : n.Partition) :
    (permOfPartition μ).fullCycleType = μ.parts := by
  rw [permOfPartition_def, Equiv.Perm.fullCycleType_permCongr,
    fullCycleType_permOfLengths (fun m hm ↦ pos_of_mem_sortedParts μ hm), ofList_sortedParts]

@[simp]
theorem parts_partition_permOfPartition {n : ℕ} (μ : n.Partition) :
    (permOfPartition μ).partition.parts = μ.parts := by
  rw [← Equiv.Perm.fullCycleType_def, fullCycleType_permOfPartition]

/-- Transporting `(permOfPartition μ).partition` along `Fintype.card_fin n` recovers `μ`. -/
@[simp]
theorem partition_permOfPartition {n : ℕ} (μ : n.Partition) :
    Fintype.card_fin n ▸ (permOfPartition μ).partition = μ := by
  apply Nat.Partition.ext
  have hcast : ∀ {a b : ℕ} (h : a = b) (p : a.Partition), (h ▸ p).parts = p.parts := by
    rintro a _ rfl p; rfl
  rw [hcast, parts_partition_permOfPartition]

@[simp]
theorem cycleCountOfLength_permOfPartition {n : ℕ} (μ : n.Partition) (k : ℕ) :
    cycleCountOfLength (permOfPartition μ) k = μ.parts.count k := by
  rw [cycleCountOfLength_def, fullCycleType_permOfPartition]

/-- Two permutations of a finite type are conjugate if and only if they have the same full cycle
type. -/
theorem isConj_iff_fullCycleType_eq {α : Type*} [Fintype α] [DecidableEq α]
    {σ τ : Equiv.Perm α} :
    IsConj σ τ ↔ σ.fullCycleType = τ.fullCycleType := by
  refine ⟨Equiv.Perm.fullCycleType_eq_of_isConj, fun h ↦ ?_⟩
  rw [Equiv.Perm.isConj_iff_cycleType_eq, ← Equiv.Perm.filter_fullCycleType_eq_cycleType,
    ← Equiv.Perm.filter_fullCycleType_eq_cycleType, h]

/-- Membership in `conjClassOfPartition μ` is equivalent to being conjugate in `S_n` to
`permOfPartition μ`. -/
theorem mem_conjClassOfPartition_iff_isConj {n : ℕ} (μ : n.Partition)
    (σ : Equiv.Perm (Fin n)) :
    σ ∈ conjClassOfPartition μ ↔ IsConj (permOfPartition μ) σ := by
  rw [mem_conjClassOfPartition_iff, isConj_iff_fullCycleType_eq, fullCycleType_permOfPartition,
    eq_comm]

/-- Partition of `n` determined by the full cycle type of `σ ∈ S_n`. -/
def partitionOfPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : n.Partition where
  parts := σ.fullCycleType
  parts_pos hn := Equiv.Perm.pos_of_mem_fullCycleType hn
  parts_sum := by rw [Equiv.Perm.sum_fullCycleType, Fintype.card_fin]

@[simp]
theorem partitionOfPerm_parts {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (partitionOfPerm σ).parts = σ.fullCycleType := by rfl

@[simp]
theorem partitionOfPerm_permOfPartition {n : ℕ} (μ : n.Partition) :
    partitionOfPerm (permOfPartition μ) = μ :=
  Nat.Partition.ext (fullCycleType_permOfPartition μ)

/-- Explicit bijection between the conjugacy classes of `S_n` and the partitions of `n`. -/
noncomputable def conjClassesPermEquivPartition (n : ℕ) :
    ConjClasses (Equiv.Perm (Fin n)) ≃ n.Partition where
  toFun := Quotient.lift partitionOfPerm fun _ _ h ↦
    Nat.Partition.ext (Equiv.Perm.fullCycleType_eq_of_isConj h)
  invFun μ := ConjClasses.mk (permOfPartition μ)
  left_inv c := by
    induction c using Quotient.inductionOn' with | _ σ =>
    change ConjClasses.mk (permOfPartition (partitionOfPerm σ)) = ConjClasses.mk σ
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_fullCycleType_eq,
      fullCycleType_permOfPartition, partitionOfPerm_parts]
  right_inv μ := partitionOfPerm_permOfPartition μ

private lemma conjClassOfPartition_eq_filter_cycleType {n : ℕ} (μ : n.Partition) :
    conjClassOfPartition μ =
      Finset.univ.filter (fun g : Equiv.Perm (Fin n) ↦
        g.cycleType = μ.parts.filter (fun k ↦ 2 ≤ k)) := by
  ext g
  simp only [mem_conjClassOfPartition_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hg
    rw [← Equiv.Perm.filter_fullCycleType_eq_cycleType, hg]
  · intro hg
    have hperm : (permOfPartition μ).cycleType = μ.parts.filter (fun k ↦ 2 ≤ k) := by
      rw [← Equiv.Perm.filter_fullCycleType_eq_cycleType, fullCycleType_permOfPartition]
    have hconj : IsConj g (permOfPartition μ) :=
      Equiv.Perm.isConj_iff_cycleType_eq.mpr (hg.trans hperm.symm)
    rw [Equiv.Perm.fullCycleType_eq_of_isConj hconj, fullCycleType_permOfPartition]

private lemma mathlib_cycleType_denom_eq_partitionDenom {n : ℕ} (μ : n.Partition) :
    ((n - (μ.parts.filter (fun k ↦ 2 ≤ k)).sum).factorial *
        (μ.parts.filter (fun k ↦ 2 ≤ k)).prod *
        ∏ k ∈ (μ.parts.filter (fun k ↦ 2 ≤ k)).toFinset,
          ((μ.parts.filter (fun k ↦ 2 ≤ k)).count k).factorial) =
      partitionDenom μ := by
  rcases n with _ | n
  · simp [partitionDenom_def]
  · set m : Multiset ℕ := μ.parts.filter (fun k ↦ 2 ≤ k)
    have hm_sub : m.toFinset ⊆ Finset.Icc 2 (n + 1) := by
      intro k hk
      rw [Multiset.mem_toFinset] at hk
      exact Finset.mem_Icc.mpr ⟨(Multiset.mem_filter.mp hk).2,
        Nat.Partition.le_of_mem_parts (Multiset.mem_of_mem_filter hk)⟩
    have hm_count : ∀ k ∈ Finset.Icc 2 (n + 1), m.count k = μ.parts.count k := fun k hk ↦
      Multiset.count_filter_of_pos (Finset.mem_Icc.mp hk).1
    have hcount1 : (n + 1) - m.sum = μ.parts.count 1 := by
      have hm_cyc : (permOfPartition μ).cycleType = m := by
        rw [← Equiv.Perm.filter_fullCycleType_eq_cycleType, fullCycleType_permOfPartition]
      have hc := Equiv.Perm.count_one_fullCycleType (permOfPartition μ)
      rw [fullCycleType_permOfPartition, Fintype.card_fin, ← Equiv.Perm.sum_cycleType,
        hm_cyc] at hc
      exact hc.symm
    have hprod_pow : m.prod = ∏ k ∈ Finset.Icc 2 (n + 1), k ^ (μ.parts.count k) := by
      rw [Finset.prod_multiset_count_of_subset m (Finset.Icc 2 (n + 1)) hm_sub]
      exact Finset.prod_congr rfl fun k hk ↦ by rw [hm_count k hk]
    have hprod_fac : (∏ k ∈ m.toFinset, (m.count k).factorial) =
        ∏ k ∈ Finset.Icc 2 (n + 1), (μ.parts.count k).factorial := by
      rw [Finset.prod_subset hm_sub]
      · exact Finset.prod_congr rfl fun k hk ↦ by rw [hm_count k hk]
      · intro k _ hnot
        have hc0 : m.count k = 0 := Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hnot)
        simp [hc0]
    have hIcc : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1_notMem : (1 : ℕ) ∉ Finset.Icc 2 (n + 1) := by simp [Finset.mem_Icc]
    rw [hcount1, hprod_pow, hprod_fac, partitionDenom_def, hIcc, Finset.prod_insert h1_notMem,
      Finset.prod_mul_distrib]
    simp [mul_assoc, mul_comm]

/-- Conjugacy-class cardinality identity `c(μ) * d(μ) = n!` for any partition `μ` of `n`. -/
theorem card_conjClassOfPartition_mul_eq {n : ℕ} (μ : n.Partition) :
    (conjClassOfPartition μ).card * partitionDenom μ = n.factorial := by
  let m : Multiset ℕ := μ.parts.filter (fun k ↦ 2 ≤ k)
  have hm_cond : m.sum ≤ Fintype.card (Fin n) ∧ ∀ a ∈ m, 2 ≤ a := by
    refine ⟨?_, fun a ha ↦ (Multiset.mem_filter.mp ha).2⟩
    rw [Fintype.card_fin, ← μ.parts_sum]
    conv_rhs => rw [← Multiset.filter_add_not (fun k ↦ 2 ≤ k) μ.parts, Multiset.sum_add]
    exact Nat.le_add_right _ _
  have hcard := Equiv.Perm.card_of_cycleType_mul_eq (Fin n) m
  rw [ite_eq_left_iff.mpr fun h ↦ (h hm_cond).elim, Fintype.card_fin] at hcard
  have hset : ({g : Equiv.Perm (Fin n) | g.cycleType = m} : Finset (Equiv.Perm (Fin n))) =
      conjClassOfPartition μ := (conjClassOfPartition_eq_filter_cycleType μ).symm
  rw [hset, mathlib_cycleType_denom_eq_partitionDenom μ] at hcard
  exact hcard

/-- Explicit conjugacy-class size formula `c(μ) = n! / d(μ)`. -/
theorem card_conjClassOfPartition {n : ℕ} (μ : n.Partition) :
    (conjClassOfPartition μ).card = n.factorial / partitionDenom μ := by
  rw [← card_conjClassOfPartition_mul_eq μ, Nat.mul_div_cancel _ (partitionDenom_pos μ)]

end PartitionConjugacy

/-! ### 4. Base cases and the general partition-indexed counting formula -/

section MainCountingFormula

/-- Over any field `F`, there is a unique `0`-dimensional idempotent evolution algebra up to
isomorphism (`numIsoClasses 0 F = 1`). -/
theorem numIsoClasses_zero (F : Type u) [Field F] : numIsoClasses 0 F = 1 := by
  rw [numIsoClasses_eq_card_orbits]
  have hsub : Subsingleton (GL (Fin 0) F) :=
    ⟨fun A B ↦ Units.ext <| Matrix.ext fun i ↦ i.elim0⟩
  have hunique :
      Unique (MulAction.orbitRel.Quotient (MonomialSemidirect 0 F)ᵐᵒᵖ (GL (Fin 0) F)) :=
    { default := Quotient.mk'' 1
      uniq := fun q ↦ by
        induction q using Quotient.inductionOn' with | _ A =>
        rw [Subsingleton.elim A 1] }
  exact Nat.card_unique

/-- Over any field `F`, there is a unique `1`-dimensional idempotent evolution algebra up to
isomorphism (`numIsoClasses 1 F = 1`). -/
theorem numIsoClasses_one (F : Type u) [Field F] : numIsoClasses 1 F = 1 := by
  rw [numIsoClasses_eq_card_orbits]
  have htrans : ∀ A : GL (Fin 1) F,
      MulAction.orbitRel (MonomialSemidirect 1 F)ᵐᵒᵖ (GL (Fin 1) F) A 1 := fun A ↦ by
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    have hmul : A.val 0 0 * (A⁻¹ : GL (Fin 1) F).val 0 0 = 1 := by
      have h1 := congrArg (fun M : Matrix (Fin 1) (Fin 1) F ↦ M 0 0) A.val_inv
      simpa [Matrix.mul_apply, Matrix.one_apply] using h1
    let u : Fˣ := ⟨A.val 0 0, (A⁻¹ : GL (Fin 1) F).val 0 0, hmul, by rw [mul_comm]; exact hmul⟩
    refine ⟨MulOpposite.op (monomialElem 1 fun _ ↦ u), Units.ext ?_⟩
    ext i j
    fin_cases i
    fin_cases j
    rw [op_monomialElem_smul_apply]
    simp only [Equiv.Perm.one_apply, Units.val_one, Matrix.one_apply, ↓reduceIte, mul_one]
    calc ((u⁻¹ : Fˣ) : F) * ((u : F) ^ 2) = (((u⁻¹ : Fˣ) : F) * (u : F)) * (u : F) := by ring
      _ = A.val 0 0 := by simp [u]
  have hunique :
      Unique (MulAction.orbitRel.Quotient (MonomialSemidirect 1 F)ᵐᵒᵖ (GL (Fin 1) F)) :=
    { default := Quotient.mk'' 1
      uniq := fun q ↦ by
        induction q using Quotient.inductionOn' with | _ A =>
        exact Quotient.sound' (htrans A) }
  exact Nat.card_unique

/-- Denominator-cleared Burnside partition formula `(q - 1)^n * \mathcal{N}(n, F) =
∑_{μ ∈ \mathcal{P}(n)} B(μ)` over any finite field `F` and any `n : ℕ`. -/
theorem card_units_pow_mul_numIsoClasses_eq_sum_partitionContribution
    (n : ℕ) (F : Type u) [Field F] [Fintype F] :
    ((Fintype.card F - 1 : ℚ) ^ n) * (numIsoClasses n F : ℚ) =
      ∑ μ : n.Partition, partitionContribution F μ := by
  classical
  have hburn : Nat.card (MonomialSemidirect n F) * numIsoClasses n F =
      ∑ σ : Equiv.Perm (Fin n), ∑ t : Fin n → Fˣ,
        Nat.card (MulAction.fixedBy (GL (Fin n) F) (MulOpposite.op (monomialElem σ t))) := by
    rw [mul_comm, numIsoClasses_eq_card_orbits, sum_card_fixedBy_monomialSemidirect]
  have hfib : (∑ σ : Equiv.Perm (Fin n), ∑ t : Fin n → Fˣ,
        Nat.card (MulAction.fixedBy (GL (Fin n) F) (MulOpposite.op (monomialElem σ t)))) =
      ∑ μ : n.Partition, (conjClassOfPartition μ).card *
        ∑ t : Fin n → Fˣ, fixedMatrixCount F μ t := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := partitionOfPerm)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hfilter : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ partitionOfPerm σ = μ) =
        conjClassOfPartition μ := by
      ext σ
      simp [Nat.Partition.ext_iff, mem_conjClassOfPartition_iff]
    rw [hfilter]
    have hconst : ∀ σ ∈ conjClassOfPartition μ,
        (∑ t : Fin n → Fˣ, Nat.card (MulAction.fixedBy (GL (Fin n) F)
          (MulOpposite.op (monomialElem σ t)))) =
        ∑ t : Fin n → Fˣ, fixedMatrixCount F μ t := fun σ hσ ↦ by
      have hconj : IsConj σ (permOfPartition μ) :=
        ((mem_conjClassOfPartition_iff_isConj μ σ).mp hσ).symm
      rw [sum_card_fixedBy_eq_of_isConj hconj]
      exact Finset.sum_congr rfl fun t _ ↦ (fixedMatrixCount_def F μ t).symm
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  rw [card_monomialSemidirect, hfib] at hburn
  have hrat : ((n.factorial : ℚ) * ((Fintype.card F - 1 : ℚ) ^ n)) * (numIsoClasses n F : ℚ) =
      ∑ μ : n.Partition, ((conjClassOfPartition μ).card : ℚ) *
        ∑ t : Fin n → Fˣ, (fixedMatrixCount F μ t : ℚ) := by
    have hsub : ((Fintype.card F - 1 : ℕ) : ℚ) = (Fintype.card F : ℚ) - 1 :=
      Nat.cast_sub Fintype.card_pos
    rw [← hsub]
    exact_mod_cast hburn
  have hterm : ∀ μ : n.Partition,
      ((conjClassOfPartition μ).card : ℚ) * (∑ t : Fin n → Fˣ, (fixedMatrixCount F μ t : ℚ)) =
        (n.factorial : ℚ) * partitionContribution F μ := fun μ ↦ by
    have hd : (partitionDenom μ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (partitionDenom_pos μ).ne'
    have hc : ((conjClassOfPartition μ).card : ℚ) * (partitionDenom μ : ℚ) =
        (n.factorial : ℚ) := by
      exact_mod_cast card_conjClassOfPartition_mul_eq μ
    rw [partitionContribution_eq_sum, mul_div_assoc', eq_div_iff hd]
    calc ((conjClassOfPartition μ).card : ℚ) *
          (∑ t : Fin n → Fˣ, (fixedMatrixCount F μ t : ℚ)) * (partitionDenom μ : ℚ)
        = (((conjClassOfPartition μ).card : ℚ) * (partitionDenom μ : ℚ)) *
            (∑ t : Fin n → Fˣ, (fixedMatrixCount F μ t : ℚ)) := by ring
      _ = (n.factorial : ℚ) * ∑ t : Fin n → Fˣ, (fixedMatrixCount F μ t : ℚ) := by rw [hc]
  simp_rw [hterm, ← Finset.mul_sum] at hrat
  have hnfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_left_cancel₀ hnfac (by linear_combination hrat)

/-- **Partition-indexed Burnside counting formula**: over any finite field `F` of size `q` and any
dimension `n : ℕ`, the number `numIsoClasses n F` of isomorphism classes of `n`-dimensional
idempotent evolution algebras over `F` satisfies
`\mathcal{N}(n, F) = (∑_{μ ∈ \mathcal{P}(n)} B(μ)) / (q - 1)^n`. -/
theorem numIsoClasses_eq_sum_partitionContribution
    (n : ℕ) (F : Type u) [Field F] [Fintype F] :
    (numIsoClasses n F : ℚ) =
      (∑ μ : n.Partition, partitionContribution F μ) / ((Fintype.card F - 1 : ℚ) ^ n) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hqm1 : (Fintype.card F - 1 : ℚ) ≠ 0 := by
    have hgt : (1 : ℚ) < (Fintype.card F : ℚ) := by exact_mod_cast hq
    linarith
  have hpow : ((Fintype.card F - 1 : ℚ) ^ n) ≠ 0 := pow_ne_zero n hqm1
  rw [eq_div_iff hpow, mul_comm]
  exact card_units_pow_mul_numIsoClasses_eq_sum_partitionContribution n F

/-- Direct verification that the right-hand side of the partition counting formula equals `1` in
dimension `n = 1`. -/
theorem sum_partitionContribution_one (F : Type u) [Field F] [Fintype F] :
    (∑ μ : (1 : ℕ).Partition, partitionContribution F μ) /
      ((Fintype.card F - 1 : ℚ) ^ 1) = 1 := by
  rw [← numIsoClasses_eq_sum_partitionContribution 1 F, numIsoClasses_one, Nat.cast_one]

end MainCountingFormula

end Papers.arxiv_2310_12368

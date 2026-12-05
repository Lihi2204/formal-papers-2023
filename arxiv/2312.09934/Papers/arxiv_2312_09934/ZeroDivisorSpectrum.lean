module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnat Masalkar, Anil Khairnar, Anita
   Lande, Lata Kadam, "On spectrum of the zero-divisor graph of matrix ring", arXiv:2312.09934,
   https://arxiv.org/abs/2312.09934. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09934.Defs
public import Mathlib.Data.ZMod.Basic

import Papers.arxiv_2312_09934.FullGraphSpectrum
import Mathlib.Tactic

/-!
# Generalized-Join Decomposition and Spectrum of `Γ(M_2(F))` (`arXiv:2312.09934` §3.1)

This module formalizes the first part of Section 3 of Masalkar–Khairnar–Lande–Kadam,
*"On spectrum of the zero-divisor graph of matrix ring"* (`arXiv:2312.09934v1`, lines 504–591):

1. **Generalized-join decomposition**: establishes the explicit
   bijection `rankOneUnitsEquiv` identifying `Z₂*(M_2(F))` with `(ℙ¹(F) × ℙ¹(F)) × Fˣ`, proves
   that two-sided unit equivalence `~` corresponds to equality of projective rank-one coordinates
   `(p, q) ∈ ℙ¹(F) × ℙ¹(F)`, shows every equivalence class `[x]` has cardinality
   `n = fieldOrderPred F` and induces `⊤` on nilpotent classes (`x.1 = x.2`) and `⊥` on
   idempotent classes (`x.1 ≠ x.2`), and constructs the graph isomorphism
   `noncommZeroDivisorGraphProjLineSubstIso` decomposing `Γ(M_2(F))` as a `projLineGraph F`-join.
2. **Cardoso generalized-join spectral theorem**: proves the adjacency
   and Laplacian eigenvalue multiset formulas of Cardoso–Freitas–Martins–Robbiano (Theorem 5)
   from `SimpleGraph.roots_charpoly_adjMatrix_subst` and
   `SimpleGraph.roots_charpoly_lapMatrix_subst`, together with the concrete `K_3` witness refuting
   Cardoso's misprinted `+` sign in the Laplacian quotient.
3. **Adjacency spectrum of `Γ(M_2(F))` (Section 3 Corollary)**: proves the exact characteristic
   polynomial and eigenvalue multiset factorization of `Γ(M_2(F))` with quotient
   `(n - 1) D_nilp + n A(H)`, its `n = 1` specialization on `ℤ_2`, and counterexamples on
   `ℤ_2` and `ℤ_3` disproving the paper's unscaled `σ(T + A(H))` formula.

## Main declarations

- `rankOneUnitsEquiv`, `twoSidedUnitRel_units_smul_rankOneMat_iff`, `projLineUnitClassEquiv`
- `card_twoSidedUnitClassFiber`, `twoSidedUnitClassFiber_induce_nilpotent`,
  `twoSidedUnitClassFiber_induce_idempotent`, `noncommZeroDivisorGraphProjLineSubstIso`,
  `unitClassQuotientGraphIsoProjLineGraph`
- `cardoso_generalizedJoin_adjSpectrum`, `cardoso_generalizedJoin_lapSpectrum`,
  `cardoso_laplacian_plus_sign_counterexample`
- `charpoly_adjMatrix_noncommZeroDivisorGraph`, `roots_charpoly_adjMatrix_noncommZeroDivisorGraph`,
  `charpoly_adjMatrix_noncommZeroDivisorGraph_zmod_two`,
  `charpoly_adjMatrix_noncommZeroDivisorGraph_zmod_two_eq_example`,
  `counterexample_unscaled_quotient_zmod_two`, `counterexample_unscaled_quotient_zmod_three`

## Source correspondence

Corresponds to Section 3 of `Spectra_paper_cco.tex`
(`arXiv:2312.09934v1`):
- `\label{proposition2.66}` (lines 520–535): `rankOneUnitsEquiv`,
  `twoSidedUnitRel_units_smul_rankOneMat_iff`, `card_twoSidedUnitClassFiber`,
  `twoSidedUnitClassFiber_induce_nilpotent`, `twoSidedUnitClassFiber_induce_idempotent`,
  `noncommZeroDivisorGraphProjLineSubstIso`, `unitClassQuotientGraphIsoProjLineGraph`.
- `\label{proposition2.5}` (lines 537–552): `cardoso_generalizedJoin_adjSpectrum`,
  `cardoso_generalizedJoin_lapSpectrum`, `cardoso_laplacian_plus_sign_counterexample`.
- Section 3 Corollary (lines 555–591): `charpoly_adjMatrix_noncommZeroDivisorGraph`,
  `roots_charpoly_adjMatrix_noncommZeroDivisorGraph`,
  `charpoly_adjMatrix_noncommZeroDivisorGraph_zmod_two`,
  `charpoly_adjMatrix_noncommZeroDivisorGraph_zmod_two_eq_example`,
  `counterexample_unscaled_quotient_zmod_two`, `counterexample_unscaled_quotient_zmod_three`.

## Formalization Notes

1. In `\label{proposition2.5}` (`Spectra_paper_cco.tex` line 550), Cardoso's Laplacian quotient
   is misprinted with `+` (`Q + √R A(H) √R`) instead of `-` (`Q - √R A(H) √R`), refutable on
   `K_3` with `1`-vertex fibers (`det = 4 ≠ 0`).
2. In the Section 3 Corollary (lines 558 and 588), the unscaled matrix `T + A(H)` omits the
   fiber-size scaling `(n - 1) D_nilp + n A(H)` and drops the two nilpotent classes `M, N`,
   failing on `ℤ_2` (`trace = 1 ≠ 0`) and `ℤ_3` (`λ_max ≥ 55/4 > 8`).
-/

namespace Papers.arxiv_2312_09934

public section

open PaperLib
open scoped Matrix Polynomial
/-! ### 1. Projective Rank-One Unit Parametrization & Generalized Join
-/

section GeneralizedJoinDecomposition

private lemma exists_units_smul_rankOneMat {F : Type*} [Field F]
    {A : Matrix (Fin 2) (Fin 2) F}
    (hA : A ∈ Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F)) :
    ∃ (x : Option F × Option F) (u : Fˣ), u.1 • rankOneMat x.1 x.2 = A := by
  rw [Matrix.mem_nonZeroTwoSidedZeroDivisors_iff, Matrix.det_fin_two, sub_eq_zero] at hA
  rcases hA with ⟨hAne, hdet⟩
  by_cases h01 : A 0 1 = 0
  · by_cases h00 : A 0 0 = 0
    · by_cases h11 : A 1 1 = 0
      · have h10 : A 1 0 ≠ 0 := by
          intro h10
          apply hAne
          ext r c; fin_cases r <;> fin_cases c <;> simp [h00, h01, h10, h11]
        refine ⟨(none, none), Units.mk0 (A 1 0) h10, ?_⟩
        ext r c; fin_cases r <;> fin_cases c <;> simp [h00, h01, h11]
      · refine ⟨(none, some (-(A 1 0 / A 1 1))), Units.mk0 (A 1 1) h11, ?_⟩
        ext r c
        fin_cases r <;> fin_cases c
        · simp [h00]
        · simp [h01]
        · simp only [Fin.isValue, Units.val_mk0, Fin.mk_one, Fin.zero_eta, Matrix.smul_apply,
            rankOneMat_apply, projColVec_none, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            projRowVec_some, neg_neg, Matrix.cons_val_zero, one_mul, smul_eq_mul]
          exact mul_div_cancel₀ _ h11
        · simp
    · have h11 : A 1 1 = 0 := by
        rw [h01, zero_mul, mul_eq_zero] at hdet
        exact hdet.resolve_left h00
      refine ⟨(some (A 1 0 / A 0 0), none), Units.mk0 (A 0 0) h00, ?_⟩
      ext r c
      fin_cases r <;> fin_cases c
      · simp
      · simp [h01]
      · simp only [Fin.isValue, Units.val_mk0, Fin.mk_one, Fin.zero_eta, Matrix.smul_apply,
          rankOneMat_apply, projColVec_some, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          projRowVec_none, Matrix.cons_val_zero, mul_one, smul_eq_mul]
        exact mul_div_cancel₀ _ h00
      · simp [h11]
  · refine ⟨(some (A 1 1 / A 0 1), some (-(A 0 0 / A 0 1))), Units.mk0 (A 0 1) h01, ?_⟩
    ext r c
    fin_cases r <;> fin_cases c
    · simp only [Fin.isValue, Units.val_mk0, Fin.zero_eta, Matrix.smul_apply, rankOneMat_apply,
        projColVec_some, Matrix.cons_val_zero, projRowVec_some, neg_neg, one_mul, smul_eq_mul]
      exact mul_div_cancel₀ _ h01
    · simp
    · simp only [Fin.isValue, Units.val_mk0, Fin.mk_one, Fin.zero_eta, Matrix.smul_apply,
        rankOneMat_apply, projColVec_some, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        projRowVec_some, neg_neg, Matrix.cons_val_zero, smul_eq_mul]
      calc
        A 0 1 * (A 1 1 / A 0 1 * (A 0 0 / A 0 1))
            = (A 0 0 * A 1 1) / A 0 1 := by field_simp [h01]
        _ = (A 0 1 * A 1 0) / A 0 1 := by rw [hdet]
        _ = A 1 0 := mul_div_cancel_left₀ _ h01
    · simp only [Fin.isValue, Units.val_mk0, Fin.mk_one, Matrix.smul_apply, rankOneMat_apply,
        projColVec_some, Matrix.cons_val_one, Matrix.cons_val_fin_one, projRowVec_some, mul_one,
        smul_eq_mul]
      exact mul_div_cancel₀ _ h01

private lemma units_smul_rankOneMat_injective {F : Type*} [Field F] :
    Function.Injective (fun p : (Option F × Option F) × Fˣ ↦ p.2.1 • rankOneMat p.1.1 p.1.2) := by
  rintro ⟨⟨p₁, q₁⟩, u₁⟩ ⟨⟨p₂, q₂⟩, u₂⟩ h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  cases p₁ <;> cases q₁ <;> cases p₂ <;> cases q₂ <;>
    simp only [Matrix.smul_apply, rankOneMat_apply, projColVec_none, projColVec_some,
      projRowVec_none, projRowVec_some, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, mul_zero, zero_mul, mul_one, one_mul,
      zero_eq_mul, mul_eq_zero, Units.ne_zero, false_or] at h00 h01 h10 h11
  all_goals
    try exact absurd h00.symm (Units.ne_zero _)
    try exact absurd h01.symm (Units.ne_zero _)
    try exact absurd h11.symm (Units.ne_zero _)
  · obtain rfl := Units.ext h10; rfl
  · obtain rfl := Units.ext h11
    have hy : _ = _ := neg_inj.mp (mul_left_cancel₀ (Units.ne_zero u₁) h10)
    subst hy; rfl
  · obtain rfl := Units.ext h00
    have hx : _ = _ := mul_left_cancel₀ (Units.ne_zero u₁) h10
    subst hx; rfl
  · obtain rfl := Units.ext h01
    have hy : _ = _ := neg_inj.mp (mul_left_cancel₀ (Units.ne_zero u₁) h00)
    have hx : _ = _ := mul_left_cancel₀ (Units.ne_zero u₁) h11
    subst hx; subst hy; rfl

/-- Explicit bijection between `(ℙ¹(F) × ℙ¹(F)) × Fˣ` and `Z₂*(M_2(F))` sending
`((p, q), u)` to `u • X_{p,q}`. -/
noncomputable def rankOneUnitsEquiv (F : Type*) [Field F] :
    (Option F × Option F) × Fˣ ≃
      Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F) :=
  Equiv.ofBijective
    (fun p ↦ ⟨p.2.1 • rankOneMat p.1.1 p.1.2, by
      rw [Matrix.mem_nonZeroTwoSidedZeroDivisors_iff, Matrix.det_smul, rankOneMat_det, mul_zero]
      refine ⟨?_, rfl⟩
      rw [smul_ne_zero_iff]
      exact ⟨Units.ne_zero p.2, rankOneMat_ne_zero p.1.1 p.1.2⟩⟩)
    ⟨fun a b h ↦ units_smul_rankOneMat_injective (congrArg Subtype.val h),
      fun A ↦ by
        obtain ⟨x, u, hu⟩ := exists_units_smul_rankOneMat A.2
        exact ⟨⟨x, u⟩, Subtype.ext hu⟩⟩

@[simp] theorem coe_rankOneUnitsEquiv_apply {F : Type*} [Field F]
    (p : (Option F × Option F) × Fˣ) :
    (rankOneUnitsEquiv F p : Matrix (Fin 2) (Fin 2) F) = p.2.1 • rankOneMat p.1.1 p.1.2 := by
  rfl

private def scalarMatrixUnit {F : Type*} [Field F] (u : Fˣ) :
    (Matrix (Fin 2) (Fin 2) F)ˣ where
  val := Matrix.scalar (Fin 2) u.1
  inv := Matrix.scalar (Fin 2) (u⁻¹).1
  val_inv := by
    rw [← map_mul, Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero u), map_one]
  inv_val := by
    rw [← map_mul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ (Units.ne_zero u), map_one]

private lemma twoSidedUnitRel_units_smul {F : Type*} [Field F] (u : Fˣ)
    (A : Matrix (Fin 2) (Fin 2) F) :
    Ring.twoSidedUnitRel (u.1 • A) A := by
  rw [Ring.twoSidedUnitRel_iff]
  refine ⟨⟨scalarMatrixUnit u, ?_⟩, ⟨scalarMatrixUnit u, ?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [scalarMatrixUnit, Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [scalarMatrixUnit, Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- Two elements `u₁ • X_{p₁,q₁}` and `u₂ • X_{p₂,q₂}` of `Z₂*(M_2(F))` are equivalent under
two-sided unit multiplication `~` if and only if `(p₁, q₁) = (p₂, q₂)`. -/
theorem twoSidedUnitRel_units_smul_rankOneMat_iff {F : Type*} [Field F]
    (x y : Option F × Option F) (u v : Fˣ) :
    Ring.twoSidedUnitRel (u.1 • rankOneMat x.1 x.2) (v.1 • rankOneMat y.1 y.2) ↔
      x = y := by
  constructor
  · intro h
    have hxy : Ring.twoSidedUnitRel (rankOneMat x.1 x.2) (rankOneMat y.1 y.2) :=
      Ring.twoSidedUnitRel_trans
        (Ring.twoSidedUnitRel_symm (twoSidedUnitRel_units_smul u _))
        (Ring.twoSidedUnitRel_trans h (twoSidedUnitRel_units_smul v _))
    have hq : x.2 = y.2 := by
      have h0 := (Ring.twoSidedUnitRel_mul_eq_zero_iff hxy
        (Ring.twoSidedUnitRel_refl (rankOneMat x.2 x.2))).mp
        ((rankOneMat_mul_eq_zero_iff x.1 x.2 x.2 x.2).mpr rfl)
      exact (rankOneMat_mul_eq_zero_iff y.1 y.2 x.2 x.2).mp h0
    have hp : x.1 = y.1 := by
      have h0 := (Ring.twoSidedUnitRel_mul_eq_zero_iff
        (Ring.twoSidedUnitRel_refl (rankOneMat x.1 x.1)) hxy).mp
        ((rankOneMat_mul_eq_zero_iff x.1 x.1 x.1 x.2).mpr rfl)
      exact ((rankOneMat_mul_eq_zero_iff x.1 x.1 y.1 y.2).mp h0).symm
    exact Prod.ext hp hq
  · rintro rfl
    exact Ring.twoSidedUnitRel_trans (twoSidedUnitRel_units_smul u _)
      (Ring.twoSidedUnitRel_symm (twoSidedUnitRel_units_smul v _))

/-- Equivalence between `ℙ¹(F) × ℙ¹(F)` and the set of `~`-equivalence classes in `Z₂*(M_2(F))`.
-/
noncomputable def projLineUnitClassEquiv (F : Type*) [Field F] :
    (Option F × Option F) ≃
      Quotient (Ring.twoSidedZeroDivisorSetoid (Matrix (Fin 2) (Fin 2) F)) where
  toFun x := Quotient.mk _ (rankOneUnitsEquiv F ⟨x, 1⟩)
  invFun := Quotient.lift (fun A ↦ ((rankOneUnitsEquiv F).symm A).1) (fun A B h ↦ by
    change (Ring.twoSidedZeroDivisorSetoid (Matrix (Fin 2) (Fin 2) F)).r A B at h
    rw [Ring.twoSidedZeroDivisorSetoid_r_iff] at h
    obtain ⟨⟨x, u⟩, rfl⟩ := (rankOneUnitsEquiv F).surjective A
    obtain ⟨⟨y, v⟩, rfl⟩ := (rankOneUnitsEquiv F).surjective B
    simp only [Equiv.symm_apply_apply]
    exact (twoSidedUnitRel_units_smul_rankOneMat_iff x y u v).mp h)
  left_inv x := by simp
  right_inv c := by
    obtain ⟨A, rfl⟩ := Quotient.exists_rep c
    obtain ⟨⟨x, u⟩, rfl⟩ := (rankOneUnitsEquiv F).surjective A
    simp only [Quotient.lift_mk, Equiv.symm_apply_apply]
    rw [Ring.quotient_mk_twoSidedZeroDivisorSetoid_eq_iff]
    exact (twoSidedUnitRel_units_smul_rankOneMat_iff x x 1 u).mpr rfl

/-- Every `~`-equivalence class fiber `[x]` in `Z₂*(M_2(F))` has cardinality `n = fieldOrderPred F`.
-/
theorem card_twoSidedUnitClassFiber (F : Type*) [Field F] [Fintype F]
    (c : Quotient (Ring.twoSidedZeroDivisorSetoid (Matrix (Fin 2) (Fin 2) F))) :
    Nat.card (SimpleGraph.twoSidedZeroDivisorFiber (Matrix (Fin 2) (Fin 2) F) c) =
      fieldOrderPred F := by
  classical
  let x := (projLineUnitClassEquiv F).symm c
  have hc : projLineUnitClassEquiv F x = c := (projLineUnitClassEquiv F).apply_symm_apply c
  let e : Fˣ ≃ SimpleGraph.twoSidedZeroDivisorFiber (Matrix (Fin 2) (Fin 2) F) c :=
    { toFun := fun u ↦ ⟨rankOneUnitsEquiv F ⟨x, u⟩, by
        rw [SimpleGraph.mem_twoSidedZeroDivisorFiber_iff, ← hc]
        dsimp only [projLineUnitClassEquiv, Equiv.coe_fn_mk]
        rw [Ring.quotient_mk_twoSidedZeroDivisorSetoid_eq_iff]
        exact (twoSidedUnitRel_units_smul_rankOneMat_iff x x u 1).mpr rfl⟩
      invFun := fun A ↦ ((rankOneUnitsEquiv F).symm A.1).2
      left_inv := fun u ↦ by simp
      right_inv := fun ⟨A, hA⟩ ↦ by
        obtain ⟨⟨y, u⟩, rfl⟩ := (rankOneUnitsEquiv F).surjective A
        rw [SimpleGraph.mem_twoSidedZeroDivisorFiber_iff, ← hc] at hA
        dsimp only [projLineUnitClassEquiv, Equiv.coe_fn_mk] at hA
        rw [Ring.quotient_mk_twoSidedZeroDivisorSetoid_eq_iff] at hA
        have hyx : y = x := (twoSidedUnitRel_units_smul_rankOneMat_iff y x u 1).mp hA
        subst hyx
        simp }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_units, fieldOrderPred_def]

/-- **Proposition 2.66 (nilpotent fiber)**: on a nilpotent equivalence
class `x.1 = x.2`, the induced subgraph of `Γ(M_2(F))` on `[x]` is complete (`⊤`). -/
theorem twoSidedUnitClassFiber_induce_nilpotent (F : Type*) [Field F]
    {x : Option F × Option F} (hx : x.1 = x.2) :
    (SimpleGraph.twoSidedZeroDivisorGraph (Matrix (Fin 2) (Fin 2) F)).induce
      (SimpleGraph.twoSidedZeroDivisorFiber (Matrix (Fin 2) (Fin 2) F)
        (projLineUnitClassEquiv F x)) = ⊤ :=
  SimpleGraph.twoSidedZeroDivisorFiber_induce_eq_top_of_sq_eq_zero
    (M := Matrix (Fin 2) (Fin 2) F) (x := rankOneUnitsEquiv F ⟨x, 1⟩)
    (by rw [SimpleGraph.mem_twoSidedZeroDivisorFiber_iff]; rfl)
    (by
      rw [coe_rankOneUnitsEquiv_apply, Units.val_one, one_smul]
      exact (rankOneMat_sq_eq_zero_iff x.1 x.2).mpr hx)

/-- **Proposition 2.66 (idempotent fiber)**: on an idempotent
equivalence class `x.1 ≠ x.2`, the induced subgraph of `Γ(M_2(F))` on `[x]` is edgeless (`⊥`). -/
theorem twoSidedUnitClassFiber_induce_idempotent (F : Type*) [Field F]
    {x : Option F × Option F} (hx : x.1 ≠ x.2) :
    (SimpleGraph.twoSidedZeroDivisorGraph (Matrix (Fin 2) (Fin 2) F)).induce
      (SimpleGraph.twoSidedZeroDivisorFiber (Matrix (Fin 2) (Fin 2) F)
        (projLineUnitClassEquiv F x)) = ⊥ :=
  SimpleGraph.twoSidedZeroDivisorFiber_induce_eq_bot_of_sq_ne_zero
    (M := Matrix (Fin 2) (Fin 2) F) (x := rankOneUnitsEquiv F ⟨x, 1⟩)
    (by rw [SimpleGraph.mem_twoSidedZeroDivisorFiber_iff]; rfl)
    (by
      rw [coe_rankOneUnitsEquiv_apply, Units.val_one, one_smul, ne_eq,
        rankOneMat_sq_eq_zero_iff]
      exact hx)

/-- **Proposition 2.66**: `Γ(M_2(F))` is isomorphic to the
`projLineGraph F`-generalized join of fibers indexed by `x ∈ ℙ¹(F) × ℙ¹(F)`, where each fiber
is `⊤` on nilpotent classes (`x.1 = x.2`) and `⊥` on idempotent classes (`x.1 ≠ x.2`). -/
noncomputable def noncommZeroDivisorGraphProjLineSubstIso (F : Type*) [Field F] [DecidableEq F] :
    SimpleGraph.twoSidedZeroDivisorGraph (Matrix (Fin 2) (Fin 2) F) ≃g
      (projLineGraph F).subst
        (fun x ↦ if x.1 = x.2 then (⊤ : SimpleGraph Fˣ) else ⊥) where
  toEquiv := (rankOneUnitsEquiv F).symm.trans (Equiv.sigmaEquivProd (Option F × Option F) Fˣ).symm
  map_rel_iff' {A B} := by
    obtain ⟨⟨x, u⟩, rfl⟩ := (rankOneUnitsEquiv F).surjective A
    obtain ⟨⟨y, v⟩, rfl⟩ := (rankOneUnitsEquiv F).surjective B
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sigmaEquivProd_symm_apply,
      SimpleGraph.twoSidedZeroDivisorGraph_adj, coe_rankOneUnitsEquiv_apply]
    have hsmul_mul (c d : Fˣ) (M N : Matrix (Fin 2) (Fin 2) F) :
        (c.1 • M) * (d.1 • N) = 0 ↔ M * N = 0 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_eq_zero,
        or_iff_right (mul_ne_zero (Units.ne_zero c) (Units.ne_zero d))]
    by_cases hxy : x = y
    · subst hxy
      rw [SimpleGraph.subst_adj_mk_same]
      have hinj : rankOneUnitsEquiv F (x, u) ≠ rankOneUnitsEquiv F (x, v) ↔ u ≠ v :=
        (rankOneUnitsEquiv F).injective.ne_iff.trans (by simp)
      rw [hinj, hsmul_mul, hsmul_mul, or_self, rankOneMat_sq_eq_zero_iff]
      by_cases hxx : x.1 = x.2 <;> simp [hxx]
    · rw [SimpleGraph.subst_adj_mk_of_ne hxy, projLineGraph_adj, hsmul_mul, hsmul_mul,
        rankOneMat_mul_eq_zero_iff, rankOneMat_mul_eq_zero_iff]
      have hne : rankOneUnitsEquiv F (x, u) ≠ rankOneUnitsEquiv F (y, v) :=
        fun heq ↦ hxy (Prod.mk.inj ((rankOneUnitsEquiv F).injective heq)).1
      simp only [hne, ne_eq, not_false_eq_true, true_and, hxy]
      tauto

/-- Isomorphism between the modular quotient graph `classQuotientGraph F` of `Γ(M_2(F))` modulo
`SimpleGraph.twoSidedZeroDivisorFiber` and `projLineGraph F`. -/
noncomputable def unitClassQuotientGraphIsoProjLineGraph (F : Type*) [Field F] :
    classQuotientGraph F ≃g projLineGraph F where
  toEquiv := (projLineUnitClassEquiv F).symm
  map_rel_iff' {c₁ c₂} := by
    obtain ⟨x, rfl⟩ := (projLineUnitClassEquiv F).surjective c₁
    obtain ⟨y, rfl⟩ := (projLineUnitClassEquiv F).surjective c₂
    simp only [Equiv.symm_apply_apply, classQuotientGraph_adj,
      (projLineUnitClassEquiv F).injective.ne_iff, projLineGraph_adj]
    refine ⟨fun ⟨hne, hxy⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, h⟩ ↦ ⟨hne, ?_⟩⟩
    · refine ⟨rankOneUnitsEquiv F ⟨x, 1⟩, ?_, rankOneUnitsEquiv F ⟨y, 1⟩, ?_, ?_⟩
      · simp [SimpleGraph.mem_twoSidedZeroDivisorFiber_iff, projLineUnitClassEquiv]
      · simp [SimpleGraph.mem_twoSidedZeroDivisorFiber_iff, projLineUnitClassEquiv]
      · rw [SimpleGraph.twoSidedZeroDivisorGraph_adj, coe_rankOneUnitsEquiv_apply,
          coe_rankOneUnitsEquiv_apply, Units.val_one, one_smul, one_smul,
          rankOneMat_mul_eq_zero_iff, rankOneMat_mul_eq_zero_iff]
        refine ⟨fun heq ↦ hne ?_, by tauto⟩
        exact (Prod.mk.inj ((rankOneUnitsEquiv F).injective heq)).1
    · rcases h with ⟨A, hA, B, hB, hadj⟩
      obtain ⟨⟨x', u⟩, rfl⟩ := (rankOneUnitsEquiv F).surjective A
      obtain ⟨⟨y', v⟩, rfl⟩ := (rankOneUnitsEquiv F).surjective B
      rw [SimpleGraph.mem_twoSidedZeroDivisorFiber_iff] at hA hB
      dsimp only [projLineUnitClassEquiv, Equiv.coe_fn_mk] at hA hB
      rw [Ring.quotient_mk_twoSidedZeroDivisorSetoid_eq_iff] at hA hB
      have hxx' : x' = x := (twoSidedUnitRel_units_smul_rankOneMat_iff x' x u 1).mp hA
      have hyy' : y' = y := (twoSidedUnitRel_units_smul_rankOneMat_iff y' y v 1).mp hB
      subst hxx'; subst hyy'
      rw [SimpleGraph.twoSidedZeroDivisorGraph_adj, coe_rankOneUnitsEquiv_apply,
        coe_rankOneUnitsEquiv_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_eq_zero,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_eq_zero,
        or_iff_right (mul_ne_zero (Units.ne_zero u) (Units.ne_zero v)),
        or_iff_right (mul_ne_zero (Units.ne_zero v) (Units.ne_zero u)),
        rankOneMat_mul_eq_zero_iff, rankOneMat_mul_eq_zero_iff] at hadj
      tauto

end GeneralizedJoinDecomposition

/-! ### 2. Cardoso Generalized-Join Spectral Theorem -/

section CardosoTheorem

/-- **Proposition 2.5 (1) (`\label{proposition2.5}`, Cardoso et al. Theorem 5)**: adjacency
spectrum of a `Q`-generalized join `Q.subst H` of finite nonempty `r i`-regular graphs `H i`. -/
theorem cardoso_generalizedJoin_adjSpectrum {I : Type*} [Fintype I] [DecidableEq I]
    {W : I → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [∀ i, Nonempty (W i)]
    (Q : SimpleGraph I) [DecidableRel Q.Adj]
    (H : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (H i).Adj]
    (r : I → ℕ) (hreg : ∀ i, (H i).IsRegularOfDegree (r i)) :
    ((Q.subst H).adjMatrix ℝ).charpoly.roots =
      (Q.cardosoAdjQuotient r (fun i ↦ Fintype.card (W i))).charpoly.roots +
        ∑ i : I, (((H i).adjMatrix ℝ).charpoly.roots.erase (r i : ℝ)) :=
  Q.roots_charpoly_adjMatrix_subst H r hreg

/-- **Proposition 2.5 (2) (`\label{proposition2.5}`, Cardoso et al. Theorem 5, repaired `-` sign)**:
Laplacian spectrum of a `Q`-generalized join `Q.subst H` of finite nonempty graphs `H i`. -/
theorem cardoso_generalizedJoin_lapSpectrum {I : Type*} [Fintype I] [DecidableEq I]
    {W : I → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [∀ i, Nonempty (W i)]
    (Q : SimpleGraph I) [DecidableRel Q.Adj]
    (H : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (H i).Adj] :
    ((Q.subst H).lapMatrix ℝ).charpoly.roots =
      (Q.cardosoLapQuotient (Q.neighborCardSum W) (fun i ↦ Fintype.card (W i))).charpoly.roots +
        ∑ i : I,
          ((((H i).lapMatrix ℝ).charpoly.roots.erase 0).map
            (· + (Q.neighborCardSum W i : ℝ))) :=
  Q.roots_charpoly_lapMatrix_subst H

/-- Counterexample refuting the misprinted `+` sign in Cardoso's Laplacian quotient on `K_3` with
`1`-vertex fibers: `diag(N) + √R A(K_3) √R` has determinant `4 ≠ 0`, whereas `0` is always a
Laplacian eigenvalue (`zero_mem_roots_charpoly_lapMatrix`). -/
theorem cardoso_laplacian_plus_sign_counterexample :
    (Matrix.diagonal (fun i : Fin 3 ↦
        (((SimpleGraph.completeGraph (Fin 3)).neighborCardSum (fun _ ↦ Fin 1) i : ℕ) : ℝ)) +
      Matrix.diagonal (fun _ : Fin 3 ↦ Real.sqrt (1 : ℝ)) *
        (SimpleGraph.completeGraph (Fin 3)).adjMatrix ℝ *
        Matrix.diagonal (fun _ : Fin 3 ↦ Real.sqrt (1 : ℝ))).charpoly ≠
      (((SimpleGraph.completeGraph (Fin 3)).subst
        (fun _ : Fin 3 ↦ (⊤ : SimpleGraph (Fin 1)))).lapMatrix ℝ).charpoly := by
  have h1 := SimpleGraph.det_add_cardosoLapQuotient_completeGraph_fin_three_fin_one_ne_zero
  intro hcp
  have h0 :
      (0 : ℝ) ∈ (((SimpleGraph.completeGraph (Fin 3)).subst
        (fun _ : Fin 3 ↦ (⊤ : SimpleGraph (Fin 1)))).lapMatrix ℝ).charpoly.roots :=
    SimpleGraph.zero_mem_roots_charpoly_lapMatrix _
  rw [← hcp, Polynomial.mem_roots
    (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot.def,
    Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg, Fintype.card_fin] at h0
  linarith

end CardosoTheorem

/-! ### 3. Adjacency Spectrum of `Γ(M_2(F))` & Counterexamples to `σ(T + A(H))` -/

section ZeroDivisorGraphSpectrum

private lemma charpoly_adjMatrix_bot {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableRel (⊥ : SimpleGraph V).Adj] :
    ((⊥ : SimpleGraph V).adjMatrix ℝ).charpoly = Polynomial.X ^ Fintype.card V := by
  have h0 : (⊥ : SimpleGraph V).adjMatrix ℝ = 0 := by ext i j; simp [SimpleGraph.adjMatrix_apply]
  rw [h0, Matrix.charpoly_zero]

private lemma charpoly_adjMatrix_top {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] :
    ((⊤ : SimpleGraph V).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((Fintype.card V - 1 : ℕ) : ℝ)) *
        (Polynomial.X + 1) ^ (Fintype.card V - 1) := by
  let M := (⊤ : SimpleGraph V).adjMatrix ℝ
  let cSub := SimpleGraph.constSubspace V
  let zSub := SimpleGraph.totalZeroSumSubspace V
  have hM1 : M *ᵥ (1 : V → ℝ) = ((Fintype.card V - 1 : ℕ) : ℝ) • 1 := by
    ext u
    simp only [M, Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj,
      ne_eq, Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun v : V ↦ u ≠ v) = Finset.univ.erase u := by
      ext v; simp [ne_comm]
    rw [hfilt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
      nsmul_eq_mul, mul_one]
  have hCInv : ∀ y ∈ cSub, M.mulVecLin y ∈ cSub := by
    intro y hy
    rw [SimpleGraph.mem_constSubspace_iff] at hy ⊢
    intro u v
    have hy_eq : y = y (Classical.arbitrary V) • (1 : V → ℝ) := by
      ext w; simpa using hy w (Classical.arbitrary V)
    rw [Matrix.mulVecLin_apply, hy_eq, Matrix.mulVec_smul, hM1]
    simp
  have hZInv : ∀ y ∈ zSub, M.mulVecLin y ∈ zSub := by
    intro y hy
    rw [SimpleGraph.mem_totalZeroSumSubspace_iff] at hy ⊢
    simp only [Matrix.mulVecLin_apply]
    have h1 : ∑ u : V, (M *ᵥ y) u = (1 : V → ℝ) ⬝ᵥ (M *ᵥ y) := by simp [dotProduct]
    rw [h1, ((⊤ : SimpleGraph V).isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm, hM1,
      dotProduct_smul, smul_eq_mul]
    exact mul_eq_zero_of_right _ (by simpa [dotProduct] using hy)
  have hcompl : IsCompl cSub zSub := by
    constructor
    · rw [Submodule.disjoint_def]
      intro y hyC hyZ
      rw [SimpleGraph.mem_constSubspace_iff] at hyC
      rw [SimpleGraph.mem_totalZeroSumSubspace_iff] at hyZ
      ext u
      have hsum : ∑ v : V, y v = (Fintype.card V : ℝ) * y u := by
        have hc : ∑ v : V, y v = ∑ _v : V, y u := Finset.sum_congr rfl fun v _ ↦ hyC v u
        rw [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      exact (mul_eq_zero.mp (by rw [← hsum, hyZ])).resolve_left hcard
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      let y : V → ℝ := fun _ ↦ (∑ v : V, x v) / (Fintype.card V : ℝ)
      have hy : y ∈ cSub := (SimpleGraph.mem_constSubspace_iff V y).mpr fun _ _ ↦ rfl
      have hz : x - y ∈ zSub := by
        rw [SimpleGraph.mem_totalZeroSumSubspace_iff]
        have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        change ∑ v : V, (x v - (∑ w : V, x w) / (Fintype.card V : ℝ)) = 0
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_div_cancel₀ _ hcard, sub_self]
      rw [show x = y + (x - y) by simp]
      exact Submodule.add_mem_sup hy hz
  have hCRes : M.mulVecLin.restrict (p := cSub) hCInv =
      ((Fintype.card V - 1 : ℕ) : ℝ) • (1 : Module.End ℝ cSub) := by
    ext ⟨y, hy⟩ u
    rw [SimpleGraph.mem_constSubspace_iff] at hy
    have hy_eq : y = y (Classical.arbitrary V) • (1 : V → ℝ) := by
      ext w; simpa using hy w (Classical.arbitrary V)
    simp only [LinearMap.restrict_apply, Matrix.mulVecLin_apply, LinearMap.smul_apply,
      one_apply_eq_self, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [hy_eq, Matrix.mulVec_smul, hM1]
    simp [hy u (Classical.arbitrary V), mul_comm]
  have hZRes : M.mulVecLin.restrict (p := zSub) hZInv =
      (-1 : ℝ) • (1 : Module.End ℝ zSub) := by
    ext ⟨y, hy⟩ u
    rw [SimpleGraph.mem_totalZeroSumSubspace_iff] at hy
    simp only [LinearMap.restrict_apply, Matrix.mulVecLin_apply, LinearMap.smul_apply,
      one_apply_eq_self, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, neg_one_mul]
    change ∑ v : V, M u v * y v = -y u
    have hsplit : ∑ v : V, M u v * y v = M u u * y u + ∑ v ∈ Finset.univ.erase u, M u v * y v :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
    have huu : M u u = 0 := by simp [M, SimpleGraph.adjMatrix_apply]
    have herase : ∑ v ∈ Finset.univ.erase u, M u v * y v = ∑ v ∈ Finset.univ.erase u, y v :=
      Finset.sum_congr rfl fun v hv ↦ by
        simp [M, SimpleGraph.adjMatrix_apply, (Finset.mem_erase.mp hv).1.symm]
    have hy0 : y u + ∑ v ∈ Finset.univ.erase u, y v = 0 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ u)).trans hy
    rw [hsplit, huu, zero_mul, zero_add, herase]
    linarith
  have hdimC : Module.finrank ℝ cSub = 1 := by
    let e : ℝ ≃ₗ[ℝ] cSub :=
      { toFun := fun c ↦ ⟨fun _ ↦ c, (SimpleGraph.mem_constSubspace_iff V _).mpr fun _ _ ↦ rfl⟩
        invFun := fun y ↦ y.1 (Classical.arbitrary V)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun y ↦ Subtype.ext <| funext fun u ↦
          (SimpleGraph.mem_constSubspace_iff V y.1).mp y.2 (Classical.arbitrary V) u }
    rw [← e.finrank_eq, Module.finrank_self]
  have hdimZ : Module.finrank ℝ zSub = Fintype.card V - 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq cSub zSub
    rw [hcompl.codisjoint.eq_top, hcompl.disjoint.eq_bot, finrank_top, finrank_bot,
      Module.finrank_pi, hdimC] at hsum
    omega
  rw [← Matrix.charpoly_mulVecLin M,
    LinearMap.charpoly_eq_mul_of_isCompl_invariant M.mulVecLin hcompl hCInv hZInv,
    hCRes, hZRes, LinearMap.charpoly_smul_one, LinearMap.charpoly_smul_one, hdimC, hdimZ, pow_one,
    map_neg, map_one, sub_neg_eq_add]

private lemma card_diag_projLine (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (Finset.univ.filter fun x : Option F × Option F ↦ x.1 = x.2).card = fieldOrderPred F + 2 := by
  let e : Option F ≃ {x : Option F × Option F // x.1 = x.2} :=
    { toFun := fun p ↦ ⟨(p, p), rfl⟩
      invFun := fun x ↦ x.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨p, q⟩, hpq⟩ ↦ Subtype.ext (Prod.ext rfl hpq) }
  rw [← Fintype.card_subtype, Fintype.card_congr e.symm, Fintype.card_option,
    ← fieldOrderPred_add_one F]

private lemma card_offDiag_projLine (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (Finset.univ.filter fun x : Option F × Option F ↦ ¬ x.1 = x.2).card =
      (fieldOrderPred F + 2) * (fieldOrderPred F + 1) := by
  have htot := Finset.card_filter_add_card_filter_not
    (fun x : Option F × Option F ↦ x.1 = x.2) (s := Finset.univ)
  rw [card_diag_projLine, Finset.card_univ, Fintype.card_prod, Fintype.card_option,
    ← fieldOrderPred_add_one F] at htot
  have h1 : 1 ≤ fieldOrderPred F := one_le_fieldOrderPred F
  have hmul : (fieldOrderPred F + 1 + 1) * (fieldOrderPred F + 1 + 1) =
      (fieldOrderPred F + 2) + (fieldOrderPred F + 2) * (fieldOrderPred F + 1) := by ring
  omega

/-- **Section 3 Corollary (characteristic polynomial, lines 555–591)**: for every finite field `F`
of order `n + 1`, the adjacency characteristic polynomial of `Γ(M_2(F))` equals
`X^{(n+1)(n+2)(n-1)} * (X + 1)^{(n+2)(n-1)} * charpoly((n - 1) • D_nilp + n • A(H))`. -/
theorem charpoly_adjMatrix_noncommZeroDivisorGraph (F : Type*) [Field F] [Fintype F]
    [DecidableEq F]
    [Fintype (Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F))]
    [DecidableRel (SimpleGraph.twoSidedZeroDivisorGraph (Matrix (Fin 2) (Fin 2) F)).Adj] :
    let n := fieldOrderPred F
    ((SimpleGraph.twoSidedZeroDivisorGraph (Matrix (Fin 2) (Fin 2) F)).adjMatrix ℝ).charpoly =
      Polynomial.X ^ ((n + 1) * (n + 2) * (n - 1)) *
        (Polynomial.X + 1) ^ ((n + 2) * (n - 1)) *
        ((n - 1 : ℝ) • diagNilp F + (n : ℝ) • (projLineGraph F).adjMatrix ℝ).charpoly := by
  classical
  intro n
  have hn1 : 1 ≤ n := one_le_fieldOrderPred F
  let Hfib : Option F × Option F → SimpleGraph Fˣ :=
    fun x ↦ if x.1 = x.2 then (⊤ : SimpleGraph Fˣ) else ⊥
  let r : Option F × Option F → ℕ := fun x ↦ if x.1 = x.2 then n - 1 else 0
  have hreg : ∀ x, (Hfib x).IsRegularOfDegree (r x) := by
    intro x
    by_cases hx : x.1 = x.2
    · have hH : Hfib x = ⊤ := by simp [Hfib, hx]
      have hr : r x = n - 1 := by simp [r, hx]
      rw [hr]
      intro u
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hnf : (Hfib x).neighborFinset u = Finset.univ.erase u := by
        ext v
        simp [hH, ne_comm]
      rw [hnf, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
        Fintype.card_units]
      simp [n, fieldOrderPred_def]
    · have hH : Hfib x = ⊥ := by simp [Hfib, hx]
      have hr : r x = 0 := by simp [r, hx]
      rw [hr]
      intro v
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hnf : (Hfib x).neighborFinset v = ∅ := by
        ext w
        simp [hH]
      rw [hnf, Finset.card_empty]
  have hcp := SimpleGraph.charpoly_adjMatrix_subst (projLineGraph F) Hfib r hreg
  have hiso := (noncommZeroDivisorGraphProjLineSubstIso F).charpoly_adjMatrix_eq ℝ
  rw [hiso]
  have hcardU : Fintype.card Fˣ = n := by rw [Fintype.card_units]; simp [n, fieldOrderPred_def]
  have hquot :
      (projLineGraph F).cardosoAdjQuotient r (fun _ ↦ Fintype.card Fˣ) =
        (n - 1 : ℝ) • diagNilp F + (n : ℝ) • (projLineGraph F).adjMatrix ℝ := by
    rw [SimpleGraph.cardosoAdjQuotient_const]
    congr 1
    · ext x y
      by_cases hxy : x = y
      · subst hxy
        by_cases hx : x.1 = x.2
        · simp [r, hx, diagNilp_apply, Nat.cast_sub hn1]
        · simp [r, hx, diagNilp_apply]
      · simp [hxy, diagNilp_apply]
    · simp [hcardU]
  have hprod_lin :
      (∏ x : Option F × Option F, (Polynomial.X - Polynomial.C (r x : ℝ))) =
        (Polynomial.X - Polynomial.C ((n - 1 : ℕ) : ℝ)) ^ (n + 2) *
          Polynomial.X ^ ((n + 2) * (n + 1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun x : Option F × Option F ↦ x.1 = x.2)]
    have h1 :
        (∏ x ∈ Finset.univ.filter (fun x : Option F × Option F ↦ x.1 = x.2),
            (Polynomial.X - Polynomial.C (r x : ℝ))) =
          (Polynomial.X - Polynomial.C ((n - 1 : ℕ) : ℝ)) ^ (n + 2) := by
      have hc :
          (∏ x ∈ Finset.univ.filter (fun x : Option F × Option F ↦ x.1 = x.2),
              (Polynomial.X - Polynomial.C (r x : ℝ))) =
            ∏ _x ∈ Finset.univ.filter (fun x : Option F × Option F ↦ x.1 = x.2),
              (Polynomial.X - Polynomial.C ((n - 1 : ℕ) : ℝ)) :=
        Finset.prod_congr rfl fun x hx ↦ by
          simp [r, (Finset.mem_filter.mp hx).2]
      rw [hc, Finset.prod_const, card_diag_projLine]
    have h2 :
        (∏ x ∈ Finset.univ.filter (fun x : Option F × Option F ↦ ¬ x.1 = x.2),
            (Polynomial.X - Polynomial.C (r x : ℝ))) =
          Polynomial.X ^ ((n + 2) * (n + 1)) := by
      have hc :
          (∏ x ∈ Finset.univ.filter (fun x : Option F × Option F ↦ ¬ x.1 = x.2),
              (Polynomial.X - Polynomial.C (r x : ℝ))) =
            ∏ _x ∈ Finset.univ.filter (fun x : Option F × Option F ↦ ¬ x.1 = x.2), Polynomial.X :=
        Finset.prod_congr rfl fun x hx ↦ by
          simp [r, (Finset.mem_filter.mp hx).2]
      rw [hc, Finset.prod_const, card_offDiag_projLine]
    rw [h1, h2]
  have hprod_fib :
      (∏ x : Option F × Option F, ((Hfib x).adjMatrix ℝ).charpoly) =
        (Polynomial.X - Polynomial.C ((n - 1 : ℕ) : ℝ)) ^ (n + 2) *
          (Polynomial.X + 1) ^ ((n + 2) * (n - 1)) *
          Polynomial.X ^ ((n + 2) * (n + 1) * n) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun x : Option F × Option F ↦ x.1 = x.2)]
    have h1 :
        (∏ x ∈ Finset.univ.filter (fun x : Option F × Option F ↦ x.1 = x.2),
            ((Hfib x).adjMatrix ℝ).charpoly) =
          (Polynomial.X - Polynomial.C ((n - 1 : ℕ) : ℝ)) ^ (n + 2) *
            (Polynomial.X + 1) ^ ((n + 2) * (n - 1)) := by
      have hc :
          (∏ x ∈ Finset.univ.filter (fun x : Option F × Option F ↦ x.1 = x.2),
              ((Hfib x).adjMatrix ℝ).charpoly) =
            ∏ _x ∈ Finset.univ.filter (fun x : Option F × Option F ↦ x.1 = x.2),
              ((Polynomial.X - Polynomial.C ((n - 1 : ℕ) : ℝ)) * (Polynomial.X + 1) ^ (n - 1)) :=
        Finset.prod_congr rfl fun x hx ↦ by
          have hx' : x.1 = x.2 := (Finset.mem_filter.mp hx).2
          have hH : Hfib x = ⊤ := by simp [Hfib, hx']
          have hadj : (Hfib x).adjMatrix ℝ = (⊤ : SimpleGraph Fˣ).adjMatrix ℝ := by
            ext i j; simp [SimpleGraph.adjMatrix_apply, hH]
          rw [hadj]
          simpa [hcardU] using charpoly_adjMatrix_top (V := Fˣ)
      rw [hc, Finset.prod_const, card_diag_projLine, mul_pow, ← pow_mul]
      rw [mul_comm (n - 1) (fieldOrderPred F + 2)]
    have h2 :
        (∏ x ∈ Finset.univ.filter (fun x : Option F × Option F ↦ ¬ x.1 = x.2),
            ((Hfib x).adjMatrix ℝ).charpoly) =
          Polynomial.X ^ ((n + 2) * (n + 1) * n) := by
      have hc :
          (∏ x ∈ Finset.univ.filter (fun x : Option F × Option F ↦ ¬ x.1 = x.2),
              ((Hfib x).adjMatrix ℝ).charpoly) =
            ∏ _x ∈ Finset.univ.filter (fun x : Option F × Option F ↦ ¬ x.1 = x.2),
              (Polynomial.X ^ n) :=
        Finset.prod_congr rfl fun x hx ↦ by
          have hx' : ¬ x.1 = x.2 := (Finset.mem_filter.mp hx).2
          have hH : Hfib x = ⊥ := by simp [Hfib, hx']
          have hadj : (Hfib x).adjMatrix ℝ = (⊥ : SimpleGraph Fˣ).adjMatrix ℝ := by
            ext i j; simp [SimpleGraph.adjMatrix_apply, hH]
          rw [hadj, charpoly_adjMatrix_bot (V := Fˣ), hcardU]
      rw [hc, Finset.prod_const, card_offDiag_projLine, ← pow_mul]
      rw [mul_comm n ((fieldOrderPred F + 2) * (fieldOrderPred F + 1))]
    rw [h1, h2, mul_assoc]
  rw [hquot, hprod_lin, hprod_fib] at hcp
  have hcancel_ne :
      (Polynomial.X - Polynomial.C ((n - 1 : ℕ) : ℝ)) ^ (n + 2) *
        Polynomial.X ^ ((n + 2) * (n + 1)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
      (pow_ne_zero _ Polynomial.X_ne_zero)
  have hexp : (n + 2) * (n + 1) * n = (n + 1) * (n + 2) * (n - 1) + (n + 2) * (n + 1) := by
    zify [hn1]; ring
  apply mul_right_cancel₀ hcancel_ne
  rw [hcp, hexp, pow_add]
  ring

/-- **Section 3 Corollary (eigenvalue multiset)**: multiset of real adjacency eigenvalues of
`Γ(M_2(F))` over a finite field `F` of order `n + 1`. -/
theorem roots_charpoly_adjMatrix_noncommZeroDivisorGraph (F : Type*) [Field F] [Fintype F]
    [DecidableEq F]
    [Fintype (Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F))]
    [DecidableRel (SimpleGraph.twoSidedZeroDivisorGraph (Matrix (Fin 2) (Fin 2) F)).Adj] :
    let n := fieldOrderPred F
    ((SimpleGraph.twoSidedZeroDivisorGraph (Matrix (Fin 2) (Fin 2) F)).adjMatrix ℝ).charpoly.roots =
      Multiset.replicate ((n + 1) * (n + 2) * (n - 1)) 0 +
        Multiset.replicate ((n + 2) * (n - 1)) (-1) +
        ((n - 1 : ℝ) • diagNilp F + (n : ℝ) • (projLineGraph F).adjMatrix ℝ).charpoly.roots := by
  classical
  intro n
  have hcp := charpoly_adjMatrix_noncommZeroDivisorGraph F
  dsimp only at hcp
  have hne1 : Polynomial.X ^ ((n + 1) * (n + 2) * (n - 1)) ≠ (0 : ℝ[X]) :=
    pow_ne_zero _ Polynomial.X_ne_zero
  have hne2 : (Polynomial.X + 1 : ℝ[X]) ^ ((n + 2) * (n - 1)) ≠ 0 :=
    pow_ne_zero _ (by
      have : (Polynomial.X + 1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1 : ℝ) := by simp
      rw [this]; exact Polynomial.X_sub_C_ne_zero _)
  have hne3 :
      ((n - 1 : ℝ) • diagNilp F + (n : ℝ) • (projLineGraph F).adjMatrix ℝ).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  rw [hcp, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hne1 hne2) hne3),
    Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_pow, Polynomial.roots_X,
    Polynomial.roots_pow]
  have hX1 : (Polynomial.X + 1 : ℝ[X]).roots = {-1} := by
    have : (Polynomial.X + 1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1 : ℝ) := by simp
    rw [this, Polynomial.roots_X_sub_C]
  rw [hX1, Multiset.nsmul_singleton, Multiset.nsmul_singleton]

/-- Specialization of the Section 3 Corollary to `F = ℤ_2` (`n = 1`): `Γ(M_2(ℤ_2))` has the
exact same adjacency characteristic polynomial as the quotient graph `projLineGraph (ZMod 2)`. -/
theorem charpoly_adjMatrix_noncommZeroDivisorGraph_zmod_two
    (inst : Fintype
      (Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 2))))
    [DecidableRel (SimpleGraph.twoSidedZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 2))).Adj] :
    ((SimpleGraph.twoSidedZeroDivisorGraph
        (Matrix (Fin 2) (Fin 2) (ZMod 2))).adjMatrix ℝ).charpoly =
      ((projLineGraph (ZMod 2)).adjMatrix ℝ).charpoly := by
  classical
  have hcp := charpoly_adjMatrix_noncommZeroDivisorGraph (ZMod 2)
  have hn : fieldOrderPred (ZMod 2) = 1 := by
    rw [fieldOrderPred_def, ZMod.card]
  rw [hn] at hcp
  simpa using hcp

/-- Explicit factored characteristic polynomial of `Γ(M_2(ℤ_2))` matching Example 2.13:
`(X - 1) * (X ^ 2 - 3 * X - 8) * (X + 2) ^ 2 * (X ^ 2 - 2) ^ 2`. -/
theorem charpoly_adjMatrix_noncommZeroDivisorGraph_zmod_two_eq_example
    (inst : Fintype
      (Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 2))))
    [DecidableRel (SimpleGraph.twoSidedZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 2))).Adj] :
    ((SimpleGraph.twoSidedZeroDivisorGraph
        (Matrix (Fin 2) (Fin 2) (ZMod 2))).adjMatrix ℝ).charpoly =
      (Polynomial.X - 1) * (Polynomial.X ^ 2 - 3 * Polynomial.X - 8) *
        (Polynomial.X + 2) ^ 2 * (Polynomial.X ^ 2 - 2) ^ 2 :=
  (charpoly_adjMatrix_noncommZeroDivisorGraph_zmod_two inst).trans
    charpoly_adjMatrix_projLineGraph_zmod_two

private lemma sum_zmod2 (f : ZMod 2 → ℝ) : ∑ x : ZMod 2, f x = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- **Counterexample 1 to the Section 3 Corollary (`F = ℤ_2`, `n = 1`)**: the paper's unscaled
quotient `T + A(H)` has trace `1`, whereas `A(Γ(M_2(ℤ_2)))` has trace `0`, so
`σ_A(Γ(M_2(ℤ_2))) ≠ σ(T + A(H))`. -/
theorem counterexample_unscaled_quotient_zmod_two
    (inst : Fintype
      (Ring.nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 2))))
    [DecidableRel (SimpleGraph.twoSidedZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 2))).Adj] :
    (diagT (ZMod 2) + (projLineGraph (ZMod 2)).adjMatrix ℝ).charpoly ≠
      ((SimpleGraph.twoSidedZeroDivisorGraph
        (Matrix (Fin 2) (Fin 2) (ZMod 2))).adjMatrix ℝ).charpoly := by
  classical
  have htrT : Matrix.trace (diagT (ZMod 2) + (projLineGraph (ZMod 2)).adjMatrix ℝ) = 1 := by
    rw [Matrix.trace_add, SimpleGraph.trace_adjMatrix ℝ, add_zero]
    simp only [Matrix.trace, Matrix.diag_apply, diagT_apply, Fintype.sum_prod_type,
      Fintype.sum_option, sum_zmod2]
    norm_num
  intro hcp
  rw [charpoly_adjMatrix_noncommZeroDivisorGraph_zmod_two] at hcp
  have htrG :
      Matrix.trace ((projLineGraph (ZMod 2)).adjMatrix ℝ) = 0 :=
    SimpleGraph.trace_adjMatrix ℝ _
  have htr_eq :
      Matrix.trace (diagT (ZMod 2) + (projLineGraph (ZMod 2)).adjMatrix ℝ) =
        Matrix.trace ((projLineGraph (ZMod 2)).adjMatrix ℝ) := by
    rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff, hcp]
  linarith

private lemma rayleigh_le_eigenvalues₀_zero {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) (w : V → ℝ) :
    w ⬝ᵥ (Q *ᵥ w) ≤ hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (w ⬝ᵥ w) := by
  let U : Matrix V V ℝ := hQ.eigenvectorUnitary.1
  let y : V → ℝ := star U *ᵥ w
  have hU_mul_star : U * star U = 1 := Unitary.coe_mul_star_self hQ.eigenvectorUnitary
  have hy_eq_wU : y = w ᵥ* U := by
    dsimp [y]
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mulVec_transpose]
  have hy_norm : y ⬝ᵥ y = w ⬝ᵥ w := by
    calc
      y ⬝ᵥ y = (w ᵥ* U) ⬝ᵥ y := by rw [hy_eq_wU]
      _ = w ⬝ᵥ (U *ᵥ y) := (Matrix.dotProduct_mulVec w U y).symm
      _ = w ⬝ᵥ ((U * star U) *ᵥ w) := by simp only [y, Matrix.mulVec_mulVec]
      _ = w ⬝ᵥ w := by rw [hU_mul_star, Matrix.one_mulVec]
  have hspec : Q = U * Matrix.diagonal (RCLike.ofReal ∘ hQ.eigenvalues) * star U :=
    hQ.spectral_theorem
  have hquad : w ⬝ᵥ (Q *ᵥ w) = ∑ v : V, hQ.eigenvalues v * (y v) ^ 2 := by
    calc
      w ⬝ᵥ (Q *ᵥ w)
          = w ⬝ᵥ (U *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hQ.eigenvalues) *ᵥ y)) := by
              conv_lhs => rw [hspec]
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (w ᵥ* U) ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hQ.eigenvalues) *ᵥ y) :=
              Matrix.dotProduct_mulVec w U _
      _ = y ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hQ.eigenvalues) *ᵥ y) := by rw [hy_eq_wU]
      _ = ∑ v : V, hQ.eigenvalues v * (y v) ^ 2 := by
              simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply,
                RCLike.ofReal_real_eq_id, id_eq]
              refine Finset.sum_congr rfl fun v _ ↦ by ring
  let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have heig_le : ∀ v : V, hQ.eigenvalues v ≤ hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    intro v
    have hv : hQ.eigenvalues v = hQ.eigenvalues₀ (eqv.symm v) := rfl
    rw [hv]
    exact hQ.eigenvalues₀_antitone (Nat.zero_le _)
  calc
    w ⬝ᵥ (Q *ᵥ w) = ∑ v : V, hQ.eigenvalues v * (y v) ^ 2 := hquad
    _ ≤ ∑ v : V, hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (y v) ^ 2 :=
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (heig_le v) (sq_nonneg _)
    _ = hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (y ⬝ᵥ y) := by
          rw [← Finset.mul_sum]; simp [dotProduct, sq]
    _ = hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (w ⬝ᵥ w) := by rw [hy_norm]

/-- **Counterexample 2 to the Section 3 Corollary (`F = ℤ_3`, `n = 2`)**: every eigenvalue of
`T + A(H)` is at most `8`, whereas the true Cardoso quotient `D_nilp + 2 A(H)` has an eigenvalue
at least `55 / 4 > 8`. -/
theorem counterexample_unscaled_quotient_zmod_three :
    (∀ i : Fin (Fintype.card (Option (ZMod 3) × Option (ZMod 3))),
      ((((diagT (ZMod 3) + (projLineGraph (ZMod 3)).adjMatrix ℝ).isHermitian_iff_isSymm.mpr
        (by
          ext x y
          simp only [Matrix.add_apply, diagT_apply, SimpleGraph.adjMatrix_apply, projLineGraph_adj]
          by_cases hxy : x = y <;> simp [hxy, eq_comm, or_comm])).eigenvalues₀ i) ≤ 8)) ∧
    (∃ i : Fin (Fintype.card (Option (ZMod 3) × Option (ZMod 3))),
      (55 / 4 : ℝ) ≤
        ((((2 - 1 : ℝ) • diagNilp (ZMod 3) +
          (2 : ℝ) • (projLineGraph (ZMod 3)).adjMatrix ℝ).isHermitian_iff_isSymm.mpr
          (by
            ext x y
            simp only [Matrix.add_apply, Matrix.smul_apply, diagNilp_apply,
              SimpleGraph.adjMatrix_apply, projLineGraph_adj, smul_eq_mul]
            by_cases hxy : x = y <;> simp [hxy, eq_comm, or_comm])).eigenvalues₀ i)) := by
  let V := Option (ZMod 3) × Option (ZMod 3)
  let hTA : (diagT (ZMod 3) + (projLineGraph (ZMod 3)).adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (by
      ext x y
      simp only [Matrix.add_apply, diagT_apply, SimpleGraph.adjMatrix_apply, projLineGraph_adj]
      by_cases hxy : x = y <;> simp [hxy, eq_comm, or_comm])
  let hQ : ((2 - 1 : ℝ) • diagNilp (ZMod 3) +
      (2 : ℝ) • (projLineGraph (ZMod 3)).adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (by
      ext x y
      simp only [Matrix.add_apply, Matrix.smul_apply, diagNilp_apply,
        SimpleGraph.adjMatrix_apply, projLineGraph_adj, smul_eq_mul]
      by_cases hxy : x = y <;> simp [hxy, eq_comm, or_comm])
  constructor
  · intro i
    change hTA.eigenvalues₀ i ≤ 8
    have hpos : ∀ x y : V, 0 ≤ (diagT (ZMod 3) + (projLineGraph (ZMod 3)).adjMatrix ℝ) x y := by
      intro x y
      by_cases hxy : x = y
      · subst hxy
        simp only [Matrix.add_apply, diagT_apply, ↓reduceIte, SimpleGraph.adjMatrix_apply,
          SimpleGraph.irrefl]
        split_ifs <;> norm_num
      · simp only [Matrix.add_apply, diagT_apply, hxy, ↓reduceIte, SimpleGraph.adjMatrix_apply,
          zero_add]
        split_ifs <;> norm_num
    let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let v : V → ℝ := fun x ↦ hTA.eigenvectorUnitary.1 x (eqv i)
    have hv_norm : v ⬝ᵥ v = 1 := by
      have hcol := congrFun (congrFun (Unitary.coe_star_mul_self hTA.eigenvectorUnitary) (eqv i))
        (eqv i)
      simpa [v, Matrix.mul_apply, dotProduct] using hcol
    have hv_eig : (diagT (ZMod 3) + (projLineGraph (ZMod 3)).adjMatrix ℝ) *ᵥ v =
        hTA.eigenvalues₀ i • v := by
      ext x
      have hspec : (diagT (ZMod 3) + (projLineGraph (ZMod 3)).adjMatrix ℝ) =
          (hTA.eigenvectorUnitary : Matrix V V ℝ) *
            Matrix.diagonal (RCLike.ofReal ∘ hTA.eigenvalues) *
            star (hTA.eigenvectorUnitary : Matrix V V ℝ) := hTA.spectral_theorem
      have hmul_mat : (diagT (ZMod 3) + (projLineGraph (ZMod 3)).adjMatrix ℝ) *
          (hTA.eigenvectorUnitary : Matrix V V ℝ) =
          (hTA.eigenvectorUnitary : Matrix V V ℝ) *
            Matrix.diagonal (RCLike.ofReal ∘ hTA.eigenvalues) := by
        calc (diagT (ZMod 3) + (projLineGraph (ZMod 3)).adjMatrix ℝ) *
              (hTA.eigenvectorUnitary : Matrix V V ℝ)
            = ((hTA.eigenvectorUnitary : Matrix V V ℝ) *
                Matrix.diagonal (RCLike.ofReal ∘ hTA.eigenvalues) *
                star (hTA.eigenvectorUnitary : Matrix V V ℝ)) *
                (hTA.eigenvectorUnitary : Matrix V V ℝ) := by rw [← hspec]
          _ = (hTA.eigenvectorUnitary : Matrix V V ℝ) *
                (Matrix.diagonal (RCLike.ofReal ∘ hTA.eigenvalues) *
                  (star (hTA.eigenvectorUnitary : Matrix V V ℝ) *
                    (hTA.eigenvectorUnitary : Matrix V V ℝ))) := by
                simp only [Matrix.mul_assoc]
          _ = (hTA.eigenvectorUnitary : Matrix V V ℝ) *
                Matrix.diagonal (RCLike.ofReal ∘ hTA.eigenvalues) := by
                rw [Unitary.coe_star_mul_self, Matrix.mul_one]
      have hmul := congrFun (congrFun hmul_mat x) (eqv i)
      have hev : hTA.eigenvalues (eqv i) = hTA.eigenvalues₀ i := by
        change hTA.eigenvalues₀ (eqv.symm (eqv i)) = hTA.eigenvalues₀ i
        rw [eqv.symm_apply_apply]
      simpa [v, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, hev,
        mul_comm] using hmul
    have hquad : hTA.eigenvalues₀ i =
        v ⬝ᵥ ((diagT (ZMod 3) + (projLineGraph (ZMod 3)).adjMatrix ℝ) *ᵥ v) := by
      rw [hv_eig, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
    have hrow_le : ∀ x : V,
        ∑ y : V, (diagT (ZMod 3) + (projLineGraph (ZMod 3)).adjMatrix ℝ) x y ≤ 8 := by
      let Mnat : V → V → ℕ := fun x y ↦
        (if x = y ∧ x.1 ≠ none ∧ x.1 ≠ some 0 ∧ x.1 = x.2 then 1 else 0) +
          (if x ≠ y ∧ (x.1 = y.2 ∨ x.2 = y.1) then 1 else 0)
      have hMnat : ∀ x : V, ∑ y : V, Mnat x y ≤ 8 := by decide
      intro x
      have hcast :
          ∑ y : V, (diagT (ZMod 3) + (projLineGraph (ZMod 3)).adjMatrix ℝ) x y =
            ((∑ y : V, Mnat x y : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [Mnat, Matrix.add_apply, diagT_apply, SimpleGraph.adjMatrix_apply,
          projLineGraph_adj, Nat.cast_add]
        by_cases hxy : x = y
        · subst hxy
          simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, true_and, Nat.cast_zero,
            add_zero]
          split_ifs <;> norm_num
        · simp only [hxy, ↓reduceIte, false_and, Nat.cast_zero, zero_add, ne_eq,
            not_false_eq_true, true_and]
          split_ifs <;> norm_num
      rw [hcast]
      exact_mod_cast hMnat x
    have hsymm : ∀ x y : V,
        (diagT (ZMod 3) + (projLineGraph (ZMod 3)).adjMatrix ℝ) x y =
          (diagT (ZMod 3) + (projLineGraph (ZMod 3)).adjMatrix ℝ) y x := fun x y ↦ by
      simp only [Matrix.add_apply, diagT_apply, SimpleGraph.adjMatrix_apply, projLineGraph_adj]
      by_cases hxy : x = y <;> simp [hxy, eq_comm, or_comm]
    have hbound :
        v ⬝ᵥ ((diagT (ZMod 3) + (projLineGraph (ZMod 3)).adjMatrix ℝ) *ᵥ v) ≤
          ∑ x : V, (∑ y : V,
            (diagT (ZMod 3) + (projLineGraph (ZMod 3)).adjMatrix ℝ) x y) * (v x) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec]
      have hhalf :
          ∑ x : V, v x * ∑ y : V,
              (diagT (ZMod 3) + (projLineGraph (ZMod 3)).adjMatrix ℝ) x y * v y ≤
            ∑ x : V, ∑ y : V,
              (diagT (ZMod 3) + (projLineGraph (ZMod 3)).adjMatrix ℝ) x y *
                ((v x) ^ 2 + (v y) ^ 2) / 2 := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
        have hsq : 0 ≤ (diagT (ZMod 3) + (projLineGraph (ZMod 3)).adjMatrix ℝ) x y *
            (v x - v y) ^ 2 :=
          mul_nonneg (hpos x y) (sq_nonneg _)
        linarith
      calc
        ∑ x : V, v x * ∑ y : V,
            (diagT (ZMod 3) + (projLineGraph (ZMod 3)).adjMatrix ℝ) x y * v y
            ≤ ∑ x : V, ∑ y : V,
                (diagT (ZMod 3) + (projLineGraph (ZMod 3)).adjMatrix ℝ) x y *
                  ((v x) ^ 2 + (v y) ^ 2) / 2 := hhalf
        _ = (∑ x : V, ∑ y : V,
                (diagT (ZMod 3) + (projLineGraph (ZMod 3)).adjMatrix ℝ) x y * (v x) ^ 2 / 2) +
              (∑ x : V, ∑ y : V,
                (diagT (ZMod 3) + (projLineGraph (ZMod 3)).adjMatrix ℝ) x y * (v y) ^ 2 / 2) := by
              simp_rw [mul_add, add_div, Finset.sum_add_distrib]
        _ = (∑ x : V, (∑ y : V,
                (diagT (ZMod 3) + (projLineGraph (ZMod 3)).adjMatrix ℝ) x y) * (v x) ^ 2 / 2) +
              (∑ y : V, (∑ x : V,
                (diagT (ZMod 3) + (projLineGraph (ZMod 3)).adjMatrix ℝ) y x) * (v y) ^ 2 / 2) := by
              congr 1
              · refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [← Finset.sum_div, Finset.sum_mul]
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                rw [← Finset.sum_div, Finset.sum_mul]
                congr 1; refine Finset.sum_congr rfl fun x _ ↦ by rw [hsymm x y]
        _ = ∑ x : V, (∑ y : V,
              (diagT (ZMod 3) + (projLineGraph (ZMod 3)).adjMatrix ℝ) x y) * (v x) ^ 2 := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ ↦ by ring
    calc
      hTA.eigenvalues₀ i
          ≤ ∑ x : V, (∑ y : V,
              (diagT (ZMod 3) + (projLineGraph (ZMod 3)).adjMatrix ℝ) x y) * (v x) ^ 2 :=
              hquad ▸ hbound
      _ ≤ ∑ x : V, 8 * (v x) ^ 2 :=
            Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (hrow_le x) (sq_nonneg _)
      _ = 8 := by
            have hnorm : ∑ x : V, (v x) ^ 2 = 1 := by simpa [dotProduct, sq] using hv_norm
            rw [← Finset.mul_sum, hnorm, mul_one]
  · refine ⟨⟨0, Fintype.card_pos⟩, ?_⟩
    change (55 / 4 : ℝ) ≤ hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let Q : Matrix V V ℝ :=
      (2 - 1 : ℝ) • diagNilp (ZMod 3) + (2 : ℝ) • (projLineGraph (ZMod 3)).adjMatrix ℝ
    have hray := rayleigh_le_eigenvalues₀_zero hQ (fun _ : V ↦ (1 : ℝ))
    let Qnat : V → V → ℕ := fun x y ↦
      (if x = y ∧ x.1 = x.2 then 1 else 0) +
        2 * (if x ≠ y ∧ (x.1 = y.2 ∨ x.2 = y.1) then 1 else 0)
    have hQnat : ∑ x : V, ∑ y : V, Qnat x y = 220 := by decide
    have hnum : (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (Q *ᵥ fun _ : V ↦ (1 : ℝ)) = 220 := by
      calc
        (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (Q *ᵥ fun _ : V ↦ (1 : ℝ))
            = ∑ x : V, ∑ y : V, Q x y := by simp [dotProduct, Matrix.mulVec]
        _ = ((∑ x : V, ∑ y : V, Qnat x y : ℕ) : ℝ) := by
              rw [Nat.cast_sum]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Nat.cast_sum]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              simp only [Q, Qnat, Matrix.add_apply, Matrix.smul_apply, diagNilp_apply,
                SimpleGraph.adjMatrix_apply, projLineGraph_adj, smul_eq_mul, Nat.cast_add,
                Nat.cast_mul, Nat.cast_ofNat]
              by_cases hxy : x = y
              · subst hxy
                simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, Nat.cast_zero,
                  mul_zero, add_zero, true_and]
                split_ifs <;> norm_num
              · simp only [hxy, ↓reduceIte, false_and, Nat.cast_zero, mul_zero, zero_add, ne_eq,
                  not_false_eq_true, true_and]
                split_ifs <;> norm_num
        _ = 220 := by exact_mod_cast hQnat
    have hden : ((fun _ : V ↦ (1 : ℝ)) ⬝ᵥ fun _ : V ↦ (1 : ℝ)) = 16 := by
      have hcard : Fintype.card V = 16 := by
        simp [V, Fintype.card_prod, Fintype.card_option, ZMod.card]
      simp [dotProduct, hcard]
    rw [hnum, hden] at hray
    exact le_trans (by norm_num) ((div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr hray)

end ZeroDivisorGraphSpectrum


end

end Papers.arxiv_2312_09934

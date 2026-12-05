module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Giuseppe Ruzzi, Ezio
   Vasselli, "Where Charged Sectors are Localizable: A Viewpoint from Covariant Cohomology",
   arXiv:2306.08449, https://arxiv.org/abs/2306.08449, DOI:
   https://doi.org/10.1007/s00220-023-04919-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Papers.arxiv_2306_08449.SimpleConjugates
public import Papers.arxiv_2306_08449.LeftInverse
public import Papers.arxiv_2306_08449.FiniteStatistics
public import Papers.arxiv_2306_08449.Parastatistics

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# DHR Conjugation and the Finite-Statistics Symmetric Rigid Tensor $C^*$-Category

Formalization of the final results of Section 3.6 (`main.tex` lines `2179–2210`, following DHR71
and Ruzzi 2005): finite statistics for simple cocycles, Riesz projector absorption and
compression, conjugate construction for irreducible finite-statistics cocycles via determinant
subobjects, conjugates for finite direct sums, the unconditional existence of conjugates in
`Z^1_{c,f}(\mathcal{A}_K)`, and the symmetric rigid tensor $C^*$-category `FiniteStatCocycle net`
of *Where Charged Sectors are Localizable: A Viewpoint from Covariant Cohomology*
(`arXiv:2306.08449`), under standard Lean axioms.

## Main declarations

* `CovariantCocycle.IsSimple.hasFiniteStatistics`, `simpleLeftInverse_map_app`
* `id_tensor_signedProjector_comp_succ`, `signedProjector_ne_zero_of_succ`,
  `id_tensor_signedProjector_comp_adjSwap_zero`
* `CovariantCocycle.IsIrreducible.hasConjugate_of_hasFiniteStatistics`,
  `CovariantCocycle.IsIrreducible.hasConjugate`, `IsConjugatePair.of_binaryDirectSum`,
  `ObservableNet.hasNonTrivialLocalAlgebras_of_orthogonal_summands`,
  `hasConjugate_finiteStat_with_hasFiniteStatistics`, `hasConjugate_of_hasFiniteStatistics`
* `FiniteStatCocycle`, `FiniteStatCocycle.IsIrreducible`, `finiteStatCocycleBanach`,
  `finiteStatCocycleCStarCategory`, `instHasIdentitiesFiniteStatCocycle`,
  `instCategoryFiniteStatCocycle`, `instMonoidalCategoryStructFiniteStatCocycle`,
  `instMonoidalCategoryFiniteStatCocycle`, `finiteStatBraidingIso`,
  `instBraidedCategoryFiniteStatCocycle`, `instSymmetricCategoryFiniteStatCocycle`,
  `exactPairing_of_isConjugatePair`, `instRightRigidCategoryFiniteStatCocycle`,
  `instLeftRigidCategoryFiniteStatCocycle`, `instRigidCategoryFiniteStatCocycle`
* `splitsProjection_finiteStatCocycle`, `exists_directSum_finiteStatCocycle`,
  `finiteStatBinaryDirectSumIncl`, `isDirectSum_finiteStatCocycle`,
  `exists_irreducible_isDirectSum_finiteStatCocycle`

## Source correspondence

* Section 3.6 (`main.tex:2179–2186`): `CovariantCocycle.IsSimple.hasFiniteStatistics`,
  `simpleLeftInverse_map_app`.
* Section 3.6 (`Prop. main.tex:2187–2190`): `FiniteStatCocycle`,
  `finiteStatCocycleCStarCategory`, `instSymmetricCategoryFiniteStatCocycle`,
  `splitsProjection_finiteStatCocycle`, `exists_directSum_finiteStatCocycle`,
  `isDirectSum_finiteStatCocycle`, `exists_irreducible_isDirectSum_finiteStatCocycle`.
* Section 3.6 (`Thm. main.tex:2208–2210`): `hasConjugate_finiteStat_with_hasFiniteStatistics`,
  `hasConjugate_of_hasFiniteStatistics`, `instRigidCategoryFiniteStatCocycle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_08449

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open scoped Papers.arxiv_2306_08449

universe uK uP uH

/-! ### Simple cocycles have finite statistics (`main.tex:2179–2186`) -/

section SimpleFiniteStatistics
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H}

/-- Every simple covariant 1-cocycle has finite statistics (`main.tex:2179–2185`). -/
theorem CovariantCocycle.IsSimple.hasFiniteStatistics {X : CovariantCocycle net}
    (hX : X.IsSimple) : X.HasFiniteStatistics :=
  hasFiniteStatistics_of_tensor_eq_unitCocycle (CovariantCocycle.simpleConjCocycle_tensor hX)

/-- Componentwise formula `(φ_{Z, Y}(t))_a = \bar ρ^(a)_a(t_a)` (`main.tex:2185`) for the
canonical left inverse of a simple covariant 1-cocycle. -/
theorem simpleLeftInverse_map_app {X : CovariantCocycle net} (hX : X.IsSimple)
    {Z Y : CovariantCocycle net} (t : Intertwiner (X.tensor Z) (X.tensor Y)) (a : K) :
    ((strictSimpleLeftInverse (CovariantCocycle.simpleConjCocycle_tensor hX)).map Z Y t).app a =
      X.simpleConjRhoAt a a (t.app a) := by
  rw [strictSimpleLeftInverse_map_app, CovariantCocycle.simpleConjCocycle_rhoAt]

end SimpleFiniteStatistics

/-! ### Riesz projector absorption and `s_0` compression -/

section RieszAbsorptionCompression
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H}

/-- Absorption of `1_X ⊗ P_m` into `P_{m+1}`:
`(1_X ⊗ P_m) ∘ P_{m+1} = P_{m+1}`. -/
theorem id_tensor_signedProjector_comp_succ (X : CovariantCocycle net) {χ : ℤ}
    (hχ : χ = 1 ∨ χ = -1) (m : ℕ) :
    ((Intertwiner.id X).tensor (signedProjector X χ m)).comp (signedProjector X χ (m + 1)) =
      signedProjector X χ (m + 1) := by
  let o : K := CausalPoset.nonempty.some
  refine Intertwiner.ext_at o ?_
  have h1 : (((Intertwiner.id X).tensor (signedProjector X χ m)).comp
      (signedProjector X χ (m + 1))).app o =
      ((m.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin m),
        permWeight χ σ • (permHom X (m + 1) (Equiv.Perm.decomposeFin.symm (0, σ))).comp
          (signedProjector X χ (m + 1))).app o := by
    have hL : (((Intertwiner.id X).tensor (signedProjector X χ m)).comp
        (signedProjector X χ (m + 1))).app o =
        (m.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin m), permWeight χ σ •
          (((Intertwiner.id X).tensor (permHom X m σ)).app o *
            (signedProjector X χ (m + 1)).app o) := by
      change ((Intertwiner.id X).tensor (signedProjector X χ m)).app o *
        (signedProjector X χ (m + 1)).app o = _
      rw [signedProjector_def X χ m, Intertwiner.tensor_smul_right,
        Intertwiner.tensor_sum_right Finset.univ, Intertwiner.smul_app, Intertwiner.sum_app,
        smul_mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Intertwiner.tensor_smul_right, Intertwiner.smul_app, smul_mul_assoc]
    have hR : ((m.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin m),
        permWeight χ σ • (permHom X (m + 1) (Equiv.Perm.decomposeFin.symm (0, σ))).comp
          (signedProjector X χ (m + 1))).app o =
        (m.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin m), permWeight χ σ •
          ((permHom X (m + 1) (Equiv.Perm.decomposeFin.symm (0, σ))).app o *
            (signedProjector X χ (m + 1)).app o) := by
      rw [Intertwiner.smul_app, Intertwiner.sum_app]; rfl
    rw [hL, hR]
    congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
    have hsh : ((Intertwiner.id X).tensor (permHom X m σ)).app o =
        (permHom X (m + 1) (Equiv.Perm.decomposeFin.symm (0, σ))).app o :=
      congrArg (fun t => t.app o) (permHom_shift X σ).symm
    rw [hsh]
  rw [h1]
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      (permWeight χ σ • (permHom X (m + 1) (Equiv.Perm.decomposeFin.symm (0, σ))).comp
        (signedProjector X χ (m + 1))).app o = (signedProjector X χ (m + 1)).app o := fun σ => by
    have hwt : permWeight χ (Equiv.Perm.decomposeFin.symm (0, σ)) = permWeight χ σ := by
      rw [permWeight_decomposeFin_symm hχ, ite_eq_left_iff.mpr (fun h => absurd rfl h), one_mul]
    rw [permHom_comp_signedProjector, hwt, smul_smul, permWeight_mul_self, one_smul]
  rw [Intertwiner.smul_app, Intertwiner.sum_app]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_smul]

/-- Nonvanishing of `P_{m+1}` implies nonvanishing of `P_m`. -/
theorem signedProjector_ne_zero_of_succ {X : CovariantCocycle net} {χ : ℤ}
    (hχ : χ = 1 ∨ χ = -1) {m : ℕ} (h : signedProjector X χ (m + 1) ≠ 0) :
    signedProjector X χ m ≠ 0 := fun h0 => h <| by
  let o : K := CausalPoset.nonempty.some
  have h1 := congrArg (fun t => t.app o) (id_tensor_signedProjector_comp_succ X hχ m)
  change ((Intertwiner.id X).tensor (signedProjector X χ m)).app o *
    (signedProjector X χ (m + 1)).app o = (signedProjector X χ (m + 1)).app o at h1
  rw [h0, Intertwiner.tensor_zero_right, Intertwiner.zero_app, zero_mul] at h1
  exact Intertwiner.ext_at o h1.symm

private theorem decomposeFin_symm_succ_eq_conj {m : ℕ} (j : Fin (m + 1))
    (e : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm.decomposeFin.symm (j.succ, e) =
      Equiv.Perm.decomposeFin.symm (0, Equiv.swap (0 : Fin (m + 1)) j) *
        Equiv.swap (0 : Fin (m + 1)).castSucc (0 : Fin (m + 1)).succ *
        Equiv.Perm.decomposeFin.symm (0, Equiv.swap (0 : Fin (m + 1)) j * e) := by
  let γ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j
  have h0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
  have h1 : (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) := rfl
  have hsz : ∀ (σ : Equiv.Perm (Fin (m + 1))),
      Equiv.Perm.decomposeFin.symm (0, σ) 0 = 0 := fun _ => by simp
  have hss : ∀ (σ : Equiv.Perm (Fin (m + 1))) (x : Fin (m + 1)),
      Equiv.Perm.decomposeFin.symm (0, σ) x.succ = (σ x).succ := fun _ _ => by simp
  refine Equiv.Perm.ext (Fin.cases ?_ fun y => ?_)
  · rw [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      hsz, h0, Equiv.swap_apply_left, h1, ← Fin.succ_zero_eq_one, hss, Equiv.swap_apply_left]
  · simp only [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.Perm.mul_apply, hss]
    by_cases hy : e y = j
    · rw [hy, Equiv.swap_apply_right, Equiv.swap_apply_right, h1, ← Fin.succ_zero_eq_one, h0,
        Equiv.swap_apply_right, hsz]
    · have hγ0 : γ (e y) ≠ 0 := fun h => hy (by have h1' := congrArg γ h; simpa [γ] using h1')
      have hne1 : (γ (e y)).succ ≠ 1 := fun h =>
        hγ0 (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm))
      rw [h0, h1, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne1, hss,
        show γ (γ (e y)) = e y from Equiv.swap_apply_self _ _ _]
      exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (fun h => hy (Fin.succ_injective _ h))

/-- Compression identity for the first adjacent swap `s_0` when `P_{m+2} = 0`:
`(1_X ⊗ P_{m+1}) ∘ s_0 ∘ (1_X ⊗ P_{m+1}) = (χ / (m + 1)) • (1_X ⊗ P_{m+1})`. -/
theorem id_tensor_signedProjector_comp_adjSwap_zero (X : CovariantCocycle net) {χ : ℤ}
    (hχ : χ = 1 ∨ χ = -1) {m : ℕ} (hP2 : signedProjector X χ (m + 2) = 0) :
    let Q := (Intertwiner.id X).tensor (signedProjector X χ (m + 1))
    Q.comp ((adjSwap X (0 : Fin (m + 1))).comp Q) = ((χ : ℂ) / ((m + 1 : ℕ) : ℂ)) • Q := by
  let o : K := CausalPoset.nonempty.some
  refine Intertwiner.ext_at o ?_
  let P_d : Intertwiner (tensorPow X (m + 1)) (tensorPow X (m + 1)) :=
    signedProjector X χ (m + 1)
  let q : H →L[ℂ] H := X.rhoAt o o (P_d.app o)
  let s₀ : H →L[ℂ] H := (adjSwap X (0 : Fin (m + 1))).app o
  let f : Equiv.Perm (Fin (m + 2)) → (H →L[ℂ] H) :=
    fun π => permWeight χ π • (q * (permHom X (m + 2) π).app o * q)
  have hsum0 : ∑ π : Equiv.Perm (Fin (m + 2)), f π = 0 := by
    have h0 : ((m + 2).factorial : ℂ) • (q * (signedProjector X χ (m + 2)).app o * q) = 0 := by
      rw [hP2, Intertwiner.zero_app, mul_zero, zero_mul, smul_zero]
    rw [signedProjector_def X χ (m + 2), Intertwiner.smul_app, Intertwiner.sum_app,
      mul_smul_comm, smul_mul_assoc, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 2))), one_smul,
      Finset.mul_sum, Finset.sum_mul] at h0
    simp only [f, Intertwiner.smul_app, mul_smul_comm, smul_mul_assoc] at h0 ⊢
    exact h0
  have hzero : (∑ e : Equiv.Perm (Fin (m + 1)), f (Equiv.Perm.decomposeFin.symm (0, e))) =
      ((m + 1).factorial : ℂ) • q := by
    have hterm : ∀ e : Equiv.Perm (Fin (m + 1)),
        f (Equiv.Perm.decomposeFin.symm (0, e)) = q := fun e => by
      have hwt : permWeight χ (Equiv.Perm.decomposeFin.symm (0, e)) = permWeight χ e := by
        rw [permWeight_decomposeFin_symm hχ, ite_eq_left_iff.mpr (fun h => absurd rfl h), one_mul]
      have hsh : (permHom X (m + 2) (Equiv.Perm.decomposeFin.symm (0, e))).app o =
          X.rhoAt o o ((permHom X (m + 1) e).app o) := by
        have ht : (permHom X (m + 2) (Equiv.Perm.decomposeFin.symm (0, e))).app o =
            ((Intertwiner.id X).tensor (permHom X (m + 1) e)).app o :=
          congrArg (fun t => t.app o) (permHom_shift X e)
        simpa only [Intertwiner.tensor_app, Intertwiner.id_app, one_mul] using ht
      have hcomp : q * X.rhoAt o o ((permHom X (m + 1) e).app o) * q = permWeight χ e • q := by
        dsimp only [q, P_d]
        rw [← X.rhoAt_mul, ← X.rhoAt_mul, ← Intertwiner.comp_app, ← Intertwiner.comp_app,
          signedProjector_comp_permHom, Intertwiner.smul_comp, signedProjector_comp_self,
          Intertwiner.smul_app, X.rhoAt_smul]
      dsimp only [f]
      rw [hwt, hsh, hcomp, smul_smul, permWeight_mul_self, one_smul]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ]
  have hsucc : (∑ j : Fin (m + 1), ∑ e : Equiv.Perm (Fin (m + 1)),
      f (Equiv.Perm.decomposeFin.symm (j.succ, e))) =
      (((m + 1 : ℕ) : ℂ) * ((m + 1).factorial : ℂ) * (-(χ : ℂ))) • (q * s₀ * q) := by
    have hterm : ∀ (j : Fin (m + 1)) (e : Equiv.Perm (Fin (m + 1))),
        f (Equiv.Perm.decomposeFin.symm (j.succ, e)) = (-(χ : ℂ)) • (q * s₀ * q) :=
      fun j e => by
      let γ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j
      have hwt : permWeight χ (Equiv.Perm.decomposeFin.symm (j.succ, e)) =
          -(χ : ℂ) * permWeight χ e := by
        rw [permWeight_decomposeFin_symm hχ,
          ite_eq_right_iff.mpr (fun h => absurd h (Fin.succ_ne_zero j))]
      have hperm : (permHom X (m + 2) (Equiv.Perm.decomposeFin.symm (j.succ, e))).app o =
          X.rhoAt o o ((permHom X (m + 1) γ).app o) * s₀ *
            X.rhoAt o o ((permHom X (m + 1) (γ * e)).app o) := by
        have h1 : (permHom X (m + 2) (Equiv.Perm.decomposeFin.symm (j.succ, e))).app o =
            ((permHom X (m + 2) (Equiv.Perm.decomposeFin.symm (0, γ))).comp
              ((adjSwap X (0 : Fin (m + 1))).comp
                (permHom X (m + 2) (Equiv.Perm.decomposeFin.symm (0, γ * e))))).app o := by
          rw [decomposeFin_symm_succ_eq_conj j e, permHom_mul, permHom_mul, permHom_adjSwap,
            Intertwiner.comp_assoc]
        have hs1 : (permHom X (m + 2) (Equiv.Perm.decomposeFin.symm (0, γ))).app o =
            X.rhoAt o o ((permHom X (m + 1) γ).app o) := by
          have ht : (permHom X (m + 2) (Equiv.Perm.decomposeFin.symm (0, γ))).app o =
              ((Intertwiner.id X).tensor (permHom X (m + 1) γ)).app o :=
            congrArg (fun t => t.app o) (permHom_shift X γ)
          simpa only [Intertwiner.tensor_app, Intertwiner.id_app, one_mul] using ht
        have hs2 : (permHom X (m + 2) (Equiv.Perm.decomposeFin.symm (0, γ * e))).app o =
            X.rhoAt o o ((permHom X (m + 1) (γ * e)).app o) := by
          have ht : (permHom X (m + 2) (Equiv.Perm.decomposeFin.symm (0, γ * e))).app o =
              ((Intertwiner.id X).tensor (permHom X (m + 1) (γ * e))).app o :=
            congrArg (fun t => t.app o) (permHom_shift X (γ * e))
          simpa only [Intertwiner.tensor_app, Intertwiner.id_app, one_mul] using ht
        simp only [Intertwiner.comp_app] at h1
        rw [h1, hs1, hs2, ← mul_assoc]
      have hq : q * (permHom X (m + 2) (Equiv.Perm.decomposeFin.symm (j.succ, e))).app o * q =
          permWeight χ e • (q * s₀ * q) := by
        rw [hperm]
        calc q * (X.rhoAt o o ((permHom X (m + 1) γ).app o) * s₀ *
              X.rhoAt o o ((permHom X (m + 1) (γ * e)).app o)) * q
            = (q * X.rhoAt o o ((permHom X (m + 1) γ).app o)) * s₀ *
                (X.rhoAt o o ((permHom X (m + 1) (γ * e)).app o) * q) := by
              simp only [mul_assoc]
          _ = X.rhoAt o o ((P_d.comp (permHom X (m + 1) γ)).app o) * s₀ *
                X.rhoAt o o (((permHom X (m + 1) (γ * e)).comp P_d).app o) := by
              dsimp only [q]; simp only [Intertwiner.comp_app, X.rhoAt_mul]
          _ = (permWeight χ γ * permWeight χ (γ * e)) • (q * s₀ * q) := by
              dsimp only [P_d]
              rw [signedProjector_comp_permHom, permHom_comp_signedProjector,
                Intertwiner.smul_app, Intertwiner.smul_app, X.rhoAt_smul, X.rhoAt_smul]
              simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
              rw [mul_comm (permWeight χ (γ * e)) (permWeight χ γ)]
          _ = permWeight χ e • (q * s₀ * q) := by
              rw [permWeight_mul, ← mul_assoc, permWeight_mul_self, one_mul]
      dsimp only [f]; rw [hwt, hq, smul_smul, mul_assoc, permWeight_mul_self, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
  rw [(Equiv.sum_comp Equiv.Perm.decomposeFin.symm f).symm, Fintype.sum_prod_type,
    Fin.sum_univ_succ, hzero, hsucc] at hsum0
  have hfac_ne : ((m + 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
  have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hχ2 : (χ : ℂ) * (χ : ℂ) = 1 := by rcases hχ with rfl | rfl <;> simp
  have hfact : ((m + 1).factorial : ℂ) •
      (q - (((m + 1 : ℕ) : ℂ) * (χ : ℂ)) • (q * s₀ * q)) = 0 := by
    rw [smul_sub, smul_smul]
    calc ((m + 1).factorial : ℂ) • q -
          (((m + 1).factorial : ℂ) * (((m + 1 : ℕ) : ℂ) * (χ : ℂ))) • (q * s₀ * q)
        = ((m + 1).factorial : ℂ) • q +
            (((m + 1 : ℕ) : ℂ) * ((m + 1).factorial : ℂ) * (-(χ : ℂ))) • (q * s₀ * q) := by
          rw [sub_eq_add_neg, ← neg_smul]; congr 2; ring
      _ = 0 := hsum0
  have hq_eq : q = (((m + 1 : ℕ) : ℂ) * (χ : ℂ)) • (q * s₀ * q) :=
    sub_eq_zero.mp ((smul_eq_zero.mp hfact).resolve_left hfac_ne)
  have hscaled := congrArg (fun t : H →L[ℂ] H => ((χ : ℂ) / ((m + 1 : ℕ) : ℂ)) • t) hq_eq.symm
  rw [smul_smul] at hscaled
  have hmul1 : ((χ : ℂ) / ((m + 1 : ℕ) : ℂ)) * (((m + 1 : ℕ) : ℂ) * (χ : ℂ)) = 1 := by
    calc ((χ : ℂ) / ((m + 1 : ℕ) : ℂ)) * (((m + 1 : ℕ) : ℂ) * (χ : ℂ))
        = ((χ : ℂ) * (χ : ℂ)) * (((m + 1 : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ)) := by ring
      _ = 1 := by rw [hχ2, div_self hm1_ne, mul_one]
  rw [hmul1, one_smul, mul_assoc] at hscaled
  change (1 * q) * (s₀ * (1 * q)) = ((χ : ℂ) / ((m + 1 : ℕ) : ℂ)) • (1 * q)
  simpa only [one_mul] using hscaled

end RieszAbsorptionCompression

/-! ### Conjugate construction for irreducible finite-statistics cocycles -/

section IrreducibleConjugates
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H}

private theorem hasConjugate_of_det_subobject [Nontrivial H]
    {X : CovariantCocycle net} {χ : ℤ} {m : ℕ} (hχ : χ = 1 ∨ χ = -1)
    (hP2 : signedProjector X χ (m + 2) = 0)
    {D : CovariantCocycle net} (w : Intertwiner D (X.tensor (tensorPow X m)))
    (hw_iso : w.star.comp w = Intertwiner.id D)
    (hw_proj : w.comp w.star = signedProjector X χ (m + 1))
    (hD_simple : D.IsSimpleWith (χ ^ (m + 1)))
    {φ : LeftInverse X} (hφ_pos : φ.IsPositive) (hφ_norm : φ.IsNormalized)
    (hφ_br : φ.map X X (braiding X X) = ((χ : ℂ) / ((m + 1 : ℕ) : ℂ)) • Intertwiner.id X) :
    ∃ (Xbar : CovariantCocycle net)
      (r : Intertwiner (unitCocycle net) (Xbar.tensor X))
      (rbar : Intertwiner (unitCocycle net) (X.tensor Xbar)),
      Xbar.HasFiniteStatistics ∧ IsConjugatePair X Xbar r rbar := by
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hm1_pos' : (0 : ℝ) < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_pos m
  have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hχ2 : (χ : ℂ) * (χ : ℂ) = 1 := by rcases hχ with rfl | rfl <;> simp
  have hχ_ne : (χ : ℂ) ≠ 0 := by rcases hχ with rfl | rfl <;> norm_num
  have hX_fin : X.HasFiniteStatistics := by
    refine ⟨φ, hφ_pos, hφ_norm, ((m + 1 : ℝ) ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_pos hm1_pos'), ?_⟩
    rw [hφ_br, Intertwiner.smul_comp, Intertwiner.comp_smul, Intertwiner.id_comp, smul_smul]
    congr 1
    rw [div_mul_div_comm, hχ2, ← sq, Complex.ofReal_inv, Complex.ofReal_pow, one_div]; push_cast
    rfl
  let P_m : Intertwiner (tensorPow X m) (tensorPow X m) := signedProjector X χ m
  let P_d : Intertwiner (X.tensor (tensorPow X m)) (X.tensor (tensorPow X m)) :=
    signedProjector X χ (m + 1)
  have hPd_proj : w.comp w.star = P_d := hw_proj
  have hPd_ne : signedProjector X χ (m + 1) ≠ 0 := fun h0 => by
    have hw0 : w = 0 := ((covariantCocycleCStarCategory net).comp_star_self_eq_zero_iff
      (x := D) (y := X.tensor (tensorPow X m))).mp
      (by change w.comp w.star = 0; rw [hw_proj, h0]; rfl)
    exact Intertwiner.id_ne_zero D (by rw [← hw_iso, hw0, Intertwiner.comp_zero])
  have hPm_ne : P_m ≠ 0 := signedProjector_ne_zero_of_succ hχ hPd_ne
  let Dbar : CovariantCocycle net := D.simpleConjCocycle hD_simple.isSimple
  have hDDbar : D.tensor Dbar = unitCocycle net :=
    CovariantCocycle.tensor_simpleConjCocycle hD_simple.isSimple
  let E : Intertwiner ((tensorPow X m).tensor Dbar) ((tensorPow X m).tensor Dbar) :=
    P_m.tensor (Intertwiner.id Dbar)
  have hE_proj : (covariantCocycleCStarCategory net).IsStarProjection E :=
    (isStarProjection_intertwiner_iff E).mpr
      ⟨by dsimp only [E]; rw [← Intertwiner.tensor_comp, signedProjector_comp_self,
          Intertwiner.id_comp],
       by dsimp only [E]; rw [Intertwiner.tensor_star, signedProjector_star, Intertwiner.star_id]⟩
  have hE_ne : E ≠ 0 := fun h0 => hPm_ne (by
    let o : K := CausalPoset.nonempty.some
    refine Intertwiner.ext_at o ?_
    have hEo : E.app o = P_m.app o := by
      dsimp only [E]
      simp only [Intertwiner.tensor_app, Intertwiner.id_app, (tensorPow X m).rhoAt_one, mul_one]
    have := congrArg (fun t : Intertwiner ((tensorPow X m).tensor Dbar)
        ((tensorPow X m).tensor Dbar) => t.app o) h0
    rwa [hEo, Intertwiner.zero_app] at this)
  obtain ⟨Xbar, v, hv_iso, hv_proj⟩ := exists_subobject_of_isStarProjection E hE_proj hE_ne
  have hDbar_fin : Dbar.HasFiniteStatistics :=
    hD_simple.isSimple.simpleConjCocycle_isSimple.hasFiniteStatistics
  have hXbar_fin : Xbar.HasFiniteStatistics :=
    ((hX_fin.tensorPow m).tensor hDbar_fin).of_isometry hv_iso
  let W_hom : Intertwiner (D.tensor Dbar) (X.tensor ((tensorPow X m).tensor Dbar)) :=
    (eqToHom (tensor_assoc X (tensorPow X m) Dbar)).comp (w.tensor (Intertwiner.id Dbar))
  let rbar_raw : Intertwiner (unitCocycle net) (X.tensor Xbar) :=
    ((Intertwiner.id X).tensor v.star).comp (W_hom.comp (eqToHom hDDbar.symm))
  let r_raw : Intertwiner (unitCocycle net) (Xbar.tensor X) :=
    (v.star.tensor (Intertwiner.id X)).comp
      ((braiding X ((tensorPow X m).tensor Dbar)).comp (W_hom.comp (eqToHom hDDbar.symm)))
  have hw_pd_app : ∀ o : K, P_d.app o * w.app o = w.app o := fun o => by
    have h1 := congrArg (fun t => t.app o) hPd_proj
    have h2 := congrArg (fun z => z * w.app o) h1.symm
    have h3 := congrArg (fun t => t.app o) hw_iso
    simp only [Intertwiner.comp_app, Intertwiner.star_app, Intertwiner.id_app] at h2 h3
    rwa [mul_assoc, h3, mul_one] at h2
  have hfirst_raw : ∀ o : K,
      star (rbar_raw.app o) * X.rhoAt o o (r_raw.app o) =
        ((χ : ℂ) / ((m + 1 : ℕ) : ℂ)) • 1 := fun o => by
    have hrbar_app : rbar_raw.app o = X.rhoAt o o (star (v.app o)) * w.app o := by
      dsimp only [rbar_raw, W_hom]
      simp only [Intertwiner.comp_app, Intertwiner.tensor_app, Intertwiner.id_app,
        Intertwiner.star_app, eqToHom_app, D.rhoAt_one, mul_one, one_mul]
    have hr_app : r_raw.app o =
        star (v.app o) * braidOp X ((tensorPow X m).tensor Dbar) o * w.app o := by
      dsimp only [r_raw, W_hom]
      simp only [Intertwiner.comp_app, Intertwiner.tensor_app, Intertwiner.id_app,
        Intertwiner.star_app, braiding_app, eqToHom_app,
        ((tensorPow X m).tensor Dbar).rhoAt_one, D.rhoAt_one, mul_one, one_mul, mul_assoc]
    have hv_prod : v.app o * star (v.app o) = P_m.app o := by
      have h1 := congrArg (fun t => t.app o) hv_proj
      simpa only [Intertwiner.comp_app, Intertwiner.star_app, E, Intertwiner.tensor_app,
        Intertwiner.id_app, (tensorPow X m).rhoAt_one, mul_one] using h1
    have hws_pm : star (w.app o) * X.rhoAt o o (P_m.app o) = star (w.app o) := by
      have h1 := congrArg (fun t => t.app o) (id_tensor_signedProjector_comp_succ X hχ m)
      have h2 := congrArg (fun z => z * w.app o) h1
      change (1 * X.rhoAt o o (P_m.app o)) * P_d.app o * w.app o = P_d.app o * w.app o at h2
      rw [one_mul, mul_assoc, hw_pd_app o] at h2
      have hPm_s : star (P_m.app o) = P_m.app o := by
        simpa only [Intertwiner.star_app] using
          congrArg (fun t => t.app o) (signedProjector_star X χ m)
      simpa only [star_mul, ← X.rhoAt_star, hPm_s] using congrArg star h2
    have hD_braid : D.rhoAt o o (braidOp X Dbar o) = braidOp D X o := by
      have h1 := braidOp_tensor_right X D Dbar o
      rw [hDDbar, braidOp_unitCocycle_right] at h1
      have h2 := congrArg (fun z => z * star (braidOp X D o)) h1
      rw [one_mul, mul_assoc, braidOp_mul_star, mul_one, braidOp_star] at h2
      exact h2.symm
    have hw_braid : star (w.app o) * (X.tensor (tensorPow X m)).rhoAt o o (braidOp X Dbar o) =
        braidOp D X o * star (w.app o) := by
      rw [← hD_braid]
      simpa only [Intertwiner.star_app] using w.star.app_mul_rhoAt o (braidOp_mem_alg X Dbar o)
    have hnat_w : braidOp D X o * star (w.app o) =
        X.rhoAt o o (star (w.app o)) * braidOp (X.tensor (tensorPow X m)) X o := by
      simpa only [Intertwiner.comp_app, Intertwiner.tensor_app, Intertwiner.id_app,
        Intertwiner.star_app, braiding_app, D.rhoAt_one, (X.tensor (tensorPow X m)).rhoAt_one,
        one_mul, mul_one] using
        (congrArg (fun t => t.app o) (braiding_naturality w.star (Intertwiner.id X))).symm
    have hcomp_s0 : X.rhoAt o o (star (w.app o)) * braidOp X X o * X.rhoAt o o (w.app o) =
        ((χ : ℂ) / ((m + 1 : ℕ) : ℂ)) • 1 := by
      have hPd_s : star (P_d.app o) = P_d.app o := by
        simpa only [Intertwiner.star_app] using
          congrArg (fun t => t.app o) (signedProjector_star X χ (m + 1))
      have hq_w : X.rhoAt o o (P_d.app o) * X.rhoAt o o (w.app o) = X.rhoAt o o (w.app o) := by
        rw [← X.rhoAt_mul, hw_pd_app o]
      have hws_q : X.rhoAt o o (star (w.app o)) * X.rhoAt o o (P_d.app o) =
          X.rhoAt o o (star (w.app o)) := by
        simpa only [star_mul, ← X.rhoAt_star, hPd_s] using congrArg star hq_w
      have hcomp := congrArg (fun t => t.app o)
        (id_tensor_signedProjector_comp_adjSwap_zero X hχ hP2)
      rw [Intertwiner.smul_app] at hcomp
      change (1 * X.rhoAt o o (P_d.app o)) *
          ((adjSwap X (0 : Fin (m + 1))).app o * (1 * X.rhoAt o o (P_d.app o))) =
        ((χ : ℂ) / ((m + 1 : ℕ) : ℂ)) • (1 * X.rhoAt o o (P_d.app o)) at hcomp
      simp only [adjSwap_zero_app, one_mul] at hcomp
      have hw_iso_o : star (w.app o) * w.app o = 1 := by
        simpa only [Intertwiner.comp_app, Intertwiner.star_app, Intertwiner.id_app] using
          congrArg (fun t => t.app o) hw_iso
      calc X.rhoAt o o (star (w.app o)) * braidOp X X o * X.rhoAt o o (w.app o)
          = X.rhoAt o o (star (w.app o)) *
              (X.rhoAt o o (P_d.app o) * (braidOp X X o * X.rhoAt o o (P_d.app o))) *
              X.rhoAt o o (w.app o) := by
            rw [← mul_assoc (X.rhoAt o o (star (w.app o))), hws_q]
            simp only [mul_assoc, hq_w]
        _ = ((χ : ℂ) / ((m + 1 : ℕ) : ℂ)) •
              ((X.rhoAt o o (star (w.app o)) * X.rhoAt o o (P_d.app o)) *
                X.rhoAt o o (w.app o)) := by
            rw [hcomp, mul_smul_comm, smul_mul_assoc]
        _ = ((χ : ℂ) / ((m + 1 : ℕ) : ℂ)) • 1 := by
            rw [hws_q, ← X.rhoAt_mul, hw_iso_o, X.rhoAt_one]
    calc star (rbar_raw.app o) * X.rhoAt o o (r_raw.app o)
        = (star (w.app o) * (X.rhoAt o o (v.app o) * X.rhoAt o o (star (v.app o)))) *
            (X.rhoAt o o (braidOp X ((tensorPow X m).tensor Dbar) o) *
              X.rhoAt o o (w.app o)) := by
          rw [hrbar_app, hr_app, star_mul, ← X.rhoAt_star, star_star, X.rhoAt_mul, X.rhoAt_mul]
          simp only [mul_assoc]
      _ = (star (w.app o) * X.rhoAt o o (P_m.app o)) *
            (X.rhoAt o o ((tensorPow X m).rhoAt o o (braidOp X Dbar o) *
              braidOp X (tensorPow X m) o) * X.rhoAt o o (w.app o)) := by
          rw [← X.rhoAt_mul, hv_prod, braidOp_tensor_right X (tensorPow X m) Dbar o]
      _ = (star (w.app o) * (X.tensor (tensorPow X m)).rhoAt o o (braidOp X Dbar o)) *
            (X.rhoAt o o (braidOp X (tensorPow X m) o) * X.rhoAt o o (w.app o)) := by
          rw [hws_pm, X.rhoAt_mul, rhoAt_tensor_eq X (tensorPow X m) le_rfl
            (braidOp_mem_alg X Dbar o)]
          simp only [mul_assoc]
      _ = X.rhoAt o o (star (w.app o)) * (braidOp (X.tensor (tensorPow X m)) X o *
            X.rhoAt o o (braidOp X (tensorPow X m) o)) * X.rhoAt o o (w.app o) := by
          rw [hw_braid, hnat_w]; simp only [mul_assoc]
      _ = X.rhoAt o o (star (w.app o)) * braidOp X X o * X.rhoAt o o (w.app o) := by
          rw [braidOp_tensor_left X (tensorPow X m) X o, mul_assoc (braidOp X X o),
            ← X.rhoAt_mul, ← braidOp_star X (tensorPow X m) o, star_braidOp_mul, X.rhoAt_one,
            mul_one]
      _ = ((χ : ℂ) / ((m + 1 : ℕ) : ℂ)) • 1 := hcomp_s0
  let s : ℂ := (Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ)
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hm1_pos).ne'
  have hs_sq : s * s = ((m + 1 : ℕ) : ℂ) := by
    dsimp only [s]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt hm1_pos.le]; push_cast; rfl
  have hs_star : Star.star s = s := Complex.conj_ofReal _
  have hχ_star : Star.star (χ : ℂ) = (χ : ℂ) := by
    rw [← Complex.ofReal_intCast, Complex.star_def, Complex.conj_ofReal]
  let r : Intertwiner (unitCocycle net) (Xbar.tensor X) := s • r_raw
  let rbar : Intertwiner (unitCocycle net) (X.tensor Xbar) := ((χ : ℂ) * s) • rbar_raw
  have hfirst : ∀ a : K, star (rbar.app a) * X.rhoAt a a (r.app a) = 1 := fun a => by
    dsimp only [r, rbar]
    simp only [Intertwiner.smul_app, star_smul, X.rhoAt_smul, star_mul', hs_star, hχ_star,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [hfirst_raw a, smul_smul]
    have hcoeff : s * ((χ : ℂ) * s) * ((χ : ℂ) / ((m + 1 : ℕ) : ℂ)) = 1 := by
      calc s * ((χ : ℂ) * s) * ((χ : ℂ) / ((m + 1 : ℕ) : ℂ))
          = (s * s) * ((χ : ℂ) * (χ : ℂ)) / ((m + 1 : ℕ) : ℂ) := by ring
        _ = 1 := by rw [hs_sq, hχ2, mul_one, div_self hm1_ne]
    rw [hcoeff, one_smul]
  let Q_conj : Intertwiner Xbar Xbar :=
    (ρ_ Xbar).inv ≫ (Xbar ◁ rbar) ≫ (α_ Xbar X Xbar).inv ≫ (r.star ▷ Xbar) ≫ (λ_ Xbar).hom
  have hQ_conj_app : ∀ a : K, Q_conj.app a = star (r.app a) * Xbar.rhoAt a a (rbar.app a) :=
    fun a => by
    dsimp only [Q_conj]
    have hl : (λ_ Xbar).hom.app a = 1 := eqToHom_app (unitCocycle_tensor Xbar) a
    have hr : (ρ_ Xbar).inv.app a = 1 := eqToHom_app (tensor_unitCocycle Xbar).symm a
    have ha : (α_ Xbar X Xbar).inv.app a = 1 := eqToHom_app (tensor_assoc Xbar X Xbar).symm a
    have hwl : (Xbar ◁ rbar).app a = Xbar.rhoAt a a (rbar.app a) := by
      change ((Intertwiner.id Xbar).tensor rbar).app a = _; simp
    have hwr : (r.star ▷ Xbar).app a = star (r.app a) := by
      change (r.star.tensor (Intertwiner.id Xbar)).app a = _; simp
    simp only [category_comp_app, hl, hr, ha, hwl, hwr, one_mul, mul_one]
  have hQrbar : ((Intertwiner.id X).tensor Q_conj).comp rbar = rbar := by
    let o : K := CausalPoset.nonempty.some
    refine Intertwiner.ext_at o ?_
    have hcomm : (X.tensor Xbar).rhoAt o o (rbar.app o) * rbar.app o =
        rbar.app o * rbar.app o := by
      simpa only [unitCocycle_rhoAt] using (rbar.app_mul_rhoAt o (rbar.mem_alg o)).symm
    have hfirst_star : X.rhoAt o o (star (r.app o)) * rbar.app o = 1 := by
      have h1 := congrArg star (hfirst o)
      simpa only [star_mul, star_star, ← X.rhoAt_star, star_one] using h1
    calc (((Intertwiner.id X).tensor Q_conj).comp rbar).app o
        = X.rhoAt o o (star (r.app o) * Xbar.rhoAt o o (rbar.app o)) * rbar.app o := by
          simp only [Intertwiner.comp_app, Intertwiner.tensor_app, Intertwiner.id_app,
            one_mul, hQ_conj_app o]
      _ = X.rhoAt o o (star (r.app o)) *
            ((X.tensor Xbar).rhoAt o o (rbar.app o) * rbar.app o) := by
          rw [X.rhoAt_mul, rhoAt_tensor_eq X Xbar le_rfl (rbar.mem_alg o), mul_assoc]
      _ = (X.rhoAt o o (star (r.app o)) * rbar.app o) * rbar.app o := by
          rw [hcomm, mul_assoc]
      _ = rbar.app o := by rw [hfirst_star, one_mul]
  let A : Intertwiner Xbar Xbar := Q_conj - Intertwiner.id Xbar
  have hArbar : ((Intertwiner.id X).tensor A).comp rbar = 0 := by
    let o : K := CausalPoset.nonempty.some
    refine Intertwiner.ext_at o ?_
    have h1 := congrArg (fun t => t.app o) hQrbar
    simp only [Intertwiner.comp_app, Intertwiner.tensor_app, Intertwiner.id_app, one_mul,
      A, Intertwiner.sub_app, X.rhoAt_sub, X.rhoAt_one, sub_mul, one_mul] at h1 ⊢
    exact sub_eq_zero.mpr h1
  have hArbar_raw : ((Intertwiner.id X).tensor A).comp rbar_raw = 0 := by
    have h1 : ((χ : ℂ) * s) • (((Intertwiner.id X).tensor A).comp rbar_raw) = 0 := by
      simpa only [rbar, Intertwiner.comp_smul] using hArbar
    exact (smul_eq_zero.mp h1).resolve_left (mul_ne_zero hχ_ne hs_ne)
  let T : Intertwiner ((tensorPow X m).tensor Dbar) ((tensorPow X m).tensor Dbar) :=
    v.comp (A.comp v.star)
  have hTW : ((Intertwiner.id X).tensor T).comp W_hom = 0 := by
    let o : K := CausalPoset.nonempty.some
    refine Intertwiner.ext_at o ?_
    have hAr : (((Intertwiner.id X).tensor A).comp rbar_raw).app o = 0 := by
      rw [hArbar_raw, Intertwiner.zero_app]
    have h1 : (((Intertwiner.id X).tensor T).comp W_hom).app o =
        X.rhoAt o o (v.app o) * (((Intertwiner.id X).tensor A).comp rbar_raw).app o := by
      dsimp only [T, rbar_raw, W_hom]
      simp only [Intertwiner.comp_app, Intertwiner.tensor_app, Intertwiner.id_app,
        Intertwiner.star_app, eqToHom_app, X.rhoAt_mul, one_mul, mul_one, mul_assoc]
    rw [h1, hAr, mul_zero, Intertwiner.zero_app]
  have hTP : ((Intertwiner.id X).tensor T).comp
      ((eqToHom (tensor_assoc X (tensorPow X m) Dbar)).comp
        ((P_d.tensor (Intertwiner.id Dbar)).comp
          (eqToHom (tensor_assoc X (tensorPow X m) Dbar).symm))) = 0 := by
    have h1 := congrArg (fun t => t.comp ((w.star.tensor (Intertwiner.id Dbar)).comp
      (eqToHom (tensor_assoc X (tensorPow X m) Dbar).symm))) hTW
    rw [Intertwiner.zero_comp] at h1
    have hW : W_hom.comp ((w.star.tensor (Intertwiner.id Dbar)).comp
        (eqToHom (tensor_assoc X (tensorPow X m) Dbar).symm)) =
        (eqToHom (tensor_assoc X (tensorPow X m) Dbar)).comp
          ((P_d.tensor (Intertwiner.id Dbar)).comp
            (eqToHom (tensor_assoc X (tensorPow X m) Dbar).symm)) := by
      dsimp only [W_hom]
      rw [Intertwiner.comp_assoc, ← Intertwiner.comp_assoc (w.tensor (Intertwiner.id Dbar)),
        ← Intertwiner.tensor_comp, hPd_proj, Intertwiner.id_comp]
    rwa [Intertwiner.comp_assoc, hW] at h1
  have hφ_eq := congrArg (φ.map ((tensorPow X m).tensor Dbar) ((tensorPow X m).tensor Dbar)) hTP
  rw [φ.map_comp_left, φ.map_tensor_id Dbar P_d] at hφ_eq
  dsimp only [P_d] at hφ_eq
  rw [φ.map_signedProjector_succ hφ_norm hχ hφ_br m, Intertwiner.tensor_smul_left,
    Intertwiner.comp_smul, map_zero] at hφ_eq
  have hscal_eq : (1 - (m : ℂ) * (χ : ℂ) * ((χ : ℂ) / ((m + 1 : ℕ) : ℂ))) / ((m : ℂ) + 1) =
      (((m + 1 : ℕ) : ℂ) ^ 2)⁻¹ := by
    have hm1' : (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) := by push_cast; rfl
    rw [hm1']
    calc (1 - (m : ℂ) * (χ : ℂ) * ((χ : ℂ) / ((m + 1 : ℕ) : ℂ))) / ((m + 1 : ℕ) : ℂ)
        = (1 - (m : ℂ) * ((χ : ℂ) * (χ : ℂ)) / ((m + 1 : ℕ) : ℂ)) / ((m + 1 : ℕ) : ℂ) := by ring
      _ = (1 - (m : ℂ) / ((m + 1 : ℕ) : ℂ)) / ((m + 1 : ℕ) : ℂ) := by rw [hχ2, mul_one]
      _ = (((m + 1 : ℕ) : ℂ) ^ 2)⁻¹ := by push_cast; field_simp [hm1_ne]; ring
  rw [hscal_eq] at hφ_eq
  have hTE : T.comp E = 0 :=
    (smul_eq_zero.mp hφ_eq).resolve_left (inv_ne_zero (pow_ne_zero 2 hm1_ne))
  have hT0 : T = 0 := by
    have hTE_eq : T.comp E = T := by
      dsimp only [T]; rw [← hv_proj]
      calc (v.comp (A.comp v.star)).comp (v.comp v.star)
          = v.comp (A.comp ((v.star.comp v).comp v.star)) := by simp only [Intertwiner.comp_assoc]
        _ = v.comp (A.comp v.star) := by rw [hv_iso, Intertwiner.id_comp]
    rwa [hTE_eq] at hTE
  have hA0 : A = 0 := by
    have h1 : v.star.comp (T.comp v) = A := by
      dsimp only [T]
      calc v.star.comp ((v.comp (A.comp v.star)).comp v)
          = (v.star.comp v).comp (A.comp (v.star.comp v)) := by simp only [Intertwiner.comp_assoc]
        _ = A := by rw [hv_iso, Intertwiner.id_comp, Intertwiner.comp_id]
    rw [← h1, hT0, Intertwiner.zero_comp, Intertwiner.comp_zero]
  have hQ_id : Q_conj = Intertwiner.id Xbar := sub_eq_zero.mp hA0
  have hsecond : ∀ a : K, star (r.app a) * Xbar.rhoAt a a (rbar.app a) = 1 := fun a => by
    rw [← hQ_conj_app a, hQ_id, Intertwiner.id_app]
  exact ⟨Xbar, r, rbar, hXbar_fin, isConjugatePair_iff_app.mpr ⟨hfirst, hsecond⟩⟩

/-- Every irreducible finite-statistics cocycle has a conjugate whose statistics are also
finite (`[Nontrivial H]`). -/
theorem CovariantCocycle.IsIrreducible.hasConjugate_of_hasFiniteStatistics [Nontrivial H]
    {X : CovariantCocycle net} (hX : X.IsIrreducible) (hfin : X.HasFiniteStatistics) :
    ∃ (Xbar : CovariantCocycle net)
      (r : Intertwiner (unitCocycle net) (Xbar.tensor X))
      (rbar : Intertwiner (unitCocycle net) (X.tensor Xbar)),
      Xbar.HasFiniteStatistics ∧ IsConjugatePair X Xbar r rbar := by
  let χ : ℤ := X.statPhase hX hfin
  have hχ : χ = 1 ∨ χ = -1 := X.statPhase_sign hX hfin
  have hd_pos : 0 < X.statDim hX hfin := X.statDim_pos hX hfin
  have hP2 := X.signedProjector_statDim_succ_eq_zero hX hfin
  have hbr := X.map_braiding_eq_statPhase_div_statDim hX hfin hfin.choose_spec
  obtain ⟨D, w, hw_iso, hw_proj, hD_simple⟩ := exists_simple_det_subobject hX hfin
  change D.IsSimpleWith (χ ^ X.statDim hX hfin) at hD_simple
  generalize X.statDim hX hfin = d at hd_pos hP2 hbr w hw_iso hw_proj hD_simple
  rcases d with _ | m
  · exact absurd hd_pos (Nat.lt_irrefl 0)
  · exact hasConjugate_of_det_subobject hχ hP2 w hw_iso hw_proj hD_simple
      hfin.choose_spec.1 hfin.choose_spec.2.1 hbr

/-- Every irreducible finite-statistics cocycle has a conjugate (`[Nontrivial H]`). -/
theorem CovariantCocycle.IsIrreducible.hasConjugate [Nontrivial H]
    {X : CovariantCocycle net} (hX : X.IsIrreducible) (hfin : X.HasFiniteStatistics) :
    X.HasConjugate :=
  let ⟨Xbar, r, rbar, _, hpair⟩ := hX.hasConjugate_of_hasFiniteStatistics hfin
  ⟨Xbar, r, rbar, hpair⟩

end IrreducibleConjugates

/-! ### Direct-sum conjugates and unconditional main theorem (`main.tex:2208–2210`) -/

section DirectSumAndMainTheorem
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H}

private theorem directSum_cross_term {X₁ X₂ Y₁ Y₂ Z Zbar : CovariantCocycle net}
    (p₁ : Intertwiner X₁ Z) (q₁ : Intertwiner X₂ Zbar)
    (p₂ : Intertwiner Y₁ Z) (q₂ : Intertwiner Y₂ Zbar)
    (rbar₁ : Intertwiner (unitCocycle net) (X₁.tensor X₂))
    (r₂ : Intertwiner (unitCocycle net) (Y₂.tensor Y₁))
    (hcross : q₁.star.comp q₂ = 0) (a : K) :
    star (((p₁.tensor q₁).comp rbar₁).app a) *
        Z.rhoAt a a (((q₂.tensor p₂).comp r₂).app a) = 0 := by
  have h1 : star (p₁.app a) * Z.rhoAt a a (((q₂.tensor p₂).comp r₂).app a) =
      X₁.rhoAt a a (((q₂.tensor p₂).comp r₂).app a) * star (p₁.app a) := by
    simpa only [Intertwiner.star_app] using
      p₁.star.app_mul_rhoAt a (((q₂.tensor p₂).comp r₂).mem_alg a)
  have hq : star (q₁.app a) * q₂.app a = 0 := by
    simpa only [Intertwiner.comp_app, Intertwiner.star_app, Intertwiner.zero_app] using
      congrArg (fun t => t.app a) hcross
  have hstar : star ((p₁.tensor q₁).app a) =
      X₁.rhoAt a a (star (q₁.app a)) * star (p₁.app a) := by
    rw [← Intertwiner.star_app, Intertwiner.tensor_star,
      Intertwiner.tensor_app_symm p₁.star q₁.star a, Intertwiner.star_app, Intertwiner.star_app]
  rw [Intertwiner.comp_app, star_mul, hstar]
  simp only [mul_assoc]
  rw [h1, ← mul_assoc (X₁.rhoAt a a (star (q₁.app a))), ← X₁.rhoAt_mul, Intertwiner.comp_app,
    Intertwiner.tensor_app, ← mul_assoc (star (q₁.app a)), ← mul_assoc (star (q₁.app a)),
    hq, zero_mul, zero_mul, X₁.rhoAt_zero, zero_mul, mul_zero]

private theorem directSum_diag_term {X Xbar Z Zbar : CovariantCocycle net}
    (p : Intertwiner X Z) (q : Intertwiner Xbar Zbar)
    (hq : q.star.comp q = Intertwiner.id Xbar)
    {r : Intertwiner (unitCocycle net) (Xbar.tensor X)}
    {rbar : Intertwiner (unitCocycle net) (X.tensor Xbar)}
    (hpair : ∀ a : K, star (rbar.app a) * X.rhoAt a a (r.app a) = 1) (a : K) :
    star (((p.tensor q).comp rbar).app a) * Z.rhoAt a a (((q.tensor p).comp r).app a) =
      p.app a * star (p.app a) := by
  have h1 : star (p.app a) * Z.rhoAt a a (((q.tensor p).comp r).app a) =
      X.rhoAt a a (((q.tensor p).comp r).app a) * star (p.app a) := by
    simpa only [Intertwiner.star_app] using
      p.star.app_mul_rhoAt a (((q.tensor p).comp r).mem_alg a)
  have hq_a : star (q.app a) * q.app a = 1 := by
    simpa only [Intertwiner.comp_app, Intertwiner.star_app, Intertwiner.id_app] using
      congrArg (fun t => t.app a) hq
  have hrbar_p : star (rbar.app a) * (X.tensor Xbar).rhoAt a a (p.app a) =
      p.app a * star (rbar.app a) := by
    simpa only [Intertwiner.star_app, unitCocycle_rhoAt] using
      rbar.star.app_mul_rhoAt a (p.mem_alg a)
  have hstar : star ((p.tensor q).app a) = X.rhoAt a a (star (q.app a)) * star (p.app a) := by
    rw [← Intertwiner.star_app, Intertwiner.tensor_star,
      Intertwiner.tensor_app_symm p.star q.star a, Intertwiner.star_app, Intertwiner.star_app]
  calc star (((p.tensor q).comp rbar).app a) * Z.rhoAt a a (((q.tensor p).comp r).app a)
      = star (rbar.app a) * X.rhoAt a a (star (q.app a)) *
          (star (p.app a) * Z.rhoAt a a (((q.tensor p).comp r).app a)) := by
        rw [Intertwiner.comp_app, star_mul, hstar]
        simp only [mul_assoc]
    _ = star (rbar.app a) * (X.rhoAt a a (star (q.app a)) *
          X.rhoAt a a (((q.tensor p).comp r).app a)) * star (p.app a) := by
        rw [h1]; simp only [mul_assoc]
    _ = star (rbar.app a) * (X.rhoAt a a (Xbar.rhoAt a a (p.app a)) *
          X.rhoAt a a (r.app a)) * star (p.app a) := by
        rw [← X.rhoAt_mul]
        simp only [Intertwiner.comp_app, Intertwiner.tensor_app, ← mul_assoc, hq_a, one_mul,
          X.rhoAt_mul]
    _ = (star (rbar.app a) * (X.tensor Xbar).rhoAt a a (p.app a)) *
          X.rhoAt a a (r.app a) * star (p.app a) := by
        rw [rhoAt_tensor_eq X Xbar le_rfl (p.mem_alg a)]; simp only [mul_assoc]
    _ = p.app a * (star (rbar.app a) * X.rhoAt a a (r.app a)) * star (p.app a) := by
        rw [hrbar_p]; simp only [mul_assoc]
    _ = p.app a * star (p.app a) := by rw [hpair a, mul_one]

private theorem directSum_conj_eq_aux {X Y Z Xbar Ybar Zbar : CovariantCocycle net}
    {w : Intertwiner X Z} {v : Intertwiner Y Z}
    {wbar : Intertwiner Xbar Zbar} {vbar : Intertwiner Ybar Zbar}
    (hsum : w.comp w.star + v.comp v.star = Intertwiner.id Z)
    (hwbar : wbar.star.comp wbar = Intertwiner.id Xbar)
    (hvbar : vbar.star.comp vbar = Intertwiner.id Ybar)
    (hwv_bar : wbar.star.comp vbar = 0) (hvw_bar : vbar.star.comp wbar = 0)
    {rX : Intertwiner (unitCocycle net) (Xbar.tensor X)}
    {rbarX : Intertwiner (unitCocycle net) (X.tensor Xbar)}
    {rY : Intertwiner (unitCocycle net) (Ybar.tensor Y)}
    {rbarY : Intertwiner (unitCocycle net) (Y.tensor Ybar)}
    (hX : ∀ a : K, star (rbarX.app a) * X.rhoAt a a (rX.app a) = 1)
    (hY : ∀ a : K, star (rbarY.app a) * Y.rhoAt a a (rY.app a) = 1) (a : K) :
    star (((w.tensor wbar).comp rbarX + (v.tensor vbar).comp rbarY).app a) *
        Z.rhoAt a a (((wbar.tensor w).comp rX + (vbar.tensor v).comp rY).app a) = 1 := by
  simp only [Intertwiner.add_app, star_add, Z.rhoAt_add, add_mul, mul_add]
  rw [directSum_diag_term w wbar hwbar hX a,
    directSum_cross_term w wbar v vbar rbarX rY hwv_bar a,
    directSum_cross_term v vbar w wbar rbarY rX hvw_bar a,
    directSum_diag_term v vbar hvbar hY a, add_zero, zero_add]
  simpa only [Intertwiner.add_app, Intertwiner.comp_app, Intertwiner.star_app, Intertwiner.id_app]
    using congrArg (fun t => t.app a) hsum

/-- Direct sum of two conjugate pairs `(X, Xbar)` and `(Y, Ybar)` is a conjugate pair
`(Z, Zbar)` via `rZ = (wbar ⊗ w) ∘ rX + (vbar ⊗ v) ∘ rY` and
`rbarZ = (w ⊗ wbar) ∘ rbarX + (v ⊗ vbar) ∘ rbarY`. -/
theorem IsConjugatePair.of_binaryDirectSum {X Y Z Xbar Ybar Zbar : CovariantCocycle net}
    {w : Intertwiner X Z} {v : Intertwiner Y Z}
    {wbar : Intertwiner Xbar Zbar} {vbar : Intertwiner Ybar Zbar}
    (hw : w.star.comp w = Intertwiner.id X) (hv : v.star.comp v = Intertwiner.id Y)
    (hsum : w.comp w.star + v.comp v.star = Intertwiner.id Z)
    (hwbar : wbar.star.comp wbar = Intertwiner.id Xbar)
    (hvbar : vbar.star.comp vbar = Intertwiner.id Ybar)
    (hsum_bar : wbar.comp wbar.star + vbar.comp vbar.star = Intertwiner.id Zbar)
    {rX : Intertwiner (unitCocycle net) (Xbar.tensor X)}
    {rbarX : Intertwiner (unitCocycle net) (X.tensor Xbar)}
    {rY : Intertwiner (unitCocycle net) (Ybar.tensor Y)}
    {rbarY : Intertwiner (unitCocycle net) (Y.tensor Ybar)}
    (hX : IsConjugatePair X Xbar rX rbarX) (hY : IsConjugatePair Y Ybar rY rbarY) :
    IsConjugatePair Z Zbar
      ((wbar.tensor w).comp rX + (vbar.tensor v).comp rY)
      ((w.tensor wbar).comp rbarX + (v.tensor vbar).comp rbarY) := by
  have hds := binaryDirectSumIncl_isDirectSum hw hv hsum
  have hwv : w.star.comp v = 0 := hds.starHom_comp_of_ne (i := 1) (j := 0) (by simp)
  have hvw : v.star.comp w = 0 := hds.starHom_comp_of_ne (i := 0) (j := 1) (by simp)
  have hds_bar := binaryDirectSumIncl_isDirectSum hwbar hvbar hsum_bar
  have hwv_bar : wbar.star.comp vbar = 0 :=
    hds_bar.starHom_comp_of_ne (i := 1) (j := 0) (by simp)
  have hvw_bar : vbar.star.comp wbar = 0 :=
    hds_bar.starHom_comp_of_ne (i := 0) (j := 1) (by simp)
  have hXapp := isConjugatePair_iff_app.mp hX
  have hYapp := isConjugatePair_iff_app.mp hY
  exact isConjugatePair_iff_app.mpr
    ⟨directSum_conj_eq_aux hsum hwbar hvbar hwv_bar hvw_bar hXapp.1 hYapp.1,
     directSum_conj_eq_aux hsum_bar hw hv hwv hvw hXapp.2 hYapp.2⟩

/-- Any cocycle decomposing into `k + 2` orthogonal summands on a nontrivial Hilbert space forces
every local algebra `𝒜(o)` to contain a nontrivial orthogonal projection. -/
theorem ObservableNet.hasNonTrivialLocalAlgebras_of_orthogonal_summands [Nontrivial H]
    {k : ℕ} {S : Fin (k + 2) → CovariantCocycle net} {Z : CovariantCocycle net}
    {w : ∀ i, Intertwiner (S i) Z}
    (hw_iso : ∀ i, (w i).star.comp (w i) = Intertwiner.id (S i))
    (horth : ∀ i j, i ≠ j → (w i).star.comp (w j) = 0) :
    net.HasNonTrivialLocalAlgebras := fun o => by
  let E : H →L[ℂ] H := ((w 0).comp (w 0).star).app o
  have hE_proj : (covariantCocycleCStarCategory net).IsStarProjection ((w 0).comp (w 0).star) :=
    CStarCategory.IsIsometry.isStarProjection_comp_starHom (hw_iso 0)
  refine ⟨E, mul_mem ((w 0).mem_alg o) (star_mem ((w 0).mem_alg o)),
    isStarProjection_intertwiner_app hE_proj o, ?_, ?_⟩
  · intro h0
    have hmul : star ((w 0).app o) * E * (w 0).app o = 0 := by rw [h0, mul_zero, zero_mul]
    have hw0 : star ((w 0).app o) * (w 0).app o = 1 := by
      simpa only [Intertwiner.comp_app, Intertwiner.star_app, Intertwiner.id_app] using
        congrArg (fun t => t.app o) (hw_iso 0)
    have h1 : star ((w 0).app o) * E * (w 0).app o = 1 := by
      dsimp only [E]
      rw [Intertwiner.comp_app, Intertwiner.star_app, ← mul_assoc, hw0, one_mul, hw0]
    exact one_ne_zero (h1.symm.trans hmul)
  · intro h1
    have hmul : star ((w 1).app o) * E * (w 1).app o = 1 := by
      rw [h1, mul_one]
      simpa only [Intertwiner.comp_app, Intertwiner.star_app, Intertwiner.id_app] using
        congrArg (fun t => t.app o) (hw_iso 1)
    have h10 : star ((w 1).app o) * (w 0).app o = 0 := by
      simpa only [Intertwiner.comp_app, Intertwiner.star_app, Intertwiner.zero_app] using
        congrArg (fun t => t.app o) (horth 1 0 (by simp))
    have h0 : star ((w 1).app o) * E * (w 1).app o = 0 := by
      dsimp only [E]
      rw [Intertwiner.comp_app, Intertwiner.star_app, ← mul_assoc, h10]
      simp only [zero_mul]
    exact one_ne_zero (hmul.symm.trans h0)

private theorem isConjugatePair_of_unitaryIso {X Z Xbar : CovariantCocycle net}
    (u : Intertwiner X Z) (hu1 : u.star.comp u = Intertwiner.id X)
    (hu2 : u.comp u.star = Intertwiner.id Z)
    {r0 : Intertwiner (unitCocycle net) (Xbar.tensor X)}
    {rbar0 : Intertwiner (unitCocycle net) (X.tensor Xbar)}
    (hpair : IsConjugatePair X Xbar r0 rbar0) :
    IsConjugatePair Z Xbar (((Intertwiner.id Xbar).tensor u).comp r0)
      ((u.tensor (Intertwiner.id Xbar)).comp rbar0) := by
  have happ := isConjugatePair_iff_app.mp hpair
  refine isConjugatePair_iff_app.mpr ⟨fun a => ?_, fun a => ?_⟩
  · have hus : star (u.app a) * Z.rhoAt a a (Xbar.rhoAt a a (u.app a) * r0.app a) =
        X.rhoAt a a (Xbar.rhoAt a a (u.app a) * r0.app a) * star (u.app a) := by
      simpa only [Intertwiner.star_app] using u.star.app_mul_rhoAt a
        (mul_mem (Xbar.rhoAt_mem_alg_of_le le_rfl (u.mem_alg a)) (r0.mem_alg a))
    have hrbar0 : star (rbar0.app a) * (X.tensor Xbar).rhoAt a a (u.app a) =
        u.app a * star (rbar0.app a) := by
      simpa only [Intertwiner.star_app, unitCocycle_rhoAt] using
        rbar0.star.app_mul_rhoAt a (u.mem_alg a)
    have hu2a : u.app a * star (u.app a) = 1 := by
      simpa only [Intertwiner.comp_app, Intertwiner.star_app, Intertwiner.id_app] using
        congrArg (fun t => t.app a) hu2
    calc star (((u.tensor (Intertwiner.id Xbar)).comp rbar0).app a) *
          Z.rhoAt a a ((((Intertwiner.id Xbar).tensor u).comp r0).app a)
        = star (rbar0.app a) * (star (u.app a) *
            Z.rhoAt a a (Xbar.rhoAt a a (u.app a) * r0.app a)) := by
          simp only [Intertwiner.comp_app, Intertwiner.tensor_app, Intertwiner.id_app,
            X.rhoAt_one, mul_one, one_mul, star_mul, mul_assoc]
      _ = (star (rbar0.app a) * (X.tensor Xbar).rhoAt a a (u.app a)) *
            X.rhoAt a a (r0.app a) * star (u.app a) := by
          rw [hus, X.rhoAt_mul, rhoAt_tensor_eq X Xbar le_rfl (u.mem_alg a)]
          simp only [mul_assoc]
      _ = u.app a * (star (rbar0.app a) * X.rhoAt a a (r0.app a)) * star (u.app a) := by
          rw [hrbar0]; simp only [mul_assoc]
      _ = 1 := by rw [happ.1 a, mul_one, hu2a]
  · have hu1a : star (u.app a) * u.app a = 1 := by
      simpa only [Intertwiner.comp_app, Intertwiner.star_app, Intertwiner.id_app] using
        congrArg (fun t => t.app a) hu1
    calc star ((((Intertwiner.id Xbar).tensor u).comp r0).app a) *
          Xbar.rhoAt a a (((u.tensor (Intertwiner.id Xbar)).comp rbar0).app a)
        = star (r0.app a) * (Xbar.rhoAt a a (star (u.app a)) * Xbar.rhoAt a a (u.app a)) *
            Xbar.rhoAt a a (rbar0.app a) := by
          simp only [Intertwiner.comp_app, Intertwiner.tensor_app, Intertwiner.id_app,
            one_mul, X.rhoAt_one, mul_one, star_mul, ← Xbar.rhoAt_star, Xbar.rhoAt_mul, mul_assoc]
      _ = 1 := by rw [← Xbar.rhoAt_mul, hu1a, Xbar.rhoAt_one, mul_one, happ.2 a]

private theorem hasConjugate_of_finiteDirectSum [Nontrivial H] :
    ∀ (k : ℕ) {S : Fin k → CovariantCocycle net} {Z : CovariantCocycle net}
      {w : ∀ i, Intertwiner (S i) Z},
      (∀ i, (S i).HasFiniteStatistics) →
      (∀ i, ∃ (Sbar : CovariantCocycle net)
        (r : Intertwiner (unitCocycle net) (Sbar.tensor (S i)))
        (rbar : Intertwiner (unitCocycle net) ((S i).tensor Sbar)),
        Sbar.HasFiniteStatistics ∧ IsConjugatePair (S i) Sbar r rbar) →
      (∀ i, (w i).star.comp (w i) = Intertwiner.id (S i)) →
      (∀ i j, i ≠ j → (w i).star.comp (w j) = 0) →
      (∑ i, (w i).comp (w i).star) = Intertwiner.id Z →
      ∃ (Zbar : CovariantCocycle net)
        (r : Intertwiner (unitCocycle net) (Zbar.tensor Z))
        (rbar : Intertwiner (unitCocycle net) (Z.tensor Zbar)),
        Zbar.HasFiniteStatistics ∧ IsConjugatePair Z Zbar r rbar
  | 0, _, Z, _, _, _, _, _, hsum => absurd hsum.symm (Intertwiner.id_ne_zero Z)
  | 1, S, Z, w, _, hS_conj, hw_iso, _, hsum => by
      rw [Fin.sum_univ_one] at hsum
      obtain ⟨S0bar, r0, rbar0, hS0bar_fin, hpair0⟩ := hS_conj 0
      exact ⟨S0bar, _, _, hS0bar_fin,
        isConjugatePair_of_unitaryIso (w 0) (hw_iso 0) hsum hpair0⟩
  | k + 2, S, Z, w, hS_fin, hS_conj, hw_iso, horth, hsum => by
      have hnt : net.HasNonTrivialLocalAlgebras :=
        net.hasNonTrivialLocalAlgebras_of_orthogonal_summands hw_iso horth
      let P_tail : Intertwiner Z Z := ∑ i : Fin (k + 1), (w i.succ).comp (w i.succ).star
      have hsum_split : (w 0).comp (w 0).star + P_tail = Intertwiner.id Z := by
        rw [← hsum, Fin.sum_univ_succ]
      have hP_proj : (covariantCocycleCStarCategory net).IsStarProjection P_tail := by
        rw [isStarProjection_intertwiner_iff]
        refine ⟨?_, ?_⟩
        · dsimp only [P_tail]; rw [Intertwiner.sum_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Intertwiner.comp_sum, Finset.sum_eq_single i]
          · rw [Intertwiner.comp_assoc, ← Intertwiner.comp_assoc (w i.succ).star, hw_iso i.succ,
              Intertwiner.id_comp]
          · intro j _ hji
            rw [Intertwiner.comp_assoc, ← Intertwiner.comp_assoc (w i.succ).star,
              horth i.succ j.succ ((Fin.succ_injective _).ne hji.symm), Intertwiner.zero_comp,
              Intertwiner.comp_zero]
          · exact fun hi => absurd (Finset.mem_univ i) hi
        · dsimp only [P_tail]; rw [Intertwiner.star_sum]
          exact Finset.sum_congr rfl fun i _ => by simp
      have hP_ne : P_tail ≠ 0 := by
        intro h0
        have h1 : (w (Fin.succ 0)).star.comp P_tail = 0 := by rw [h0, Intertwiner.comp_zero]
        dsimp only [P_tail] at h1
        rw [Intertwiner.comp_sum, Finset.sum_eq_single 0] at h1
        · rw [← Intertwiner.comp_assoc, hw_iso (Fin.succ 0), Intertwiner.id_comp] at h1
          have h2 : Intertwiner.id (S (Fin.succ 0)) = 0 := by
            rw [← hw_iso (Fin.succ 0), h1, Intertwiner.zero_comp]
          exact Intertwiner.id_ne_zero _ h2
        · intro j _ hj0
          rw [← Intertwiner.comp_assoc,
            horth (Fin.succ 0) j.succ ((Fin.succ_injective _).ne hj0.symm), Intertwiner.zero_comp]
        · exact fun h => absurd (Finset.mem_univ 0) h
      obtain ⟨W, u, hu_iso, hu_proj⟩ := exists_subobject_of_isStarProjection P_tail hP_proj hP_ne
      let w' : ∀ i : Fin (k + 1), Intertwiner (S i.succ) W := fun i => u.star.comp (w i.succ)
      have hPw : ∀ i : Fin (k + 1), P_tail.comp (w i.succ) = w i.succ := fun i => by
        have h0w : ((w 0).comp (w 0).star).comp (w i.succ) = 0 := by
          rw [Intertwiner.comp_assoc, horth 0 i.succ (Fin.succ_ne_zero i).symm,
            Intertwiner.comp_zero]
        have h1 := congrArg (fun t => t.comp (w i.succ)) hsum_split
        rwa [Intertwiner.add_comp, h0w, zero_add, Intertwiner.id_comp] at h1
      have hw'_iso : ∀ i : Fin (k + 1), (w' i).star.comp (w' i) = Intertwiner.id (S i.succ) :=
        fun i => by
          dsimp only [w']
          rw [Intertwiner.star_comp, Intertwiner.star_involutive, Intertwiner.comp_assoc,
            ← Intertwiner.comp_assoc u u.star, hu_proj, hPw i, hw_iso i.succ]
      have hw'_orth : ∀ i j : Fin (k + 1), i ≠ j → (w' i).star.comp (w' j) = 0 :=
        fun i j hij => by
          dsimp only [w']
          rw [Intertwiner.star_comp, Intertwiner.star_involutive, Intertwiner.comp_assoc,
            ← Intertwiner.comp_assoc u u.star, hu_proj, hPw j,
            horth i.succ j.succ ((Fin.succ_injective _).ne hij)]
      have hw'_sum : (∑ i : Fin (k + 1), (w' i).comp (w' i).star) = Intertwiner.id W := by
        have hterm : ∀ i : Fin (k + 1), (w' i).comp (w' i).star =
            u.star.comp (((w i.succ).comp (w i.succ).star).comp u) := fun i => by
          dsimp only [w']; simp [Intertwiner.comp_assoc]
        simp_rw [hterm]
        rw [← Intertwiner.comp_sum Finset.univ, ← Intertwiner.sum_comp Finset.univ]
        change u.star.comp (P_tail.comp u) = Intertwiner.id W
        rw [← hu_proj, Intertwiner.comp_assoc, hu_iso, Intertwiner.comp_id, hu_iso]
      obtain ⟨Wbar, rW, rbarW, hWbar_fin, hW_pair⟩ :=
        hasConjugate_of_finiteDirectSum (k + 1) (fun i => hS_fin i.succ) (fun i => hS_conj i.succ)
          hw'_iso hw'_orth hw'_sum
      obtain ⟨S0bar, r0, rbar0, hS0bar_fin, h0_pair⟩ := hS_conj 0
      obtain ⟨Zbar, wbar, vbar, hwbar_iso, hvbar_iso, hsum_bar⟩ :=
        exists_directSum_of_hasNonTrivialLocalAlgebras hnt S0bar Wbar
      have hZbar_fin : Zbar.HasFiniteStatistics :=
        CovariantCocycle.HasFiniteStatistics.of_binaryDirectSum hwbar_iso hvbar_iso hsum_bar
          hS0bar_fin hWbar_fin
      exact ⟨Zbar, _, _, hZbar_fin,
        IsConjugatePair.of_binaryDirectSum (hw_iso 0) hu_iso (by rw [hu_proj, hsum_split])
          hwbar_iso hvbar_iso hsum_bar h0_pair hW_pair⟩

/-- **Main Theorem (`main.tex:2208–2210`)**: every covariant 1-cocycle `X` with finite statistics
admits a conjugate `Xbar` that also has finite statistics, unconditionally on `H`. -/
theorem hasConjugate_finiteStat_with_hasFiniteStatistics {X : CovariantCocycle net}
    (hX : X.HasFiniteStatistics) :
    ∃ (Xbar : CovariantCocycle net)
      (r : Intertwiner (unitCocycle net) (Xbar.tensor X))
      (rbar : Intertwiner (unitCocycle net) (X.tensor Xbar)),
      Xbar.HasFiniteStatistics ∧ IsConjugatePair X Xbar r rbar := by
  by_cases hH : Nontrivial H
  · obtain ⟨k, S, w, hS, hw_iso, horth, hw_sum⟩ :=
      exists_irreducible_decomposition_of_hasFiniteStatistics hX
    exact hasConjugate_of_finiteDirectSum k (fun i => (hS i).2)
      (fun i => (hS i).1.hasConjugate_of_hasFiniteStatistics (hS i).2) hw_iso horth hw_sum
  · rw [not_nontrivial_iff_subsingleton] at hH
    refine ⟨X, 0, 0, hX, isConjugatePair_iff_app.mpr
      ⟨fun _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _,
       fun _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _⟩⟩

/-- **Main Theorem (`main.tex:2208–2210`)**: every covariant 1-cocycle with finite statistics
has a conjugate in `Z^1_c(\mathcal{A}_K)`. -/
theorem hasConjugate_of_hasFiniteStatistics {X : CovariantCocycle net}
    (hX : X.HasFiniteStatistics) : X.HasConjugate :=
  let ⟨Xbar, r, rbar, _, hpair⟩ := hasConjugate_finiteStat_with_hasFiniteStatistics hX
  ⟨Xbar, r, rbar, hpair⟩

end DirectSumAndMainTheorem

/-! ### The symmetric rigid tensor $C^*$-category `FiniteStatCocycle net` -/

section FiniteStatCategory
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An object of the finite-statistics $C^*$-category $Z^1_{\mathrm{c,f}}(\mathcal{A}_K)$
(`main.tex:2175–2176`). -/
@[ext]
structure FiniteStatCocycle (net : ObservableNet K P H) where
  /-- Underlying covariant 1-cocycle. -/
  cocycle : CovariantCocycle net
  /-- Standard left-inverse witness ensuring finite statistics. -/
  hasFiniteStatistics : cocycle.HasFiniteStatistics

/-- Irreducibility of an object in `Z^1_{c,f}(\mathcal{A}_K)`. -/
@[expose] def FiniteStatCocycle.IsIrreducible {net : ObservableNet K P H}
    (X : FiniteStatCocycle net) : Prop :=
  X.cocycle.IsIrreducible

theorem FiniteStatCocycle.isIrreducible_def {net : ObservableNet K P H}
    (X : FiniteStatCocycle net) :
    X.IsIrreducible = X.cocycle.IsIrreducible := rfl

@[simp] theorem FiniteStatCocycle.isIrreducible_iff {net : ObservableNet K P H}
    (X : FiniteStatCocycle net) :
    X.IsIrreducible ↔ X.cocycle.IsIrreducible := Iff.rfl

/-- The Banach $*$-category underlying `Z^1_{c,f}(\mathcal{A}_K)`. -/
@[expose] noncomputable def finiteStatCocycleBanach (net : ObservableNet K P H) :
    BanachStarCategory.{max uK uP uH, max uK uH} where
  Obj := FiniteStatCocycle net
  Hom X Y := Intertwiner X.cocycle Y.cocycle
  instNormedAddCommGroup _ _ := instNormedAddCommGroupIntertwiner
  instNormedSpace _ _ := instNormedSpaceIntertwiner
  instCompleteSpace _ _ := instCompleteSpaceIntertwiner
  comp := Intertwiner.comp
  comp_assoc := Intertwiner.comp_assoc
  add_comp := Intertwiner.add_comp
  comp_add := Intertwiner.comp_add
  smul_comp := Intertwiner.smul_comp
  comp_smul := Intertwiner.comp_smul
  norm_comp_le := Intertwiner.norm_comp_le
  starHom := Intertwiner.star
  starHom_involutive := Intertwiner.star_involutive
  starHom_add := Intertwiner.star_add
  starHom_smul := Intertwiner.star_smul
  starHom_comp := Intertwiner.star_comp

/-- The unital $C^*$-category `Z^1_{c,f}(\mathcal{A}_K)` of finite-statistics covariant
1-cocycles and intertwiners (`main.tex:2187–2190`). -/
@[expose] noncomputable def finiteStatCocycleCStarCategory (net : ObservableNet K P H) :
    CStarCategory.{max uK uP uH, max uK uH} where
  toBanachStarCategory := finiteStatCocycleBanach net
  norm_star_comp_self := Intertwiner.norm_star_comp_self
  exists_star_comp_self {X _} a :=
    (covariantCocycleCStarCategory net).exists_star_comp_self (x := X.cocycle) a

@[simp] theorem finiteStatCocycleCStarCategory_obj (net : ObservableNet K P H) :
    (finiteStatCocycleCStarCategory net).Obj = FiniteStatCocycle net := rfl

@[simp] theorem finiteStatCocycleCStarCategory_hom (net : ObservableNet K P H)
    (X Y : FiniteStatCocycle net) :
    (finiteStatCocycleCStarCategory net).Hom X Y = Intertwiner X.cocycle Y.cocycle := rfl

@[simp] theorem finiteStatCocycleCStarCategory_comp (net : ObservableNet K P H)
    {X Y Z : FiniteStatCocycle net}
    (s : Intertwiner Y.cocycle Z.cocycle) (t : Intertwiner X.cocycle Y.cocycle) :
    (finiteStatCocycleCStarCategory net).comp s t = s.comp t := rfl

@[simp] theorem finiteStatCocycleCStarCategory_starHom (net : ObservableNet K P H)
    {X Y : FiniteStatCocycle net} (t : Intertwiner X.cocycle Y.cocycle) :
    (finiteStatCocycleCStarCategory net).starHom t = t.star := rfl

/-- Canonical `HasIdentities` instance on `finiteStatCocycleCStarCategory net`. -/
scoped instance instHasIdentitiesFiniteStatCocycle (net : ObservableNet K P H) :
    (finiteStatCocycleCStarCategory net).HasIdentities where
  idObj X := Intertwiner.id X.cocycle
  idObj_comp := Intertwiner.id_comp
  comp_idObj := Intertwiner.comp_id

@[simp] theorem finiteStatCocycleCStarCategory_idObj (net : ObservableNet K P H)
    (X : FiniteStatCocycle net) :
    (finiteStatCocycleCStarCategory net).idObj X = Intertwiner.id X.cocycle := rfl

theorem isStarProjection_finiteStatCocycle_iff {net : ObservableNet K P H}
    {X : FiniteStatCocycle net} (e : Intertwiner X.cocycle X.cocycle) :
    (finiteStatCocycleCStarCategory net).IsStarProjection e ↔ e.comp e = e ∧ e.star = e :=
  (finiteStatCocycleCStarCategory net).isStarProjection_iff e

theorem isIsometry_finiteStatCocycle_iff {net : ObservableNet K P H}
    {X Y : FiniteStatCocycle net} (w : Intertwiner X.cocycle Y.cocycle) :
    (finiteStatCocycleCStarCategory net).IsIsometry w ↔
      w.star.comp w = Intertwiner.id X.cocycle :=
  (finiteStatCocycleCStarCategory net).isIsometry_iff w

theorem isUnitary_finiteStatCocycle_iff {net : ObservableNet K P H}
    {X Y : FiniteStatCocycle net} (u : Intertwiner X.cocycle Y.cocycle) :
    (finiteStatCocycleCStarCategory net).IsUnitary u ↔
      u.star.comp u = Intertwiner.id X.cocycle ∧ u.comp u.star = Intertwiner.id Y.cocycle :=
  (finiteStatCocycleCStarCategory net).isUnitary_iff u

/-- Mathlib `CategoryTheory.Category` instance on `FiniteStatCocycle net`. -/
scoped instance instCategoryFiniteStatCocycle (net : ObservableNet K P H) :
    CategoryTheory.Category.{max uK uH, max uK uP uH} (FiniteStatCocycle net) where
  Hom X Y := Intertwiner X.cocycle Y.cocycle
  id X := Intertwiner.id X.cocycle
  comp f g := g.comp f
  id_comp f := Intertwiner.comp_id f
  comp_id f := Intertwiner.id_comp f
  assoc f g h := (Intertwiner.comp_assoc h g f).symm

theorem finiteStat_category_hom_def {net : ObservableNet K P H} (X Y : FiniteStatCocycle net) :
    (X ⟶ Y) = Intertwiner X.cocycle Y.cocycle := rfl

@[simp] theorem finiteStat_category_id_app {net : ObservableNet K P H}
    (X : FiniteStatCocycle net) (a : K) :
    ((𝟙 X : Intertwiner X.cocycle X.cocycle)).app a = 1 := rfl

@[simp] theorem finiteStat_category_comp_app {net : ObservableNet K P H}
    {X Y Z : FiniteStatCocycle net} (f : X ⟶ Y) (g : Y ⟶ Z) (a : K) :
    (f ≫ g).app a = g.app a * f.app a := rfl

/-- Scoped `MonoidalCategoryStruct` on `FiniteStatCocycle net`. -/
noncomputable scoped instance instMonoidalCategoryStructFiniteStatCocycle
    {net : ObservableNet K P H} :
    MonoidalCategoryStruct (FiniteStatCocycle net) where
  tensorObj X Y :=
    ⟨X.cocycle.tensor Y.cocycle, X.hasFiniteStatistics.tensor Y.hasFiniteStatistics⟩
  whiskerLeft X {_ _} f := (Intertwiner.id X.cocycle).tensor f
  whiskerRight {_ _} f Y := f.tensor (Intertwiner.id Y.cocycle)
  tensorHom f g := f.tensor g
  tensorUnit := ⟨unitCocycle net, hasFiniteStatistics_unitCocycle net⟩
  associator X Y Z :=
    eqToIso (FiniteStatCocycle.ext (tensor_assoc X.cocycle Y.cocycle Z.cocycle))
  leftUnitor X := eqToIso (FiniteStatCocycle.ext (unitCocycle_tensor X.cocycle))
  rightUnitor X := eqToIso (FiniteStatCocycle.ext (tensor_unitCocycle X.cocycle))

@[simp] private theorem finiteStat_eqToHom_app {net : ObservableNet K P H}
    {X Y : FiniteStatCocycle net} (h : X = Y) (a : K) :
    (eqToHom h : X ⟶ Y).app a = 1 := by subst h; rfl

private theorem finiteStat_whiskerLeft_eqToHom_app {net : ObservableNet K P H}
    (W : FiniteStatCocycle net) {X Y : FiniteStatCocycle net} (h : X = Y) (a : K) :
    (W ◁ eqToHom h).app a = 1 := by
  subst h; change ((Intertwiner.id W.cocycle).tensor (Intertwiner.id X.cocycle)).app a = 1; simp

private theorem finiteStat_whiskerRight_eqToHom_app {net : ObservableNet K P H}
    {X Y : FiniteStatCocycle net} (h : X = Y) (Z : FiniteStatCocycle net) (a : K) :
    (eqToHom h ▷ Z).app a = 1 := by
  subst h; change ((Intertwiner.id X.cocycle).tensor (Intertwiner.id Z.cocycle)).app a = 1; simp

private theorem finiteStat_whiskerLeft_app {net : ObservableNet K P H}
    (X : FiniteStatCocycle net) {Y Z : FiniteStatCocycle net} (f : Y ⟶ Z) (a : K) :
    (X ◁ f).app a = X.cocycle.rhoAt a a (f.app a) := by
  change ((Intertwiner.id X.cocycle).tensor f).app a = _; simp

private theorem finiteStat_whiskerRight_app {net : ObservableNet K P H}
    {X Y : FiniteStatCocycle net} (f : X ⟶ Y) (Z : FiniteStatCocycle net) (a : K) :
    (f ▷ Z).app a = f.app a := by
  change (f.tensor (Intertwiner.id Z.cocycle)).app a = _; simp

private theorem finiteStat_associator_hom_app {net : ObservableNet K P H}
    (X Y Z : FiniteStatCocycle net) (a : K) :
    (α_ X Y Z).hom.app a = 1 :=
  finiteStat_eqToHom_app (FiniteStatCocycle.ext (tensor_assoc X.cocycle Y.cocycle Z.cocycle)) a

private theorem finiteStat_associator_inv_app {net : ObservableNet K P H}
    (X Y Z : FiniteStatCocycle net) (a : K) :
    (α_ X Y Z).inv.app a = 1 :=
  finiteStat_eqToHom_app
    (FiniteStatCocycle.ext (tensor_assoc X.cocycle Y.cocycle Z.cocycle)).symm a

private theorem finiteStat_leftUnitor_hom_app {net : ObservableNet K P H}
    (X : FiniteStatCocycle net) (a : K) :
    (λ_ X).hom.app a = 1 :=
  finiteStat_eqToHom_app (FiniteStatCocycle.ext (unitCocycle_tensor X.cocycle)) a

private theorem finiteStat_leftUnitor_inv_app {net : ObservableNet K P H}
    (X : FiniteStatCocycle net) (a : K) :
    (λ_ X).inv.app a = 1 :=
  finiteStat_eqToHom_app (FiniteStatCocycle.ext (unitCocycle_tensor X.cocycle)).symm a

private theorem finiteStat_rightUnitor_hom_app {net : ObservableNet K P H}
    (X : FiniteStatCocycle net) (a : K) :
    (ρ_ X).hom.app a = 1 :=
  finiteStat_eqToHom_app (FiniteStatCocycle.ext (tensor_unitCocycle X.cocycle)) a

private theorem finiteStat_rightUnitor_inv_app {net : ObservableNet K P H}
    (X : FiniteStatCocycle net) (a : K) :
    (ρ_ X).inv.app a = 1 :=
  finiteStat_eqToHom_app (FiniteStatCocycle.ext (tensor_unitCocycle X.cocycle)).symm a

/-- Scoped strict `MonoidalCategory` instance on `FiniteStatCocycle net`. -/
noncomputable scoped instance instMonoidalCategoryFiniteStatCocycle
    {net : ObservableNet K P H} :
    MonoidalCategory (FiniteStatCocycle net) where
  tensorHom_def f g := by
    let a : K := CausalPoset.nonempty.some; refine Intertwiner.ext_at a ?_
    change (f.tensor g).app a =
      ((Intertwiner.id _).tensor g).app a * (f.tensor (Intertwiner.id _)).app a
    simp only [Intertwiner.tensor_app, Intertwiner.id_app, CovariantCocycle.rhoAt_one,
      one_mul, mul_one]
    exact f.app_mul_rhoAt a (g.mem_alg a)
  id_tensorHom_id X₁ X₂ := Intertwiner.tensor_id X₁.cocycle X₂.cocycle
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := (Intertwiner.tensor_comp g₁ f₁ g₂ f₂).symm
  whiskerLeft_id X Y := Intertwiner.tensor_id X.cocycle Y.cocycle
  id_whiskerRight X Y := Intertwiner.tensor_id X.cocycle Y.cocycle
  associator_naturality f₁ f₂ f₃ := by
    let a : K := CausalPoset.nonempty.some; refine Intertwiner.ext_at a ?_
    have h : ((f₁ ⊗ₘ f₂) ⊗ₘ f₃).app a = (f₁ ⊗ₘ f₂ ⊗ₘ f₃).app a := by
      change ((f₁.tensor f₂).tensor f₃).app a = (f₁.tensor (f₂.tensor f₃)).app a
      simp only [Intertwiner.tensor_app, mul_assoc, CovariantCocycle.rhoAt_mul]
      rw [rhoAt_tensor_eq _ _ le_rfl (f₃.mem_alg a)]
    simpa only [finiteStat_category_comp_app, finiteStat_associator_hom_app, one_mul, mul_one]
      using h
  leftUnitor_naturality f :=
    Intertwiner.ext (funext fun a => by
      have h1 : (𝟙_ (FiniteStatCocycle net) ◁ f).app a = f.app a := by
        rw [finiteStat_whiskerLeft_app]
        change (unitCocycle net).rhoAt a a (f.app a) = f.app a
        exact unitCocycle_rhoAt a a (f.app a)
      simp only [finiteStat_category_comp_app, finiteStat_leftUnitor_hom_app, one_mul, mul_one,
        h1])
  rightUnitor_naturality f :=
    Intertwiner.ext (funext fun a => by
      simp [finiteStat_rightUnitor_hom_app, finiteStat_whiskerRight_app])
  pentagon W X Y Z := by
    let a : K := CausalPoset.nonempty.some; refine Intertwiner.ext_at a ?_
    rw [finiteStat_category_comp_app, finiteStat_category_comp_app, finiteStat_category_comp_app,
      finiteStat_associator_hom_app, finiteStat_associator_hom_app,
      show (W ◁ (α_ X Y Z).hom).app a = 1 from
        finiteStat_whiskerLeft_eqToHom_app W (FiniteStatCocycle.ext (tensor_assoc _ _ _)) a,
      show ((α_ W X Y).hom ▷ Z).app a = 1 from
        finiteStat_whiskerRight_eqToHom_app (FiniteStatCocycle.ext (tensor_assoc _ _ _)) Z a,
      finiteStat_associator_hom_app, one_mul, one_mul]
  triangle X Y := by
    let a : K := CausalPoset.nonempty.some; refine Intertwiner.ext_at a ?_
    rw [finiteStat_category_comp_app, finiteStat_associator_hom_app,
      show (X ◁ (λ_ Y).hom).app a = 1 from
        finiteStat_whiskerLeft_eqToHom_app X (FiniteStatCocycle.ext (unitCocycle_tensor _)) a,
      show ((ρ_ X).hom ▷ Y).app a = 1 from
        finiteStat_whiskerRight_eqToHom_app (FiniteStatCocycle.ext (tensor_unitCocycle _)) Y a,
      one_mul]

/-- The permutation symmetry `ε(X, Y)` bundled as a categorical isomorphism `X ⊗ Y ≅ Y ⊗ X`
in `FiniteStatCocycle net`. -/
@[expose] noncomputable def finiteStatBraidingIso {net : ObservableNet K P H}
    (X Y : FiniteStatCocycle net) : X ⊗ Y ≅ Y ⊗ X where
  hom := braiding X.cocycle Y.cocycle
  inv := braiding Y.cocycle X.cocycle
  hom_inv_id := braiding_symmetry X.cocycle Y.cocycle
  inv_hom_id := braiding_symmetry Y.cocycle X.cocycle

@[simp] theorem finiteStatBraidingIso_hom {net : ObservableNet K P H}
    (X Y : FiniteStatCocycle net) :
    (finiteStatBraidingIso X Y).hom = braiding X.cocycle Y.cocycle := rfl

@[simp] theorem finiteStatBraidingIso_inv {net : ObservableNet K P H}
    (X Y : FiniteStatCocycle net) :
    (finiteStatBraidingIso X Y).inv = braiding Y.cocycle X.cocycle := rfl

/-- Scoped `BraidedCategory` instance on `FiniteStatCocycle net`. -/
noncomputable scoped instance instBraidedCategoryFiniteStatCocycle
    {net : ObservableNet K P H} :
    BraidedCategory (FiniteStatCocycle net) where
  braiding := finiteStatBraidingIso
  braiding_naturality_right X {_ _} f := (braiding_naturality (Intertwiner.id X.cocycle) f).symm
  braiding_naturality_left {_ _} f Z := (braiding_naturality f (Intertwiner.id Z.cocycle)).symm
  hexagon_forward X Y Z := by
    let a : K := CausalPoset.nonempty.some; refine Intertwiner.ext_at a ?_
    simp only [finiteStat_category_comp_app, finiteStat_associator_hom_app,
      finiteStat_whiskerLeft_app, finiteStat_whiskerRight_app, finiteStatBraidingIso_hom,
      braiding_app, one_mul, mul_one]
    exact braidOp_tensor_right X.cocycle Y.cocycle Z.cocycle a
  hexagon_reverse X Y Z := by
    let a : K := CausalPoset.nonempty.some; refine Intertwiner.ext_at a ?_
    simp only [finiteStat_category_comp_app, finiteStat_associator_inv_app,
      finiteStat_whiskerLeft_app, finiteStat_whiskerRight_app, finiteStatBraidingIso_hom,
      braiding_app, one_mul, mul_one]
    exact braidOp_tensor_left X.cocycle Y.cocycle Z.cocycle a

/-- Scoped `SymmetricCategory` instance on `FiniteStatCocycle net` (`main.tex:2187–2190`). -/
noncomputable scoped instance instSymmetricCategoryFiniteStatCocycle
    {net : ObservableNet K P H} :
    SymmetricCategory (FiniteStatCocycle net) where
  symmetry X Y := braiding_symmetry X.cocycle Y.cocycle

/-- Any solution `(r, rbar)` of `IsConjugatePair X.cocycle Y.cocycle r rbar` induces a Mathlib
`ExactPairing X Y` in `FiniteStatCocycle net`. -/
@[expose, implicit_reducible]
noncomputable def exactPairing_of_isConjugatePair {net : ObservableNet K P H}
    {X Y : FiniteStatCocycle net}
    {r : Intertwiner (unitCocycle net) (Y.cocycle.tensor X.cocycle)}
    {rbar : Intertwiner (unitCocycle net) (X.cocycle.tensor Y.cocycle)}
    (h : IsConjugatePair X.cocycle Y.cocycle r rbar) : ExactPairing X Y where
  coevaluation' := rbar
  evaluation' := r.star
  coevaluation_evaluation' := by
    have happ := (isConjugatePair_iff_app.mp h).2
    refine Intertwiner.ext (funext fun a => ?_)
    simp only [finiteStat_category_comp_app, finiteStat_whiskerLeft_app,
      finiteStat_whiskerRight_app, finiteStat_associator_inv_app, finiteStat_rightUnitor_hom_app,
      finiteStat_leftUnitor_inv_app, Intertwiner.star_app, mul_one]
    exact happ a
  evaluation_coevaluation' := by
    have happ := (isConjugatePair_iff_app.mp h).1
    refine Intertwiner.ext (funext fun a => ?_)
    simp only [finiteStat_category_comp_app, finiteStat_whiskerLeft_app,
      finiteStat_whiskerRight_app, finiteStat_associator_hom_app, finiteStat_leftUnitor_hom_app,
      finiteStat_rightUnitor_inv_app, Intertwiner.star_app, mul_one]
    simpa only [star_mul, star_star, ← X.cocycle.rhoAt_star, star_one] using
      congrArg star (happ a)

/-- Scoped `RightRigidCategory` instance on `FiniteStatCocycle net` (`main.tex:2208–2210`). -/
noncomputable scoped instance instRightRigidCategoryFiniteStatCocycle
    {net : ObservableNet K P H} :
    RightRigidCategory (FiniteStatCocycle net) where
  rightDual X :=
    let h := hasConjugate_finiteStat_with_hasFiniteStatistics X.hasFiniteStatistics
    { rightDual := ⟨h.choose, h.choose_spec.choose_spec.choose_spec.1⟩
      exact := exactPairing_of_isConjugatePair h.choose_spec.choose_spec.choose_spec.2 }

/-- Scoped `LeftRigidCategory` instance on `FiniteStatCocycle net` (`main.tex:2208–2210`). -/
noncomputable scoped instance instLeftRigidCategoryFiniteStatCocycle
    {net : ObservableNet K P H} :
    LeftRigidCategory (FiniteStatCocycle net) where
  leftDual X :=
    let h := hasConjugate_finiteStat_with_hasFiniteStatistics X.hasFiniteStatistics
    { leftDual := ⟨h.choose, h.choose_spec.choose_spec.choose_spec.1⟩
      exact := exactPairing_of_isConjugatePair h.choose_spec.choose_spec.choose_spec.2.symm }

/-- Scoped `RigidCategory` instance on `FiniteStatCocycle net` (`main.tex:2208–2210`). -/
noncomputable scoped instance instRigidCategoryFiniteStatCocycle
    {net : ObservableNet K P H} :
    RigidCategory (FiniteStatCocycle net) where

/-- Every nonzero `*`-projection in `finiteStatCocycleCStarCategory net` splits unconditionally
(`main.tex:2187–2190`). -/
theorem splitsProjection_finiteStatCocycle {net : ObservableNet K P H}
    {X : FiniteStatCocycle net} {e : Intertwiner X.cocycle X.cocycle}
    (he : (finiteStatCocycleCStarCategory net).IsStarProjection e) (hne : e ≠ 0) :
    (finiteStatCocycleCStarCategory net).SplitsProjection e := by
  by_cases hH : Nontrivial H
  · obtain ⟨Y, w, hw_iso, hw_proj⟩ := exists_subobject_of_isStarProjection e he hne
    exact ⟨⟨Y, X.hasFiniteStatistics.of_isometry hw_iso⟩, w, hw_iso, hw_proj⟩
  · rw [not_nontrivial_iff_subsingleton] at hH
    exact absurd (Intertwiner.ext (funext fun _ =>
      ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _)) hne

/-- Binary direct-sum closure of `FiniteStatCocycle net` under `net.HasNonTrivialLocalAlgebras`
(`main.tex:2187–2190`). -/
theorem exists_directSum_finiteStatCocycle {net : ObservableNet K P H}
    (hnt : net.HasNonTrivialLocalAlgebras) (X Y : FiniteStatCocycle net) :
    ∃ (Z : FiniteStatCocycle net)
      (w : Intertwiner X.cocycle Z.cocycle) (v : Intertwiner Y.cocycle Z.cocycle),
      w.star.comp w = Intertwiner.id X.cocycle ∧ v.star.comp v = Intertwiner.id Y.cocycle ∧
        w.comp w.star + v.comp v.star = Intertwiner.id Z.cocycle := by
  obtain ⟨Z, w, v, hw, hv, hsum⟩ :=
    exists_directSum_of_hasNonTrivialLocalAlgebras hnt X.cocycle Y.cocycle
  exact ⟨⟨Z, CovariantCocycle.HasFiniteStatistics.of_binaryDirectSum hw hv hsum
    X.hasFiniteStatistics Y.hasFiniteStatistics⟩, w, v, hw, hv, hsum⟩

/-- Binary direct-sum inclusion map `[X, Y].get i → Z` in `finiteStatCocycleCStarCategory net`. -/
@[expose] def finiteStatBinaryDirectSumIncl {net : ObservableNet K P H}
    {X Y Z : FiniteStatCocycle net}
    (w : Intertwiner X.cocycle Z.cocycle) (v : Intertwiner Y.cocycle Z.cocycle) :
    ∀ i : Fin ([X, Y] : List (FiniteStatCocycle net)).length,
      (finiteStatCocycleCStarCategory net).Hom ([X, Y].get i) Z
  | ⟨0, _⟩ => w
  | ⟨1, _⟩ => v
  | ⟨_ + 2, h⟩ => absurd h (by dsimp; omega)

@[simp] theorem finiteStatBinaryDirectSumIncl_zero {net : ObservableNet K P H}
    {X Y Z : FiniteStatCocycle net}
    (w : Intertwiner X.cocycle Z.cocycle) (v : Intertwiner Y.cocycle Z.cocycle) :
    finiteStatBinaryDirectSumIncl w v 0 = w := rfl

@[simp] theorem finiteStatBinaryDirectSumIncl_one {net : ObservableNet K P H}
    {X Y Z : FiniteStatCocycle net}
    (w : Intertwiner X.cocycle Z.cocycle) (v : Intertwiner Y.cocycle Z.cocycle) :
    finiteStatBinaryDirectSumIncl w v 1 = v := rfl

private theorem finiteStat_isDirectSum_two_iff {B : CStarCategory} [B.HasIdentities]
    (x y z : B.Obj) (ι : ∀ i : Fin ([x, y] : List B.Obj).length, B.Hom ([x, y].get i) z) :
    B.IsDirectSum [x, y] z ι ↔
      B.IsIsometry (ι 0) ∧ B.IsIsometry (ι 1) ∧
        B.comp (ι 0) (B.starHom (ι 0)) + B.comp (ι 1) (B.starHom (ι 1)) = B.idObj z := by
  have h2 : (∑ i : Fin ([x, y] : List B.Obj).length, B.comp (ι i) (B.starHom (ι i))) =
      B.comp (ι 0) (B.starHom (ι 0)) + B.comp (ι 1) (B.starHom (ι 1)) :=
    Fin.sum_univ_two _
  rw [CStarCategory.isDirectSum_iff, h2]
  exact ⟨fun ⟨hi, hs⟩ => ⟨hi 0, hi 1, hs⟩,
    fun ⟨h0, h1, hs⟩ => ⟨fun i => by fin_cases i <;> assumption, hs⟩⟩

/-- Direct-sum closure of `finiteStatCocycleCStarCategory net` expressed via
`CStarCategory.IsDirectSum` (`main.tex:2187–2190`). -/
theorem isDirectSum_finiteStatCocycle {net : ObservableNet K P H}
    (hnt : net.HasNonTrivialLocalAlgebras) (X Y : FiniteStatCocycle net) :
    ∃ (Z : FiniteStatCocycle net)
      (w : Intertwiner X.cocycle Z.cocycle) (v : Intertwiner Y.cocycle Z.cocycle),
      (finiteStatCocycleCStarCategory net).IsDirectSum [X, Y] Z
        (finiteStatBinaryDirectSumIncl w v) := by
  obtain ⟨Z, w, v, hw, hv, hsum⟩ := exists_directSum_finiteStatCocycle hnt X Y
  refine ⟨Z, w, v, (finiteStat_isDirectSum_two_iff (B := finiteStatCocycleCStarCategory net)
    X Y Z _).mpr ⟨hw, hv, hsum⟩⟩

/-- **Proposition (`main.tex:2187–2190`, finite irreducible decomposition)**: every object of
`finiteStatCocycleCStarCategory net` is a finite `*`-direct sum of irreducible objects in
`FiniteStatCocycle net`. -/
theorem exists_irreducible_isDirectSum_finiteStatCocycle {net : ObservableNet K P H}
    (X : FiniteStatCocycle net) :
    ∃ (k : ℕ) (S : Fin k → FiniteStatCocycle net)
      (ι : ∀ i : Fin (List.ofFn S).length,
        (finiteStatCocycleCStarCategory net).Hom ((List.ofFn S).get i) X),
      (∀ i, (S i).IsIrreducible) ∧
      (finiteStatCocycleCStarCategory net).IsDirectSum (List.ofFn S) X ι := by
  by_cases hH : Nontrivial H
  · obtain ⟨k, S₀, w, hS₀, hw_iso, _, hw_sum⟩ :=
      exists_irreducible_decomposition_of_hasFiniteStatistics X.hasFiniteStatistics
    let S : Fin k → FiniteStatCocycle net := fun i => ⟨S₀ i, (hS₀ i).2⟩
    let e : Fin (List.ofFn S).length ≃ Fin k := finCongr (List.length_ofFn (f := S))
    let ι : ∀ i : Fin (List.ofFn S).length,
        (finiteStatCocycleCStarCategory net).Hom ((List.ofFn S).get i) X :=
      fun i => (w (e i)).comp (eqToHom (congrArg FiniteStatCocycle.cocycle (List.get_ofFn S i)))
    refine ⟨k, S, ι, fun i => (hS₀ i).1, ⟨fun i => ?_, ?_⟩⟩
    · let o : K := CausalPoset.nonempty.some
      change (ι i).star.comp (ι i) = Intertwiner.id ((List.ofFn S).get i).cocycle
      refine Intertwiner.ext_at o ?_
      have hi : (ι i).app o = (w (e i)).app o := by
        change (w (e i)).app o *
          (eqToHom (congrArg FiniteStatCocycle.cocycle (List.get_ofFn S i))).app o = _
        rw [eqToHom_app, mul_one]
      change star ((ι i).app o) * (ι i).app o = 1
      rw [hi]
      exact congrArg (fun r => r.app o) (hw_iso (e i))
    · let o : K := CausalPoset.nonempty.some
      change (∑ i : Fin (List.ofFn S).length, (ι i).comp (ι i).star) = Intertwiner.id X.cocycle
      refine Intertwiner.ext_at o ?_
      rw [Intertwiner.sum_app]
      have hterm : ∀ i : Fin (List.ofFn S).length,
          ((ι i).comp (ι i).star).app o = ((w (e i)).comp (w (e i)).star).app o := fun i => by
        have hi : (ι i).app o = (w (e i)).app o := by
          change (w (e i)).app o *
            (eqToHom (congrArg FiniteStatCocycle.cocycle (List.get_ofFn S i))).app o = _
          rw [eqToHom_app, mul_one]
        change (ι i).app o * star ((ι i).app o) = (w (e i)).app o * star ((w (e i)).app o)
        rw [hi]
      simp_rw [hterm]
      rw [Equiv.sum_comp e fun j => ((w j).comp (w j).star).app o, ← Intertwiner.sum_app, hw_sum]
  · rw [not_nontrivial_iff_subsingleton] at hH
    let S : Fin 1 → FiniteStatCocycle net := fun _ => X
    let ι : ∀ i : Fin (List.ofFn S).length,
        (finiteStatCocycleCStarCategory net).Hom ((List.ofFn S).get i) X :=
      fun i => (0 : Intertwiner ((List.ofFn S).get i).cocycle X.cocycle)
    refine ⟨1, S, ι, fun _ t => ⟨0, Intertwiner.ext (funext fun _ =>
        ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _)⟩,
      ⟨fun _ => Intertwiner.ext (funext fun _ =>
        ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _),
       Intertwiner.ext (funext fun _ =>
        ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _)⟩⟩

end FiniteStatCategory

end Papers.arxiv_2306_08449

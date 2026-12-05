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

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Papers.arxiv_2306_08449.FiniteStatistics
public import Papers.arxiv_2306_08449.LeftInverse
public import Papers.arxiv_2306_08449.SimpleConjugates

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric Group Representations, Parastatistics, and Determinant Subobjects

Formalization of the third part of Section 3.6 (`main.tex` lines `2195–2203`, following DHR71):
iterated tensor powers, unitary representations of symmetric groups on $X^{\otimes n}$,
antisymmetric and symmetric Riesz projectors, the statistics phase and statistical dimension of
irreducible finite-statistics cocycles, and simplicity of the determinant subobject
$D \subseteq X^{\otimes d}$ of *Where Charged Sectors are Localizable: A Viewpoint from
Covariant Cohomology* (`arXiv:2306.08449`), under standard Lean axioms.

## Main declarations

* `tensorPow`, `tensorPow_zero`, `tensorPow_succ`, `tensorPow_one`, `tensorPow_two`,
  `tensorPow_add`, `CovariantCocycle.HasFiniteStatistics.tensorPow`
* `adjSwap`, `permHom`, `permHom_one`, `permHom_mul`, `permHom_star`, `permHom_adjSwap`,
  `permHom_shift`
* `permWeight`, `signedProjector`, `isStarProjection_signedProjector`,
  `permHom_comp_signedProjector`, `signedProjector_comp_permHom`,
  `LeftInverse.map_signedProjector_succ`
* `existsUnique_statPhase_statDim_of_isStandard`, `CovariantCocycle.statPhase`,
  `CovariantCocycle.statDim`, `CovariantCocycle.statPhase_sign`, `CovariantCocycle.statDim_pos`,
  `CovariantCocycle.map_braiding_eq_statPhase_div_statDim`,
  `CovariantCocycle.statPhase_eq_of_unitaryIso`, `CovariantCocycle.statDim_eq_of_unitaryIso`,
  `CovariantCocycle.statPhase_of_isSimpleWith`, `CovariantCocycle.statDim_of_isSimpleWith`
* `LeftInverse.tensorPow`, `LeftInverse.tensorPow_map_braiding`,
  `LeftInverse.tensorPow_map_signedProjector`, `exists_simple_det_subobject`
-/

public section

namespace Papers.arxiv_2306_08449

open CategoryTheory
open scoped Papers.arxiv_2306_08449

universe uK uP uH

/-! ### Iterated tensor powers -/

section TensorPowers
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H}

/-- Iterated right-associated tensor power `X^{\otimes n}` of a covariant 1-cocycle. -/
@[expose] noncomputable def tensorPow (X : CovariantCocycle net) : ℕ → CovariantCocycle net
  | 0 => unitCocycle net
  | n + 1 => X.tensor (tensorPow X n)

@[simp] theorem tensorPow_zero (X : CovariantCocycle net) :
    tensorPow X 0 = unitCocycle net := rfl

theorem tensorPow_succ (X : CovariantCocycle net) (n : ℕ) :
    tensorPow X (n + 1) = X.tensor (tensorPow X n) := rfl

@[simp] theorem tensorPow_one (X : CovariantCocycle net) :
    tensorPow X 1 = X := tensor_unitCocycle X

theorem tensorPow_two (X : CovariantCocycle net) :
    tensorPow X 2 = X.tensor X := by
  rw [tensorPow_succ, tensorPow_one]

theorem tensorPow_add (X : CovariantCocycle net) (m n : ℕ) :
    tensorPow X (m + n) = (tensorPow X m).tensor (tensorPow X n) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, tensorPow_succ, ih, tensorPow_succ, tensor_assoc]

theorem CovariantCocycle.HasFiniteStatistics.tensorPow {X : CovariantCocycle net}
    (hX : X.HasFiniteStatistics) : ∀ n : ℕ, (tensorPow X n).HasFiniteStatistics
  | 0 => hasFiniteStatistics_unitCocycle net
  | n + 1 => hX.tensor (hX.tensorPow n)

end TensorPowers

/-! ### Adjacent transpositions and symmetric group representations -/

section SymmetricGroupRep
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H}

/-- Embedding `S_n →* S_{n+1}` fixing `0` and shifting `j ↦ j.succ`. -/
private def shiftPerm {n : ℕ} : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n + 1)) where
  toFun σ := Equiv.Perm.decomposeFin.symm (0, σ)
  map_one' := Equiv.Perm.ext fun x => Fin.cases (by simp) (fun _ => by simp) x
  map_mul' _ _ := Equiv.Perm.ext fun x => Fin.cases (by simp) (fun _ => by simp) x

private theorem shiftPerm_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) : shiftPerm σ 0 = 0 := by
  simp [shiftPerm]

private theorem shiftPerm_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    shiftPerm σ j.succ = (σ j).succ := by simp [shiftPerm]

private theorem shiftPerm_swap {n : ℕ} (i : Fin n) :
    shiftPerm (Equiv.swap i.castSucc i.succ) = Equiv.swap i.succ.castSucc i.succ.succ := by
  refine Equiv.Perm.ext (Fin.cases ?_ fun j => ?_)
  · rw [shiftPerm_zero]
    exact (Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp)).symm
      (Fin.succ_ne_zero _).symm).symm
  · rw [shiftPerm_succ]
    have hsw : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
    by_cases h1 : j = i.castSucc
    · subst h1; rw [Equiv.swap_apply_left, hsw, Equiv.swap_apply_left]
    · by_cases h2 : j = i.succ
      · subst h2; rw [Equiv.swap_apply_right, ← hsw, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        have h1' : j.succ ≠ i.succ.castSucc := fun h => h1 (Fin.ext (by
          have := congrArg Fin.val h; simp only [Fin.val_succ, Fin.val_castSucc] at this ⊢; omega))
        exact (Equiv.swap_apply_of_ne_of_ne h1' (fun h => h2 (Fin.succ_injective _ h))).symm

/-- Tail permutation obtained after removing the `0 ↦ π 0` cycle factor. -/
private def removeZero {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) :=
  (Equiv.Perm.decomposeFin ((π 0).cycleRange * π)).2

private theorem eq_cycleRange_symm_mul_shiftPerm {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    π = (π 0).cycleRange⁻¹ * shiftPerm (removeZero π) := by
  have h0 : (Equiv.Perm.decomposeFin ((π 0).cycleRange * π)).1 = 0 := by
    have h := congrArg (fun e : Equiv.Perm (Fin (n + 1)) => e 0)
      (Equiv.Perm.decomposeFin.symm_apply_apply ((π 0).cycleRange * π))
    rwa [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.mul_apply,
      Fin.cycleRange_self] at h
  have hp : (0, removeZero π) = Equiv.Perm.decomposeFin ((π 0).cycleRange * π) :=
    Prod.ext h0.symm rfl
  have hsh : (π 0).cycleRange * π = shiftPerm (removeZero π) := by
    change _ = Equiv.Perm.decomposeFin.symm (0, removeZero π)
    rw [hp, Equiv.Perm.decomposeFin.symm_apply_apply]
  rw [← hsh, ← mul_assoc, inv_mul_cancel, one_mul]

private theorem removeZero_cycleRange_symm_mul_shiftPerm {n : ℕ} (k : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) : removeZero (k.cycleRange⁻¹ * shiftPerm σ) = σ := by
  have h0 : (k.cycleRange⁻¹ * shiftPerm σ) 0 = k := by
    change k.cycleRange.symm (shiftPerm σ 0) = k; rw [shiftPerm_zero, Fin.cycleRange_symm_zero]
  dsimp only [removeZero]
  rw [h0, ← mul_assoc, mul_inv_cancel, one_mul]
  exact congrArg Prod.snd (Equiv.Perm.decomposeFin.apply_symm_apply (0, σ))

private theorem removeZero_shiftPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    removeZero (shiftPerm σ) = σ := by
  have h := removeZero_cycleRange_symm_mul_shiftPerm (0 : Fin (n + 1)) σ
  rwa [Fin.cycleRange_zero, inv_one, one_mul] at h

private theorem swap_mul_cycleRange_symm_succ {n : ℕ} (i : Fin n) :
    Equiv.swap i.castSucc i.succ * i.castSucc.cycleRange⁻¹ = i.succ.cycleRange⁻¹ := by
  refine Equiv.Perm.ext (Fin.cases (by simp [Fin.cycleRange_symm_zero]) fun j => ?_)
  change Equiv.swap i.castSucc i.succ (i.castSucc.cycleRange.symm j.succ) =
    i.succ.cycleRange.symm j.succ
  simp only [Fin.cycleRange_symm_succ]
  by_cases hlt : j.castSucc < i.castSucc
  · have hlt' : j.castSucc < i.succ := lt_trans hlt Fin.castSucc_lt_succ
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.succAbove_of_castSucc_lt _ _ hlt']
    exact Equiv.swap_apply_of_ne_of_ne hlt.ne hlt'.ne
  · by_cases heq : j = i
    · subst heq
      rw [Fin.succAbove_of_le_castSucc _ _ le_rfl,
        Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ, Equiv.swap_apply_right]
    · have hgt : i < j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      rw [Fin.succAbove_of_le_castSucc _ _ (le_of_lt hgt),
        Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt)]
      exact Equiv.swap_apply_of_ne_of_ne
        (ne_of_gt (lt_trans Fin.castSucc_lt_succ (Fin.succ_lt_succ_iff.mpr hgt)))
        (ne_of_gt (Fin.succ_lt_succ_iff.mpr hgt))

/-- Every permutation in `S_{n+1}` lies in the submonoid generated by adjacent transpositions. -/
private theorem mem_mclosure_adjSwap : ∀ (n : ℕ) (π : Equiv.Perm (Fin (n + 1))),
    π ∈ Submonoid.closure (Set.range (fun i : Fin n => Equiv.swap i.castSucc i.succ))
  | 0, π => by
    have : Subsingleton (Fin 1) := ⟨fun a b => Fin.ext (by omega)⟩
    rw [Equiv.Perm.ext fun x => Subsingleton.elim (π x) ((1 : Equiv.Perm (Fin 1)) x)]
    exact Submonoid.one_mem _
  | m + 1, π => by
    rw [eq_cycleRange_symm_mul_shiftPerm π]
    refine Submonoid.mul_mem _
      (Fin.induction (by rw [Fin.cycleRange_zero, inv_one]; exact Submonoid.one_mem _)
        (fun i ih => by
          rw [← swap_mul_cycleRange_symm_succ i]
          exact Submonoid.mul_mem _ (Submonoid.subset_closure ⟨i, rfl⟩) ih) (π 0)) ?_
    refine Submonoid.closure_induction
      (motive := fun σ _ => shiftPerm σ ∈ Submonoid.closure
        (Set.range (fun i : Fin (m + 1) => Equiv.swap i.castSucc i.succ)))
      (fun x hx => by
        rcases hx with ⟨j, rfl⟩; rw [shiftPerm_swap]; exact Submonoid.subset_closure ⟨j.succ, rfl⟩)
      (by rw [map_one]; exact Submonoid.one_mem _)
      (fun _ _ _ _ ha hb => by rw [map_mul]; exact Submonoid.mul_mem _ ha hb)
      (mem_mclosure_adjSwap m (removeZero π))

/-- Adjacent transposition intertwiner `1_{X^{\otimes i}} ⊗ ε(X, X) ⊗ 1_{X^{\otimes (n-1-i)}}`
on `tensorPow X (n + 1)` for `i : Fin n`. -/
@[expose] noncomputable def adjSwap (X : CovariantCocycle net) :
    ∀ {n : ℕ}, Fin n → Intertwiner (tensorPow X (n + 1)) (tensorPow X (n + 1))
  | 0, i => Fin.elim0 i
  | m + 1, i =>
      Fin.cases
        ((eqToHom (tensor_assoc X X (tensorPow X m))).comp
          (((braiding X X).tensor (Intertwiner.id (tensorPow X m))).comp
            (eqToHom (tensor_assoc X X (tensorPow X m)).symm)))
        (fun j => (Intertwiner.id X).tensor (adjSwap X j)) i

@[simp] theorem adjSwap_zero_app (X : CovariantCocycle net) (m : ℕ) (a : K) :
    (adjSwap X (0 : Fin (m + 1))).app a = braidOp X X a := by
  have h : adjSwap X (0 : Fin (m + 1)) =
      (eqToHom (tensor_assoc X X (tensorPow X m))).comp
        (((braiding X X).tensor (Intertwiner.id (tensorPow X m))).comp
          (eqToHom (tensor_assoc X X (tensorPow X m)).symm)) := Fin.cases_zero
  rw [h]; simp

theorem adjSwap_succ (X : CovariantCocycle net) {m : ℕ} (j : Fin m) :
    adjSwap X j.succ = (Intertwiner.id X).tensor (adjSwap X j) := rfl

@[simp] theorem adjSwap_succ_app (X : CovariantCocycle net) {m : ℕ} (j : Fin m) (a : K) :
    (adjSwap X j.succ).app a = X.rhoAt a a ((adjSwap X j).app a) := by
  rw [adjSwap_succ]
  change ((Intertwiner.id X).tensor (adjSwap X j)).app a = _
  simp only [Intertwiner.tensor_app, Intertwiner.id_app, one_mul]

/-- Shift an endomorphism of `tensorPow X n` to `tensorPow X (n + 1)`. -/
private noncomputable def shiftEnd (X : CovariantCocycle net) {n : ℕ}
    (f : Intertwiner (tensorPow X n) (tensorPow X n)) :
    Intertwiner (tensorPow X (n + 1)) (tensorPow X (n + 1)) :=
  (Intertwiner.id X).tensor f

private theorem shiftEnd_id (X : CovariantCocycle net) (n : ℕ) :
    shiftEnd X (Intertwiner.id (tensorPow X n)) = Intertwiner.id (tensorPow X (n + 1)) :=
  Intertwiner.tensor_id X (tensorPow X n)

private theorem shiftEnd_comp (X : CovariantCocycle net) {n : ℕ}
    (f g : Intertwiner (tensorPow X n) (tensorPow X n)) :
    shiftEnd X (f.comp g) = (shiftEnd X f).comp (shiftEnd X g) := by
  change (Intertwiner.id X).tensor (f.comp g) =
    ((Intertwiner.id X).tensor f).comp ((Intertwiner.id X).tensor g)
  rw [← Intertwiner.tensor_comp, Intertwiner.id_comp]

theorem adjSwap_star (X : CovariantCocycle net) :
    ∀ {n : ℕ} (i : Fin n), (adjSwap X i).star = adjSwap X i
  | 0, i => Fin.elim0 i
  | _ + 1, i =>
      Fin.cases (Intertwiner.ext_at CausalPoset.nonempty.some (by simp [braidOp_star]))
        (fun j => Intertwiner.ext_at CausalPoset.nonempty.some (by
          rw [Intertwiner.star_app, adjSwap_succ_app, ← X.rhoAt_star,
            ← Intertwiner.star_app, adjSwap_star X j])) i

theorem adjSwap_comp_self (X : CovariantCocycle net) :
    ∀ {n : ℕ} (i : Fin n),
      (adjSwap X i).comp (adjSwap X i) = Intertwiner.id (tensorPow X (n + 1))
  | 0, i => Fin.elim0 i
  | _ + 1, i =>
      Fin.cases (Intertwiner.ext_at CausalPoset.nonempty.some (by
          let o : K := CausalPoset.nonempty.some
          rw [Intertwiner.comp_app, adjSwap_zero_app, Intertwiner.id_app]
          nth_rw 2 [← braidOp_star X X o]; exact braidOp_mul_star X X o))
        (fun j => Intertwiner.ext_at CausalPoset.nonempty.some (by
          rw [Intertwiner.comp_app, adjSwap_succ_app, ← X.rhoAt_mul, ← Intertwiner.comp_app,
            adjSwap_comp_self X j, Intertwiner.id_app, X.rhoAt_one, Intertwiner.id_app])) i

theorem adjSwap_comm (X : CovariantCocycle net) :
    ∀ {n : ℕ} {i j : Fin n}, i.val + 2 ≤ j.val →
      (adjSwap X i).comp (adjSwap X j) = (adjSwap X j).comp (adjSwap X i)
  | 0, i, _, _ => Fin.elim0 i
  | m + 1, i, j, hij =>
      Fin.cases (fun hij0 => by
          match m with
          | 0 | 1 => have := j.isLt; simp only [Fin.val_zero] at hij0; omega
          | r + 2 =>
              have hj2 : 2 ≤ j.val := by simpa using hij0
              let l : Fin (r + 1) := ⟨j.val - 2, by have := j.isLt; omega⟩
              let o : K := CausalPoset.nonempty.some
              refine Intertwiner.ext_at o ?_
              rw [show j = l.succ.succ from Fin.ext (by simp [l]; omega)]
              change ((adjSwap X (0 : Fin (r + 3))).comp (adjSwap X l.succ.succ)).app o =
                ((adjSwap X l.succ.succ).comp (adjSwap X (0 : Fin (r + 3)))).app o
              simp only [Intertwiner.comp_app, adjSwap_zero_app, adjSwap_succ_app]
              rw [← rhoAt_tensor_eq X X le_rfl ((adjSwap X l).mem_alg o)]
              simpa [braiding_app] using (braiding X X).app_mul_rhoAt o ((adjSwap X l).mem_alg o))
        (fun i' hij' => by
          let j' : Fin m := ⟨j.val - 1, by have := j.isLt; simp at hij'; omega⟩
          let o : K := CausalPoset.nonempty.some
          refine Intertwiner.ext_at o ?_
          rw [show j = j'.succ from Fin.ext (by simp [j'] at hij' ⊢; omega)]
          simp only [Intertwiner.comp_app, adjSwap_succ_app, ← X.rhoAt_mul]
          exact congrArg (X.rhoAt o o) (congrArg (fun f => f.app o)
            (adjSwap_comm X (show i'.val + 2 ≤ j'.val by simp [j'] at hij' ⊢; omega)))) i hij

theorem adjSwap_braid (X : CovariantCocycle net) :
    ∀ {n : ℕ} (i : Fin n),
      (adjSwap X i.castSucc).comp ((adjSwap X i.succ).comp (adjSwap X i.castSucc)) =
        (adjSwap X i.succ).comp ((adjSwap X i.castSucc).comp (adjSwap X i.succ))
  | 0, i => Fin.elim0 i
  | m + 1, i =>
      Fin.cases (Intertwiner.ext_at CausalPoset.nonempty.some (by
          let o : K := CausalPoset.nonempty.some
          have hnat := congrArg (fun f => f.app o)
            (braiding_naturality (braiding X X) (Intertwiner.id X))
          simp only [Intertwiner.comp_app, Intertwiner.tensor_app, Intertwiner.id_app,
            CovariantCocycle.rhoAt_one, braiding_app, one_mul, mul_one] at hnat
          rw [braidOp_tensor_left X X X o] at hnat
          change ((adjSwap X (0 : Fin (m + 1)).castSucc).comp
              ((adjSwap X (0 : Fin (m + 1)).succ).comp
                (adjSwap X (0 : Fin (m + 1)).castSucc))).app o =
            ((adjSwap X (0 : Fin (m + 1)).succ).comp
              ((adjSwap X (0 : Fin (m + 1)).castSucc).comp
                (adjSwap X (0 : Fin (m + 1)).succ))).app o
          simp only [Intertwiner.comp_app, adjSwap_succ_app,
            show (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) from rfl, adjSwap_zero_app]
          simpa only [mul_assoc] using hnat.symm))
        (fun j => Intertwiner.ext_at CausalPoset.nonempty.some (by
          let o : K := CausalPoset.nonempty.some
          change ((adjSwap X j.succ.castSucc).comp
              ((adjSwap X j.succ.succ).comp (adjSwap X j.succ.castSucc))).app o =
            ((adjSwap X j.succ.succ).comp
              ((adjSwap X j.succ.castSucc).comp (adjSwap X j.succ.succ))).app o
          rw [show j.succ.castSucc = j.castSucc.succ from Fin.ext rfl]
          simp only [Intertwiner.comp_app, adjSwap_succ_app, ← X.rhoAt_mul]
          exact congrArg (X.rhoAt o o) (congrArg (fun f => f.app o) (adjSwap_braid X j)))) i

/-- Cycle intertwiner `s_{k-1} ⋯ s_0` corresponding to `k.cycleRange⁻¹`. -/
private noncomputable def cyclePerm (X : CovariantCocycle net) {n : ℕ} :
    Fin (n + 1) → Intertwiner (tensorPow X (n + 1)) (tensorPow X (n + 1)) :=
  Fin.induction (Intertwiner.id (tensorPow X (n + 1))) (fun i ih => (adjSwap X i).comp ih)

private theorem cyclePerm_zero (X : CovariantCocycle net) (n : ℕ) :
    cyclePerm X (0 : Fin (n + 1)) = Intertwiner.id (tensorPow X (n + 1)) := Fin.induction_zero _ _

private theorem cyclePerm_succ (X : CovariantCocycle net) {n : ℕ} (i : Fin n) :
    cyclePerm X i.succ = (adjSwap X i).comp (cyclePerm X i.castSucc) := Fin.induction_succ _ _ i

private theorem adjSwap_comp_cyclePerm_of_lt (X : CovariantCocycle net) {n : ℕ}
    {i : Fin n} {k : Fin (n + 1)} (hki : k.val < i.val) :
    (adjSwap X i).comp (cyclePerm X k) = (cyclePerm X k).comp (adjSwap X i) := by
  induction k using Fin.induction with
  | zero => rw [cyclePerm_zero, Intertwiner.comp_id, Intertwiner.id_comp]
  | succ r ih =>
      rw [cyclePerm_succ, ← Intertwiner.comp_assoc,
        (adjSwap_comm X (by simp at hki; omega)).symm, Intertwiner.comp_assoc,
        ih (by simp at hki ⊢; omega), ← Intertwiner.comp_assoc]

private theorem adjSwap_comp_cyclePerm_of_add_two_le (X : CovariantCocycle net) :
    ∀ {n : ℕ} {i : Fin n} {k : Fin (n + 1)} (hik : i.val + 2 ≤ k.val),
      (adjSwap X i).comp (cyclePerm X k) =
        (cyclePerm X k).comp (adjSwap X ⟨i.val + 1, by omega⟩)
  | 0, i, _, _ => Fin.elim0 i
  | m + 1, i, k, hik => by
      induction k using Fin.induction with
      | zero => simp at hik
      | succ r ih =>
          by_cases h : r.val = i.val + 1
          · let i0 : Fin m := ⟨i.val, by omega⟩
            have h1 : (adjSwap X i0.castSucc).comp (cyclePerm X i0.succ.succ) =
                (cyclePerm X i0.succ.succ).comp (adjSwap X i0.succ) := by
              rw [cyclePerm_succ, show i0.succ.castSucc = i0.castSucc.succ from Fin.ext rfl,
                cyclePerm_succ, ← Intertwiner.comp_assoc]
              calc ((adjSwap X i0.castSucc).comp
                      ((adjSwap X i0.succ).comp (adjSwap X i0.castSucc))).comp
                      (cyclePerm X i0.castSucc.castSucc)
                  = ((adjSwap X i0.succ).comp
                      ((adjSwap X i0.castSucc).comp (adjSwap X i0.succ))).comp
                      (cyclePerm X i0.castSucc.castSucc) := by rw [adjSwap_braid X i0]
                _ = ((adjSwap X i0.succ).comp (adjSwap X i0.castSucc)).comp
                      ((adjSwap X i0.succ).comp (cyclePerm X i0.castSucc.castSucc)) := by
                      simp only [Intertwiner.comp_assoc]
                _ = ((adjSwap X i0.succ).comp (adjSwap X i0.castSucc)).comp
                      ((cyclePerm X i0.castSucc.castSucc).comp (adjSwap X i0.succ)) := by
                      rw [adjSwap_comp_cyclePerm_of_lt X (i := i0.succ)
                        (k := i0.castSucc.castSucc) (by simp)]
                _ = _ := by simp only [Intertwiner.comp_assoc]
            have hcongr : ∀ {a b : Fin (m + 1)} (ha : a = i0.castSucc) (hb : b = i0.succ)
                {k1 : Fin (m + 2)} (hk1 : k1 = i0.succ.succ),
                (adjSwap X a).comp (cyclePerm X k1) = (cyclePerm X k1).comp (adjSwap X b) := by
              rintro a b rfl rfl k1 rfl; exact h1
            exact hcongr (Fin.ext rfl) (Fin.ext rfl) (congrArg Fin.succ (Fin.ext (by simp [i0, h])))
          · have hir : i.val + 2 ≤ r.val := by simp at hik; omega
            rw [cyclePerm_succ, ← Intertwiner.comp_assoc, adjSwap_comm X hir,
              Intertwiner.comp_assoc, ih hir, ← Intertwiner.comp_assoc]

/-- Recursive underlying map of the symmetric group representation on `tensorPow X n`. -/
private noncomputable def permMap (X : CovariantCocycle net) :
    ∀ (n : ℕ), Equiv.Perm (Fin n) → Intertwiner (tensorPow X n) (tensorPow X n)
  | 0, _ => Intertwiner.id (unitCocycle net)
  | n + 1, π => (cyclePerm X (π 0)).comp (shiftEnd X (permMap X n (removeZero π)))

private theorem permMap_one (X : CovariantCocycle net) :
    ∀ n : ℕ, permMap X n 1 = Intertwiner.id (tensorPow X n)
  | 0 => rfl
  | n + 1 => by
      dsimp only [permMap]
      have hr1 : removeZero (1 : Equiv.Perm (Fin (n + 1))) = 1 := by
        simpa using removeZero_shiftPerm (1 : Equiv.Perm (Fin n))
      rw [Equiv.Perm.one_apply, cyclePerm_zero, Intertwiner.id_comp, hr1, permMap_one X n,
        shiftEnd_id]

private theorem swap_mul_cycleRange_symm_of_lt {n : ℕ} {i : Fin n} {k : Fin (n + 1)}
    (hki : k.val < i.val) :
    Equiv.swap i.castSucc i.succ * k.cycleRange⁻¹ =
      k.cycleRange⁻¹ * Equiv.swap i.castSucc i.succ := by
  have hdisj : ∀ r : Fin n, r.val + 2 ≤ i.val →
      Equiv.swap i.castSucc i.succ * Equiv.swap r.castSucc r.succ =
        Equiv.swap r.castSucc r.succ * Equiv.swap i.castSucc i.succ := fun r hri => by
    refine Equiv.Perm.ext fun x => ?_
    have hne : ∀ a b : Fin (n + 1), a.val ≠ b.val → a ≠ b :=
      fun _ _ h hab => h (congrArg Fin.val hab)
    have h1 := hne i.castSucc r.castSucc (by simp; omega)
    have h2 := hne i.castSucc r.succ (by simp; omega)
    have h3 := hne i.succ r.castSucc (by simp; omega)
    have h4 := hne i.succ r.succ (by simp; omega)
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
  induction k using Fin.induction with
  | zero => rw [Fin.cycleRange_zero, inv_one, mul_one, one_mul]
  | succ r ih =>
      rw [← swap_mul_cycleRange_symm_succ r, ← mul_assoc, hdisj r (by simp at hki; omega),
        mul_assoc, ih (by simp at hki ⊢; omega), ← mul_assoc]

private theorem swap_mul_cycleRange_symm_of_add_two_le {n : ℕ} {i : Fin n} {k : Fin (n + 1)}
    (hik : i.val + 2 ≤ k.val) :
    Equiv.swap i.castSucc i.succ * k.cycleRange⁻¹ =
      k.cycleRange⁻¹ * Equiv.swap (⟨i.val + 1, by omega⟩ : Fin n).castSucc
        (⟨i.val + 1, by omega⟩ : Fin n).succ := by
  let j : Fin n := ⟨i.val + 1, by omega⟩
  refine Equiv.Perm.ext (Fin.cases ?_ fun y => ?_)
  · change Equiv.swap i.castSucc i.succ (k.cycleRange.symm 0) =
      k.cycleRange.symm (Equiv.swap j.castSucc j.succ 0)
    rw [Fin.cycleRange_symm_zero, Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)), Equiv.swap_apply_of_ne_of_ne
        (Fin.ne_of_val_ne (by simp [j])) (Fin.ne_of_val_ne (by simp [j])),
      Fin.cycleRange_symm_zero]
  · change Equiv.swap i.castSucc i.succ (k.cycleRange.symm y.succ) =
      k.cycleRange.symm (Equiv.swap j.castSucc j.succ y.succ)
    rw [Fin.cycleRange_symm_succ]
    by_cases hy1 : y = i
    · subst hy1
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by omega)), Equiv.swap_apply_left,
        show y.succ = j.castSucc from Fin.ext (by simp [j]), Equiv.swap_apply_left,
        Fin.cycleRange_symm_succ,
        Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by simp [j]; omega))]
    · by_cases hy2 : y = j
      · subst hy2
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by simp [j]; omega)),
          show j.castSucc = i.succ from Fin.ext (by simp [j]), Equiv.swap_apply_right,
          Equiv.swap_apply_right, Fin.cycleRange_symm_succ,
          Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by omega))]
      · have hne1 : y.succ ≠ j.castSucc := fun h =>
          hy1 (Fin.ext (by have := congrArg Fin.val h; simp [j] at this; omega))
        rw [Equiv.swap_apply_of_ne_of_ne hne1 (fun h => hy2 (Fin.succ_injective _ h)),
          Fin.cycleRange_symm_succ]
        refine Equiv.swap_apply_of_ne_of_ne (fun h => ?_) (fun h => ?_) <;>
          by_cases hlt : y.castSucc < k
        · rw [Fin.succAbove_of_castSucc_lt _ _ hlt] at h
          exact hy1 (Fin.ext (by simpa using congrArg Fin.val h))
        · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)] at h
          have hk1 : k.val ≤ y.val := by simpa [Fin.le_def] using not_lt.mp hlt
          have hval : y.val + 1 = i.val := by simpa using congrArg Fin.val h
          omega
        · rw [Fin.succAbove_of_castSucc_lt _ _ hlt] at h
          exact hy2 (Fin.ext (by have := congrArg Fin.val h; simp [j] at this ⊢; omega))
        · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)] at h
          have hval := congrArg Fin.val h; simp only [Fin.val_succ] at hval
          exact hy1 (Fin.ext (by omega))

private theorem permMap_mul_aux (X : CovariantCocycle net) :
    ∀ n : ℕ,
      (∀ σ τ : Equiv.Perm (Fin n),
        permMap X n (σ * τ) = (permMap X n σ).comp (permMap X n τ)) ∧
      (∀ (m : ℕ) (h : n = m + 1) (i : Fin m),
        permMap X n (h ▸ Equiv.swap i.castSucc i.succ) = h ▸ adjSwap X i)
  | 0 => ⟨fun _ _ => by simp [permMap], fun _ h => absurd h (Nat.succ_ne_zero _).symm⟩
  | 1 => ⟨fun _ _ => by
      have h1 : ∀ σ : Equiv.Perm (Fin 1), σ = 1 := fun σ =>
        Equiv.Perm.ext fun x => Fin.ext (by omega)
      simp [h1, permMap_one], fun m h i => by cases h; exact Fin.elim0 i⟩
  | m + 2 => by
      obtain ⟨ih_mul, ih_swap⟩ := permMap_mul_aux X (m + 1)
      have hperm : ∀ (k' : Fin (m + 2)) (τ' : Equiv.Perm (Fin (m + 1)))
          (σ : Equiv.Perm (Fin (m + 2))), σ = k'.cycleRange⁻¹ * shiftPerm τ' →
          permMap X (m + 2) σ = (cyclePerm X k').comp (shiftEnd X (permMap X (m + 1) τ')) := by
        intro k' τ' σ hσ
        have h0 : σ 0 = k' := by
          rw [hσ]; change k'.cycleRange.symm (shiftPerm τ' 0) = k'
          rw [shiftPerm_zero, Fin.cycleRange_symm_zero]
        have hrem : removeZero σ = τ' := hσ ▸ removeZero_cycleRange_symm_mul_shiftPerm k' τ'
        change (cyclePerm X (σ 0)).comp (shiftEnd X (permMap X (m + 1) (removeZero σ))) = _
        rw [h0, hrem]
      have hleft : ∀ (i : Fin (m + 1)) (π : Equiv.Perm (Fin (m + 2))),
          permMap X (m + 2) (Equiv.swap i.castSucc i.succ * π) =
            (adjSwap X i).comp (permMap X (m + 2) π) := by
        intro i π; let k := π 0; let τ := removeZero π
        have hπ : π = k.cycleRange⁻¹ * shiftPerm τ := eq_cycleRange_symm_mul_shiftPerm π
        change _ = (adjSwap X i).comp ((cyclePerm X k).comp (shiftEnd X (permMap X (m + 1) τ)))
        by_cases hlt : k.val < i.val
        · let j : Fin m := ⟨i.val - 1, by omega⟩
          have hi_eq : i = j.succ := Fin.ext (by simp [j]; omega)
          have hsw : Equiv.swap i.castSucc i.succ = shiftPerm (Equiv.swap j.castSucc j.succ) := by
            rw [hi_eq, shiftPerm_swap]
          rw [hperm k (Equiv.swap j.castSucc j.succ * τ) _ (by
              rw [hπ, ← mul_assoc, swap_mul_cycleRange_symm_of_lt hlt, mul_assoc, hsw, ← map_mul]),
            ih_mul, ih_swap m rfl j, shiftEnd_comp, show shiftEnd X (adjSwap X j) = adjSwap X j.succ
              from rfl, ← hi_eq, ← Intertwiner.comp_assoc,
            ← adjSwap_comp_cyclePerm_of_lt X hlt, Intertwiner.comp_assoc]
        · by_cases heq : k.val = i.val
          · have hk : k = i.castSucc := Fin.ext heq
            rw [hperm i.succ τ _ (by rw [hπ, hk, ← mul_assoc, swap_mul_cycleRange_symm_succ i]),
              hk, cyclePerm_succ, Intertwiner.comp_assoc]
          · by_cases heq1 : k.val = i.val + 1
            · have hk : k = i.succ := Fin.ext heq1
              rw [hperm i.castSucc τ _ (by
                  rw [hπ, hk, ← mul_assoc, ← swap_mul_cycleRange_symm_succ i, ← mul_assoc,
                    Equiv.swap_mul_self, one_mul]),
                hk, cyclePerm_succ, ← Intertwiner.comp_assoc, ← Intertwiner.comp_assoc,
                adjSwap_comp_self, Intertwiner.id_comp]
            · have hik : i.val + 2 ≤ k.val := by omega
              let i' : Fin m := ⟨i.val, by omega⟩
              have hi'_succ : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) = i'.succ := Fin.ext rfl
              have hsw : Equiv.swap (⟨i.val + 1, by omega⟩ : Fin (m + 1)).castSucc
                  (⟨i.val + 1, by omega⟩ : Fin (m + 1)).succ =
                  shiftPerm (Equiv.swap i'.castSucc i'.succ) := by rw [hi'_succ, shiftPerm_swap]
              rw [hperm k (Equiv.swap i'.castSucc i'.succ * τ) _ (by
                  rw [hπ, ← mul_assoc, swap_mul_cycleRange_symm_of_add_two_le hik, mul_assoc, hsw,
                    ← map_mul]),
                ih_mul, ih_swap m rfl i', shiftEnd_comp,
                show shiftEnd X (adjSwap X i') = adjSwap X i'.succ from rfl, ← hi'_succ,
                ← Intertwiner.comp_assoc, ← adjSwap_comp_cyclePerm_of_add_two_le X hik,
                Intertwiner.comp_assoc]
      have hswap : ∀ i : Fin (m + 1),
          permMap X (m + 2) (Equiv.swap i.castSucc i.succ) = adjSwap X i := fun i => by
        have h := hleft i 1; rwa [mul_one, permMap_one, Intertwiner.comp_id] at h
      refine ⟨fun σ τ => ?_, fun k h i => by cases h; exact hswap i⟩
      refine Submonoid.closure_induction
        (motive := fun s _ => ∀ τ : Equiv.Perm (Fin (m + 2)),
          permMap X (m + 2) (s * τ) = (permMap X (m + 2) s).comp (permMap X (m + 2) τ))
        (fun x hx τ' => by rcases hx with ⟨i, rfl⟩; rw [hswap i]; exact hleft i τ')
        (fun τ' => by rw [one_mul, permMap_one, Intertwiner.id_comp])
        (fun a b _ _ ha hb τ' => by
          rw [mul_assoc, ha (b * τ'), hb τ', ← Intertwiner.comp_assoc, ← ha b])
        (mem_mclosure_adjSwap (m + 1) σ) τ

private theorem permMap_shift (X : CovariantCocycle net) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permMap X (n + 1) (Equiv.Perm.decomposeFin.symm (0, σ)) =
      (Intertwiner.id X).tensor (permMap X n σ) := by
  change permMap X (n + 1) (shiftPerm σ) = shiftEnd X (permMap X n σ)
  dsimp only [permMap]
  rw [shiftPerm_zero, cyclePerm_zero, Intertwiner.id_comp, removeZero_shiftPerm]

/-- Unitary representation of the symmetric group `Equiv.Perm (Fin n)` on `tensorPow X n`. -/
noncomputable def permHom (X : CovariantCocycle net) (n : ℕ) :
    Equiv.Perm (Fin n) →* Intertwiner (tensorPow X n) (tensorPow X n) :=
  { toFun := permMap X n, map_one' := permMap_one X n, map_mul' := (permMap_mul_aux X n).1 }

@[simp] theorem permHom_one (X : CovariantCocycle net) (n : ℕ) :
    permHom X n 1 = Intertwiner.id (tensorPow X n) := (permHom X n).map_one

theorem permHom_mul (X : CovariantCocycle net) (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    permHom X n (σ * τ) = (permHom X n σ).comp (permHom X n τ) := (permHom X n).map_mul σ τ

@[simp] theorem permHom_adjSwap (X : CovariantCocycle net) {n : ℕ} (i : Fin n) :
    permHom X (n + 1) (Equiv.swap i.castSucc i.succ) = adjSwap X i := by
  change permMap X (n + 1) (Equiv.swap i.castSucc i.succ) = adjSwap X i
  exact (permMap_mul_aux X (n + 1)).2 n rfl i

theorem permHom_shift (X : CovariantCocycle net) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permHom X (n + 1) (Equiv.Perm.decomposeFin.symm (0, σ)) =
      (Intertwiner.id X).tensor (permHom X n σ) := by
  change permMap X (n + 1) (Equiv.Perm.decomposeFin.symm (0, σ)) =
    (Intertwiner.id X).tensor (permMap X n σ)
  exact permMap_shift X σ

theorem permHom_star (X : CovariantCocycle net) (n : ℕ) (π : Equiv.Perm (Fin n)) :
    (permHom X n π).star = permHom X n π⁻¹ := by
  match n with
  | 0 =>
      have : Subsingleton (Fin 0) := inferInstance
      have h1 : π = 1 := Equiv.Perm.ext fun x => Subsingleton.elim _ _
      subst h1; rw [permHom_one, inv_one, permHom_one, Intertwiner.star_id]
  | m + 1 =>
      refine Submonoid.closure_induction
        (motive := fun s _ => (permHom X (m + 1) s).star = permHom X (m + 1) s⁻¹)
        (fun x hx => by
          rcases hx with ⟨i, rfl⟩
          rw [permHom_adjSwap, adjSwap_star, Equiv.swap_inv, permHom_adjSwap])
        (by rw [permHom_one, inv_one, permHom_one, Intertwiner.star_id])
        (fun a b _ _ ha hb => by
          rw [permHom_mul, Intertwiner.star_comp, ha, hb, mul_inv_rev, permHom_mul])
        (mem_mclosure_adjSwap m π)

end SymmetricGroupRep

/-! ### Antisymmetric and symmetric Riesz projectors -/

section SignedProjectors
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H}

/-- Character weight on `S_n`: `sign π` for Bose (`χ = 1`) and `1` for Fermi (`χ = -1`). -/
@[expose] def permWeight (χ : ℤ) {n : ℕ} (π : Equiv.Perm (Fin n)) : ℂ :=
  if χ = 1 then ((Equiv.Perm.sign π : ℤ) : ℂ) else 1

theorem permWeight_def (χ : ℤ) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permWeight χ π = if χ = 1 then ((Equiv.Perm.sign π : ℤ) : ℂ) else 1 := rfl

@[simp] theorem permWeight_one (χ : ℤ) (n : ℕ) :
    permWeight χ (1 : Equiv.Perm (Fin n)) = 1 := by simp [permWeight]

theorem permWeight_mul (χ : ℤ) {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permWeight χ (σ * τ) = permWeight χ σ * permWeight χ τ := by
  by_cases h : χ = 1 <;> simp [permWeight, h]

@[simp] theorem permWeight_inv (χ : ℤ) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permWeight χ π⁻¹ = permWeight χ π := by by_cases h : χ = 1 <;> simp [permWeight, h]

@[simp] theorem permWeight_mul_self (χ : ℤ) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permWeight χ π * permWeight χ π = 1 := by
  by_cases h : χ = 1
  · simp only [permWeight, h, ↓reduceIte]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simp [hs]
  · simp [permWeight, h]

@[simp] theorem star_permWeight (χ : ℤ) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Star.star (permWeight χ π) = permWeight χ π := by
  by_cases h : χ = 1
  · simp only [permWeight, h, ↓reduceIte, ← Complex.ofReal_intCast, Complex.star_def,
      Complex.conj_ofReal]
  · simp [permWeight, h]

theorem permWeight_decomposeFin_symm {χ : ℤ} (hχ : χ = 1 ∨ χ = -1) {n : ℕ}
    (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) :
    permWeight χ (Equiv.Perm.decomposeFin.symm (p, e)) =
      (if p = 0 then 1 else -(χ : ℂ)) * permWeight χ e := by
  rcases hχ with rfl | rfl <;> by_cases hp : p = 0 <;>
    simp [permWeight, Equiv.Perm.decomposeFin.symm_sign, hp]

/-- Antisymmetric (`χ = 1`) or symmetric (`χ = -1`) Riesz projector on `tensorPow X n`. -/
@[expose] noncomputable def signedProjector (X : CovariantCocycle net) (χ : ℤ) (n : ℕ) :
    Intertwiner (tensorPow X n) (tensorPow X n) :=
  ((n.factorial : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin n), permWeight χ π • permHom X n π

theorem signedProjector_def (X : CovariantCocycle net) (χ : ℤ) (n : ℕ) :
    signedProjector X χ n =
      ((n.factorial : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin n), permWeight χ π • permHom X n π := rfl

@[simp] theorem signedProjector_zero (X : CovariantCocycle net) (χ : ℤ) :
    signedProjector X χ 0 = Intertwiner.id (unitCocycle net) := by
  dsimp only [signedProjector]
  rw [Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 0)), permWeight_one, permHom_one, one_smul,
    Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]; rfl

@[simp] theorem signedProjector_one (X : CovariantCocycle net) (χ : ℤ) :
    signedProjector X χ 1 = Intertwiner.id (tensorPow X 1) := by
  dsimp only [signedProjector]
  rw [Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 1)), permWeight_one, permHom_one, one_smul,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul]

theorem signedProjector_star (X : CovariantCocycle net) (χ : ℤ) (n : ℕ) :
    (signedProjector X χ n).star = signedProjector X χ n := by
  dsimp only [signedProjector]
  rw [Intertwiner.star_smul, Intertwiner.star_sum, star_inv₀, ← Complex.ofReal_natCast,
    Complex.star_def, Complex.conj_ofReal]; congr 1
  simp_rw [fun π : Equiv.Perm (Fin n) => show (permWeight χ π • permHom X n π).star =
    permWeight χ π⁻¹ • permHom X n π⁻¹ by
      rw [Intertwiner.star_smul, star_permWeight, permHom_star, permWeight_inv]]
  exact Equiv.sum_comp (Equiv.inv _) (fun π => permWeight χ π • permHom X n π)

theorem permHom_comp_signedProjector (X : CovariantCocycle net) (χ : ℤ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    (permHom X n σ).comp (signedProjector X χ n) = permWeight χ σ • signedProjector X χ n := by
  dsimp only [signedProjector]
  rw [Intertwiner.comp_smul, Intertwiner.comp_sum, smul_comm]; congr 1
  simp_rw [fun π : Equiv.Perm (Fin n) => show (permHom X n σ).comp (permWeight χ π •
    permHom X n π) = permWeight χ σ • (permWeight χ (σ * π) • permHom X n (σ * π)) by
      rw [Intertwiner.comp_smul, ← permHom_mul, smul_smul, permWeight_mul, ← mul_assoc,
        permWeight_mul_self, one_mul]]
  rw [← Finset.smul_sum]; congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun π => permWeight χ π • permHom X n π)

theorem signedProjector_comp_permHom (X : CovariantCocycle net) (χ : ℤ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    (signedProjector X χ n).comp (permHom X n σ) = permWeight χ σ • signedProjector X χ n := by
  have h := congrArg Intertwiner.star (permHom_comp_signedProjector X χ σ⁻¹)
  rwa [Intertwiner.star_comp, signedProjector_star, permHom_star, inv_inv, Intertwiner.star_smul,
    star_permWeight, permWeight_inv, signedProjector_star] at h

theorem signedProjector_comp_self (X : CovariantCocycle net) (χ : ℤ) (n : ℕ) :
    (signedProjector X χ n).comp (signedProjector X χ n) = signedProjector X χ n := by
  nth_rw 1 [signedProjector_def]
  rw [Intertwiner.smul_comp, Intertwiner.sum_comp]
  simp_rw [fun π : Equiv.Perm (Fin n) => show (permWeight χ π • permHom X n π).comp
    (signedProjector X χ n) = signedProjector X χ n by
      rw [Intertwiner.smul_comp, permHom_comp_signedProjector, smul_smul, permWeight_mul_self,
        one_smul]]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]

theorem isStarProjection_signedProjector (X : CovariantCocycle net) (χ : ℤ) (n : ℕ) :
    (covariantCocycleCStarCategory net).IsStarProjection (signedProjector X χ n) :=
  (isStarProjection_intertwiner_iff _).mpr
    ⟨signedProjector_comp_self X χ n, signedProjector_star X χ n⟩

theorem isPositive_signedProjector (X : CovariantCocycle net) (χ : ℤ) (n : ℕ) :
    (signedProjector X χ n).IsPositive := by
  have hsq : (signedProjector X χ n).star.comp (signedProjector X χ n) = signedProjector X χ n := by
    rw [signedProjector_star, signedProjector_comp_self]
  exact hsq ▸ Intertwiner.isPositive_star_comp_self _

private theorem decomposeFin_symm_succ_eq_conj {m : ℕ} (j : Fin (m + 1))
    (e : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm.decomposeFin.symm (j.succ, e) =
      shiftPerm (Equiv.swap (0 : Fin (m + 1)) j) *
        Equiv.swap (0 : Fin (m + 1)).castSucc (0 : Fin (m + 1)).succ *
        shiftPerm (Equiv.swap (0 : Fin (m + 1)) j * e) := by
  let γ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j
  have h0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
  have h1 : (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) := rfl
  refine Equiv.Perm.ext (Fin.cases ?_ fun y => ?_)
  · rw [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      shiftPerm_zero, h0, Equiv.swap_apply_left, h1, ← Fin.succ_zero_eq_one, shiftPerm_succ,
      Equiv.swap_apply_left]
  · simp only [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.Perm.mul_apply, shiftPerm_succ]
    by_cases hy : e y = j
    · rw [hy, Equiv.swap_apply_right, Equiv.swap_apply_right, h1, ← Fin.succ_zero_eq_one, h0,
        Equiv.swap_apply_right, shiftPerm_zero]
    · have hγ0 : γ (e y) ≠ 0 := fun h => hy (by have h1' := congrArg γ h; simpa [γ] using h1')
      have hne1 : (γ (e y)).succ ≠ 1 := fun h =>
        hγ0 (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm))
      rw [h0, h1, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne1, shiftPerm_succ,
        show γ (γ (e y)) = e y from Equiv.swap_apply_self _ _ _]
      exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => hy (Fin.succ_injective _ h))

private theorem map_smul_pow {X : CovariantCocycle net} (φ : LeftInverse X) (n : ℕ)
    (c : ℂ) (t : Intertwiner (X.tensor (tensorPow X n)) (X.tensor (tensorPow X n))) :
    φ.map (tensorPow X n) (tensorPow X n) (c • t) = c • φ.map (tensorPow X n) (tensorPow X n) t :=
  (φ.map (tensorPow X n) (tensorPow X n)).map_smul c t

private theorem map_smul_perm_pow {X : CovariantCocycle net} (φ : LeftInverse X) (n : ℕ)
    (c : ℂ) (π : Equiv.Perm (Fin (n + 1))) :
    φ.map (tensorPow X n) (tensorPow X n) (c • permHom X (n + 1) π) =
      c • φ.map (tensorPow X n) (tensorPow X n) (permHom X (n + 1) π) :=
  (φ.map (tensorPow X n) (tensorPow X n)).map_smul c (permHom X (n + 1) π)

private theorem map_sum_pow {X : CovariantCocycle net} (φ : LeftInverse X) {ι : Type*}
    (s : Finset ι) (n : ℕ)
    (g : ι → Intertwiner (X.tensor (tensorPow X n)) (X.tensor (tensorPow X n))) :
    φ.map (tensorPow X n) (tensorPow X n) (∑ i ∈ s, g i) =
      ∑ i ∈ s, φ.map (tensorPow X n) (tensorPow X n) (g i) :=
  map_sum (φ.map (tensorPow X n) (tensorPow X n)) g s

private theorem map_permHom_decompose_zero {X : CovariantCocycle net} {φ : LeftInverse X}
    (hnorm : φ.IsNormalized) (m : ℕ) (e : Equiv.Perm (Fin (m + 1))) :
    φ.map (tensorPow X (m + 1)) (tensorPow X (m + 1))
      (permHom X (m + 2) (Equiv.Perm.decomposeFin.symm (0, e))) = permHom X (m + 1) e := by
  have hsh : (permHom X (m + 2) (Equiv.Perm.decomposeFin.symm (0, e)) :
      Intertwiner (X.tensor (tensorPow X (m + 1))) (X.tensor (tensorPow X (m + 1)))) =
      (Intertwiner.id X).tensor (permHom X (m + 1) e) :=
    Intertwiner.ext_at CausalPoset.nonempty.some
      (congrArg (fun t => t.app CausalPoset.nonempty.some) (permHom_shift X e))
  exact (congrArg (φ.map (tensorPow X (m + 1)) (tensorPow X (m + 1))) hsh).trans
    (hnorm.map_id_tensor (permHom X (m + 1) e))

private theorem map_permHom_decompose_succ {X : CovariantCocycle net} {φ : LeftInverse X}
    {μ : ℂ} (hbr : φ.map X X (braiding X X) = μ • Intertwiner.id X) (m : ℕ)
    (j : Fin (m + 1)) (e : Equiv.Perm (Fin (m + 1))) :
    φ.map (tensorPow X (m + 1)) (tensorPow X (m + 1))
      (permHom X (m + 2) (Equiv.Perm.decomposeFin.symm (j.succ, e))) = μ • permHom X (m + 1) e := by
  let γ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j
  have hadj : φ.map (tensorPow X (m + 1)) (tensorPow X (m + 1))
      (adjSwap X (0 : Fin (m + 1))) = μ • Intertwiner.id (tensorPow X (m + 1)) := by
    change φ.map (X.tensor (tensorPow X m)) (X.tensor (tensorPow X m))
      ((eqToHom (tensor_assoc X X (tensorPow X m))).comp
        (((braiding X X).tensor (Intertwiner.id (tensorPow X m))).comp
          (eqToHom (tensor_assoc X X (tensorPow X m)).symm))) = _
    rw [φ.map_tensor_id, hbr, Intertwiner.tensor_smul_left, Intertwiner.tensor_id]; rfl
  have h3 : permHom X (m + 2) (Equiv.Perm.decomposeFin.symm (j.succ, e)) =
      (permHom X (m + 2) (Equiv.Perm.decomposeFin.symm (0, γ))).comp
        ((adjSwap X (0 : Fin (m + 1))).comp
          (permHom X (m + 2) (Equiv.Perm.decomposeFin.symm (0, γ * e)))) := by
    rw [decomposeFin_symm_succ_eq_conj j e, permHom_mul, permHom_mul, permHom_adjSwap,
      Intertwiner.comp_assoc]; rfl
  let adj0 : Intertwiner (X.tensor (tensorPow X (m + 1)))
      (X.tensor (tensorPow X (m + 1))) := adjSwap X (0 : Fin (m + 1))
  have hdec : (permHom X (m + 2) (Equiv.Perm.decomposeFin.symm (j.succ, e)) :
      Intertwiner (X.tensor (tensorPow X (m + 1))) (X.tensor (tensorPow X (m + 1)))) =
      ((Intertwiner.id X).tensor (permHom X (m + 1) γ)).comp
        (adj0.comp ((Intertwiner.id X).tensor (permHom X (m + 1) (γ * e)))) := by
    let o : K := CausalPoset.nonempty.some; refine Intertwiner.ext_at o ?_
    have ho3 := congrArg (fun t => t.app o) h3
    have ho1 := congrArg (fun t => t.app o) (permHom_shift X γ)
    have ho2 := congrArg (fun t => t.app o) (permHom_shift X (γ * e))
    simp only [Intertwiner.comp_app] at ho3 ⊢; rw [ho3, ho1, ho2]
  have hmap := congrArg (φ.map (tensorPow X (m + 1)) (tensorPow X (m + 1))) hdec
  rw [φ.map_bimodule] at hmap
  have hadj0 : φ.map (tensorPow X (m + 1)) (tensorPow X (m + 1)) adj0 =
      μ • Intertwiner.id (tensorPow X (m + 1)) := hadj
  rwa [hadj0, Intertwiner.smul_comp, Intertwiner.id_comp, Intertwiner.comp_smul, ← permHom_mul,
    ← mul_assoc, Equiv.swap_mul_self, one_mul] at hmap

/-- Coset recursion for a normalized left inverse acting on `signedProjector X χ (n + 1)`. -/
theorem LeftInverse.map_signedProjector_succ {X : CovariantCocycle net} {φ : LeftInverse X}
    (hnorm : φ.IsNormalized) {χ : ℤ} (hχ : χ = 1 ∨ χ = -1) {μ : ℂ}
    (hbr : φ.map X X (braiding X X) = μ • Intertwiner.id X) (n : ℕ) :
    φ.map (tensorPow X n) (tensorPow X n) (signedProjector X χ (n + 1)) =
      ((1 - (n : ℂ) * (χ : ℂ) * μ) / ((n : ℂ) + 1)) • signedProjector X χ n := by
  match n with
  | 0 =>
      have h1 : (signedProjector X χ 1 :
          Intertwiner (X.tensor (unitCocycle net)) (X.tensor (unitCocycle net))) =
          Intertwiner.id (X.tensor (unitCocycle net)) :=
        Intertwiner.ext_at CausalPoset.nonempty.some
          ((congrArg (fun t => t.app CausalPoset.nonempty.some) (signedProjector_one X χ)).trans
            (by simp))
      change φ.map (unitCocycle net) (unitCocycle net) (signedProjector X χ 1) =
        ((1 - ((0 : ℕ) : ℂ) * (χ : ℂ) * μ) / (((0 : ℕ) : ℂ) + 1)) •
          (signedProjector X χ 0 : Intertwiner (unitCocycle net) (unitCocycle net))
      rw [h1, hnorm, show ((1 - ((0 : ℕ) : ℂ) * (χ : ℂ) * μ) / (((0 : ℕ) : ℂ) + 1)) = 1 by
        norm_num, one_smul, signedProjector_zero X χ]
  | m + 1 =>
      let S : Intertwiner (tensorPow X (m + 1)) (tensorPow X (m + 1)) :=
        ∑ e : Equiv.Perm (Fin (m + 1)), permWeight χ e • permHom X (m + 1) e
      let f : Equiv.Perm (Fin (m + 2)) →
          Intertwiner (X.tensor (tensorPow X (m + 1))) (X.tensor (tensorPow X (m + 1))) :=
        fun π => permWeight χ π • permHom X (m + 2) π
      have hzero : (∑ e : Equiv.Perm (Fin (m + 1)),
          φ.map (tensorPow X (m + 1)) (tensorPow X (m + 1))
            (f (Equiv.Perm.decomposeFin.symm (0, e)))) = S :=
        Finset.sum_congr rfl fun e _ => by
          have hwt : permWeight χ (Equiv.Perm.decomposeFin.symm (0, e)) = permWeight χ e := by
            rw [permWeight_decomposeFin_symm hχ, ite_eq_left_iff.mpr (fun h => absurd rfl h),
              one_mul]
          dsimp only [f]
          rw [map_smul_perm_pow φ (m + 1), hwt, map_permHom_decompose_zero hnorm m e]
      have hsucc : (∑ j : Fin (m + 1), ∑ e : Equiv.Perm (Fin (m + 1)),
          φ.map (tensorPow X (m + 1)) (tensorPow X (m + 1))
            (f (Equiv.Perm.decomposeFin.symm (j.succ, e)))) =
          (((m + 1 : ℕ) : ℂ) * (-(χ : ℂ) * μ)) • S := by
        have hj : ∀ j : Fin (m + 1), (∑ e : Equiv.Perm (Fin (m + 1)),
            φ.map (tensorPow X (m + 1)) (tensorPow X (m + 1))
              (f (Equiv.Perm.decomposeFin.symm (j.succ, e)))) = (-(χ : ℂ) * μ) • S := fun j => by
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
          have hwt : permWeight χ (Equiv.Perm.decomposeFin.symm (j.succ, e)) =
              -(χ : ℂ) * permWeight χ e := by
            rw [permWeight_decomposeFin_symm hχ,
              ite_eq_right_iff.mpr (fun h => absurd h (Fin.succ_ne_zero j))]
          dsimp only [f]; rw [map_smul_perm_pow φ (m + 1), hwt,
            map_permHom_decompose_succ hbr m j e, smul_smul, smul_smul]; congr 1; ring
        rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      have hsum_eq : φ.map (tensorPow X (m + 1)) (tensorPow X (m + 1))
          (∑ π : Equiv.Perm (Fin (m + 2)), f π) =
          (1 - ((m + 1 : ℕ) : ℂ) * (χ : ℂ) * μ) • S := by
        rw [(Equiv.sum_comp Equiv.Perm.decomposeFin.symm f).symm, Fintype.sum_prod_type,
          Fin.sum_univ_succ, map_add, map_sum_pow φ Finset.univ (m + 1),
          map_sum_pow φ Finset.univ (m + 1)]
        simp_rw [fun j : Fin (m + 1) => map_sum_pow φ Finset.univ (m + 1)
          (fun e => f (Equiv.Perm.decomposeFin.symm (j.succ, e)))]
        rw [hzero, hsucc]
        calc S + (((m + 1 : ℕ) : ℂ) * (-(χ : ℂ) * μ)) • S
            = (1 : ℂ) • S + (((m + 1 : ℕ) : ℂ) * (-(χ : ℂ) * μ)) • S := by rw [one_smul]
          _ = (1 - ((m + 1 : ℕ) : ℂ) * (χ : ℂ) * μ) • S := by rw [← add_smul]; congr 1; ring
      change φ.map (tensorPow X (m + 1)) (tensorPow X (m + 1))
        ((((m + 2).factorial : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin (m + 2)), f π) = _
      rw [map_smul_pow φ (m + 1), hsum_eq, smul_smul]
      change _ = _ • ((((m + 1).factorial : ℂ)⁻¹) • S)
      rw [smul_smul]; congr 1
      have hfac : ((m + 2).factorial : ℂ) = (((m + 1 : ℕ) : ℂ) + 1) * ((m + 1).factorial : ℂ) :=
        by rw [Nat.factorial_succ]; push_cast; ring
      have hn1 : (((m + 1 : ℕ) : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
      have hnf : ((m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
      rw [hfac]; push_cast; field_simp [hn1, hnf]

end SignedProjectors

/-! ### Statistics phase and dimension of irreducible finite-statistics cocycles -/

section IrreducibleStatistics
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H}

private theorem eq_of_div_eq_div_sign {χ₁ χ₂ : ℤ} {d₁ d₂ : ℕ}
    (hχ₁ : χ₁ = 1 ∨ χ₁ = -1) (hχ₂ : χ₂ = 1 ∨ χ₂ = -1) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (heq : (χ₁ : ℂ) / (d₁ : ℂ) = (χ₂ : ℂ) / (d₂ : ℂ)) : χ₁ = χ₂ ∧ d₁ = d₂ := by
  have hre : (χ₁ : ℝ) / (d₁ : ℝ) = (χ₂ : ℝ) / (d₂ : ℝ) := by
    have h := congrArg Complex.re heq
    have hcast : ∀ (a : ℤ) (b : ℕ), ((a : ℂ) / (b : ℂ)).re = (a : ℝ) / (b : ℝ) := fun a b => by
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
        Complex.ofReal_re]
    simpa [hcast] using h
  have hd₁' : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hd₂' : (0 : ℝ) < d₂ := Nat.cast_pos.mpr hd₂
  have hχ : χ₁ = χ₂ := by
    rcases hχ₁ with rfl | rfl <;> rcases hχ₂ with rfl | rfl
    · rfl
    · exfalso; have h1 : (0 : ℝ) < 1 / d₁ := by positivity
      have h2 : (-1 : ℝ) / d₂ < 0 := div_neg_of_neg_of_pos (by norm_num) hd₂'; linarith
    · exfalso; have h1 : (-1 : ℝ) / d₁ < 0 := div_neg_of_neg_of_pos (by norm_num) hd₁'
      have h2 : (0 : ℝ) < 1 / d₂ := by positivity
      linarith
    · rfl
  subst hχ
  have hχ_ne : (χ₁ : ℝ) ≠ 0 := by rcases hχ₁ with rfl | rfl <;> norm_num
  exact ⟨rfl, Nat.cast_injective
    (mul_left_cancel₀ hχ_ne ((div_eq_div_iff hd₁'.ne' hd₂'.ne').mp hre)).symm⟩

/-- **Classification of irreducible finite-statistics cocycles (`main.tex:2195–2203`, DHR71)**:
for any irreducible cocycle `X` and standard left inverse `φ`, there is a unique pair
`(χ, d) ∈ {1, -1} × ℕ_{>0}` such that `φ(ε(X, X)) = (χ / d) · 1_X`, `P_{χ, d} ≠ 0`, and
`P_{χ, d + 1} = 0`. -/
theorem existsUnique_statPhase_statDim_of_isStandard [Nontrivial H]
    {X : CovariantCocycle net} (hX : X.IsIrreducible) {φ : LeftInverse X} (hφ : φ.IsStandard) :
    ∃! p : ℤ × ℕ,
      (p.1 = 1 ∨ p.1 = -1) ∧ 0 < p.2 ∧
      φ.map X X (braiding X X) = ((p.1 : ℂ) / (p.2 : ℂ)) • Intertwiner.id X ∧
      signedProjector X p.1 p.2 ≠ 0 ∧
      signedProjector X p.1 (p.2 + 1) = 0 := by
  rcases hφ with ⟨hpos, hnorm, c, hc_pos, hR_sq⟩
  obtain ⟨z, hz⟩ := hX (φ.map X X (braiding X X))
  have hz_sa : Star.star z = z := Intertwiner.smul_id_injective X (by
    have hs : (φ.map X X (braiding X X)).star = φ.map X X (braiding X X) := by
      rw [← hpos.map_star X (braiding X X), braiding_star]
    rwa [hz, Intertwiner.star_smul, Intertwiner.star_id] at hs)
  let μ : ℝ := z.re
  have hz_eq : z = (μ : ℂ) := Complex.ext rfl (by
    have him := congrArg Complex.im hz_sa
    simp only [Complex.star_def, Complex.conj_im] at him; dsimp [μ]; linarith)
  rw [hz_eq] at hz
  have hμ_sq : μ ^ 2 = c := Complex.ofReal_injective (Intertwiner.smul_id_injective X (by
    change ((μ ^ 2 : ℝ) : ℂ) • Intertwiner.id X = (c : ℂ) • Intertwiner.id X
    rw [← hR_sq, hz, Intertwiner.smul_comp, Intertwiner.comp_smul, Intertwiner.id_comp,
      smul_smul, ← sq, Complex.ofReal_pow]))
  have hμ_ne : μ ≠ 0 := fun h0 => hc_pos.ne' (by rw [← hμ_sq, h0]; norm_num)
  let χ : ℤ := if 0 < μ then 1 else -1
  have hχ : χ = 1 ∨ χ = -1 := by by_cases h : 0 < μ <;> simp [χ, h]
  have hχμ_pos : 0 < (χ : ℝ) * μ := by
    by_cases h : 0 < μ
    · simp [χ, h]
    · have hlt : μ < 0 := lt_of_le_of_ne (not_lt.mp h) hμ_ne
      simp only [χ, h, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul, one_mul]; linarith
  have hex : ∃ n : ℕ, signedProjector X χ n = 0 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ((χ : ℝ) * μ))
    refine ⟨N, by_contra fun hne => ?_⟩
    have hmap_pos : (φ.map (tensorPow X N) (tensorPow X N)
        (signedProjector X χ (N + 1))).IsPositive :=
      hpos (tensorPow X N) (isPositive_signedProjector X χ (N + 1))
    rw [φ.map_signedProjector_succ hnorm hχ hz N, show ((1 - (N : ℂ) * (χ : ℂ) * (μ : ℂ)) /
        ((N : ℂ) + 1)) = (((1 - (N : ℝ) * ((χ : ℝ) * μ)) / ((N : ℝ) + 1) : ℝ) : ℂ) from by
      push_cast; ring] at hmap_pos
    have hge := Intertwiner.ofReal_smul_nonneg_imp (isPositive_signedProjector X χ N) hne hmap_pos
    have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hnum : 0 ≤ 1 - (N : ℝ) * ((χ : ℝ) * μ) := (div_nonneg_iff.mp hge).elim
      (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hden))
    have hgt : 1 < (N : ℝ) * ((χ : ℝ) * μ) := (div_lt_iff₀ hχμ_pos).mp hN
    linarith
  classical
  let m : ℕ := Nat.find hex
  have hm0 : signedProjector X χ m = 0 := Nat.find_spec hex
  have hm_ne0 : m ≠ 0 := fun h =>
    Intertwiner.id_ne_zero (unitCocycle net) (by rw [h, signedProjector_zero] at hm0; exact hm0)
  have hm_ne1 : m ≠ 1 := fun h =>
    Intertwiner.id_ne_zero (tensorPow X 1) (by rw [h, signedProjector_one] at hm0; exact hm0)
  let d : ℕ := m - 1
  have hd_pos : 0 < d := by omega
  have hPd_ne : signedProjector X χ d ≠ 0 := Nat.find_min hex (by omega)
  have hPd1 : signedProjector X χ (d + 1) = 0 := (show d + 1 = m by omega) ▸ hm0
  have hμ_eq : (μ : ℂ) = (χ : ℂ) / (d : ℂ) := by
    have h0 := (congrArg (φ.map (tensorPow X d) (tensorPow X d)) hPd1).trans (map_zero _)
    rw [φ.map_signedProjector_succ hnorm hχ hz d] at h0
    have hnum : 1 - (d : ℂ) * (χ : ℂ) * (μ : ℂ) = 0 :=
      (div_eq_zero_iff.mp ((smul_eq_zero.mp h0).resolve_right hPd_ne)).resolve_right
        (by exact_mod_cast Nat.succ_ne_zero d)
    have hχ2 : (χ : ℂ) * (χ : ℂ) = 1 := by rcases hχ with h | h <;> simp [h]
    have h2 : (d : ℂ) * (μ : ℂ) = (χ : ℂ) := calc
      (d : ℂ) * (μ : ℂ) = ((χ : ℂ) * (χ : ℂ)) * ((d : ℂ) * (μ : ℂ)) := by rw [hχ2, one_mul]
      _ = (χ : ℂ) * ((d : ℂ) * (χ : ℂ) * (μ : ℂ)) := by ring
      _ = (χ : ℂ) := by rw [(sub_eq_zero.mp hnum).symm, mul_one]
    exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr hd_pos.ne') (by rw [mul_comm]; exact h2)
  refine ⟨(χ, d), ⟨hχ, hd_pos, by rw [hz, hμ_eq], hPd_ne, hPd1⟩, ?_⟩
  rintro ⟨χ', d'⟩ ⟨hχ', hd', hbr', -, -⟩
  obtain ⟨h1, h2⟩ := eq_of_div_eq_div_sign hχ' hχ hd' hd_pos (Intertwiner.smul_id_injective X (by
    change ((χ' : ℂ) / (d' : ℂ)) • Intertwiner.id X = ((χ : ℂ) / (d : ℂ)) • Intertwiner.id X
    rw [← hbr', hz, hμ_eq]))
  exact Prod.ext h1 h2

private theorem statPhase_statDim_independent [Nontrivial H] {X : CovariantCocycle net}
    (hX : X.IsIrreducible) {φ₁ φ₂ : LeftInverse X} (hφ₁ : φ₁.IsStandard) (hφ₂ : φ₂.IsStandard) :
    (existsUnique_statPhase_statDim_of_isStandard hX hφ₁).choose =
      (existsUnique_statPhase_statDim_of_isStandard hX hφ₂).choose := by
  let p₁ := (existsUnique_statPhase_statDim_of_isStandard hX hφ₁).choose
  let p₂ := (existsUnique_statPhase_statDim_of_isStandard hX hφ₂).choose
  obtain ⟨hχ₁, hd₁, _, hP₁_ne, hP₁_zero⟩ :=
    (existsUnique_statPhase_statDim_of_isStandard hX hφ₁).choose_spec.1
  obtain ⟨hχ₂, hd₂, hbr₂, _, _⟩ :=
    (existsUnique_statPhase_statDim_of_isStandard hX hφ₂).choose_spec.1
  have h0 := (congrArg (φ₂.map (tensorPow X p₁.2) (tensorPow X p₁.2)) hP₁_zero).trans (map_zero _)
  rw [φ₂.map_signedProjector_succ hφ₂.2.1 hχ₁ hbr₂ p₁.2] at h0
  have hnum : 1 - (p₁.2 : ℂ) * (p₁.1 : ℂ) * ((p₂.1 : ℂ) / (p₂.2 : ℂ)) = 0 :=
    (div_eq_zero_iff.mp ((smul_eq_zero.mp h0).resolve_right hP₁_ne)).resolve_right
      (by exact_mod_cast Nat.succ_ne_zero p₁.2)
  have hreal : (1 : ℝ) - (p₁.2 : ℝ) * (p₁.1 : ℝ) * ((p₂.1 : ℝ) / (p₂.2 : ℝ)) = 0 := by
    have h := congrArg Complex.re hnum
    have hcast : (1 - (p₁.2 : ℂ) * (p₁.1 : ℂ) * ((p₂.1 : ℂ) / (p₂.2 : ℂ))) =
        (((1 : ℝ) - (p₁.2 : ℝ) * (p₁.1 : ℝ) * ((p₂.1 : ℝ) / (p₂.2 : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rwa [hcast, Complex.ofReal_re, Complex.zero_re] at h
  have hd₁' : (0 : ℝ) < p₁.2 := Nat.cast_pos.mpr hd₁
  have hd₂' : (0 : ℝ) < p₂.2 := Nat.cast_pos.mpr hd₂
  have hχ : p₁.1 = p₂.1 := by
    rcases hχ₁ with h1 | h1 <;> rcases hχ₂ with h2 | h2
    · rw [h1, h2]
    · exfalso; rw [h1, h2] at hreal
      have hpos : (0 : ℝ) < (p₁.2 : ℝ) / (p₂.2 : ℝ) := div_pos hd₁' hd₂'
      have hs : (p₁.2 : ℝ) * ((1 : ℤ) : ℝ) * (((-1 : ℤ) : ℝ) / (p₂.2 : ℝ)) =
          -((p₁.2 : ℝ) / (p₂.2 : ℝ)) := by push_cast; ring
      rw [hs] at hreal; linarith
    · exfalso; rw [h1, h2] at hreal
      have hpos : (0 : ℝ) < (p₁.2 : ℝ) / (p₂.2 : ℝ) := div_pos hd₁' hd₂'
      have hs : (p₁.2 : ℝ) * ((-1 : ℤ) : ℝ) * (((1 : ℤ) : ℝ) / (p₂.2 : ℝ)) =
          -((p₁.2 : ℝ) / (p₂.2 : ℝ)) := by push_cast; ring
      rw [hs] at hreal; linarith
    · rw [h1, h2]
  have hprod1 : (p₁.1 : ℝ) * (p₂.1 : ℝ) = 1 := by
    rw [hχ]; rcases hχ₂ with h | h <;> rw [h] <;> norm_num
  have hdiv1 : (p₁.2 : ℝ) / (p₂.2 : ℝ) = 1 := by
    have h1 : (p₁.2 : ℝ) * ((p₁.1 : ℝ) * (p₂.1 : ℝ)) / (p₂.2 : ℝ) = 1 := by
      have : (p₁.2 : ℝ) * (p₁.1 : ℝ) * ((p₂.1 : ℝ) / (p₂.2 : ℝ)) =
          (p₁.2 : ℝ) * ((p₁.1 : ℝ) * (p₂.1 : ℝ)) / (p₂.2 : ℝ) := by ring
      linarith
    rwa [hprod1, mul_one] at h1
  exact Prod.ext hχ (Nat.cast_injective ((div_eq_one_iff_eq hd₂'.ne').mp hdiv1))

/-- Statistics phase `χ(X) ∈ {1, -1}` of an irreducible finite-statistics cocycle. -/
noncomputable def CovariantCocycle.statPhase [Nontrivial H] {X : CovariantCocycle net}
    (hX : X.IsIrreducible) (hfin : X.HasFiniteStatistics) : ℤ :=
  (existsUnique_statPhase_statDim_of_isStandard hX hfin.choose_spec).choose.1

/-- Statistical dimension `d(X) ∈ ℕ_{>0}` of an irreducible finite-statistics cocycle. -/
noncomputable def CovariantCocycle.statDim [Nontrivial H] {X : CovariantCocycle net}
    (hX : X.IsIrreducible) (hfin : X.HasFiniteStatistics) : ℕ :=
  (existsUnique_statPhase_statDim_of_isStandard hX hfin.choose_spec).choose.2

theorem CovariantCocycle.statPhase_sign [Nontrivial H] {X : CovariantCocycle net}
    (hX : X.IsIrreducible) (hfin : X.HasFiniteStatistics) :
    X.statPhase hX hfin = 1 ∨ X.statPhase hX hfin = -1 :=
  (existsUnique_statPhase_statDim_of_isStandard hX hfin.choose_spec).choose_spec.1.1

theorem CovariantCocycle.statDim_pos [Nontrivial H] {X : CovariantCocycle net}
    (hX : X.IsIrreducible) (hfin : X.HasFiniteStatistics) : 0 < X.statDim hX hfin :=
  (existsUnique_statPhase_statDim_of_isStandard hX hfin.choose_spec).choose_spec.1.2.1

theorem CovariantCocycle.signedProjector_statDim_ne_zero [Nontrivial H]
    {X : CovariantCocycle net} (hX : X.IsIrreducible) (hfin : X.HasFiniteStatistics) :
    signedProjector X (X.statPhase hX hfin) (X.statDim hX hfin) ≠ 0 :=
  (existsUnique_statPhase_statDim_of_isStandard hX hfin.choose_spec).choose_spec.1.2.2.2.1

theorem CovariantCocycle.signedProjector_statDim_succ_eq_zero [Nontrivial H]
    {X : CovariantCocycle net} (hX : X.IsIrreducible) (hfin : X.HasFiniteStatistics) :
    signedProjector X (X.statPhase hX hfin) (X.statDim hX hfin + 1) = 0 :=
  (existsUnique_statPhase_statDim_of_isStandard hX hfin.choose_spec).choose_spec.1.2.2.2.2

/-- Every standard left inverse `φ` on an irreducible cocycle `X` satisfies
`φ_{X, X}(ε(X, X)) = (χ(X) / d(X)) · 1_X`. -/
theorem CovariantCocycle.map_braiding_eq_statPhase_div_statDim [Nontrivial H]
    {X : CovariantCocycle net} (hX : X.IsIrreducible) (hfin : X.HasFiniteStatistics)
    {φ : LeftInverse X} (hφ : φ.IsStandard) :
    φ.map X X (braiding X X) =
      ((X.statPhase hX hfin : ℂ) / (X.statDim hX hfin : ℂ)) • Intertwiner.id X := by
  have heq := statPhase_statDim_independent hX hfin.choose_spec hφ
  rw [show X.statPhase hX hfin = _ from congrArg Prod.fst heq,
    show X.statDim hX hfin = _ from congrArg Prod.snd heq]
  exact (existsUnique_statPhase_statDim_of_isStandard hX hφ).choose_spec.1.2.2.1

private theorem statPhase_statDim_eq_of_unitaryIso [Nontrivial H] {X Y : CovariantCocycle net}
    (u : (covariantCocycleCStarCategory net).UnitaryIso X Y)
    (hX : X.IsIrreducible) (hX_fin : X.HasFiniteStatistics)
    (hY : Y.IsIrreducible) (hY_fin : Y.HasFiniteStatistics) :
    X.statPhase hX hX_fin = Y.statPhase hY hY_fin ∧
      X.statDim hX hX_fin = Y.statDim hY hY_fin := by
  have ⟨φ, hφ_std⟩ := hX_fin
  have hbrX := X.map_braiding_eq_statPhase_div_statDim hX hX_fin hφ_std
  let uh : Intertwiner X Y := u.hom
  have hu1 : uh.star.comp uh = Intertwiner.id X := u.starHom_comp_hom
  have hu2 : uh.comp uh.star = Intertwiner.id Y := u.hom_comp_starHom
  let ψ : LeftInverse Y := φ.restrictSubobject uh.star 1
  have hψ_br : ψ.map Y Y (braiding Y Y) =
      ((X.statPhase hX hX_fin : ℂ) / (X.statDim hX hX_fin : ℂ)) • Intertwiner.id Y := by
    rw [φ.restrictSubobject_map, Complex.ofReal_one, inv_one, one_smul,
      φ.map_conj_braiding uh.star, Intertwiner.star_involutive, hbrX, Intertwiner.smul_comp,
      Intertwiner.id_comp, Intertwiner.comp_smul, hu2]
  have hψ_std : ψ.IsStandard := by
    refine ⟨φ.restrictSubobject_isPositive hφ_std.1 uh.star zero_le_one,
      φ.restrictSubobject_isNormalized uh.star zero_lt_one (by simpa [hu1] using hφ_std.2.1),
      ((X.statDim hX hX_fin : ℝ) ^ 2)⁻¹,
      inv_pos.mpr (sq_pos_of_pos (Nat.cast_pos.mpr (X.statDim_pos hX hX_fin))), ?_⟩
    rw [hψ_br, Intertwiner.smul_comp, Intertwiner.comp_smul, Intertwiner.id_comp, smul_smul]
    congr 1
    have hχ2 : ((X.statPhase hX hX_fin : ℂ)) ^ 2 = 1 := by
      rcases X.statPhase_sign hX hX_fin with h | h <;> simp [h]
    rw [div_mul_div_comm, ← sq, hχ2, ← sq, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_natCast, one_div]
  exact eq_of_div_eq_div_sign (X.statPhase_sign hX hX_fin) (Y.statPhase_sign hY hY_fin)
    (X.statDim_pos hX hX_fin) (Y.statDim_pos hY hY_fin)
    (Intertwiner.smul_id_injective Y
      (hψ_br.symm.trans (Y.map_braiding_eq_statPhase_div_statDim hY hY_fin hψ_std)))

theorem CovariantCocycle.statPhase_eq_of_unitaryIso [Nontrivial H] {X Y : CovariantCocycle net}
    (u : (covariantCocycleCStarCategory net).UnitaryIso X Y)
    (hX : X.IsIrreducible) (hX_fin : X.HasFiniteStatistics)
    (hY : Y.IsIrreducible) (hY_fin : Y.HasFiniteStatistics) :
    X.statPhase hX hX_fin = Y.statPhase hY hY_fin :=
  (statPhase_statDim_eq_of_unitaryIso u hX hX_fin hY hY_fin).1

theorem CovariantCocycle.statDim_eq_of_unitaryIso [Nontrivial H] {X Y : CovariantCocycle net}
    (u : (covariantCocycleCStarCategory net).UnitaryIso X Y)
    (hX : X.IsIrreducible) (hX_fin : X.HasFiniteStatistics)
    (hY : Y.IsIrreducible) (hY_fin : Y.HasFiniteStatistics) :
    X.statDim hX hX_fin = Y.statDim hY hY_fin :=
  (statPhase_statDim_eq_of_unitaryIso u hX hX_fin hY hY_fin).2

private theorem statPhase_statDim_of_isSimpleWith [Nontrivial H] {X : CovariantCocycle net}
    (hX : X.IsIrreducible) (hfin : X.HasFiniteStatistics) {χ : ℤ} (hS : X.IsSimpleWith χ) :
    X.statPhase hX hfin = χ ∧ X.statDim hX hfin = 1 := by
  have ⟨φ, hφ_std⟩ := hfin
  have h1 : φ.map X X (braiding X X) = ((χ : ℂ) / ((1 : ℕ) : ℂ)) • Intertwiner.id X := by
    rw [hS.braiding_eq, map_smul, hφ_std.2.1.map_id X, Nat.cast_one, div_one]
  exact eq_of_div_eq_div_sign (X.statPhase_sign hX hfin) hS.sign (X.statDim_pos hX hfin)
    zero_lt_one (Intertwiner.smul_id_injective X
      ((X.map_braiding_eq_statPhase_div_statDim hX hfin hφ_std).symm.trans h1))

theorem CovariantCocycle.statPhase_of_isSimpleWith [Nontrivial H] {X : CovariantCocycle net}
    (hX : X.IsIrreducible) (hfin : X.HasFiniteStatistics) {χ : ℤ} (hS : X.IsSimpleWith χ) :
    X.statPhase hX hfin = χ := (statPhase_statDim_of_isSimpleWith hX hfin hS).1

theorem CovariantCocycle.statDim_of_isSimpleWith [Nontrivial H] {X : CovariantCocycle net}
    (hX : X.IsIrreducible) (hfin : X.HasFiniteStatistics) {χ : ℤ} (hS : X.IsSimpleWith χ) :
    X.statDim hX hfin = 1 := (statPhase_statDim_of_isSimpleWith hX hfin hS).2

end IrreducibleStatistics

/-! ### Iterated left inverses and simplicity of the determinant subobject -/

section DeterminantSubobject
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H}

/-- Iterated left inverse `φ^{\otimes n}` on `tensorPow X n`. -/
noncomputable def LeftInverse.tensorPow {X : CovariantCocycle net} (φ : LeftInverse X) :
    ∀ n : ℕ, LeftInverse (Papers.arxiv_2306_08449.tensorPow X n)
  | 0 => unitLeftInverse net
  | n + 1 => φ.tensor (φ.tensorPow n)

theorem LeftInverse.tensorPow_isPositive {X : CovariantCocycle net} {φ : LeftInverse X}
    (hpos : φ.IsPositive) : ∀ n : ℕ, (φ.tensorPow n).IsPositive
  | 0 => (unitLeftInverse_isStandard net).1
  | n + 1 => LeftInverse.tensor_isPositive hpos (φ.tensorPow_isPositive hpos n)

theorem LeftInverse.tensorPow_isNormalized {X : CovariantCocycle net} {φ : LeftInverse X}
    (hnorm : φ.IsNormalized) : ∀ n : ℕ, (φ.tensorPow n).IsNormalized
  | 0 => (unitLeftInverse_isStandard net).2.1
  | n + 1 => LeftInverse.tensor_isNormalized hnorm (φ.tensorPow_isNormalized hnorm n)

theorem LeftInverse.tensorPow_map_braiding {X : CovariantCocycle net} {φ : LeftInverse X}
    {μ : ℂ} (hbr : φ.map X X (braiding X X) = μ • Intertwiner.id X) :
    ∀ n : ℕ,
      (φ.tensorPow n).map (Papers.arxiv_2306_08449.tensorPow X n)
          (Papers.arxiv_2306_08449.tensorPow X n)
          (braiding (Papers.arxiv_2306_08449.tensorPow X n)
            (Papers.arxiv_2306_08449.tensorPow X n)) =
        (μ ^ n) • Intertwiner.id (Papers.arxiv_2306_08449.tensorPow X n)
  | 0 => Intertwiner.ext_at CausalPoset.nonempty.some (by
      change ((unitLeftInverse net).map (unitCocycle net) (unitCocycle net)
        (braiding (unitCocycle net) (unitCocycle net))).app CausalPoset.nonempty.some =
        ((μ ^ 0) • Intertwiner.id (unitCocycle net)).app CausalPoset.nonempty.some
      dsimp only [unitLeftInverse]; simp)
  | n + 1 => by
      have h := LeftInverse.tensor_map_braiding φ (φ.tensorPow n)
      rwa [hbr, φ.tensorPow_map_braiding hbr n, Intertwiner.tensor_smul_left,
        Intertwiner.tensor_smul_right, Intertwiner.tensor_id, smul_smul, ← pow_succ'] at h

theorem LeftInverse.tensorPow_map_signedProjector {X : CovariantCocycle net} {φ : LeftInverse X}
    (hnorm : φ.IsNormalized) {χ : ℤ} (hχ : χ = 1 ∨ χ = -1) {μ : ℂ}
    (hbr : φ.map X X (braiding X X) = μ • Intertwiner.id X) :
    ∀ n : ℕ, (φ.tensorPow n).map (unitCocycle net) (unitCocycle net)
        ((signedProjector X χ n).tensor (Intertwiner.id (unitCocycle net))) =
      (∏ k ∈ Finset.range n, (1 - (k : ℂ) * (χ : ℂ) * μ) / ((k : ℂ) + 1)) •
        Intertwiner.id (unitCocycle net)
  | 0 => Intertwiner.ext_at CausalPoset.nonempty.some (by
      change ((unitLeftInverse net).map (unitCocycle net) (unitCocycle net)
        ((signedProjector X χ 0).tensor (Intertwiner.id (unitCocycle net)))).app
        CausalPoset.nonempty.some =
        ((∏ k ∈ Finset.range 0, (1 - (k : ℂ) * (χ : ℂ) * μ) / ((k : ℂ) + 1)) •
          Intertwiner.id (unitCocycle net)).app CausalPoset.nonempty.some
      dsimp only [unitLeftInverse]; simp [Intertwiner.comp_app, eqToHom_app])
  | n + 1 => by
      let Pn : Intertwiner (X.tensor (Papers.arxiv_2306_08449.tensorPow X n))
          (X.tensor (Papers.arxiv_2306_08449.tensorPow X n)) := signedProjector X χ (n + 1)
      change (φ.tensorPow n).map (unitCocycle net) (unitCocycle net)
        (φ.map ((Papers.arxiv_2306_08449.tensorPow X n).tensor (unitCocycle net))
          ((Papers.arxiv_2306_08449.tensorPow X n).tensor (unitCocycle net))
          ((eqToHom (tensor_assoc X (Papers.arxiv_2306_08449.tensorPow X n)
              (unitCocycle net))).comp
            ((Pn.tensor (Intertwiner.id (unitCocycle net))).comp
              (eqToHom (tensor_assoc X (Papers.arxiv_2306_08449.tensorPow X n)
                (unitCocycle net)).symm)))) = _
      rw [φ.map_tensor_id (unitCocycle net) Pn, φ.map_signedProjector_succ hnorm hχ hbr n,
        Intertwiner.tensor_smul_left, map_smul, φ.tensorPow_map_signedProjector hnorm hχ hbr n,
        smul_smul, Finset.prod_range_succ, mul_comm]

private theorem prod_range_statDim_factor {χ : ℤ} (hχ : χ = 1 ∨ χ = -1) {d : ℕ} (hd : 0 < d) :
    (∏ k ∈ Finset.range d, (1 - (k : ℂ) * (χ : ℂ) * ((χ : ℂ) / (d : ℂ))) / ((k : ℂ) + 1)) =
      (((d : ℝ) ^ d : ℝ) : ℂ)⁻¹ := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hχ2 : (χ : ℂ) * (χ : ℂ) = 1 := by rcases hχ with rfl | rfl <;> simp
  have hterm : ∀ k ∈ Finset.range d,
      (1 - (k : ℂ) * (χ : ℂ) * ((χ : ℂ) / (d : ℂ))) / ((k : ℂ) + 1) =
        (((d - k : ℕ) : ℂ)) / ((d : ℂ) * ((k + 1 : ℕ) : ℂ)) := fun k hk => by
    rw [mul_div_assoc', mul_assoc, hχ2, mul_one, Nat.cast_sub (le_of_lt (Finset.mem_range.mp hk))]
    have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    push_cast; field_simp [hd_ne, hk1]
  rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range]
  have hnum : (∏ k ∈ Finset.range d, ((d - k : ℕ) : ℂ)) =
      ∏ k ∈ Finset.range d, ((k + 1 : ℕ) : ℂ) :=
    (Finset.prod_congr rfl fun k hk => by
      have := Finset.mem_range.mp hk; congr 1; omega).trans
      (Finset.prod_range_reflect (fun k => ((k + 1 : ℕ) : ℂ)) d)
  have hfac : (∏ k ∈ Finset.range d, ((k + 1 : ℕ) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [hnum, mul_comm ((d : ℂ) ^ d), ← div_div, div_self hfac, one_div]; push_cast; rfl

/-- **Simplicity of the determinant subobject (`main.tex:2195–2203`, DHR71)**:
for any irreducible finite-statistics cocycle `X` with phase `χ` and dimension `d`, the nonzero
Riesz projector `signedProjector X χ d` splits as a simple subobject `D ⊆ X^{\otimes d}` with
statistics sign `χ^d`. -/
theorem exists_simple_det_subobject [Nontrivial H] {X : CovariantCocycle net}
    (hX : X.IsIrreducible) (hfin : X.HasFiniteStatistics) :
    ∃ (D : CovariantCocycle net) (w : Intertwiner D (tensorPow X (X.statDim hX hfin))),
      w.star.comp w = Intertwiner.id D ∧
      w.comp w.star = signedProjector X (X.statPhase hX hfin) (X.statDim hX hfin) ∧
      D.IsSimpleWith ((X.statPhase hX hfin) ^ (X.statDim hX hfin)) := by
  let χ : ℤ := X.statPhase hX hfin
  let d : ℕ := X.statDim hX hfin
  have hχ : χ = 1 ∨ χ = -1 := X.statPhase_sign hX hfin
  have hd : 0 < d := X.statDim_pos hX hfin
  obtain ⟨D, w, hw_iso, hw_proj⟩ := exists_subobject_of_isStarProjection _
    (isStarProjection_signedProjector X χ d) (X.signedProjector_statDim_ne_zero hX hfin)
  have ⟨φ, hφ_std⟩ := hfin
  have hbr := X.map_braiding_eq_statPhase_div_statDim hX hfin hφ_std
  let Φ : LeftInverse (tensorPow X d) := φ.tensorPow d
  let α : ℝ := ((d : ℝ) ^ d)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (pow_pos (Nat.cast_pos.mpr hd) d)
  let φD : LeftInverse D := Φ.restrictSubobject w α
  have hφD_pos : φD.IsPositive :=
    Φ.restrictSubobject_isPositive (φ.tensorPow_isPositive hφ_std.1 d) w hα_pos.le
  have hφD_norm : φD.IsNormalized := Φ.restrictSubobject_isNormalized w hα_pos (by
    rw [hw_proj, φ.tensorPow_map_signedProjector hφ_std.2.1 hχ hbr d,
      prod_range_statDim_factor hχ hd]; push_cast [α]; rfl)
  have hφD_br : φD.map D D (braiding D D) = ((χ ^ d : ℤ) : ℂ) • Intertwiner.id D := by
    dsimp only [φD]
    rw [Φ.restrictSubobject_map, Φ.map_conj_braiding w, φ.tensorPow_map_braiding hbr d,
      Intertwiner.smul_comp, Intertwiner.id_comp, Intertwiner.comp_smul, hw_iso, smul_smul]
    congr 1; push_cast [α]; rw [div_pow, inv_inv]
    exact mul_div_cancel₀ _ (pow_ne_zero d (Nat.cast_ne_zero.mpr hd.ne'))
  have hχd : χ ^ d = 1 ∨ χ ^ d = -1 := by
    rcases hχ with h | h
    · left; rw [h, one_pow]
    · rw [h]; exact neg_one_pow_eq_or ℤ d
  have hχd_sq : ((χ ^ d : ℤ) : ℂ) * ((χ ^ d : ℤ) : ℂ) = 1 := by
    rcases hχd with h | h <;> simp [h]
  have hφD_std : φD.IsStandard := ⟨hφD_pos, hφD_norm, 1, zero_lt_one, by
    rw [hφD_br, Intertwiner.smul_comp, Intertwiner.comp_smul, Intertwiner.id_comp, smul_smul,
      hχd_sq, Complex.ofReal_one]⟩
  let a : Intertwiner (D.tensor D) (D.tensor D) :=
    braiding D D - ((χ ^ d : ℤ) : ℂ) • Intertwiner.id (D.tensor D)
  have hstar_c : Star.star ((χ ^ d : ℤ) : ℂ) = ((χ ^ d : ℤ) : ℂ) := by
    rw [← Complex.ofReal_intCast, Complex.star_def, Complex.conj_ofReal]
  have ha_sq : a.star.comp a =
      (2 : ℂ) • Intertwiner.id (D.tensor D) - (2 * ((χ ^ d : ℤ) : ℂ)) • braiding D D := by
    dsimp only [a]
    rw [Intertwiner.star_sub, braiding_star, Intertwiner.star_smul, hstar_c, Intertwiner.star_id,
      Intertwiner.sub_comp, Intertwiner.comp_sub, Intertwiner.comp_sub, braiding_symmetry,
      Intertwiner.comp_smul, Intertwiner.comp_id, Intertwiner.smul_comp, Intertwiner.id_comp,
      Intertwiner.smul_comp, Intertwiner.comp_smul, Intertwiner.id_comp, smul_smul, hχd_sq,
      one_smul]
    calc Intertwiner.id (D.tensor D) - ((χ ^ d : ℤ) : ℂ) • braiding D D -
          (((χ ^ d : ℤ) : ℂ) • braiding D D - Intertwiner.id (D.tensor D))
        = (Intertwiner.id (D.tensor D) + Intertwiner.id (D.tensor D)) -
            (((χ ^ d : ℤ) : ℂ) • braiding D D + ((χ ^ d : ℤ) : ℂ) • braiding D D) := by abel
      _ = (2 : ℂ) • Intertwiner.id (D.tensor D) - (2 * ((χ ^ d : ℤ) : ℂ)) • braiding D D := by
          rw [← two_smul ℂ (Intertwiner.id (D.tensor D)), ← two_smul ℂ (((χ ^ d : ℤ) : ℂ) • _),
            smul_smul]
  have hmap_a : φD.map D D (a.star.comp a) = 0 := by
    rw [ha_sq, map_sub, map_smul, map_smul, hφD_norm.map_id D, hφD_br, smul_smul, mul_assoc,
      hχd_sq, mul_one, sub_self]
  exact ⟨D, w, hw_iso, hw_proj, hχd,
    sub_eq_zero.mp (LeftInverse.IsStandard.eq_zero_of_map_star_comp_self hφD_std hmap_a)⟩

end DeterminantSubobject

end Papers.arxiv_2306_08449

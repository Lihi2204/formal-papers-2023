module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Amy, "Complete Equational Theories
   for the Sum-Over-Paths with Unbalanced Amplitudes", arXiv:2306.16369,
   https://arxiv.org/abs/2306.16369, DOI: https://doi.org/10.4204/EPTCS.384.8. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2306_16369.UnbalancedSOP

import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

/-!
# Ring Completeness and Sharpness for Unbalanced Sum-Over-Paths

Formalizes Theorem 3.11 (`thm:complete`, `main.tex:504-516`) of Matthew Amy,
*Complete Equational Theories for the Sum-Over-Paths with Unbalanced Amplitudes*
(`arXiv:2306.16369`), together with the exact sharpness counterexample showing
that `IsUnit (2 : R)` is both sufficient and necessary (for `n ≥ 1`) for
completeness of `REquiv` over a commutative ring `R`.

## Main results

- `Papers.arxiv_2306_16369.REquiv.to_normalForm`: every closed unbalanced
  sum-over-paths over a ring `R` with `IsUnit (2 : R)` is `REquiv`-equivalent
  to its canonical normal form.
- `Papers.arxiv_2306_16369.unbalanced_complete`: Theorem 3.11 (`thm:complete`)
  with the sharp hypothesis `IsUnit (2 : R)`.
- `Papers.arxiv_2306_16369.unbalanced_incomplete_of_not_isUnit_two`,
  `Papers.arxiv_2306_16369.unbalanced_incomplete_int`, and
  `Papers.arxiv_2306_16369.unbalanced_incomplete_zmod2`: counterexamples
  proving incompleteness whenever `2` is not a unit in `R` (e.g. `ℤ`, `ZMod 2`).
- `Papers.arxiv_2306_16369.unbalanced_complete_iff_isUnit_two`: exact
  `iff` characterization for `n ≥ 1`.
-/

public section

namespace Papers.arxiv_2306_16369

namespace REquiv

/-- Replacing one ket coordinate `ket i` by a fresh variable `z` using Rule `(H)`
when `2` is a unit in `R` (`main.tex:511`). -/
private theorem replace_ket_coord {R : Type*} [CommRing R] {n : ℕ} (h2 : IsUnit (2 : R))
    (r : RExpr R) (ket : Fin n → BoolExpr) (i : Fin n) (z y : ℕ)
    (hzy : z ≠ y) (hzr : z ∉ r.fv) (hzk : ∀ j, z ∉ (ket j).fv)
    (hyr : y ∉ r.fv) (hyk : ∀ j, y ∉ (ket j).fv) :
    REquiv ⟨[], r, ket⟩
      ⟨[z, y],
       .mul (.pow (.const (-1)) (.mul (.var y) (.xor (.var z) (ket i))))
         (.mul (.const (↑(h2.unit⁻¹) : R)) r),
       Function.update ket i (.var z)⟩ := by
  let u : R := ↑(h2.unit⁻¹)
  have hu2 : (2 : R) * u = 1 := by
    change ((h2.unit : R) * (↑(h2.unit⁻¹) : R)) = 1
    exact_mod_cast Units.mul_inv h2.unit
  let Ψ : UnbalancedSOP R n := ⟨[], .mul (.const u) r, Function.update ket i (.var z)⟩
  have hyΨ : y ∉ Ψ.allVars := by
    rw [UnbalancedSOP.mem_allVars_iff]
    simp only [Ψ, RExpr.fv_mul, RExpr.fv_const, Finset.empty_union, List.not_mem_nil, or_false,
      not_or, not_exists]
    refine ⟨hyr, fun j => ?_⟩
    by_cases hji : j = i
    · subst hji; simp [hzy.symm]
    · simp [Function.update_of_ne hji, hyk j]
  have hH := ruleH z y (ket i) Ψ hzy (hzk i) (hyk i) hyΨ (by simp [Ψ]) (by simp [Ψ])
  have hket_eq : (fun j => (Ψ.ket j).subst z (ket i)) = ket := by
    funext j
    by_cases hji : j = i
    · subst hji; simp [Ψ]
    · simp only [Ψ, Function.update_of_ne hji]
      exact BoolExpr.subst_of_notMem (hzk j) (ket i)
  have hamp_eq : RExprEquiv (.mul (.const 2) (Ψ.amp.subst z (ket i))) r := by
    apply RExprEquiv.complete
    intro env
    simp only [Ψ, RExpr.subst_mul, RExpr.subst_const, RExpr.subst_of_notMem hzr,
      RExpr.eval_mul, RExpr.eval_const]
    rw [← mul_assoc, hu2, one_mul]
  have hrhs : REquiv ⟨[], .mul (.const 2) (Ψ.amp.subst z (ket i)),
      fun j => (Ψ.ket j).subst z (ket i)⟩ ⟨[], r, ket⟩ := by
    rw [hket_eq]
    exact amp_congr [] hamp_eq ket
  exact trans (symm hrhs) (symm hH)

/-- Eliminating all output ket expressions `ket 0, ..., ket (n - 1)` in favor of
fresh bound variables `M, ..., M + n - 1` using `n` applications of Rule `(H)`
(`main.tex:511`). -/
private theorem elim_ket_exprs {R : Type*} [CommRing R] {n : ℕ} (h2 : IsUnit (2 : R))
    (r : RExpr R) (ket : Fin n → BoolExpr) (M : ℕ)
    (hMr : ∀ v ∈ r.fv, v < M) (hMk : ∀ i v, v ∈ (ket i).fv → v < M) :
    ∃ (ws : List ℕ) (r' : RExpr R),
      (∀ w ∈ ws, M + n ≤ w) ∧
      r'.fv ⊆ r.fv ∪ (Finset.univ.biUnion fun i => (ket i).fv) ∪
        ((List.finRange n).map (fun i => M + i.val)).toFinset ∪ ws.toFinset ∧
      REquiv ⟨[], r, ket⟩
        ⟨((List.finRange n).map fun i => M + i.val) ++ ws, r', fun i => .var (M + i.val)⟩ := by
  suffices ∀ (k : ℕ) (hk : k ≤ n),
      ∃ (ws : List ℕ) (r' : RExpr R),
        (∀ w ∈ ws, M + n ≤ w ∧ w < M + n + k) ∧
        r'.fv ⊆ r.fv ∪ (Finset.univ.biUnion fun i => (ket i).fv) ∪
          ((List.finRange k).map (fun i => M + i.val)).toFinset ∪ ws.toFinset ∧
        REquiv ⟨[], r, ket⟩
          ⟨((List.finRange k).map fun i => M + i.val) ++ ws, r',
           fun i : Fin n => if i.val < k then .var (M + i.val) else ket i⟩ by
    rcases this n le_rfl with ⟨ws, r', hws, hfv, heq⟩
    have hket_eq : (fun i : Fin n => if i.val < n then BoolExpr.var (M + i.val) else ket i) =
        (fun i : Fin n => .var (M + i.val)) := by
      funext i; simp [i.isLt]
    rw [hket_eq] at heq
    exact ⟨ws, r', fun w hw => (hws w hw).1, hfv, heq⟩
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[], r, by simp, by intro v hv; simp [hv], ?_⟩
    have hket0 :
        (fun i : Fin n => if i.val < 0 then BoolExpr.var (M + i.val) else ket i) = ket := by
      funext i; simp
    rw [hket0]
    exact refl _
  | succ k ih =>
    intro hk
    rcases ih (Nat.le_of_succ_le hk) with ⟨ws, r', hws, hfv, heq⟩
    let idx : Fin n := ⟨k, hk⟩
    let z := M + k
    let y := M + n + k
    let ketk : Fin n → BoolExpr :=
      fun i => if i.val < k then .var (M + i.val) else ket i
    have hzy : z ≠ y := by dsimp [z, y]; omega
    have hv_lt (v : ℕ) (hv : v ∈ r'.fv) : v ≠ z ∧ v ≠ y := by
      have hmem := hfv hv
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        List.mem_toFinset, List.mem_map, List.mem_finRange] at hmem
      rcases hmem with ((h1 | ⟨j, h2⟩) | ⟨j, hj⟩) | h3
      · have := hMr v h1; constructor <;> dsimp [z, y] <;> omega
      · have := hMk j v h2; constructor <;> dsimp [z, y] <;> omega
      · subst hj; constructor <;> dsimp [z, y] <;> omega
      · have := hws v h3; constructor <;> dsimp [z, y] <;> omega
    have hzr' : z ∉ r'.fv := fun h => (hv_lt z h).1 rfl
    have hyr' : y ∉ r'.fv := fun h => (hv_lt y h).2 rfl
    have hzk : ∀ j, z ∉ (ketk j).fv := by
      intro j hj
      dsimp only [ketk] at hj
      split_ifs at hj with hjk
      · simp only [BoolExpr.fv_var, Finset.mem_singleton] at hj
        dsimp [z] at hj; omega
      · have := hMk j z hj; dsimp [z] at this; omega
    have hyk : ∀ j, y ∉ (ketk j).fv := by
      intro j hj
      dsimp only [ketk] at hj
      split_ifs at hj with hjk
      · simp only [BoolExpr.fv_var, Finset.mem_singleton] at hj
        dsimp [y] at hj; omega
      · have := hMk j y hj; dsimp [y] at this; omega
    have hstep := replace_ket_coord h2 r' ketk idx z y hzy hzr' hzk hyr' hyk
    have hket_upd : Function.update ketk idx (.var z) =
        fun i : Fin n => if i.val < k + 1 then .var (M + i.val) else ket i := by
      funext i
      by_cases hi : i = idx
      · subst hi; simp [idx, z]
      · rw [Function.update_of_ne hi]
        have hne : i.val ≠ k := fun h => hi (Fin.ext h)
        dsimp only [ketk]
        by_cases hlt : i.val < k
        · have hlt' : i.val < k + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬(i.val < k + 1) := by omega
          simp [hlt, hlt']
    rw [hket_upd] at hstep
    let r'' : RExpr R :=
      .mul (.pow (.const (-1)) (.mul (.var y) (.xor (.var z) (ketk idx))))
        (.mul (.const (↑(h2.unit⁻¹) : R)) r')
    have hwrapped : REquiv
        ⟨((List.finRange k).map fun i => M + i.val) ++ ws, r', ketk⟩
        ⟨(((List.finRange k).map fun i => M + i.val) ++ ws) ++ [z, y], r'',
         fun i : Fin n => if i.val < k + 1 then .var (M + i.val) else ket i⟩ := by
      simpa using sumVars_congr (((List.finRange k).map fun i => M + i.val) ++ ws) hstep
    have hperm :
        ((((List.finRange k).map fun i => M + i.val) ++ ws) ++ [z, y]).Perm
        (((List.finRange (k + 1)).map fun i => M + i.val) ++ (y :: ws)) := by
      rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.map_map]
      have hcast :
          ((fun i : Fin (k + 1) => M + i.val) ∘ Fin.castSucc) = fun i : Fin k => M + i.val :=
        rfl
      rw [hcast]
      have hlast : M + (Fin.last k).val = z := rfl
      rw [hlast, List.append_assoc, List.append_assoc]
      apply List.Perm.append_left
      exact List.perm_append_comm (l₁ := ws) (l₂ := [z, y])
    refine ⟨y :: ws, r'', ?_, ?_, trans heq (trans hwrapped (perm_bound hperm _ _))⟩
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · dsimp [y]; omega
      · have := hws w hw; omega
    · intro v hv
      simp only [r'', RExpr.fv_mul, RExpr.fv_pow, RExpr.fv_const, Finset.empty_union,
        BoolExpr.fv_mul, BoolExpr.fv_var, BoolExpr.fv_xor, Finset.mem_union,
        Finset.mem_singleton] at hv
      have hketk_idx : ketk idx = ket idx := by simp [ketk, idx]
      rw [hketk_idx] at hv
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        List.mem_toFinset, List.mem_map, List.mem_finRange, List.mem_cons]
      rcases hv with (rfl | rfl | hki) | hr'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨idx, hki⟩))
      · have hm := hfv hr'
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          List.mem_toFinset, List.mem_map, List.mem_finRange] at hm
        rcases hm with ((h1 | h2') | ⟨j, rfl⟩) | h3
        · exact Or.inl (Or.inl (Or.inl h1))
        · exact Or.inl (Or.inl (Or.inr h2'))
        · exact Or.inl (Or.inr ⟨j.castSucc, rfl⟩)
        · exact Or.inr (Or.inr h3)

/-- Eliminating internal bound variables `ws` not appearing in `ket` using Rule `(S)`
(`main.tex:513`). -/
private theorem elim_internal_vars {R : Type*} [CommRing R] {n : ℕ}
    (ws : List ℕ) (r : RExpr R) (ket : Fin n → BoolExpr)
    (hws : ∀ w ∈ ws, ∀ i, w ∉ (ket i).fv) :
    ∃ r' : RExpr R,
      r'.fv ⊆ r.fv \ ws.toFinset ∧
      REquiv ⟨ws, r, ket⟩ ⟨[], r', ket⟩ := by
  induction ws generalizing r with
  | nil =>
    exact ⟨r, by simp, refl _⟩
  | cons w ws ih =>
    have hws' : ∀ u ∈ ws, ∀ i, u ∉ (ket i).fv :=
      fun u hu => hws u (List.mem_cons_of_mem w hu)
    rcases ih r hws' with ⟨r₁, hr₁, heq₁⟩
    let Ψ₀ : UnbalancedSOP R n := ⟨[], .const 1, ket⟩
    have hwΨ : w ∉ Ψ₀.allVars := by
      rw [UnbalancedSOP.mem_allVars_iff]
      simp only [Ψ₀, RExpr.fv_const, Finset.notMem_empty, List.not_mem_nil, false_or,
        or_false, not_exists]
      exact hws w List.mem_cons_self
    have hS := ruleS w r₁ Ψ₀ hwΨ (by simp [Ψ₀])
    have h1 : REquiv ⟨[w], r₁, ket⟩ ⟨[w], .mul r₁ (.const 1), ket⟩ :=
      amp_congr [w] (RExprEquiv.symm (RExprEquiv.mul_one r₁)) ket
    let r' : RExpr R := .add (r₁.subst w .zero) (r₁.subst w .one)
    have h2 : REquiv ⟨[], .mul r' (.const 1), ket⟩ ⟨[], r', ket⟩ :=
      amp_congr [] (RExprEquiv.mul_one r') ket
    have hcongr : REquiv ⟨w :: ws, r, ket⟩ ⟨[w], r₁, ket⟩ := by
      simpa [UnbalancedSOP.sumVar_mk] using sumVar_congr w heq₁
    refine ⟨r', ?_, trans hcongr (trans h1 (trans hS h2))⟩
    intro v hv
    simp only [r', RExpr.fv_add, Finset.mem_union] at hv
    have hv₁ : v ≠ w ∧ v ∈ r₁.fv := by
      rcases hv with h0 | h1'
      · have := RExpr.fv_subst_subset w .zero r₁ h0
        simpa using this
      · have := RExpr.fv_subst_subset w .one r₁ h1'
        simpa using this
    have hv₂ := hr₁ hv₁.2
    simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_cons, not_or] at hv₂ ⊢
    exact ⟨hv₂.1, hv₁.1, hv₂.2⟩

/-- Alpha-renaming a normal form with variables `fun i => M + i.val` (where `n ≤ M`)
to the canonical variables `0, ..., n - 1`. -/
private theorem rename_normalForm {R : Type*} [CommRing R] {n : ℕ} (M : ℕ) (hM : n ≤ M)
    (coeff : (Fin n → Bool) → R) :
    REquiv (UnbalancedSOP.normalFormWith (fun i : Fin n => M + i.val) coeff)
      (UnbalancedSOP.normalForm coeff) := by
  suffices ∀ (k : ℕ) (hk : k ≤ n),
      REquiv
        (UnbalancedSOP.normalFormWith (fun i : Fin n => M + i.val) coeff)
        (UnbalancedSOP.normalFormWith
          (fun i : Fin n => if i.val < k then i.val else M + i.val) coeff) by
    have h := this n le_rfl
    have heq : (fun i : Fin n => if i.val < n then i.val else M + i.val) = Fin.val := by
      funext i; simp [i.isLt]
    rw [heq] at h
    rwa [UnbalancedSOP.normalForm_eq_normalFormWith]
  intro k
  induction k with
  | zero =>
    intro _
    have heq : (fun i : Fin n => if i.val < 0 then i.val else M + i.val) =
        fun i : Fin n => M + i.val := by
      funext i; simp
    rw [heq]
    exact refl _
  | succ k ih =>
    intro hk
    let prev : Fin n → ℕ := fun i => if i.val < k then i.val else M + i.val
    let next : Fin n → ℕ := fun i => if i.val < k + 1 then i.val else M + i.val
    let idx : Fin n := ⟨k, hk⟩
    have hprev_inj : Function.Injective prev := by
      intro i j hij
      dsimp only [prev] at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext hij
      · omega
      · omega
      · exact Fin.ext (Nat.add_left_cancel hij)
    let rest : List (Fin n) := (List.finRange n).erase idx
    have hperm_idx : (List.finRange n).Perm (idx :: rest) :=
      List.perm_cons_erase (List.mem_finRange idx)
    have hprev_idx : prev idx = M + k := by simp [prev, idx]
    have hnext_idx : next idx = k := by simp [next, idx]
    have hrest_eq : ∀ j ∈ rest, prev j = next j := by
      intro j hj
      have hjne : j ≠ idx := by
        intro heq
        subst heq
        exact (List.nodup_finRange n).not_mem_erase hj
      have hvalne : j.val ≠ k := fun h => hjne (Fin.ext h)
      dsimp only [prev, next]
      by_cases hlt : j.val < k
      · have hlt' : j.val < k + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬(j.val < k + 1) := by omega
        simp [hlt, hlt']
    have hrest_map : rest.map prev = rest.map next := List.map_congr_left hrest_eq
    have hnot_mk : M + k ∉ rest.map prev := by
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨j, hj, hjeq⟩
      have hji : j = idx := hprev_inj (hjeq.trans hprev_idx.symm)
      subst hji
      exact (List.nodup_finRange n).not_mem_erase hj
    have hk_not_prev : ∀ j : Fin n, prev j ≠ k := by
      intro j
      dsimp only [prev]
      split_ifs with hlt <;> omega
    have hk_not_all :
        k ∉ (UnbalancedSOP.mk (rest.map prev) (RExpr.normalForm prev coeff)
          (fun i => .var (prev i))).allVars := by
      rw [UnbalancedSOP.mem_allVars_iff]
      simp only [BoolExpr.fv_var, Finset.mem_singleton, List.mem_map, not_or, not_exists]
      refine ⟨?_, fun j heq => hk_not_prev j heq.symm, fun j hj => hk_not_prev j hj.2⟩
      intro hmem
      have := RExpr.fv_normalForm_subset prev coeff hmem
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at this
      rcases this with ⟨j, hj⟩
      exact hk_not_prev j hj
    have hnf_prev : UnbalancedSOP.normalFormWith prev coeff =
        ⟨(List.finRange n).map prev, RExpr.normalForm prev coeff, fun i => .var (prev i)⟩ := by
      ext <;> simp
    have hnf_next : UnbalancedSOP.normalFormWith next coeff =
        ⟨(List.finRange n).map next, RExpr.normalForm next coeff, fun i => .var (next i)⟩ := by
      ext <;> simp
    have hstep1 : REquiv (UnbalancedSOP.normalFormWith prev coeff)
        ⟨(M + k) :: rest.map prev, RExpr.normalForm prev coeff, fun i => .var (prev i)⟩ := by
      rw [hnf_prev]
      have hp : ((List.finRange n).map prev).Perm ((M + k) :: rest.map prev) := by
        simpa [hprev_idx] using hperm_idx.map prev
      exact perm_bound hp _ _
    have hstep2 := alpha_rename (M + k) k (rest.map prev) (RExpr.normalForm prev coeff)
      (fun i => .var (prev i)) hnot_mk hk_not_all
    have hket_subst : (fun i : Fin n => (BoolExpr.var (prev i)).subst (M + k) (.var k)) =
        fun i : Fin n => .var (next i) := by
      funext i
      by_cases hi : i = idx
      · subst hi; simp [hprev_idx, hnext_idx]
      · have hne : prev i ≠ M + k := fun heq => hi (hprev_inj (heq.trans hprev_idx.symm))
        have hvalne : i.val ≠ k := fun h => hi (Fin.ext h)
        have hpn : prev i = next i := by
          dsimp only [prev, next]
          by_cases hlt : i.val < k
          · have hlt' : i.val < k + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬(i.val < k + 1) := by omega
            simp [hlt, hlt']
        rw [BoolExpr.subst_var_ne hne, hpn]
    have hamp_subst :
        RExprEquiv ((RExpr.normalForm prev coeff).subst (M + k) (.var k))
          (RExpr.normalForm next coeff) := by
      apply RExprEquiv.complete
      intro env
      rw [RExpr.eval_subst, RExpr.eval_normalForm, RExpr.eval_normalForm]
      congr 1
      funext i
      by_cases hi : i = idx
      · subst hi; simp [hprev_idx, hnext_idx]
      · have hne : prev i ≠ M + k := fun heq => hi (hprev_inj (heq.trans hprev_idx.symm))
        have hvalne : i.val ≠ k := fun h => hi (Fin.ext h)
        have hpn : prev i = next i := by
          dsimp only [prev, next]
          by_cases hlt : i.val < k
          · have hlt' : i.val < k + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬(i.val < k + 1) := by omega
            simp [hlt, hlt']
        rw [BoolExpr.eval_var, Function.update_of_ne hne, hpn]
    have hstep3 :
        REquiv ⟨k :: rest.map prev, (RExpr.normalForm prev coeff).subst (M + k) (.var k),
            fun i => (BoolExpr.var (prev i)).subst (M + k) (.var k)⟩
          ⟨k :: rest.map next, RExpr.normalForm next coeff, fun i => .var (next i)⟩ := by
      rw [hrest_map, hket_subst]
      exact amp_congr _ hamp_subst _
    have hstep4 :
        REquiv ⟨k :: rest.map next, RExpr.normalForm next coeff, fun i => .var (next i)⟩
          (UnbalancedSOP.normalFormWith next coeff) := by
      rw [hnf_next]
      have hp : (k :: rest.map next).Perm ((List.finRange n).map next) := by
        simpa [hnext_idx] using (hperm_idx.symm).map next
      exact perm_bound hp _ _
    exact trans (ih (Nat.le_of_succ_le hk)) (trans hstep1 (trans hstep2 (trans hstep3 hstep4)))

/-- Normalization of a closed unbalanced sum-over-paths to its canonical normal form
under `IsUnit (2 : R)` (`main.tex:507-516`). -/
theorem to_normalForm {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) {n : ℕ}
    (Ψ : UnbalancedSOP R n) (hΨ : Ψ.IsClosed) :
    REquiv Ψ (UnbalancedSOP.normalForm Ψ.denote) := by
  let M : ℕ := Ψ.allVars.sup id + 1 + n
  have hM_gt : ∀ v ∈ Ψ.allVars, v < M := by
    intro v hv
    have hle : v ≤ Ψ.allVars.sup id := Finset.le_sup (f := id) hv
    dsimp [M]; omega
  have hMr : ∀ v ∈ Ψ.amp.fv, v < M := fun v hv =>
    hM_gt v (UnbalancedSOP.mem_allVars_iff.mpr (Or.inl hv))
  have hMk : ∀ i v, v ∈ (Ψ.ket i).fv → v < M := fun i v hv =>
    hM_gt v (UnbalancedSOP.mem_allVars_iff.mpr (Or.inr (Or.inl ⟨i, hv⟩)))
  rcases elim_ket_exprs h2 Ψ.amp Ψ.ket M hMr hMk with ⟨ws, r₁, hws, hr₁, heq₁⟩
  let zVars : Fin n → ℕ := fun i => M + i.val
  let zs : List ℕ := (List.finRange n).map zVars
  have hz_inj : Function.Injective zVars := fun i j h => Fin.ext (Nat.add_left_cancel h)
  have hwrap₁ : REquiv Ψ ⟨Ψ.boundVars ++ (zs ++ ws), r₁, fun i => .var (zVars i)⟩ := by
    simpa [zs, zVars] using sumVars_congr Ψ.boundVars heq₁
  have hperm : (Ψ.boundVars ++ (zs ++ ws)).Perm (zs ++ (Ψ.boundVars ++ ws)) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right ws List.perm_append_comm
  have hstep₂ : REquiv ⟨Ψ.boundVars ++ (zs ++ ws), r₁, fun i => .var (zVars i)⟩
      ⟨zs ++ (Ψ.boundVars ++ ws), r₁, fun i => .var (zVars i)⟩ :=
    perm_bound hperm _ _
  have hdisj_int : ∀ w ∈ Ψ.boundVars ++ ws, ∀ i : Fin n, w ∉ (BoolExpr.var (zVars i)).fv := by
    intro w hw i hmem
    simp only [BoolExpr.fv_var, Finset.mem_singleton] at hmem
    subst hmem
    rw [List.mem_append] at hw
    rcases hw with hb | hws_mem
    · have := hM_gt (zVars i) (UnbalancedSOP.mem_allVars_iff.mpr (Or.inr (Or.inr hb)))
      dsimp [zVars] at this; omega
    · have := hws (zVars i) hws_mem
      dsimp [zVars] at this; omega
  rcases elim_internal_vars (Ψ.boundVars ++ ws) r₁ (fun i => .var (zVars i)) hdisj_int with
    ⟨r₂, hr₂, heq₂⟩
  have hstep₃ : REquiv ⟨zs ++ (Ψ.boundVars ++ ws), r₁, fun i => .var (zVars i)⟩
      ⟨zs, r₂, fun i => .var (zVars i)⟩ := by
    simpa using sumVars_congr zs heq₂
  have hr₂_fv : r₂.fv ⊆ Finset.univ.image zVars := by
    intro v hv
    have hmem := hr₂ hv
    simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_append, not_or] at hmem
    have hmem₁ := hr₁ hmem.1
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_map, List.mem_finRange] at hmem₁
    rcases hmem₁ with ((hamp | ⟨i, hket⟩) | ⟨i, rfl⟩) | hws_mem
    · exact (hmem.2.1 (UnbalancedSOP.isClosed_iff.mp hΨ v (Or.inl hamp))).elim
    · exact (hmem.2.1 (UnbalancedSOP.isClosed_iff.mp hΨ v (Or.inr ⟨i, hket⟩))).elim
    · exact Finset.mem_image_of_mem zVars (Finset.mem_univ i)
    · exact (hmem.2.2 hws_mem).elim
  rcases RExprEquiv.rexpr_normalization zVars hz_inj r₂ hr₂_fv with ⟨coeff, hcoeff⟩
  have hnf_z : UnbalancedSOP.normalFormWith zVars coeff =
      ⟨zs, RExpr.normalForm zVars coeff, fun i => .var (zVars i)⟩ := by
    ext <;> simp [zs]
  have hstep₄ : REquiv ⟨zs, r₂, fun i => .var (zVars i)⟩
      (UnbalancedSOP.normalFormWith zVars coeff) := by
    rw [hnf_z]
    exact amp_congr zs hcoeff _
  have hstep₅ : REquiv (UnbalancedSOP.normalFormWith zVars coeff)
      (UnbalancedSOP.normalForm coeff) :=
    rename_normalForm M (by dsimp [M]; omega) coeff
  have hfull : REquiv Ψ (UnbalancedSOP.normalForm coeff) :=
    trans hwrap₁ (trans hstep₂ (trans hstep₃ (trans hstep₄ hstep₅)))
  have hden : Ψ.denote = coeff := by
    have := hfull.sound_denote
    rwa [UnbalancedSOP.denote_normalForm] at this
  rwa [← hden] at hfull

end REquiv

/-- **Theorem 3.11 (`thm:complete`, `main.tex:504-516`)** (with sharp hypothesis
`IsUnit (2 : R)`): over any commutative ring `R` in which `2` is invertible,
`REquiv` is complete for closed unbalanced sums. -/
theorem unbalanced_complete {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) {n : ℕ}
    {Ψ Φ : UnbalancedSOP R n} (hΨ : Ψ.IsClosed) (hΦ : Φ.IsClosed)
    (heq : Ψ.denote = Φ.denote) : REquiv Ψ Φ := by
  have h1 := REquiv.to_normalForm h2 Ψ hΨ
  have h2' := REquiv.to_normalForm h2 Φ hΦ
  rw [heq] at h1
  exact REquiv.trans h1 (REquiv.symm h2')

/-! ### Sharpness counterexample when `2` is not a unit in `R` (`## Formalization Notes`) -/

private def totalAmpAux {R : Type*} [CommRing R] : List ℕ → RExpr R → (ℕ → Bool) → R
  | [], amp, env => amp.eval env
  | y :: ys, amp, env =>
      totalAmpAux ys amp (Function.update env y false) +
      totalAmpAux ys amp (Function.update env y true)

private theorem totalAmpAux_congr {R : Type*} [CommRing R] (ys : List ℕ) (amp : RExpr R)
    {env₁ env₂ : ℕ → Bool} (h : ∀ v ∈ amp.fv \ ys.toFinset, env₁ v = env₂ v) :
    totalAmpAux ys amp env₁ = totalAmpAux ys amp env₂ := by
  induction ys generalizing env₁ env₂ with
  | nil =>
    exact RExpr.eval_congr fun v hv => h v (by simp [hv])
  | cons y ys ih =>
    simp only [totalAmpAux]
    have hupd (c : Bool) : ∀ v ∈ amp.fv \ ys.toFinset,
        Function.update env₁ y c v = Function.update env₂ y c v := by
      intro v hv
      by_cases hvy : v = y
      · subst hvy; simp
      · simp only [Function.update_of_ne hvy]
        apply h
        simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_cons, not_or] at hv ⊢
        exact ⟨hv.1, hvy, hv.2⟩
    rw [ih (hupd false), ih (hupd true)]

private theorem totalAmpAux_amp_congr {R : Type*} [CommRing R] (ys : List ℕ)
    {r₁ r₂ : RExpr R} (h : ∀ env, r₁.eval env = r₂.eval env) (env : ℕ → Bool) :
    totalAmpAux ys r₁ env = totalAmpAux ys r₂ env := by
  induction ys generalizing env with
  | nil => exact h env
  | cons y ys ih => simp only [totalAmpAux, ih]

private theorem totalAmpAux_mul_left {R : Type*} [CommRing R] (ys : List ℕ) (s amp : RExpr R)
    (hs : Disjoint s.fv ys.toFinset) (env : ℕ → Bool) :
    totalAmpAux ys (.mul s amp) env = s.eval env * totalAmpAux ys amp env := by
  induction ys generalizing env with
  | nil => simp [totalAmpAux]
  | cons y ys ih =>
    have hy : y ∉ s.fv := fun hmem => Finset.disjoint_left.mp hs hmem (by simp)
    have hys : Disjoint s.fv ys.toFinset :=
      hs.mono_right fun v hv => by
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hv ⊢
        exact Or.inr hv
    simp only [totalAmpAux, ih hys, RExpr.eval_update_of_notMem hy, ← mul_add]

private theorem totalAmpAux_subst {R : Type*} [CommRing R] (ys : List ℕ) (amp : RExpr R)
    (x : ℕ) (g : BoolExpr) (hx : x ∉ ys) (hg : Disjoint g.fv ys.toFinset) (env : ℕ → Bool) :
    totalAmpAux ys (amp.subst x g) env =
      totalAmpAux ys amp (Function.update env x (g.eval env)) := by
  induction ys generalizing env with
  | nil => exact RExpr.eval_subst env x g amp
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at hx
    have hy : y ∉ g.fv := fun hmem => Finset.disjoint_left.mp hg hmem (by simp)
    have hys : Disjoint g.fv ys.toFinset :=
      hg.mono_right fun v hv => by
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hv ⊢
        exact Or.inr hv
    simp only [totalAmpAux, ih hx.2 hys, BoolExpr.eval_update_of_notMem hy]
    rw [Function.update_comm (Ne.symm hx.1), Function.update_comm (Ne.symm hx.1)]

private theorem totalAmpAux_swap {R : Type*} [CommRing R] (x y : ℕ) (ys : List ℕ)
    (amp : RExpr R) (env : ℕ → Bool) :
    totalAmpAux (x :: y :: ys) amp env = totalAmpAux (y :: x :: ys) amp env := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · simp only [totalAmpAux]
    rw [Function.update_comm hxy false false env, Function.update_comm hxy false true env,
      Function.update_comm hxy true false env, Function.update_comm hxy true true env]
    ring

private noncomputable def modTwoInvariant {R : Type*} [CommRing R] {n : ℕ}
    (Ψ : UnbalancedSOP R n) (env : ℕ → Bool) : R ⧸ Ideal.span {(2 : R)} :=
  @ite _ (∀ (e : ℕ → Bool) (i : Fin n), (Ψ.ket i).eval e = false) (Classical.propDecidable _)
    (Ideal.Quotient.mk (Ideal.span {(2 : R)}) (totalAmpAux Ψ.boundVars Ψ.amp env)) 0

private theorem modTwoInvariant_eq_of_REquiv {R : Type*} [CommRing R] {n : ℕ}
    {Ψ Φ : UnbalancedSOP R n} (h : REquiv Ψ Φ) :
    modTwoInvariant Ψ = modTwoInvariant Φ := by
  classical
  let I : Ideal R := Ideal.span {(2 : R)}
  have h2zero : Ideal.Quotient.mk I (2 : R) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | amp_congr ys hr ket =>
    funext env
    simp only [modTwoInvariant]
    split_ifs
    · exact congrArg (Ideal.Quotient.mk I) (totalAmpAux_amp_congr ys (fun e => hr.sound e) env)
    · rfl
  | @ket_congr ys r ket₁ ket₂ hket =>
    have hcond : (∀ e i, (ket₁ i).eval e = false) ↔ (∀ e i, (ket₂ i).eval e = false) :=
      ⟨fun h e i => (hket i).sound e ▸ h e i,
       fun h e i => ((hket i).sound e).symm ▸ h e i⟩
    funext env
    simp only [modTwoInvariant, hcond]
  | sumVar_congr y _ ih =>
    funext env
    have hsum (X : UnbalancedSOP R n) :
        modTwoInvariant (X.sumVar y) env =
          modTwoInvariant X (Function.update env y false) +
          modTwoInvariant X (Function.update env y true) := by
      simp only [modTwoInvariant, UnbalancedSOP.boundVars_sumVar, UnbalancedSOP.amp_sumVar,
        UnbalancedSOP.ket_sumVar, totalAmpAux]
      split_ifs
      · exact map_add (Ideal.Quotient.mk I) _ _
      · simp
    rw [hsum, hsum, ih]
  | mulAmp_congr s hΨ hΦ _ ih =>
    funext env
    have hmul (X : UnbalancedSOP R n) (hX : Disjoint s.fv X.boundVars.toFinset) :
        modTwoInvariant (X.mulAmp s) env =
          Ideal.Quotient.mk I (s.eval env) * modTwoInvariant X env := by
      simp only [modTwoInvariant, UnbalancedSOP.boundVars_mulAmp, UnbalancedSOP.amp_mulAmp,
        UnbalancedSOP.ket_mulAmp]
      split_ifs
      · rw [totalAmpAux_mul_left _ _ _ hX, map_mul]
      · simp
    rw [hmul _ hΨ, hmul _ hΦ, ih]
  | swap_bound x y ys r ket =>
    funext env
    simp only [modTwoInvariant]
    split_ifs
    · exact congrArg (Ideal.Quotient.mk I) (totalAmpAux_swap x y ys r env)
    · rfl
  | alpha_rename x y ys r ket hx hy =>
    have hyk : ∀ i, y ∉ (ket i).fv := fun i hmem =>
      hy (UnbalancedSOP.mem_allVars_iff.mpr (Or.inr (Or.inl ⟨i, hmem⟩)))
    have hyr : y ∉ r.fv := fun hmem =>
      hy (UnbalancedSOP.mem_allVars_iff.mpr (Or.inl hmem))
    have hyb : y ∉ ys := fun hmem =>
      hy (UnbalancedSOP.mem_allVars_iff.mpr (Or.inr (Or.inr hmem)))
    have hcond : (∀ e i, (ket i).eval e = false) ↔
        (∀ e i, ((ket i).subst x (.var y)).eval e = false) := by
      constructor
      · intro h e i
        rw [BoolExpr.eval_subst]
        exact h _ i
      · intro h e i
        have h' := h (Function.update e y (e x)) i
        rw [BoolExpr.eval_subst, BoolExpr.eval_var, Function.update_self] at h'
        have heq := BoolExpr.eval_congr (f := ket i)
          (env₁ := Function.update (Function.update e y (e x)) x (e x)) (env₂ := e)
          fun v hv => by
            by_cases hvx : v = x
            · subst hvx; simp
            · have hvy : v ≠ y := fun heq => hyk i (heq ▸ hv)
              simp [Function.update_of_ne hvx, Function.update_of_ne hvy]
        exact heq.symm.trans h'
    funext env
    simp only [modTwoInvariant, hcond]
    split_ifs
    · congr 1
      simp only [totalAmpAux]
      have hdisj : Disjoint (BoolExpr.var y).fv ys.toFinset := by simp [hyb]
      have hstep (c : Bool) :
          totalAmpAux ys (r.subst x (.var y)) (Function.update env y c) =
          totalAmpAux ys r (Function.update env x c) := by
        rw [totalAmpAux_subst ys r x (.var y) hx hdisj]
        simp only [BoolExpr.eval_var, Function.update_self]
        apply totalAmpAux_congr
        intro v hv
        simp only [Finset.mem_sdiff, List.mem_toFinset] at hv
        by_cases hvx : v = x
        · subst hvx; simp
        · have hvy : v ≠ y := fun heq => hyr (heq ▸ hv.1)
          simp [Function.update_of_ne hvx, Function.update_of_ne hvy]
      rw [hstep false, hstep true]
    · rfl
  | ruleH x y f Ψ hxy hfx hfy hyΨ hxΨ hfΨ =>
    funext env
    have hdisj : Disjoint (RExpr.pow (.const (-1 : R))
        (.mul (.var y) (.xor (.var x) f))).fv Ψ.boundVars.toFinset := by
      rw [Finset.disjoint_left]
      intro v hv hvb
      simp only [RExpr.fv_pow, RExpr.fv_const, Finset.empty_union, BoolExpr.fv_mul,
        BoolExpr.fv_var, BoolExpr.fv_xor, Finset.mem_union, Finset.mem_singleton] at hv
      rw [List.mem_toFinset] at hvb
      rcases hv with rfl | rfl | hvf
      · exact hyΨ (UnbalancedSOP.mem_allVars_iff.mpr (Or.inr (Or.inr hvb)))
      · exact hxΨ hvb
      · exact Finset.disjoint_left.mp hfΨ hvf (by simpa using hvb)
    have hyr : y ∉ Ψ.amp.fv := fun hmem =>
      hyΨ (UnbalancedSOP.mem_allVars_iff.mpr (Or.inl hmem))
    have hlhs_zero : Ideal.Quotient.mk (Ideal.span {(2 : R)}) (totalAmpAux (x :: y :: Ψ.boundVars)
        (.mul (.pow (.const (-1)) (.mul (.var y) (.xor (.var x) f))) Ψ.amp) env) = 0 := by
      simp only [totalAmpAux]
      rw [totalAmpAux_mul_left _ _ _ hdisj, totalAmpAux_mul_left _ _ _ hdisj,
        totalAmpAux_mul_left _ _ _ hdisj, totalAmpAux_mul_left _ _ _ hdisj]
      have hdrop (cx cy : Bool) :
          totalAmpAux Ψ.boundVars Ψ.amp (Function.update (Function.update env x cx) y cy) =
          totalAmpAux Ψ.boundVars Ψ.amp (Function.update env x cx) := by
        apply totalAmpAux_congr
        intro v hv
        simp only [Finset.mem_sdiff] at hv
        have hvy : v ≠ y := fun heq => hyr (heq ▸ hv.1)
        simp [Function.update_of_ne hvy]
      rw [hdrop false false, hdrop false true, hdrop true false, hdrop true true]
      simp only [RExpr.eval_pow, RExpr.eval_const, BoolExpr.eval_mul, BoolExpr.eval_var,
        BoolExpr.eval_xor, Function.update_self, Function.update_of_ne hxy,
        BoolExpr.eval_update_of_notMem hfy, BoolExpr.eval_update_of_notMem hfx]
      cases hf : f.eval env
      · have hval :
            1 * totalAmpAux Ψ.boundVars Ψ.amp (Function.update env x false) +
              1 * totalAmpAux Ψ.boundVars Ψ.amp (Function.update env x false) +
            (1 * totalAmpAux Ψ.boundVars Ψ.amp (Function.update env x true) +
              (-1) * totalAmpAux Ψ.boundVars Ψ.amp (Function.update env x true)) =
            2 * totalAmpAux Ψ.boundVars Ψ.amp (Function.update env x false) := by ring
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.xor_false]
        rw [hval, map_mul, h2zero, zero_mul]
      · have hval :
            1 * totalAmpAux Ψ.boundVars Ψ.amp (Function.update env x false) +
              (-1) * totalAmpAux Ψ.boundVars Ψ.amp (Function.update env x false) +
            (1 * totalAmpAux Ψ.boundVars Ψ.amp (Function.update env x true) +
              1 * totalAmpAux Ψ.boundVars Ψ.amp (Function.update env x true)) =
            2 * totalAmpAux Ψ.boundVars Ψ.amp (Function.update env x true) := by ring
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
          Bool.false_xor, Bool.xor_self]
        rw [hval, map_mul, h2zero, zero_mul]
    have hrhs_zero : Ideal.Quotient.mk (Ideal.span {(2 : R)}) (totalAmpAux Ψ.boundVars
        (.mul (.const 2) (Ψ.amp.subst x f)) env) = 0 := by
      rw [totalAmpAux_mul_left _ _ _ (by simp), RExpr.eval_const, map_mul, h2zero, zero_mul]
    simp only [modTwoInvariant]
    split_ifs
    · rw [hlhs_zero, hrhs_zero]
    · exact hlhs_zero
    · exact hrhs_zero.symm
    · rfl
  | ruleS y r Ψ hyΨ hrΨ =>
    funext env
    simp only [modTwoInvariant]
    split_ifs
    · congr 1
      have hsub_disj : Disjoint (RExpr.add (r.subst y .zero) (r.subst y .one)).fv
          Ψ.boundVars.toFinset := by
        rw [Finset.disjoint_left]
        intro v hv hvb
        simp only [RExpr.fv_add, Finset.mem_union] at hv
        have hv' : v ∈ r.fv := by
          rcases hv with h0 | h1
          · have := RExpr.fv_subst_subset y .zero r h0
            simp only [BoolExpr.fv_zero, Finset.union_empty, Finset.mem_erase] at this
            exact this.2
          · have := RExpr.fv_subst_subset y .one r h1
            simp only [BoolExpr.fv_one, Finset.union_empty, Finset.mem_erase] at this
            exact this.2
        exact Finset.disjoint_left.mp hrΨ hv' hvb
      have hyr : y ∉ Ψ.amp.fv := fun hmem =>
        hyΨ (UnbalancedSOP.mem_allVars_iff.mpr (Or.inl hmem))
      simp only [totalAmpAux]
      rw [totalAmpAux_mul_left _ _ _ hrΨ, totalAmpAux_mul_left _ _ _ hrΨ,
        totalAmpAux_mul_left _ _ _ hsub_disj]
      have hdrop (c : Bool) :
          totalAmpAux Ψ.boundVars Ψ.amp (Function.update env y c) =
          totalAmpAux Ψ.boundVars Ψ.amp env := by
        apply totalAmpAux_congr
        intro v hv
        simp only [Finset.mem_sdiff] at hv
        have hvy : v ≠ y := fun heq => hyr (heq ▸ hv.1)
        simp [Function.update_of_ne hvy]
      rw [hdrop false, hdrop true]
      simp only [RExpr.eval_add, RExpr.eval_subst, BoolExpr.eval_zero, BoolExpr.eval_one]
      ring
    · rfl

/-- Counterexample to the unrestricted commutative-ring statement of Theorem 3.11
(`thm:complete`, `main.tex:504-506`): for every commutative ring `R` in which `2` is
not a unit and every `n ≥ 1`, the closed unbalanced sums `1 |0 ⋯ 0⟩` and its normal
form denote the same vector in `R^{2^n}`, yet are not `REquiv`-equivalent. -/
theorem unbalanced_incomplete_of_not_isUnit_two {R : Type*} [CommRing R]
    (h2 : ¬ IsUnit (2 : R)) {n : ℕ} (hn : 1 ≤ n) :
    ∃ Ψ Φ : UnbalancedSOP R n,
      Ψ.IsClosed ∧ Φ.IsClosed ∧ Ψ.denote = Φ.denote ∧ ¬ REquiv Ψ Φ := by
  let v : (Fin n → Bool) → R := fun b => if (fun _ => false) = b then 1 else 0
  let Ψ : UnbalancedSOP R n := ⟨[], .const 1, fun _ => .zero⟩
  let Φ : UnbalancedSOP R n := UnbalancedSOP.normalForm v
  have hΨc : Ψ.IsClosed := by
    rw [UnbalancedSOP.isClosed_iff]
    intro x hx
    simp [Ψ] at hx
  have hΦc : Φ.IsClosed := UnbalancedSOP.isClosed_normalForm v
  have hden : Ψ.denote = Φ.denote := by
    rw [UnbalancedSOP.denote_normalForm]
    funext b
    simp [Ψ, v]
  refine ⟨Ψ, Φ, hΨc, hΦc, hden, fun heq => ?_⟩
  have hinv := congrFun (modTwoInvariant_eq_of_REquiv heq) (fun _ => false)
  have hΨ_inv : modTwoInvariant Ψ (fun _ => false) =
      Ideal.Quotient.mk (Ideal.span {(2 : R)}) (1 : R) := by
    simp [modTwoInvariant, Ψ, totalAmpAux]
  have hΦ_inv : modTwoInvariant Φ (fun _ => false) = 0 := by
    have hnot : ¬ (∀ (e : ℕ → Bool) (i : Fin n), (Φ.ket i).eval e = false) := by
      intro hall
      have := hall (fun _ => true) ⟨0, hn⟩
      simp [Φ] at this
    simp [modTwoInvariant, hnot]
  rw [hΨ_inv, hΦ_inv] at hinv
  have hmem : (1 : R) ∈ Ideal.span {(2 : R)} := Ideal.Quotient.eq_zero_iff_mem.mp hinv
  have htop : Ideal.span {(2 : R)} = ⊤ := (Ideal.eq_top_iff_one _).mpr hmem
  exact h2 (Ideal.span_singleton_eq_top.mp htop)

/-- Concrete counterexample over `ℤ` (`2` is not a unit in `ℤ`). -/
theorem unbalanced_incomplete_int :
    ∃ Ψ Φ : UnbalancedSOP ℤ 1,
      Ψ.IsClosed ∧ Φ.IsClosed ∧ Ψ.denote = Φ.denote ∧ ¬ REquiv Ψ Φ :=
  unbalanced_incomplete_of_not_isUnit_two
    (fun h => by have := Int.isUnit_iff.mp h; omega) le_rfl

/-- Concrete counterexample over `ZMod 2` (`2 = 0` in `ZMod 2`). -/
theorem unbalanced_incomplete_zmod2 :
    ∃ Ψ Φ : UnbalancedSOP (ZMod 2) 1,
      Ψ.IsClosed ∧ Φ.IsClosed ∧ Ψ.denote = Φ.denote ∧ ¬ REquiv Ψ Φ :=
  unbalanced_incomplete_of_not_isUnit_two (by decide) le_rfl

/-- Exact characterization of Theorem 3.11 for `n ≥ 1`: `REquiv` is complete for
closed unbalanced sums over `R` if and only if `2` is a unit in `R`. -/
theorem unbalanced_complete_iff_isUnit_two {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (∀ Ψ Φ : UnbalancedSOP R n,
      Ψ.IsClosed → Φ.IsClosed → Ψ.denote = Φ.denote → REquiv Ψ Φ) ↔ IsUnit (2 : R) := by
  constructor
  · intro hcomp
    by_contra hnot
    rcases unbalanced_incomplete_of_not_isUnit_two hnot hn with ⟨Ψ, Φ, hΨ, hΦ, hden, hne⟩
    exact hne (hcomp Ψ Φ hΨ hΦ hden)
  · intro h2 Ψ Φ hΨ hΦ hden
    exact unbalanced_complete h2 hΨ hΦ hden

end Papers.arxiv_2306_16369

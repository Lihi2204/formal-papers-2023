module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Muñoz, Cristian Riveros, Stijn
   Vansummeren, "Enumeration and updates for conjunctive linear algebra queries through
   expressibility", arXiv:2310.04118, https://arxiv.org/abs/2310.04118, DOI:
   https://doi.org/10.46298/lmcs-22(1:1)2025. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04118.PrenexEq
public import Papers.arxiv_2310_04118.SumToFOQuery
public import Papers.arxiv_2310_04118.FOToSum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Perm.Basic

/-!
# Equality Elimination for Conjunctive `FO⁺_=`, DNF Repair, and Enumeration-Suited Translations

This module formalizes:
- **Conjunctive equality elimination (`prop_fo_eq_equiv_conj`)**: every safe, well-grounded
  conjunctive `FO⁺_=` query is semantically equivalent (over every `CommSemiring K`) to an
  equality-free `CQ`, preserving vocabulary, arity bounds, well-typedness, relation occurrences,
  and guarded-dimension witnesses (`HasRelOrLeOne`).
- **Unconditional `conj-MATLANG → CQ` (`cor_langsum_to_cq`, `cor:langsum-to-cq`)**: every
  `conj-MATLANG` query is simulated by a well-typed binary `CQ` preserving matrix/relation
  occurrences (hence `NoRepeatMat → IsSelfJoinFree`).
- **Sharp positive repair of `prop:langsum-to-fo` (`prop_langsum_to_union_fo`)**: every
  `sum-MATLANG` query is simulated by a finite sum (UCQ) of well-typed binary `CQ`s via DNF
  expansion followed by conjunctive equality elimination.
- **Enumeration-suited encodings (`SchemaEncoding.IsEnumerationSuited`, `def:enumeration-suited`)**,
  **`prop_langsum_to_fo_fixDim`** (`prop:langsum-to-fo-fixDim`), and
  **`prop_conj_matlang_noRepeat_to_cq`** (`prop:conj-matlang-with-x-to-cq-lowerbound`).
-/

namespace Papers.arxiv_2310_04118

public section

section ElimEqs

variable {M S R C : Type*} {arity : R → ℕ}
variable [DecidableEq M] [DecidableEq S] [DecidableEq R] [DecidableEq C]
variable {Sch : MatSchema M S} {Voc : Vocab arity C}

/-- Invariant state for eliminating equalities from a prenex conjunctive query with head tuple
`headVars : Fin k → Var`. -/
private structure ElimState (enc : SchemaEncoding Sch Voc) {k : ℕ} (τ : Var → SizeSym S) where
  headVars : Fin k → Var
  bound : List Var
  atoms : List (CQAtom arity C)
  eqs : List (Var × Var)
  nodup : bound.Nodup
  disjHB : Disjoint (Finset.univ.image headVars) bound.toFinset
  fv : Finset.univ.image headVars = (atomsVars atoms ∪ eqsVars eqs) \ bound.toFinset
  boundSub : bound.toFinset ⊆ atomsVars atoms ∪ eqsVars eqs
  atomsNe : atoms ≠ []
  grounded : ∀ w ∈ atomsVars atoms ∪ eqsVars eqs, Grounded atoms eqs w
  overVoc : ∀ a ∈ atoms, a.OverVoc Voc
  binary : ∀ a ∈ atoms, a.IsBinary
  wtAtoms : ∀ a ∈ atoms, WellTypedAtom enc a τ
  wtEqs : ∀ q ∈ eqs, τ q.1 = τ q.2

/-- Result of eliminating all equalities from an `ElimState`. -/
private structure ElimResult (enc : SchemaEncoding Sch Voc) {k : ℕ} (τ : Var → SizeSym S)
    (st : ElimState enc (k := k) τ) where
  headVars' : Fin k → Var
  bound' : List Var
  atoms' : List (CQAtom arity C)
  nodup' : bound'.Nodup
  disjHB' : Disjoint (Finset.univ.image headVars') bound'.toFinset
  fv' : Finset.univ.image headVars' = atomsVars atoms' \ bound'.toFinset
  boundSub' : bound'.toFinset ⊆ atomsVars atoms'
  atomsNe' : atoms' ≠ []
  overVoc' : ∀ a ∈ atoms', a.OverVoc Voc
  binary' : ∀ a ∈ atoms', a.IsBinary
  relSyms' : atomsRelSymbols atoms' = atomsRelSymbols st.atoms
  wtAtoms' : ∀ a ∈ atoms', WellTypedAtom enc a τ
  headTypeEq : ∀ i : Fin k, τ (headVars' i) = τ (st.headVars i)
  fixPres : (∀ i : Fin k, HasRelOrLeOneIn st.atoms st.eqs (st.headVars i)) →
    ∀ i : Fin k,
      (∃ a ∈ atoms', a.isRel = true ∧ headVars' i ∈ a.vars) ∨ CQAtom.le (headVars' i) .one ∈ atoms'
  evalEq : ∀ (K : Type) [CommSemiring K] (db : Database K Voc) (d : Fin k → ℕ+),
    (if TupleMatchesVars d headVars' then
      evalPrenex db bound' atoms' [] (valuationOfTuple headVars' d) else 0) =
    (if TupleMatchesVars d st.headVars then
      evalPrenex db st.bound st.atoms st.eqs (valuationOfTuple st.headVars d) else 0)

private theorem elim_bound_step {K : Type*} [CommSemiring K]
    (db : Database K Voc) {u v : Var} (huv : u ≠ v) (bound' : List Var)
    (hu_not : u ∉ bound') (as : List (CQAtom arity C)) (rest : List (Var × Var))
    (hgu : Grounded as ((u, v) :: rest) u) (ν : Var → ℕ+) :
    evalPrenex db (bound' ++ [u]) as ((u, v) :: rest) ν =
      evalPrenex db bound' (as.map (CQAtom.substVar u v)) (rest.map (substEqPair u v)) ν := by
  induction bound' generalizing ν with
  | nil =>
    simp only [List.nil_append, evalPrenex_nil, evalPrenex_cons, evalAtoms_subst, evalEqs_subst]
    by_cases hle : ν v ≤ db.maxVal
    · have hlt : (ν v).val - 1 < db.maxVal := by
        have hpos := (ν v).pos; have hle' : ((ν v) : ℕ) ≤ db.maxVal := hle; omega
      let d₀ : Fin db.maxVal := ⟨(ν v).val - 1, hlt⟩
      have hd₀_val : succPNat d₀.val = ν v := by
        apply PNat.eq; change (ν v).val - 1 + 1 = (ν v).val; have := (ν v).pos; omega
      rw [Finset.sum_eq_single d₀]
      · have hupd : Function.update ν u (succPNat d₀.val) = ν ∘ substVarFn u v := by
          funext w; simp only [Function.comp_apply, substVarFn_eq]
          by_cases hwu : w = u
          · subst hwu; simp [hd₀_val]
          · simp [hwu]
        rw [hupd]
        congr 1
        simp only [evalEqs_eq]
        have hiff : (∀ p ∈ (u, v) :: rest, (ν ∘ substVarFn u v) p.1 = (ν ∘ substVarFn u v) p.2) ↔
            (∀ p ∈ rest, (ν ∘ substVarFn u v) p.1 = (ν ∘ substVarFn u v) p.2) := by
          simp only [List.mem_cons, forall_eq_or_imp, Function.comp_apply, substVarFn_eq,
            ↓reduceIte, huv.symm, true_and]
        simp only [hiff]
      · intro d _ hne
        have hne_val : succPNat d.val ≠ ν v := by
          intro heq; apply hne; apply Fin.ext
          have h1 : d.val + 1 = (ν v).val := congrArg PNat.val heq
          change d.val = (ν v).val - 1; omega
        have hnot : ¬ ∀ p ∈ (u, v) :: rest,
            Function.update ν u (succPNat d.val) p.1 =
              Function.update ν u (succPNat d.val) p.2 := by
          intro h
          have := h (u, v) (List.mem_cons_self ..)
          simp only [Function.update_self, Function.update_of_ne huv.symm] at this
          exact hne_val this
        simp only [evalEqs_eq, hnot, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ d₀) h
    · push Not at hle
      have hlhs : ∑ d : Fin db.maxVal,
          evalAtoms db as (Function.update ν u (succPNat d.val)) *
            evalEqs (K := K) ((u, v) :: rest) (Function.update ν u (succPNat d.val)) = 0 := by
        refine Finset.sum_eq_zero fun d _ => ?_
        have hne_val : succPNat d.val ≠ ν v := by
          intro heq
          have hle1 : ((succPNat d.val) : ℕ) ≤ db.maxVal := d.isLt
          have hgt1 : (db.maxVal : ℕ) < (ν v : ℕ) := hle
          rw [heq] at hle1; omega
        have hnot : ¬ ∀ p ∈ (u, v) :: rest,
            Function.update ν u (succPNat d.val) p.1 =
              Function.update ν u (succPNat d.val) p.2 := by
          intro h
          have := h (u, v) (List.mem_cons_self ..)
          simp only [Function.update_self, Function.update_of_ne huv.symm] at this
          exact hne_val this
        simp only [evalEqs_eq, hnot, ↓reduceIte, mul_zero]
      have hrhs : evalAtoms db (as.map (CQAtom.substVar u v)) ν *
          evalEqs (K := K) (rest.map (substEqPair u v)) ν = 0 := by
        have hgv : Grounded (as.map (CQAtom.substVar u v)) (rest.map (substEqPair u v)) v := by
          simpa [substVarFn_eq] using grounded_subst hgu
        exact evalPrenex_base_eq_zero_of_grounded db hgv hle
      rw [hlhs, ← evalAtoms_subst, ← evalEqs_subst, hrhs]
  | cons y ys ih =>
    simp only [List.cons_append, evalPrenex_cons]
    exact Finset.sum_congr rfl fun d _ =>
      ih (fun h => hu_not (List.mem_cons_of_mem _ h)) _

private theorem elim_free_step {K : Type*} [CommSemiring K] {k : ℕ}
    (db : Database K Voc) {u v : Var} (_huv : u ≠ v)
    (headVars : Fin k → Var) (bound : List Var) (as : List (CQAtom arity C))
    (rest : List (Var × Var))
    (hu_in : u ∈ Finset.univ.image headVars) (hv_in : v ∈ Finset.univ.image headVars)
    (hu_not : u ∉ bound) (hv_not : v ∉ bound)
    (hfv : (atomsVars as ∪ eqsVars ((u, v) :: rest)) \ bound.toFinset ⊆
      Finset.univ.image headVars)
    (d : Fin k → ℕ+) :
    (if TupleMatchesVars d (substVarFn u v ∘ headVars) then
      evalPrenex db bound (as.map (CQAtom.substVar u v)) (rest.map (substEqPair u v))
        (valuationOfTuple (substVarFn u v ∘ headVars) d) else 0) =
    (if TupleMatchesVars d headVars then
      evalPrenex db bound as ((u, v) :: rest) (valuationOfTuple headVars d) else 0) := by
  rcases Finset.mem_image.mp hu_in with ⟨i₀, _, hi₀⟩
  rcases Finset.mem_image.mp hv_in with ⟨j₀, _, hj₀⟩
  have htm_iff : TupleMatchesVars d (substVarFn u v ∘ headVars) ↔
      TupleMatchesVars d headVars ∧
        valuationOfTuple headVars d u = valuationOfTuple headVars d v := by
    constructor
    · intro hm'
      have hm : TupleMatchesVars d headVars := fun i j hij =>
        hm' i j (by simp [Function.comp_apply, hij])
      refine ⟨hm, ?_⟩
      rw [← hi₀, ← hj₀, valuationOfTuple_apply hm i₀, valuationOfTuple_apply hm j₀]
      exact hm' i₀ j₀ (by simp [Function.comp_apply, hi₀, hj₀, substVarFn_eq])
    · rintro ⟨hm, huv_val⟩ i j hij
      simp only [Function.comp_apply, substVarFn_eq] at hij
      split_ifs at hij with hi hj hj
      · rw [← valuationOfTuple_apply hm i, ← valuationOfTuple_apply hm j, hi, hj]
      · rw [← valuationOfTuple_apply hm i, ← valuationOfTuple_apply hm j, hi, ← hij, huv_val]
      · rw [← valuationOfTuple_apply hm i, ← valuationOfTuple_apply hm j, hj, hij, huv_val]
      · exact hm i j hij
  by_cases hm' : TupleMatchesVars d (substVarFn u v ∘ headVars)
  · rcases htm_iff.mp hm' with ⟨hm, huv_val⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hm'), ite_eq_left_of_eq_true _ _ (eq_true hm)]
    suffices hgen : ∀ (b : List Var) (μ₁ μ₂ : Var → ℕ+),
        u ∉ b → v ∉ b → μ₂ u = μ₂ v →
        (∀ w ∈ (atomsVars as ∪ eqsVars ((u, v) :: rest)) \ b.toFinset,
          μ₁ (substVarFn u v w) = μ₂ w) →
        evalPrenex db b (as.map (CQAtom.substVar u v)) (rest.map (substEqPair u v)) μ₁ =
          evalPrenex db b as ((u, v) :: rest) μ₂ by
      refine hgen bound _ _ hu_not hv_not huv_val fun w hw => ?_
      rcases Finset.mem_image.mp (hfv hw) with ⟨i, _, rfl⟩
      rw [valuationOfTuple_apply hm i]
      exact valuationOfTuple_apply hm' i
    intro b
    induction b with
    | nil =>
      intro μ₁ μ₂ _ _ huv_eq hagree
      simp only [evalPrenex_nil, evalAtoms_subst, evalEqs_subst]
      have hcongrA : evalAtoms db as (μ₁ ∘ substVarFn u v) = evalAtoms db as μ₂ :=
        evalAtoms_congr db as (ν₁ := μ₁ ∘ substVarFn u v) fun w hw =>
          hagree w (by simp [hw])
      have hcongrE : evalEqs (K := K) rest (μ₁ ∘ substVarFn u v) =
          evalEqs (K := K) ((u, v) :: rest) μ₂ := by
        simp only [evalEqs_eq]
        have hiff : (∀ p ∈ rest, (μ₁ ∘ substVarFn u v) p.1 = (μ₁ ∘ substVarFn u v) p.2) ↔
            (∀ p ∈ (u, v) :: rest, μ₂ p.1 = μ₂ p.2) := by
          constructor
          · intro h p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact huv_eq
            · rw [← hagree p.1 (by
                  simp only [List.toFinset_nil, Finset.sdiff_empty, Finset.mem_union]
                  exact Or.inr (mem_eqsVars_iff.mpr ⟨p, List.mem_cons_of_mem _ hp', Or.inl rfl⟩)),
                ← hagree p.2 (by
                  simp only [List.toFinset_nil, Finset.sdiff_empty, Finset.mem_union]
                  exact Or.inr (mem_eqsVars_iff.mpr ⟨p, List.mem_cons_of_mem _ hp', Or.inr rfl⟩))]
              exact h p hp'
          · intro h p hp
            simp only [Function.comp_apply]
            rw [hagree p.1 (by
                simp only [List.toFinset_nil, Finset.sdiff_empty, Finset.mem_union]
                exact Or.inr (mem_eqsVars_iff.mpr ⟨p, List.mem_cons_of_mem _ hp, Or.inl rfl⟩)),
              hagree p.2 (by
                simp only [List.toFinset_nil, Finset.sdiff_empty, Finset.mem_union]
                exact Or.inr (mem_eqsVars_iff.mpr ⟨p, List.mem_cons_of_mem _ hp, Or.inr rfl⟩))]
            exact h p (List.mem_cons_of_mem _ hp)
        simp only [hiff]
      rw [hcongrA, hcongrE]
    | cons y ys ih =>
      intro μ₁ μ₂ hun hvn huv_eq hagree
      simp only [evalPrenex_cons]
      have hyu : y ≠ u := fun h => hun (by simp [h])
      have hyv : y ≠ v := fun h => hvn (by simp [h])
      refine Finset.sum_congr rfl fun e _ => ih _ _
        (fun h => hun (List.mem_cons_of_mem _ h)) (fun h => hvn (List.mem_cons_of_mem _ h))
        (by rw [Function.update_of_ne hyu.symm, Function.update_of_ne hyv.symm]; exact huv_eq)
        fun w hw => ?_
      by_cases hwy : w = y
      · subst hwy
        have hs : substVarFn u v w = w := by simp [substVarFn_eq, hyu]
        rw [hs, Function.update_self, Function.update_self]
      · have hsub_ne : substVarFn u v w ≠ y := by
          simp only [substVarFn_eq]; split_ifs
          · exact hyv.symm
          · exact hwy
        rw [Function.update_of_ne hsub_ne, Function.update_of_ne hwy]
        apply hagree w
        simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_cons, not_or] at hw ⊢
        exact ⟨hw.1, hwy, hw.2⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hm')]
    by_cases hm : TupleMatchesVars d headVars
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)]
      have hne : valuationOfTuple headVars d u ≠ valuationOfTuple headVars d v := fun heq =>
        hm' (htm_iff.mpr ⟨hm, heq⟩)
      suffices h0 : ∀ (b : List Var) (μ : Var → ℕ+), u ∉ b → v ∉ b → μ u ≠ μ v →
          evalPrenex db b as ((u, v) :: rest) μ = 0 by
        exact (h0 bound _ hu_not hv_not hne).symm
      intro b
      induction b with
      | nil =>
        intro μ _ _ hne'
        have hnot : ¬ ∀ p ∈ (u, v) :: rest, μ p.1 = μ p.2 := fun h =>
          hne' (h (u, v) (List.mem_cons_self ..))
        simp only [evalPrenex_nil, evalEqs_eq, hnot, ↓reduceIte, mul_zero]
      | cons y ys ih =>
        intro μ hun hvn hne'
        simp only [evalPrenex_cons]
        have hyu : u ≠ y := fun h => hun (by simp [h])
        have hyv : v ≠ y := fun h => hvn (by simp [h])
        exact Finset.sum_eq_zero fun e _ => ih _ (fun h => hun (List.mem_cons_of_mem _ h))
          (fun h => hvn (List.mem_cons_of_mem _ h))
          (by rw [Function.update_of_ne hyu, Function.update_of_ne hyv]; exact hne')
    · simp [hm]

private theorem elim_bound_var_state (enc : SchemaEncoding Sch Voc) {k : ℕ} {τ : Var → SizeSym S}
    (st : ElimState enc (k := k) τ) {u v : Var} {rest : List (Var × Var)}
    (heqs : st.eqs = (u, v) :: rest) (huv : u ≠ v) (hub : u ∈ st.bound) :
    ∃ st' : ElimState enc (k := k) τ,
      st'.eqs.length = rest.length ∧
      atomsRelSymbols st'.atoms = atomsRelSymbols st.atoms ∧
      st'.headVars = st.headVars ∧
      ((∀ i : Fin k, HasRelOrLeOneIn st.atoms st.eqs (st.headVars i)) →
        ∀ i : Fin k, HasRelOrLeOneIn st'.atoms st'.eqs (st'.headVars i)) ∧
      (∀ (K : Type) [CommSemiring K] (db : Database K Voc) (d : Fin k → ℕ+),
        (if TupleMatchesVars d st'.headVars then
          evalPrenex db st'.bound st'.atoms st'.eqs (valuationOfTuple st'.headVars d) else 0) =
        (if TupleMatchesVars d st.headVars then
          evalPrenex db st.bound st.atoms st.eqs (valuationOfTuple st.headVars d) else 0)) := by
  classical
  have hτuv : τ u = τ v := st.wtEqs (u, v) (by simp [heqs])
  have huv_vars : u ∈ atomsVars st.atoms ∪ eqsVars st.eqs ∧
      v ∈ atomsVars st.atoms ∪ eqsVars st.eqs := by
    rw [heqs]
    exact ⟨Finset.mem_union_right _ (mem_eqsVars_iff.mpr ⟨(u, v), by simp, Or.inl rfl⟩),
      Finset.mem_union_right _ (mem_eqsVars_iff.mpr ⟨(u, v), by simp, Or.inr rfl⟩)⟩
  let b' : List Var := st.bound.erase u
  have hperm1 : st.bound.Perm (u :: b') := List.perm_cons_erase hub
  have hperm : st.bound.Perm (b' ++ [u]) := hperm1.trans (List.perm_append_singleton u b').symm
  have hnodup' : b'.Nodup := st.nodup.erase u
  have hu_not_b' : u ∉ b' := (List.nodup_cons.mp (hperm1.nodup_iff.mp st.nodup)).1
  have hb'_mem : ∀ w, w ∈ b' ↔ w ∈ st.bound ∧ w ≠ u := fun w => by
    constructor
    · intro h; exact ⟨List.mem_of_mem_erase h, fun heq => hu_not_b' (heq ▸ h)⟩
    · rintro ⟨hw, hne⟩
      have hmem := hperm.subset hw
      simp only [List.mem_append, List.mem_singleton] at hmem
      exact hmem.resolve_right hne
  let as' := st.atoms.map (CQAtom.substVar u v)
  let rest' := rest.map (substEqPair u v)
  have hvars' : atomsVars as' ∪ eqsVars rest' ⊆
      (atomsVars st.atoms ∪ eqsVars st.eqs).image (substVarFn u v) := by
    intro w hw
    simp only [as', rest', atomsVars_subst, eqsVars_subst, Finset.mem_union,
      Finset.mem_image] at hw ⊢
    rcases hw with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨x, Or.inl hx, rfl⟩
    · rcases mem_eqsVars_iff.mp hx with ⟨q, hq, hqx⟩
      exact ⟨x, Or.inr (heqs ▸ mem_eqsVars_iff.mpr ⟨q, List.mem_cons_of_mem _ hq, hqx⟩), rfl⟩
  have hg' : ∀ w ∈ atomsVars as' ∪ eqsVars rest', Grounded as' rest' w := by
    intro w hw
    rcases Finset.mem_image.mp (hvars' hw) with ⟨x, hx, rfl⟩
    have hgx := st.grounded x hx
    rw [heqs] at hgx
    exact grounded_subst hgx
  have hst_sub_vars' : ∀ x ∈ atomsVars st.atoms ∪ eqsVars st.eqs,
      substVarFn u v x ∈ atomsVars as' ∪ eqsVars rest' := fun x hx => by
    have hgx := st.grounded x hx
    rw [heqs] at hgx
    exact grounded_mem_vars (grounded_subst hgx)
  have hu_not_head : u ∉ Finset.univ.image st.headVars := fun h =>
    Finset.disjoint_left.mp st.disjHB h (List.mem_toFinset.mpr hub)
  let st' : ElimState enc (k := k) τ := {
    headVars := st.headVars, bound := b', atoms := as', eqs := rest'
    nodup := hnodup'
    disjHB := Finset.disjoint_left.mpr fun w hw hb =>
      Finset.disjoint_left.mp st.disjHB hw
        (List.mem_toFinset.mpr ((hb'_mem w).mp (List.mem_toFinset.mp hb)).1)
    fv := by
      ext w
      simp only [Finset.mem_sdiff, List.mem_toFinset, hb'_mem]
      constructor
      · intro hw
        have hwu : w ≠ u := fun h => hu_not_head (h ▸ hw)
        rcases Finset.mem_sdiff.mp (st.fv ▸ hw) with ⟨hwv, hwb⟩
        have hsub : substVarFn u v w = w := by simp [substVarFn_eq, hwu]
        exact ⟨hsub ▸ hst_sub_vars' w hwv, fun ⟨hb, _⟩ => hwb (List.mem_toFinset.mpr hb)⟩
      · rintro ⟨hwv', hwb'⟩
        rcases Finset.mem_image.mp (hvars' hwv') with ⟨x, hx, rfl⟩
        have hne_u : substVarFn u v x ≠ u := by
          simp only [substVarFn_eq]; split_ifs
          · exact huv.symm
          · assumption
        have hnot_b : substVarFn u v x ∉ st.bound := fun h => hwb' ⟨h, hne_u⟩
        rw [st.fv]
        refine Finset.mem_sdiff.mpr ⟨?_, by simpa using hnot_b⟩
        simp only [substVarFn_eq]; split_ifs
        · exact huv_vars.2
        · exact hx
    boundSub := fun w hw => by
      rcases (hb'_mem w).mp (List.mem_toFinset.mp hw) with ⟨hwb, hwu⟩
      have hsub : substVarFn u v w = w := by simp [substVarFn_eq, hwu]
      exact hsub ▸ hst_sub_vars' w (st.boundSub (List.mem_toFinset.mpr hwb))
    atomsNe := by simp [as', st.atomsNe]
    grounded := hg'
    overVoc := fun a ha => by
      rcases List.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
      have h := st.overVoc a₀ ha₀; cases a₀ <;> exact h
    binary := fun a ha => by
      rcases List.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
      have h := st.binary a₀ ha₀; cases a₀ <;> exact h
    wtAtoms := fun a ha => by
      rcases List.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
      exact wellTypedAtom_subst (st.wtAtoms a₀ ha₀) hτuv
    wtEqs := fun q hq => by
      rcases List.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
      have hτs : ∀ z, τ (substVarFn u v z) = τ z := fun z => by
        simp only [substVarFn_eq]; split_ifs with h
        · subst h; exact hτuv.symm
        · rfl
      simp only [substEqPair_eq, hτs]
      exact st.wtEqs q₀ (heqs ▸ List.mem_cons_of_mem _ hq₀) }
  refine ⟨st', by simp [st', rest'], atomsRelSymbols_subst u v st.atoms, rfl, fun hfix i => ?_,
    fun K _ db d => ?_⟩
  · have hne : st.headVars i ≠ u := fun h =>
      hu_not_head (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hi := hfix i
    rw [heqs] at hi
    simpa [st', as', rest', substVarFn_eq, hne] using hasRelOrLeOneIn_subst hi
  · dsimp only [st', as', rest']
    split_ifs <;> try rfl
    rw [heqs, evalPrenex_perm db hperm]
    have hgu := st.grounded u huv_vars.1
    rw [heqs] at hgu
    exact (elim_bound_step db huv b' hu_not_b' st.atoms rest hgu _).symm

private theorem elim_swap_head (enc : SchemaEncoding Sch Voc) {k : ℕ} {τ : Var → SizeSym S}
    (st : ElimState enc (k := k) τ) {u v : Var} {rest : List (Var × Var)}
    (heqs : st.eqs = (u, v) :: rest) :
    ∃ st' : ElimState enc (k := k) τ,
      st'.headVars = st.headVars ∧ st'.bound = st.bound ∧ st'.atoms = st.atoms ∧
      st'.eqs = (v, u) :: rest ∧
      ((∀ i : Fin k, HasRelOrLeOneIn st.atoms st.eqs (st.headVars i)) →
        ∀ i : Fin k, HasRelOrLeOneIn st'.atoms st'.eqs (st'.headVars i)) ∧
      (∀ (K : Type) [CommSemiring K] (db : Database K Voc) (d : Fin k → ℕ+),
        (if TupleMatchesVars d st'.headVars then
          evalPrenex db st'.bound st'.atoms st'.eqs (valuationOfTuple st'.headVars d) else 0) =
        (if TupleMatchesVars d st.headVars then
          evalPrenex db st.bound st.atoms st.eqs (valuationOfTuple st.headVars d) else 0)) := by
  have hreach_swap : ∀ a b, EqReach ((u, v) :: rest) a b → EqReach ((v, u) :: rest) a b := by
    intro a b hr
    induction hr with
    | refl => exact .refl
    | tail _ hstep ih =>
      refine ih.tail ?_
      rcases hstep with h | h
      · rcases List.mem_cons.mp h with heq | hrest
        · cases heq; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl (List.mem_cons_of_mem _ hrest)
      · rcases List.mem_cons.mp h with heq | hrest
        · cases heq; exact Or.inl (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ hrest)
  have heqv : eqsVars ((v, u) :: rest) = eqsVars st.eqs := by
    rw [heqs]; ext w
    simp only [mem_eqsVars_iff, List.mem_cons, exists_eq_or_imp]
    constructor <;> rintro ((rfl | rfl) | h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr h
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr h
  let st' : ElimState enc (k := k) τ := {
    headVars := st.headVars, bound := st.bound, atoms := st.atoms, eqs := (v, u) :: rest
    nodup := st.nodup, disjHB := st.disjHB
    fv := by rw [heqv]; exact st.fv
    boundSub := by rw [heqv]; exact st.boundSub
    atomsNe := st.atomsNe
    grounded := fun w hw => by
      rw [heqv] at hw
      rcases st.grounded w hw with ⟨a, ha, hr⟩
      rw [heqs] at hr
      exact ⟨a, ha, hreach_swap _ _ hr⟩
    overVoc := st.overVoc, binary := st.binary, wtAtoms := st.wtAtoms
    wtEqs := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hrest
      · exact (st.wtEqs (u, v) (by simp [heqs])).symm
      · exact st.wtEqs q (heqs ▸ List.mem_cons_of_mem _ hrest) }
  refine ⟨st', rfl, rfl, rfl, rfl, fun hfix i => ?_, fun K _ db d => ?_⟩
  · rcases hfix i with ⟨z, hr, hz⟩
    rw [heqs] at hr
    exact ⟨z, hreach_swap _ _ hr, hz⟩
  · dsimp only [st']
    split_ifs <;> try rfl
    rw [heqs]
    suffices hgen : ∀ (b : List Var) (μ : Var → ℕ+),
        evalPrenex db b st.atoms ((v, u) :: rest) μ =
          evalPrenex db b st.atoms ((u, v) :: rest) μ by
      exact hgen st.bound _
    intro b; induction b with
    | nil =>
      intro μ; simp only [evalPrenex_nil, evalEqs_eq]
      have hiff : (∀ q ∈ (v, u) :: rest, μ q.1 = μ q.2) ↔
          (∀ q ∈ (u, v) :: rest, μ q.1 = μ q.2) := by
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
      simp only [hiff]
    | cons y ys ihy =>
      intro μ; simp only [evalPrenex_cons]
      exact Finset.sum_congr rfl fun e _ => ihy _

private theorem elim_free_var_state (enc : SchemaEncoding Sch Voc) {k : ℕ} {τ : Var → SizeSym S}
    (st : ElimState enc (k := k) τ) {u v : Var} {rest : List (Var × Var)}
    (heqs : st.eqs = (u, v) :: rest) (huv : u ≠ v) (hub : u ∉ st.bound) (hvb : v ∉ st.bound) :
    ∃ st' : ElimState enc (k := k) τ,
      st'.eqs.length = rest.length ∧
      atomsRelSymbols st'.atoms = atomsRelSymbols st.atoms ∧
      (∀ i : Fin k, τ (st'.headVars i) = τ (st.headVars i)) ∧
      ((∀ i : Fin k, HasRelOrLeOneIn st.atoms st.eqs (st.headVars i)) →
        ∀ i : Fin k, HasRelOrLeOneIn st'.atoms st'.eqs (st'.headVars i)) ∧
      (∀ (K : Type) [CommSemiring K] (db : Database K Voc) (d : Fin k → ℕ+),
        (if TupleMatchesVars d st'.headVars then
          evalPrenex db st'.bound st'.atoms st'.eqs (valuationOfTuple st'.headVars d) else 0) =
        (if TupleMatchesVars d st.headVars then
          evalPrenex db st.bound st.atoms st.eqs (valuationOfTuple st.headVars d) else 0)) := by
  classical
  have hτuv : τ u = τ v := st.wtEqs (u, v) (by simp [heqs])
  have huv_vars : u ∈ atomsVars st.atoms ∪ eqsVars st.eqs ∧
      v ∈ atomsVars st.atoms ∪ eqsVars st.eqs := by
    rw [heqs]
    exact ⟨Finset.mem_union_right _ (mem_eqsVars_iff.mpr ⟨(u, v), by simp, Or.inl rfl⟩),
      Finset.mem_union_right _ (mem_eqsVars_iff.mpr ⟨(u, v), by simp, Or.inr rfl⟩)⟩
  have hu_in_head : u ∈ Finset.univ.image st.headVars := by
    rw [st.fv]; exact Finset.mem_sdiff.mpr ⟨huv_vars.1, by simpa using hub⟩
  have hv_in_head : v ∈ Finset.univ.image st.headVars := by
    rw [st.fv]; exact Finset.mem_sdiff.mpr ⟨huv_vars.2, by simpa using hvb⟩
  let as' := st.atoms.map (CQAtom.substVar u v)
  let rest' := rest.map (substEqPair u v)
  have hvars' : atomsVars as' ∪ eqsVars rest' ⊆
      (atomsVars st.atoms ∪ eqsVars st.eqs).image (substVarFn u v) := by
    intro w hw
    simp only [as', rest', atomsVars_subst, eqsVars_subst, Finset.mem_union,
      Finset.mem_image] at hw ⊢
    rcases hw with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨x, Or.inl hx, rfl⟩
    · rcases mem_eqsVars_iff.mp hx with ⟨q, hq, hqx⟩
      exact ⟨x, Or.inr (heqs ▸ mem_eqsVars_iff.mpr ⟨q, List.mem_cons_of_mem _ hq, hqx⟩), rfl⟩
  have hg' : ∀ w ∈ atomsVars as' ∪ eqsVars rest', Grounded as' rest' w := by
    intro w hw
    rcases Finset.mem_image.mp (hvars' hw) with ⟨x, hx, rfl⟩
    have hgx := st.grounded x hx
    rw [heqs] at hgx
    exact grounded_subst hgx
  have hst_sub_vars' : ∀ x ∈ atomsVars st.atoms ∪ eqsVars st.eqs,
      substVarFn u v x ∈ atomsVars as' ∪ eqsVars rest' := fun x hx => by
    have hgx := st.grounded x hx
    rw [heqs] at hgx
    exact grounded_mem_vars (grounded_subst hgx)
  let st' : ElimState enc (k := k) τ := {
    headVars := substVarFn u v ∘ st.headVars, bound := st.bound, atoms := as', eqs := rest'
    nodup := st.nodup
    disjHB := Finset.disjoint_left.mpr fun w hw hb => by
      rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
      simp only [Function.comp_apply, substVarFn_eq] at hb
      split_ifs at hb with hi
      · exact hvb (List.mem_toFinset.mp hb)
      · exact Finset.disjoint_left.mp st.disjHB
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hb
    fv := by
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
        Function.comp_apply]
      constructor
      · rintro ⟨i, rfl⟩
        have hi_mem : st.headVars i ∈
            (atomsVars st.atoms ∪ eqsVars st.eqs) \ st.bound.toFinset :=
          st.fv ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
        refine ⟨hst_sub_vars' _ (Finset.mem_sdiff.mp hi_mem).1, ?_⟩
        simp only [substVarFn_eq]; split_ifs
        · simpa using hvb
        · exact (Finset.mem_sdiff.mp hi_mem).2
      · rintro ⟨hwv', hwb⟩
        rcases Finset.mem_image.mp (hvars' hwv') with ⟨x, hx, rfl⟩
        by_cases hxu : x = u
        · subst hxu
          simp only [substVarFn_eq, ↓reduceIte]
          rcases Finset.mem_image.mp hv_in_head with ⟨j, _, hj⟩
          exact ⟨j, by simp only [hj, Ne.symm huv, ↓reduceIte]⟩
        · simp only [substVarFn_eq, hxu, ↓reduceIte] at hwb ⊢
          have hx_head : x ∈ Finset.univ.image st.headVars :=
            st.fv.symm ▸ Finset.mem_sdiff.mpr ⟨hx, hwb⟩
          rcases Finset.mem_image.mp hx_head with ⟨j, _, hj⟩
          exact ⟨j, by simp only [hj, hxu, ↓reduceIte]⟩
    boundSub := fun w hw => by
      have hwu : w ≠ u := fun h => hub (List.mem_toFinset.mp (h ▸ hw))
      have hsub : substVarFn u v w = w := by simp [substVarFn_eq, hwu]
      exact hsub ▸ hst_sub_vars' w (st.boundSub hw)
    atomsNe := by simp [as', st.atomsNe]
    grounded := hg'
    overVoc := fun a ha => by
      rcases List.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
      have h := st.overVoc a₀ ha₀; cases a₀ <;> exact h
    binary := fun a ha => by
      rcases List.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
      have h := st.binary a₀ ha₀; cases a₀ <;> exact h
    wtAtoms := fun a ha => by
      rcases List.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
      exact wellTypedAtom_subst (st.wtAtoms a₀ ha₀) hτuv
    wtEqs := fun q hq => by
      rcases List.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
      have hτs : ∀ z, τ (substVarFn u v z) = τ z := fun z => by
        simp only [substVarFn_eq]; split_ifs with h
        · subst h; exact hτuv.symm
        · rfl
      simp only [substEqPair_eq, hτs]
      exact st.wtEqs q₀ (heqs ▸ List.mem_cons_of_mem _ hq₀) }
  refine ⟨st', by simp [st', rest'], atomsRelSymbols_subst u v st.atoms, fun i => ?_,
    fun hfix i => ?_, fun K _ db d => ?_⟩
  · simp only [st', Function.comp_apply, substVarFn_eq]
    split_ifs with h
    · rw [h, hτuv]
    · rfl
  · have hi := hfix i; rw [heqs] at hi; exact hasRelOrLeOneIn_subst hi
  · have hfv' : (atomsVars st.atoms ∪ eqsVars ((u, v) :: rest)) \ st.bound.toFinset ⊆
        Finset.univ.image st.headVars := by rw [← heqs, ← st.fv]
    simpa [st', as', rest', heqs] using
      elim_free_step db huv st.headVars st.bound st.atoms rest hu_in_head hv_in_head
        hub hvb hfv' d

private theorem elim_eqs_rec (enc : SchemaEncoding Sch Voc) {k : ℕ} {τ : Var → SizeSym S}
    (n : ℕ) (st : ElimState enc (k := k) τ) (hlen : st.eqs.length = n) :
    Nonempty (ElimResult enc τ st) := by
  classical
  induction n generalizing st with
  | zero =>
    have hnil : st.eqs = [] := List.eq_nil_of_length_eq_zero hlen
    have heqv : eqsVars st.eqs = ∅ := by rw [hnil]; rfl
    refine ⟨{
      headVars' := st.headVars, bound' := st.bound, atoms' := st.atoms
      nodup' := st.nodup, disjHB' := st.disjHB
      fv' := by simpa [heqv] using st.fv
      boundSub' := by simpa [heqv] using st.boundSub
      atomsNe' := st.atomsNe, overVoc' := st.overVoc, binary' := st.binary
      relSyms' := rfl, wtAtoms' := st.wtAtoms, headTypeEq := fun _ => rfl
      fixPres := fun hfix i => by
        rcases hfix i with ⟨z, hr, hz⟩
        rw [hnil, eqReach_nil_iff] at hr
        subst hr; exact hz
      evalEq := fun _ _ _ _ => by rw [hnil] }⟩
  | succ m ih =>
    cases heqs : st.eqs with
    | nil => simp [heqs] at hlen
    | cons p rest =>
      rcases p with ⟨u, v⟩
      have hrest_len : rest.length = m := by
        simp only [heqs, List.length_cons, Nat.succ.injEq] at hlen; exact hlen
      by_cases huv : u = v
      · subst huv
        have hg_rest : ∀ w ∈ atomsVars st.atoms ∪ eqsVars st.eqs, Grounded st.atoms rest w := by
          intro w hw
          rcases st.grounded w hw with ⟨a, ha, hr⟩
          rw [heqs] at hr
          exact ⟨a, ha, eqReach_drop_self hr⟩
        have hvars_eq : atomsVars st.atoms ∪ eqsVars rest =
            atomsVars st.atoms ∪ eqsVars st.eqs := by
          ext w; constructor
          · intro hw
            rcases Finset.mem_union.mp hw with h | h
            · exact Finset.mem_union_left _ h
            · rw [heqs]
              rcases mem_eqsVars_iff.mp h with ⟨q, hq, hqw⟩
              exact Finset.mem_union_right _
                (mem_eqsVars_iff.mpr ⟨q, List.mem_cons_of_mem _ hq, hqw⟩)
          · intro hw; exact grounded_mem_vars (hg_rest w hw)
        let st' : ElimState enc (k := k) τ := {
          headVars := st.headVars, bound := st.bound, atoms := st.atoms, eqs := rest
          nodup := st.nodup, disjHB := st.disjHB
          fv := by rw [hvars_eq]; exact st.fv
          boundSub := by rw [hvars_eq]; exact st.boundSub
          atomsNe := st.atomsNe
          grounded := fun w hw => hg_rest w (hvars_eq ▸ hw)
          overVoc := st.overVoc, binary := st.binary, wtAtoms := st.wtAtoms
          wtEqs := fun q hq => st.wtEqs q (heqs ▸ List.mem_cons_of_mem _ hq) }
        obtain ⟨res⟩ := ih st' hrest_len
        refine ⟨{
          headVars' := res.headVars', bound' := res.bound', atoms' := res.atoms'
          nodup' := res.nodup', disjHB' := res.disjHB', fv' := res.fv'
          boundSub' := res.boundSub', atomsNe' := res.atomsNe'
          overVoc' := res.overVoc', binary' := res.binary', relSyms' := res.relSyms'
          wtAtoms' := res.wtAtoms', headTypeEq := res.headTypeEq
          fixPres := fun hfix => res.fixPres fun i => by
            rcases hfix i with ⟨z, hr, hz⟩
            rw [heqs] at hr
            exact ⟨z, eqReach_drop_self hr, hz⟩
          evalEq := fun K _ db d => by
            rw [res.evalEq K db d]
            dsimp only [st']
            split_ifs <;> try rfl
            rw [heqs]
            suffices hgen : ∀ (b : List Var) (μ : Var → ℕ+),
                evalPrenex db b st.atoms rest μ =
                  evalPrenex db b st.atoms ((u, u) :: rest) μ by
              exact hgen st.bound _
            intro b; induction b with
            | nil => intro μ; simp [evalPrenex_nil, evalEqs_eq]
            | cons y ys ihy =>
              intro μ; simp only [evalPrenex_cons]
              exact Finset.sum_congr rfl fun e _ => ihy _ }⟩
      · by_cases hub : u ∈ st.bound
        · obtain ⟨st', hlen', hrel', hhv', hfix', hev'⟩ :=
            elim_bound_var_state enc st heqs huv hub
          obtain ⟨res⟩ := ih st' (hlen'.trans hrest_len)
          exact ⟨{
            headVars' := res.headVars', bound' := res.bound', atoms' := res.atoms'
            nodup' := res.nodup', disjHB' := res.disjHB', fv' := res.fv'
            boundSub' := res.boundSub', atomsNe' := res.atomsNe'
            overVoc' := res.overVoc', binary' := res.binary'
            relSyms' := res.relSyms'.trans hrel', wtAtoms' := res.wtAtoms'
            headTypeEq := fun i => (res.headTypeEq i).trans (by rw [hhv'])
            fixPres := fun hfix => res.fixPres (hfix' hfix)
            evalEq := fun K _ db d => (res.evalEq K db d).trans (hev' K db d) }⟩
        · by_cases hvb : v ∈ st.bound
          · obtain ⟨st1, hhv1, hb1, ha1, heqs1, hfix1, hev1⟩ := elim_swap_head enc st heqs
            obtain ⟨st', hlen', hrel', hhv', hfix', hev'⟩ :=
              elim_bound_var_state enc st1 heqs1 (Ne.symm huv) (hb1.symm ▸ hvb)
            obtain ⟨res⟩ := ih st' (hlen'.trans hrest_len)
            exact ⟨{
              headVars' := res.headVars', bound' := res.bound', atoms' := res.atoms'
              nodup' := res.nodup', disjHB' := res.disjHB', fv' := res.fv'
              boundSub' := res.boundSub', atomsNe' := res.atomsNe'
              overVoc' := res.overVoc', binary' := res.binary'
              relSyms' := res.relSyms'.trans (hrel'.trans (by rw [ha1]))
              wtAtoms' := res.wtAtoms'
              headTypeEq := fun i => (res.headTypeEq i).trans (by rw [hhv', hhv1])
              fixPres := fun hfix => res.fixPres (hfix' (hfix1 hfix))
              evalEq := fun K _ db d =>
                ((res.evalEq K db d).trans (hev' K db d)).trans (hev1 K db d) }⟩
          · obtain ⟨st', hlen', hrel', hτ', hfix', hev'⟩ :=
              elim_free_var_state enc st heqs huv hub hvb
            obtain ⟨res⟩ := ih st' (hlen'.trans hrest_len)
            exact ⟨{
              headVars' := res.headVars', bound' := res.bound', atoms' := res.atoms'
              nodup' := res.nodup', disjHB' := res.disjHB', fv' := res.fv'
              boundSub' := res.boundSub', atomsNe' := res.atomsNe'
              overVoc' := res.overVoc', binary' := res.binary'
              relSyms' := res.relSyms'.trans hrel', wtAtoms' := res.wtAtoms'
              headTypeEq := fun i => (res.headTypeEq i).trans (hτ' i)
              fixPres := fun hfix => res.fixPres (hfix' hfix)
              evalEq := fun K _ db d => (res.evalEq K db d).trans (hev' K db d) }⟩

/-- **Conjunctive Equality Elimination (`prop_fo_eq_equiv_conj`)**: every safe, well-grounded,
well-typed conjunctive `FO⁺_=` query is semantically equivalent (over every `CommSemiring K`) to
an equality-free `CQ` over the same vocabulary and head symbol, preserving arity bounds,
well-typedness, relation occurrences, and guarded-dimension witnesses. -/
public theorem prop_fo_eq_equiv_conj (encBase : SchemaEncoding Sch Voc)
    (Q : FOEqQuery arity C Voc) (hwg : Q.body.IsWellGrounded) (hconj : Q.body.IsConj)
    (hov : Q.body.OverVoc Voc) (hbin : Q.IsBinary) {τ : Var → SizeSym S}
    (hwt : WellTypedEqFormula encBase Q.body τ) :
    ∃ (Q' : CQ arity C Voc) (hhead : Q'.head = Q.head) (τ' : Var → SizeSym S),
      Q'.IsBinary ∧
      WellTypedFormula encBase Q'.bodyFormula τ' ∧
      (∀ i : Fin (arity Q'.head), τ' (Q'.headVars i) = τ (Q.headVars (hhead ▸ i))) ∧
      Q'.relSymbols = Q.body.relOccs ∧
      ((∀ i : Fin (arity Q.head), Q.body.HasRelOrLeOne (Q.headVars i)) →
        ∀ w ∈ Q'.freeVars, Q'.IsCoveredVar w ∨ CQAtom.le w .one ∈ Q'.atoms) ∧
      (∀ (K : Type) [CommSemiring K] (db : Database K Voc) (d : Fin (arity Q'.head) → ℕ+),
        Q'.toFOQuery.evalHead db d =
          if TupleMatchesVars (hhead ▸ d) Q.headVars then
            Q.body.eval db (valuationOfTuple Q.headVars (hhead ▸ d))
          else 0) := by
  classical
  obtain ⟨fw⟩ := flatten_conj_eq encBase hwg hconj hov hbin.2 hwt (Finset.univ.image Q.headVars)
  let st : ElimState encBase (k := arity Q.head) fw.τ' := {
    headVars := Q.headVars, bound := fw.p.bound, atoms := fw.p.atoms, eqs := fw.p.eqs
    nodup := fw.nodup
    disjHB := fw.disjAvoid.symm
    fv := Q.headVars_eq_freeVars.trans fw.fv.symm
    boundSub := fw.boundSub, atomsNe := fw.atomsNe, grounded := fw.grounded
    overVoc := fw.overVoc, binary := fw.binary, wtAtoms := fw.wtAtoms, wtEqs := fw.wtEqs }
  obtain ⟨res⟩ := elim_eqs_rec encBase fw.p.eqs.length st rfl
  let Q' : CQ arity C Voc := {
    head := Q.head, head_not_mem := Q.head_not_mem
    headVars := res.headVars', boundVars := res.bound', atoms := res.atoms'
    atoms_nonempty := res.atomsNe', atoms_overVoc := res.overVoc'
    headVars_eq_free := res.fv' }
  refine ⟨Q', rfl, fw.τ', ⟨hbin.1, res.binary'⟩,
    wellTypedFormula_exList res.bound' (wellTypedAtoms_atomsFormula res.atomsNe' res.wtAtoms'),
    fun i => (res.headTypeEq i).trans (fw.τAgree (Q.headVars i) (by
      rw [← Q.headVars_eq_freeVars]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))),
    res.relSyms'.trans fw.relSyms,
    fun hfix w hw => ?_, fun K _ db d => ?_⟩
  · rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    exact res.fixPres (fun j => fw.fixProp (Q.headVars j) (by
      rw [← Q.headVars_eq_freeVars]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j))
      (hfix j)) i
  · rw [FOQuery.evalHead_apply Q'.toFOQuery db d]
    have hbody : ∀ ν, Q'.toFOQuery.body.eval db ν = evalPrenex db res.bound' res.atoms' [] ν :=
      fun ν => (evalPrenex_nil_eq_bodyFormula db res.bound' res.atomsNe' res.nodup'
        (fun y hy => res.boundSub' (List.mem_toFinset.mpr hy)) ν).symm
    dsimp only [CQ.toFOQuery_head, CQ.toFOQuery_headVars, CQ.toFOQuery_body, Q'] at hbody ⊢
    simp only [hbody]
    refine (res.evalEq K db d).trans ?_
    dsimp only [st]
    split_ifs with hm
    · exact fw.evalEq K db _
    · rfl

end ElimEqs

section DNFAndTranslations

variable {M S R C : Type*} {arity : R → ℕ}
variable [DecidableEq M] [DecidableEq S] [DecidableEq R] [DecidableEq C]
variable {Sch : MatSchema M S} {Voc : Vocab arity C}

/-- Disjunctive normal form expansion of an `FO⁺_=` formula into conjunctive `FO⁺_=` formulas. -/
@[expose] public def FOEqFormula.dnf : FOEqFormula arity C → List (FOEqFormula arity C)
  | .rel r args => [.rel r args]
  | .le x c => [.le x c]
  | .eq x y => [.eq x y]
  | .and φ₁ φ₂ => (dnf φ₁).flatMap fun ψ₁ => (dnf φ₂).map fun ψ₂ => .and ψ₁ ψ₂
  | .or φ₁ φ₂ => dnf φ₁ ++ dnf φ₂
  | .ex y φ => (dnf φ).map fun ψ => .ex y ψ

omit [DecidableEq R] [DecidableEq C] in
private theorem dnf_nonempty (φ : FOEqFormula arity C) : φ.dnf ≠ [] := by
  induction φ with
  | rel _ _ => simp [FOEqFormula.dnf]
  | le _ _ => simp [FOEqFormula.dnf]
  | eq _ _ => simp [FOEqFormula.dnf]
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro h
    rcases List.exists_mem_of_ne_nil _ ih₁ with ⟨ψ₁, h₁⟩
    rcases List.exists_mem_of_ne_nil _ ih₂ with ⟨ψ₂, h₂⟩
    have hmem : FOEqFormula.and ψ₁ ψ₂ ∈ (FOEqFormula.and φ₁ φ₂).dnf :=
      List.mem_flatMap.mpr ⟨ψ₁, h₁, List.mem_map.mpr ⟨ψ₂, h₂, rfl⟩⟩
    rw [h] at hmem; simp at hmem
  | or _ _ ih₁ _ => simp [FOEqFormula.dnf, ih₁]
  | ex _ _ ih => simp [FOEqFormula.dnf, ih]

private theorem dnf_props {φ : FOEqFormula arity C} (hsafe : φ.IsSafe) (hwg : φ.IsWellGrounded)
    (hov : φ.OverVoc Voc) (hbin : φ.IsBinary) {enc : SchemaEncoding Sch Voc}
    {τ : Var → SizeSym S} (hwt : WellTypedEqFormula enc φ τ) :
    ∀ ψ ∈ φ.dnf,
      ψ.IsConj ∧ ψ.IsSafe ∧ ψ.IsWellGrounded ∧ ψ.OverVoc Voc ∧ ψ.IsBinary ∧
      ψ.freeVars = φ.freeVars ∧ WellTypedEqFormula enc ψ τ := by
  induction hwg generalizing τ with
  | rel _ _ =>
    intro ψ hψ; simp only [FOEqFormula.dnf, List.mem_singleton] at hψ; subst hψ
    exact ⟨trivial, hsafe, .rel _ _, hov, hbin, rfl, hwt⟩
  | le _ _ =>
    intro ψ hψ; simp only [FOEqFormula.dnf, List.mem_singleton] at hψ; subst hψ
    exact ⟨trivial, hsafe, .le _ _, hov, hbin, rfl, hwt⟩
  | @eq_left x y φ₀ _ hx ih =>
    cases hwt with
    | and hwtEq hwt₀ =>
      intro ψ hψ
      simp only [FOEqFormula.dnf, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_map] at hψ
      rcases hψ with ⟨ψ₀, hψ₀, rfl⟩
      rcases ih hsafe.2 hov.2 hbin.2 hwt₀ ψ₀ hψ₀ with ⟨hc, hs, hg, ho, hb, hfv, hw⟩
      exact ⟨⟨trivial, hc⟩, ⟨trivial, hs⟩, .eq_left hg (hfv ▸ hx), ⟨trivial, ho⟩, ⟨trivial, hb⟩,
        by simp [hfv], .and hwtEq hw⟩
  | @eq_right x y φ₀ _ hy ih =>
    cases hwt with
    | and hwtEq hwt₀ =>
      intro ψ hψ
      simp only [FOEqFormula.dnf, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_map] at hψ
      rcases hψ with ⟨ψ₀, hψ₀, rfl⟩
      rcases ih hsafe.2 hov.2 hbin.2 hwt₀ ψ₀ hψ₀ with ⟨hc, hs, hg, ho, hb, hfv, hw⟩
      exact ⟨⟨trivial, hc⟩, ⟨trivial, hs⟩, .eq_right hg (hfv ▸ hy), ⟨trivial, ho⟩, ⟨trivial, hb⟩,
        by simp [hfv], .and hwtEq hw⟩
  | and _ _ ih₁ ih₂ =>
    cases hwt with
    | and hwt₁ hwt₂ =>
      intro ψ hψ
      simp only [FOEqFormula.dnf, List.mem_flatMap, List.mem_map] at hψ
      rcases hψ with ⟨ψ₁, hψ₁, ψ₂, hψ₂, rfl⟩
      rcases ih₁ hsafe.1 hov.1 hbin.1 hwt₁ ψ₁ hψ₁ with ⟨hc₁, hs₁, hg₁, ho₁, hb₁, hfv₁, hw₁⟩
      rcases ih₂ hsafe.2 hov.2 hbin.2 hwt₂ ψ₂ hψ₂ with ⟨hc₂, hs₂, hg₂, ho₂, hb₂, hfv₂, hw₂⟩
      exact ⟨⟨hc₁, hc₂⟩, ⟨hs₁, hs₂⟩, .and hg₁ hg₂, ⟨ho₁, ho₂⟩, ⟨hb₁, hb₂⟩,
        by simp [hfv₁, hfv₂], .and hw₁ hw₂⟩
  | or _ _ ih₁ ih₂ =>
    cases hwt with
    | or hwt₁ hwt₂ =>
      intro ψ hψ
      simp only [FOEqFormula.dnf, List.mem_append] at hψ
      rcases hψ with hψ₁ | hψ₂
      · rcases ih₁ hsafe.1 hov.1 hbin.1 hwt₁ ψ hψ₁ with ⟨hc, hs, hg, ho, hb, hfv, hw⟩
        exact ⟨hc, hs, hg, ho, hb, by simp [hfv, hsafe.2.2], hw⟩
      · rcases ih₂ hsafe.2.1 hov.2 hbin.2 hwt₂ ψ hψ₂ with ⟨hc, hs, hg, ho, hb, hfv, hw⟩
        exact ⟨hc, hs, hg, ho, hb, by simp [hfv, ← hsafe.2.2], hw⟩
  | ex y _ ih =>
    cases hwt with
    | ex hwt₀ hagree =>
      intro ψ hψ
      simp only [FOEqFormula.dnf, List.mem_map] at hψ
      rcases hψ with ⟨ψ₀, hψ₀, rfl⟩
      rcases ih hsafe hov hbin hwt₀ ψ₀ hψ₀ with ⟨hc, hs, hg, ho, hb, hfv, hw⟩
      exact ⟨hc, hs, .ex y hg, ho, hb, by simp [hfv],
        .ex hw (fun w hw' => hagree w (by simpa [hfv] using hw'))⟩

private theorem list_mul_sum {K : Type*} [CommSemiring K] (a : K) (l : List K) :
    a * l.sum = (l.map (a * ·)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

private theorem list_sum_mul {K : Type*} [CommSemiring K] (l : List K) (b : K) :
    l.sum * b = (l.map (· * b)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [add_mul, ih]

private theorem eval_eq_zero_of_gt_maxVal_conj {K : Type} [CommSemiring K]
    (enc : SchemaEncoding Sch Voc) {φ : FOEqFormula arity C} (hwg : φ.IsWellGrounded)
    (hconj : φ.IsConj) (hov : φ.OverVoc Voc) (hbin : φ.IsBinary) {τ : Var → SizeSym S}
    (hwt : WellTypedEqFormula enc φ τ) (db : Database K Voc) (ν : Var → ℕ+) {w : Var}
    (hw : w ∈ φ.freeVars) (hgt : db.maxVal < ν w) : φ.eval db ν = 0 := by
  obtain ⟨fw⟩ := flatten_conj_eq enc hwg hconj hov hbin hwt ∅
  rw [← fw.evalEq K db ν]
  rcases Finset.mem_sdiff.mp (fw.fv.symm ▸ hw) with ⟨hwv, hwb⟩
  exact evalPrenex_eq_zero_of_grounded db fw.p.bound (fw.grounded w hwv)
    (by simpa using hwb) hgt

private theorem dnf_eval {K : Type} [CommSemiring K] (enc : SchemaEncoding Sch Voc)
    {φ : FOEqFormula arity C} (hsafe : φ.IsSafe) (hwg : φ.IsWellGrounded)
    (hov : φ.OverVoc Voc) (hbin : φ.IsBinary) {τ : Var → SizeSym S}
    (hwt : WellTypedEqFormula enc φ τ) (db : Database K Voc) (ν : Var → ℕ+) :
    φ.eval db ν = (φ.dnf.map fun ψ => ψ.eval db ν).sum := by
  induction hwg generalizing τ ν with
  | rel _ _ => simp [FOEqFormula.dnf]
  | le _ _ => simp [FOEqFormula.dnf]
  | eq_left _ _ ih =>
    cases hwt with
    | and _ hwt₀ =>
      simp only [FOEqFormula.dnf, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_map, FOEqFormula.eval_eq,
          FOEqFormula.eval_and,
          ih hsafe.2 hov.2 hbin.2 hwt₀ ν, list_mul_sum,
        Function.comp_def]
  | eq_right _ _ ih =>
    cases hwt with
    | and _ hwt₀ =>
      simp only [FOEqFormula.dnf, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_map, FOEqFormula.eval_eq,
          FOEqFormula.eval_and,
          ih hsafe.2 hov.2 hbin.2 hwt₀ ν, list_mul_sum,
        Function.comp_def]
  | and _ _ ih₁ ih₂ =>
    cases hwt with
    | and hwt₁ hwt₂ =>
      simp only [FOEqFormula.dnf,
        FOEqFormula.eval_and,
        ih₁ hsafe.1 hov.1 hbin.1 hwt₁ ν,
        ih₂ hsafe.2 hov.2 hbin.2 hwt₂ ν]
      have hfm : ∀ (l₁ l₂ : List (FOEqFormula arity C)),
          (l₁.map fun ψ₁ => ψ₁.eval db ν).sum * (l₂.map fun ψ₂ => ψ₂.eval db ν).sum =
            ((l₁.flatMap fun ψ₁ => l₂.map fun ψ₂ => FOEqFormula.and ψ₁ ψ₂).map
              fun ψ => ψ.eval db ν).sum := by
        intro l₁ l₂
        induction l₁ with
        | nil => simp
        | cons ψ₁ rest ih' =>
          rw [List.map_cons, List.sum_cons, add_mul, ih', List.flatMap_cons, List.map_append,
            List.sum_append]
          congr 1
          rw [list_mul_sum, List.map_map, List.map_map]
          rfl
      exact hfm _ _
  | or _ _ ih₁ ih₂ =>
    cases hwt with
    | or hwt₁ hwt₂ =>
      simp only [FOEqFormula.dnf,
        FOEqFormula.eval_or, List.map_append,
        List.sum_append]
      rw [ih₁ hsafe.1 hov.1 hbin.1 hwt₁ ν, ih₂ hsafe.2.1 hov.2 hbin.2 hwt₂ ν]
  | @ex y φ₀ hwg₀ ih =>
    cases hwt with
    | ex hwt₀ _ =>
      have hprops := dnf_props (φ := φ₀) hsafe hwg₀ hov hbin hwt₀
      by_cases hy : y ∈ φ₀.freeVars
      · have hbd_φ : ∀ d : ℕ+, db.maxVal < d → φ₀.eval db (Function.update ν y d) = 0 := by
          intro d hgt
          rw [ih hsafe hov hbin hwt₀ _]
          refine List.sum_eq_zero fun x hx => ?_
          rcases List.mem_map.mp hx with ⟨ψ, hψ, rfl⟩
          rcases hprops ψ hψ with ⟨hc, _, hg, ho, hb, hfv, hw⟩
          exact eval_eq_zero_of_gt_maxVal_conj enc hg hc ho hb hw db _ (hfv ▸ hy)
            (by simpa using hgt)
        rw [FOEqFormula.eval_ex_eq_sum_of_bound db hy ν db.maxVal hbd_φ]
        simp only [FOEqFormula.dnf, List.map_map]
        have hterm : ∀ ψ ∈ φ₀.dnf,
            (FOEqFormula.ex y ψ).eval db ν =
              ∑ d : Fin db.maxVal, ψ.eval db (Function.update ν y (succPNat d.val)) := by
          intro ψ hψ
          rcases hprops ψ hψ with ⟨hc, _, hg, ho, hb, hfv, hw⟩
          exact FOEqFormula.eval_ex_eq_sum_of_bound db (hfv ▸ hy) ν db.maxVal fun d hgt =>
            eval_eq_zero_of_gt_maxVal_conj enc hg hc ho hb hw db _ (hfv ▸ hy) (by simpa using hgt)
        have hlist : (φ₀.dnf.map (fun ψ => (FOEqFormula.ex y ψ).eval db ν)).sum =
            ∑ d : Fin db.maxVal, (φ₀.dnf.map (fun ψ =>
              ψ.eval db (Function.update ν y (succPNat d.val)))).sum := by
          rw [List.map_congr_left hterm]
          clear hterm hbd_φ hprops ih hwg₀ hsafe hov hbin hwt₀ hy
          induction φ₀.dnf with
          | nil => simp
          | cons ψ rest ih' => simp [Finset.sum_add_distrib, ih']
        have hsum_eq : (∑ d : Fin db.maxVal, φ₀.eval db (Function.update ν y (succPNat d.val))) =
            ∑ d : Fin db.maxVal, (φ₀.dnf.map (fun ψ =>
              ψ.eval db (Function.update ν y (succPNat d.val)))).sum :=
          Finset.sum_congr rfl fun d _ => ih hsafe hov hbin hwt₀ _
        rw [hsum_eq, ← hlist]
        rfl
      · simp only [
        FOEqFormula.eval_ex, hy, ↓reduceIte,
        FOEqFormula.dnf, List.map_map]
        rw [ih hsafe hov hbin hwt₀ ν]
        congr 1
        refine List.map_congr_left fun ψ hψ => ?_
        have hfv := (hprops ψ hψ).2.2.2.2.2.1
        simp [hfv, hy]

private theorem simulatesMat_of_head_eq {K : Type*} [CommSemiring K]
    {mQ : SumMatlangQuery M S Sch} {Q : FOQuery arity C Voc}
    {enc : SchemaEncoding mQ.extSchema Q.extVoc} {encBase : SchemaEncoding Sch Voc}
    (hres : encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
      encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf)
    (hhead : ∀ (I : MatInstance K Sch) (d : Fin (arity Q.head) → ℕ+),
      (enc.toDatabase (mQ.eval I)).relVal Q.head (Finset.mem_insert_self _ _) d =
        Q.evalHead (encBase.toDatabase I) d) :
    Q.SimulatesMat K mQ enc encBase := by
  intro I
  have hconst : (enc.toDatabase (mQ.eval I)).constVal =
      (Q.eval (encBase.toDatabase I)).constVal := by
    funext c hc
    change I.dim (enc.sizeOf c) (enc.sizeOf_mem hc) =
      I.dim (encBase.sizeOf c) (encBase.sizeOf_mem hc)
    congr 1; exact (congrFun hres.2.2.2 c).symm
  have hrel : (enc.toDatabase (mQ.eval I)).relVal = (Q.eval (encBase.toDatabase I)).relVal := by
    funext r hr
    by_cases hrH : r = Q.head
    · subst hrH; ext d
      simp only [FOQuery.eval_eq, Database.extend_eq, ↓reduceDIte]
      exact hhead I d
    · have hr' : r ∈ Voc.rels := Finset.mem_of_mem_insert_of_ne hr hrH
      have hA : encBase.matOf r ∈ Sch.mats := encBase.matOf_mem hr'
      have hAne : encBase.matOf r ≠ mQ.head := fun h => mQ.head_not_mem (h ▸ hA)
      have hty_eq : mQ.extSchema.typeOf (enc.matOf r) = Sch.typeOf (encBase.matOf r) := by
        rw [← hres.2.1]; simp [SumMatlangQuery.extSchema_eq, MatSchema.extend_eq, hAne]
      ext d
      simp only [FOQuery.eval_eq, Database.extend_eq, hrH, ↓reduceDIte]
      rw [enc.toDatabase_relVal_apply (mQ.eval I) hr d,
        encBase.toDatabase_relVal_apply I hr' d]
      have htc : enc.tupleToCoords r d = encBase.tupleToCoords r d := by
        simp only [SchemaEncoding.tupleToCoords_eq, hty_eq]
      rw [htc]
      have hmat : enc.matOf r = encBase.matOf r := congrFun hres.2.1.symm r
      have hne := SumMatlangQuery.eval_entry_ne mQ I hA hAne
        (encBase.tupleToCoords r d).1 (encBase.tupleToCoords r d).2
      dsimp only
      convert hne using 1
      congr 1
  cases hdb1 : enc.toDatabase (mQ.eval I)
  cases hdb2 : Q.eval (encBase.toDatabase I)
  rw [hdb1, hdb2] at hconst hrel
  simp only at hconst hrel
  subst hconst; subst hrel; rfl

/-- Transport the base-agreement hypothesis along `SchemaEncoding.castVoc`. -/
public theorem SchemaEncoding.castVoc_hres {SchExt : MatSchema M S} {V₁ V₂ : Vocab arity C}
    (h : V₁ = V₂) {enc : SchemaEncoding SchExt V₁} {encBase : SchemaEncoding Sch Voc}
    (hres : encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
      encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf) :
    encBase.relOf = (enc.castVoc h).relOf ∧ encBase.matOf = (enc.castVoc h).matOf ∧
      encBase.constOf = (enc.castVoc h).constOf ∧ encBase.sizeOf = (enc.castVoc h).sizeOf := by
  subst h; exact hres

private theorem wellTypedFormula_exList_extract {enc : SchemaEncoding Sch Voc}
    (bs : List Var) {φ : FOFormula arity C} {σ : Var → SizeSym S}
    (h : WellTypedFormula enc (FOFormula.exList bs φ) σ) :
    ∃ σ' : Var → SizeSym S, WellTypedFormula enc φ σ' := by
  induction bs generalizing σ with
  | nil => exact ⟨σ, h⟩
  | cons y ys ih =>
    cases h with
    | ex h' _ => exact ih h'

private theorem wellTypedAtoms_of_atomsFormula {enc : SchemaEncoding Sch Voc}
    {as : List (CQAtom arity C)} (hne : as ≠ []) {σ : Var → SizeSym S}
    (h : WellTypedFormula enc (CQ.atomsFormula as) σ) :
    ∀ a ∈ as, WellTypedAtom enc a σ := by
  induction as with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact h
    | cons b bs =>
      cases h with
      | and ha hrest =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact ha
        · exact ih (List.cons_ne_nil b bs) hrest x hmem

private theorem noRepeat_to_selfJoinFree {encBase : SchemaEncoding Sch Voc}
    {mQ : SumMatlangQuery M S Sch} {Q : CQ arity C Voc} (hnr : mQ.NoRepeatMat)
    (hrel : Q.relSymbols = mQ.body.matOccs.map encBase.relOf) : Q.IsSelfJoinFree := by
  have hsub : ∀ {e : SumMatlangExpr M S} {t : MatType S}, e.HasType Sch t →
      ∀ A ∈ e.matOccs, A ∈ Sch.mats := by
    intro e t ht
    induction ht with
    | mat hA =>
      intro A h
      simp only [SumMatlangExpr.matOccs_mat,
        List.mem_singleton] at h
      subst h; exact hA
    | vec _ => intro A h; simp at h
    | trans _ ih => exact ih
    | mul _ _ ih₁ ih₂ =>
      intro A h; rcases List.mem_append.mp h with h | h
      · exact ih₁ A h
      · exact ih₂ A h
    | add _ _ ih₁ ih₂ =>
      intro A h; rcases List.mem_append.mp h with h | h
      · exact ih₁ A h
      · exact ih₂ A h
    | smul _ _ ih₁ ih₂ =>
      intro A h; rcases List.mem_append.mp h with h | h
      · exact ih₁ A h
      · exact ih₂ A h
    | hadamard _ _ ih₁ ih₂ =>
      intro A h; rcases List.mem_append.mp h with h | h
      · exact ih₁ A h
      · exact ih₂ A h
    | sumIter _ _ ih => exact ih
  rw [CQ.IsSelfJoinFree_eq]
  rw [hrel]
  refine List.Nodup.map_on (fun A₁ hA₁ A₂ hA₂ heq => ?_) hnr
  have h1 := encBase.matOf_relOf (hsub mQ.wellTyped A₁ hA₁)
  have h2 := encBase.matOf_relOf (hsub mQ.wellTyped A₂ hA₂)
  rw [heq] at h1; exact h1.symm.trans h2

/-- **Corollary (`cor:langsum-to-cq`)**: Every `conj-MATLANG` query `mQ` over `Sch` is simulated
w.r.t. `enc` (over every `CommSemiring K`) by a well-typed binary `CQ` `Q` over `Voc`, preserving
relation occurrences (hence `NoRepeatMat → IsSelfJoinFree`). -/
public theorem cor_langsum_to_cq (mQ : SumMatlangQuery M S Sch) (hconj : mQ.IsConj)
    {H : R} (hH : H ∉ Voc.rels)
    (enc : SchemaEncoding mQ.extSchema (Voc.extend H))
    (encBase : SchemaEncoding Sch Voc)
    (hres : encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
      encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf)
    (hHmat : enc.matOf H = mQ.head) :
    ∃ (Q : CQ arity C Voc) (hHq : Q.head = H) (τ : Var → SizeSym S),
      Q.IsBinary ∧
      WellTypedQuery (Q := Q.toFOQuery) (enc.castVoc (congrArg Voc.extend hHq.symm)) encBase
        (SchemaEncoding.castVoc_hres _ hres) τ ∧
      Q.relSymbols = mQ.body.matOccs.map encBase.relOf ∧
      (mQ.NoRepeatMat → Q.IsSelfJoinFree) ∧
      (∀ (K : Type) [CommSemiring K],
        Q.toFOQuery.SimulatesMat K mQ (enc.castVoc (congrArg Voc.extend hHq.symm)) encBase) := by
  obtain ⟨Qeq, hHq, τ, hov, hbin, hwg, hwt, hcj, hoccs, _, hheadWt, hsim⟩ :=
    prop_langsum_to_foEq mQ hH enc encBase hHmat
  subst hHq
  obtain ⟨⟨head, hnm, hv, bv, as, ane, aov, hfv⟩, hQh, τ', hbinQ, hwtQ, hheadτ, hrelSyms, _,
    hevalQ⟩ := prop_fo_eq_equiv_conj encBase Qeq hwg (hcj hconj) hov hbin hwt
  dsimp only at hQh; subst hQh
  dsimp only at hheadτ
  let Q : CQ arity C Voc := ⟨Qeq.head, hnm, hv, bv, as, ane, aov, hfv⟩
  refine ⟨Q, rfl, τ', hbinQ, ⟨hwtQ, hheadWt.1, fun h1 => ?_, fun h2 => ?_⟩,
    hrelSyms.trans hoccs, fun hnr => noRepeat_to_selfJoinFree hnr (hrelSyms.trans hoccs),
    fun K _ => ?_⟩
  · simp only [CQ.toFOQuery_head, CQ.toFOQuery_headVars, Q] at h1 ⊢
    have h := hheadWt.2.1 h1; rw [← hheadτ ⟨0, by omega⟩] at h; exact h
  · simp only [CQ.toFOQuery_head, CQ.toFOQuery_headVars, Q] at h2 ⊢
    have h := hheadWt.2.2 h2
    rw [← hheadτ ⟨0, by omega⟩, ← hheadτ ⟨1, by omega⟩] at h; exact h
  · refine simulatesMat_of_head_eq hres fun I d => ?_
    rw [hevalQ K (encBase.toDatabase I) d]
    exact hsim K I d

/-- **Sharp Positive Repair of `prop:langsum-to-fo` (`prop_langsum_to_union_fo`)**: Every
`sum-MATLANG` query `mQ` over `Sch` is simulated (over every `CommSemiring K`) by a nonempty finite
sum (UCQ) of well-typed binary equality-free `CQ`s over `Voc` (repairing literal
`prop:langsum-to-fo`, which fails for a single `FO⁺` query as shown by
`foplus_no_eq_counterexample`). -/
public theorem prop_langsum_to_union_fo (mQ : SumMatlangQuery M S Sch)
    {H : R} (hH : H ∉ Voc.rels)
    (enc : SchemaEncoding mQ.extSchema (Voc.extend H))
    (encBase : SchemaEncoding Sch Voc)
    (hres : encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
      encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf)
    (hHmat : enc.matOf H = mQ.head) :
    ∃ Qs : List (CQ arity C Voc),
      Qs ≠ [] ∧
      (∀ Q ∈ Qs, ∃ (hHq : Q.head = H) (τ : Var → SizeSym S),
        Q.IsBinary ∧
        WellTypedQuery (Q := Q.toFOQuery) (enc.castVoc (congrArg Voc.extend hHq.symm)) encBase
          (SchemaEncoding.castVoc_hres _ hres) τ) ∧
      (∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (d : Fin (arity H) → ℕ+),
        (enc.toDatabase (mQ.eval I)).relVal H (Finset.mem_insert_self _ _) d =
          (Qs.map fun Q =>
            if hHq : Q.head = H then
              Q.toFOQuery.evalHead (encBase.toDatabase I)
                (cast (congrArg (fun r => Fin (arity r) → ℕ+) hHq.symm) d)
            else 0).sum) := by
  classical
  obtain ⟨Qeq, hHq, τ, hov, hbin, hwg, hwt, _, _, _, hheadWt, hsim⟩ :=
    prop_langsum_to_foEq mQ hH enc encBase hHmat
  subst hHq
  have hprops := dnf_props Qeq.safe hwg hov hbin.2 hwt
  have hchoice : ∀ ψ ∈ Qeq.body.dnf,
      ∃ (Q : CQ arity C Voc) (hhead : Q.head = Qeq.head) (τ' : Var → SizeSym S),
        Q.IsBinary ∧
        WellTypedQuery (Q := Q.toFOQuery) (enc.castVoc (congrArg Voc.extend hhead.symm)) encBase
          (SchemaEncoding.castVoc_hres _ hres) τ' ∧
        (∀ (K : Type) [CommSemiring K] (db : Database K Voc) (d : Fin (arity Qeq.head) → ℕ+),
          Q.toFOQuery.evalHead db (cast (congrArg (fun r => Fin (arity r) → ℕ+) hhead.symm) d) =
            if TupleMatchesVars d Qeq.headVars then
              ψ.eval db (valuationOfTuple Qeq.headVars d)
            else 0) := by
    intro ψ hψ
    rcases hprops ψ hψ with ⟨hc, hs, hg, ho, hb, hfv, hw⟩
    let Qψ : FOEqQuery arity C Voc := {
      head := Qeq.head, head_not_mem := Qeq.head_not_mem, headVars := Qeq.headVars
      body := ψ, safe := hs, headVars_eq_freeVars := Qeq.headVars_eq_freeVars.trans hfv.symm }
    obtain ⟨⟨head, hnm, hv, bv, as, ane, aov, hfv'⟩, hQh, τ', hbinQ, hwtQ, hheadτ, _, _,
      hevalQ⟩ := prop_fo_eq_equiv_conj encBase Qψ hg hc ho ⟨hbin.1, hb⟩ hw
    dsimp only at hQh; subst hQh
    dsimp only [Qψ] at hheadτ
    let Q : CQ arity C Voc := ⟨Qeq.head, hnm, hv, bv, as, ane, aov, hfv'⟩
    refine ⟨Q, rfl, τ', hbinQ, ⟨hwtQ, hheadWt.1, fun h1 => ?_, fun h2 => ?_⟩,
      fun K _ db d => hevalQ K db d⟩
    · simp only [CQ.toFOQuery_head, CQ.toFOQuery_headVars, Q] at h1 ⊢
      have h := hheadWt.2.1 h1; rw [← hheadτ ⟨0, by omega⟩] at h; exact h
    · simp only [CQ.toFOQuery_head, CQ.toFOQuery_headVars, Q] at h2 ⊢
      have h := hheadWt.2.2 h2
      rw [← hheadτ ⟨0, by omega⟩, ← hheadτ ⟨1, by omega⟩] at h; exact h
  let Qs : List (CQ arity C Voc) := Qeq.body.dnf.attach.map fun ψ => (hchoice ψ.1 ψ.2).choose
  refine ⟨Qs, by simp [Qs, dnf_nonempty], fun Q hQ => ?_, fun K _ I d => ?_⟩
  · rcases List.mem_map.mp hQ with ⟨ψ, _, rfl⟩
    obtain ⟨hhead, τ', hbinQ, hwtQ, _⟩ := (hchoice ψ.1 ψ.2).choose_spec
    exact ⟨hhead, τ', hbinQ, hwtQ⟩
  · have hsim' : (enc.toDatabase (mQ.eval I)).relVal Qeq.head (Finset.mem_insert_self _ _) d =
        if TupleMatchesVars d Qeq.headVars then
          Qeq.body.eval (encBase.toDatabase I) (valuationOfTuple Qeq.headVars d)
        else 0 := by
      exact hsim K I d
    rw [hsim']
    have hsum_eq : (Qs.map fun Q =>
        if hHq : Q.head = Qeq.head then
          Q.toFOQuery.evalHead (encBase.toDatabase I)
            (cast (congrArg (fun r => Fin (arity r) → ℕ+) hHq.symm) d)
        else 0).sum =
      (Qeq.body.dnf.attach.map fun ψ =>
        if TupleMatchesVars d Qeq.headVars then
          ψ.1.eval (encBase.toDatabase I) (valuationOfTuple Qeq.headVars d)
        else 0).sum := by
      dsimp only [Qs]
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun ψ _ => ?_
      simp only [Function.comp_def]
      obtain ⟨hhead, _, _, _, hev⟩ := (hchoice ψ.1 ψ.2).choose_spec
      simp only [hhead, ↓reduceDIte]
      exact hev K (encBase.toDatabase I) d
    rw [hsum_eq]
    by_cases hm : TupleMatchesVars d Qeq.headVars
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)]
      rw [dnf_eval encBase Qeq.safe hwg hov hbin.2 hwt (encBase.toDatabase I)
        (valuationOfTuple Qeq.headVars d)]
      congr 1
      have hma : ∀ (l : List (FOEqFormula arity C)) (f : FOEqFormula arity C → K),
          l.map f = l.attach.map fun x => f x.1 := by
        intro l f; induction l with
        | nil => rfl
        | cons a rest ih' =>
          rw [List.map_cons, List.attach_cons, List.map_cons, List.map_map]
          exact congrArg (f a :: ·) ih'
      rw [hma]
      refine List.map_congr_left fun ψ _ => ?_
      rw [ite_eq_left_of_eq_true _ _ (eq_true hm)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)]
      symm
      refine List.sum_eq_zero fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨ψ, _, rfl⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hm)]

/-- **Definition (`def:enumeration-suited`)**: A matrix-to-relational schema encoding `enc` on
`mQ.extSchema → Voc.extend H` is *enumeration-suited* for `mQ` if:
1. every input matrix symbol `A ∈ Sch.mats` of scalar type maps to a nullary relation, and every
   non-scalar vector-type `A ∈ Sch.mats` maps to a unary relation; and
2. the head relation `H` is binary (`arity H = 2`). -/
public structure SchemaEncoding.IsEnumerationSuited (mQ : SumMatlangQuery M S Sch)
    {H : R} (enc : SchemaEncoding mQ.extSchema (Voc.extend H))
    (encBase : SchemaEncoding Sch Voc) : Prop where
  /-- Scalar input matrices have nullary encodings. -/
  scalar_nullary : ∀ A ∈ Sch.mats, (Sch.typeOf A).IsScalar → arity (encBase.relOf A) = 0
  /-- Non-scalar vector input matrices have unary encodings. -/
  vector_unary : ∀ A ∈ Sch.mats,
    ¬ (Sch.typeOf A).IsScalar → (Sch.typeOf A).IsVector → arity (encBase.relOf A) = 1
  /-- The output head relation `H` is binary. -/
  head_binary : arity H = 2

/-- **Proposition (`prop:langsum-to-fo-fixDim`)**: If `mQ` is a `conj-MATLANG` query with guarded
dimensions and no repeated matrix symbols, and `enc` is enumeration-suited for `mQ`, then there
exists a well-typed self-join-free binary `CQ` `Q` simulating `mQ` w.r.t. `enc` such that every
uncovered inequality `z ≤ c` with `c ≠ 1` has `z ∉ Q.freeVars`. -/
public theorem prop_langsum_to_fo_fixDim (mQ : SumMatlangQuery M S Sch)
    (hconj : mQ.IsConj) (hguard : mQ.HasGuardedDims) (hnr : mQ.NoRepeatMat)
    {H : R} (hH : H ∉ Voc.rels)
    (enc : SchemaEncoding mQ.extSchema (Voc.extend H))
    (encBase : SchemaEncoding Sch Voc)
    (hres : encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
      encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf)
    (hHmat : enc.matOf H = mQ.head)
    (_hes : enc.IsEnumerationSuited mQ encBase) :
    ∃ (Q : CQ arity C Voc) (hHq : Q.head = H) (τ : Var → SizeSym S),
      Q.IsBinary ∧ Q.IsSelfJoinFree ∧
      WellTypedQuery (Q := Q.toFOQuery) (enc.castVoc (congrArg Voc.extend hHq.symm)) encBase
        (SchemaEncoding.castVoc_hres _ hres) τ ∧
      (∀ z c, CQAtom.le z c ∈ Q.atoms → ¬ Q.IsCoveredVar z → c ≠ .one → z ∉ Q.freeVars) ∧
      (∀ (K : Type) [CommSemiring K],
        Q.toFOQuery.SimulatesMat K mQ (enc.castVoc (congrArg Voc.extend hHq.symm)) encBase) := by
  obtain ⟨Qeq, hHq, τ, hov, hbin, hwg, hwt, hcj, hoccs, hfix, hheadWt, hsim⟩ :=
    prop_langsum_to_foEq mQ hH enc encBase hHmat
  subst hHq
  obtain ⟨⟨head, hnm, hv, bv, as, ane, aov, hfv⟩, hQh, τ', hbinQ, hwtQ, hheadτ, hrelSyms, hfixQ,
    hevalQ⟩ := prop_fo_eq_equiv_conj encBase Qeq hwg (hcj hconj) hov hbin hwt
  dsimp only at hQh; subst hQh
  dsimp only at hheadτ
  let Q : CQ arity C Voc := ⟨Qeq.head, hnm, hv, bv, as, ane, aov, hfv⟩
  obtain ⟨σ, hwtAtomsF⟩ := wellTypedFormula_exList_extract Q.boundVars hwtQ
  have hwtAtoms := wellTypedAtoms_of_atomsFormula Q.atoms_nonempty hwtAtomsF
  have hsjf : Q.IsSelfJoinFree := noRepeat_to_selfJoinFree hnr (hrelSyms.trans hoccs)
  have huncov : ∀ z c, CQAtom.le z c ∈ Q.atoms → ¬ Q.IsCoveredVar z → c ≠ .one →
      z ∉ Q.freeVars := by
    intro z c hzc hnc hcne hzf
    rcases hfixQ (hfix hconj hguard) z hzf with hcov | hle1
    · exact hnc hcov
    · cases hwtAtoms _ hzc with
      | le hc _ hτc =>
        cases hwtAtoms _ hle1 with
        | le _ _ hτ1 =>
          have hsz : encBase.sizeOf c = encBase.sizeOf .one := hτc.symm.trans hτ1
          have hceq : c = .one := by
            rw [← encBase.constOf_sizeOf hc, hsz, encBase.constOf_sizeOf Voc.one_mem]
          exact hcne hceq
  refine ⟨Q, rfl, τ', hbinQ, hsjf, ⟨hwtQ, hheadWt.1, fun h1 => ?_, fun h2 => ?_⟩,
    huncov, fun K _ => ?_⟩
  · simp only [CQ.toFOQuery_head, CQ.toFOQuery_headVars, Q] at h1 ⊢
    have h := hheadWt.2.1 h1; rw [← hheadτ ⟨0, by omega⟩] at h; exact h
  · simp only [CQ.toFOQuery_head, CQ.toFOQuery_headVars, Q] at h2 ⊢
    have h := hheadWt.2.2 h2
    rw [← hheadτ ⟨0, by omega⟩, ← hheadτ ⟨1, by omega⟩] at h; exact h
  · refine simulatesMat_of_head_eq hres fun I d => ?_
    rw [hevalQ K (encBase.toDatabase I) d]
    exact hsim K I d

/-- **Proposition (`prop:conj-matlang-with-x-to-cq-lowerbound`)**: Under the hypotheses of
`prop_langsum_to_fo_fixDim` (a `conj-MATLANG` query with guarded dimensions and no repeated matrix
symbols, and an enumeration-suited encoding `enc`), there exists a well-typed, self-join-free
binary `CQ` `Q` simulating `mQ` w.r.t. `enc` such that:
1. `Q` has no covered inequality of the form `x ≤ 1`, and
2. for every uncovered inequality `y ≤ c` with `c ≠ 1`, `y ∉ Q.freeVars`. -/
public theorem prop_conj_matlang_noRepeat_to_cq (mQ : SumMatlangQuery M S Sch)
    (hconj : mQ.IsConj) (hguard : mQ.HasGuardedDims) (hnr : mQ.NoRepeatMat)
    {H : R} (hH : H ∉ Voc.rels)
    (enc : SchemaEncoding mQ.extSchema (Voc.extend H))
    (encBase : SchemaEncoding Sch Voc)
    (hres : encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
      encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf)
    (hHmat : enc.matOf H = mQ.head)
    (hes : enc.IsEnumerationSuited mQ encBase) :
    ∃ (Q : CQ arity C Voc) (hHq : Q.head = H) (τ : Var → SizeSym S),
      Q.IsBinary ∧ Q.IsSelfJoinFree ∧
      WellTypedQuery (Q := Q.toFOQuery) (enc.castVoc (congrArg Voc.extend hHq.symm)) encBase
        (SchemaEncoding.castVoc_hres _ hres) τ ∧
      (∀ x, CQAtom.le x .one ∈ Q.atoms → ¬ Q.IsCoveredVar x) ∧
      (∀ y c, CQAtom.le y c ∈ Q.atoms → ¬ Q.IsCoveredVar y → c ≠ .one → y ∉ Q.freeVars) ∧
      (∀ (K : Type) [CommSemiring K],
        Q.toFOQuery.SimulatesMat K mQ (enc.castVoc (congrArg Voc.extend hHq.symm)) encBase) := by
  obtain ⟨Q, hHq, τ, hbin, hsjf, hwtQ, huncov, hsim⟩ :=
    prop_langsum_to_fo_fixDim mQ hconj hguard hnr hH enc encBase hres hHmat hes
  subst hHq
  obtain ⟨σ, hwtAtomsF⟩ := wellTypedFormula_exList_extract Q.boundVars hwtQ.body_wt
  have hwtAtoms := wellTypedAtoms_of_atomsFormula Q.atoms_nonempty hwtAtomsF
  refine ⟨Q, rfl, τ, hbin, hsjf, hwtQ, ?_, huncov, hsim⟩
  intro x hx1 ⟨a, ha, hrel, hxa⟩
  have hσx : σ x = .one := by
    cases hwtAtoms _ hx1 with
    | le _ _ hτ => rw [hτ, encBase.sizeOf_one]
  cases a with
  | le _ _ => simp [CQAtom.isRel_eq] at hrel
  | rel r args =>
    rcases Finset.mem_image.mp hxa with ⟨i, _, rfl⟩
    have hi_lt := i.isLt
    cases hwtAtoms _ ha with
    | rel0 _ h0 _ _ _ => omega
    | rel1 hr h1 _ α _ hty h0 =>
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext (show i.val = 0 by omega)
      have hα1 : α = .one := by rw [← h0, ← hi0, hσx]
      have hsc : (Sch.typeOf (encBase.matOf r)).IsScalar := by
        rw [hα1] at hty; rcases hty with h | h <;> exact h
      have har0 := hes.scalar_nullary (encBase.matOf r) (encBase.matOf_mem hr) hsc
      rw [encBase.relOf_matOf hr] at har0
      omega
    | rel2 hr h2 _ _ h0 h1 =>
      have hvec : (Sch.typeOf (encBase.matOf r)).IsVector := by
        by_cases hi0 : i.val = 0
        · have heq : i = ⟨0, by omega⟩ := Fin.ext hi0
          exact Or.inl (by rw [← h0, ← heq, hσx])
        · have hi1 : i = ⟨1, by omega⟩ := Fin.ext (show i.val = 1 by omega)
          exact Or.inr (by rw [← h1, ← hi1, hσx])
      by_cases hsc : (Sch.typeOf (encBase.matOf r)).IsScalar
      · have har0 := hes.scalar_nullary (encBase.matOf r) (encBase.matOf_mem hr) hsc
        rw [encBase.relOf_matOf hr] at har0; omega
      · have har1 := hes.vector_unary (encBase.matOf r) (encBase.matOf_mem hr) hsc hvec
        rw [encBase.relOf_matOf hr] at har1; omega

end DNFAndTranslations

end

end Papers.arxiv_2310_04118

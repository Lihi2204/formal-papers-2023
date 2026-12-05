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

public import Papers.arxiv_2310_04118.RAMTableAlgebra
public import Papers.arxiv_2310_04118.FreeConnexSplit
public import Papers.arxiv_2310_04118.JoinTreeSurgery

import Mathlib.Tactic.Linarith

/-!
# Bag-Indexed `DLTable` Combinators and Rooted-Tree DFS Preorder

This module lifts the raw `Fin k → ℕ+` `URAM` table combinators of `RAMTableAlgebra` to
variable-set (`Finset Var`) bag tables (`BagTable`) and proves the rooted-tree DFS preorder
infrastructure (`dfsPreorder`) used by `FreeConnexPlanEval`:

1. **Canonical variable-list indexing** (`varList`, `restrictTo`, `extendFrom`, `subMap`).
2. **Bag tables & support/cardinality bounds** (`BagTable`, `BagTable.bucket_le_of_supp_sub`,
   `finBox`, `eval_exList_eq_sum_restrict`).
3. **Lifted `URAM` combinators**: `bagScanAtomProg`, `bagProjectAddProg`, `bagProjectIndProg`,
   `bagGuardedJoinProg`.
4. **Rooted-tree DFS preorder** (`treeDescendants_card_lt`, `dfsPreorder`, `mem_dfsPreorder_iff`,
   `dfsPreorder_nodup`, `dfsPreorder_idxOf_lt`, `treeParent`).
-/

namespace Papers.arxiv_2310_04118

public section

variable {K R C : Type*} [CommSemiring K] {arity : R → ℕ}

/-! ## 1. Canonical Variable-List Indexing (`varList`, `restrictTo`, `extendFrom`, `subMap`) -/

/-- Canonical duplicate-free variable list for a bag `S : Finset Var`. -/
@[expose] public noncomputable def varList (S : Finset Var) : List Var := S.toList

public theorem varList_nodup (S : Finset Var) : (varList S).Nodup := Finset.nodup_toList S

public theorem mem_varList {S : Finset Var} {x : Var} : x ∈ varList S ↔ x ∈ S :=
  Finset.mem_toList

public theorem varList_length (S : Finset Var) : (varList S).length = S.card :=
  Finset.length_toList S

/-- Restrict a valuation `ν : Var → ℕ+` to the canonical tuple over `S`. -/
@[expose] public noncomputable def restrictTo (S : Finset Var) (ν : Var → ℕ+) :
    Fin (varList S).length → ℕ+ :=
  fun i => ν (varList S)[i]

/-- Extend a tuple over `S` to a full valuation `Var → ℕ+` (defaulting to `1` outside `S`). -/
@[expose] public noncomputable def extendFrom (S : Finset Var)
    (v : Fin (varList S).length → ℕ+) : Var → ℕ+ :=
  fun x =>
    if hx : x ∈ varList S then v ⟨(varList S).idxOf x, List.idxOf_lt_length_of_mem hx⟩ else 1

public theorem restrictTo_apply (S : Finset Var) (ν : Var → ℕ+) (i : Fin (varList S).length) :
    restrictTo S ν i = ν (varList S)[i] := rfl
public theorem extendFrom_apply (S : Finset Var) (v : Fin (varList S).length → ℕ+) (x : Var) :
    extendFrom S v x =
      if hx : x ∈ varList S then v ⟨(varList S).idxOf x, List.idxOf_lt_length_of_mem hx⟩
      else 1 := rfl

public theorem restrictTo_extendFrom (S : Finset Var) (v : Fin (varList S).length → ℕ+) :
    restrictTo S (extendFrom S v) = v := by
  funext i
  have hmem : (varList S)[i] ∈ varList S := List.getElem_mem i.isLt
  simp only [restrictTo, extendFrom, hmem, ↓reduceDIte]
  congr 1
  exact Fin.ext ((varList_nodup S).idxOf_getElem i.val i.isLt)

public theorem extendFrom_restrictTo_of_mem {S : Finset Var} (ν : Var → ℕ+) {x : Var}
    (hx : x ∈ S) : extendFrom S (restrictTo S ν) x = ν x := by
  have hx' : x ∈ varList S := mem_varList.mpr hx
  simp only [extendFrom, restrictTo, hx', ↓reduceDIte]
  exact congrArg ν (List.getElem_idxOf (List.idxOf_lt_length_of_mem hx'))

public theorem restrictTo_congr {S : Finset Var} {ν₁ ν₂ : Var → ℕ+}
    (h : ∀ x ∈ S, ν₁ x = ν₂ x) : restrictTo S ν₁ = restrictTo S ν₂ :=
  funext fun i => h _ (mem_varList.mp (List.getElem_mem i.isLt))

/-- Coordinate embedding for a subset of bags `S₂ ⊆ S₁`. -/
@[expose] public noncomputable def subMap {S₂ S₁ : Finset Var} (h : S₂ ⊆ S₁) :
    Fin (varList S₂).length → Fin (varList S₁).length :=
  fun i =>
    ⟨(varList S₁).idxOf (varList S₂)[i],
      List.idxOf_lt_length_of_mem (mem_varList.mpr (h (mem_varList.mp (List.getElem_mem i.isLt))))⟩

public theorem varList_subMap {S₂ S₁ : Finset Var} (h : S₂ ⊆ S₁) (i : Fin (varList S₂).length) :
    (varList S₁)[subMap h i] = (varList S₂)[i] := by
  simp [subMap]

public theorem restrictTo_subMap {S₂ S₁ : Finset Var} (h : S₂ ⊆ S₁) (ν : Var → ℕ+) :
    (fun i => restrictTo S₁ ν (subMap h i)) = restrictTo S₂ ν :=
  funext fun i => congrArg ν (varList_subMap h i)

public theorem subMap_inj {S₂ S₁ : Finset Var} (h : S₂ ⊆ S₁) : Function.Injective (subMap h) := by
  intro i₁ i₂ heq
  have h1 : (varList S₂)[i₁] = (varList S₂)[i₂] := by
    rw [← varList_subMap h i₁, ← varList_subMap h i₂]
    exact congrArg (fun k : Fin (varList S₁).length => (varList S₁)[k]) heq
  exact Fin.ext ((varList_nodup S₂).getElem_inj_iff.mp h1)

public theorem extendFrom_subMap {S₂ S₁ : Finset Var} (h : S₂ ⊆ S₁)
    (v : Fin (varList S₁).length → ℕ+) {x : Var} (hx : x ∈ S₂) :
    extendFrom S₂ (fun j => v (subMap h j)) x = extendFrom S₁ v x := by
  have hx₂ : x ∈ varList S₂ := mem_varList.mpr hx
  have hx₁ : x ∈ varList S₁ := mem_varList.mpr (h hx)
  simp only [extendFrom, hx₂, hx₁, ↓reduceDIte]
  congr 1
  apply Fin.ext
  have hget : (varList S₁)[subMap h ⟨(varList S₂).idxOf x, List.idxOf_lt_length_of_mem hx₂⟩] =
      (varList S₁)[(varList S₁).idxOf x]'(List.idxOf_lt_length_of_mem hx₁) := by
    rw [varList_subMap]
    change (varList S₂)[(varList S₂).idxOf x]'(List.idxOf_lt_length_of_mem hx₂) =
      (varList S₁)[(varList S₁).idxOf x]'(List.idxOf_lt_length_of_mem hx₁)
    rw [List.getElem_idxOf, List.getElem_idxOf]
  exact (varList_nodup S₁).getElem_inj_iff.mp hget

/-! ## 2. Bag Tables, Support Bounds, and `FOFormula.exList` Sum Identity -/

/-- Function `f : (Var → ℕ+) → K` depends only on variables in `S`. -/
@[expose] public def DependsOnlyOn (S : Finset Var) (f : (Var → ℕ+) → K) : Prop :=
  ∀ ν₁ ν₂, (∀ x ∈ S, ν₁ x = ν₂ x) → f ν₁ = f ν₂

/-- Function `f : (Var → ℕ+) → K` vanishes whenever any variable in `S` exceeds `M`. -/
@[expose] public def BoundedOn (S : Finset Var) (M : ℕ+) (f : (Var → ℕ+) → K) : Prop :=
  ∀ ν, f ν ≠ 0 → ∀ x ∈ S, ν x ≤ M

/-- A `keyAr = 0` `DLTable` at bank `B` storing a bag function `f` over `S`. -/
@[expose] public def BagTable (B : ℕ) (S : Finset Var) (f : (Var → ℕ+) → K)
    (σ : URAMState K) : Prop :=
  DLInv B 0 (varList S).length (fun _ v => f (extendFrom S v)) σ

public theorem BagTable.frame {B : ℕ} {S : Finset Var} {f : (Var → ℕ+) → K}
    {σ σ' : URAMState K} (h : BagTable B S f σ)
    (hmem : ∀ b, B ≤ b → b < B + dlWidth (varList S).length →
      σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) :
    BagTable B S f σ' :=
  ⟨(Classical.choice h).frame fun b h1 h2 => ⟨(hmem b h1 h2).1.symm, (hmem b h1 h2).2.symm⟩⟩

omit [CommSemiring K] in
public theorem BagTable.eval_restrict {S : Finset Var} {f : (Var → ℕ+) → K}
    (hdep : DependsOnlyOn S f) (ν : Var → ℕ+) :
    f (extendFrom S (restrictTo S ν)) = f ν :=
  hdep _ _ fun _ hx => extendFrom_restrictTo_of_mem ν hx

/-- If every nonzero tuple in `M₂` is the image under `proj` of some nonzero tuple in `M₁`,
then `|buckets M₂| ≤ |buckets M₁|`. -/
public theorem dlRep_bucket_le_of_supp_proj {B₁ B₂ k₁ k₂ : ℕ}
    {M₁ : (Fin 0 → ℕ+) → (Fin k₁ → ℕ+) → K}
    {M₂ : (Fin 0 → ℕ+) → (Fin k₂ → ℕ+) → K}
    {σ₁ σ₂ : URAMState K} (h₁ : DLRep B₁ 0 k₁ M₁ σ₁) (h₂ : DLRep B₂ 0 k₂ M₂ σ₂)
    (proj : (Fin k₁ → ℕ+) → (Fin k₂ → ℕ+))
    (hcov : ∀ v, M₂ Fin.elim0 v ≠ 0 → ∃ u, M₁ Fin.elim0 u ≠ 0 ∧ proj u = v) :
    (h₂.buckets Fin.elim0).length ≤ (h₁.buckets Fin.elim0).length := by
  refine dlRep_bucket_length_le h₂ (h₁.buckets Fin.elim0)
    (fun w => proj (h₁.valOf w)) fun v hv => ?_
  rcases hcov v hv with ⟨u, hu, rfl⟩
  rcases h₁.lookup_nonzero Fin.elim0 u hu with ⟨w, hw, rfl, _⟩
  exact ⟨w, hw, rfl⟩

/-- Finite box `{1, ..., M}^k` as a `Finset (Fin k → ℕ+)`. -/
@[expose] public def finBox (k : ℕ) (M : ℕ+) : Finset (Fin k → ℕ+) :=
  (Finset.univ : Finset (Fin k → Fin M.val)).image fun g i => (g i).val.succPNat

public theorem mem_finBox_iff {k : ℕ} {M : ℕ+} {v : Fin k → ℕ+} :
    v ∈ finBox k M ↔ ∀ i, v i ≤ M := by
  simp only [finBox, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨g, rfl⟩ i
    exact (g i).isLt
  · intro h
    refine ⟨fun i => ⟨(v i).val - 1, ?_⟩, funext fun i => ?_⟩
    · have hp := (v i).pos; have hl : (v i).val ≤ M.val := h i; omega
    · apply PNat.eq
      have hp := (v i).pos
      change (v i).val - 1 + 1 = (v i).val
      omega

/-- Exact identity expressing `FOFormula.exList (S₁ \ S₂).toList φ` as a fiber sum over
`finBox (varList S₁).length db.maxVal` when `φ` is safe, has `φ.freeVars = S₁`, and vanishes
outside `{1, ..., db.maxVal}` on `S₁`. -/
public theorem eval_exList_eq_sum_restrict [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (db : Database K Voc) {φ : FOFormula arity C}
    (hsafe : φ.IsSafe) {S₁ S₂ : Finset Var} (hfv : φ.freeVars = S₁) (hsub : S₂ ⊆ S₁)
    (hbnd : BoundedOn S₁ db.maxVal (φ.eval db)) (ν : Var → ℕ+) :
    (FOFormula.exList (S₁ \ S₂).toList φ).eval db ν =
      ∑ v ∈ finBox (varList S₁).length db.maxVal,
        if (fun j => v (subMap hsub j)) = restrictTo S₂ ν then
          φ.eval db (extendFrom S₁ v)
        else 0 := by
  classical
  have hmain : ∀ (xs : List Var), xs.Nodup → xs.toFinset ⊆ S₁ →
      ∀ (μ : Var → ℕ+),
        (FOFormula.exList xs φ).eval db μ =
          ∑ v ∈ finBox (varList S₁).length db.maxVal,
            if ∀ i : Fin (varList S₁).length, (varList S₁)[i] ∉ xs → v i = μ (varList S₁)[i] then
              φ.eval db (extendFrom S₁ v)
            else 0 := by
    intro xs
    induction xs with
    | nil =>
      intro _ _ μ
      simp only [FOFormula.exList_nil, List.not_mem_nil, not_false_eq_true,
        forall_const]
      by_cases hμ : ∀ i : Fin (varList S₁).length, μ (varList S₁)[i] ≤ db.maxVal
      · have hmem : restrictTo S₁ μ ∈ finBox (varList S₁).length db.maxVal :=
          mem_finBox_iff.mpr hμ
        rw [Finset.sum_eq_single (restrictTo S₁ μ)]
        · have heq : ∀ i, restrictTo S₁ μ i = μ (varList S₁)[i] := fun _ => rfl
          simp only [heq, implies_true, ↓reduceIte]
          exact FOFormula.eval_congr db fun x hx =>
            (extendFrom_restrictTo_of_mem μ (hfv ▸ hx)).symm
        · intro v _ hv
          have hnot : ¬ ∀ i, v i = μ (varList S₁)[i] := fun hall => hv (funext hall)
          simp only [hnot, ↓reduceIte]
        · intro hnot; exact absurd hmem hnot
      · push Not at hμ
        rcases hμ with ⟨i₀, hi₀⟩
        have hzero : φ.eval db μ = 0 := by
          by_contra hne
          exact not_le_of_gt hi₀ (hbnd μ hne _ (mem_varList.mp (List.getElem_mem i₀.isLt)))
        rw [hzero]
        symm
        refine Finset.sum_eq_zero fun v hv => ?_
        have hnot : ¬ ∀ i, v i = μ (varList S₁)[i] := fun hall =>
          not_le_of_gt hi₀ (hall i₀ ▸ mem_finBox_iff.mp hv i₀)
        simp only [hnot, ↓reduceIte]
    | cons x rest ih =>
      intro hnd hxs μ
      rcases List.nodup_cons.mp hnd with ⟨hx_not, hnd'⟩
      have hx_S₁ : x ∈ S₁ := hxs (by simp)
      have hrest_S₁ : rest.toFinset ⊆ S₁ := fun y hy =>
        hxs (List.mem_toFinset.mpr (List.mem_cons_of_mem x (List.mem_toFinset.mp hy)))
      have hx_fv : x ∈ (FOFormula.exList rest φ).freeVars := by
        rw [FOFormula.exList_freeVars, hfv]
        exact Finset.mem_sdiff.mpr ⟨hx_S₁, by simpa [List.mem_toFinset] using hx_not⟩
      have hsafe_rest : (FOFormula.exList rest φ).IsSafe :=
        FOFormula.exList_isSafe hsafe
      rw [FOFormula.exList_cons, FOFormula.eval_ex_eq_sum db hsafe_rest hx_fv μ]
      have hcongr : (∑ d : Fin db.maxVal.val,
            (FOFormula.exList rest φ).eval db (Function.update μ x ⟨d.val + 1, Nat.succ_pos _⟩)) =
          ∑ d : Fin db.maxVal.val,
            ∑ v ∈ finBox (varList S₁).length db.maxVal,
              if ∀ i : Fin (varList S₁).length, (varList S₁)[i] ∉ rest →
                  v i = Function.update μ x d.val.succPNat (varList S₁)[i] then
                φ.eval db (extendFrom S₁ v)
              else 0 := by
        refine Finset.sum_congr rfl fun d _ => ?_
        have hpn : (⟨d.val + 1, Nat.succ_pos _⟩ : ℕ+) = d.val.succPNat := rfl
        rw [hpn]
        exact ih hnd' hrest_S₁ _
      rw [hcongr, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_
      let ix : Fin (varList S₁).length :=
        ⟨(varList S₁).idxOf x, List.idxOf_lt_length_of_mem (mem_varList.mpr hx_S₁)⟩
      have hix_eq : (varList S₁)[ix] = x := List.getElem_idxOf _
      by_cases hcond : ∀ i : Fin (varList S₁).length,
          (varList S₁)[i] ∉ x :: rest → v i = μ (varList S₁)[i]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        have hvx_le : (v ix).val ≤ db.maxVal.val := mem_finBox_iff.mp hv ix
        let d₀ : Fin db.maxVal.val := ⟨(v ix).val - 1, by have := (v ix).pos; omega⟩
        have hd₀_eq : d₀.val.succPNat = v ix := by
          apply PNat.eq; have := (v ix).pos; change (v ix).val - 1 + 1 = (v ix).val; omega
        rw [Finset.sum_eq_single d₀]
        · have hall : ∀ i : Fin (varList S₁).length, (varList S₁)[i] ∉ rest →
              v i = Function.update μ x d₀.val.succPNat (varList S₁)[i] := by
            intro i hi
            by_cases hxi : (varList S₁)[i] = x
            · rw [hxi, Function.update_self, hd₀_eq]
              have hieq : i = ix :=
                Fin.ext ((varList_nodup S₁).getElem_inj_iff.mp (hxi.trans hix_eq.symm))
              rw [hieq]
            · rw [Function.update_of_ne hxi]
              exact hcond i (fun hm => by
                rcases List.mem_cons.mp hm with rfl | hr
                · exact hxi rfl
                · exact hi hr)
          rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
        · intro d _ hd
          have hnot : ¬ ∀ i : Fin (varList S₁).length, (varList S₁)[i] ∉ rest →
              v i = Function.update μ x d.val.succPNat (varList S₁)[i] := by
            intro hall
            have h1 := hall ix (by rw [hix_eq]; exact hx_not)
            rw [hix_eq, Function.update_self] at h1
            apply hd; apply Fin.ext
            have hval := congrArg PNat.val h1
            change (v ix).val = d.val + 1 at hval
            dsimp only [d₀]; omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
        · intro hnot; exact absurd (Finset.mem_univ d₀) hnot
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
        refine Finset.sum_eq_zero fun d _ => ?_
        have hnot : ¬ ∀ i : Fin (varList S₁).length, (varList S₁)[i] ∉ rest →
            v i = Function.update μ x d.val.succPNat (varList S₁)[i] := by
          intro hall; apply hcond; intro i hi
          have hne : (varList S₁)[i] ≠ x := fun h => hi (h ▸ List.mem_cons_self)
          have hnr : (varList S₁)[i] ∉ rest := fun h => hi (List.mem_cons_of_mem x h)
          have h1 := hall i hnr
          rwa [Function.update_of_ne hne] at h1
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  rw [hmain (S₁ \ S₂).toList (Finset.nodup_toList _) (by simp [Finset.sdiff_subset]) ν]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hiff : (∀ i : Fin (varList S₁).length, (varList S₁)[i] ∉ (S₁ \ S₂).toList →
        v i = ν (varList S₁)[i]) ↔
      (fun j => v (subMap hsub j)) = restrictTo S₂ ν := by
    constructor
    · intro h; funext j
      have hm : (varList S₁)[subMap hsub j] ∉ (S₁ \ S₂).toList := by
        rw [varList_subMap, Finset.mem_toList, Finset.mem_sdiff]
        exact fun h1 => h1.2 (mem_varList.mp (List.getElem_mem j.isLt))
      have h1 := h (subMap hsub j) hm
      rw [varList_subMap] at h1
      exact h1
    · intro h i hi
      rw [Finset.mem_toList, Finset.mem_sdiff] at hi
      have hi_S₁ : (varList S₁)[i] ∈ S₁ := mem_varList.mp (List.getElem_mem i.isLt)
      have hi_S₂ : (varList S₁)[i] ∈ S₂ := by by_contra hnot; exact hi ⟨hi_S₁, hnot⟩
      let j : Fin (varList S₂).length :=
        ⟨(varList S₂).idxOf (varList S₁)[i], List.idxOf_lt_length_of_mem (mem_varList.mpr hi_S₂)⟩
      have hget : (varList S₁)[subMap hsub j] = (varList S₁)[i] := by
        rw [varList_subMap]
        exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_varList.mpr hi_S₂))
      have hsm : subMap hsub j = i := Fin.ext ((varList_nodup S₁).getElem_inj_iff.mp hget)
      have hj := congrFun h j
      rw [hsm] at hj
      have hj2 : restrictTo S₂ ν j = ν (varList S₁)[i] := by
        dsimp only [restrictTo, j]
        exact congrArg ν (List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_varList.mpr hi_S₂)))
      exact hj.trans hj2
  simp only [hiff]

/-! ## 3. Lifted `BagTable` `URAM` Combinators -/

/-- `bagScanAtomProg`: scans a relational atom `a = .rel r args` into a `BagTable` at bank `dstB`
over `a.vars`. Writes ONLY banks `[dstB, dstB + dlWidth (varList a.vars).length)`. -/
@[expose] public noncomputable def bagScanAtomProg [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (L : VocLayout Voc) (r : R) (args : Fin (arity r) → Var)
    (dstB : ℕ) : URAMStmt :=
  let S := (CQAtom.rel (C := C) r args).vars
  let ri := L.rels.idxOf r
  let coordOf : Fin (arity r) → Fin (varList S).length := fun j =>
    ⟨(varList S).idxOf (args j),
      List.idxOf_lt_length_of_mem (mem_varList.mpr (by
        simp [S, CQAtom.vars_eq]))⟩
  let firstOf : Fin (varList S).length → Fin (arity r) := fun i =>
    Classical.choose (Finset.mem_image.mp (mem_varList.mp (List.getElem_mem i.isLt) :
      (varList S)[i] ∈ Finset.univ.image args))
  dlScanInputRelProg ri (arity r) (varList S).length coordOf firstOf dstB

public theorem bagScanAtomProg_valid [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (ops : URAMOps K) (L : VocLayout Voc) (r : R) (args : Fin (arity r) → Var) (dstB : ℕ) :
    (bagScanAtomProg L r args dstB).Valid ops :=
  dlScanInputRelProg_valid ops _ _ _ _ _ _

/-- Execution specification of `bagScanAtomProg`: builds
`BagTable dstB a.vars (a.toFormula.eval db)` with bucket length `≤ db.size` in `O(db.size + 1)`. -/
public theorem bagScanAtomProg_exec [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (ops : URAMOps K) (L : VocLayout Voc) (r : R) (hr : r ∈ Voc.rels)
    (args : Fin (arity r) → Var) {dstB : ℕ} (hbank : 10 + L.rels.length ≤ dstB)
    (db : Database K Voc) {σ : URAMState K}
    (hrel : ∃ ts : List (Fin (arity r) → ℕ+), ts.Nodup ∧
      (∀ d, d ∈ ts ↔ db.relVal r hr d ≠ 0) ∧
      σ.nMem 2 (L.rels.idxOf r) = ts.length ∧
      ∀ t : Fin ts.length,
        σ.kMem (10 + L.rels.idxOf r) t.val = db.relVal r hr ts[t] ∧
        ∀ j : Fin (arity r),
          σ.nMem (10 + L.rels.idxOf r) (t.val * arity r + j.val) = (ts[t] j).val)
    (hzero : ∀ b, dstB ≤ b →
      b < dstB + dlWidth (varList (CQAtom.rel (C := C) r args).vars).length →
      ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) :
    let a : CQAtom arity C := .rel r args
    ∃ σ' t, URAMExec ops (bagScanAtomProg L r args dstB) σ σ' t ∧
      t ≤ (6 * arity r + 8 * (varList a.vars).length + 46) * db.size + 6 ∧
      BagTable dstB a.vars (a.toFormula.eval db) σ' ∧
      (∀ hrep : DLRep dstB 0 (varList a.vars).length
          (fun _ v => a.toFormula.eval db (extendFrom a.vars v)) σ',
        (hrep.buckets Fin.elim0).length ≤ db.size) ∧
      (∀ b, b < dstB ∨ dstB + dlWidth (varList a.vars).length ≤ b →
        σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) := by
  classical
  intro a
  rcases hrel with ⟨ts, hnd, hmem, hlen, hstore⟩
  have hri_lt : L.rels.idxOf r < L.rels.length :=
    List.idxOf_lt_length_of_mem ((L.rels_mem r).mpr hr)
  have hts_le : ts.length ≤ db.size := by
    have hcard : ts.length = (db.relVal r hr).support.card := by
      have hset : ts.toFinset = (db.relVal r hr).support := by
        ext d; simp [hmem, Finsupp.mem_support_iff]
      rw [← List.toFinset_card_of_nodup hnd, hset]
    rw [hcard]
    rw [Database.size_eq]
    have hmem_att : (⟨r, hr⟩ : {r // r ∈ Voc.rels}) ∈ Voc.rels.attach := Finset.mem_attach _ _
    have h1 := Finset.single_le_sum (f := fun x : {r // r ∈ Voc.rels} =>
      (arity x.1 + 1) * (db.relVal x.1 x.2).support.card) (fun _ _ => Nat.zero_le _) hmem_att
    have h2 : (db.relVal r hr).support.card ≤ (arity r + 1) * (db.relVal r hr).support.card :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact le_trans h2 (le_trans h1 (Nat.le_add_right _ _))
  let S := a.vars
  let coordOf : Fin (arity r) → Fin (varList S).length := fun j =>
    ⟨(varList S).idxOf (args j),
      List.idxOf_lt_length_of_mem (mem_varList.mpr (by simp [S, a, CQAtom.vars_eq]))⟩
  let firstOf : Fin (varList S).length → Fin (arity r) := fun i =>
    Classical.choose (Finset.mem_image.mp (mem_varList.mp (List.getElem_mem i.isLt) :
      (varList S)[i] ∈ Finset.univ.image args))
  have hfirst : ∀ i : Fin (varList S).length, coordOf (firstOf i) = i := by
    intro i
    have hspec := Classical.choose_spec (Finset.mem_image.mp (mem_varList.mp
      (List.getElem_mem i.isLt) : (varList S)[i] ∈ Finset.univ.image args))
    apply Fin.ext
    change (varList S).idxOf (args (firstOf i)) = i.val
    rw [hspec.2]
    exact (varList_nodup S).idxOf_getElem i.val i.isLt
  have hrep0 : DLRep dstB 0 (varList S).length (fun _ _ => 0) σ := dlRep_empty dstB 0 _ hzero
  rcases dlScanInputRelProg_exec ops hfirst (by omega : 10 + L.rels.idxOf r < dstB)
      hmem hlen hstore hrep0 with ⟨σ', t, hex, ht, hinv, hfr⟩
  have hM_eq : (fun (_ : Fin 0 → ℕ+) (v : Fin (varList S).length → ℕ+) =>
        db.relVal r hr (fun j => v (coordOf j))) =
      (fun _ v => a.toFormula.eval db (extendFrom S v)) := by
    funext _ v
    simp only [a, CQAtom.toFormula_eq, FOFormula.eval_rel,
      hr, ↓reduceDIte]
    congr 1; funext j
    have hmem_j : args j ∈ varList S := mem_varList.mpr (by simp [S, a, CQAtom.vars_eq])
    change v (coordOf j) = extendFrom S v (args j)
    simp only [extendFrom, hmem_j, ↓reduceDIte, coordOf]
  rw [hM_eq] at hinv
  refine ⟨σ', t, hex, ?_, hinv, ?_, hfr⟩
  · have hmul := Nat.mul_le_mul_left (6 * arity r + 8 * (varList a.vars).length + 46) hts_le
    exact le_trans ht (Nat.add_le_add_right hmul 6)
  · intro hrep
    have hlen_le := dlRep_bucket_length_le hrep ts (fun d i => d (firstOf i)) fun v hv => by
      have hne : db.relVal r hr (fun j => v (coordOf j)) ≠ 0 := by
        have := congrFun (congrFun hM_eq Fin.elim0) v; rwa [this]
      refine ⟨fun j => v (coordOf j), (hmem _).mpr hne, funext fun i => ?_⟩
      simp [hfirst i]
    exact le_trans hlen_le hts_le

/-- `bagProjectAddProg srcB dstB hsub`: lifts `dlProjectAddProg` to `BagTable`s. -/
@[expose] public noncomputable def bagProjectAddProg (srcB dstB : ℕ) {S₁ S₂ : Finset Var}
    (hsub : S₂ ⊆ S₁) : URAMStmt :=
  dlProjectAddProg srcB dstB (subMap hsub)

public theorem bagProjectAddProg_valid (ops : URAMOps K) (srcB dstB : ℕ) {S₁ S₂ : Finset Var}
    (hsub : S₂ ⊆ S₁) : (bagProjectAddProg srcB dstB hsub).Valid ops :=
  dlProjectAddProg_valid ops _ _ _

/-- Execution specification of `bagProjectAddProg`: projects a safe `FOFormula` `φ` with
`φ.freeVars = S₁` and support bounded by `db.maxVal` onto `S₂ ⊆ S₁`, yielding
`BagTable dstB S₂ ((FOFormula.exList (S₁ \ S₂).toList φ).eval db)`. -/
public theorem bagProjectAddProg_exec [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (ops : URAMOps K) {srcB dstB : ℕ} {S₁ S₂ : Finset Var} (hsub : S₂ ⊆ S₁)
    (hdisj : srcB + dlWidth (varList S₁).length ≤ dstB ∨
      dstB + dlWidth (varList S₂).length ≤ srcB)
    (db : Database K Voc) {φ : FOFormula arity C} (hsafe : φ.IsSafe) (hfv : φ.freeVars = S₁)
    (hbnd : BoundedOn S₁ db.maxVal (φ.eval db))
    {σ : URAMState K} (hsrc : BagTable srcB S₁ (φ.eval db) σ)
    {N : ℕ} (hcard : ∀ hrep : DLRep srcB 0 (varList S₁).length
        (fun _ v => φ.eval db (extendFrom S₁ v)) σ, (hrep.buckets Fin.elim0).length ≤ N)
    (hzero : ∀ b, dstB ≤ b → b < dstB + dlWidth (varList S₂).length →
      ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) :
    ∃ σ' t, URAMExec ops (bagProjectAddProg srcB dstB hsub) σ σ' t ∧
      t ≤ ((varList S₁).length + 15 * (varList S₂).length + 46) * N + 3 ∧
      BagTable dstB S₂ ((FOFormula.exList (S₁ \ S₂).toList φ).eval db) σ' ∧
      (∀ hrep : DLRep dstB 0 (varList S₂).length
          (fun _ u => (FOFormula.exList (S₁ \ S₂).toList φ).eval db (extendFrom S₂ u)) σ',
        (hrep.buckets Fin.elim0).length ≤ N) ∧
      (∀ b, b < dstB ∨ dstB + dlWidth (varList S₂).length ≤ b →
        σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) := by
  classical
  let hrep₁ := Classical.choice hsrc
  let hrep0 : DLRep dstB 0 (varList S₂).length (fun _ _ => 0) σ := dlRep_empty dstB 0 _ hzero
  rcases dlProjectAddProg_exec ops (subMap hsub) hdisj hrep₁ hrep0 with
    ⟨σ', t, hex, ht, hinv, hfr⟩
  have hM_eq : (fun (_ : Fin 0 → ℕ+) (u : Fin (varList S₂).length → ℕ+) =>
        ((hrep₁.buckets Fin.elim0).map fun w =>
          if (fun j => hrep₁.valOf w (subMap hsub j)) = u then
            φ.eval db (extendFrom S₁ (hrep₁.valOf w))
          else 0).sum) =
      (fun _ u => (FOFormula.exList (S₁ \ S₂).toList φ).eval db (extendFrom S₂ u)) := by
    funext _ u
    rw [dlBucket_proj_sum_eq hrep₁ (subMap hsub) (finBox (varList S₁).length db.maxVal)
      (fun v hv => by
        refine mem_finBox_iff.mpr fun i => ?_
        have h1 := hbnd (extendFrom S₁ v) hv (varList S₁)[i]
          (mem_varList.mp (List.getElem_mem i.isLt))
        have h2 : extendFrom S₁ v (varList S₁)[i] = v i :=
          congrFun (restrictTo_extendFrom S₁ v) i
        rwa [h2] at h1)]
    rw [eval_exList_eq_sum_restrict db hsafe hfv hsub hbnd (extendFrom S₂ u),
      restrictTo_extendFrom]
  rw [hM_eq] at hinv
  refine ⟨σ', t, hex, ?_, hinv, ?_, hfr⟩
  · have hN := hcard hrep₁
    have := Nat.mul_le_mul_left ((varList S₁).length + 15 * (varList S₂).length + 46) hN
    omega
  · intro hrep₂
    have hcov : ∀ u, (FOFormula.exList (S₁ \ S₂).toList φ).eval db (extendFrom S₂ u) ≠ 0 →
        ∃ v, φ.eval db (extendFrom S₁ v) ≠ 0 ∧ (fun j => v (subMap hsub j)) = u := by
      intro u hu
      have hsum := congrFun (congrFun hM_eq Fin.elim0) u
      rw [← hsum] at hu
      by_contra hno
      push Not at hno
      apply hu
      refine List.sum_eq_zero fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
      split_ifs with heq
      · exact absurd (hno (hrep₁.valOf w) (hrep₁.node_sound Fin.elim0 w hw).1) (by simp [heq])
      · rfl
    exact le_trans (dlRep_bucket_le_of_supp_proj hrep₁ hrep₂ (fun v j => v (subMap hsub j)) hcov)
      (hcard hrep₁)

/-- `bagProjectIndProg srcB dstB hsub`: lifts `dlProjectIndProg` to `BagTable`s. -/
@[expose] public noncomputable def bagProjectIndProg (srcB dstB : ℕ) {S₁ S₂ : Finset Var}
    (hsub : S₂ ⊆ S₁) : URAMStmt :=
  dlProjectIndProg srcB dstB (subMap hsub)

public theorem bagProjectIndProg_valid (ops : URAMOps K) (srcB dstB : ℕ) {S₁ S₂ : Finset Var}
    (hsub : S₂ ⊆ S₁) : (bagProjectIndProg srcB dstB hsub).Valid ops :=
  dlProjectIndProg_valid ops _ _ _

/-- Execution specification of `bagProjectIndProg`. -/
public theorem bagProjectIndProg_exec (ops : URAMOps K) {srcB dstB : ℕ} {S₁ S₂ : Finset Var}
    (hsub : S₂ ⊆ S₁)
    (hdisj : srcB + dlWidth (varList S₁).length ≤ dstB ∨
      dstB + dlWidth (varList S₂).length ≤ srcB)
    {f : (Var → ℕ+) → K} (hdep : DependsOnlyOn S₁ f)
    {σ : URAMState K} (hsrc : BagTable srcB S₁ f σ)
    {N : ℕ} (hcard : ∀ hrep : DLRep srcB 0 (varList S₁).length
        (fun _ v => f (extendFrom S₁ v)) σ, (hrep.buckets Fin.elim0).length ≤ N)
    (hzero : ∀ b, dstB ≤ b → b < dstB + dlWidth (varList S₂).length →
      ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) :
    let g : (Var → ℕ+) → K := fun ν =>
      @ite _ (∃ μ : Var → ℕ+, (∀ x ∈ S₂, μ x = ν x) ∧ f μ ≠ 0) (Classical.propDecidable _) 1 0
    ∃ σ' t, URAMExec ops (bagProjectIndProg srcB dstB hsub) σ σ' t ∧
      t ≤ ((varList S₁).length + 8 * (varList S₂).length + 38) * N + 4 ∧
      BagTable dstB S₂ g σ' ∧
      (∀ hrep : DLRep dstB 0 (varList S₂).length
          (fun _ u => g (extendFrom S₂ u)) σ',
        (hrep.buckets Fin.elim0).length ≤ N) ∧
      (∀ b, b < dstB ∨ dstB + dlWidth (varList S₂).length ≤ b →
        σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) := by
  classical
  intro g
  let hrep₁ := Classical.choice hsrc
  let hrep0 : DLRep dstB 0 (varList S₂).length (fun _ _ => 0) σ := dlRep_empty dstB 0 _ hzero
  rcases dlProjectIndProg_exec ops (subMap hsub) hdisj hrep₁ hrep0 with
    ⟨σ', t, hex, ht, hinv, hfr⟩
  have hM_eq : (fun (_ : Fin 0 → ℕ+) (u : Fin (varList S₂).length → ℕ+) =>
        if ∃ v : Fin (varList S₁).length → ℕ+,
            f (extendFrom S₁ v) ≠ 0 ∧ (fun j => v (subMap hsub j)) = u then (1 : K) else 0) =
      (fun _ u => g (extendFrom S₂ u)) := by
    funext _ u
    dsimp only [g]
    have hiff : (∃ v : Fin (varList S₁).length → ℕ+,
          f (extendFrom S₁ v) ≠ 0 ∧ (fun j => v (subMap hsub j)) = u) ↔
        (∃ μ : Var → ℕ+, (∀ x ∈ S₂, μ x = extendFrom S₂ u x) ∧ f μ ≠ 0) := by
      constructor
      · rintro ⟨v, hv, hvu⟩
        refine ⟨extendFrom S₁ v, fun x hx => ?_, hv⟩
        rw [← hvu, extendFrom_subMap hsub v hx]
      · rintro ⟨μ, hμ, hfμ⟩
        refine ⟨restrictTo S₁ μ, ?_, ?_⟩
        · rwa [hdep (extendFrom S₁ (restrictTo S₁ μ)) μ fun x hx =>
            extendFrom_restrictTo_of_mem μ hx]
        · rw [restrictTo_subMap]
          funext j
          have hx : (varList S₂)[j] ∈ S₂ := mem_varList.mp (List.getElem_mem j.isLt)
          rw [restrictTo, hμ _ hx]
          exact congrFun (restrictTo_extendFrom S₂ u) j
    simp only [hiff]
  rw [hM_eq] at hinv
  refine ⟨σ', t, hex, ?_, hinv, ?_, hfr⟩
  · have := Nat.mul_le_mul_left ((varList S₁).length + 8 * (varList S₂).length + 38) (hcard hrep₁)
    omega
  · intro hrep₂
    have hcov : ∀ u, g (extendFrom S₂ u) ≠ 0 →
        ∃ v, f (extendFrom S₁ v) ≠ 0 ∧ (fun j => v (subMap hsub j)) = u := by
      intro u hu
      have h1 := congrFun (congrFun hM_eq Fin.elim0) u
      rw [← h1] at hu
      by_contra hno
      exact hu (by simp [hno])
    exact le_trans (dlRep_bucket_le_of_supp_proj hrep₁ hrep₂ (fun v j => v (subMap hsub j)) hcov)
      (hcard hrep₁)

/-- `bagGuardedJoinProg guardB sideB dstB hsub`: lifts `dlGuardedJoinProg` to `BagTable`s. -/
@[expose] public noncomputable def bagGuardedJoinProg (guardB sideB dstB : ℕ)
    {S₁ S₂ : Finset Var} (hsub : S₂ ⊆ S₁) : URAMStmt :=
  dlGuardedJoinProg guardB sideB dstB (subMap hsub)

public theorem bagGuardedJoinProg_valid (ops : URAMOps K) (guardB sideB dstB : ℕ)
    {S₁ S₂ : Finset Var} (hsub : S₂ ⊆ S₁) :
    (bagGuardedJoinProg guardB sideB dstB hsub).Valid ops :=
  dlGuardedJoinProg_valid ops _ _ _ _

/-- Execution specification of `bagGuardedJoinProg`: multiplies `f₁` (over `S₁`) by `f₂`
(over `S₂ ⊆ S₁`), preserving the bucket-length bound `≤ N`. -/
public theorem bagGuardedJoinProg_exec (ops : URAMOps K) {guardB sideB dstB : ℕ}
    {S₁ S₂ : Finset Var} (hsub : S₂ ⊆ S₁)
    (hdisjG : guardB + dlWidth (varList S₁).length ≤ dstB ∨
      dstB + dlWidth (varList S₁).length ≤ guardB)
    (hdisjS : sideB + dlWidth (varList S₂).length ≤ dstB ∨
      dstB + dlWidth (varList S₁).length ≤ sideB)
    {f₁ f₂ : (Var → ℕ+) → K} (hdep₂ : DependsOnlyOn S₂ f₂)
    {σ : URAMState K} (hG : BagTable guardB S₁ f₁ σ) (hS : BagTable sideB S₂ f₂ σ)
    {N : ℕ} (hcard : ∀ hrep : DLRep guardB 0 (varList S₁).length
        (fun _ v => f₁ (extendFrom S₁ v)) σ, (hrep.buckets Fin.elim0).length ≤ N)
    (hzero : ∀ b, dstB ≤ b → b < dstB + dlWidth (varList S₁).length →
      ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) :
    ∃ σ' t, URAMExec ops (bagGuardedJoinProg guardB sideB dstB hsub) σ σ' t ∧
      t ≤ (9 * (varList S₁).length + 7 * (varList S₂).length + 48) * N + 3 ∧
      BagTable dstB S₁ (fun ν => f₁ ν * f₂ ν) σ' ∧
      (∀ hrep : DLRep dstB 0 (varList S₁).length
          (fun _ v => f₁ (extendFrom S₁ v) * f₂ (extendFrom S₁ v)) σ',
        (hrep.buckets Fin.elim0).length ≤ N) ∧
      (∀ b, b < dstB ∨ dstB + dlWidth (varList S₁).length ≤ b →
        σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) := by
  let hrepG := Classical.choice hG
  let hrepS := Classical.choice hS
  let hrep0 : DLRep dstB 0 (varList S₁).length (fun _ _ => 0) σ := dlRep_empty dstB 0 _ hzero
  rcases dlGuardedJoinProg_exec ops (subMap hsub) hdisjG hdisjS hrepG hrepS hrep0 with
    ⟨σ', t, hex, ht, hinv, hfr⟩
  have hM_eq : (fun (_ : Fin 0 → ℕ+) (v : Fin (varList S₁).length → ℕ+) =>
        f₁ (extendFrom S₁ v) * f₂ (extendFrom S₂ (fun j => v (subMap hsub j)))) =
      (fun _ v => f₁ (extendFrom S₁ v) * f₂ (extendFrom S₁ v)) := by
    funext _ v
    congr 1
    exact hdep₂ _ _ fun x hx => extendFrom_subMap hsub v hx
  rw [hM_eq] at hinv
  refine ⟨σ', t, hex, ?_, hinv, ?_, hfr⟩
  · have := Nat.mul_le_mul_left (9 * (varList S₁).length + 7 * (varList S₂).length + 48)
      (hcard hrepG)
    omega
  · intro hrep₂
    have hcov : ∀ v, f₁ (extendFrom S₁ v) * f₂ (extendFrom S₁ v) ≠ 0 →
        ∃ u, f₁ (extendFrom S₁ u) ≠ 0 ∧ u = v := fun v hv =>
      ⟨v, fun h0 => hv (by rw [h0, zero_mul]), rfl⟩
    exact le_trans (dlRep_bucket_le_of_supp_proj hrepG hrep₂ id hcov) (hcard hrepG)

/-! ## 4. Rooted-Tree DFS Preorder (`dfsPreorder`) -/

section RootedTreeOrder

variable {V : Type*} [Fintype V]

/-- Characterization of `treeDescendants` membership avoiding `DecidableEq` instance mismatches. -/
public theorem mem_treeDescendants {T : SimpleGraph V} (hT : T.IsTree) (r u w : V) :
    w ∈ treeDescendants hT r u ↔ u ∈ (treePath hT r w).1.support := by
  simp [treeDescendants_eq]

/-- Transitivity of `treeDescendants`. -/
public theorem treeDescendants_trans {T : SimpleGraph V} (hT : T.IsTree) (r v u w : V)
    (huv : u ∈ treeDescendants hT r v) (hwu : w ∈ treeDescendants hT r u) :
    w ∈ treeDescendants hT r v := by
  classical
  have hu_w : u ∈ (treePath hT r w).1.support := (mem_treeDescendants hT r u w).mp hwu
  have hv_u : v ∈ (treePath hT r u).1.support := (mem_treeDescendants hT r v u).mp huv
  have hp_u : (treePath hT r u).1 = (treePath hT r w).1.takeUntil u hu_w :=
    congrArg Subtype.val (treePath_unique hT ⟨_, (treePath hT r w).2.takeUntil hu_w⟩).symm
  rw [hp_u] at hv_u
  exact (mem_treeDescendants hT r v w).mpr
    (SimpleGraph.Walk.support_takeUntil_subset_support _ hu_w hv_u)

/-- Every child `v` of `u` in a rooted tree has strictly fewer descendants than `u`. -/
public theorem treeDescendants_card_lt {T : SimpleGraph V} (hT : T.IsTree) (r u v : V)
    (hv : v ∈ treeChildren hT r u) :
    (treeDescendants hT r v).card < (treeDescendants hT r u).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro w hw
    exact (mem_treeDescendants_iff hT r u w).mpr (Or.inr ⟨v, hv, hw⟩)
  · intro heq
    have hu : u ∈ treeDescendants hT r v := heq ▸ mem_treeDescendants_self hT r u
    exact (treeDescendants_child_props hT r u).1 v hv hu

/-- Every vertex in a tree rooted at `r` is a descendant of `r`. -/
public theorem treeDescendants_root {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    treeDescendants hT r r = Finset.univ := by
  ext w
  simp [treeDescendants_eq, SimpleGraph.Walk.start_mem_support]

/-- Every non-root vertex `w ≠ r` in a rooted tree has a unique parent `p`. -/
public theorem exists_unique_treeParent {T : SimpleGraph V} (hT : T.IsTree) (r w : V)
    (hw : w ≠ r) : ∃! p : V, w ∈ treeChildren hT r p := by
  have hmem : w ∈ treeDescendants hT r r := by rw [treeDescendants_root]; exact Finset.mem_univ w
  have hex : ∃ p : V, w ∈ treeChildren hT r p := by
    have haux : ∀ (u : V), w ∈ treeDescendants hT r u → w ≠ u →
        ∃ p : V, w ∈ treeChildren hT r p := by
      intro u
      induction hsz : (treeDescendants hT r u).card using Nat.strong_induction_on
        generalizing u with
      | _ n ih =>
        intro hwu hne
        rcases (mem_treeDescendants_iff hT r u w).mp hwu with rfl | ⟨v, hv, hwv⟩
        · exact absurd rfl hne
        · by_cases hwv_eq : w = v
          · exact ⟨u, hwv_eq ▸ hv⟩
          · exact ih _ (hsz ▸ treeDescendants_card_lt hT r u v hv) v rfl hwv hwv_eq
    exact haux r hmem hw
  rcases hex with ⟨p, hp⟩
  refine ⟨p, hp, fun p' hp' => ?_⟩
  have h1 := path_child_eq hT r p w hp
  have h2 := path_child_eq hT r p' w hp'
  have hsup : (treePath hT r p).1.support ++ [w] = (treePath hT r p').1.support ++ [w] := by
    rw [← SimpleGraph.Walk.support_concat (treePath hT r p).1 (mem_treeChildren.mp hp).1,
      ← SimpleGraph.Walk.support_concat (treePath hT r p').1 (mem_treeChildren.mp hp').1,
      ← h1, ← h2]
  have hsup' := List.append_inj_left' hsup rfl
  have hp_last : ((treePath hT r p).1.support).getLast? = some p := by
    simp [List.getLast?_eq_getLast_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
  have hp'_last : ((treePath hT r p').1.support).getLast? = some p' := by
    simp [List.getLast?_eq_getLast_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
  have heq_opt : some p' = some p := by rw [← hp'_last, ← hsup', hp_last]
  exact Option.some.inj heq_opt

/-- Unique parent of a non-root vertex `w ≠ r` in a rooted tree `T`. -/
@[expose] public noncomputable def treeParent {T : SimpleGraph V} (hT : T.IsTree) (r w : V)
    (hw : w ≠ r) : V :=
  (exists_unique_treeParent hT r w hw).choose

public theorem mem_treeChildren_treeParent {T : SimpleGraph V} (hT : T.IsTree) (r w : V)
    (hw : w ≠ r) : w ∈ treeChildren hT r (treeParent hT r w hw) :=
  (exists_unique_treeParent hT r w hw).choose_spec.1

/-- DFS preorder traversal of the subtree rooted at `u` in a finite tree `T` rooted at `r`. -/
@[expose] public noncomputable def dfsPreorder {T : SimpleGraph V} (hT : T.IsTree) (r u : V) :
    List V :=
  u :: ((treeChildren hT r u).toList.attach.flatMap fun ⟨v, hv⟩ =>
    have : (treeDescendants hT r v).card < (treeDescendants hT r u).card :=
      treeDescendants_card_lt hT r u v (Finset.mem_toList.mp hv)
    dfsPreorder hT r v)
termination_by (treeDescendants hT r u).card

public theorem mem_dfsPreorder_iff {T : SimpleGraph V} (hT : T.IsTree) (r u w : V) :
    w ∈ dfsPreorder hT r u ↔ w ∈ treeDescendants hT r u := by
  unfold dfsPreorder
  rw [List.mem_cons, List.mem_flatMap, mem_treeDescendants_iff hT r u w]
  constructor
  · rintro (rfl | ⟨⟨v, hv⟩, _, hw⟩)
    · exact Or.inl rfl
    · have hv' : v ∈ treeChildren hT r u := Finset.mem_toList.mp hv
      have : (treeDescendants hT r v).card < (treeDescendants hT r u).card :=
        treeDescendants_card_lt hT r u v hv'
      exact Or.inr ⟨v, hv', (mem_dfsPreorder_iff hT r v w).mp hw⟩
  · rintro (rfl | ⟨v, hv, hw⟩)
    · exact Or.inl rfl
    · have hv' : v ∈ (treeChildren hT r u).toList := Finset.mem_toList.mpr hv
      have : (treeDescendants hT r v).card < (treeDescendants hT r u).card :=
        treeDescendants_card_lt hT r u v hv
      exact Or.inr ⟨⟨v, hv'⟩, List.mem_attach _ _, (mem_dfsPreorder_iff hT r v w).mpr hw⟩
termination_by (treeDescendants hT r u).card

public theorem dfsPreorder_nodup {T : SimpleGraph V} (hT : T.IsTree) (r u : V) :
    (dfsPreorder hT r u).Nodup := by
  unfold dfsPreorder
  rw [List.nodup_cons]
  refine ⟨?_, ?_⟩
  · intro hu
    rcases List.mem_flatMap.mp hu with ⟨⟨v, hv⟩, _, huv⟩
    have hv' : v ∈ treeChildren hT r u := Finset.mem_toList.mp hv
    have : (treeDescendants hT r v).card < (treeDescendants hT r u).card :=
      treeDescendants_card_lt hT r u v hv'
    exact (treeDescendants_child_props hT r u).1 v hv' ((mem_dfsPreorder_iff hT r v u).mp huv)
  · rw [List.nodup_flatMap]
    refine ⟨fun ⟨v, hv⟩ _ => ?_, ?_⟩
    · have : (treeDescendants hT r v).card < (treeDescendants hT r u).card :=
        treeDescendants_card_lt hT r u v (Finset.mem_toList.mp hv)
      exact dfsPreorder_nodup hT r v
    · refine List.Nodup.pairwise_of_forall_ne (List.nodup_attach.mpr (Finset.nodup_toList _)) ?_
      intro ⟨v₁, hv₁⟩ _ ⟨v₂, hv₂⟩ _ hne w hw₁ hw₂
      have hv₁' : v₁ ∈ treeChildren hT r u := Finset.mem_toList.mp hv₁
      have hv₂' : v₂ ∈ treeChildren hT r u := Finset.mem_toList.mp hv₂
      have hne' : v₁ ≠ v₂ := fun h => hne (Subtype.ext h)
      exact Finset.disjoint_left.mp ((treeDescendants_child_props hT r u).2 v₁ hv₁' v₂ hv₂' hne')
        ((mem_dfsPreorder_iff hT r v₁ w).mp hw₁) ((mem_dfsPreorder_iff hT r v₂ w).mp hw₂)
termination_by (treeDescendants hT r u).card

public theorem dfsPreorder_length {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    (dfsPreorder hT r r).length = Fintype.card V := by
  classical
  have hset : (dfsPreorder hT r r).toFinset = Finset.univ := by
    ext w
    rw [List.mem_toFinset, mem_dfsPreorder_iff, treeDescendants_root]
  rw [← List.toFinset_card_of_nodup (dfsPreorder_nodup hT r r), hset, Finset.card_univ]

public theorem dfsPreorder_head {T : SimpleGraph V} (hT : T.IsTree) (r u : V) :
    (dfsPreorder hT r u).head? = some u := by
  unfold dfsPreorder; rfl

variable [DecidableEq V]

/-- If `w ∈ treeDescendants hT r u` and `w ≠ u`, then `u` precedes `w` in `dfsPreorder hT r a`
for every ancestor `a` with `u ∈ treeDescendants hT r a`. -/
public theorem dfsPreorder_idxOf_lt {T : SimpleGraph V} (hT : T.IsTree) (r a u w : V)
    (hua : u ∈ treeDescendants hT r a) (hwu : w ∈ treeDescendants hT r u) (hne : w ≠ u) :
    (dfsPreorder hT r a).idxOf u < (dfsPreorder hT r a).idxOf w := by
  unfold dfsPreorder
  by_cases hau : a = u
  · subst hau
    rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hne.symm]
    exact Nat.zero_lt_succ _
  · rcases (mem_treeDescendants_iff hT r a u).mp hua with rfl | ⟨v, hv, huv⟩
    · exact absurd rfl hau
    · have hwv : w ∈ treeDescendants hT r v := treeDescendants_trans hT r v u w huv hwu
      have hwa : a ≠ w := fun h => (treeDescendants_child_props hT r a).1 v hv (h ▸ hwv)
      rw [List.idxOf_cons_ne _ hau, List.idxOf_cons_ne _ hwa]
      refine Nat.succ_lt_succ ?_
      have _hcard_v : (treeDescendants hT r v).card < (treeDescendants hT r a).card :=
        treeDescendants_card_lt hT r a v hv
      have hih : (dfsPreorder hT r v).idxOf u < (dfsPreorder hT r v).idxOf w :=
        dfsPreorder_idxOf_lt hT r v u w huv hwu hne
      let L := (treeChildren hT r a).toList.attach
      let f : {x // x ∈ (treeChildren hT r a).toList} → List V := fun ⟨x, _⟩ =>
        dfsPreorder hT r x
      have hv_L : (⟨v, Finset.mem_toList.mpr hv⟩ : {x // x ∈ (treeChildren hT r a).toList}) ∈ L :=
        List.mem_attach _ _
      have hu_v : u ∈ dfsPreorder hT r v := (mem_dfsPreorder_iff hT r v u).mpr huv
      have hw_v : w ∈ dfsPreorder hT r v := (mem_dfsPreorder_iff hT r v w).mpr hwv
      have hflat : ∀ (xs : List {x // x ∈ (treeChildren hT r a).toList}),
          ⟨v, Finset.mem_toList.mpr hv⟩ ∈ xs →
          (∀ y ∈ xs, y.1 ≠ v → u ∉ f y ∧ w ∉ f y) →
          (xs.flatMap f).idxOf u < (xs.flatMap f).idxOf w := by
        intro xs
        induction xs with
        | nil => intro h; nomatch h
        | cons y ys ih_xs =>
          intro hmem hdisj
          rw [List.flatMap_cons]
          by_cases hyv : y.1 = v
          · have hfy : f y = dfsPreorder hT r v := by
              cases y; dsimp at hyv; subst hyv; rfl
            rw [hfy, List.idxOf_append_of_mem hu_v, List.idxOf_append_of_mem hw_v]
            exact hih
          · have hnot := hdisj y List.mem_cons_self hyv
            have hmem' : ⟨v, Finset.mem_toList.mpr hv⟩ ∈ ys := by
              rcases List.mem_cons.mp hmem with heq | hy'
              · exact absurd (congrArg Subtype.val heq).symm hyv
              · exact hy'
            rw [List.idxOf_append_of_notMem hnot.1, List.idxOf_append_of_notMem hnot.2]
            exact Nat.add_lt_add_left
              (ih_xs hmem' fun z hz => hdisj z (List.mem_cons_of_mem _ hz)) _
      exact hflat L hv_L fun ⟨y, hy⟩ _ hne_y => by
        have hdisj :=
          (treeDescendants_child_props hT r a).2 y (Finset.mem_toList.mp hy) v hv hne_y
        exact ⟨fun hu_y => Finset.disjoint_left.mp hdisj
            ((mem_dfsPreorder_iff hT r y u).mp hu_y) huv,
          fun hw_y => Finset.disjoint_left.mp hdisj
            ((mem_dfsPreorder_iff hT r y w).mp hw_y) hwv⟩
termination_by (treeDescendants hT r a).card

/-- In a join tree rooted at `r`, if a variable `z` appears in `bags w` (`w ≠ r`) and in `bags u`
for some vertex `u` preceding `w` in DFS preorder, then `z ∈ bags (treeParent hT r w hw)`! -/
public theorem joinTree_mem_parent_of_earlier {bags : V → Finset Var} {T : SimpleGraph V}
    (hjt : IsJoinTreeOn bags T) (r u w : V) (hw : w ≠ r)
    (hbefore : (dfsPreorder hjt.1 r r).idxOf u < (dfsPreorder hjt.1 r r).idxOf w)
    {z : Var} (hzu : z ∈ bags u) (hzw : z ∈ bags w) :
    z ∈ bags (treeParent hjt.1 r w hw) := by
  let p := treeParent hjt.1 r w hw
  have hp : w ∈ treeChildren hjt.1 r p := mem_treeChildren_treeParent hjt.1 r w hw
  have hu_not_desc : u ∉ treeDescendants hjt.1 r w := by
    intro huw
    by_cases hu_eq : u = w
    · subst hu_eq; exact Nat.lt_irrefl _ hbefore
    · have hlt := dfsPreorder_idxOf_lt hjt.1 r r w u
        (by rw [treeDescendants_root]; exact Finset.mem_univ _) huw hu_eq
      omega
  rcases tree_median hjt.1 r u w with ⟨m, hm_ru, hm_rw, hm_uw⟩
  have hpw := path_child_eq hjt.1 r p w hp
  have hm_ne_w : m ≠ w := by
    intro hmw; subst hmw
    exact hu_not_desc ((mem_treeDescendants hjt.1 r m u).mpr hm_ru)
  have hm_in_rp : m ∈ (treePath hjt.1 r p).1.support := by
    rw [hpw, SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hm_rw
    exact hm_rw.resolve_right hm_ne_w
  have hp_in_pw : p ∈ (treePath hjt.1 u w).1.support := by
    let pm := (treePath hjt.1 r p).1.dropUntil m hm_in_rp
    have hpm_path : pm.IsPath := (treePath hjt.1 r p).2.dropUntil hm_in_rp
    have hw_not_pm : w ∉ pm.support := by
      intro hw_in
      have hw_rp : w ∈ (treePath hjt.1 r p).1.support :=
        SimpleGraph.Walk.support_dropUntil_subset_support _ hm_in_rp hw_in
      have hnod := (treePath hjt.1 r w).2.support_nodup
      rw [hpw, SimpleGraph.Walk.support_concat, List.nodup_append] at hnod
      exact hnod.2.2 w hw_rp w (by simp) rfl
    have hmw_path : (pm.concat (mem_treeChildren.mp hp).1).IsPath :=
      hpm_path.concat hw_not_pm (mem_treeChildren.mp hp).1
    have hmw_eq : (treePath hjt.1 m w).1 = pm.concat (mem_treeChildren.mp hp).1 :=
      congrArg Subtype.val (treePath_unique hjt.1 ⟨_, hmw_path⟩).symm
    have hp_in_mw : p ∈ (treePath hjt.1 m w).1.support := by
      rw [hmw_eq, SimpleGraph.Walk.support_concat, List.mem_append]
      exact Or.inl (SimpleGraph.Walk.end_mem_support _)
    have hdrop_eq : (treePath hjt.1 u w).1.dropUntil m hm_uw = (treePath hjt.1 m w).1 :=
      congrArg Subtype.val (treePath_unique hjt.1 ⟨_, (treePath hjt.1 u w).2.dropUntil hm_uw⟩)
    rw [← hdrop_eq] at hp_in_mw
    exact SimpleGraph.Walk.support_dropUntil_subset_support _ hm_uw hp_in_mw
  exact hjt.mem_of_mem_path hzu hzw (treePath hjt.1 u w) p hp_in_pw

end RootedTreeOrder

end

end Papers.arxiv_2310_04118

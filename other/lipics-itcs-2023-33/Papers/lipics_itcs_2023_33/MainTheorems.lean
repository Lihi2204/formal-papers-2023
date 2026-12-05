module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadev Chattopadhyay, Nikhil S. Mande,
   Swagato Sanyal, and Suhail Sherif, "Lifting to Parity Decision Trees via Stifling",
   lipics-itcs-2023-33, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.33. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_33.Remark20AndNonAdapt
import CslibFrontier.Computability.DecisionTree.Parity
import Mathlib.Data.Fintype.BigOperators

/-!
# Main Lifting Theorems and Gadget Applications

This module proves the headline lifting theorems and gadget claims from "Lifting to Parity Decision
Trees via Stifling" (`lipics-itcs-2023-33`, DOI: `10.4230/LIPIcs.ITCS.2023.33`):

* `Papers.lipics_itcs_2023_33.theorem2`, `theorem2_fin`: `2 ^ (DT(f) * k) ≤ PDTsize(f ∘ g)`
  (`Theorem 2`).
* `Papers.lipics_itcs_2023_33.theorem3`, `theorem3_fin`: `DT(f) * k ≤ sDT(f ∘ g)` (`Theorem 3`).
* `Papers.lipics_itcs_2023_33.theorem4`, `theorem4_fin`: `DT(f) * k ≤ PDT(f ∘ g)` (`Theorem 4`).
* `Papers.lipics_itcs_2023_33.remark20`, `remark20_fin`: `DT(f) * k + 1 ≤ PDT(f ∘ g)` when
  `0 < DT(f)` (`Remark 20`).
* `Papers.lipics_itcs_2023_33.theorem21`, `theorem21_fin`: `NADT(f) * k ≤ NAPDT(f ∘ g)`
  (`Theorem 21`).
* `Papers.lipics_itcs_2023_33.claim7_indGadget`, `claim8_ipGadget`, `remark25_indGadget`,
  `remark25_ipGadget`, `claim26_not_stifled`, `claim26_majGadget`: stifling bounds for `IND_m`,
  `IP_m`, and `MAJ_n` (`Claims 7, 8, 26` and `Remark 25`).
* `Papers.lipics_itcs_2023_33.corollary10`, `corollary11`, `dtDepth_parity`,
  `pdtDepth_parity_ind_le`: lifting corollaries for `IND_m` and `IP_m` and tightness on
  `⊕_n ∘ IND_m` (`Corollaries 10 and 11`).
-/

public section

namespace Papers.lipics_itcs_2023_33

open Cslib Cslib.BitString Finset

/-! ### Equivalence and Representation Transfer Helpers -/

private theorem stifled_equiv_right {κ₁ κ₂ : Type*} (e : κ₁ ≃ κ₂) {k : ℕ}
    {g : (κ₁ → Bool) → Bool} (hg : Stifled k g) :
    Stifled k (fun z : κ₂ → Bool => g (fun i => z (e i))) := by
  classical
  intro S hS b
  let S₁ : Finset κ₁ := S.preimage e e.injective.injOn
  have hS₁ : S₁.card ≤ k := by
    calc
      S₁.card = (S₁.image e).card := (Finset.card_image_of_injective _ e.injective).symm
      _ ≤ S.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun _ hi =>
        Finset.mem_preimage.mp hi)
      _ ≤ k := hS
  obtain ⟨z₁, hz₁⟩ := hg S₁ hS₁ b
  refine ⟨fun j => z₁ (e.symm j), fun x hx => ?_⟩
  refine hz₁ (fun i => x (e i)) fun i hi => ?_
  have hei : e i ∉ S := fun h => hi (Finset.mem_preimage.mpr h)
  simpa using hx (e i) hei

private theorem composeRel_total {ι κ R : Type*} {f : (ι → Bool) → R → Prop}
    (hf : ∀ x, ∃ r, f x r) (g : (κ → Bool) → Bool) :
    ∀ y, ∃ r, composeRel f g y r :=
  fun y => hf (fun i => g (fun j => y (i, j)))

private theorem composeRelFin_total {n m : ℕ} {R : Type*} {f : BitString n → R → Prop}
    (hf : ∀ x, ∃ r, f x r) (g : BitString m → Bool) :
    ∀ y, ∃ r, composeRelFin f g y r :=
  fun y => hf (fun i => g (BitString.block y i))

private theorem dtDepth_comap {ι₁ ι₂ R : Type*} [Finite ι₁]
    (e : ι₁ ≃ ι₂) {f : (ι₁ → Bool) → R → Prop} (hf : ∀ x, ∃ r, f x r) :
    dtDepth (fun x' : ι₂ → Bool => f (fun i => x' (e i))) ≤ dtDepth f := by
  obtain ⟨t, ht, hd⟩ := exists_dt_depth_eq hf
  rw [← hd]
  refine (dtDepth_le_depth (t := t.mapQueries e) fun x' => ?_).trans_eq (by simp)
  simpa [DecisionTree.eval_mapQueries, Function.comp_def] using ht (fun i => x' (e i))

private theorem dtDepth_congr_equiv {ι₁ ι₂ R : Type*} [Finite ι₁] [Finite ι₂]
    (e : ι₁ ≃ ι₂) {f : (ι₁ → Bool) → R → Prop} (hf : ∀ x, ∃ r, f x r) :
    dtDepth (fun x' : ι₂ → Bool => f (fun i => x' (e i))) = dtDepth f := by
  refine le_antisymm (dtDepth_comap e hf) ?_
  have h := dtDepth_comap e.symm (f := fun x' : ι₂ → Bool => f (fun i => x' (e i)))
    (fun x' => hf _)
  simpa using h

private theorem nadtDepth_comap {ι₁ ι₂ R : Type*} [Finite ι₁]
    (e : ι₁ ≃ ι₂) {f : (ι₁ → Bool) → R → Prop} (hf : ∀ x, ∃ r, f x r) :
    nadtDepth (fun x' : ι₂ → Bool => f (fun i => x' (e i))) ≤ nadtDepth f := by
  classical
  obtain ⟨t, ht, hd⟩ := exists_nadt_depth_eq hf
  let t' : NonAdaptiveDT ι₂ R :=
    { queries := t.queries.image e
      out := fun v => t.out fun i => v ⟨e i.1, Finset.mem_image_of_mem e i.2⟩ }
  have ht' : t'.ComputesRel (fun x' : ι₂ → Bool => f (fun i => x' (e i))) := fun x' =>
    ht (fun i => x' (e i))
  exact (nadtDepth_le_card ht').trans ((Finset.card_image_le).trans_eq hd)

private theorem nadtDepth_congr_equiv {ι₁ ι₂ R : Type*} [Finite ι₁] [Finite ι₂]
    (e : ι₁ ≃ ι₂) {f : (ι₁ → Bool) → R → Prop} (hf : ∀ x, ∃ r, f x r) :
    nadtDepth (fun x' : ι₂ → Bool => f (fun i => x' (e i))) = nadtDepth f := by
  refine le_antisymm (nadtDepth_comap e hf) ?_
  have h := nadtDepth_comap e.symm (f := fun x' : ι₂ → Bool => f (fun i => x' (e i)))
    (fun x' => hf _)
  simpa using h

private def pdtComap {α β R : Type*} (e : α ≃ β) (t : ParityDecisionTree α R) :
    ParityDecisionTree β R :=
  t.mapQueries (fun P j => P (e.symm j))

private theorem pdtEval_pdtComap {α β R : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (t : ParityDecisionTree α R) (y : β → Bool) :
    pdtEval (pdtComap e t) y = pdtEval t (fun a => y (e a)) := by
  refine pdtEval_congr_queries t (fun P j => P (e.symm j)) y (fun a => y (e a)) fun P => ?_
  simp only [dotProduct]
  refine (Equiv.sum_comp e (fun b => P (e.symm b) * y b)).symm.trans ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

private theorem pdtSize_comap {α β R : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {f : (α → Bool) → R → Prop} (hf : ∀ x, ∃ r, f x r) :
    pdtSize f ≤ pdtSize (fun y : β → Bool => f (fun a => y (e a))) := by
  obtain ⟨t, ht, hs⟩ := exists_pdt_size_eq (f := fun y : β → Bool => f (fun a => y (e a)))
    (fun y => hf _)
  rw [← hs]
  refine (pdtSize_le_leafCount (t := pdtComap e.symm t) fun x => ?_).trans_eq (by
    simp [pdtComap])
  rw [pdtEval_pdtComap]
  simpa using ht (fun b => x (e.symm b))

private theorem pdtDepth_comap {α β R : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {f : (α → Bool) → R → Prop} (hf : ∀ x, ∃ r, f x r) :
    pdtDepth f ≤ pdtDepth (fun y : β → Bool => f (fun a => y (e a))) := by
  obtain ⟨t, ht, hd⟩ := exists_pdt_depth_eq (f := fun y : β → Bool => f (fun a => y (e a)))
    (fun y => hf _)
  rw [← hd]
  refine (pdtDepth_le_depth (t := pdtComap e.symm t) fun x => ?_).trans_eq (by
    simp [pdtComap])
  rw [pdtEval_pdtComap]
  simpa using ht (fun b => x (e.symm b))

private def sdtComap {α β R : Type*} (e : α ≃ β) :
    SubspaceDecisionTree α R → SubspaceDecisionTree β R
  | .leaf r => .leaf r
  | .node A t₀ t₁ =>
    let A' : AffineSubspace Bool (β → Bool) :=
      { carrier := { y : β → Bool | (fun a => y (e a)) ∈ A }
        smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ => by
          change (c • ((fun a => p₁ (e a)) - fun a => p₂ (e a)) + fun a => p₃ (e a)) ∈ A
          exact A.smul_vsub_vadd_mem c hp₁ hp₂ hp₃ }
    .node A' (sdtComap e t₀) (sdtComap e t₁)

private theorem eval_sdtComap {α β R : Type*} (e : α ≃ β)
    (t : SubspaceDecisionTree α R) (y : β → Bool) :
    (sdtComap e t).eval y = t.eval (fun a => y (e a)) := by
  induction t with
  | leaf r => rfl
  | node A t₀ t₁ ih₀ ih₁ =>
    classical
    simp only [sdtComap, SubspaceDecisionTree.eval_node]
    split_ifs
    · exact ih₁
    · rename_i h₁ h₂; exact False.elim (h₂ h₁)
    · rename_i h₁ h₂; exact False.elim (h₁ h₂)
    · exact ih₀

private theorem depth_sdtComap {α β R : Type*} (e : α ≃ β)
    (t : SubspaceDecisionTree α R) : (sdtComap e t).depth = t.depth := by
  induction t with
  | leaf r => rfl
  | node A t₀ t₁ ih₀ ih₁ => simp [sdtComap, ih₀, ih₁]

private theorem sdtDepth_comap {α β R : Type*} [Finite β]
    (e : α ≃ β) {f : (α → Bool) → R → Prop} (hf : ∀ x, ∃ r, f x r) :
    sdtDepth f ≤ sdtDepth (fun y : β → Bool => f (fun a => y (e a))) := by
  obtain ⟨t, ht, hd⟩ := exists_sdt_depth_eq (f := fun y : β → Bool => f (fun a => y (e a)))
    (fun y => hf _)
  rw [← hd, ← depth_sdtComap e.symm t]
  refine sdtDepth_le_depth fun x => ?_
  rw [eval_sdtComap]
  simpa using ht (fun b => x (e.symm b))

private noncomputable def napdtComap {α β R : Type*} [DecidableEq (β → Bool)]
    (e : α ≃ β) (t : NonAdaptivePDT α R) : NonAdaptivePDT β R :=
  { queries := t.queries.image (fun P b => P (e.symm b))
    out := fun ans => t.out fun P =>
      ans ⟨fun b => P.1 (e.symm b), Finset.mem_image_of_mem _ P.2⟩ }

private theorem eval_napdtComap {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq (β → Bool)] (e : α ≃ β) (t : NonAdaptivePDT α R) (y : β → Bool) :
    (napdtComap e t).eval y = t.eval (fun a => y (e a)) := by
  rw [NonAdaptivePDT.eval_def, NonAdaptivePDT.eval_def]
  dsimp only [napdtComap]
  refine congrArg t.out ?_
  funext P
  simp only [dotProduct]
  refine (Equiv.sum_comp e (fun b => P.1 (e.symm b) * y b)).symm.trans ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

private theorem napdtDepth_comap {α β R : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {f : (α → Bool) → R → Prop} (hf : ∀ x, ∃ r, f x r) :
    napdtDepth f ≤ napdtDepth (fun y : β → Bool => f (fun a => y (e a))) := by
  classical
  obtain ⟨t, ht, hd⟩ := exists_napdt_depth_eq (f := fun y : β → Bool => f (fun a => y (e a)))
    (fun y => hf _)
  rw [← hd]
  refine (napdtDepth_le_card (t := napdtComap e.symm t) fun x => ?_).trans
    (Finset.card_image_le)
  rw [eval_napdtComap]
  simpa using ht (fun b => x (e.symm b))

/-- Converting a subspace decision tree on `Fin (n * m)` to `Fin n × Fin m` (`composeRelFin`
transfer). -/
def sdtFinToProd {n m : ℕ} {R : Type*} (t : SubspaceDecisionTree (Fin (n * m)) R) :
    SubspaceDecisionTree (Fin n × Fin m) R :=
  sdtComap finProdFinEquiv.symm t

theorem eval_sdtFinToProd {n m : ℕ} {R : Type*}
    (t : SubspaceDecisionTree (Fin (n * m)) R) (y : BitString (n * m)) :
    (sdtFinToProd t).eval (fun p => y (finProdFinEquiv p)) = t.eval y := by
  simp only [sdtFinToProd, eval_sdtComap]
  congr 1
  ext a
  exact congrArg y (finProdFinEquiv.apply_symm_apply a)

theorem depth_sdtFinToProd {n m : ℕ} {R : Type*} (t : SubspaceDecisionTree (Fin (n * m)) R) :
    (sdtFinToProd t).depth = t.depth :=
  depth_sdtComap _ t

/-- Converting a non-adaptive parity decision tree on `Fin (n * m)` to `Fin n × Fin m`. -/
noncomputable def napdtFinToProd {n m : ℕ} {R : Type*} (t : NonAdaptivePDT (Fin (n * m)) R) :
    NonAdaptivePDT (Fin n × Fin m) R := by
  classical
  exact napdtComap finProdFinEquiv.symm t

theorem eval_napdtFinToProd {n m : ℕ} {R : Type*}
    (t : NonAdaptivePDT (Fin (n * m)) R) (y : BitString (n * m)) :
    (napdtFinToProd t).eval (fun p => y (finProdFinEquiv p)) = t.eval y := by
  classical
  simp only [napdtFinToProd]
  convert eval_napdtComap finProdFinEquiv.symm t (fun p => y (finProdFinEquiv p)) using 2
  ext a
  exact (congrArg y (finProdFinEquiv.apply_symm_apply a)).symm

theorem card_queries_napdtFinToProd {n m : ℕ} {R : Type*}
    (t : NonAdaptivePDT (Fin (n * m)) R) :
    (napdtFinToProd t).queries.card ≤ t.queries.card := by
  classical
  simp only [napdtFinToProd, napdtComap]
  exact Finset.card_image_le

private noncomputable def pullFinRel {ι R : Type*} [Fintype ι] (f : (ι → Bool) → R → Prop) :
    BitString (Fintype.card ι) → R → Prop :=
  fun x r => f (fun i => x (Fintype.equivFin ι i)) r

private noncomputable def pullFinGadget {κ : Type*} [Fintype κ] (g : (κ → Bool) → Bool) :
    BitString (Fintype.card κ) → Bool :=
  fun z => g (fun c => z (Fintype.equivFin κ c))

private theorem pullFinRel_total {ι R : Type*} [Fintype ι] {f : (ι → Bool) → R → Prop}
    (hf : ∀ x, ∃ r, f x r) : ∀ x, ∃ r, pullFinRel f x r :=
  fun _ => hf _

private theorem stifled_pullFinGadget {κ : Type*} [Fintype κ] {k : ℕ} {g : (κ → Bool) → Bool}
    (hg : Stifled k g) : Stifled k (pullFinGadget g) :=
  stifled_equiv_right (Fintype.equivFin κ) hg

private theorem dtDepth_pullFinRel {ι R : Type*} [Fintype ι] {f : (ι → Bool) → R → Prop}
    (hf : ∀ x, ∃ r, f x r) : dtDepth (pullFinRel f) = dtDepth f :=
  dtDepth_congr_equiv (Fintype.equivFin ι) hf

private theorem nadtDepth_pullFinRel {ι R : Type*} [Fintype ι] {f : (ι → Bool) → R → Prop}
    (hf : ∀ x, ∃ r, f x r) : nadtDepth (pullFinRel f) = nadtDepth f :=
  nadtDepth_congr_equiv (Fintype.equivFin ι) hf

private theorem composeRel_pullFin_eq {ι κ R : Type*} [Fintype ι] [Fintype κ]
    (f : (ι → Bool) → R → Prop) (g : (κ → Bool) → Bool) :
    let eProd : (Fin (Fintype.card ι) × Fin (Fintype.card κ)) ≃ (ι × κ) :=
      Equiv.prodCongr (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm
    (fun y : ι × κ → Bool =>
        composeRel (pullFinRel f) (pullFinGadget g) (fun q => y (eProd q))) =
      composeRel f g := by
  intro eProd
  ext y r
  rw [composeRel_iff, composeRel_iff]
  dsimp only [pullFinRel, pullFinGadget, eProd]
  simp [Equiv.symm_apply_apply]

private theorem pdtSize_pullFin_le {ι κ R : Type*} [Fintype ι] [Fintype κ]
    {f : (ι → Bool) → R → Prop} (hf : ∀ x, ∃ r, f x r) (g : (κ → Bool) → Bool) :
    pdtSize (composeRel (pullFinRel f) (pullFinGadget g)) ≤ pdtSize (composeRel f g) := by
  have h := pdtSize_comap
    (Equiv.prodCongr (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm)
    (composeRel_total (pullFinRel_total hf) (pullFinGadget g))
  rwa [composeRel_pullFin_eq f g] at h

private theorem sdtDepth_pullFin_le {ι κ R : Type*} [Fintype ι] [Fintype κ]
    {f : (ι → Bool) → R → Prop} (hf : ∀ x, ∃ r, f x r) (g : (κ → Bool) → Bool) :
    sdtDepth (composeRel (pullFinRel f) (pullFinGadget g)) ≤ sdtDepth (composeRel f g) := by
  have h := sdtDepth_comap
    (Equiv.prodCongr (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm)
    (composeRel_total (pullFinRel_total hf) (pullFinGadget g))
  rwa [composeRel_pullFin_eq f g] at h

private theorem pdtDepth_pullFin_le {ι κ R : Type*} [Fintype ι] [Fintype κ]
    {f : (ι → Bool) → R → Prop} (hf : ∀ x, ∃ r, f x r) (g : (κ → Bool) → Bool) :
    pdtDepth (composeRel (pullFinRel f) (pullFinGadget g)) ≤ pdtDepth (composeRel f g) := by
  have h := pdtDepth_comap
    (Equiv.prodCongr (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm)
    (composeRel_total (pullFinRel_total hf) (pullFinGadget g))
  rwa [composeRel_pullFin_eq f g] at h

private theorem napdtDepth_pullFin_le {ι κ R : Type*} [Fintype ι] [Fintype κ]
    {f : (ι → Bool) → R → Prop} (hf : ∀ x, ∃ r, f x r) (g : (κ → Bool) → Bool) :
    napdtDepth (composeRel (pullFinRel f) (pullFinGadget g)) ≤ napdtDepth (composeRel f g) := by
  have h := napdtDepth_comap
    (Equiv.prodCongr (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm)
    (composeRel_total (pullFinRel_total hf) (pullFinGadget g))
  rwa [composeRel_pullFin_eq f g] at h

private theorem hnq_init {n m k : ℕ} (hk : 1 ≤ k) :
    ∀ j ∉ (SimState.init n m).queried, ((SimState.init n m).mark j).card < k := fun j _ => by
  simp only [SimState.init_mark, Finset.card_empty]
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one hk

private theorem theorem2_fin_prod {n m k : ℕ} {R : Type*}
    {f : BitString n → R → Prop} (hf : ∀ x, ∃ r, f x r)
    {g : BitString m → Bool} (hg : Stifled k g) :
    2 ^ (dtDepth f * k) ≤ pdtSize (composeRel f g) := by
  by_cases hk : 1 ≤ k
  · obtain ⟨t, ht, hts⟩ := exists_pdt_size_eq (composeRel_total hf g)
    let dt := simBuildDT hg sizeChoose t (SimState.init n m) (validState_init k) (hnq_init hk)
      (fun _ _ => none)
    have hcomp : DTComputesRel dt f := by
      intro x
      obtain ⟨y, hy, _, hev⟩ := simBuildDT_correct hg sizeChoose t (SimState.init n m)
        (validState_init k) (hnq_init hk) (fun _ _ => none) x (paValid_init g x)
      have hty : f (fun j => g (fun c => y (j, c))) (pdtEval t y) := ht y
      have hfun : (fun j => g (fun c => y (j, c))) = x := funext hy
      rw [hfun] at hty
      simpa [dt, hev] using hty
    have hdp : dtDepth f ≤ dt.depth := dtDepth_le_depth hcomp
    have hpow := simBuildDT_two_pow_depth_mul_le hg t (SimState.init n m) (validState_init k)
      (hnq_init hk) (fun _ _ => none)
    have hex : extraMarks (SimState.init n m) = 0 := extraMarks_init n m
    simp only [hex, pow_zero, mul_one] at hpow
    have hmon : 2 ^ (dtDepth f * k) ≤ 2 ^ (dt.depth * k) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right k hdp)
    exact hmon.trans (hpow.trans hts.le)
  · have hk0 : k = 0 := by omega
    subst hk0
    simpa using one_le_pdtSize (composeRel_total hf g)

/-- **Theorem 2** (`PDTsize(f ∘ g) ≥ 2 ^ (DT(f) · k)`): for any `k`-stifled Boolean gadget `g`
and any total relation `f`, every parity decision tree computing `f ∘ g` has at least
`2 ^ (DT(f) * k)` leaves. -/
theorem theorem2 {ι κ R : Type*} [Fintype ι] [Fintype κ]
    {f : (ι → Bool) → R → Prop} (hf : ∀ x, ∃ r, f x r)
    {k : ℕ} {g : (κ → Bool) → Bool} (hg : Stifled k g) :
    2 ^ (dtDepth f * k) ≤ pdtSize (composeRel f g) := by
  rw [← dtDepth_pullFinRel hf]
  exact (theorem2_fin_prod (pullFinRel_total hf) (stifled_pullFinGadget hg)).trans
    (pdtSize_pullFin_le hf g)

/-- **Theorem 2** for `Fin`-indexed bitstrings `composeRelFin f g`. -/
theorem theorem2_fin {n m : ℕ} {R : Type*}
    {f : BitString n → R → Prop} (hf : ∀ x, ∃ r, f x r)
    {k : ℕ} {g : BitString m → Bool} (hg : Stifled k g) :
    2 ^ (dtDepth f * k) ≤ pdtSize (composeRelFin f g) := by
  have h := theorem2_fin_prod hf hg
  have hpdt : pdtSize (composeRel f g) ≤ pdtSize (composeRelFin f g) := by
    have hc := pdtSize_comap finProdFinEquiv (composeRel_total hf g)
    have hrel : (fun y : BitString (n * m) => composeRel f g (fun p => y (finProdFinEquiv p))) =
        composeRelFin f g := rfl
    rwa [hrel] at hc
  exact h.trans hpdt

private theorem theorem3_fin_prod {n m k : ℕ} {R : Type*}
    {f : BitString n → R → Prop} (hf : ∀ x, ∃ r, f x r)
    {g : BitString m → Bool} (hg : Stifled k g) :
    dtDepth f * k ≤ sdtDepth (composeRel f g) := by
  by_cases hk : 1 ≤ k
  · obtain ⟨t, ht, htd⟩ := exists_sdt_depth_eq (composeRel_total hf g)
    let ct := sdtToConstraintTree t
    let dt := simConstraintDT hg ct (SimState.init n m) (validState_init k) (hnq_init hk)
      (fun _ _ => none)
    have hcomp : DTComputesRel dt f := by
      intro x
      obtain ⟨y, hy, _, hev⟩ := simConstraintDT_correct hg ct (SimState.init n m)
        (validState_init k) (hnq_init hk) (fun _ _ => none) x (paValid_init g x)
      have hty : f (fun j => g (fun c => y (j, c))) (t.eval y) := ht y
      have hfun : (fun j => g (fun c => y (j, c))) = x := funext hy
      rw [hfun, ← eval_sdtToConstraintTree t y] at hty
      simpa [dt, ct, hev] using hty
    have hdp : dtDepth f ≤ dt.depth := dtDepth_le_depth hcomp
    have hcost := simConstraintDT_depth_mul_le hg ct (SimState.init n m) (validState_init k)
      (hnq_init hk) (fun _ _ => none)
    have hex : extraMarks (SimState.init n m) = 0 := extraMarks_init n m
    rw [hex, add_zero] at hcost
    exact (Nat.mul_le_mul_right k hdp).trans
      (hcost.trans ((wrongCost_sdtToConstraintTree t).trans htd.le))
  · have hk0 : k = 0 := by omega
    simp [hk0]

/-- **Theorem 3** (`sDT(f ∘ g) ≥ DT(f) · k`): for any `k`-stifled gadget `g` and total relation
`f`, every affine subspace decision tree computing `f ∘ g` has depth at least `DT(f) * k`. -/
theorem theorem3 {ι κ R : Type*} [Finite ι] [Finite κ]
    {f : (ι → Bool) → R → Prop} (hf : ∀ x, ∃ r, f x r)
    {k : ℕ} {g : (κ → Bool) → Bool} (hg : Stifled k g) :
    dtDepth f * k ≤ sdtDepth (composeRel f g) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  rw [← dtDepth_pullFinRel hf]
  exact (theorem3_fin_prod (pullFinRel_total hf) (stifled_pullFinGadget hg)).trans
    (sdtDepth_pullFin_le hf g)

/-- **Theorem 3** for `Fin`-indexed bitstrings `composeRelFin f g`. -/
theorem theorem3_fin {n m : ℕ} {R : Type*}
    {f : BitString n → R → Prop} (hf : ∀ x, ∃ r, f x r)
    {k : ℕ} {g : BitString m → Bool} (hg : Stifled k g) :
    dtDepth f * k ≤ sdtDepth (composeRelFin f g) := by
  have h := theorem3_fin_prod hf hg
  have hsdt : sdtDepth (composeRel f g) ≤ sdtDepth (composeRelFin f g) := by
    have hc := sdtDepth_comap finProdFinEquiv (composeRel_total hf g)
    have hrel : (fun y : BitString (n * m) => composeRel f g (fun p => y (finProdFinEquiv p))) =
        composeRelFin f g := rfl
    rwa [hrel] at hc
  exact h.trans hsdt

/-- **Theorem 4** (`PDT(f ∘ g) ≥ DT(f) · k`): for any `k`-stifled gadget `g` and total relation
`f`, every parity decision tree computing `f ∘ g` has depth at least `DT(f) * k`. -/
theorem theorem4 {ι κ R : Type*} [Fintype ι] [Fintype κ]
    {f : (ι → Bool) → R → Prop} (hf : ∀ x, ∃ r, f x r)
    {k : ℕ} {g : (κ → Bool) → Bool} (hg : Stifled k g) :
    dtDepth f * k ≤ pdtDepth (composeRel f g) :=
  (theorem3 hf hg).trans (sdtDepth_le_pdtDepth (composeRel_total hf g))

/-- **Theorem 4** for `Fin`-indexed bitstrings `composeRelFin f g`. -/
theorem theorem4_fin {n m : ℕ} {R : Type*}
    {f : BitString n → R → Prop} (hf : ∀ x, ∃ r, f x r)
    {k : ℕ} {g : BitString m → Bool} (hg : Stifled k g) :
    dtDepth f * k ≤ pdtDepth (composeRelFin f g) :=
  (theorem3_fin hf hg).trans (sdtDepth_le_pdtDepth (composeRelFin_total hf g))

private theorem pdtDepth_compose_pos_of_dtDepth_pos {ι κ R : Type*} [Fintype ι] [Fintype κ]
    {f : (ι → Bool) → R → Prop} (hpos : 0 < dtDepth f)
    {k : ℕ} {g : (κ → Bool) → Bool} (hg : Stifled k g) (hf : ∀ x, ∃ r, f x r) :
    0 < pdtDepth (composeRel f g) := by
  obtain ⟨t, ht, htd⟩ := exists_pdt_depth_eq (composeRel_total hf g)
  rw [← htd]
  by_contra h0
  have hzero : t.depth = 0 := Nat.eq_zero_of_not_pos h0
  cases t with
  | leaf r =>
    have hconst : DTComputesRel (DecisionTree.leaf r : DecisionTree ι R) f := by
      intro x
      choose z hz using fun i : ι => hg.surjective (x i)
      have hty := ht (fun p => z p.1 p.2)
      rw [composeRel_iff] at hty
      simpa [hz] using hty
    have hle := dtDepth_le_depth hconst
    simp only [DecisionTree.depth_leaf] at hle
    omega
  | node _ _ _ => simp at hzero

private theorem remark20_fin_prod {n m k : ℕ} {R : Type*}
    {f : BitString n → R → Prop} (hf : ∀ x, ∃ r, f x r) (hpos : 0 < dtDepth f)
    {g : BitString m → Bool} (hg : Stifled k g) :
    dtDepth f * k + 1 ≤ pdtDepth (composeRel f g) := by
  by_cases hk : 1 ≤ k
  · obtain ⟨t, ht, htd⟩ := exists_pdt_depth_eq (composeRel_total hf g)
    have htpos : 0 < t.depth := by
      rw [htd]
      exact pdtDepth_compose_pos_of_dtDepth_pos hpos hg hf
    let dt := simRemark20 hg t (SimState.init n m) (validState_init k) (fun _ _ => none)
    have hcomp : DTComputesRel dt f := by
      intro x
      obtain ⟨y, hy, _, hev⟩ := simRemark20_correct hg t (SimState.init n m) (validState_init k)
        (fun _ _ => none) x (paValid_init g x)
      have hty : f (fun j => g (fun c => y (j, c))) (pdtEval t y) := ht y
      have hfun : (fun j => g (fun c => y (j, c))) = x := funext hy
      rw [hfun] at hty
      simpa [dt, hev] using hty
    have hdp : dtDepth f ≤ dt.depth := dtDepth_le_depth hcomp
    have hbd := simRemark20_depth_mul_add_one_le hg t htpos
    rw [htd] at hbd
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right k hdp) 1).trans hbd
  · have hk0 : k = 0 := by omega
    rw [hk0, Nat.mul_zero, zero_add]
    exact pdtDepth_compose_pos_of_dtDepth_pos hpos hg hf

/-- **Remark 20** (`PDT(f ∘ g) ≥ DT(f) · k + 1`): for any non-trivial relation `f` (`0 < DT(f)`)
and `k`-stifled gadget `g`, delaying queries until the `(k + 1)`-th attempt on a block improves the
depth lower bound by `1`. -/
theorem remark20 {ι κ R : Type*} [Fintype ι] [Fintype κ]
    {f : (ι → Bool) → R → Prop} (hf : ∀ x, ∃ r, f x r) (hpos : 0 < dtDepth f)
    {k : ℕ} {g : (κ → Bool) → Bool} (hg : Stifled k g) :
    dtDepth f * k + 1 ≤ pdtDepth (composeRel f g) := by
  rw [← dtDepth_pullFinRel hf] at hpos ⊢
  exact (remark20_fin_prod (pullFinRel_total hf) hpos (stifled_pullFinGadget hg)).trans
    (pdtDepth_pullFin_le hf g)

/-- **Remark 20** for `Fin`-indexed bitstrings `composeRelFin f g`. -/
theorem remark20_fin {n m : ℕ} {R : Type*}
    {f : BitString n → R → Prop} (hf : ∀ x, ∃ r, f x r) (hpos : 0 < dtDepth f)
    {k : ℕ} {g : BitString m → Bool} (hg : Stifled k g) :
    dtDepth f * k + 1 ≤ pdtDepth (composeRelFin f g) := by
  have h := remark20_fin_prod hf hpos hg
  have hpdt : pdtDepth (composeRel f g) ≤ pdtDepth (composeRelFin f g) := by
    have hc := pdtDepth_comap finProdFinEquiv (composeRel_total hf g)
    have hrel : (fun y : BitString (n * m) => composeRel f g (fun p => y (finProdFinEquiv p))) =
        composeRelFin f g := rfl
    rwa [hrel] at hc
  exact h.trans hpdt

private theorem theorem21_fin_prod {n m k : ℕ} {R : Type*}
    {f : BitString n → R → Prop} (hf : ∀ x, ∃ r, f x r)
    {g : BitString m → Bool} (hg : Stifled k g) :
    nadtDepth f * k ≤ napdtDepth (composeRel f g) := by
  by_cases hk : 1 ≤ k
  · obtain ⟨t, ht, htd⟩ := exists_napdt_depth_eq (composeRel_total hf g)
    let dt := nonAdaptSimDT hk hg t
    have hspec := nonAdaptSimDT_spec hk hg t
    have hcomp : dt.ComputesRel f := by
      intro x
      obtain ⟨y, hy, hev⟩ := hspec.1 x
      have hty : f (fun j => g (fun c => y (j, c))) (t.eval y) := ht y
      have hfun : (fun j => g (fun c => y (j, c))) = x := funext hy
      rw [hfun] at hty
      simpa [dt, hev] using hty
    exact (Nat.mul_le_mul_right k (nadtDepth_le_card hcomp)).trans (hspec.2.trans htd.le)
  · have hk0 : k = 0 := by omega
    simp [hk0]

/-- **Theorem 21** (`NAPDT(f ∘ g) ≥ NADT(f) · k`): for any `k`-stifled gadget `g` and total
relation `f`, every non-adaptive parity decision tree for `f ∘ g` makes at least `NADT(f) * k`
queries. -/
theorem theorem21 {ι κ R : Type*} [Fintype ι] [Fintype κ]
    {f : (ι → Bool) → R → Prop} (hf : ∀ x, ∃ r, f x r)
    {k : ℕ} {g : (κ → Bool) → Bool} (hg : Stifled k g) :
    nadtDepth f * k ≤ napdtDepth (composeRel f g) := by
  rw [← nadtDepth_pullFinRel hf]
  exact (theorem21_fin_prod (pullFinRel_total hf) (stifled_pullFinGadget hg)).trans
    (napdtDepth_pullFin_le hf g)

/-- **Theorem 21** for `Fin`-indexed bitstrings `composeRelFin f g`. -/
theorem theorem21_fin {n m : ℕ} {R : Type*}
    {f : BitString n → R → Prop} (hf : ∀ x, ∃ r, f x r)
    {k : ℕ} {g : BitString m → Bool} (hg : Stifled k g) :
    nadtDepth f * k ≤ napdtDepth (composeRelFin f g) := by
  have h := theorem21_fin_prod hf hg
  have hnap : napdtDepth (composeRel f g) ≤ napdtDepth (composeRelFin f g) := by
    have hc := napdtDepth_comap finProdFinEquiv (composeRel_total hf g)
    have hrel : (fun y : BitString (n * m) => composeRel f g (fun p => y (finProdFinEquiv p))) =
        composeRelFin f g := rfl
    rwa [hrel] at hc
  exact h.trans hnap

/-! ### Stifling Gadgets (`Claims 7, 8, 26` and `Remark 25`) -/

/-- **Claim 7**: for every positive integer `m` (in fact all `m : ℕ`), the Indexing function
`IND_m` is `m`-stifled. -/
theorem claim7_indGadget (m : ℕ) : Stifled m (indGadget m) := by
  classical
  intro S hS b
  let S_addr : Finset (Fin m) := Finset.univ.filter fun i => Sum.inl i ∈ S
  let S_targ : Finset (Fin (2 ^ m)) := Finset.univ.filter fun j => Sum.inr j ∈ S
  have hcard : S_addr.card + S_targ.card ≤ S.card := by
    have hdisj : Disjoint (S_addr.image Sum.inl) (S_targ.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro u hu hv
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hv
      exact Sum.inl_ne_inr h.symm
    have hsub : S_addr.image Sum.inl ∪ S_targ.image Sum.inr ⊆ S := by
      intro u hu
      rcases Finset.mem_union.mp hu with h | h
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
        exact (Finset.mem_filter.mp hi).2
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
        exact (Finset.mem_filter.mp hj).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective] at hle
    exact hle
  by_cases hl : S_addr.card = m
  · have ht0 : S_targ.card = 0 := by omega
    have hte : S_targ = ∅ := Finset.card_eq_zero.mp ht0
    refine ⟨Sum.elim (fun _ => false) (fun _ => b), fun x hx => ?_⟩
    have hnot : Sum.inr (BitString.equivFin m fun i => x (Sum.inl i)) ∉ S := by
      intro hmem
      have hj : BitString.equivFin m (fun i => x (Sum.inl i)) ∈ S_targ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
      rw [hte] at hj
      simp at hj
    rw [indGadget_apply]
    exact hx _ hnot
  · have hlt : S_addr.card < m := by
      have hle : S_addr.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ S_addr
      exact lt_of_le_of_ne hle hl
    let F : Finset (Fin m) := Finset.univ \ S_addr
    have hF_card : F.card = m - S_addr.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    let φ : Fin (2 ^ m) → (F → Bool) := fun j i => (BitString.equivFin m).symm j i.1
    have hlt_pow : (S_targ.image φ).card < Fintype.card (F → Bool) := by
      calc
        (S_targ.image φ).card ≤ S_targ.card := Finset.card_image_le
        _ ≤ m - S_addr.card := by omega
        _ < 2 ^ (m - S_addr.card) := Nat.lt_two_pow_self
        _ = Fintype.card (F → Bool) := by
          rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool, hF_card]
    have hne : (Finset.univ \ S_targ.image φ).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      exact Nat.sub_pos_of_lt hlt_pow
    obtain ⟨w, hw⟩ := hne
    have hw_not : w ∉ S_targ.image φ := (Finset.mem_sdiff.mp hw).2
    let z : Fin m ⊕ Fin (2 ^ m) → Bool :=
      Sum.elim
        (fun i => if h : i ∈ S_addr then false else w ⟨i, Finset.mem_sdiff.mpr ⟨mem_univ _, h⟩⟩)
        (fun _ => b)
    refine ⟨z, fun x hx => ?_⟩
    let a : Fin m → Bool := fun i => x (Sum.inl i)
    let j₀ : Fin (2 ^ m) := BitString.equivFin m a
    have hj₀ : j₀ ∉ S_targ := by
      intro hmem
      apply hw_not
      refine Finset.mem_image.mpr ⟨j₀, hmem, ?_⟩
      ext ⟨i, hi⟩
      have hi_n : i ∉ S_addr := (Finset.mem_sdiff.mp hi).2
      have hnot_s : Sum.inl i ∉ S := fun h => hi_n (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
      have ha_eq : (BitString.equivFin m).symm j₀ i = a i := by simp [j₀]
      have hxeq : a i = w ⟨i, hi⟩ := by
        simpa [a, z, hi_n] using hx (Sum.inl i) hnot_s
      simp [φ, ha_eq, hxeq]
    have hnot : Sum.inr j₀ ∉ S := fun hmem => hj₀ (Finset.mem_filter.mpr ⟨mem_univ _, hmem⟩)
    rw [indGadget_apply]
    simpa [j₀, a, z] using hx (Sum.inr j₀) hnot

/-- **Claim 8**: for every integer `m ≥ 2`, the Inner Product Modulo 2 function `IP_m` is
`1`-stifled. -/
theorem claim8_ipGadget {m : ℕ} (hm : 2 ≤ m) : Stifled 1 (ipGadget m) := by
  classical
  intro S hS b
  let U : Finset (Fin m) := S.image (Sum.elim id id)
  have hU_lt : U.card < m := by
    calc
      U.card ≤ S.card := Finset.card_image_le
      _ ≤ 1 := hS
      _ < m := hm
  have hne : (Finset.univ \ U).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin]
    exact Nat.sub_pos_of_lt hU_lt
  obtain ⟨i₁, hi₁⟩ := hne
  have hi₁_n : i₁ ∉ U := (Finset.mem_sdiff.mp hi₁).2
  have hinl : Sum.inl i₁ ∉ S := fun h => hi₁_n (Finset.mem_image.mpr ⟨Sum.inl i₁, h, rfl⟩)
  have hinr : Sum.inr i₁ ∉ S := fun h => hi₁_n (Finset.mem_image.mpr ⟨Sum.inr i₁, h, rfl⟩)
  let z : Fin m ⊕ Fin m → Bool :=
    Sum.elim (fun i => if i = i₁ then true else false) (fun i => if i = i₁ then b else false)
  refine ⟨z, fun x hx => ?_⟩
  have hprod : ∀ i : Fin m, i ≠ i₁ → x (Sum.inl i) * x (Sum.inr i) = 0 := by
    intro i hne
    by_cases hl : Sum.inl i ∈ S
    · have hr : Sum.inr i ∉ S := by
        intro hrm
        have hpair : ({Sum.inl i, Sum.inr i} : Finset (Fin m ⊕ Fin m)).card ≤ S.card :=
          Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hl,
            Finset.singleton_subset_iff.mpr hrm⟩)
        rw [Finset.card_pair (by simp)] at hpair
        omega
      have hxr : x (Sum.inr i) = false := by simpa [z, hne] using hx (Sum.inr i) hr
      simp [hxr, Bool.mul_eq_and, Bool.zero_eq_false]
    · have hxl : x (Sum.inl i) = false := by simpa [z, hne] using hx (Sum.inl i) hl
      simp [hxl, Bool.mul_eq_and, Bool.zero_eq_false]
  have hx1 : x (Sum.inl i₁) = true := by simpa [z] using hx (Sum.inl i₁) hinl
  have hx2 : x (Sum.inr i₁) = b := by simpa [z] using hx (Sum.inr i₁) hinr
  rw [ipGadget_apply, dotProduct]
  rw [Finset.sum_eq_single i₁ (fun i _ hne => hprod i hne) (by simp)]
  simp [hx1, hx2, Bool.mul_eq_and]

/-- **Remark 25 (Part 1)**: `IND_m` is not `(m + 1)`-stifled. -/
theorem remark25_indGadget (m : ℕ) : ¬ Stifled (m + 1) (indGadget m) := by
  classical
  intro hg
  let S : Finset (Fin m ⊕ Fin (2 ^ m)) :=
    (Finset.univ.image Sum.inl) ∪ {Sum.inr 0}
  have hS : S.card ≤ m + 1 := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin,
      Finset.card_singleton]
  obtain ⟨z, hz⟩ := hg S hS true
  let a : Fin m → Bool := (BitString.equivFin m).symm 0
  let x : Fin m ⊕ Fin (2 ^ m) → Bool :=
    Sum.elim a (fun j => if j = 0 then false else z (Sum.inr j))
  have hx_eq : ∀ u ∉ S, x u = z u := by
    intro u hu
    rcases u with i | j
    · exact absurd (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) hu
    · have hj0 : j ≠ 0 := fun h => hu (Finset.mem_union_right _ (by simp [h]))
      simp [x, hj0]
  have htrue : indGadget m x = true := hz x hx_eq
  have hfalse : indGadget m x = false := by
    rw [indGadget_apply]
    simp [x, a]
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

/-- **Remark 25 (Part 2)**: for `1 ≤ m`, `IP_m` is not `2`-stifled. -/
theorem remark25_ipGadget {m : ℕ} (hm : 1 ≤ m) : ¬ Stifled 2 (ipGadget m) := by
  intro hg
  let i₀ : Fin m := ⟨0, hm⟩
  let S : Finset (Fin m ⊕ Fin m) := {Sum.inl i₀, Sum.inr i₀}
  have hS : S.card ≤ 2 := Finset.card_le_two
  obtain ⟨z, hz⟩ := hg S hS true
  let x₀ : Fin m ⊕ Fin m → Bool := Function.update (Function.update z (Sum.inl i₀) false)
    (Sum.inr i₀) false
  let x₂ : Fin m ⊕ Fin m → Bool := Function.update (Function.update z (Sum.inl i₀) true)
    (Sum.inr i₀) true
  have h0 : ipGadget m x₀ = true := hz x₀ fun u hu => by
    have h1 : u ≠ Sum.inr i₀ := fun h => hu (by simp [S, h])
    have h2 : u ≠ Sum.inl i₀ := fun h => hu (by simp [S, h])
    simp [x₀, h1, h2]
  have h2 : ipGadget m x₂ = true := hz x₂ fun u hu => by
    have h1' : u ≠ Sum.inr i₀ := fun h => hu (by simp [S, h])
    have h2' : u ≠ Sum.inl i₀ := fun h => hu (by simp [S, h])
    simp [x₂, h1', h2']
  have hdiff : ipGadget m x₂ = !(ipGadget m x₀) := by
    rw [ipGadget_apply, ipGadget_apply, dotProduct, dotProduct]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest :
        ∑ i ∈ Finset.univ.erase i₀, x₂ (Sum.inl i) * x₂ (Sum.inr i) =
          ∑ i ∈ Finset.univ.erase i₀, x₀ (Sum.inl i) * x₀ (Sum.inr i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      simp [x₂, x₀, hne]
    rw [hrest]
    have hx2l : x₂ (Sum.inl i₀) = true := by simp [x₂]
    have hx2r : x₂ (Sum.inr i₀) = true := by simp [x₂]
    have hx0l : x₀ (Sum.inl i₀) = false := by simp [x₀]
    have hx0r : x₀ (Sum.inr i₀) = false := by simp [x₀]
    rw [hx2l, hx2r, hx0l, hx0r]
    generalize (∑ i ∈ Finset.univ.erase i₀, x₀ (Sum.inl i) * x₀ (Sum.inr i)) = rest
    cases rest <;> decide
  rw [h0, h2] at hdiff
  cases hdiff

/-- **Claim 26 (Part 1, "Majority is stiflest")**: no Boolean function `g : BitString n → Bool` is
`⌈n / 2⌉`-stifled. -/
theorem claim26_not_stifled (n : ℕ) (g : BitString n → Bool) :
    ¬ Stifled ((n + 1) / 2) g := by
  intro hg
  have hle : (n + 1) / 2 ≤ n := by omega
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (by simpa using hle)
  have hcomp_card : (Finset.univ \ S).card ≤ (n + 1) / 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]
    omega
  obtain ⟨z₀, hz₀⟩ := hg S hScard.le false
  obtain ⟨z₁, hz₁⟩ := hg (Finset.univ \ S) hcomp_card true
  let x : BitString n := fun i => if i ∈ S then z₁ i else z₀ i
  have h0 : g x = false := hz₀ x fun i hi => by simp [x, hi]
  have h1 : g x = true := hz₁ x fun i hi => by
    have hiS : i ∈ S := by
      by_contra hni
      exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hni⟩)
    simp [x, hiS]
  exact Bool.false_ne_true (h0.symm.trans h1)

/-- **Claim 26 (Part 2)**: for all `1 ≤ n`, `MAJ_n` is `(⌈n / 2⌉ - 1)`-stifled. -/
theorem claim26_majGadget {n : ℕ} (hn : 1 ≤ n) : Stifled ((n + 1) / 2 - 1) (majGadget n) := by
  intro S hS b
  refine ⟨fun _ => b, fun x hx => ?_⟩
  cases b
  · have hw : weight x ≤ (n + 1) / 2 - 1 := by
      have hsub : Finset.univ.filter (fun i => x i = true) ⊆ S := by
        intro i hi
        by_contra hni
        have hfalse := (Finset.mem_filter.mp hi).2
        rw [hx i hni] at hfalse
        cases hfalse
      simpa [weight] using (Finset.card_le_card hsub).trans hS
    have hlt : weight x < (n + 1) / 2 := by omega
    rw [majGadget_apply]
    simp [Cslib.majority, Cslib.threshold, Nat.not_le.mpr hlt]
  · have hcomp : (n + 1) / 2 ≤ (Finset.univ \ S).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    have hsub : Finset.univ \ S ⊆ Finset.univ.filter (fun i => x i = true) := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      exact hx i (Finset.mem_sdiff.mp hi).2
    have hw : (n + 1) / 2 ≤ weight x := hcomp.trans (Finset.card_le_card hsub)
    rw [majGadget_apply]
    simp [Cslib.majority, Cslib.threshold, hw]

/-! ### Corollaries 10, 11 and Tightness on Parity (`Section 1`) -/

/-- **Corollary 10**: lifting bounds for the Indexing gadget `IND_m` (`m ≥ 1`). -/
theorem corollary10 {ι R : Type*} [Fintype ι] {f : (ι → Bool) → R → Prop}
    (hf : ∀ x, ∃ r, f x r) {m : ℕ} (_hm : 1 ≤ m) :
    dtDepth f * m ≤ pdtDepth (composeRel f (indGadget m)) ∧
    dtDepth f * m ≤ sdtDepth (composeRel f (indGadget m)) ∧
    2 ^ (dtDepth f * m) ≤ pdtSize (composeRel f (indGadget m)) :=
  ⟨theorem4 hf (claim7_indGadget m), theorem3 hf (claim7_indGadget m),
    theorem2 hf (claim7_indGadget m)⟩

/-- **Corollary 11**: lifting bounds for the Inner Product Modulo 2 gadget `IP_m` (`m ≥ 2`). -/
theorem corollary11 {ι R : Type*} [Fintype ι] {f : (ι → Bool) → R → Prop}
    (hf : ∀ x, ∃ r, f x r) {m : ℕ} (hm : 2 ≤ m) :
    dtDepth f ≤ pdtDepth (composeRel f (ipGadget m)) ∧
    dtDepth f ≤ sdtDepth (composeRel f (ipGadget m)) ∧
    2 ^ (dtDepth f) ≤ pdtSize (composeRel f (ipGadget m)) := by
  have hg := claim8_ipGadget hm
  simpa only [Nat.mul_one] using
    (⟨theorem4 hf hg, theorem3 hf hg, theorem2 hf hg⟩ :
      dtDepth f * 1 ≤ pdtDepth (composeRel f (ipGadget m)) ∧
      dtDepth f * 1 ≤ sdtDepth (composeRel f (ipGadget m)) ∧
      2 ^ (dtDepth f * 1) ≤ pdtSize (composeRel f (ipGadget m)))

/-- The deterministic decision tree complexity of parity on `n` bits is `n` (`Section 1`). -/
theorem dtDepth_parity (n : ℕ) : dtDepth (fun x r => r = Cslib.parity n x) = n := by
  rw [dtDepth_eq_complexity, DecisionTree.complexity_parity]

private def parityIndHelper (n m : ℕ) :
    List (Fin n × Fin m) → (Fin n → BitString m) →
    ParityDecisionTree (Fin n × (Fin m ⊕ Fin (2 ^ m))) Bool
  | [], addr =>
    .node
      (fun p => match p with
        | (_, Sum.inl _) => false
        | (i, Sum.inr j) => decide (j = BitString.equivFin m (addr i)))
      (.leaf false) (.leaf true)
  | (i, a) :: rest, addr =>
    .node (fun p => decide (p = (i, Sum.inl a)))
      (parityIndHelper n m rest (Function.update addr i (Function.update (addr i) a false)))
      (parityIndHelper n m rest (Function.update addr i (Function.update (addr i) a true)))

private theorem depth_parityIndHelper (n m : ℕ) (L : List (Fin n × Fin m))
    (addr : Fin n → BitString m) :
    (parityIndHelper n m L addr).depth = L.length + 1 := by
  induction L generalizing addr with
  | nil => simp [parityIndHelper]
  | cons p rest ih =>
    rcases p with ⟨i, a⟩
    simp [parityIndHelper, ih]

private theorem eval_parityIndHelper (n m : ℕ) (L : List (Fin n × Fin m))
    (addr : Fin n → BitString m) (y : Fin n × (Fin m ⊕ Fin (2 ^ m)) → Bool)
    (hagree : ∀ i a, (i, a) ∉ L → addr i a = y (i, Sum.inl a)) :
    pdtEval (parityIndHelper n m L addr) y =
      Cslib.parity n (fun i => indGadget m (fun c => y (i, c))) := by
  induction L generalizing addr with
  | nil =>
    have haddr : ∀ i : Fin n, addr i = fun a => y (i, Sum.inl a) := fun i =>
      funext fun a => hagree i a (by simp)
    have hdot :
        (fun p : Fin n × (Fin m ⊕ Fin (2 ^ m)) =>
          match p with
          | (_, Sum.inl _) => false
          | (i, Sum.inr j) => decide (j = BitString.equivFin m (addr i))) ⬝ᵥ y =
          ∑ i : Fin n, indGadget m (fun c => y (i, c)) := by
      simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h0 : ∑ a : Fin m, false * y (i, Sum.inl a) = 0 := by
        simp [Bool.mul_eq_and, Bool.zero_eq_false]
      rw [h0, zero_add]
      rw [Finset.sum_eq_single (BitString.equivFin m (addr i))]
      · simp [indGadget_apply, haddr i, Bool.mul_eq_and]
      · intro j _ hne
        simp [hne, Bool.mul_eq_and, Bool.zero_eq_false]
      · simp
    simp only [parityIndHelper, pdtEval_node, pdtEval_leaf, hdot, Cslib.parity,
      Cslib.parityOn_eq_sum]
    cases ∑ i : Fin n, indGadget m (fun c => y (i, c)) <;> rfl
  | cons p rest ih =>
    rcases p with ⟨i, a⟩
    have hsingle : (fun q => decide (q = (i, Sum.inl a))) ⬝ᵥ y = y (i, Sum.inl a) := by
      rw [dotProduct, Finset.sum_eq_single (i, Sum.inl a)]
      · simp [Bool.mul_eq_and]
      · intro q _ hne
        simp [hne, Bool.mul_eq_and, Bool.zero_eq_false]
      · simp
    simp only [parityIndHelper, pdtEval_node, hsingle]
    cases hy : y (i, Sum.inl a)
    · simp only [Bool.cond_false]
      refine ih _ fun i' a' hi' => ?_
      by_cases heq : i' = i ∧ a' = a
      · rcases heq with ⟨rfl, rfl⟩
        simp [hy]
      · have hnot : (i', a') ∉ (i, a) :: rest := by simp [heq, hi']
        rcases eq_or_ne i' i with rfl | hne_i
        · have hne_a : a' ≠ a := fun h => heq ⟨rfl, h⟩
          simp [hne_a, hagree i' a' hnot]
        · simp [hne_i, hagree i' a' hnot]
    · simp only [Bool.cond_true]
      refine ih _ fun i' a' hi' => ?_
      by_cases heq : i' = i ∧ a' = a
      · rcases heq with ⟨rfl, rfl⟩
        simp [hy]
      · have hnot : (i', a') ∉ (i, a) :: rest := by simp [heq, hi']
        rcases eq_or_ne i' i with rfl | hne_i
        · have hne_a : a' ≠ a := fun h => heq ⟨rfl, h⟩
          simp [hne_a, hagree i' a' hnot]
        · simp [hne_i, hagree i' a' hnot]

/-- **Tightness of Corollary 10 / Remark 20** (`Section 1`): `PDT(⊕_n ∘ IND_m) ≤ n · m + 1`,
matching the lower bound `DT(⊕_n) · m + 1 = n · m + 1`. -/
theorem pdtDepth_parity_ind_le (n m : ℕ) :
    pdtDepth (composeRel (fun x r => r = Cslib.parity n x) (indGadget m)) ≤ n * m + 1 := by
  let L : List (Fin n × Fin m) :=
    (List.finRange n).flatMap fun i => (List.finRange m).map fun a => (i, a)
  let t := parityIndHelper n m L (fun _ _ => false)
  have ht : PDTComputesRel t (composeRel (fun x r => r = Cslib.parity n x) (indGadget m)) := by
    intro y
    refine eval_parityIndHelper n m L (fun _ _ => false) y ?_
    intro i a hna
    exfalso
    apply hna
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨a, List.mem_finRange a,
      rfl⟩⟩
  have hlen : L.length = n * m := by
    simp [L, List.length_flatMap, List.map_const', List.sum_replicate]
  exact (pdtDepth_le_depth ht).trans_eq (by rw [depth_parityIndHelper, hlen])

/-- **Counterexample showing `0 < dtDepth f` is necessary in `Remark 20`**: for a constant
Boolean relation `f := fun _ r => r = false` (`dtDepth f = 0`) and the `1`-stifled gadget
`indGadget 1`, `pdtDepth (composeRel f (indGadget 1)) = 0 < 1 = dtDepth f * 1 + 1`. -/
theorem remark20_constant_counterexample :
    ∃ (f : BitString 1 → Bool → Prop) (g : (Fin 1 ⊕ Fin (2 ^ 1) → Bool) → Bool),
      (∀ x, ∃ r, f x r) ∧
      Stifled 1 g ∧
      dtDepth f = 0 ∧
      pdtDepth (composeRel f g) < dtDepth f * 1 + 1 := by
  let f : BitString 1 → Bool → Prop := fun _ r => r = false
  refine ⟨f, indGadget 1, fun _ => ⟨false, rfl⟩, claim7_indGadget 1, ?_, ?_⟩
  · have hcomp : DTComputesRel (DecisionTree.leaf false : DecisionTree (Fin 1) Bool) f :=
      fun _ => rfl
    exact Nat.le_zero.mp ((dtDepth_le_depth hcomp).trans_eq rfl)
  · have hp : PDTComputesRel
        (DecisionTree.leaf false : ParityDecisionTree (Fin 1 × (Fin 1 ⊕ Fin (2 ^ 1))) Bool)
        (composeRel f (indGadget 1)) := fun _ => rfl
    have hp0 : pdtDepth (composeRel f (indGadget 1)) = 0 :=
      Nat.le_zero.mp ((pdtDepth_le_depth hp).trans_eq rfl)
    omega

end Papers.lipics_itcs_2023_33

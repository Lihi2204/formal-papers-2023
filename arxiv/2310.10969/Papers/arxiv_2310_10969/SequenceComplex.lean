module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Santa Cruz Baur, Vladimir Itskov,
   "On the spectrum of the Hodge Laplacian on sequences", arXiv:2310.10969,
   https://arxiv.org/abs/2310.10969. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10969.Defs
public import Mathlib.Data.List.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Sequence Complexes, Distributions, and Sequence Operations

Formalization of sequence complexes as abstract cell complexes, probability distributions and
length-conditioned weights, the independent vertices null model on sequences, and sequence editing
operations (glue, remove, swap) together with their composition identities.

## Main declarations

- `Papers.arxiv_2310_10969.SequenceComplex`, `fullSequenceComplex`, `seqKappa`: subsequence-
  closed sequence complexes and their incidence function.
- `Papers.arxiv_2310_10969.SequenceComplex.toAbstractCellComplex`, `fullSeqCellComplex`,
  `fullSeqCellLengthEquiv`, `fullSeqCellEquiv`, `fullSeqCellNegOneEquiv`: abstract cell complex
  structures and layer equivalences.
- `Papers.arxiv_2310_10969.SeqProbDist`, `condLengthWeight`, `sum_condLengthWeight_eq_one`:
  sequence probability distributions and conditional length weights.
- `Papers.arxiv_2310_10969.PositiveSeqWeight`, `IndSeqWeight`, `PositiveSeqWeight.toCellWeight`,
  `sum_toCellWeight_eq_one`: independent vertices weights on sequences.
- `Papers.arxiv_2310_10969.Swapped`, `glueSeq`, `removeSeq`, `swapSeq`, `glueCell`, `removeCell`,
  `removeCellPrev`, `swapCell`, `glueRemoveCell`, `swapCellNat`: sequence editing operations.

## Source correspondence

- `main.tex` (`arXiv:2310.10969`):
  - Section 2.1: `SequenceComplex`, `fullSequenceComplex`, `seqKappa`,
    `SequenceComplex.toAbstractCellComplex`, `fullSeqCellComplex`.
  - Section 2.2: `SeqProbDist`, `condLengthWeight`,
    `sum_condLengthWeight_eq_one`.
  - Section 2.3: `PositiveSeqWeight`, `IndSeqWeight`,
    `PositiveSeqWeight.toCellWeight`, `sum_toCellWeight_eq_one`.
  - Section 4.1: `Swapped`, `glueSeq`, `removeSeq`,
    `swapSeq`, `swapSeq_eq_glue_remove`, `swapSeq_eq_remove_glue`, `removeSeq_glueSeq_lt`,
    `removeSeq_glueSeq_eq`, `removeSeq_glueSeq_gt`.

## Formalization Notes

None in the definitions and composition identities in this module; see
`README.md#formalization-notes`.
-/

universe u

namespace Papers.arxiv_2310_10969

/-! ### 1. Sequence complexes (`ex:seqcpx`) -/

public section

/-- A sequence complex over a vertex type `V` is a collection of finite sequences closed under
taking subsequences (`ex:seqcpx`). -/
@[ext]
structure SequenceComplex (V : Type u) where
  /-- The set of sequences belonging to the complex. -/
  seqs : Set (List V)
  /-- Closure under the subsequence relation `List.Sublist τ σ`. -/
  isLower : ∀ {σ τ : List V}, List.Sublist τ σ → σ ∈ seqs → τ ∈ seqs

/-- The full sequence complex containing all finite sequences over `V`. -/
def fullSequenceComplex (V : Type u) : SequenceComplex V where
  seqs := Set.univ
  isLower _ _ := trivial

@[simp]
theorem fullSequenceComplex_seqs (V : Type u) : (fullSequenceComplex V).seqs = Set.univ := by rfl

/-- The incidence function `κ(σ, τ) = ∑_{i : σ^{\times_i} = τ} (-1)^i` on finite sequences
(`ex:seqcpx`). -/
noncomputable def seqKappa {V : Type u} (σ τ : List V) : ℤ :=
  ∑ i : Fin σ.length, by classical exact if σ.eraseIdx i.1 = τ then (-1 : ℤ) ^ (i : ℕ) else 0

theorem seqKappa_def {V : Type u} (σ τ : List V) :
    seqKappa σ τ =
      ∑ i : Fin σ.length,
        by classical exact if σ.eraseIdx i.1 = τ then (-1 : ℤ) ^ (i : ℕ) else 0 := by rfl

/-- Nonzero sequence incidence implies `τ` is a codimension-1 subsequence of `σ`. -/
theorem seqKappa_ne_zero {V : Type u} {σ τ : List V} (h : seqKappa σ τ ≠ 0) :
    List.Sublist τ σ ∧ (σ.length : ℤ) - 1 = ((τ.length : ℤ) - 1) + 1 := by
  classical
  rw [seqKappa_def] at h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at hi with heq
  · subst heq
    have hlen : (σ.eraseIdx i.1).length = σ.length - 1 := List.length_eraseIdx_of_lt i.2
    have hi_lt : i.1 < σ.length := i.2
    refine ⟨List.eraseIdx_sublist σ i.1, ?_⟩
    rw [hlen]; omega
  · exact absurd rfl hi

private lemma eraseIdx_eraseIdx_of_lt {V : Type u} (σ : List V) {i j : ℕ} (hji : j < i) :
    (σ.eraseIdx i).eraseIdx j = (σ.eraseIdx j).eraseIdx (i - 1) := by
  induction σ generalizing i j with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => omega
    | succ i' =>
      cases j with
      | zero => simp
      | succ j' =>
        simp only [List.eraseIdx_cons_succ, Nat.add_sub_cancel]
        rw [ih (by omega)]
        cases i' with
        | zero => omega
        | succ i'' => simp

private lemma seqKappa_sq_zero_aux {V : Type u} (σ τ : List V) :
    (∑ i : Fin σ.length, ∑ j : Fin (σ.length - 1),
      (by classical exact
        if (σ.eraseIdx i.1).eraseIdx j.1 = τ then (-1 : ℤ) ^ (i.1 + j.1) else 0) : ℤ) = 0 := by
  classical
  cases hlen : σ.length with
  | zero => simp
  | succ m =>
    cases m with
    | zero =>
      simp only [Nat.add_sub_cancel, Fin.isEmpty', Finset.univ_eq_empty, Finset.sum_empty,
        Finset.sum_const_zero]
    | succ k =>
      change ∑ i : Fin (k + 2), ∑ j : Fin (k + 1),
          (if (σ.eraseIdx i.1).eraseIdx j.1 = τ then (-1 : ℤ) ^ (i.1 + j.1) else 0) = 0
      let f : Fin (k + 2) × Fin (k + 1) → ℤ := fun p ↦
        if (σ.eraseIdx p.1.1).eraseIdx p.2.1 = τ then (-1 : ℤ) ^ (p.1.1 + p.2.1) else 0
      let step : Fin (k + 2) × Fin (k + 1) → Fin (k + 2) × Fin (k + 1) := fun p ↦
        if h : p.2.1 < p.1.1 then (⟨p.2.1, by omega⟩, ⟨p.1.1 - 1, by omega⟩)
        else (⟨p.2.1 + 1, by omega⟩, ⟨p.1.1, by omega⟩)
      have hstep : Function.Involutive step := fun p ↦ by
        simp only [step]
        by_cases h : p.2.1 < p.1.1
        · have hnot : ¬ (p.1.1 - 1 < p.2.1) := by omega
          simp only [h, ↓reduceDIte, hnot]; ext <;> simp; omega
        · have hlt : p.1.1 < p.2.1 + 1 := by omega
          simp only [h, ↓reduceDIte, hlt]; ext <;> simp
      let φ := hstep.toPerm
      have hneg : ∀ p, f (φ p) = -f p := fun p ↦ by
        simp only [f, φ, Function.Involutive.coe_toPerm, step]
        by_cases h : p.2.1 < p.1.1
        · simp only [h, ↓reduceDIte]; rw [← eraseIdx_eraseIdx_of_lt σ h]
          split_ifs with heq
          · have hexp : p.1.1 + p.2.1 = (p.2.1 + (p.1.1 - 1)) + 1 := by omega
            rw [hexp, pow_succ]; ring
          · simp
        · simp only [h, ↓reduceDIte]
          have hlt : p.1.1 < p.2.1 + 1 := by omega
          have he := eraseIdx_eraseIdx_of_lt σ hlt
          simp only [Nat.add_sub_cancel] at he; rw [he]
          split_ifs with heq
          · have hexp : p.2.1 + 1 + p.1.1 = (p.1.1 + p.2.1) + 1 := by omega
            rw [hexp, pow_succ]; ring
          · simp
      have h1 : ∑ p : Fin (k + 2) × Fin (k + 1), f p = ∑ p, f (φ p) :=
        (Fintype.sum_equiv φ _ _ (fun _ ↦ rfl)).symm
      have h2 : ∑ p : Fin (k + 2) × Fin (k + 1), f (φ p) = -∑ p, f p := by
        simp [hneg, Finset.sum_neg_distrib]
      have hzero : ∑ p : Fin (k + 2) × Fin (k + 1), f p = 0 := by omega
      simpa [f, Fintype.sum_prod_type] using hzero

/-- Each fixed-dimension layer of finite sequences over a finite vertex type `V` is finite. -/
theorem finite_list_dim_eq (V : Type u) [Finite V] (n : ℤ) :
    Finite {σ : List V // (σ.length : ℤ) - 1 = n} := by
  by_cases hn : -1 ≤ n
  · let m : ℕ := (n + 1).toNat
    have hm : (m : ℤ) = n + 1 := Int.toNat_of_nonneg (by omega)
    let e : {σ : List V // (σ.length : ℤ) - 1 = n} ≃ (Fin m → V) :=
      { toFun := fun σ i ↦ σ.1[i.1]'(by have := σ.2; omega)
        invFun := fun f ↦ ⟨List.ofFn f, by simp [hm]⟩
        left_inv := fun σ ↦ by
          apply Subtype.ext; apply List.ext_getElem
          · simp; have := σ.2; omega
          · intro _ _ _; simp
        right_inv := fun _ ↦ by funext _; simp }
    exact Finite.of_equiv (Fin m → V) e.symm
  · have : IsEmpty {σ : List V // (σ.length : ℤ) - 1 = n} := ⟨fun σ ↦ by have := σ.2; omega⟩
    infer_instance

/-- Boundary-squared-zero identity for the sequence incidence function `seqKappa`. -/
theorem seqKappa_sq_zero {V : Type u} [Finite V] (σ τ : List V) :
    let _ : Finite {ρ : List V // (ρ.length : ℤ) - 1 = ((σ.length : ℤ) - 1) - 1} :=
      finite_list_dim_eq V (((σ.length : ℤ) - 1) - 1)
    let _ : Fintype {ρ : List V // (ρ.length : ℤ) - 1 = ((σ.length : ℤ) - 1) - 1} :=
      Fintype.ofFinite _
    ∑ ρ : {ρ : List V // (ρ.length : ℤ) - 1 = ((σ.length : ℤ) - 1) - 1},
      seqKappa σ ρ.1 * seqKappa ρ.1 τ = 0 := by
  classical
  intro _ _
  by_cases h0 : σ.length = 0
  · exact Finset.sum_eq_zero fun ρ _ ↦ by simp [seqKappa_def, h0]
  · have hsum :
        ∑ ρ : {ρ : List V // (ρ.length : ℤ) - 1 = ((σ.length : ℤ) - 1) - 1},
          seqKappa σ ρ.1 * seqKappa ρ.1 τ =
        ∑ i : Fin σ.length, ∑ j : Fin (σ.length - 1),
          if (σ.eraseIdx i.1).eraseIdx j.1 = τ then (-1 : ℤ) ^ (i.1 + j.1) else 0 := by
      have hterm :
          ∀ ρ : {ρ : List V // (ρ.length : ℤ) - 1 = ((σ.length : ℤ) - 1) - 1},
            seqKappa σ ρ.1 * seqKappa ρ.1 τ =
            ∑ i : Fin σ.length, ∑ j : Fin (σ.length - 1),
              if σ.eraseIdx i.1 = ρ.1 ∧ ρ.1.eraseIdx j.1 = τ then (-1 : ℤ) ^ (i.1 + j.1)
              else 0 := fun ρ ↦ by
        have hρlen : ρ.1.length = σ.length - 1 := by have := ρ.2; omega
        rw [seqKappa_def, seqKappa_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (finCongr hρlen) _ _ fun j ↦ ?_
        simp only [finCongr_apply, Fin.val_cast]
        by_cases h1 : σ.eraseIdx i.1 = ρ.1 <;> by_cases h2 : ρ.1.eraseIdx j.1 = τ <;>
          simp [h1, h2, pow_add]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let ρ₀ : {ρ : List V // (ρ.length : ℤ) - 1 = ((σ.length : ℤ) - 1) - 1} :=
        ⟨σ.eraseIdx i.1, by rw [List.length_eraseIdx_of_lt i.2]; omega⟩
      rw [Finset.sum_eq_single ρ₀]
      · simp [ρ₀]
      · intro ρ _ hne
        have : σ.eraseIdx i.1 ≠ ρ.1 := fun h ↦ hne (Subtype.ext h.symm)
        simp [this]
      · intro hmem; exact absurd (Finset.mem_univ ρ₀) hmem
    rw [hsum]
    exact seqKappa_sq_zero_aux σ τ

/-- Each fixed-dimension layer of a sequence complex `S` over a finite vertex type is finite. -/
theorem SequenceComplex.cellsFinite {V : Type u} [Finite V] (S : SequenceComplex V) (n : ℤ) :
    Finite {σ : {s : List V // s ∈ S.seqs} // (σ.1.length : ℤ) - 1 = n} := by
  have : Finite {σ : List V // (σ.length : ℤ) - 1 = n} := finite_list_dim_eq V n
  refine Finite.of_injective
    (f := fun ξ : {σ : {s : List V // s ∈ S.seqs} // (σ.1.length : ℤ) - 1 = n} ↦
      (⟨ξ.1.1, ξ.2⟩ : {σ : List V // (σ.length : ℤ) - 1 = n})) ?_
  intro a b h
  have hv : a.1.1 = b.1.1 := congrArg (fun x : {σ : List V // (σ.length : ℤ) - 1 = n} ↦ x.1) h
  exact Subtype.ext (Subtype.ext hv)

/-- Boundary-squared-zero identity restricted to a sequence complex `S`. -/
theorem SequenceComplex.kappa_sq_zero {V : Type u} [Finite V] (S : SequenceComplex V)
    (σ τ : {s : List V // s ∈ S.seqs}) :
    let _ : Finite {x : {s : List V // s ∈ S.seqs} //
        (x.1.length : ℤ) - 1 = ((σ.1.length : ℤ) - 1) - 1} :=
      S.cellsFinite (((σ.1.length : ℤ) - 1) - 1)
    let _ : Fintype {x : {s : List V // s ∈ S.seqs} //
        (x.1.length : ℤ) - 1 = ((σ.1.length : ℤ) - 1) - 1} := Fintype.ofFinite _
    ∑ ρ : {x : {s : List V // s ∈ S.seqs} //
        (x.1.length : ℤ) - 1 = ((σ.1.length : ℤ) - 1) - 1},
      seqKappa σ.1 ρ.1.1 * seqKappa ρ.1.1 τ.1 = 0 := by
  classical
  intro _ _
  let _ : Finite {x : List V // (x.length : ℤ) - 1 = ((σ.1.length : ℤ) - 1) - 1} :=
    finite_list_dim_eq V (((σ.1.length : ℤ) - 1) - 1)
  let _ : Fintype {x : List V // (x.length : ℤ) - 1 = ((σ.1.length : ℤ) - 1) - 1} :=
    Fintype.ofFinite _
  let f : {x : {s : List V // s ∈ S.seqs} // (x.1.length : ℤ) - 1 = ((σ.1.length : ℤ) - 1) - 1} →
      {x : List V // (x.length : ℤ) - 1 = ((σ.1.length : ℤ) - 1) - 1} :=
    fun x ↦ ⟨x.1.1, x.2⟩
  have hf_inj : Function.Injective f := fun a b h ↦ by
    have hv : a.1.1 = b.1.1 :=
      congrArg (fun x : {x : List V // (x.length : ℤ) - 1 = ((σ.1.length : ℤ) - 1) - 1} ↦ x.1) h
    exact Subtype.ext (Subtype.ext hv)
  have hmap :
      ∑ ρ : {x : {s : List V // s ∈ S.seqs} // (x.1.length : ℤ) - 1 = ((σ.1.length : ℤ) - 1) - 1},
        seqKappa σ.1 ρ.1.1 * seqKappa ρ.1.1 τ.1 =
      ∑ ρ ∈ Finset.univ.map ⟨f, hf_inj⟩, seqKappa σ.1 ρ.1 * seqKappa ρ.1 τ.1 := by
    rw [Finset.sum_map]; rfl
  rw [hmap]
  have hsub :
      ∑ ρ ∈ Finset.univ.map ⟨f, hf_inj⟩, seqKappa σ.1 ρ.1 * seqKappa ρ.1 τ.1 =
      ∑ ρ : {x : List V // (x.length : ℤ) - 1 = ((σ.1.length : ℤ) - 1) - 1},
        seqKappa σ.1 ρ.1 * seqKappa ρ.1 τ.1 := by
    refine Finset.sum_subset (Finset.subset_univ _) fun ρ _ hρ ↦ ?_
    have hnot : ρ.1 ∉ S.seqs := fun hmem ↦
      hρ (Finset.mem_map.mpr ⟨⟨⟨ρ.1, hmem⟩, ρ.2⟩, Finset.mem_univ _, rfl⟩)
    have h0 : seqKappa σ.1 ρ.1 = 0 := by
      by_contra hne; exact hnot (S.isLower (seqKappa_ne_zero hne).1 σ.2)
    simp [h0]
  rw [hsub]
  exact seqKappa_sq_zero σ.1 τ.1

/-- A sequence complex viewed as an `AbstractCellComplex` (`ex:seqcpx`). -/
@[expose]
noncomputable def SequenceComplex.toAbstractCellComplex {V : Type u} [Fintype V]
    (S : SequenceComplex V) : AbstractCellComplex.{u} where
  Cell := {σ : List V // σ ∈ S.seqs}
  partialOrder :=
    { le := fun σ τ ↦ List.Sublist σ.1 τ.1
      le_refl := fun σ ↦ List.Sublist.refl σ.1
      le_trans := fun _ _ _ h1 h2 ↦ h1.trans h2
      le_antisymm := fun _ _ h1 h2 ↦ Subtype.ext (h1.antisymm h2) }
  dim σ := (σ.1.length : ℤ) - 1
  kappa σ τ := seqKappa σ.1 τ.1
  dim_mono := fun _ _ h ↦ by dsimp only; have := List.Sublist.length_le h; omega
  kappa_ne_zero := fun _ _ h ↦ seqKappa_ne_zero h
  cellsFinite := S.cellsFinite
  kappa_sq_zero := S.kappa_sq_zero

/-- The full sequence complex over `V` directly as an `AbstractCellComplex` with `Cell = List V`. -/
@[expose]
noncomputable def fullSeqCellComplex (V : Type u) [Fintype V] : AbstractCellComplex.{u} where
  Cell := List V
  partialOrder :=
    { le := List.Sublist
      le_refl := List.Sublist.refl
      le_trans := fun _ _ _ h1 h2 ↦ h1.trans h2
      le_antisymm := fun _ _ h1 h2 ↦ h1.antisymm h2 }
  dim σ := (σ.length : ℤ) - 1
  kappa := seqKappa
  dim_mono := fun _ _ h ↦ by dsimp only; have := List.Sublist.length_le h; omega
  kappa_ne_zero := fun _ _ h ↦ seqKappa_ne_zero h
  cellsFinite := finite_list_dim_eq V
  kappa_sq_zero := seqKappa_sq_zero

/-- Cell-type equivalence identifying `fullSeqCellComplex V` with
`(fullSequenceComplex V).toAbstractCellComplex`. -/
def fullSeqCellComplexBridge (V : Type u) [Fintype V] :
    (fullSeqCellComplex V).Cell ≃ (fullSequenceComplex V).toAbstractCellComplex.Cell where
  toFun σ := ⟨σ, by rw [fullSequenceComplex_seqs]; trivial⟩
  invFun σ := σ.1
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem fullSeqCellComplexBridge_apply (V : Type u) [Fintype V] (σ : List V) :
    (fullSeqCellComplexBridge V σ).1 = σ := by rfl

@[simp]
theorem fullSeqCellComplexBridge_symm_apply (V : Type u) [Fintype V]
    (σ : (fullSequenceComplex V).toAbstractCellComplex.Cell) :
    (fullSeqCellComplexBridge V).symm σ = σ.1 := by rfl

/-- `fullSeqCellComplexBridge` preserves dimension and incidence values. -/
theorem fullSeqCellComplexBridge_dim_kappa (V : Type u) [Fintype V] (σ τ : List V) :
    (fullSequenceComplex V).toAbstractCellComplex.dim (fullSeqCellComplexBridge V σ) =
      (fullSeqCellComplex V).dim σ ∧
    (fullSequenceComplex V).toAbstractCellComplex.kappa
      (fullSeqCellComplexBridge V σ) (fullSeqCellComplexBridge V τ) =
      (fullSeqCellComplex V).kappa σ τ := by
  exact ⟨rfl, rfl⟩

/-- Layer-wise equivalence between `(fullSeqCellComplex V).CellAt n` and
`(fullSequenceComplex V).toAbstractCellComplex.CellAt n`. -/
def fullSeqCellAtBridge (V : Type u) [Fintype V] (n : ℤ) :
    (fullSeqCellComplex V).CellAt n ≃
      (fullSequenceComplex V).toAbstractCellComplex.CellAt n where
  toFun σ := ⟨⟨σ.val, by rw [fullSequenceComplex_seqs]; trivial⟩, σ.dim_eq⟩
  invFun σ := ⟨σ.val.1, σ.dim_eq⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem fullSeqCellAtBridge_apply_val (V : Type u) [Fintype V] (n : ℤ)
    (σ : (fullSeqCellComplex V).CellAt n) :
    (fullSeqCellAtBridge V n σ).val.1 = σ.val := by rfl

/-- Underlying `List V` of a cell in `(fullSeqCellComplex V).CellAt n`, exposed as `List V`. -/
@[expose]
def cellList {V : Type u} [Fintype V] {n : ℤ} (σ : (fullSeqCellComplex V).CellAt n) : List V :=
  σ.val

theorem cellList_def {V : Type u} [Fintype V] {n : ℤ} (σ : (fullSeqCellComplex V).CellAt n) :
    cellList σ = σ.val := by rfl

@[simp]
theorem fullSeqCellComplex_dim {V : Type u} [Fintype V] (σ : List V) :
    (fullSeqCellComplex V).dim σ = (σ.length : ℤ) - 1 := by rfl

@[simp]
theorem cellList_dim_eq {V : Type u} [Fintype V] {n : ℤ}
    (σ : (fullSeqCellComplex V).CellAt n) :
    ((cellList σ).length : ℤ) - 1 = n := by
  have h := σ.dim_eq; dsimp [fullSeqCellComplex] at h; rw [cellList_def]; exact h

/-- Length of a cell in `(fullSeqCellComplex V).CellAt ((m : ℤ) - 1)` is `m`. -/
@[simp]
theorem length_cellList_length {V : Type u} [Fintype V] {m : ℕ}
    (σ : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1)) :
    (cellList σ).length = m := by
  have h := σ.dim_eq; dsimp [fullSeqCellComplex] at h; rw [cellList_def]; omega

/-- Length of a cell in `(fullSeqCellComplex V).CellAt (((m : ℤ) - 1) + 1)` is `m + 1`. -/
@[simp]
theorem length_cellList_succ {V : Type u} [Fintype V] {m : ℕ}
    (τ : (fullSeqCellComplex V).CellAt (((m : ℤ) - 1) + 1)) :
    (cellList τ).length = m + 1 := by
  have h := τ.dim_eq; dsimp [fullSeqCellComplex] at h; rw [cellList_def]; omega

/-- Length of a cell in `(fullSeqCellComplex V).CellAt (n : ℤ)` is `n + 1`. -/
@[simp]
theorem length_cellList {V : Type u} [Fintype V] {n : ℕ}
    (σ : (fullSeqCellComplex V).CellAt (n : ℤ)) :
    (cellList σ).length = n + 1 := by
  have h := σ.dim_eq; dsimp [fullSeqCellComplex] at h; rw [cellList_def]; omega

/-- Equivalence identifying cells of length `m` (dimension `m - 1`) with functions `Fin m → V`. -/
def fullSeqCellLengthEquiv (V : Type u) [Fintype V] (m : ℕ) :
    (fullSeqCellComplex V).CellAt ((m : ℤ) - 1) ≃ (Fin m → V) where
  toFun σ i := (cellList σ)[i.1]'(by rw [length_cellList_length]; exact i.2)
  invFun f := ⟨List.ofFn f, by simp [fullSeqCellComplex]⟩
  left_inv σ := by
    ext1
    change List.ofFn (fun i : Fin m ↦ (cellList σ)[i.1]'(by rw [length_cellList_length]; exact i.2))
      = cellList σ
    apply List.ext_getElem
    · simp [length_cellList_length]
    · intro _ _ _; simp
  right_inv _ := by funext _; simp [cellList_def]

theorem fullSeqCellLengthEquiv_apply (V : Type u) [Fintype V] (m : ℕ)
    (σ : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1)) (i : Fin m) :
    fullSeqCellLengthEquiv V m σ i =
      (cellList σ)[i.1]'(by rw [length_cellList_length]; exact i.2) := by rfl

@[simp]
theorem fullSeqCellLengthEquiv_symm_val (V : Type u) [Fintype V] (m : ℕ) (f : Fin m → V) :
    cellList ((fullSeqCellLengthEquiv V m).symm f) = List.ofFn f := by rfl

/-- Equivalence identifying `n`-dimensional cells (length `n + 1`) with `Fin (n + 1) → V`. -/
def fullSeqCellEquiv (V : Type u) [Fintype V] (n : ℕ) :
    (fullSeqCellComplex V).CellAt (n : ℤ) ≃ (Fin (n + 1) → V) where
  toFun σ i := (cellList σ)[i.1]'(by rw [length_cellList]; exact i.2)
  invFun f := ⟨List.ofFn f, by simp [fullSeqCellComplex]⟩
  left_inv σ := by
    ext1
    change List.ofFn (fun i : Fin (n + 1) ↦ (cellList σ)[i.1]'(by rw [length_cellList]; exact i.2))
      = cellList σ
    apply List.ext_getElem
    · simp [length_cellList]
    · intro k h1 h2; rw [List.getElem_ofFn]
  right_inv f := by
    funext i
    change (List.ofFn f)[i.1]'(by rw [List.length_ofFn]; exact i.2) = f i
    rw [List.getElem_ofFn]

theorem fullSeqCellEquiv_apply (V : Type u) [Fintype V] (n : ℕ)
    (σ : (fullSeqCellComplex V).CellAt (n : ℤ)) (i : Fin (n + 1)) :
    fullSeqCellEquiv V n σ i =
      (cellList σ)[i.1]'(by rw [length_cellList]; exact i.2) := by rfl

@[simp]
theorem fullSeqCellEquiv_symm_val (V : Type u) [Fintype V] (n : ℕ) (f : Fin (n + 1) → V) :
    cellList ((fullSeqCellEquiv V n).symm f) = List.ofFn f := by rfl

/-- The `(-1)`-dimensional layer consists solely of the empty sequence. -/
def fullSeqCellNegOneEquiv (V : Type u) [Fintype V] :
    (fullSeqCellComplex V).CellAt (-1) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨[], by simp [fullSeqCellComplex]⟩
  left_inv σ := by
    ext1
    have hlen : (cellList σ).length = 0 := by
      have := σ.dim_eq; dsimp [fullSeqCellComplex] at this; rw [cellList_def]; omega
    exact (List.length_eq_zero_iff.mp hlen).symm
  right_inv _ := rfl

@[simp]
theorem fullSeqCellNegOneEquiv_symm_val (V : Type u) [Fintype V] (u : Unit) :
    cellList ((fullSeqCellNegOneEquiv V).symm u) = [] := by rfl

/-- Cardinality of the length-`m` layer of `fullSeqCellComplex V`. -/
theorem card_fullSeqCellAt_length (V : Type u) [Fintype V] (m : ℕ) :
    Fintype.card ((fullSeqCellComplex V).CellAt ((m : ℤ) - 1)) = Fintype.card V ^ m := by
  rw [Fintype.card_congr (fullSeqCellLengthEquiv V m), Fintype.card_fun, Fintype.card_fin]

/-- Cardinality of the `n`-dimensional layer of `fullSeqCellComplex V`. -/
theorem card_fullSeqCellAt (V : Type u) [Fintype V] (n : ℕ) :
    Fintype.card ((fullSeqCellComplex V).CellAt (n : ℤ)) = Fintype.card V ^ (n + 1) := by
  rw [Fintype.card_congr (fullSeqCellEquiv V n), Fintype.card_fun, Fintype.card_fin]

/-! ### 2. Distributions and conditional length weights (`eq:wpsigma`, `weightsum`) -/

/-- A probability distribution `p : X → [0, 1]` on a sequence complex summing to `1`. -/
@[ext]
structure SeqProbDist (V : Type u) [Fintype V] (S : SequenceComplex V) where
  /-- Probability mass assigned to each cell in `S`. -/
  prob : S.toAbstractCellComplex.Cell → ℝ
  /-- Probabilities are nonnegative. -/
  nonneg : ∀ σ, 0 ≤ prob σ
  /-- The probability family is summable over `S`. -/
  summable : Summable prob
  /-- Total probability mass equals `1`. -/
  tsum_eq_one : ∑' σ, prob σ = 1

/-- Every cell probability in a `SeqProbDist` is at most `1`. -/
theorem SeqProbDist.le_one {V : Type u} [Fintype V] {S : SequenceComplex V}
    (p : SeqProbDist V S) (σ : S.toAbstractCellComplex.Cell) : p.prob σ ≤ 1 := by
  rw [← p.tsum_eq_one]
  exact p.summable.le_tsum σ fun τ _ ↦ p.nonneg τ

/-- The length-conditioned weight `w_p(σ) = p(σ) / ∑_{τ ∈ X_n} p(τ)` (`eq:wpsigma`). -/
noncomputable def condLengthWeight {V : Type u} [Fintype V] {S : SequenceComplex V}
    (p : SeqProbDist V S) {n : ℤ} (σ : S.toAbstractCellComplex.CellAt n) : ℝ :=
  p.prob σ.val / ∑ τ : S.toAbstractCellComplex.CellAt n, p.prob τ.val

theorem condLengthWeight_def {V : Type u} [Fintype V] {S : SequenceComplex V}
    (p : SeqProbDist V S) {n : ℤ} (σ : S.toAbstractCellComplex.CellAt n) :
    condLengthWeight p σ =
      p.prob σ.val / ∑ τ : S.toAbstractCellComplex.CellAt n, p.prob τ.val := by rfl

/-- Length-conditioned weights sum to `1` on every layer with positive total probability
(`weightsum`). -/
theorem sum_condLengthWeight_eq_one {V : Type u} [Fintype V] {S : SequenceComplex V}
    (p : SeqProbDist V S) (n : ℤ)
    (hpos : 0 < ∑ τ : S.toAbstractCellComplex.CellAt n, p.prob τ.val) :
    ∑ σ : S.toAbstractCellComplex.CellAt n, condLengthWeight p σ = 1 := by
  simp_rw [condLengthWeight_def]; rw [← Finset.sum_div, div_self (ne_of_gt hpos)]

/-! ### 3. Independent vertices model on sequences (`def:ind seq`) -/

/-- A strictly positive vertex probability distribution `w : V → ℝ_{>0}` with `∑_v w_v = 1`. -/
@[ext]
structure PositiveSeqWeight (V : Type u) [Fintype V] where
  /-- Weight `w_v` assigned to each vertex `v ∈ V`. -/
  vertexWeight : V → ℝ
  /-- Every vertex weight is strictly positive. -/
  pos : ∀ v, 0 < vertexWeight v
  /-- Vertex weights sum to `1`. -/
  sum_eq_one : ∑ v : V, vertexWeight v = 1

/-- Independent vertices weights `(w_v)_{v ∈ V} ∈ (0, 1)^{|V|}` summing to `1` (`def:ind seq`). -/
@[ext]
structure IndSeqWeight (V : Type u) [Fintype V] extends PositiveSeqWeight V where
  /-- Every vertex weight is strictly less than `1`. -/
  lt_one : ∀ v, vertexWeight v < 1

/-- Any vertex set supporting a `PositiveSeqWeight` is nonempty. -/
theorem PositiveSeqWeight.nonempty {V : Type u} [Fintype V] (w : PositiveSeqWeight V) :
    Nonempty V := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hsum : ∑ v : V, w.vertexWeight v = 0 := Finset.sum_eq_zero fun v _ ↦ isEmptyElim v
  linarith [w.sum_eq_one]

/-- Any vertex set supporting an `IndSeqWeight` is nonempty. -/
theorem IndSeqWeight.nonempty {V : Type u} [Fintype V] (w : IndSeqWeight V) : Nonempty V :=
  w.toPositiveSeqWeight.nonempty

/-- Any vertex set supporting an `IndSeqWeight` has at least two vertices. -/
theorem IndSeqWeight.two_le_card {V : Type u} [Fintype V] (w : IndSeqWeight V) :
    2 ≤ Fintype.card V := by
  by_contra hlt
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr w.nonempty
  have hcard : Fintype.card V = 1 := by omega
  obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.mp hcard
  have hsum : ∑ u : V, w.vertexWeight u = w.vertexWeight v := by
    rw [Finset.sum_eq_single v]
    · intro u _ huv; exact absurd (hv u) huv
    · intro hmem; exact absurd (Finset.mem_univ v) hmem
  linarith [w.sum_eq_one, w.lt_one v]

/-- Product cell weight `w((v_0, ..., v_n)) = ∏_i w_{v_i}` on `fullSeqCellComplex V`
(`def:ind seq`). -/
def PositiveSeqWeight.toCellWeight {V : Type u} [Fintype V] (w : PositiveSeqWeight V) :
    PositiveCellWeight (fullSeqCellComplex V) where
  weight σ := (σ.map w.vertexWeight).prod
  pos σ := List.prod_pos fun r hr ↦ by
    rcases List.mem_map.mp hr with ⟨v, _, rfl⟩; exact w.pos v

theorem PositiveSeqWeight.toCellWeight_def {V : Type u} [Fintype V] (w : PositiveSeqWeight V)
    (σ : List V) :
    w.toCellWeight.weight σ = (σ.map w.vertexWeight).prod := by rfl

@[simp]
theorem PositiveSeqWeight.toCellWeight_nil {V : Type u} [Fintype V] (w : PositiveSeqWeight V) :
    w.toCellWeight.weight ([] : List V) = 1 := by
  simp [toCellWeight_def]

@[simp]
theorem PositiveSeqWeight.toCellWeight_cons {V : Type u} [Fintype V] (w : PositiveSeqWeight V)
    (v : V) (σ : List V) :
    w.toCellWeight.weight (v :: σ : List V) = w.vertexWeight v * w.toCellWeight.weight σ := by
  simp [toCellWeight_def]

@[simp]
theorem PositiveSeqWeight.toCellWeight_ofFn {V : Type u} [Fintype V] (w : PositiveSeqWeight V)
    {m : ℕ} (f : Fin m → V) :
    w.toCellWeight.weight (List.ofFn f : List V) = ∏ i : Fin m, w.vertexWeight (f i) := by
  rw [toCellWeight_def, List.map_ofFn, List.prod_ofFn]; rfl

/-- Product formula for `w.toCellWeight.weight` on a length-`m` cell via
`fullSeqCellLengthEquiv`. -/
theorem PositiveSeqWeight.toCellWeight_cellAt_length {V : Type u} [Fintype V]
    (w : PositiveSeqWeight V) (m : ℕ)
    (σ : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1)) :
    w.toCellWeight.weight σ.val =
      ∏ i : Fin m, w.vertexWeight (fullSeqCellLengthEquiv V m σ i) := by
  have hσ : σ = (fullSeqCellLengthEquiv V m).symm (fullSeqCellLengthEquiv V m σ) :=
    ((fullSeqCellLengthEquiv V m).symm_apply_apply σ).symm
  conv_lhs => rw [hσ]
  exact w.toCellWeight_ofFn (fullSeqCellLengthEquiv V m σ)

/-- Product formula for `w.toCellWeight.weight` on an `n`-dimensional cell via
`fullSeqCellEquiv`. -/
theorem PositiveSeqWeight.toCellWeight_cellAt {V : Type u} [Fintype V]
    (w : PositiveSeqWeight V) (n : ℕ) (σ : (fullSeqCellComplex V).CellAt (n : ℤ)) :
    w.toCellWeight.weight σ.val =
      ∏ i : Fin (n + 1), w.vertexWeight (fullSeqCellEquiv V n σ i) := by
  have hσ : σ = (fullSeqCellEquiv V n).symm (fullSeqCellEquiv V n σ) :=
    ((fullSeqCellEquiv V n).symm_apply_apply σ).symm
  conv_lhs => rw [hσ]
  exact w.toCellWeight_ofFn (fullSeqCellEquiv V n σ)

/-- Independent-vertices weights sum to `1` on every layer `X_{m-1}` for all `m : ℕ`
(Section 2.3). -/
theorem sum_toCellWeight_eq_one {V : Type u} [Fintype V] (w : PositiveSeqWeight V) (m : ℕ) :
    ∑ σ : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1), w.toCellWeight.weight σ.val = 1 := by
  rw [Fintype.sum_equiv (fullSeqCellLengthEquiv V m)
    (fun σ ↦ w.toCellWeight.weight σ.val)
    (fun f : Fin m → V ↦ ∏ i : Fin m, w.vertexWeight (f i))
    (fun σ ↦ w.toCellWeight_cellAt_length m σ), ← Fintype.prod_sum]
  simp [w.sum_eq_one]

/-! ### 4. Sequence relation, editing operations, and compositions (`defs`, `compositions`) -/

/-- Two sequences of equal length are swapped (`σ ⋈ τ`) if they agree at every position except
possibly one (`defs` (1)). -/
def Swapped {V : Type u} (σ τ : List V) : Prop :=
  σ.length = τ.length ∧
    ∃ i : ℕ, ∀ (j : ℕ) (h1 : j < σ.length) (h2 : j < τ.length), j ≠ i → σ[j] = τ[j]

theorem Swapped_def {V : Type u} (σ τ : List V) :
    Swapped σ τ ↔
      σ.length = τ.length ∧
        ∃ i : ℕ, ∀ (j : ℕ) (h1 : j < σ.length) (h2 : j < τ.length), j ≠ i → σ[j] = τ[j] :=
  Iff.rfl

/-- Every sequence is swapped with itself (`σ ⋈ σ`). -/
theorem Swapped.refl {V : Type u} (σ : List V) : Swapped σ σ :=
  ⟨rfl, 0, fun _ _ _ _ ↦ rfl⟩

/-- The swapped relation `⋈` is symmetric. -/
theorem Swapped.symm {V : Type u} {σ τ : List V} (h : Swapped σ τ) : Swapped τ σ := by
  rcases h with ⟨hlen, i, hi⟩
  exact ⟨hlen.symm, i, fun j h1 h2 hj ↦ (hi j h2 h1 hj).symm⟩

/-- Glue (insert) vertex `a` into sequence `σ` at position `i` (`defs` (2)). -/
def glueSeq {V : Type u} (σ : List V) (i : Fin (σ.length + 1)) (a : V) : List V :=
  σ.insertIdx i.1 a

theorem glueSeq_def {V : Type u} (σ : List V) (i : Fin (σ.length + 1)) (a : V) :
    glueSeq σ i a = σ.insertIdx i.1 a := by rfl

@[simp]
theorem length_glueSeq {V : Type u} (σ : List V) (i : Fin (σ.length + 1)) (a : V) :
    (glueSeq σ i a).length = σ.length + 1 := by
  rw [glueSeq_def, List.length_insertIdx_of_le_length (Nat.lt_succ_iff.mp i.2)]

/-- Indexing `glueSeq σ i a` strictly before position `i` (`defs` (2)). -/
theorem getElem_glueSeq_lt {V : Type u} (σ : List V) (i : Fin (σ.length + 1)) (a : V)
    {j : ℕ} (hj : j < i.1) :
    (glueSeq σ i a)[j]'(by rw [length_glueSeq]; omega) = σ[j]'(by omega) := by
  simp only [glueSeq_def]
  exact List.getElem_insertIdx_of_lt hj _

/-- Indexing `glueSeq σ i a` at position `i` yields `a` (`defs` (2)). -/
@[simp]
theorem getElem_glueSeq_eq {V : Type u} (σ : List V) (i : Fin (σ.length + 1)) (a : V) :
    (glueSeq σ i a)[i.1]'(by rw [length_glueSeq]; exact i.2) = a := by
  simp only [glueSeq_def]
  exact List.getElem_insertIdx_self _

/-- Indexing `glueSeq σ i a` strictly after position `i` (`defs` (2)). -/
theorem getElem_glueSeq_gt {V : Type u} (σ : List V) (i : Fin (σ.length + 1)) (a : V)
    {j : ℕ} (hj : i.1 < j) (hjb : j < (glueSeq σ i a).length) :
    (glueSeq σ i a)[j]'hjb = σ[j - 1]'(by rw [length_glueSeq] at hjb; omega) := by
  simp only [glueSeq_def]
  exact List.getElem_insertIdx_of_gt hj _

/-- Remove the vertex at position `i` from sequence `σ` (`defs` (3)). -/
def removeSeq {V : Type u} (σ : List V) (i : Fin σ.length) : List V :=
  σ.eraseIdx i.1

theorem removeSeq_def {V : Type u} (σ : List V) (i : Fin σ.length) :
    removeSeq σ i = σ.eraseIdx i.1 := by rfl

@[simp]
theorem length_removeSeq {V : Type u} (σ : List V) (i : Fin σ.length) :
    (removeSeq σ i).length = σ.length - 1 := by
  rw [removeSeq_def, List.length_eraseIdx_of_lt i.2]

/-- Indexing `removeSeq σ i` strictly before position `i` (`defs` (3)). -/
theorem getElem_removeSeq_lt {V : Type u} (σ : List V) (i : Fin σ.length)
    {j : ℕ} (hj : j < i.1) :
    (removeSeq σ i)[j]'(by rw [length_removeSeq]; omega) = σ[j]'(by omega) := by
  simp only [removeSeq_def]
  exact List.getElem_eraseIdx_of_lt _ hj

/-- Indexing `removeSeq σ i` at or after position `i` (`defs` (3)). -/
theorem getElem_removeSeq_ge {V : Type u} (σ : List V) (i : Fin σ.length)
    {j : ℕ} (hj : i.1 ≤ j) (hjb : j < (removeSeq σ i).length) :
    (removeSeq σ i)[j]'hjb = σ[j + 1]'(by rw [length_removeSeq] at hjb; omega) := by
  simp only [removeSeq_def]
  exact List.getElem_eraseIdx_of_ge _ hj

/-- Swap (replace) the vertex at position `i` in `σ` with `a` (`defs` (4)). -/
def swapSeq {V : Type u} (σ : List V) (i : Fin σ.length) (a : V) : List V :=
  σ.set i.1 a

theorem swapSeq_def {V : Type u} (σ : List V) (i : Fin σ.length) (a : V) :
    swapSeq σ i a = σ.set i.1 a := by rfl

@[simp]
theorem length_swapSeq {V : Type u} (σ : List V) (i : Fin σ.length) (a : V) :
    (swapSeq σ i a).length = σ.length := by
  rw [swapSeq_def, List.length_set]

@[simp]
theorem getElem_swapSeq_self {V : Type u} (σ : List V) (i : Fin σ.length) (a : V) :
    (swapSeq σ i a)[i.1]'(by rw [length_swapSeq]; exact i.2) = a := by
  simp [swapSeq_def]

theorem getElem_swapSeq_of_ne {V : Type u} (σ : List V) (i : Fin σ.length) (a : V)
    {j : ℕ} (hj : j < σ.length) (hne : j ≠ i.1) :
    (swapSeq σ i a)[j]'(by rw [length_swapSeq]; exact hj) = σ[j]'hj := by
  simp [swapSeq_def, List.getElem_set_of_ne (Ne.symm hne)]

/-- `swapSeq σ i a` is swapped with `σ` (`defs` (4)). -/
theorem swapped_swapSeq {V : Type u} (σ : List V) (i : Fin σ.length) (a : V) :
    Swapped (swapSeq σ i a) σ :=
  ⟨length_swapSeq σ i a, i.1, fun _ _ h2 hne ↦ getElem_swapSeq_of_ne σ i a h2 hne⟩

@[simp]
theorem swapSeq_self {V : Type u} (σ : List V) (i : Fin σ.length) :
    swapSeq σ i (σ[i.1]'i.2) = σ := by
  simp [swapSeq_def]

/-- `swap(σ, i, a) = glue(remove(σ, i), i, a)` (`compositions`). -/
theorem swapSeq_eq_glue_remove {V : Type u} (σ : List V) (i : Fin σ.length) (a : V) :
    swapSeq σ i a = glueSeq (removeSeq σ i) ⟨i.1, by rw [length_removeSeq]; omega⟩ a := by
  apply List.ext_getElem
  · have hi := i.2; simp; omega
  · intro j hj1 hj2
    rcases lt_trichotomy j i.1 with hlt | rfl | hgt
    · rw [getElem_swapSeq_of_ne σ i a (by simpa using hj1) (ne_of_lt hlt),
        getElem_glueSeq_lt _ _ _ hlt, getElem_removeSeq_lt _ _ hlt]
    · rw [getElem_swapSeq_self, getElem_glueSeq_eq]
    · rw [getElem_swapSeq_of_ne σ i a (by simpa using hj1) (ne_of_gt hgt),
        getElem_glueSeq_gt _ _ _ hgt hj2, getElem_removeSeq_ge _ _ (by omega)]
      congr 1; omega

/-- `swap(σ, i, a) = remove(glue(σ, i, a), i + 1)` (`compositions`). -/
theorem swapSeq_eq_remove_glue {V : Type u} (σ : List V) (i : Fin σ.length) (a : V) :
    swapSeq σ i a =
      removeSeq (glueSeq σ ⟨i.1, by omega⟩ a) ⟨i.1 + 1, by rw [length_glueSeq]; omega⟩ := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    rcases lt_trichotomy j i.1 with hlt | rfl | hgt
    · rw [getElem_swapSeq_of_ne σ i a (by simpa using hj1) (ne_of_lt hlt),
        getElem_removeSeq_lt _ _ (by dsimp; omega), getElem_glueSeq_lt _ _ _ hlt]
    · rw [getElem_swapSeq_self, getElem_removeSeq_lt _ _ (by dsimp; omega), getElem_glueSeq_eq]
    · rw [getElem_swapSeq_of_ne σ i a (by simpa using hj1) (ne_of_gt hgt),
        getElem_removeSeq_ge _ _ (by dsimp; omega) hj2,
        getElem_glueSeq_gt _ _ _ (by dsimp; omega)]
      simp

/-- Commutation `remove(glue(σ, i, a), j) = glue(remove(σ, j), i - 1, a)` for `j < i`
(`compositions`). -/
theorem removeSeq_glueSeq_lt {V : Type u} (σ : List V) (i : Fin (σ.length + 1)) (a : V)
    (j : Fin (glueSeq σ i a).length) (hji : j.1 < i.1) :
    removeSeq (glueSeq σ i a) j =
      glueSeq (removeSeq σ ⟨j.1, by omega⟩)
        ⟨i.1 - 1, by rw [length_removeSeq]; omega⟩ a := by
  apply List.ext_getElem
  · have hi := i.2; simp; omega
  · intro k hk1 hk2
    have hklen : k < σ.length := by simpa using hk1
    rcases lt_trichotomy k (i.1 - 1) with hlt | heq | hgt
    · rw [getElem_glueSeq_lt _ _ _ (by dsimp; exact hlt)]
      by_cases hkj : k < j.1
      · rw [getElem_removeSeq_lt _ _ hkj, getElem_glueSeq_lt _ _ _ (by omega),
          getElem_removeSeq_lt _ _ (by dsimp; exact hkj)]
      · rw [getElem_removeSeq_ge _ _ (by omega) hk1, getElem_glueSeq_lt _ _ _ (by omega),
          getElem_removeSeq_ge _ _ (by dsimp; omega)]
    · rw [getElem_removeSeq_ge _ _ (by omega) hk1]
      have hk1eq : k + 1 = i.1 := by omega
      have hkeq : k = (⟨i.1 - 1, by rw [length_removeSeq]; omega⟩ :
          Fin ((removeSeq σ ⟨j.1, by omega⟩).length + 1)).1 := heq
      conv_lhs => simp only [hk1eq]
      rw [getElem_glueSeq_eq]
      conv_rhs => simp only [hkeq]
      rw [getElem_glueSeq_eq]
    · rw [getElem_removeSeq_ge _ _ (by omega) hk1, getElem_glueSeq_gt _ _ _ (by omega),
        getElem_glueSeq_gt _ _ _ (by dsimp; exact hgt) hk2,
        getElem_removeSeq_ge _ _ (by dsimp; omega)]
      congr 1; omega

/-- Cancellation `remove(glue(σ, i, a), i) = σ` (`compositions`). -/
theorem removeSeq_glueSeq_eq {V : Type u} (σ : List V) (i : Fin (σ.length + 1)) (a : V)
    (j : Fin (glueSeq σ i a).length) (hji : j.1 = i.1) :
    removeSeq (glueSeq σ i a) j = σ := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    by_cases hki : k < i.1
    · rw [getElem_removeSeq_lt _ _ (by omega), getElem_glueSeq_lt _ _ _ hki]
    · rw [getElem_removeSeq_ge _ _ (by omega) hk1, getElem_glueSeq_gt _ _ _ (by omega)]
      simp

/-- Commutation `remove(glue(σ, i, a), j) = glue(remove(σ, j - 1), i, a)` for `i < j`
(`compositions`). -/
theorem removeSeq_glueSeq_gt {V : Type u} (σ : List V) (i : Fin (σ.length + 1)) (a : V)
    (j : Fin (glueSeq σ i a).length) (hij : i.1 < j.1) :
    removeSeq (glueSeq σ i a) j =
      glueSeq (removeSeq σ ⟨j.1 - 1, by have h := j.2; simp only [length_glueSeq] at h; omega⟩)
        ⟨i.1, by rw [length_removeSeq]; have h := j.2; simp only [length_glueSeq] at h; omega⟩
        a := by
  have hjlen : j.1 < σ.length + 1 := by have h := j.2; simp only [length_glueSeq] at h; exact h
  apply List.ext_getElem
  · simp; omega
  · intro k hk1 hk2
    rcases lt_trichotomy k i.1 with hlt | rfl | hgt
    · rw [getElem_removeSeq_lt _ _ (by omega), getElem_glueSeq_lt _ _ _ hlt,
        getElem_glueSeq_lt _ _ _ (by dsimp; exact hlt), getElem_removeSeq_lt _ _ (by dsimp; omega)]
    · rw [getElem_removeSeq_lt _ _ hij, getElem_glueSeq_eq]
      symm
      exact getElem_glueSeq_eq (removeSeq σ ⟨j.1 - 1, by omega⟩)
        ⟨i.1, by rw [length_removeSeq]; omega⟩ a
    · rw [getElem_glueSeq_gt _ _ _ (by dsimp; exact hgt) hk2]
      by_cases hkj : k < j.1
      · rw [getElem_removeSeq_lt _ _ hkj, getElem_glueSeq_gt _ _ _ hgt,
          getElem_removeSeq_lt _ _ (by dsimp; omega)]
      · rw [getElem_removeSeq_ge _ _ (by omega) hk1, getElem_glueSeq_gt _ _ _ (by omega),
          getElem_removeSeq_ge _ _ (by dsimp; omega)]
        congr 1; omega

/-- Product weight of `glueSeq σ i a` under an independent vertices weight. -/
theorem PositiveSeqWeight.toCellWeight_glueSeq {V : Type u} [Fintype V]
    (w : PositiveSeqWeight V) (σ : List V) (i : Fin (σ.length + 1)) (a : V) :
    w.toCellWeight.weight (glueSeq σ i a) = w.vertexWeight a * w.toCellWeight.weight σ := by
  rw [toCellWeight_def, toCellWeight_def, glueSeq_def]
  have hperm : (σ.insertIdx i.1 a).Perm (a :: σ) :=
    List.perm_insertIdx a σ (Nat.lt_succ_iff.mp i.2)
  simpa using (hperm.map w.vertexWeight).prod_eq

/-- Product weight relation for `removeSeq σ i` under an independent vertices weight. -/
theorem PositiveSeqWeight.toCellWeight_removeSeq {V : Type u} [Fintype V]
    (w : PositiveSeqWeight V) (σ : List V) (i : Fin σ.length) :
    w.vertexWeight (σ[i.1]'i.2) * w.toCellWeight.weight (removeSeq σ i) =
      w.toCellWeight.weight σ := by
  have hglue : glueSeq (removeSeq σ i) ⟨i.1, by rw [length_removeSeq]; omega⟩ (σ[i.1]'i.2) = σ := by
    rw [← swapSeq_eq_glue_remove, swapSeq_self]
  conv_rhs => rw [← hglue, w.toCellWeight_glueSeq]

/-- Cell-level gluing `CellAt (m - 1) → CellAt ((m - 1) + 1)`. -/
def glueCell {V : Type u} [Fintype V] {m : ℕ}
    (σ : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1)) (i : Fin (m + 1)) (a : V) :
    (fullSeqCellComplex V).CellAt (((m : ℤ) - 1) + 1) :=
  ⟨glueSeq (cellList σ) (i.cast (by rw [length_cellList_length])) a, by
    dsimp [fullSeqCellComplex]; rw [length_glueSeq, length_cellList_length]; omega⟩

@[simp]
theorem glueCell_val {V : Type u} [Fintype V] {m : ℕ}
    (σ : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1)) (i : Fin (m + 1)) (a : V) :
    cellList (glueCell σ i a) =
      glueSeq (cellList σ) (i.cast (by rw [length_cellList_length])) a := by rfl

/-- Cell-level removal `CellAt ((m - 1) + 1) → CellAt (m - 1)`. -/
def removeCell {V : Type u} [Fintype V] {m : ℕ}
    (τ : (fullSeqCellComplex V).CellAt (((m : ℤ) - 1) + 1)) (i : Fin (m + 1)) :
    (fullSeqCellComplex V).CellAt ((m : ℤ) - 1) :=
  ⟨removeSeq (cellList τ) (i.cast (by rw [length_cellList_succ])), by
    dsimp [fullSeqCellComplex]; rw [length_removeSeq, length_cellList_succ]; omega⟩

@[simp]
theorem removeCell_val {V : Type u} [Fintype V] {m : ℕ}
    (τ : (fullSeqCellComplex V).CellAt (((m : ℤ) - 1) + 1)) (i : Fin (m + 1)) :
    cellList (removeCell τ i) =
      removeSeq (cellList τ) (i.cast (by rw [length_cellList_succ])) := by rfl

/-- Cell-level removal downward `CellAt (m - 1) → CellAt ((m - 1) - 1)`. -/
def removeCellPrev {V : Type u} [Fintype V] {m : ℕ}
    (σ : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1)) (j : Fin m) :
    (fullSeqCellComplex V).CellAt (((m : ℤ) - 1) - 1) :=
  ⟨removeSeq (cellList σ) (j.cast (by rw [length_cellList_length])), by
    have hj := j.2; dsimp [fullSeqCellComplex]
    rw [length_removeSeq, length_cellList_length]; omega⟩

@[simp]
theorem removeCellPrev_val {V : Type u} [Fintype V] {m : ℕ}
    (σ : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1)) (j : Fin m) :
    cellList (removeCellPrev σ j) =
      removeSeq (cellList σ) (j.cast (by rw [length_cellList_length])) := by rfl

/-- Cell-level vertex swap on `CellAt (m - 1)`. -/
def swapCell {V : Type u} [Fintype V] {m : ℕ}
    (σ : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1)) (i : Fin m) (a : V) :
    (fullSeqCellComplex V).CellAt ((m : ℤ) - 1) :=
  ⟨swapSeq (cellList σ) (i.cast (by rw [length_cellList_length])) a, by
    dsimp [fullSeqCellComplex]; rw [length_swapSeq, length_cellList_length]⟩

@[simp]
theorem swapCell_val {V : Type u} [Fintype V] {m : ℕ}
    (σ : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1)) (i : Fin m) (a : V) :
    cellList (swapCell σ i a) =
      swapSeq (cellList σ) (i.cast (by rw [length_cellList_length])) a := by rfl

@[simp]
theorem fullSeqCellLengthEquiv_swapCell {V : Type u} [Fintype V] {m : ℕ}
    (σ : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1)) (i : Fin m) (a : V) :
    fullSeqCellLengthEquiv V m (swapCell σ i a) =
      Function.update (fullSeqCellLengthEquiv V m σ) i a := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp only [fullSeqCellLengthEquiv_apply, Function.update_self, swapCell_val]
    exact getElem_swapSeq_self (cellList σ) (j.cast (by rw [length_cellList_length])) a
  · have hne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
    simp only [fullSeqCellLengthEquiv_apply, Function.update_of_ne hji, swapCell_val]
    exact getElem_swapSeq_of_ne (cellList σ) (i.cast (by rw [length_cellList_length])) a
      (by rw [length_cellList_length]; exact j.2) hne

@[simp]
theorem swapCell_self {V : Type u} [Fintype V] {m : ℕ}
    (σ : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1)) (i : Fin m) :
    swapCell σ i (fullSeqCellLengthEquiv V m σ i) = σ := by
  apply (fullSeqCellLengthEquiv V m).injective; simp

/-- Cell-level composition `(σ^{\times_j})^{+_i:a}` staying inside `CellAt (m - 1)`. -/
def glueRemoveCell {V : Type u} [Fintype V] {m : ℕ}
    (σ : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1)) (j i : Fin m) (a : V) :
    (fullSeqCellComplex V).CellAt ((m : ℤ) - 1) :=
  ⟨glueSeq (cellList (removeCellPrev σ j))
      (i.cast (by
        have hj := j.2
        rw [removeCellPrev_val, length_removeSeq, length_cellList_length]; omega)) a, by
    have hj := j.2; dsimp [fullSeqCellComplex]
    rw [length_glueSeq, removeCellPrev_val, length_removeSeq, length_cellList_length]; omega⟩

@[simp]
theorem glueRemoveCell_val {V : Type u} [Fintype V] {m : ℕ}
    (σ : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1)) (j i : Fin m) (a : V) :
    cellList (glueRemoveCell σ j i a) =
      glueSeq (cellList (removeCellPrev σ j))
        (i.cast (by
          have hj := j.2
          rw [removeCellPrev_val, length_removeSeq, length_cellList_length]; omega)) a := by rfl

@[simp]
theorem glueRemoveCell_diag {V : Type u} [Fintype V] {m : ℕ}
    (σ : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1)) (i : Fin m) (a : V) :
    glueRemoveCell σ i i a = swapCell σ i a := by
  ext1
  exact (swapSeq_eq_glue_remove (cellList σ) (i.cast (by rw [length_cellList_length])) a).symm

/-- Cell-level vertex swap on `CellAt (n : ℤ)` for natural degree `n : ℕ`. -/
def swapCellNat {V : Type u} [Fintype V] {n : ℕ}
    (σ : (fullSeqCellComplex V).CellAt (n : ℤ)) (i : Fin (n + 1)) (a : V) :
    (fullSeqCellComplex V).CellAt (n : ℤ) :=
  ⟨swapSeq (cellList σ) (i.cast (by rw [length_cellList])) a, by
    dsimp [fullSeqCellComplex]; rw [length_swapSeq, length_cellList]; omega⟩

@[simp]
theorem swapCellNat_val {V : Type u} [Fintype V] {n : ℕ}
    (σ : (fullSeqCellComplex V).CellAt (n : ℤ)) (i : Fin (n + 1)) (a : V) :
    cellList (swapCellNat σ i a) =
      swapSeq (cellList σ) (i.cast (by rw [length_cellList])) a := by rfl

@[simp]
theorem fullSeqCellEquiv_swapCellNat {V : Type u} [Fintype V] {n : ℕ}
    (σ : (fullSeqCellComplex V).CellAt (n : ℤ)) (i : Fin (n + 1)) (a : V) :
    fullSeqCellEquiv V n (swapCellNat σ i a) =
      Function.update (fullSeqCellEquiv V n σ) i a := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp only [fullSeqCellEquiv_apply, Function.update_self, swapCellNat_val]
    exact getElem_swapSeq_self (cellList σ) (j.cast (by rw [length_cellList])) a
  · have hne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
    simp only [fullSeqCellEquiv_apply, Function.update_of_ne hji, swapCellNat_val]
    exact getElem_swapSeq_of_ne (cellList σ) (i.cast (by rw [length_cellList])) a
      (by rw [length_cellList]; exact j.2) hne

@[simp]
theorem swapCellNat_self {V : Type u} [Fintype V] {n : ℕ}
    (σ : (fullSeqCellComplex V).CellAt (n : ℤ)) (i : Fin (n + 1)) :
    swapCellNat σ i (fullSeqCellEquiv V n σ i) = σ := by
  apply (fullSeqCellEquiv V n).injective; simp

@[simp]
theorem swapCellNat_swapCellNat_self {V : Type u} [Fintype V] {n : ℕ}
    (σ : (fullSeqCellComplex V).CellAt (n : ℤ)) (i : Fin (n + 1)) (a b : V) :
    swapCellNat (swapCellNat σ i a) i b = swapCellNat σ i b := by
  apply (fullSeqCellEquiv V n).injective; simp

end

end Papers.arxiv_2310_10969

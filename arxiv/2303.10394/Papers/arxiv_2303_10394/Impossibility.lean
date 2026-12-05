module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Pelc, "Explorable families of
   graphs", arXiv:2303.10394, https://arxiv.org/abs/2303.10394. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10394.GadgetGraphs
public import Papers.arxiv_2303_10394.OracleModel
public import Papers.arxiv_2303_10394.Characterization
public import Mathlib.Computability.RE
public import Mathlib.Computability.PartrecCode

import Mathlib.Computability.Primrec.List

/-!
# Impossibility of Universal Algorithmic Exploration and Undecidability

This module formalizes the negative results of Section 3 ( and the recursive
family variant at `main.tex:434-436`) and the undecidability remark of Section 4 (`main.tex:443`)
of Andrzej Pelc, *"Explorable families of graphs"* (`arXiv:2303.10394`).

## Main definitions

* `baseFamily`: the lollipop-ring family `{C_{i+3} : i ≥ 0}` (`main.tex:371`).
* `pelcOriginalFamily`: the proof family `{C_3, …, C_{r+2}, D_{r+1}, D_{r+2}, …}` constructed at
  `main.tex:385-386`.
* `repairedFamily`: the repaired family replacing only index `r` by `D_m` and filling `i > r` with
  larger lollipop rings `C_{8m+i+3}`, which is genuinely explorable and proves Theorem 3.2.
* `ComputesCanonEnum`: predicate that a `Nat.Partrec.Code` computes `canonEnum F`.
* `OracleDecider`, `runDecider`, `DecidesBoolOracle`: oracle decision-procedure model for
  Section 4.

## Main results

* `pelcOriginalFamily_not_explorable`: compiling disproof showing that `pelcOriginalFamily r` is
  not explorable whenever `r ≥ 1` (see `README.md`, `## Formalization Notes`).
* `repairedFamily_isExplorable`: `repairedFamily r m hm` is infinite, explorable, and has both a
  computable canonical enumeration and a computable membership predicate.
* `no_universal_enum_oracle_alg` (Theorem 3.2 / ): no oracle algorithm querying
  `canonEnum F` explores every graph of every infinite recursively enumerable explorable family.
* `no_universal_dec_oracle_alg` (`main.tex:434-436`): no oracle algorithm querying the membership
  decider of `F` explores every graph of every infinite recursive explorable family.
* `no_universal_code_alg`: white-box strengthening via Kleene's Recursion Theorem — no computable
  algorithm given the source code `c : Nat.Partrec.Code` of `canonEnum F` explores every graph of
  every infinite recursively enumerable explorable family.
* `not_exists_oracle_explorability_decider` & `not_exists_code_explorability_decider`
  (Section 4, `main.tex:443`): explorability of recursively enumerable families is undecidable
  both in the enumeration-oracle model and in the white-box program-code model.
-/

public section

namespace Papers.arxiv_2303_10394

open Cslib.Distributed.LocalGraph

/-! ### General helpers for size-strictly-increasing canonical enumerations -/

private theorem size_strictMono_implies_strictMono {f : ℕ → CanonGraph}
    (hSize : ∀ i, (f i).1.size < (f (i + 1)).1.size) : StrictMono f := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  exact Subtype.mk_lt_mk.2 (FinPortGraph.lt_of_size_lt (hSize i))

private theorem le_size_of_size_strictMono {f : ℕ → CanonGraph}
    (hSize : ∀ i, (f i).1.size < (f (i + 1)).1.size) (i : ℕ) : i ≤ (f i).1.size := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hlt := hSize i
    omega

private theorem primrecPred_range_of_size_strictMono {f : ℕ → CanonGraph}
    (hSize : ∀ i, (f i).1.size < (f (i + 1)).1.size) (hf : Primrec f) :
    PrimrecPred (· ∈ Set.range f) := by
  have hR : PrimrecRel (fun i (G : CanonGraph) => f i = G) :=
    Primrec.eq.comp (hf.comp Primrec.fst) Primrec.snd
  have hEx : PrimrecRel (fun (L : List ℕ) (G : CanonGraph) => ∃ i ∈ L, f i = G) :=
    hR.exists_mem_list
  have hRng : Primrec fun G : CanonGraph => List.range (G.1.size + 1) :=
    Primrec.list_range.comp (Primrec.nat_add.comp
      (Primrec.list_length.comp (FinPortGraph.primrec_adjList.comp primrec_canonGraph_val))
      (Primrec.const 1))
  have hPred : PrimrecPred fun G : CanonGraph => ∃ i ∈ List.range (G.1.size + 1), f i = G :=
    hEx.comp hRng Primrec.id
  have hEq : (fun G : CanonGraph => ∃ i ∈ List.range (G.1.size + 1), f i = G) =
      (· ∈ Set.range f) := by
    funext G
    apply propext
    constructor
    · rintro ⟨i, _, hi⟩
      exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, List.mem_range.2 (Nat.lt_succ_of_le (le_size_of_size_strictMono hSize i)), rfl⟩
  rwa [← hEq]

private theorem canonRep_truncatedView_ne {H₁ H₂ : FinPortGraph} {d : ℕ}
    (hne : ∀ (u₁ : Fin H₁.size) (u₂ : Fin H₂.size),
      truncatedView H₁.toPortNumbering u₁ d ≠ truncatedView H₂.toPortNumbering u₂ d)
    (v₁ : Fin (canonRep H₁).1.size) (v₂ : Fin (canonRep H₂).1.size) :
    truncatedView (canonRep H₁).1.toPortNumbering v₁ d ≠
      truncatedView (canonRep H₂).1.toPortNumbering v₂ d := by
  obtain ⟨e₁⟩ := FinPortGraph.isPortIso_iff.1 (canonRep_isPortIso H₁)
  obtain ⟨e₂⟩ := FinPortGraph.isPortIso_iff.1 (canonRep_isPortIso H₂)
  rw [truncatedView_of_portIso e₁.symm v₁ d, truncatedView_of_portIso e₂.symm v₂ d]
  exact hne (e₁.symm.toEquiv v₁) (e₂.symm.toEquiv v₂)

private theorem foldl_max_ge {l : List ℕ} {a : ℕ} :
    ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => intro x hx; simp at hx
  | cons y ys ih =>
    intro x hx
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hmem
    · have hbase : ∀ (m : List ℕ) (b : ℕ), b ≤ m.foldl max b := by
        intro m
        induction m with
        | nil => intro b; exact le_rfl
        | cons z zs ihz =>
          intro b
          simp only [List.foldl_cons]
          exact le_trans (le_max_left b z) (ihz (max b z))
      exact le_trans (le_max_right a x) (hbase ys (max a x))
    · exact ih x hmem

private theorem foldl_max_size_ge {l : List CanonGraph} {a : ℕ} :
    ∀ H ∈ l, H.1.size ≤ l.foldl (fun acc G => max acc G.1.size) a := by
  induction l generalizing a with
  | nil => intro H hH; simp at hH
  | cons G Gs ih =>
    intro H hH
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hH with rfl | hmem
    · have hbase : ∀ (m : List CanonGraph) (b : ℕ),
          b ≤ m.foldl (fun acc X => max acc X.1.size) b := by
        intro m
        induction m with
        | nil => intro b; exact le_rfl
        | cons Z Zs ihz =>
          intro b
          simp only [List.foldl_cons]
          exact le_trans (le_max_left b Z.1.size) (ihz (max b Z.1.size))
      exact le_trans (le_max_right a H.1.size) (hbase Gs (max a H.1.size))
    · exact ih H hmem

/-! ### Base family `F = {C_{i+3} : i ≥ 0}` (`main.tex:371`) -/

/-- The `i`-th graph `C_{i+3}` of the base family `F` (`main.tex:371`). -/
def baseEnum (i : ℕ) : CanonGraph :=
  canonRep (lollipopRing (i + 3) (by omega))

/-- The base lollipop-ring family `F = {C_{i+3} : i ≥ 0}` (`main.tex:371`). -/
@[expose] def baseFamily : Set CanonGraph :=
  Set.range baseEnum

private theorem baseEnum_size (i : ℕ) : (baseEnum i).1.size = i + 4 := by
  simp [baseEnum, canonRep_size, lollipopRing_size]

private theorem baseEnum_size_strictMono (i : ℕ) :
    (baseEnum i).1.size < (baseEnum (i + 1)).1.size := by
  rw [baseEnum_size, baseEnum_size]; omega

private theorem primrec_baseEnum : Primrec baseEnum :=
  primrec_canonRep.comp primrec_lollipopRing

/-- `baseFamily` is infinite. -/
theorem baseFamily_infinite : baseFamily.Infinite :=
  Set.infinite_range_of_injective
    (size_strictMono_implies_strictMono baseEnum_size_strictMono).injective

/-- Canonical enumeration of `baseFamily` equals `baseEnum`. -/
theorem canonEnum_baseFamily : canonEnum baseFamily = baseEnum :=
  canonEnum_eq_of_strictMono (size_strictMono_implies_strictMono baseEnum_size_strictMono) rfl

/-- `canonEnum baseFamily` is computable. -/
theorem computable_canonEnum_baseFamily : Computable (canonEnum baseFamily) := by
  rw [canonEnum_baseFamily]
  exact primrec_baseEnum.to_comp

/-- Membership in `baseFamily` is computable (in fact primitive recursive). -/
theorem computablePred_baseFamily : ComputablePred (· ∈ baseFamily) :=
  (primrecPred_range_of_size_strictMono baseEnum_size_strictMono primrec_baseEnum).computablePred

/-- `baseFamily` satisfies Condition `C`. -/
theorem baseFamily_satisfiesConditionC : SatisfiesConditionC baseFamily := by
  intro i v
  refine ⟨2 * (i + 3) + 2, by omega, i, fun j hj u => ?_⟩
  have hcast : ∀ (G₁ G₂ : CanonGraph) (h₁ : G₁ = baseEnum i) (h₂ : G₂ = baseEnum j)
      (v₁ : Fin G₁.1.size) (v₂ : Fin G₂.1.size),
      truncatedView G₁.1.toPortNumbering v₁ (2 * (i + 3) + 2) ≠
        truncatedView G₂.1.toPortNumbering v₂ (2 * (i + 3) + 2) := by
    rintro _ _ rfl rfl v₁ v₂
    exact canonRep_truncatedView_ne
      (fun u₁ u₂ => lollipopRing_truncatedView_ne (by omega) (by omega) (by omega) u₁ u₂) v₁ v₂
  exact hcast _ _ (congrFun canonEnum_baseFamily i) (congrFun canonEnum_baseFamily j) v u

/-- `baseFamily` is explorable (`main.tex:373-377`). -/
theorem baseFamily_isExplorable : IsExplorable baseFamily :=
  (isExplorable_iff_conditionC baseFamily_infinite).2 baseFamily_satisfiesConditionC

/-! ### Pelc's original proof family `F*` (`main.tex:385-386`) and disproof -/

/-- Canonical enumeration of the family `F*` defined at `main.tex:385-386`: `C_{i+3}` for `i < r`,
and `D_{i+1}` for `i ≥ r`. -/
def pelcOriginalEnum (r i : ℕ) : CanonGraph :=
  if i < r then canonRep (lollipopRing (i + 3) (by omega))
  else canonRep (markedRing (i + 1) (by omega))

/-- The family `F*` constructed in Pelc's proof of Theorem `\ref{no-univ}` (`main.tex:385-386`). -/
@[expose] def pelcOriginalFamily (r : ℕ) : Set CanonGraph :=
  Set.range (pelcOriginalEnum r)

private theorem pelcOriginalEnum_size (r i : ℕ) :
    (pelcOriginalEnum r i).1.size = if i < r then i + 4 else 8 * (i + 1) + 1 := by
  dsimp only [pelcOriginalEnum]
  split_ifs <;> simp [canonRep_size, lollipopRing_size, markedRing_size]

private theorem pelcOriginalEnum_size_strictMono (r i : ℕ) :
    (pelcOriginalEnum r i).1.size < (pelcOriginalEnum r (i + 1)).1.size := by
  rw [pelcOriginalEnum_size, pelcOriginalEnum_size]
  split_ifs <;> omega

private theorem primrec_pelcOriginalEnum (r : ℕ) : Primrec (pelcOriginalEnum r) :=
  Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const r))
    primrec_baseEnum (primrec_canonRep.comp primrec_markedRing)

/-- `pelcOriginalFamily r` is infinite for every `r`. -/
theorem pelcOriginalFamily_infinite (r : ℕ) : (pelcOriginalFamily r).Infinite :=
  Set.infinite_range_of_injective
    (size_strictMono_implies_strictMono (pelcOriginalEnum_size_strictMono r)).injective

/-- Canonical enumeration of `pelcOriginalFamily r` equals `pelcOriginalEnum r`. -/
theorem canonEnum_pelcOriginalFamily (r : ℕ) :
    canonEnum (pelcOriginalFamily r) = pelcOriginalEnum r :=
  canonEnum_eq_of_strictMono
    (size_strictMono_implies_strictMono (pelcOriginalEnum_size_strictMono r)) rfl

/-- `canonEnum (pelcOriginalFamily r)` is computable. -/
theorem computable_canonEnum_pelcOriginalFamily (r : ℕ) :
    Computable (canonEnum (pelcOriginalFamily r)) := by
  rw [canonEnum_pelcOriginalFamily]
  exact (primrec_pelcOriginalEnum r).to_comp

/-- Membership in `pelcOriginalFamily r` is computable (in fact primitive recursive). -/
theorem computablePred_pelcOriginalFamily (r : ℕ) :
    ComputablePred (· ∈ pelcOriginalFamily r) :=
  (primrecPred_range_of_size_strictMono (pelcOriginalEnum_size_strictMono r)
    (primrec_pelcOriginalEnum r)).computablePred

/-- **Formalization Note disproof (`main.tex:385-386`)**: for every `r ≥ 1`, the family
`F* = {C_3, …, C_{r+2}, D_{r+1}, D_{r+2}, …}` constructed in Pelc's proof of Theorem `\ref{no-univ}`
fails Condition `C` at `(C_3, 0)` and is therefore **not** explorable. -/
theorem pelcOriginalFamily_not_explorable (r : ℕ) (hr : 1 ≤ r) :
    ¬ IsExplorable (pelcOriginalFamily r) := by
  intro hExp
  have hC : SatisfiesConditionC (pelcOriginalFamily r) :=
    (isExplorable_iff_conditionC (pelcOriginalFamily_infinite r)).1 hExp
  have hG0 : canonEnum (pelcOriginalFamily r) 0 = canonRep (lollipopRing 3 (by omega)) := by
    rw [canonEnum_pelcOriginalFamily]
    have h0r : 0 < r := by omega
    simp [pelcOriginalEnum, h0r]
  obtain ⟨e₀⟩ := FinPortGraph.isPortIso_iff.1
    (canonRep_isPortIso (lollipopRing 3 (by omega)))
  let v₀_raw : Fin (canonRep (lollipopRing 3 (by omega))).1.size :=
    e₀.toEquiv ⟨0, by rw [lollipopRing_size]; omega⟩
  let v₀ : Fin (canonEnum (pelcOriginalFamily r) 0).1.size :=
    cast (congrArg (fun X : CanonGraph => Fin X.1.size) hG0.symm) v₀_raw
  obtain ⟨k, _, m, hdist⟩ := hC 0 v₀
  let j := max (max k m) r + 1
  have hjm : j > m := by omega
  have hjr : ¬ j < r := by omega
  have hGj : canonEnum (pelcOriginalFamily r) j = canonRep (markedRing (j + 1) (by omega)) := by
    rw [canonEnum_pelcOriginalFamily]
    simp [pelcOriginalEnum, hjr]
  obtain ⟨e_j⟩ := FinPortGraph.isPortIso_iff.1
    (canonRep_isPortIso (markedRing (j + 1) (by omega)))
  let u_raw : Fin (canonRep (markedRing (j + 1) (by omega))).1.size :=
    e_j.toEquiv ⟨3 * (j + 1), by rw [markedRing_size]; omega⟩
  let u : Fin (canonEnum (pelcOriginalFamily r) j).1.size :=
    cast (congrArg (fun X : CanonGraph => Fin X.1.size) hGj.symm) u_raw
  apply hdist j hjm u
  have htv0 : truncatedView (canonEnum (pelcOriginalFamily r) 0).1.toPortNumbering v₀ k =
      truncatedView (lollipopRing 3 (by omega)).toPortNumbering
        ⟨0, by rw [lollipopRing_size]; omega⟩ k := by
    have hcast : ∀ (G : CanonGraph) (hG : G = canonRep (lollipopRing 3 (by omega))),
        truncatedView G.1.toPortNumbering
          (cast (congrArg (fun X : CanonGraph => Fin X.1.size) hG.symm) v₀_raw) k =
        truncatedView (canonRep (lollipopRing 3 (by omega))).1.toPortNumbering v₀_raw k := by
      rintro _ rfl; rfl
    rw [hcast _ hG0]
    exact (truncatedView_of_portIso e₀ ⟨0, by rw [lollipopRing_size]; omega⟩ k).symm
  have htvj : truncatedView (canonEnum (pelcOriginalFamily r) j).1.toPortNumbering u k =
      truncatedView (markedRing (j + 1) (by omega)).toPortNumbering
        ⟨3 * (j + 1), by rw [markedRing_size]; omega⟩ k := by
    have hcast : ∀ (G : CanonGraph) (hG : G = canonRep (markedRing (j + 1) (by omega))),
        truncatedView G.1.toPortNumbering
          (cast (congrArg (fun X : CanonGraph => Fin X.1.size) hG.symm) u_raw) k =
        truncatedView (canonRep (markedRing (j + 1) (by omega))).1.toPortNumbering u_raw k := by
      rintro _ rfl; rfl
    rw [hcast _ hGj]
    exact (truncatedView_of_portIso e_j ⟨3 * (j + 1), by rw [markedRing_size]; omega⟩ k).symm
  rw [htv0, htvj]
  exact truncatedView_lollipopRing_three_eq_markedRing (j + 1) (by omega) k (by omega)

/-! ### Repaired explorable family for Theorem `\ref{no-univ}` -/

/-- Canonical enumeration of the repaired family for `(r, m)` with `r < m`:
`C_{i+3}` for `i < r`, the single marked ring `D_m` at `i = r`, and `C_{8m + i + 3}` for `i > r`. -/
def repairedEnum (r m : ℕ) (hm : r < m) (i : ℕ) : CanonGraph :=
  if i < r then canonRep (lollipopRing (i + 3) (by omega))
  else if i = r then canonRep (markedRing m (by omega))
  else canonRep (lollipopRing (8 * m + i + 3) (by omega))

/-- Repaired infinite explorable family matching `baseFamily` on indices `< r` (and on all graphs
of size `< r + 4`) while placing `D_m` at index `r`. -/
@[expose] def repairedFamily (r m : ℕ) (hm : r < m) : Set CanonGraph :=
  Set.range (repairedEnum r m hm)

private theorem repairedEnum_size (r m : ℕ) (hm : r < m) (i : ℕ) :
    (repairedEnum r m hm i).1.size =
      if i < r then i + 4
      else if i = r then 8 * m + 1
      else 8 * m + i + 4 := by
  dsimp only [repairedEnum]
  split_ifs <;> simp [canonRep_size, lollipopRing_size, markedRing_size]

private theorem repairedEnum_size_strictMono (r m : ℕ) (hm : r < m) (i : ℕ) :
    (repairedEnum r m hm i).1.size < (repairedEnum r m hm (i + 1)).1.size := by
  rw [repairedEnum_size, repairedEnum_size]
  split_ifs <;> omega

private theorem primrec_repairedEnum (r m : ℕ) (hm : r < m) : Primrec (repairedEnum r m hm) := by
  have hTail : Primrec fun i : ℕ => canonRep (lollipopRing (8 * m + i + 3) (by omega)) :=
    primrec_canonRep.comp
      (primrec_lollipopRing.comp (Primrec.nat_add.comp (Primrec.const (8 * m)) Primrec.id))
  exact Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const r))
    primrec_baseEnum
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const r))
      (Primrec.const (canonRep (markedRing m (by omega)))) hTail)

/-- `repairedFamily r m hm` is infinite. -/
theorem repairedFamily_infinite (r m : ℕ) (hm : r < m) : (repairedFamily r m hm).Infinite :=
  Set.infinite_range_of_injective
    (size_strictMono_implies_strictMono (repairedEnum_size_strictMono r m hm)).injective

/-- Canonical enumeration of `repairedFamily r m hm` equals `repairedEnum r m hm`. -/
theorem canonEnum_repairedFamily (r m : ℕ) (hm : r < m) :
    canonEnum (repairedFamily r m hm) = repairedEnum r m hm :=
  canonEnum_eq_of_strictMono
    (size_strictMono_implies_strictMono (repairedEnum_size_strictMono r m hm)) rfl

/-- `canonEnum (repairedFamily r m hm)` is computable. -/
theorem computable_canonEnum_repairedFamily (r m : ℕ) (hm : r < m) :
    Computable (canonEnum (repairedFamily r m hm)) := by
  rw [canonEnum_repairedFamily]
  exact (primrec_repairedEnum r m hm).to_comp

/-- Membership in `repairedFamily r m hm` is computable (in fact primitive recursive). -/
theorem computablePred_repairedFamily (r m : ℕ) (hm : r < m) :
    ComputablePred (· ∈ repairedFamily r m hm) :=
  (primrecPred_range_of_size_strictMono (repairedEnum_size_strictMono r m hm)
    (primrec_repairedEnum r m hm)).computablePred

/-- `repairedFamily r m hm` satisfies Condition `C`. -/
theorem repairedFamily_satisfiesConditionC (r m : ℕ) (hm : r < m) :
    SatisfiesConditionC (repairedFamily r m hm) := by
  intro i v
  by_cases hir : i < r
  · refine ⟨2 * (i + 3) + 2, by omega, r, fun j hj u => ?_⟩
    have hGi : canonEnum (repairedFamily r m hm) i =
        canonRep (lollipopRing (i + 3) (by omega)) := by
      rw [canonEnum_repairedFamily]; simp [repairedEnum, hir]
    have hGj : canonEnum (repairedFamily r m hm) j =
        canonRep (lollipopRing (8 * m + j + 3) (by omega)) := by
      rw [canonEnum_repairedFamily]
      have h1 : ¬ j < r := by omega
      have h2 : j ≠ r := by omega
      simp [repairedEnum, h1, h2]
    have hcast : ∀ (G₁ G₂ : CanonGraph)
        (h₁ : G₁ = canonRep (lollipopRing (i + 3) (by omega)))
        (h₂ : G₂ = canonRep (lollipopRing (8 * m + j + 3) (by omega)))
        (v₁ : Fin G₁.1.size) (v₂ : Fin G₂.1.size),
        truncatedView G₁.1.toPortNumbering v₁ (2 * (i + 3) + 2) ≠
          truncatedView G₂.1.toPortNumbering v₂ (2 * (i + 3) + 2) := by
      rintro _ _ rfl rfl v₁ v₂
      exact canonRep_truncatedView_ne
        (fun u₁ u₂ => lollipopRing_truncatedView_ne (by omega) (by omega) (by omega) u₁ u₂) v₁ v₂
    exact hcast _ _ hGi hGj v u
  · by_cases hieq : i = r
    · refine ⟨3 * m + 2, by omega, r, fun j hj u => ?_⟩
      have hGi : canonEnum (repairedFamily r m hm) i = canonRep (markedRing m (by omega)) := by
        rw [canonEnum_repairedFamily]; simp [repairedEnum, hieq]
      have hGj : canonEnum (repairedFamily r m hm) j =
          canonRep (lollipopRing (8 * m + j + 3) (by omega)) := by
        rw [canonEnum_repairedFamily]
        have h1 : ¬ j < r := by omega
        have h2 : j ≠ r := by omega
        simp [repairedEnum, h1, h2]
      have hcast : ∀ (G₁ G₂ : CanonGraph)
          (h₁ : G₁ = canonRep (markedRing m (by omega)))
          (h₂ : G₂ = canonRep (lollipopRing (8 * m + j + 3) (by omega)))
          (v₁ : Fin G₁.1.size) (v₂ : Fin G₂.1.size),
          truncatedView G₁.1.toPortNumbering v₁ (3 * m + 2) ≠
            truncatedView G₂.1.toPortNumbering v₂ (3 * m + 2) := by
        rintro _ _ rfl rfl v₁ v₂
        exact canonRep_truncatedView_ne
          (fun u₁ u₂ => markedRing_truncatedView_ne_lollipopRing (by omega) (by omega) u₁ u₂) v₁ v₂
      exact hcast _ _ hGi hGj v u
    · refine ⟨2 * (8 * m + i + 3) + 2, by omega, i, fun j hj u => ?_⟩
      have hGi : canonEnum (repairedFamily r m hm) i =
          canonRep (lollipopRing (8 * m + i + 3) (by omega)) := by
        rw [canonEnum_repairedFamily]; simp [repairedEnum, hir, hieq]
      have hGj : canonEnum (repairedFamily r m hm) j =
          canonRep (lollipopRing (8 * m + j + 3) (by omega)) := by
        rw [canonEnum_repairedFamily]
        have h1 : ¬ j < r := by omega
        have h2 : j ≠ r := by omega
        simp [repairedEnum, h1, h2]
      have hcast : ∀ (G₁ G₂ : CanonGraph)
          (h₁ : G₁ = canonRep (lollipopRing (8 * m + i + 3) (by omega)))
          (h₂ : G₂ = canonRep (lollipopRing (8 * m + j + 3) (by omega)))
          (v₁ : Fin G₁.1.size) (v₂ : Fin G₂.1.size),
          truncatedView G₁.1.toPortNumbering v₁ (2 * (8 * m + i + 3) + 2) ≠
            truncatedView G₂.1.toPortNumbering v₂ (2 * (8 * m + i + 3) + 2) := by
        rintro _ _ rfl rfl v₁ v₂
        exact canonRep_truncatedView_ne
          (fun u₁ u₂ => lollipopRing_truncatedView_ne (by omega) (by omega) (by omega) u₁ u₂) v₁ v₂
      exact hcast _ _ hGi hGj v u

/-- `repairedFamily r m hm` is explorable. -/
theorem repairedFamily_isExplorable (r m : ℕ) (hm : r < m) :
    IsExplorable (repairedFamily r m hm) :=
  (isExplorable_iff_conditionC (repairedFamily_infinite r m hm)).2
    (repairedFamily_satisfiesConditionC r m hm)

private theorem repairedFamily_mem_iff_baseFamily {r m : ℕ} (hm : r < m) {H : CanonGraph}
    (hsz : H.1.size < r + 4) :
    H ∈ repairedFamily r m hm ↔ H ∈ baseFamily := by
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hir : i < r
    · refine ⟨i, ?_⟩
      simp [baseEnum, repairedEnum, hir]
    · have hge := repairedEnum_size r m hm i
      simp only [hir, ↓reduceIte] at hge
      split_ifs at hge <;> omega
  · rintro ⟨i, rfl⟩
    have hir : i < r := by
      have := baseEnum_size i
      omega
    refine ⟨i, ?_⟩
    simp [baseEnum, repairedEnum, hir]

/-! ### Theorem 3.2 and recursive-family variant (`main.tex:365-436`) -/

/-- **Theorem 3.2 (, `main.tex:365-367`)**: there is no universal exploration
algorithm querying the canonical enumeration oracle `canonEnum F` that explores every graph of
every infinite recursively enumerable explorable family from every starting node. -/
theorem no_universal_enum_oracle_alg :
    ¬ ∃ U : OracleAlg ℕ CanonGraph,
      ∀ (F : Set CanonGraph), F.Infinite → IsExplorable F → Computable (canonEnum F) →
        ∀ G ∈ F, ∀ v : Fin G.1.size,
          ExploresGraphOracle U (canonEnum F) G.1.toPortNumbering v := by
  rintro ⟨U, hU⟩
  let G₀ := canonRep (lollipopRing 3 (by omega))
  have hG₀Mem : G₀ ∈ baseFamily := ⟨0, rfl⟩
  obtain ⟨e₀⟩ := FinPortGraph.isPortIso_iff.1 (canonRep_isPortIso (lollipopRing 3 (by omega)))
  let v₀ : Fin G₀.1.size := e₀.toEquiv ⟨0, by rw [lollipopRing_size]; omega⟩
  obtain ⟨T, hHalt₁, _⟩ := hU baseFamily baseFamily_infinite baseFamily_isExplorable
    computable_canonEnum_baseFamily G₀ hG₀Mem v₀
  let k := (runOracle G₀.1.toPortNumbering (canonEnum baseFamily) U v₀ T).walk.length
  let r := (runOracle G₀.1.toPortNumbering (canonEnum baseFamily) U v₀ T).queries.foldl max 0 + 1
  let m := max k r + 1
  have hm : r < m := by omega
  let H_m := canonRep (markedRing m (by omega))
  have hHmMem : H_m ∈ repairedFamily r m hm := by
    refine ⟨r, ?_⟩
    simp [repairedEnum, H_m]
  obtain ⟨e_m⟩ := FinPortGraph.isPortIso_iff.1 (canonRep_isPortIso (markedRing m (by omega)))
  let w : Fin H_m.1.size := e_m.toEquiv ⟨3 * m, by rw [markedRing_size]; omega⟩
  have htv : truncatedView G₀.1.toPortNumbering v₀ (k + 1) =
      truncatedView H_m.1.toPortNumbering w (k + 1) := by
    rw [← truncatedView_of_portIso e₀, ← truncatedView_of_portIso e_m]
    exact truncatedView_lollipopRing_three_eq_markedRing m (by omega) (k + 1) (by omega)
  have hOracleAgree : ∀ q ∈ (runOracle G₀.1.toPortNumbering (canonEnum baseFamily) U v₀ T).queries,
      canonEnum baseFamily q = canonEnum (repairedFamily r m hm) q := by
    intro q hq
    have hqr : q < r := by
      have hle := foldl_max_ge (a := 0) q hq
      omega
    rw [canonEnum_baseFamily, canonEnum_repairedFamily]
    simp [baseEnum, repairedEnum, hqr]
  have hAgree := runOracle_eq_of_view_and_oracle_agree U htv (le_rfl : k ≤ k) hOracleAgree
  have hHalt₂ : (runOracle H_m.1.toPortNumbering
      (canonEnum (repairedFamily r m hm)) U w T).halted = true :=
    hAgree.2.1.symm.trans hHalt₁
  have hWalk₂ : (runOracle H_m.1.toPortNumbering
      (canonEnum (repairedFamily r m hm)) U w T).walk.length = k :=
    congrArg List.length hAgree.2.2.1.symm
  obtain ⟨T₂, _, hAll₂⟩ := hU (repairedFamily r m hm) (repairedFamily_infinite r m hm)
    (repairedFamily_isExplorable r m hm) (computable_canonEnum_repairedFamily r m hm) H_m hHmMem w
  have hAllAtT : ∀ z : Fin H_m.1.size,
      z ∈ (runOracle H_m.1.toPortNumbering (canonEnum (repairedFamily r m hm)) U w T).visited := by
    intro z
    by_cases hle : T ≤ T₂
    · rw [← runOracle_eq_of_halted _ _ _ _ hle hHalt₂]
      exact hAll₂ z
    · exact (runOracle_mono _ _ _ _ (by omega : T₂ ≤ T)).1 z (hAll₂ z)
  have hCard := card_le_of_oracle_visited_all H_m.1.toPortNumbering
    (canonEnum (repairedFamily r m hm)) U w T hAllAtT
  rw [Fintype.card_fin, hWalk₂] at hCard
  have hSz : H_m.1.size = 8 * m + 1 := by simp [H_m, canonRep_size, markedRing_size]
  omega

/-- **Recursive-family impossibility (`main.tex:434-436`)**: even when restricted to infinite
recursive explorable families given via a membership decision oracle, no universal exploration
algorithm exists. -/
theorem no_universal_dec_oracle_alg :
    ¬ ∃ U : OracleAlg CanonGraph Bool,
      ∀ (F : Set CanonGraph), F.Infinite → IsExplorable F → ComputablePred (· ∈ F) →
        ∀ (decF : CanonGraph → Bool), (∀ H, decF H = true ↔ H ∈ F) →
          ∀ G ∈ F, ∀ v : Fin G.1.size,
            ExploresGraphOracle U decF G.1.toPortNumbering v := by
  classical
  rintro ⟨U, hU⟩
  let decBase : CanonGraph → Bool := fun H => decide (H ∈ baseFamily)
  have hdecBase : ∀ H, decBase H = true ↔ H ∈ baseFamily := fun H => decide_eq_true_iff
  let G₀ := canonRep (lollipopRing 3 (by omega))
  have hG₀Mem : G₀ ∈ baseFamily := ⟨0, rfl⟩
  obtain ⟨e₀⟩ := FinPortGraph.isPortIso_iff.1 (canonRep_isPortIso (lollipopRing 3 (by omega)))
  let v₀ : Fin G₀.1.size := e₀.toEquiv ⟨0, by rw [lollipopRing_size]; omega⟩
  obtain ⟨T, hHalt₁, _⟩ := hU baseFamily baseFamily_infinite baseFamily_isExplorable
    computablePred_baseFamily decBase hdecBase G₀ hG₀Mem v₀
  let k := (runOracle G₀.1.toPortNumbering decBase U v₀ T).walk.length
  let r := (runOracle G₀.1.toPortNumbering decBase U v₀ T).queries.foldl
    (fun acc H => max acc H.1.size) 0 + 1
  let m := max k r + 1
  have hm : r < m := by omega
  let decRep : CanonGraph → Bool := fun H => decide (H ∈ repairedFamily r m hm)
  have hdecRep : ∀ H, decRep H = true ↔ H ∈ repairedFamily r m hm := fun H => decide_eq_true_iff
  let H_m := canonRep (markedRing m (by omega))
  have hHmMem : H_m ∈ repairedFamily r m hm := by
    refine ⟨r, ?_⟩
    simp [repairedEnum, H_m]
  obtain ⟨e_m⟩ := FinPortGraph.isPortIso_iff.1 (canonRep_isPortIso (markedRing m (by omega)))
  let w : Fin H_m.1.size := e_m.toEquiv ⟨3 * m, by rw [markedRing_size]; omega⟩
  have htv : truncatedView G₀.1.toPortNumbering v₀ (k + 1) =
      truncatedView H_m.1.toPortNumbering w (k + 1) := by
    rw [← truncatedView_of_portIso e₀, ← truncatedView_of_portIso e_m]
    exact truncatedView_lollipopRing_three_eq_markedRing m (by omega) (k + 1) (by omega)
  have hOracleAgree : ∀ H ∈ (runOracle G₀.1.toPortNumbering decBase U v₀ T).queries,
      decBase H = decRep H := by
    intro H hH
    have hsz : H.1.size < r + 4 := by
      have hle := foldl_max_size_ge (a := 0) H hH
      omega
    exact Bool.eq_iff_iff.2 ((hdecBase H).trans
      ((repairedFamily_mem_iff_baseFamily hm hsz).symm.trans (hdecRep H).symm))
  have hAgree := runOracle_eq_of_view_and_oracle_agree U htv (le_rfl : k ≤ k) hOracleAgree
  have hHalt₂ : (runOracle H_m.1.toPortNumbering decRep U w T).halted = true :=
    hAgree.2.1.symm.trans hHalt₁
  have hWalk₂ : (runOracle H_m.1.toPortNumbering decRep U w T).walk.length = k :=
    congrArg List.length hAgree.2.2.1.symm
  obtain ⟨T₂, _, hAll₂⟩ := hU (repairedFamily r m hm) (repairedFamily_infinite r m hm)
    (repairedFamily_isExplorable r m hm) (computablePred_repairedFamily r m hm) decRep hdecRep
    H_m hHmMem w
  have hAllAtT : ∀ z : Fin H_m.1.size,
      z ∈ (runOracle H_m.1.toPortNumbering decRep U w T).visited := by
    intro z
    by_cases hle : T ≤ T₂
    · rw [← runOracle_eq_of_halted _ _ _ _ hle hHalt₂]
      exact hAll₂ z
    · exact (runOracle_mono _ _ _ _ (by omega : T₂ ≤ T)).1 z (hAll₂ z)
  have hCard := card_le_of_oracle_visited_all H_m.1.toPortNumbering decRep U w T hAllAtT
  rw [Fintype.card_fin, hWalk₂] at hCard
  have hSz : H_m.1.size = 8 * m + 1 := by simp [H_m, canonRep_size, markedRing_size]
  omega

/-! ### White-box program-code strengthening via Kleene's Recursion Theorem -/

/-- A partial recursive code `c : Nat.Partrec.Code` computes the canonical enumeration of `F` if
`c.eval n` terminates with `Encodable.encode (canonEnum F n)` for every `n : ℕ`. -/
@[expose] def ComputesCanonEnum (c : Nat.Partrec.Code) (F : Set CanonGraph) : Prop :=
  ∀ n : ℕ, c.eval n = Part.some (Encodable.encode (canonEnum F n))

private def c3Step (u p : ℕ) : ℕ × ℕ × ℕ :=
  if u = 0 then
    if p = 0 then (2, 1, 2)
    else if p = 1 then (1, 0, 2)
    else (3, 0, 1)
  else if u = 1 then
    if p = 0 then (0, 1, 3) else (2, 0, 2)
  else if u = 2 then
    if p = 0 then (1, 1, 2) else (0, 0, 3)
  else (0, 2, 3)

private theorem primrec₂_c3Step : Primrec₂ c3Step := by
  have heq0 : PrimrecPred fun q : ℕ × ℕ => q.1 = 0 := Primrec.eq.comp Primrec.fst (Primrec.const 0)
  have heq1 : PrimrecPred fun q : ℕ × ℕ => q.1 = 1 := Primrec.eq.comp Primrec.fst (Primrec.const 1)
  have heq2 : PrimrecPred fun q : ℕ × ℕ => q.1 = 2 := Primrec.eq.comp Primrec.fst (Primrec.const 2)
  have hp0 : PrimrecPred fun q : ℕ × ℕ => q.2 = 0 := Primrec.eq.comp Primrec.snd (Primrec.const 0)
  have hp1 : PrimrecPred fun q : ℕ × ℕ => q.2 = 1 := Primrec.eq.comp Primrec.snd (Primrec.const 1)
  exact Primrec₂.mk (Primrec.ite heq0
    (Primrec.ite hp0 (Primrec.const (2, 1, 2))
      (Primrec.ite hp1 (Primrec.const (1, 0, 2)) (Primrec.const (3, 0, 1))))
    (Primrec.ite heq1
      (Primrec.ite hp0 (Primrec.const (0, 1, 3)) (Primrec.const (2, 0, 2)))
      (Primrec.ite heq2
        (Primrec.ite hp0 (Primrec.const (1, 1, 2)) (Primrec.const (0, 0, 3)))
        (Primrec.const (0, 2, 3)))))

private theorem c3Step_spec (u : Fin (lollipopRing 3 (by omega)).size)
    (p : Fin ((lollipopRing 3 (by omega)).toSimpleGraph.degree u)) :
    c3Step u.val p.val =
      ((stepVertex (lollipopRing 3 (by omega)).toPortNumbering u p).val,
       (entryPort (lollipopRing 3 (by omega)).toPortNumbering u p).val,
       (lollipopRing 3 (by omega)).toSimpleGraph.degree
         (stepVertex (lollipopRing 3 (by omega)).toPortNumbering u p)) := by
  have hsz : (lollipopRing 3 (by omega)).size = 4 := lollipopRing_size 3 (by omega)
  have huLt : u.val < 4 := hsz ▸ u.isLt
  have hpLt : p.val < (lollipopRing 3 (by omega)).toSimpleGraph.degree u := p.isLt
  have hdegU := lollipopRing_degree 3 (by omega) u
  match hu : u.val with
  | 0 =>
    rw [hu] at hdegU; simp only [↓reduceIte] at hdegU
    have hp3 : p.val < 3 := by omega
    match hpv : p.val with
    | 0 =>
      have hp0 : 0 < (lollipopRing 3 (by omega)).toSimpleGraph.degree u := by omega
      have hpEq : p = ⟨0, hp0⟩ := Fin.ext hpv
      rw [hpEq]
      have hs := lollipopRing_stepVertex_zero 3 (by omega) u (by omega) hp0
      have he := lollipopRing_entryPort_zero 3 (by omega) u (by omega) hp0
      have hd := lollipopRing_degree 3 (by omega)
        (stepVertex (lollipopRing 3 (by omega)).toPortNumbering u ⟨0, hp0⟩)
      simp [c3Step, hu, hs, he, hd]
    | 1 =>
      have hp1 : 1 < (lollipopRing 3 (by omega)).toSimpleGraph.degree u := by omega
      have hpEq : p = ⟨1, hp1⟩ := Fin.ext hpv
      rw [hpEq]
      have hs := lollipopRing_stepVertex_one 3 (by omega) u (by omega) hp1
      have he := lollipopRing_entryPort_one 3 (by omega) u (by omega) hp1
      have hd := lollipopRing_degree 3 (by omega)
        (stepVertex (lollipopRing 3 (by omega)).toPortNumbering u ⟨1, hp1⟩)
      simp [c3Step, hu, hs, he, hd]
    | 2 =>
      have hp2 : 2 < (lollipopRing 3 (by omega)).toSimpleGraph.degree u := by omega
      have hpEq : p = ⟨2, hp2⟩ := Fin.ext hpv
      rw [hpEq]
      have hs := lollipopRing_stepVertex_two 3 (by omega) u hu hp2
      have he := lollipopRing_entryPort_two 3 (by omega) u hu hp2
      have hd := lollipopRing_degree 3 (by omega)
        (stepVertex (lollipopRing 3 (by omega)).toPortNumbering u ⟨2, hp2⟩)
      simp [c3Step, hs, he, hd]
    | _ + 3 => omega
  | 1 =>
    rw [hu] at hdegU
    simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, show (1 : ℕ) < 3 by omega] at hdegU
    have hp2 : p.val < 2 := by omega
    match hpv : p.val with
    | 0 =>
      have hp0 : 0 < (lollipopRing 3 (by omega)).toSimpleGraph.degree u := by omega
      have hpEq : p = ⟨0, hp0⟩ := Fin.ext hpv
      rw [hpEq]
      have hs := lollipopRing_stepVertex_zero 3 (by omega) u (by omega) hp0
      have he := lollipopRing_entryPort_zero 3 (by omega) u (by omega) hp0
      have hd := lollipopRing_degree 3 (by omega)
        (stepVertex (lollipopRing 3 (by omega)).toPortNumbering u ⟨0, hp0⟩)
      simp [c3Step, hu, hs, he, hd]
    | 1 =>
      have hp1 : 1 < (lollipopRing 3 (by omega)).toSimpleGraph.degree u := by omega
      have hpEq : p = ⟨1, hp1⟩ := Fin.ext hpv
      rw [hpEq]
      have hs := lollipopRing_stepVertex_one 3 (by omega) u (by omega) hp1
      have he := lollipopRing_entryPort_one 3 (by omega) u (by omega) hp1
      have hd := lollipopRing_degree 3 (by omega)
        (stepVertex (lollipopRing 3 (by omega)).toPortNumbering u ⟨1, hp1⟩)
      simp [c3Step, hu, hs, he, hd]
    | _ + 2 => omega
  | 2 =>
    rw [hu] at hdegU; simp only [OfNat.ofNat_ne_zero, ↓reduceIte,
      show (2 : ℕ) < 3 by omega] at hdegU
    have hp2 : p.val < 2 := by omega
    match hpv : p.val with
    | 0 =>
      have hp0 : 0 < (lollipopRing 3 (by omega)).toSimpleGraph.degree u := by omega
      have hpEq : p = ⟨0, hp0⟩ := Fin.ext hpv
      rw [hpEq]
      have hs := lollipopRing_stepVertex_zero 3 (by omega) u (by omega) hp0
      have he := lollipopRing_entryPort_zero 3 (by omega) u (by omega) hp0
      have hd := lollipopRing_degree 3 (by omega)
        (stepVertex (lollipopRing 3 (by omega)).toPortNumbering u ⟨0, hp0⟩)
      simp [c3Step, hu, hs, he, hd]
    | 1 =>
      have hp1 : 1 < (lollipopRing 3 (by omega)).toSimpleGraph.degree u := by omega
      have hpEq : p = ⟨1, hp1⟩ := Fin.ext hpv
      rw [hpEq]
      have hs := lollipopRing_stepVertex_one 3 (by omega) u (by omega) hp1
      have he := lollipopRing_entryPort_one 3 (by omega) u (by omega) hp1
      have hd := lollipopRing_degree 3 (by omega)
        (stepVertex (lollipopRing 3 (by omega)).toPortNumbering u ⟨1, hp1⟩)
      simp [c3Step, hu, hs, he, hd]
    | _ + 2 => omega
  | 3 =>
    rw [hu] at hdegU; simp only [OfNat.ofNat_ne_zero, ↓reduceIte, lt_self_iff_false] at hdegU
    have hp0_val : p.val = 0 := by omega
    have hp0 : 0 < (lollipopRing 3 (by omega)).toSimpleGraph.degree u := by omega
    have hpEq : p = ⟨0, hp0⟩ := Fin.ext hp0_val
    rw [hpEq]
    have hs := lollipopRing_stepVertex_leaf 3 (by omega) u hu hp0
    have he := lollipopRing_entryPort_leaf 3 (by omega) u hu hp0
    have hd := lollipopRing_degree 3 (by omega)
      (stepVertex (lollipopRing 3 (by omega)).toPortNumbering u ⟨0, hp0⟩)
    simp [c3Step, hs, he, hd]
  | _ + 4 => omega

private def c3ApplyMove (p : (ℕ × History) × ℕ) : ℕ × History × Option ℕ :=
  let tr := c3Step p.1.1 p.2
  (tr.1, p.1.2.push tr.2.1 tr.2.2, none)

private theorem primrec_c3ApplyMove : Primrec c3ApplyMove := by
  have htr : Primrec fun p : (ℕ × History) × ℕ => c3Step p.1.1 p.2 :=
    primrec₂_c3Step.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hhist : Primrec fun p : (ℕ × History) × ℕ =>
      p.1.2.push (c3Step p.1.1 p.2).2.1 (c3Step p.1.1 p.2).2.2 :=
    History.primrec_push.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp htr))
  exact Primrec.pair (Primrec.fst.comp htr)
    (Primrec.pair hhist (Primrec.const (none : Option ℕ)))

private def c3ApplyAction (q : (ℕ × (ℕ × History × Option ℕ)) × Option ℕ) :
    ℕ × History × Option ℕ :=
  Option.casesOn (motive := fun _ => ℕ × History × Option ℕ) q.1.2.2.2
    (Option.casesOn (motive := fun _ => ℕ × History × Option ℕ) q.2
      (q.1.2.1, q.1.2.2.1, some (q.1.1 + 1))
      fun p => c3ApplyMove ((q.1.2.1, q.1.2.2.1), p))
    (fun _ => q.1.2)

private theorem computable_c3ApplyAction : Computable c3ApplyAction := by
  unfold c3ApplyAction
  have ho : Computable fun q : (ℕ × (ℕ × History × Option ℕ)) × Option ℕ => q.1.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hbase : Computable fun q : (ℕ × (ℕ × History × Option ℕ)) × Option ℕ =>
      (q.1.2.1, q.1.2.2.1, some (q.1.1 + 1)) :=
    Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (Computable.pair
        (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
        (Primrec.option_some.to_comp.comp
          (Primrec.nat_add.to_comp.comp
            (Computable.fst.comp Computable.fst) (Computable.const 1))))
  have hmove : Computable₂ fun (q : (ℕ × (ℕ × History × Option ℕ)) × Option ℕ) (p : ℕ) =>
      c3ApplyMove ((q.1.2.1, q.1.2.2.1), p) :=
    Computable₂.mk (primrec_c3ApplyMove.to_comp.comp
      (Computable.pair
        (Computable.pair
          (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
          (Computable.fst.comp (Computable.snd.comp
            (Computable.snd.comp (Computable.fst.comp Computable.fst)))))
        Computable.snd))
  have hnone : Computable fun q : (ℕ × (ℕ × History × Option ℕ)) × Option ℕ =>
      Option.casesOn (motive := fun _ => ℕ × History × Option ℕ) q.2
        (q.1.2.1, q.1.2.2.1, some (q.1.1 + 1))
        (fun p => c3ApplyMove ((q.1.2.1, q.1.2.2.1), p)) :=
    Computable.option_casesOn Computable.snd hbase hmove
  have hsome : Computable₂ fun (q : (ℕ × (ℕ × History × Option ℕ)) × Option ℕ) (_ : ℕ) =>
      q.1.2 :=
    Computable₂.mk (Computable.snd.comp (Computable.fst.comp Computable.fst))
  exact Computable.option_casesOn ho hnone hsome

private def c3SimStep (raw : History → Option ℕ) (t : ℕ) (st : ℕ × History × Option ℕ) :
    ℕ × History × Option ℕ :=
  c3ApplyAction ((t, st), raw st.2.1)

private def c3SimRun (raw : History → Option ℕ) (n : ℕ) : ℕ × History × Option ℕ :=
  Nat.rec (0, ⟨3, []⟩, none) (c3SimStep raw) n

private theorem computable_c3SimRun {raw : Nat.Partrec.Code → History → Option ℕ}
    (hraw : Computable₂ raw) :
    Computable fun p : Nat.Partrec.Code × ℕ => c3SimRun (raw p.1) p.2 := by
  have hstep : Computable₂ fun (p : Nat.Partrec.Code × ℕ)
      (ys : ℕ × (ℕ × History × Option ℕ)) => c3SimStep (raw p.1) ys.1 ys.2 :=
    Computable₂.mk (computable_c3ApplyAction.comp
      (Computable.pair Computable.snd
        (hraw.comp (Computable.fst.comp Computable.fst)
          (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))))
  exact Computable.nat_rec Computable.snd (Computable.const (0, ⟨3, []⟩, (none : Option ℕ))) hstep

private theorem c3SimRun_spec (alg : ExplorationAlg) (t : ℕ) :
    let H₀ := lollipopRing 3 (by omega)
    let v₀ : Fin H₀.size := ⟨0, by rw [lollipopRing_size]; omega⟩
    let st := runState H₀.toPortNumbering alg v₀ t
    let sim := c3SimRun (fun h => (alg h).map Fin.val) t
    sim.1 = st.pos.val ∧
    sim.2.1 = st.history ∧
    sim.2.2.isSome = st.halted ∧
    ∀ T, sim.2.2 = some T →
      T ≤ t ∧ 1 ≤ T ∧
      (runState H₀.toPortNumbering alg v₀ T).halted = true ∧
      ∀ s < T, (runState H₀.toPortNumbering alg v₀ s).halted = false := by
  let H₀ := lollipopRing 3 (by omega)
  let v₀ : Fin H₀.size := ⟨0, by rw [lollipopRing_size]; omega⟩
  induction t with
  | zero =>
    have hdeg0 : (lollipopRing 3 (by omega)).toSimpleGraph.degree
        ⟨0, by rw [lollipopRing_size]; omega⟩ = 3 := by
      rw [lollipopRing_degree]; simp
    refine ⟨by simp [c3SimRun, runState_zero], by simp [c3SimRun, runState_zero, hdeg0],
      by simp [c3SimRun, runState_zero], fun T hT => by simp [c3SimRun] at hT⟩
  | succ t ih =>
    rcases ih with ⟨hpos, hhist, hsome, hmin⟩
    change let st := runState H₀.toPortNumbering alg v₀ (t + 1)
      let sim := c3SimStep (fun h => (alg h).map Fin.val) t
        (c3SimRun (fun h => (alg h).map Fin.val) t)
      sim.1 = st.pos.val ∧ sim.2.1 = st.history ∧ sim.2.2.isSome = st.halted ∧
      ∀ T, sim.2.2 = some T →
        T ≤ t + 1 ∧ 1 ≤ T ∧
        (runState H₀.toPortNumbering alg v₀ T).halted = true ∧
        ∀ s < T, (runState H₀.toPortNumbering alg v₀ s).halted = false
    cases hopt : (c3SimRun (fun h => (alg h).map Fin.val) t).2.2 with
    | some T =>
      have hhaltT : (runState H₀.toPortNumbering alg v₀ t).halted = true := by
        rw [← hsome, hopt]; rfl
      have hstEq : runState H₀.toPortNumbering alg v₀ (t + 1) =
          runState H₀.toPortNumbering alg v₀ t := by
        rw [runState_succ, runStep_of_halted _ _ hhaltT]
      have hsimEq : c3SimStep (fun h => (alg h).map Fin.val) t
          (c3SimRun (fun h => (alg h).map Fin.val) t) =
          c3SimRun (fun h => (alg h).map Fin.val) t := by
        simp [c3SimStep, c3ApplyAction, hopt]
      rw [hsimEq, hstEq]
      refine ⟨hpos, hhist, hsome, fun T' hT' => ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := hmin T' hT'
      exact ⟨by omega, h2, h3, h4⟩
    | none =>
      have hhaltF : (runState H₀.toPortNumbering alg v₀ t).halted = false := by
        rw [← hsome, hopt]; rfl
      rw [runState_succ]
      cases ha : alg (runState H₀.toPortNumbering alg v₀ t).history with
      | none =>
        rw [runStep_of_none _ _ hhaltF ha]
        have hsimEq : c3SimStep (fun h => (alg h).map Fin.val) t
            (c3SimRun (fun h => (alg h).map Fin.val) t) =
            ((c3SimRun (fun h => (alg h).map Fin.val) t).1,
             (c3SimRun (fun h => (alg h).map Fin.val) t).2.1, some (t + 1)) := by
          dsimp only [c3SimStep, c3ApplyAction]
          rw [hopt, hhist]
          change Option.casesOn (motive := fun _ => ℕ × History × Option ℕ)
            ((alg (runState H₀.toPortNumbering alg v₀ t).history).map Fin.val) _ _ = _
          rw [ha]
          rfl
        rw [hsimEq]
        refine ⟨hpos, hhist, rfl, fun T hT => ?_⟩
        simp only [Option.some.injEq] at hT
        subst hT
        refine ⟨le_rfl, by omega, ?_, fun s hs => ?_⟩
        · rw [runState_succ, runStep_of_none _ _ hhaltF ha]
        · cases hsH : (runState H₀.toPortNumbering alg v₀ s).halted
          · rfl
          · have hEq := runState_eq_of_halted H₀.toPortNumbering alg v₀ (by omega : s ≤ t) hsH
            rw [← hEq, hhaltF] at hsH
            exact absurd hsH (by decide)
      | some p =>
        have hp : p.val < H₀.toSimpleGraph.degree (runState H₀.toPortNumbering alg v₀ t).pos :=
          runState_currentDeg H₀.toPortNumbering alg v₀ t ▸ p.isLt
        rw [runStep_of_some _ _ hhaltF ha hp]
        have hsimEq : c3SimStep (fun h => (alg h).map Fin.val) t
            (c3SimRun (fun h => (alg h).map Fin.val) t) =
            let tr := c3Step (c3SimRun (fun h => (alg h).map Fin.val) t).1 p.val
            (tr.1, (c3SimRun (fun h => (alg h).map Fin.val) t).2.1.push tr.2.1 tr.2.2, none) := by
          dsimp only [c3SimStep, c3ApplyAction]
          rw [hopt, hhist]
          change Option.casesOn (motive := fun _ => ℕ × History × Option ℕ)
            ((alg (runState H₀.toPortNumbering alg v₀ t).history).map Fin.val) _ _ = _
          rw [ha]
          rfl
        rw [hsimEq, hpos, hhist]
        have hspec := c3Step_spec (runState H₀.toPortNumbering alg v₀ t).pos ⟨p.val, hp⟩
        rw [hspec]
        exact ⟨rfl, rfl, rfl, fun T hT => by simp at hT⟩

/-- **White-box program-code impossibility**: even when a computable universal exploration
algorithm `U` is allowed to inspect the source code `c : Nat.Partrec.Code` of an enumeration
algorithm computing `canonEnum F`, no such `U` explores every graph of every infinite recursively
enumerable explorable family (proved via Kleene's Recursion Theorem
`Nat.Partrec.Code.fixed_point₂`). -/
theorem no_universal_code_alg :
    ¬ ∃ U : Nat.Partrec.Code → ExplorationAlg,
      Computable₂ (fun (c : Nat.Partrec.Code) (h : History) => (U c h).map Fin.val) ∧
      ∀ (c : Nat.Partrec.Code) (F : Set CanonGraph),
        F.Infinite → IsExplorable F → ComputesCanonEnum c F →
          ∀ G ∈ F, ∀ v : Fin G.1.size,
            ExploresGraph (U c) G.1.toPortNumbering v := by
  rintro ⟨U, hUcomp, hU⟩
  let raw : Nat.Partrec.Code → History → Option ℕ := fun c h => (U c h).map Fin.val
  let diagGraph : Nat.Partrec.Code → ℕ → CanonGraph := fun c n =>
    Option.casesOn (c3SimRun (raw c) n).2.2
      (canonRep (lollipopRing (n + 3) (by omega)))
      fun T =>
        cond (decide (n = T))
          (canonRep (markedRing (T + 1) (by omega)))
          (canonRep (lollipopRing (8 * (T + 1) + n + 3) (by omega)))
  have hdiagComp : Computable₂ diagGraph := by
    apply Computable₂.mk
    unfold diagGraph
    have ho : Computable fun p : Nat.Partrec.Code × ℕ => (c3SimRun (raw p.1) p.2).2.2 :=
      Computable.snd.comp (Computable.snd.comp (computable_c3SimRun hUcomp))
    have hnone : Computable fun p : Nat.Partrec.Code × ℕ =>
        canonRep (lollipopRing (p.2 + 3) (by omega)) :=
      (primrec_canonRep.comp primrec_lollipopRing).to_comp.comp Computable.snd
    have hsome : Computable₂ fun (p : Nat.Partrec.Code × ℕ) (T : ℕ) =>
        cond (decide (p.2 = T))
          (canonRep (markedRing (T + 1) (by omega)))
          (canonRep (lollipopRing (8 * (T + 1) + p.2 + 3) (by omega))) := by
      apply Computable₂.mk
      have hcond : Computable fun q : (Nat.Partrec.Code × ℕ) × ℕ => decide (q.1.2 = q.2) :=
        (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).decide.to_comp
      have hthen : Computable fun q : (Nat.Partrec.Code × ℕ) × ℕ =>
          canonRep (markedRing (q.2 + 1) (by omega)) :=
        (primrec_canonRep.comp primrec_markedRing).to_comp.comp Computable.snd
      have helse : Computable fun q : (Nat.Partrec.Code × ℕ) × ℕ =>
          canonRep (lollipopRing (8 * (q.2 + 1) + q.1.2 + 3) (by omega)) := by
        have hidx : Primrec fun q : (Nat.Partrec.Code × ℕ) × ℕ => 8 * (q.2 + 1) + q.1.2 :=
          Primrec.nat_add.comp
            (Primrec.nat_mul.comp (Primrec.const 8)
              (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
            (Primrec.snd.comp Primrec.fst)
        exact ((primrec_canonRep.comp primrec_lollipopRing).comp hidx).to_comp
      exact Computable.cond hcond hthen helse
    exact Computable.option_casesOn ho hnone hsome
  have hPart : Partrec₂ fun (c : Nat.Partrec.Code) (n : ℕ) =>
      Part.some (Encodable.encode (diagGraph c n)) :=
    (Primrec.encode.to_comp.comp hdiagComp).partrec
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.fixed_point₂ hPart
  let H₀ := lollipopRing 3 (by omega)
  let v₀ : Fin H₀.size := ⟨0, by rw [lollipopRing_size]; omega⟩
  by_cases hHalts : ∃ t : ℕ, (runState H₀.toPortNumbering (U c) v₀ t).halted = true
  · obtain ⟨t₀, ht₀⟩ := hHalts
    have hspecT₀ := c3SimRun_spec (U c) t₀
    have hsomeT₀ : (c3SimRun (raw c) t₀).2.2.isSome = true := hspecT₀.2.2.1.trans ht₀
    obtain ⟨T, hT_eq⟩ := Option.isSome_iff_exists.1 hsomeT₀
    obtain ⟨_, hT1, hTHalt, hTMin⟩ := hspecT₀.2.2.2 T hT_eq
    have hm : T < T + 1 := Nat.lt_succ_self T
    have hCompRep : ComputesCanonEnum c (repairedFamily T (T + 1) hm) := by
      intro n
      have heval : c.eval n = Part.some (Encodable.encode (diagGraph c n)) := congrFun hc n
      rw [heval]
      congr 2
      rw [canonEnum_repairedFamily]
      dsimp only [diagGraph, repairedEnum]
      have hspecN := c3SimRun_spec (U c) n
      by_cases hlt : n < T
      · have hnone : (c3SimRun (raw c) n).2.2 = none := by
          cases hopt : (c3SimRun (raw c) n).2.2 with
          | none => rfl
          | some T' =>
            obtain ⟨h1, _, h3, _⟩ := hspecN.2.2.2 T' hopt
            have hF := hTMin T' (by omega)
            rw [h3] at hF
            exact absurd hF (by decide)
        simp [hnone, hlt]
      · have hge : T ≤ n := by omega
        have hHaltN : (runState H₀.toPortNumbering (U c) v₀ n).halted = true := by
          rw [runState_eq_of_halted _ _ _ hge hTHalt]
          exact hTHalt
        obtain ⟨T', hT'_eq⟩ := Option.isSome_iff_exists.1 (hspecN.2.2.1.trans hHaltN)
        obtain ⟨_, _, hT'Halt, hT'Min⟩ := hspecN.2.2.2 T' hT'_eq
        have hTeq : T' = T := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with h1 | h2
          · have hF := hTMin T' h1; rw [hT'Halt] at hF; exact absurd hF (by decide)
          · have hF := hT'Min T h2; rw [hTHalt] at hF; exact absurd hF (by decide)
        rw [hTeq] at hT'_eq
        rw [hT'_eq]
        by_cases heq : n = T
        · subst heq; simp
        · simp [hlt, heq]
    let H_m := canonRep (markedRing (T + 1) (by omega))
    have hHmMem : H_m ∈ repairedFamily T (T + 1) hm := by
      refine ⟨T, ?_⟩
      simp [repairedEnum, H_m]
    obtain ⟨e_m⟩ := FinPortGraph.isPortIso_iff.1
      (canonRep_isPortIso (markedRing (T + 1) (by omega)))
    let w : Fin H_m.1.size := e_m.toEquiv ⟨3 * (T + 1), by rw [markedRing_size]; omega⟩
    have htv : truncatedView H₀.toPortNumbering v₀ (T + 1) =
        truncatedView H_m.1.toPortNumbering w (T + 1) := by
      rw [← truncatedView_of_portIso e_m]
      exact truncatedView_lollipopRing_three_eq_markedRing (T + 1) (by omega) (T + 1) (by omega)
    have hAgree := runState_eq_of_truncatedView_eq (U c) T htv
    have hHaltW : (runState H_m.1.toPortNumbering (U c) w T).halted = true :=
      hAgree.2.1.symm.trans hTHalt
    obtain ⟨T₂, _, hAll₂⟩ := hU c (repairedFamily T (T + 1) hm)
      (repairedFamily_infinite T (T + 1) hm) (repairedFamily_isExplorable T (T + 1) hm)
      hCompRep H_m hHmMem w
    have hAllAtT : ∀ z : Fin H_m.1.size,
        z ∈ (runState H_m.1.toPortNumbering (U c) w T).visited := by
      intro z
      by_cases hle : T ≤ T₂
      · rw [← runState_eq_of_halted _ _ _ hle hHaltW]
        exact hAll₂ z
      · exact runState_visited_subset _ _ _ (by omega : T₂ ≤ T) (hAll₂ z)
    have hCard := card_le_of_visited_all H_m.1.toPortNumbering (U c) w T hAllAtT
    rw [Fintype.card_fin] at hCard
    have hSz : H_m.1.size = 8 * (T + 1) + 1 := by simp [H_m, canonRep_size, markedRing_size]
    omega
  · push Not at hHalts
    have hCompBase : ComputesCanonEnum c baseFamily := by
      intro n
      have heval : c.eval n = Part.some (Encodable.encode (diagGraph c n)) := congrFun hc n
      rw [heval]
      congr 2
      rw [canonEnum_baseFamily]
      have hspecN := c3SimRun_spec (U c) n
      have hnone : (c3SimRun (raw c) n).2.2 = none := by
        cases hopt : (c3SimRun (raw c) n).2.2 with
        | none => rfl
        | some T =>
          obtain ⟨_, _, h3, _⟩ := hspecN.2.2.2 T hopt
          exact absurd h3 (hHalts T)
      simp [diagGraph, baseEnum, hnone]
    let G₀ := canonRep H₀
    have hG₀Mem : G₀ ∈ baseFamily := ⟨0, rfl⟩
    obtain ⟨e₀⟩ := FinPortGraph.isPortIso_iff.1 (canonRep_isPortIso H₀)
    obtain ⟨T, hHaltG₀, _⟩ := hU c baseFamily baseFamily_infinite baseFamily_isExplorable
      hCompBase G₀ hG₀Mem (e₀.toEquiv v₀)
    have hIso := runState_of_portIso e₀ (U c) v₀ T
    have hHalt₀ : (runState H₀.toPortNumbering (U c) v₀ T).halted = true :=
      hIso.2.2.1.symm.trans hHaltG₀
    exact hHalts T hHalt₀

/-! ### Section 4: Undecidability of explorability (`main.tex:443`) -/

/-- Action of a deterministic oracle decision procedure querying an oracle `Q → A`. -/
inductive OracleDeciderAction (Q : Type*) where
  /-- Issue query `query : Q` to the oracle. -/
  | ask (query : Q)
  /-- Terminate and return boolean verdict `ans`. -/
  | output (ans : Bool)
deriving DecidableEq

/-- Deterministic oracle decision procedure mapping the list of answers received so far to its
next action. -/
abbrev OracleDecider (Q A : Type*) := List A → OracleDeciderAction Q

/-- Execution of `D : OracleDecider Q A` with oracle `oracle` for `t` steps, returning
`(answers, queries, output)`. -/
def runDecider {Q A : Type*} (D : OracleDecider Q A) (oracle : Q → A) :
    ℕ → List A × List Q × Option Bool
  | 0 => ([], [], none)
  | t + 1 =>
    let st := runDecider D oracle t
    match st.2.2 with
    | some _ => st
    | none =>
      match D st.1 with
      | .output b => (st.1, st.2.1, some b)
      | .ask q => (st.1 ++ [oracle q], st.2.1 ++ [q], none)

private theorem runDecider_queries_mono {Q A : Type*} (D : OracleDecider Q A) (oracle : Q → A)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    ∀ q ∈ (runDecider D oracle t₁).2.1, q ∈ (runDecider D oracle t₂).2.1 := by
  induction hle with
  | refl => intro q hq; exact hq
  | @step m _ ih =>
    intro q hq
    have hqm := ih q hq
    dsimp only [runDecider]
    cases (runDecider D oracle m).2.2 with
    | some _ => exact hqm
    | none =>
      cases D (runDecider D oracle m).1 with
      | output _ => exact hqm
      | ask _ => exact List.mem_append_left _ hqm

private theorem runDecider_eq_of_oracle_agree {Q A : Type*} (D : OracleDecider Q A)
    {O₁ O₂ : Q → A} {t : ℕ}
    (hAgree : ∀ q ∈ (runDecider D O₁ t).2.1, O₁ q = O₂ q) :
    runDecider D O₁ t = runDecider D O₂ t := by
  have hstrong : ∀ s ≤ t, runDecider D O₁ s = runDecider D O₂ s := by
    intro s
    induction s with
    | zero => intro _; rfl
    | succ s ih =>
      intro hs
      have hprev := ih (Nat.le_of_succ_le hs)
      dsimp only [runDecider]
      rw [← hprev]
      cases hopt : (runDecider D O₁ s).2.2 with
      | some _ => rfl
      | none =>
        cases hact : D (runDecider D O₁ s).1 with
        | output _ => rfl
        | ask q =>
          have hqMem : q ∈ (runDecider D O₁ t).2.1 := by
            apply runDecider_queries_mono D O₁ hs
            dsimp only [runDecider]
            rw [hopt, hact]
            exact List.mem_append_right _ (List.mem_singleton_self _)
          dsimp only
          rw [hAgree q hqMem]
  exact hstrong t le_rfl

/-- `DecidesBoolOracle D oracle P` holds when `D` with oracle `oracle` halts and outputs `true`
if and only if `P` holds. -/
@[expose] def DecidesBoolOracle {Q A : Type*} (D : OracleDecider Q A) (oracle : Q → A)
    (P : Prop) : Prop :=
  ∃ (t : ℕ) (b : Bool), (runDecider D oracle t).2.2 = some b ∧ (b = true ↔ P)

/-- **Section 4 undecidability (oracle model, `main.tex:443`)**: no oracle decision procedure
querying `canonEnum F` can decide whether an infinite recursively enumerable family `F` is
explorable. -/
theorem not_exists_oracle_explorability_decider :
    ¬ ∃ D : OracleDecider ℕ CanonGraph,
      ∀ (F : Set CanonGraph), F.Infinite → Computable (canonEnum F) →
        DecidesBoolOracle D (canonEnum F) (IsExplorable F) := by
  rintro ⟨D, hD⟩
  obtain ⟨t, b, hOut, hIff⟩ := hD baseFamily baseFamily_infinite computable_canonEnum_baseFamily
  have hb : b = true := hIff.2 baseFamily_isExplorable
  subst hb
  let r := (runDecider D (canonEnum baseFamily) t).2.1.foldl max 0 + 1
  have hr : 1 ≤ r := by omega
  have hAgree : ∀ q ∈ (runDecider D (canonEnum baseFamily) t).2.1,
      canonEnum baseFamily q = canonEnum (pelcOriginalFamily r) q := by
    intro q hq
    have hqr : q < r := by
      have hle := foldl_max_ge (a := 0) q hq
      omega
    rw [canonEnum_baseFamily, canonEnum_pelcOriginalFamily]
    simp [baseEnum, pelcOriginalEnum, hqr]
  have hEq := runDecider_eq_of_oracle_agree D hAgree
  obtain ⟨t₂, b₂, hOut₂, hIff₂⟩ := hD (pelcOriginalFamily r) (pelcOriginalFamily_infinite r)
    (computable_canonEnum_pelcOriginalFamily r)
  have hOutAtT : (runDecider D (canonEnum (pelcOriginalFamily r)) t).2.2 = some true := by
    rw [← hEq]; exact hOut
  have hPersist : ∀ {s₁ s₂ : ℕ} {x : Bool}, s₁ ≤ s₂ →
      (runDecider D (canonEnum (pelcOriginalFamily r)) s₁).2.2 = some x →
      (runDecider D (canonEnum (pelcOriginalFamily r)) s₂).2.2 = some x := by
    intro s₁ s₂ x hle hx
    induction hle with
    | refl => exact hx
    | @step m _ ih =>
      dsimp only [runDecider]
      rw [ih]
      exact ih
  have hb₂ : b₂ = true := by
    by_cases hle : t ≤ t₂
    · exact Option.some.inj (hOut₂.symm.trans (hPersist hle hOutAtT))
    · exact Option.some.inj ((hPersist (by omega : t₂ ≤ t) hOut₂).symm.trans hOutAtT)
  exact pelcOriginalFamily_not_explorable r hr (hIff₂.1 hb₂)

/-- **Section 4 undecidability (white-box code model, `main.tex:443`)**: no computable algorithm
taking the source code `c : Nat.Partrec.Code` of an enumeration algorithm for an infinite
recursively enumerable family `F` can decide whether `F` is explorable. -/
theorem not_exists_code_explorability_decider :
    ¬ ∃ dec : Nat.Partrec.Code → Bool, Computable dec ∧
      ∀ (c : Nat.Partrec.Code) (F : Set CanonGraph),
        F.Infinite → ComputesCanonEnum c F → (dec c = true ↔ IsExplorable F) := by
  rintro ⟨dec, hdecComp, hdec⟩
  let diag : Nat.Partrec.Code → ℕ → CanonGraph := fun c n =>
    cond (dec c) (pelcOriginalEnum 1 n) (baseEnum n)
  have hdiagComp : Computable₂ diag :=
    Computable₂.mk (Computable.cond (hdecComp.comp Computable.fst)
      ((primrec_pelcOriginalEnum 1).to_comp.comp Computable.snd)
      (primrec_baseEnum.to_comp.comp Computable.snd))
  have hPart : Partrec₂ fun (c : Nat.Partrec.Code) (n : ℕ) =>
      Part.some (Encodable.encode (diag c n)) :=
    (Primrec.encode.to_comp.comp hdiagComp).partrec
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.fixed_point₂ hPart
  cases hval : dec c
  · have hComp : ComputesCanonEnum c baseFamily := by
      intro n
      have heval : c.eval n = Part.some (Encodable.encode (diag c n)) := congrFun hc n
      rw [heval, canonEnum_baseFamily]
      simp [diag, hval]
    have htrue := (hdec c baseFamily baseFamily_infinite hComp).2 baseFamily_isExplorable
    rw [hval] at htrue
    exact absurd htrue (by decide)
  · have hComp : ComputesCanonEnum c (pelcOriginalFamily 1) := by
      intro n
      have heval : c.eval n = Part.some (Encodable.encode (diag c n)) := congrFun hc n
      rw [heval, canonEnum_pelcOriginalFamily]
      simp [diag, hval]
    have hExp := (hdec c (pelcOriginalFamily 1) (pelcOriginalFamily_infinite 1) hComp).1 hval
    exact pelcOriginalFamily_not_explorable 1 le_rfl hExp

/-! ### Joint non-vacuity witnesses on non-degenerate graphs (`size ≥ 4`) -/

/-- Non-degenerate joint witness for `baseFamily`: it is infinite, explorable, recursively
enumerable, recursive, and contains the 4-vertex lollipop graph `C_3`. -/
theorem baseFamily_nonvacuous_witness :
    baseFamily.Infinite ∧
    IsExplorable baseFamily ∧
    Computable (canonEnum baseFamily) ∧
    ComputablePred (· ∈ baseFamily) ∧
    ∃ G ∈ baseFamily, G.1.size = 4 :=
  ⟨baseFamily_infinite, baseFamily_isExplorable, computable_canonEnum_baseFamily,
    computablePred_baseFamily, baseEnum 0, ⟨0, rfl⟩, baseEnum_size 0⟩

/-- Non-degenerate joint witness for `repairedFamily 1 2`: it is infinite, explorable, recursively
enumerable, recursive, and contains the 17-vertex marked ring `D_2`. -/
theorem repairedFamily_nonvacuous_witness :
    (repairedFamily 1 2 (by omega)).Infinite ∧
    IsExplorable (repairedFamily 1 2 (by omega)) ∧
    Computable (canonEnum (repairedFamily 1 2 (by omega))) ∧
    ComputablePred (· ∈ repairedFamily 1 2 (by omega)) ∧
    ∃ G ∈ repairedFamily 1 2 (by omega), G.1.size = 17 :=
  ⟨repairedFamily_infinite 1 2 (by omega), repairedFamily_isExplorable 1 2 (by omega),
    computable_canonEnum_repairedFamily 1 2 (by omega),
    computablePred_repairedFamily 1 2 (by omega),
    repairedEnum 1 2 (by omega) 1, ⟨1, rfl⟩,
    by simp [repairedEnum_size]⟩

/-- Non-degenerate joint witness for the Formalization Note disproof: `pelcOriginalFamily 1` is
infinite, recursively enumerable, recursive, contains `C_3` (size `4`) and `D_2` (size `17`), and
is not explorable. -/
theorem pelcOriginalFamily_nonvacuous_witness :
    (pelcOriginalFamily 1).Infinite ∧
    Computable (canonEnum (pelcOriginalFamily 1)) ∧
    ComputablePred (· ∈ pelcOriginalFamily 1) ∧
    ¬ IsExplorable (pelcOriginalFamily 1) ∧
    (∃ G ∈ pelcOriginalFamily 1, G.1.size = 4) ∧
    (∃ G ∈ pelcOriginalFamily 1, G.1.size = 17) :=
  ⟨pelcOriginalFamily_infinite 1, computable_canonEnum_pelcOriginalFamily 1,
    computablePred_pelcOriginalFamily 1, pelcOriginalFamily_not_explorable 1 le_rfl,
    ⟨pelcOriginalEnum 1 0, ⟨0, rfl⟩, by simp [pelcOriginalEnum_size]⟩,
    ⟨pelcOriginalEnum 1 1, ⟨1, rfl⟩, by simp [pelcOriginalEnum_size]⟩⟩

end Papers.arxiv_2303_10394

end

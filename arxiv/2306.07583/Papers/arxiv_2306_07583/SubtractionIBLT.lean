module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Fleischhacker, Kasper Green Larsen,
   Maciej Obremski, Mark Simkin, "Invertible Bloom Lookup Tables with Less Memory and
   Randomness", arXiv:2306.07583, https://arxiv.org/abs/2306.07583, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2024.54. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.KWiseIndependent
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2306_07583.ExpHash
public import Papers.arxiv_2306_07583.StackedIBLT
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finsupp.Single
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stacked IBLT Supporting Subtraction (Section 4.2, Figures 3–4, Theorem 5)

This module formalizes the subtraction-capable Basic and Stacked IBLT constructions (Figures 3–4,
`fig:stackedfilterwithsubstraction`, `fig:basicfilterwithsubtract`, `main.tex:476-588`), the
ideal-hash coupling analysis, and the main subtraction theorem (Theorem 5, `main.tex:590-643`) of
Fleischhacker, Larsen, Obremski, and Simkin (`arXiv:2306.07583`), building on the exponential hash
collision bound (`Papers.arxiv_2306_07583.ExpHash`).

## Main definitions

* `Papers.arxiv_2306_07583.SubBasicIBLT`, `subBasicInit`, `subBasicInsert`, `subBasicDelete`,
  `subBasicSub`, `subBasicListEntries`: modified basic IBLT with `hashSum` matrix (`Figure 4`).
* `Papers.arxiv_2306_07583.SubStackedIBLT`, `subStackedInit`, `subStackedInsert`,
  `subStackedDelete`, `subStackedSub`, `subStackedListEntries`: modified stacked IBLT (`Figure 3`).
* `Papers.arxiv_2306_07583.subPrimeConst`: explicit universal constant `C` in Theorem 5.

## Main results

* `Papers.arxiv_2306_07583.subStackedIBLT_main` (**Theorem 5**, `main.tex:590-643`): decoding
  `Insert'(S) - Insert'(S')` recovers `S △ S'` with probability at least `1 - 2 * δ`.
-/

public section

namespace Papers.arxiv_2306_07583

open Finset Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

/-! ### Modified Basic and Stacked IBLT Supporting Subtraction (Figures 3–4, `main.tex:476-588`) -/

/-- A modified basic IBLT with `ρ` rows and `γ` columns storing integer key sums `K`, value sums
`V`, integer counts `C`, and hash sums `H` (`fig:basicfilterwithsubtract`, `main.tex:538-588`). -/
@[ext]
structure SubBasicIBLT (V H : Type*) (ρ γ : ℕ) where
  /-- Matrix `K` of cell integer key sums. -/
  keySum : Fin ρ → Fin γ → ℤ
  /-- Matrix `V` of cell value sums. -/
  valSum : Fin ρ → Fin γ → V
  /-- Matrix `C` of cell integer counts. -/
  count : Fin ρ → Fin γ → ℤ
  /-- Matrix `H` of cell hash sums. -/
  hashSum : Fin ρ → Fin γ → H

/-- Initialize an empty subtraction-capable basic IBLT (`BasicInit'`, `main.tex:541-547`). -/
def subBasicInit {V H : Type*} [Zero V] [Zero H] {ρ γ : ℕ} : SubBasicIBLT V H ρ γ where
  keySum := fun _ _ => 0
  valSum := fun _ _ => 0
  count := fun _ _ => 0
  hashSum := fun _ _ => 0

/-- Insert a finite set `S` of key-value pairs into a modified basic IBLT
(`BasicInsert'`, `main.tex:562-571`). -/
def subBasicInsert {p : ℕ} {V H : Type*} [AddCommMonoid V] [AddCommMonoid H] {ρ γ : ℕ}
    (T : SubBasicIBLT V H ρ γ) (S : Finset (ZMod p × V)) (h : Fin ρ → ZMod p → Fin γ)
    (g : ℤ → H) : SubBasicIBLT V H ρ γ where
  keySum := fun r j => T.keySum r j + ∑ x ∈ S with h r x.1 = j, (x.1.val : ℤ)
  valSum := fun r j => T.valSum r j + ∑ x ∈ S with h r x.1 = j, x.2
  count := fun r j => T.count r j + ∑ _x ∈ S with h r _x.1 = j, (1 : ℤ)
  hashSum := fun r j => T.hashSum r j + ∑ x ∈ S with h r x.1 = j, g (x.1.val : ℤ)

/-- Cell-wise subtraction of two modified basic IBLTs (`T₁ - T₂`). -/
def subBasicSub {V H : Type*} [Sub V] [Sub H] {ρ γ : ℕ}
    (T₁ T₂ : SubBasicIBLT V H ρ γ) : SubBasicIBLT V H ρ γ where
  keySum := fun r j => T₁.keySum r j - T₂.keySum r j
  valSum := fun r j => T₁.valSum r j - T₂.valSum r j
  count := fun r j => T₁.count r j - T₂.count r j
  hashSum := fun r j => T₁.hashSum r j - T₂.hashSum r j

/-- Signed deletion `BasicDelete'(T, S_+, S_-, h, g)` (`main.tex:573-582`): subtracts entries of
`S_+` (sign `+1`) and adds entries of `S_-` (sign `-1`). -/
def subBasicDelete {p : ℕ} {V H : Type*} [AddCommGroup V] [AddCommGroup H] {ρ γ : ℕ}
    (T : SubBasicIBLT V H ρ γ) (S_pos S_neg : Finset (ZMod p × V))
    (h : Fin ρ → ZMod p → Fin γ) (g : ℤ → H) : SubBasicIBLT V H ρ γ where
  keySum := fun r j =>
    T.keySum r j - (∑ x ∈ S_pos with h r x.1 = j, (x.1.val : ℤ)) +
      (∑ x ∈ S_neg with h r x.1 = j, (x.1.val : ℤ))
  valSum := fun r j =>
    T.valSum r j - (∑ x ∈ S_pos with h r x.1 = j, x.2) +
      (∑ x ∈ S_neg with h r x.1 = j, x.2)
  count := fun r j =>
    T.count r j - (∑ _x ∈ S_pos with h r _x.1 = j, (1 : ℤ)) +
      (∑ _x ∈ S_neg with h r _x.1 = j, (1 : ℤ))
  hashSum := fun r j =>
    T.hashSum r j - (∑ x ∈ S_pos with h r x.1 = j, g (x.1.val : ℤ)) +
      (∑ x ∈ S_neg with h r x.1 = j, g (x.1.val : ℤ))

/-- Extract `(S_+, S_-)` from a modified basic IBLT (`BasicListEntries'`, `main.tex:549-559`):
cells with `C = 1` and `H = g(K)` contribute to `S_+`, and cells with `C = -1` and `-H = g(-K)`
contribute `(-K, -V)` to `S_-`. -/
def subBasicListEntries {p : ℕ} {V H : Type*} [Neg V] [Neg H]
    [DecidableEq V] [DecidableEq H] {ρ γ : ℕ}
    (T : SubBasicIBLT V H ρ γ) (g : ℤ → H) :
    Finset (ZMod p × V) × Finset (ZMod p × V) :=
  let posCells := (Finset.univ : Finset (Fin ρ × Fin γ)).filter fun ij =>
    T.count ij.1 ij.2 = 1 ∧ T.hashSum ij.1 ij.2 = g (T.keySum ij.1 ij.2)
  let negCells := (Finset.univ : Finset (Fin ρ × Fin γ)).filter fun ij =>
    T.count ij.1 ij.2 = -1 ∧ -T.hashSum ij.1 ij.2 = g (-T.keySum ij.1 ij.2)
  (posCells.image fun ij => ((T.keySum ij.1 ij.2 : ZMod p), T.valSum ij.1 ij.2),
   negCells.image fun ij => (((-T.keySum ij.1 ij.2 : ℤ) : ZMod p), -T.valSum ij.1 ij.2))

/-- A modified Stacked IBLT supporting subtraction (`fig:stackedfilterwithsubstraction`,
`main.tex:476-511`). -/
@[ext]
structure SubStackedIBLT (V H : Type*) (cfg : StackedConfig) where
  /-- The level-`t` modified basic IBLT table `T_t`. -/
  tables : ∀ t : Fin cfg.numLevels, SubBasicIBLT V H (cfg.rows t) (cfg.cols t)

/-- Initialize an empty subtraction-capable Stacked IBLT (`Init'`, `main.tex:479-486`). -/
def subStackedInit {V H : Type*} [Zero V] [Zero H] {cfg : StackedConfig} :
    SubStackedIBLT V H cfg where
  tables := fun _ => subBasicInit

/-- Insert `S` into every level of a subtraction-capable Stacked IBLT
(`Insert'`, `main.tex:488-492`). -/
def subStackedInsert {p : ℕ} {V H : Type*} [AddCommMonoid V] [AddCommMonoid H]
    {cfg : StackedConfig} (T : SubStackedIBLT V H cfg) (S : Finset (ZMod p × V))
    (h : StackedHash (ZMod p) cfg) (g : ℤ → H) : SubStackedIBLT V H cfg where
  tables := fun t => subBasicInsert (T.tables t) S (h t) g

/-- Cell-wise subtraction of two modified Stacked IBLTs (`T₁ - T₂`). -/
def subStackedSub {V H : Type*} [Sub V] [Sub H] {cfg : StackedConfig}
    (T₁ T₂ : SubStackedIBLT V H cfg) : SubStackedIBLT V H cfg where
  tables := fun t => subBasicSub (T₁.tables t) (T₂.tables t)

/-- Signed deletion across every level of a subtraction-capable Stacked IBLT
(`Delete'`, `main.tex:493-497`). -/
def subStackedDelete {p : ℕ} {V H : Type*} [AddCommGroup V] [AddCommGroup H]
    {cfg : StackedConfig} (T : SubStackedIBLT V H cfg) (S_pos S_neg : Finset (ZMod p × V))
    (h : StackedHash (ZMod p) cfg) (g : ℤ → H) : SubStackedIBLT V H cfg where
  tables := fun t => subBasicDelete (T.tables t) S_pos S_neg (h t) g

/-- Prefix decoding loop of `ListEntries'` over the first `m ≤ cfg.numLevels` levels, returning
accumulated `(S_+, S_-)` (`main.tex:500-507`). -/
def subStackedListEntriesAux {p : ℕ} {V H : Type*} [AddCommGroup V] [AddCommGroup H]
    [DecidableEq V] [DecidableEq H] {cfg : StackedConfig}
    (T : SubStackedIBLT V H cfg) (h : StackedHash (ZMod p) cfg) (g : ℤ → H) :
    (m : ℕ) → m ≤ cfg.numLevels → Finset (ZMod p × V) × Finset (ZMod p × V)
  | 0, _ => (∅, ∅)
  | m + 1, hm =>
    let prev := subStackedListEntriesAux T h g m (Nat.le_of_succ_le hm)
    let t : Fin cfg.numLevels := ⟨m, hm⟩
    let T' := subBasicDelete (T.tables t) prev.1 prev.2 (h t) g
    let delta := subBasicListEntries T' g
    (prev.1 ∪ delta.1, prev.2 ∪ delta.2)

/-- Decode the symmetric difference from a subtracted Stacked IBLT (`ListEntries'`,
`main.tex:500-507`). -/
def subStackedListEntries {p : ℕ} {V H : Type*} [AddCommGroup V] [AddCommGroup H]
    [DecidableEq V] [DecidableEq H] {cfg : StackedConfig}
    (T : SubStackedIBLT V H cfg) (h : StackedHash (ZMod p) cfg) (g : ℤ → H) :
    Finset (ZMod p × V) :=
  let res := subStackedListEntriesAux T h g cfg.numLevels le_rfl
  res.1 ∪ res.2

/-- Explicit universal constant `C` in the prime-modulus lower bound of Theorem 5
(`main.tex:591`). -/
def subPrimeConst : ℕ := 2 * stackedSpaceConst

/-! ### Ideal Hash Function and Coupling Analysis (Theorem 5 Proof Core) -/

/-- The ideal hash function `g̃(x) = e_x ∈ ℤ →₀ ℤ` (`main.tex:614-620`). -/
private noncomputable def idealHash (x : ℤ) : ℤ →₀ ℤ := Finsupp.single x 1

/-- Cancellation identity for subtracted sums: `∑_S f - ∑_{S'} f = ∑_{S \ S'} f - ∑_{S' \ S} f`. -/
private lemma sum_filter_sub_symm {α M : Type*} [AddCommGroup M] [DecidableEq α]
    (S S' : Finset α) (P : α → Prop) [DecidablePred P] (f : α → M) :
    (∑ x ∈ S with P x, f x) - (∑ x ∈ S' with P x, f x) =
      (∑ x ∈ S \ S' with P x, f x) - (∑ x ∈ S' \ S with P x, f x) := by
  have h1 : S.filter P = (S \ S').filter P ∪ (S ∩ S').filter P := by
    ext x; simp only [mem_filter, mem_union, mem_sdiff, mem_inter]; tauto
  have h2 : S'.filter P = (S' \ S).filter P ∪ (S ∩ S').filter P := by
    ext x; simp only [mem_filter, mem_union, mem_sdiff, mem_inter]; tauto
  have hd1 : Disjoint ((S \ S').filter P) ((S ∩ S').filter P) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [mem_filter, mem_sdiff, mem_inter] at hx1 hx2; exact hx1.1.2 hx2.1.2
  have hd2 : Disjoint ((S' \ S).filter P) ((S ∩ S').filter P) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [mem_filter, mem_sdiff, mem_inter] at hx1 hx2; exact hx1.1.2 hx2.1.1
  rw [h1, h2, Finset.sum_union hd1, Finset.sum_union hd2, add_sub_add_right_eq_sub]

private lemma subBasicDelete_sub_helper {p : ℕ} {V M : Type*} [AddCommGroup M]
    [DecidableEq V] {ρ γ : ℕ} {S S' S_pos S_neg : Finset (ZMod p × V)}
    (hpos : S_pos ⊆ S \ S') (hneg : S_neg ⊆ S' \ S)
    (h : Fin ρ → ZMod p → Fin γ) (r : Fin ρ) (j : Fin γ) (f : ZMod p × V → M) :
    ((∑ x ∈ S with h r x.1 = j, f x) - (∑ x ∈ S' with h r x.1 = j, f x)) -
        (∑ x ∈ S_pos with h r x.1 = j, f x) + (∑ x ∈ S_neg with h r x.1 = j, f x) =
      (∑ x ∈ (S \ S') \ S_pos with h r x.1 = j, f x) -
        (∑ x ∈ (S' \ S) \ S_neg with h r x.1 = j, f x) := by
  rw [sum_filter_sub_symm]
  have hsplit_sub : ∀ {A B : Finset (ZMod p × V)}, B ⊆ A →
      (∑ x ∈ A with h r x.1 = j, f x) - (∑ x ∈ B with h r x.1 = j, f x) =
        ∑ x ∈ A \ B with h r x.1 = j, f x := by
    intro A B hBA
    have hsp : A.filter (fun x => h r x.1 = j) =
        (A \ B).filter (fun x => h r x.1 = j) ∪ B.filter (fun x => h r x.1 = j) := by
      ext x; simp only [mem_filter, mem_union, mem_sdiff]
      refine ⟨fun ⟨hxA, hhj⟩ =>
          if hxB : x ∈ B then Or.inr ⟨hxB, hhj⟩ else Or.inl ⟨⟨hxA, hxB⟩, hhj⟩,
        fun h' => h'.elim (fun h1 => ⟨h1.1.1, h1.2⟩) (fun h2 => ⟨hBA h2.1, h2.2⟩)⟩
    have hdj : Disjoint ((A \ B).filter (fun x => h r x.1 = j))
        (B.filter (fun x => h r x.1 = j)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [mem_filter, mem_sdiff] at hx1 hx2; exact hx1.1.2 hx2.1
    rw [hsp, Finset.sum_union hdj, add_sub_cancel_right]
  rw [← hsplit_sub hpos, ← hsplit_sub hneg]
  abel

/-- Subtracting `S_+ ⊆ R_+` and adding `S_- ⊆ R_-` from `Insert'(R_+) - Insert'(R_-)` leaves
`Insert'(R_+ \ S_+) - Insert'(R_- \ S_-)`. -/
private lemma subBasicDelete_sub_eq {p : ℕ} {V H : Type*} [AddCommGroup V] [AddCommGroup H]
    [DecidableEq V] {ρ γ : ℕ} {S S' S_pos S_neg : Finset (ZMod p × V)}
    (hpos : S_pos ⊆ S \ S') (hneg : S_neg ⊆ S' \ S)
    (h : Fin ρ → ZMod p → Fin γ) (g : ℤ → H) :
    subBasicDelete
      (subBasicSub (subBasicInsert subBasicInit S h g) (subBasicInsert subBasicInit S' h g))
      S_pos S_neg h g =
    subBasicSub
      (subBasicInsert subBasicInit ((S \ S') \ S_pos) h g)
      (subBasicInsert subBasicInit ((S' \ S) \ S_neg) h g) := by
  ext r j
  · simp only [subBasicDelete, subBasicSub, subBasicInsert, subBasicInit, zero_add]
    exact subBasicDelete_sub_helper hpos hneg h r j (fun x => (x.1.val : ℤ))
  · simp only [subBasicDelete, subBasicSub, subBasicInsert, subBasicInit, zero_add]
    exact subBasicDelete_sub_helper hpos hneg h r j Prod.snd
  · simp only [subBasicDelete, subBasicSub, subBasicInsert, subBasicInit, zero_add]
    exact subBasicDelete_sub_helper hpos hneg h r j (fun _ => (1 : ℤ))
  · simp only [subBasicDelete, subBasicSub, subBasicInsert, subBasicInit, zero_add]
    exact subBasicDelete_sub_helper hpos hneg h r j (fun x => g (x.1.val : ℤ))

private lemma finsupp_sum_apply {α : Type*} (s : Finset α)
    (f : α → ℤ →₀ ℤ) (z : ℤ) : (∑ x ∈ s, f x) z = ∑ x ∈ s, f x z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

/-- Under `idealHash`, `subBasicListEntries` on `Insert'(P) - Insert'(N)` (for disjoint `P, N`
with `UniqueKeys (P ∪ N)`) recovers `(P ∩ uniqueInBasic h (P ∪ N), N ∩ uniqueInBasic h (P ∪ N))`. -/
private lemma subBasicListEntries_idealHash_eq {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [DecidableEq V] {ρ γ : ℕ}
    {P N : Finset (ZMod p × V)} (hdisj : Disjoint P N) (huniq : UniqueKeys (P ∪ N))
    (h : Fin ρ → ZMod p → Fin γ) :
    subBasicListEntries
      (subBasicSub (subBasicInsert subBasicInit P h idealHash)
        (subBasicInsert subBasicInit N h idealHash)) idealHash =
    (P ∩ uniqueInBasic h (P ∪ N), N ∩ uniqueInBasic h (P ∪ N)) := by
  classical
  set T := subBasicSub (subBasicInsert subBasicInit P h idealHash)
    (subBasicInsert subBasicInit N h idealHash)
  have hno_false_pos (r : Fin ρ) (j : Fin γ) :
      T.count r j = 1 → T.hashSum r j = idealHash (T.keySum r j) →
      (P.filter fun x => h r x.1 = j).card = 1 ∧ (N.filter fun x => h r x.1 = j).card = 0 := by
    intro hcnt hhash
    set Prj := P.filter fun x => h r x.1 = j
    set Nrj := N.filter fun x => h r x.1 = j
    have hcnt' : (Prj.card : ℤ) - (Nrj.card : ℤ) = 1 := by
      simpa [T, subBasicSub, subBasicInsert, subBasicInit, Prj, Nrj] using hcnt
    suffices hN0 : Nrj.card = 0 by omega
    by_contra hNne
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hNne)
    have hyN : y ∈ N := (Finset.mem_filter.mp hy).1
    have hhash_val := congrArg (fun f : ℤ →₀ ℤ => f (y.1.val : ℤ)) hhash
    have hP_eval : (∑ x ∈ Prj, idealHash (x.1.val : ℤ)) (y.1.val : ℤ) = 0 := by
      rw [finsupp_sum_apply]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxP : x ∈ P := (Finset.mem_filter.mp hx).1
      have hne_key : (x.1.val : ℤ) ≠ (y.1.val : ℤ) := by
        intro hEq
        have hkEq : x.1 = y.1 := ZMod.val_injective p (Int.ofNat.inj hEq)
        have hxy : x = y := huniq.eq_of_fst_eq (Finset.mem_union_left _ hxP)
          (Finset.mem_union_right _ hyN) hkEq
        exact Finset.disjoint_left.mp hdisj hxP (hxy ▸ hyN)
      simp only [idealHash, Finsupp.single_apply, hne_key, ↓reduceIte]
    have hN_eval : (∑ x ∈ Nrj, idealHash (x.1.val : ℤ)) (y.1.val : ℤ) = 1 := by
      rw [finsupp_sum_apply, Finset.sum_eq_single y]
      · simp [idealHash]
      · intro x hx hxy
        have hxN : x ∈ N := (Finset.mem_filter.mp hx).1
        have hne_key : (x.1.val : ℤ) ≠ (y.1.val : ℤ) := by
          intro hEq
          have hkEq : x.1 = y.1 := ZMod.val_injective p (Int.ofNat.inj hEq)
          exact hxy (huniq.eq_of_fst_eq (Finset.mem_union_right _ hxN)
            (Finset.mem_union_right _ hyN) hkEq)
        simp only [idealHash, Finsupp.single_apply, hne_key, ↓reduceIte]
      · intro hny; exact absurd hy hny
    have hLHS : (T.hashSum r j) (y.1.val : ℤ) = -1 := by
      simp only [T, subBasicSub, subBasicInsert, subBasicInit, zero_add, Finsupp.sub_apply]
      rw [hP_eval, hN_eval]
      norm_num
    rw [hLHS] at hhash_val
    simp only [idealHash, Finsupp.single_apply] at hhash_val
    split_ifs at hhash_val
  have hno_false_neg (r : Fin ρ) (j : Fin γ) :
      T.count r j = -1 → -T.hashSum r j = idealHash (-T.keySum r j) →
      (P.filter fun x => h r x.1 = j).card = 0 ∧ (N.filter fun x => h r x.1 = j).card = 1 := by
    intro hcnt hhash
    set Prj := P.filter fun x => h r x.1 = j
    set Nrj := N.filter fun x => h r x.1 = j
    have hcnt' : (Prj.card : ℤ) - (Nrj.card : ℤ) = -1 := by
      simpa [T, subBasicSub, subBasicInsert, subBasicInit, Prj, Nrj] using hcnt
    suffices hP0 : Prj.card = 0 by omega
    by_contra hPne
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hPne)
    have hyP : y ∈ P := (Finset.mem_filter.mp hy).1
    have hhash_val := congrArg (fun f : ℤ →₀ ℤ => f (y.1.val : ℤ)) hhash
    have hN_eval : (∑ x ∈ Nrj, idealHash (x.1.val : ℤ)) (y.1.val : ℤ) = 0 := by
      rw [finsupp_sum_apply]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxN : x ∈ N := (Finset.mem_filter.mp hx).1
      have hne_key : (x.1.val : ℤ) ≠ (y.1.val : ℤ) := by
        intro hEq
        have hkEq : x.1 = y.1 := ZMod.val_injective p (Int.ofNat.inj hEq)
        have hxy : x = y := huniq.eq_of_fst_eq (Finset.mem_union_right _ hxN)
          (Finset.mem_union_left _ hyP) hkEq
        exact Finset.disjoint_left.mp hdisj hyP (hxy ▸ hxN)
      simp only [idealHash, Finsupp.single_apply, hne_key, ↓reduceIte]
    have hP_eval : (∑ x ∈ Prj, idealHash (x.1.val : ℤ)) (y.1.val : ℤ) = 1 := by
      rw [finsupp_sum_apply, Finset.sum_eq_single y]
      · simp [idealHash]
      · intro x hx hxy
        have hxP : x ∈ P := (Finset.mem_filter.mp hx).1
        have hne_key : (x.1.val : ℤ) ≠ (y.1.val : ℤ) := by
          intro hEq
          have hkEq : x.1 = y.1 := ZMod.val_injective p (Int.ofNat.inj hEq)
          exact hxy (huniq.eq_of_fst_eq (Finset.mem_union_left _ hxP)
            (Finset.mem_union_left _ hyP) hkEq)
        simp only [idealHash, Finsupp.single_apply, hne_key, ↓reduceIte]
      · intro hny; exact absurd hy hny
    have hLHS : (-T.hashSum r j) (y.1.val : ℤ) = -1 := by
      simp only [T, subBasicSub, subBasicInsert, subBasicInit, zero_add, Finsupp.neg_apply,
        Finsupp.sub_apply]
      rw [hP_eval, hN_eval]
      norm_num
    rw [hLHS] at hhash_val
    simp only [idealHash, Finsupp.single_apply] at hhash_val
    split_ifs at hhash_val
  refine Prod.ext ?_ ?_
  · ext x
    simp only [subBasicListEntries, mem_image, mem_filter, mem_univ, true_and, Prod.exists,
      mem_inter, mem_uniqueInBasic_iff]
    constructor
    · rintro ⟨r, j, ⟨hcnt, hhash⟩, hkv⟩
      obtain ⟨hP1, hN0⟩ := hno_false_pos r j hcnt hhash
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hP1
      have hNempty : N.filter (fun z => h r z.1 = j) = ∅ := Finset.card_eq_zero.mp hN0
      have hy_mem : y ∈ P ∧ h r y.1 = j := Finset.mem_filter.mp (hy ▸ Finset.mem_singleton_self y)
      have hx_eq : x = y := by
        simp only [T, subBasicSub, subBasicInsert, subBasicInit, zero_add, hy, hNempty,
          Finset.sum_singleton, Finset.sum_empty, sub_zero, Int.cast_natCast,
          ZMod.natCast_zmod_val] at hkv
        exact hkv.symm
      subst hx_eq
      refine ⟨hy_mem.1, Finset.mem_union_left _ hy_mem.1, r, fun z hz hhz => ?_⟩
      rcases Finset.mem_union.mp hz with hzP | hzN
      · have : z ∈ P.filter (fun w => h r w.1 = j) :=
          Finset.mem_filter.mpr ⟨hzP, hhz.trans hy_mem.2⟩
        rw [hy] at this
        exact Finset.mem_singleton.mp this
      · have : z ∈ N.filter (fun w => h r w.1 = j) :=
          Finset.mem_filter.mpr ⟨hzN, hhz.trans hy_mem.2⟩
        rw [hNempty] at this
        exact absurd this (Finset.notMem_empty z)
    · rintro ⟨hxP, _, r, huniq_r⟩
      have hP_filt : P.filter (fun z => h r z.1 = h r x.1) = {x} := by
        ext z; simp only [mem_filter, mem_singleton]
        exact ⟨fun ⟨hzP, hhz⟩ => huniq_r z (Finset.mem_union_left _ hzP) hhz,
          fun hzx => hzx.symm ▸ ⟨hxP, rfl⟩⟩
      have hN_filt : N.filter (fun z => h r z.1 = h r x.1) = ∅ := by
        ext z; simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro hzN hhz
        have hzx := huniq_r z (Finset.mem_union_right _ hzN) hhz
        exact Finset.disjoint_left.mp hdisj hxP (hzx ▸ hzN)
      refine ⟨r, h r x.1, ⟨?_, ?_⟩, ?_⟩
      · simp [T, subBasicSub, subBasicInsert, subBasicInit, hP_filt, hN_filt]
      · simp [T, subBasicSub, subBasicInsert, subBasicInit, hP_filt, hN_filt]
      · simp [T, subBasicSub, subBasicInsert, subBasicInit, hP_filt, hN_filt]
  · ext x
    simp only [subBasicListEntries, mem_image, mem_filter, mem_univ, true_and, Prod.exists,
      mem_inter, mem_uniqueInBasic_iff]
    constructor
    · rintro ⟨r, j, ⟨hcnt, hhash⟩, hkv⟩
      obtain ⟨hP0, hN1⟩ := hno_false_neg r j hcnt hhash
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hN1
      have hPempty : P.filter (fun z => h r z.1 = j) = ∅ := Finset.card_eq_zero.mp hP0
      have hy_mem : y ∈ N ∧ h r y.1 = j := Finset.mem_filter.mp (hy ▸ Finset.mem_singleton_self y)
      have hx_eq : x = y := by
        simp only [T, subBasicSub, subBasicInsert, subBasicInit, zero_add, hy, hPempty,
          Finset.sum_singleton, Finset.sum_empty, zero_sub, neg_neg, Int.cast_natCast,
          ZMod.natCast_zmod_val] at hkv
        exact hkv.symm
      subst hx_eq
      refine ⟨hy_mem.1, Finset.mem_union_right _ hy_mem.1, r, fun z hz hhz => ?_⟩
      rcases Finset.mem_union.mp hz with hzP | hzN
      · have : z ∈ P.filter (fun w => h r w.1 = j) :=
          Finset.mem_filter.mpr ⟨hzP, hhz.trans hy_mem.2⟩
        rw [hPempty] at this
        exact absurd this (Finset.notMem_empty z)
      · have : z ∈ N.filter (fun w => h r w.1 = j) :=
          Finset.mem_filter.mpr ⟨hzN, hhz.trans hy_mem.2⟩
        rw [hy] at this
        exact Finset.mem_singleton.mp this
    · rintro ⟨hxN, _, r, huniq_r⟩
      have hN_filt : N.filter (fun z => h r z.1 = h r x.1) = {x} := by
        ext z; simp only [mem_filter, mem_singleton]
        exact ⟨fun ⟨hzN, hhz⟩ => huniq_r z (Finset.mem_union_right _ hzN) hhz,
          fun hzx => hzx.symm ▸ ⟨hxN, rfl⟩⟩
      have hP_filt : P.filter (fun z => h r z.1 = h r x.1) = ∅ := by
        ext z; simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro hzP hhz
        have hzx := huniq_r z (Finset.mem_union_left _ hzP) hhz
        exact Finset.disjoint_left.mp hdisj hzP (hzx.symm ▸ hxN)
      refine ⟨r, h r x.1, ⟨?_, ?_⟩, ?_⟩
      · simp [T, subBasicSub, subBasicInsert, subBasicInit, hP_filt, hN_filt]
      · simp [T, subBasicSub, subBasicInsert, subBasicInit, hP_filt, hN_filt]
      · simp [T, subBasicSub, subBasicInsert, subBasicInit, hP_filt, hN_filt]

/-- Loop invariant for the ideal-hash run of `subStackedListEntriesAux`. -/
private lemma subStackedListEntriesAux_idealHash_invariant {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [DecidableEq V] {cfg : StackedConfig}
    {S S' : Finset (ZMod p × V)} (huniq : UniqueKeys (S ∪ S'))
    (h : StackedHash (ZMod p) cfg) (m : ℕ) (hm : m ≤ cfg.numLevels) :
    let T := subStackedSub (subStackedInsert subStackedInit S h idealHash)
      (subStackedInsert subStackedInit S' h idealHash)
    let res := subStackedListEntriesAux T h idealHash m hm
    res.1 ⊆ S \ S' ∧ res.2 ⊆ S' \ S ∧
      ((S \ S') \ res.1) ∪ ((S' \ S) \ res.2) = remSet cfg h (symmDiff S S') m hm := by
  classical
  induction m with
  | zero =>
    simp [subStackedListEntriesAux, remSet_zero, Finset.symmDiff_def]
  | succ m ih =>
    obtain ⟨hpos_sub, hneg_sub, hunion_eq⟩ := ih (Nat.le_of_succ_le hm)
    set T := subStackedSub (subStackedInsert subStackedInit S h idealHash)
      (subStackedInsert subStackedInit S' h idealHash)
    set prev := subStackedListEntriesAux T h idealHash m (Nat.le_of_succ_le hm)
    set t : Fin cfg.numLevels := ⟨m, hm⟩
    set P_m := (S \ S') \ prev.1
    set N_m := (S' \ S) \ prev.2
    have hdisj : Disjoint P_m N_m := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [P_m, N_m, mem_sdiff] at hx1 hx2; exact hx1.1.2 hx2.1.1
    have huniq_PN : UniqueKeys (P_m ∪ N_m) := by
      refine huniq.subset ?_
      intro x hx
      simp only [P_m, N_m, mem_union, mem_sdiff] at hx ⊢
      tauto
    have hT' : subBasicDelete (T.tables t) prev.1 prev.2 (h t) idealHash =
        subBasicSub (subBasicInsert subBasicInit P_m (h t) idealHash)
          (subBasicInsert subBasicInit N_m (h t) idealHash) :=
      subBasicDelete_sub_eq hpos_sub hneg_sub (h t) idealHash
    have hdelta : subBasicListEntries (subBasicDelete (T.tables t) prev.1 prev.2 (h t) idealHash)
        idealHash = (P_m ∩ uniqueInBasic (h t) (P_m ∪ N_m),
          N_m ∩ uniqueInBasic (h t) (P_m ∪ N_m)) := by
      rw [hT']
      exact subBasicListEntries_idealHash_eq hdisj huniq_PN (h t)
    dsimp only [subStackedListEntriesAux]
    rw [hdelta]
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.union_subset hpos_sub
        (Finset.inter_subset_left.trans Finset.sdiff_subset)
    · exact Finset.union_subset hneg_sub
        (Finset.inter_subset_left.trans Finset.sdiff_subset)
    · rw [remSet_succ, ← hunion_eq]
      ext x
      simp only [mem_collidingInBasic_iff, P_m, N_m, mem_union, mem_sdiff, mem_inter]
      tauto

/-- Remaining positive and negative elements in cell `(t, r, j)` along the ideal-hash peeling
trajectory (`\vec{k}_{i,c}` in `main.tex:627-631`). -/
private noncomputable def idealCellSets {p : ℕ} {V : Type*} [DecidableEq V] {cfg : StackedConfig}
    (S S' : Finset (ZMod p × V)) (h : StackedHash (ZMod p) cfg)
    (t : Fin cfg.numLevels) (r : Fin (cfg.rows t)) (j : Fin (cfg.cols t)) :
    Finset (ZMod p × V) × Finset (ZMod p × V) :=
  let R_t := remSet cfg h (symmDiff S S') t.1 (Nat.le_of_lt t.2)
  (((S \ S') ∩ R_t).filter fun x => h t r x.1 = j,
   ((S' \ S) ∩ R_t).filter fun x => h t r x.1 = j)

/-- The false-positive event `E_{t, r, j}` (`main.tex:627-631`): cell `(t, r, j)` contains at
least `2` remaining elements along the ideal trajectory, has count `±1`, and triggers a false
collision under `expHash q a`. -/
private def subCellBad {p q : ℕ} {V : Type*} [DecidableEq V] {cfg : StackedConfig}
    (S S' : Finset (ZMod p × V)) (h : StackedHash (ZMod p) cfg) (a : (ZMod q)ˣ)
    (t : Fin cfg.numLevels) (r : Fin (cfg.rows t)) (j : Fin (cfg.cols t)) : Prop :=
  let PN := idealCellSets S S' h t r j
  let P := PN.1
  let N := PN.2
  2 ≤ P.card + N.card ∧
    (((P.card : ℤ) - (N.card : ℤ) = 1 ∧
        expHash q a ((∑ x ∈ P, (x.1.val : ℤ)) - ∑ x ∈ N, (x.1.val : ℤ)) =
          (∑ x ∈ P, expHash q a (x.1.val : ℤ)) - ∑ x ∈ N, expHash q a (x.1.val : ℤ)) ∨
     ((P.card : ℤ) - (N.card : ℤ) = -1 ∧
        expHash q a ((∑ x ∈ N, (x.1.val : ℤ)) - ∑ x ∈ P, (x.1.val : ℤ)) =
          (∑ x ∈ N, expHash q a (x.1.val : ℤ)) - ∑ x ∈ P, expHash q a (x.1.val : ℤ)))

/-- **Coupling lemma (`main.tex:622-626`)**: if `a` avoids `subCellBad` at every cell `(t, r, j)`,
then `subStackedListEntriesAux` with `expHash q a` produces the exact same `(S_+, S_-)` pairs as
with `idealHash`. -/
private lemma subStackedListEntriesAux_expHash_eq_idealHash {p q : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [DecidableEq V] {cfg : StackedConfig}
    {S S' : Finset (ZMod p × V)} (huniq : UniqueKeys (S ∪ S'))
    (h : StackedHash (ZMod p) cfg) (a : (ZMod q)ˣ)
    (hgood : ∀ (t : Fin cfg.numLevels) (r : Fin (cfg.rows t)) (j : Fin (cfg.cols t)),
      ¬ subCellBad S S' h a t r j) (m : ℕ) (hm : m ≤ cfg.numLevels) :
    subStackedListEntriesAux
      (subStackedSub (subStackedInsert subStackedInit S h (expHash q a))
        (subStackedInsert subStackedInit S' h (expHash q a))) h (expHash q a) m hm =
    subStackedListEntriesAux
      (subStackedSub (subStackedInsert subStackedInit S h idealHash)
        (subStackedInsert subStackedInit S' h idealHash)) h idealHash m hm := by
  classical
  induction m with
  | zero => rfl
  | succ m ih =>
    have hprev := ih (Nat.le_of_succ_le hm)
    obtain ⟨hpos_sub, hneg_sub, hunion_eq⟩ :=
      subStackedListEntriesAux_idealHash_invariant huniq h m (Nat.le_of_succ_le hm)
    set prev := subStackedListEntriesAux
      (subStackedSub (subStackedInsert subStackedInit S h idealHash)
        (subStackedInsert subStackedInit S' h idealHash)) h idealHash m (Nat.le_of_succ_le hm)
    set t : Fin cfg.numLevels := ⟨m, hm⟩
    set P_m := (S \ S') \ prev.1
    set N_m := (S' \ S) \ prev.2
    have hP_eq : P_m = (S \ S') ∩ remSet cfg h (symmDiff S S') m (Nat.le_of_succ_le hm) := by
      rw [← hunion_eq]
      ext x
      simp only [P_m, N_m, mem_inter, mem_union, mem_sdiff]
      tauto
    have hN_eq : N_m = (S' \ S) ∩ remSet cfg h (symmDiff S S') m (Nat.le_of_succ_le hm) := by
      rw [← hunion_eq]
      ext x
      simp only [P_m, N_m, mem_inter, mem_union, mem_sdiff]
      tauto
    have hdisj : Disjoint P_m N_m := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [P_m, N_m, mem_sdiff] at hx1 hx2; exact hx1.1.2 hx2.1.1
    have huniq_PN : UniqueKeys (P_m ∪ N_m) := by
      refine huniq.subset ?_
      intro x hx
      simp only [P_m, N_m, mem_union, mem_sdiff] at hx ⊢
      tauto
    -- Rewrite the basic-delete states on both sides.
    dsimp only [subStackedListEntriesAux]
    rw [hprev]
    have hT_exp :
        subBasicDelete
          ((subStackedSub (subStackedInsert subStackedInit S h (expHash q a))
            (subStackedInsert subStackedInit S' h (expHash q a))).tables t)
          prev.1 prev.2 (h t) (expHash q a) =
        subBasicSub (subBasicInsert subBasicInit P_m (h t) (expHash q a))
          (subBasicInsert subBasicInit N_m (h t) (expHash q a)) :=
      subBasicDelete_sub_eq hpos_sub hneg_sub (h t) (expHash q a)
    have hT_id :
        subBasicDelete
          ((subStackedSub (subStackedInsert subStackedInit S h idealHash)
            (subStackedInsert subStackedInit S' h idealHash)).tables t)
          prev.1 prev.2 (h t) idealHash =
        subBasicSub (subBasicInsert subBasicInit P_m (h t) idealHash)
          (subBasicInsert subBasicInit N_m (h t) idealHash) :=
      subBasicDelete_sub_eq hpos_sub hneg_sub (h t) idealHash
    rw [hT_exp, hT_id, subBasicListEntries_idealHash_eq hdisj huniq_PN (h t)]
    suffices hstep :
        subBasicListEntries
          (subBasicSub (subBasicInsert subBasicInit P_m (h t) (expHash q a))
            (subBasicInsert subBasicInit N_m (h t) (expHash q a))) (expHash q a) =
        (P_m ∩ uniqueInBasic (h t) (P_m ∪ N_m), N_m ∩ uniqueInBasic (h t) (P_m ∪ N_m)) by
      rw [hstep]
    set T := subBasicSub (subBasicInsert subBasicInit P_m (h t) (expHash q a))
      (subBasicInsert subBasicInit N_m (h t) (expHash q a))
    refine Prod.ext ?_ ?_
    · ext x
      simp only [subBasicListEntries, mem_image, mem_filter, mem_univ, true_and, Prod.exists,
        mem_inter, mem_uniqueInBasic_iff]
      constructor
      · rintro ⟨r, j, ⟨hcnt, hhash⟩, hkv⟩
        set Prj := P_m.filter fun z => h t r z.1 = j
        set Nrj := N_m.filter fun z => h t r z.1 = j
        have hPN_eq : idealCellSets S S' h t r j = (Prj, Nrj) := by
          simp [idealCellSets, Prj, Nrj, t, hP_eq, hN_eq]
        have hcnt' : (Prj.card : ℤ) - (Nrj.card : ℤ) = 1 := by
          simpa [T, subBasicSub, subBasicInsert, subBasicInit, Prj, Nrj] using hcnt
        have hlt2 : Prj.card + Nrj.card < 2 := by
          by_contra hge2
          push Not at hge2
          refine hgood t r j ?_
          rw [subCellBad, hPN_eq]
          refine ⟨hge2, Or.inl ⟨hcnt', ?_⟩⟩
          simpa [T, subBasicSub, subBasicInsert, subBasicInit, Prj, Nrj] using hhash.symm
        have hP1 : Prj.card = 1 := by omega
        have hN0 : Nrj.card = 0 := by omega
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hP1
        have hNempty : Nrj = ∅ := Finset.card_eq_zero.mp hN0
        have hy_mem : y ∈ P_m ∧ h t r y.1 = j :=
          Finset.mem_filter.mp (hy ▸ Finset.mem_singleton_self y)
        have hx_eq : x = y := by
          simp only [T, subBasicSub, subBasicInsert, subBasicInit, zero_add] at hkv
          change ((((∑ z ∈ Prj, (z.1.val : ℤ)) - ∑ z ∈ Nrj, (z.1.val : ℤ) : ℤ) : ZMod p),
            (∑ z ∈ Prj, z.2) - ∑ z ∈ Nrj, z.2) = x at hkv
          simp only [hy, hNempty, Finset.sum_singleton, Finset.sum_empty, sub_zero,
            Int.cast_natCast, ZMod.natCast_zmod_val] at hkv
          exact hkv.symm
        subst hx_eq
        refine ⟨hy_mem.1, Finset.mem_union_left _ hy_mem.1, r, fun z hz hhz => ?_⟩
        rcases Finset.mem_union.mp hz with hzP | hzN
        · have : z ∈ Prj := Finset.mem_filter.mpr ⟨hzP, hhz.trans hy_mem.2⟩
          rw [hy] at this; exact Finset.mem_singleton.mp this
        · have : z ∈ Nrj := Finset.mem_filter.mpr ⟨hzN, hhz.trans hy_mem.2⟩
          rw [hNempty] at this; exact absurd this (Finset.notMem_empty z)
      · rintro ⟨hxP, _, r, huniq_r⟩
        have hP_filt : P_m.filter (fun z => h t r z.1 = h t r x.1) = {x} := by
          ext z; simp only [mem_filter, mem_singleton]
          exact ⟨fun ⟨hzP, hhz⟩ => huniq_r z (Finset.mem_union_left _ hzP) hhz,
            fun hzx => hzx.symm ▸ ⟨hxP, rfl⟩⟩
        have hN_filt : N_m.filter (fun z => h t r z.1 = h t r x.1) = ∅ := by
          ext z; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hzN hhz
          exact Finset.disjoint_left.mp hdisj hxP
            (huniq_r z (Finset.mem_union_right _ hzN) hhz ▸ hzN)
        refine ⟨r, h t r x.1, ⟨?_, ?_⟩, ?_⟩
        · simp [T, subBasicSub, subBasicInsert, subBasicInit, hP_filt, hN_filt]
        · simp [T, subBasicSub, subBasicInsert, subBasicInit, hP_filt, hN_filt]
        · simp [T, subBasicSub, subBasicInsert, subBasicInit, hP_filt, hN_filt]
    · ext x
      simp only [subBasicListEntries, mem_image, mem_filter, mem_univ, true_and, Prod.exists,
        mem_inter, mem_uniqueInBasic_iff]
      constructor
      · rintro ⟨r, j, ⟨hcnt, hhash⟩, hkv⟩
        set Prj := P_m.filter fun z => h t r z.1 = j
        set Nrj := N_m.filter fun z => h t r z.1 = j
        have hPN_eq : idealCellSets S S' h t r j = (Prj, Nrj) := by
          simp [idealCellSets, Prj, Nrj, t, hP_eq, hN_eq]
        have hcnt' : (Prj.card : ℤ) - (Nrj.card : ℤ) = -1 := by
          simpa [T, subBasicSub, subBasicInsert, subBasicInit, Prj, Nrj] using hcnt
        have hlt2 : Prj.card + Nrj.card < 2 := by
          by_contra hge2
          push Not at hge2
          refine hgood t r j ?_
          rw [subCellBad, hPN_eq]
          refine ⟨hge2, Or.inr ⟨hcnt', ?_⟩⟩
          have hhash' := hhash.symm
          simp only [T, subBasicSub, subBasicInsert, subBasicInit, zero_add, neg_sub] at hhash'
          exact hhash'
        have hP0 : Prj.card = 0 := by omega
        have hN1 : Nrj.card = 1 := by omega
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hN1
        have hPempty : Prj = ∅ := Finset.card_eq_zero.mp hP0
        have hy_mem : y ∈ N_m ∧ h t r y.1 = j :=
          Finset.mem_filter.mp (hy ▸ Finset.mem_singleton_self y)
        have hx_eq : x = y := by
          simp only [T, subBasicSub, subBasicInsert, subBasicInit, zero_add, neg_sub] at hkv
          change ((((∑ z ∈ Nrj, (z.1.val : ℤ)) - ∑ z ∈ Prj, (z.1.val : ℤ) : ℤ) : ZMod p),
            (∑ z ∈ Nrj, z.2) - ∑ z ∈ Prj, z.2) = x at hkv
          simp only [hy, hPempty, Finset.sum_singleton, Finset.sum_empty, sub_zero,
            Int.cast_natCast, ZMod.natCast_zmod_val] at hkv
          exact hkv.symm
        subst hx_eq
        refine ⟨hy_mem.1, Finset.mem_union_right _ hy_mem.1, r, fun z hz hhz => ?_⟩
        rcases Finset.mem_union.mp hz with hzP | hzN
        · have : z ∈ Prj := Finset.mem_filter.mpr ⟨hzP, hhz.trans hy_mem.2⟩
          rw [hPempty] at this; exact absurd this (Finset.notMem_empty z)
        · have : z ∈ Nrj := Finset.mem_filter.mpr ⟨hzN, hhz.trans hy_mem.2⟩
          rw [hy] at this; exact Finset.mem_singleton.mp this
      · rintro ⟨hxN, _, r, huniq_r⟩
        have hN_filt : N_m.filter (fun z => h t r z.1 = h t r x.1) = {x} := by
          ext z; simp only [mem_filter, mem_singleton]
          exact ⟨fun ⟨hzN, hhz⟩ => huniq_r z (Finset.mem_union_right _ hzN) hhz,
            fun hzx => hzx.symm ▸ ⟨hxN, rfl⟩⟩
        have hP_filt : P_m.filter (fun z => h t r z.1 = h t r x.1) = ∅ := by
          ext z; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hzP hhz
          exact Finset.disjoint_left.mp hdisj hzP
            (huniq_r z (Finset.mem_union_left _ hzP) hhz ▸ hxN)
        refine ⟨r, h t r x.1, ⟨?_, ?_⟩, ?_⟩
        · simp [T, subBasicSub, subBasicInsert, subBasicInit, hP_filt, hN_filt]
        · simp [T, subBasicSub, subBasicInsert, subBasicInit, hP_filt, hN_filt]
        · simp [T, subBasicSub, subBasicInsert, subBasicInit, hP_filt, hN_filt]

-- Per-cell false-positive probability bound via repaired Lemma 4 (`prob_expHash_sum_eq_le`).
private lemma dens_subCellBad_le {p q n : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p < q)
    {V : Type*} [DecidableEq V] {cfg : StackedConfig}
    {S S' : Finset (ZMod p × V)} (huniq : UniqueKeys (S ∪ S'))
    (hcard : (symmDiff S S').card ≤ n) (h : StackedHash (ZMod p) cfg)
    (t : Fin cfg.numLevels) (r : Fin (cfg.rows t)) (j : Fin (cfg.cols t))
    [DecidablePred fun a : (ZMod q)ˣ => subCellBad S S' h a t r j] :
    (Finset.dens {a : (ZMod q)ˣ | subCellBad S S' h a t r j} : ℝ) ≤
      (2 * (n : ℝ) * (p : ℝ) + 1) / (q : ℝ) := by
  set PN := idealCellSets S S' h t r j
  set P := PN.1
  set N := PN.2
  have hdisj : Disjoint P N := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [P, N, PN, idealCellSets, mem_filter, mem_inter, mem_sdiff] at hx1 hx2
    exact hx1.1.1.2 hx2.1.1.1
  -- Case 1: `P.card + N.card < 2` or `(P.card : ℤ) - (N.card : ℤ) ∉ {1, -1}` ⇒ empty event.
  by_cases hcond : 2 ≤ P.card + N.card ∧
      ((P.card : ℤ) - (N.card : ℤ) = 1 ∨ (P.card : ℤ) - (N.card : ℤ) = -1)
  · obtain ⟨hge2, hdiff⟩ := hcond
    let U := P ∪ N
    have hU_card : U.card = P.card + N.card := Finset.card_union_of_disjoint hdisj
    have hU_sub : U ⊆ symmDiff S S' := by
      intro x hx
      simp only [U, P, N, PN, idealCellSets, mem_union, mem_filter, mem_inter, Finset.symmDiff_def]
        at hx ⊢
      tauto
    have hU_le_n : U.card ≤ n := (Finset.card_le_card hU_sub).trans hcard
    have huniq_U : UniqueKeys U := by
      refine huniq.subset ?_
      intro x hx
      have := hU_sub hx
      simp only [Finset.symmDiff_def, mem_union, mem_sdiff] at this ⊢
      tauto
    let e : Fin U.card ≃ U := U.equivFin.symm
    let k : Fin U.card → ZMod p := fun i => (e i).1.1
    have hk_inj : Function.Injective k := fun i₁ i₂ hEq =>
      e.injective (Subtype.ext (huniq_U.eq_of_fst_eq (e i₁).2 (e i₂).2 hEq))
    -- Pick sign `+1` on `P`, `-1` on `N` if `count = 1`, else flipped if `count = -1`.
    let signPos : Bool := decide ((P.card : ℤ) - (N.card : ℤ) = 1)
    let σ : Fin U.card → ℤ := fun i =>
      if signPos then (if (e i).1 ∈ P then 1 else -1)
      else (if (e i).1 ∈ N then 1 else -1)
    have hσ : ∀ i, σ i = 1 ∨ σ i = -1 := by
      intro i; dsimp only [σ]; split_ifs <;> simp
    have hsum_int :
        ∑ i : Fin U.card, σ i * ((k i).val : ℤ) =
          if signPos then (∑ x ∈ P, (x.1.val : ℤ)) - ∑ x ∈ N, (x.1.val : ℤ)
          else (∑ x ∈ N, (x.1.val : ℤ)) - ∑ x ∈ P, (x.1.val : ℤ) := by
      let f : ZMod p × V → ℤ := fun x =>
        (if signPos then (if x ∈ P then (1 : ℤ) else -1)
          else (if x ∈ N then (1 : ℤ) else -1)) * (x.1.val : ℤ)
      have hre : ∑ i : Fin U.card, σ i * ((k i).val : ℤ) = ∑ x ∈ U, f x :=
        (Equiv.sum_comp e (fun x : U => f x.1)).trans (Finset.sum_coe_sort U f)
      rw [hre, Finset.sum_union hdisj]
      dsimp only [f]
      by_cases hsp : signPos = true
      · simp only [hsp, ↓reduceIte]
        have hP : ∑ x ∈ P, (if x ∈ P then (1 : ℤ) else -1) * (x.1.val : ℤ) =
            ∑ x ∈ P, (x.1.val : ℤ) := Finset.sum_congr rfl fun x hx => by simp [hx]
        have hN : ∑ x ∈ N, (if x ∈ P then (1 : ℤ) else -1) * (x.1.val : ℤ) =
            -∑ x ∈ N, (x.1.val : ℤ) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          simp [Finset.disjoint_right.mp hdisj hx]
        rw [hP, hN, sub_eq_add_neg]
      · have hspf : signPos = false := Bool.eq_false_iff.mpr hsp
        simp only [hspf, Bool.false_eq_true, ↓reduceIte]
        have hP : ∑ x ∈ P, (if x ∈ N then (1 : ℤ) else -1) * (x.1.val : ℤ) =
            -∑ x ∈ P, (x.1.val : ℤ) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          simp [Finset.disjoint_left.mp hdisj hx]
        have hN : ∑ x ∈ N, (if x ∈ N then (1 : ℤ) else -1) * (x.1.val : ℤ) =
            ∑ x ∈ N, (x.1.val : ℤ) := Finset.sum_congr rfl fun x hx => by simp [hx]
        rw [hP, hN]; abel
    have hsum_hash (a : (ZMod q)ˣ) :
        ∑ i : Fin U.card, (σ i : ZMod q) * expHash q a ((k i).val : ℤ) =
          if signPos then
            (∑ x ∈ P, expHash q a (x.1.val : ℤ)) - ∑ x ∈ N, expHash q a (x.1.val : ℤ)
          else
            (∑ x ∈ N, expHash q a (x.1.val : ℤ)) - ∑ x ∈ P, expHash q a (x.1.val : ℤ) := by
      let g : ZMod p × V → ZMod q := fun x =>
        ((if signPos then (if x ∈ P then (1 : ℤ) else -1)
          else (if x ∈ N then (1 : ℤ) else -1)) : ZMod q) * expHash q a (x.1.val : ℤ)
      have hre : ∑ i : Fin U.card, (σ i : ZMod q) * expHash q a ((k i).val : ℤ) = ∑ x ∈ U, g x := by
        have hstep : ∑ i : Fin U.card, (σ i : ZMod q) * expHash q a ((k i).val : ℤ) =
            ∑ i : Fin U.card, g (e i).1 :=
          Finset.sum_congr rfl fun i _ => by simp [g, σ, k]
        exact hstep.trans ((Equiv.sum_comp e (fun x : U => g x.1)).trans (Finset.sum_coe_sort U g))
      rw [hre, Finset.sum_union hdisj]
      dsimp only [g]
      by_cases hsp : signPos = true
      · simp only [hsp, ↓reduceIte]
        have hP : ∑ x ∈ P, ((if x ∈ P then (1 : ℤ) else -1) : ZMod q) * expHash q a (x.1.val : ℤ) =
            ∑ x ∈ P, expHash q a (x.1.val : ℤ) := Finset.sum_congr rfl fun x hx => by simp [hx]
        have hN : ∑ x ∈ N, ((if x ∈ P then (1 : ℤ) else -1) : ZMod q) * expHash q a (x.1.val : ℤ) =
            -∑ x ∈ N, expHash q a (x.1.val : ℤ) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          simp [Finset.disjoint_right.mp hdisj hx]
        rw [hP, hN, sub_eq_add_neg]
      · have hspf : signPos = false := Bool.eq_false_iff.mpr hsp
        simp only [hspf, Bool.false_eq_true, ↓reduceIte]
        have hP : ∑ x ∈ P, ((if x ∈ N then (1 : ℤ) else -1) : ZMod q) * expHash q a (x.1.val : ℤ) =
            -∑ x ∈ P, expHash q a (x.1.val : ℤ) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          simp [Finset.disjoint_left.mp hdisj hx]
        have hN : ∑ x ∈ N, ((if x ∈ N then (1 : ℤ) else -1) : ZMod q) * expHash q a (x.1.val : ℤ) =
            ∑ x ∈ N, expHash q a (x.1.val : ℤ) := Finset.sum_congr rfl fun x hx => by simp [hx]
        rw [hP, hN]; abel
    have hsub :
        (Finset.univ.filter fun a : (ZMod q)ˣ => subCellBad S S' h a t r j) ⊆
        (Finset.univ.filter fun a : (ZMod q)ˣ =>
          expHash q a (∑ i : Fin U.card, σ i * ((k i).val : ℤ)) =
            ∑ i : Fin U.card, (σ i : ZMod q) * expHash q a ((k i).val : ℤ)) := by
      intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      rw [hsum_int, hsum_hash a]
      rcases ha.2 with ⟨hc1, heq⟩ | ⟨hcm1, heq⟩
      · change (P.card : ℤ) - (N.card : ℤ) = 1 at hc1
        have hsp : signPos = true := by simp [signPos, hc1]
        simpa [hsp] using heq
      · change (P.card : ℤ) - (N.card : ℤ) = -1 at hcm1
        have hsp : signPos = false := by
          simp only [signPos, decide_eq_false_iff_not]; omega
        simpa [hsp] using heq
    have hdens_le :
        (Finset.dens {a : (ZMod q)ˣ | subCellBad S S' h a t r j} : ℝ) ≤
        (Finset.dens {a : (ZMod q)ˣ |
          expHash q a (∑ i : Fin U.card, σ i * ((k i).val : ℤ)) =
            ∑ i : Fin U.card, (σ i : ZMod q) * expHash q a ((k i).val : ℤ)} : ℝ) := by
      exact_mod_cast Finset.dens_le_dens hsub
    have hlem4 := prob_expHash_sum_eq_le hpq hk_inj hσ (Or.inl (by omega))
    refine hdens_le.trans (hlem4.trans ?_)
    have hU_r : (U.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hU_le_n
    gcongr
  · have hempty : (Finset.univ.filter fun a : (ZMod q)ˣ => subCellBad S S' h a t r j) = ∅ := by
      ext a
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro hbad
      exact hcond ⟨hbad.1, hbad.2.imp And.left And.left⟩
    rw [hempty, Finset.dens_empty, NNRat.cast_zero]
    positivity

/-- **Theorem 5 (`main.tex:590-643`)**:
For primes `p, q` with `q ≥ 2 * subPrimeConst * n^3 * log₂(1/δ) * log₂(log₂(1/δ)) * p / δ`,
threshold `n ≥ 2`, `0 < δ ≤ 1/4`, independent `⌈log₂(log₂(n)/δ)⌉`-wise independent row hash
families `H`, and uniformly random `a ∈ (ZMod q)ˣ` defining `g_a(x) = a ^ x mod q`, for any pair
of key-value sets `S, S'` with `UniqueKeys (S ∪ S')` and `|S △ S'| ≤ n`, the modified Stacked IBLT
recovers `S △ S'` from `Insert'(S) - Insert'(S')` with probability at least `1 - 2 * δ`. -/
theorem subStackedIBLT_main {V : Type*} [AddCommGroup V] [DecidableEq V]
    {n p q : ℕ} {δ : ℝ} [Fact p.Prime] [Fact q.Prime]
    (hn : 2 ≤ n) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hq : 2 * (subPrimeConst : ℝ) * (n : ℝ) ^ 3 * Real.logb 2 (1 / δ) *
        Real.logb 2 (Real.logb 2 (1 / δ)) * (p : ℝ) / δ ≤ (q : ℝ))
    {Seed : ∀ t : Fin (stackedConfig n δ).numLevels, Fin ((stackedConfig n δ).rows t) → Type*}
    [∀ t r, Fintype (Seed t r)] [∀ t r, Nonempty (Seed t r)]
    (H : ∀ t : Fin (stackedConfig n δ).numLevels, ∀ r : Fin ((stackedConfig n δ).rows t),
      Seed t r → ZMod p → Fin ((stackedConfig n δ).cols t))
    (hH : ∀ t r, IsKWiseIndependentHash (stackedIndependence n δ) (H t r))
    {S S' : Finset (ZMod p × V)} (huniq : UniqueKeys (S ∪ S'))
    (hcard : (symmDiff S S').card ≤ n) :
    let cfg := stackedConfig n δ
    1 - 2 * δ ≤ ((uniformOfFintype (StackedSeed cfg Seed × (ZMod q)ˣ)).toOuterMeasure
      {ωa | let h := evalStackedHash H ωa.1
            let g := expHash q ωa.2
            subStackedListEntries
              (subStackedSub (subStackedInsert subStackedInit S h g)
                (subStackedInsert subStackedInit S' h g)) h g = symmDiff S S'}).toReal := by
  classical
  intro cfg
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hinv_ge4 : (4 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hx2 : 2 ≤ Real.logb 2 (1 / δ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    linarith [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
  have hlglg1 : 1 ≤ Real.logb 2 (Real.logb 2 (1 / δ)) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_one]; exact hx2
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hspc_ge1 : (1 : ℝ) ≤ (stackedSpaceConst : ℝ) := by
    exact_mod_cast one_le_stackedSpaceConst
  have hq_gt_p : p < q := by
    have hlt : (p : ℝ) < (q : ℝ) := by
      have h1 : (2 : ℝ) * (p : ℝ) ≤
          2 * (subPrimeConst : ℝ) * (n : ℝ) ^ 3 * Real.logb 2 (1 / δ) *
            Real.logb 2 (Real.logb 2 (1 / δ)) * (p : ℝ) / δ := by
        rw [le_div_iff₀ hδ0]
        have hsubc : (subPrimeConst : ℝ) = 2 * (stackedSpaceConst : ℝ) := by
          simp [subPrimeConst]
        rw [hsubc]
        have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by linarith)
        have hxy : (1 : ℝ) ≤ Real.logb 2 (1 / δ) * Real.logb 2 (Real.logb 2 (1 / δ)) := by
          nlinarith
        have hprod_ge : (1 : ℝ) ≤ (stackedSpaceConst : ℝ) * (n : ℝ) ^ 3 *
            (Real.logb 2 (1 / δ) * Real.logb 2 (Real.logb 2 (1 / δ))) := by
          calc (1 : ℝ) = 1 * 1 * 1 := by ring
            _ ≤ (stackedSpaceConst : ℝ) * (n : ℝ) ^ 3 *
                (Real.logb 2 (1 / δ) * Real.logb 2 (Real.logb 2 (1 / δ))) := by gcongr
        nlinarith
      linarith
    exact_mod_cast hlt
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  -- Step 1: Total cells times per-cell collision bound `(2np + 1)/q` is at most `δ`.
  have hcells_bound : (cfg.totalCells : ℝ) * ((2 * (n : ℝ) * (p : ℝ) + 1) / (q : ℝ)) ≤ δ := by
    have hcells := stackedConfig_totalCells_le hn hδ0 hδ4
    set x := Real.logb 2 (1 / δ)
    set y := Real.logb 2 x
    have hxy : (1 : ℝ) ≤ x * y := by nlinarith
    have hsum_le : (n : ℝ) + x * y ≤ 2 * (n : ℝ) * (x * y) := by nlinarith
    have h2np : 2 * (n : ℝ) * (p : ℝ) + 1 ≤ 3 * (n : ℝ) * (p : ℝ) := by nlinarith
    have hnum_le : (cfg.totalCells : ℝ) * (2 * (n : ℝ) * (p : ℝ) + 1) ≤
        2 * (subPrimeConst : ℝ) * (n : ℝ) ^ 3 * x * y * (p : ℝ) := by
      have hsubc : (subPrimeConst : ℝ) = 2 * (stackedSpaceConst : ℝ) := by simp [subPrimeConst]
      rw [hsubc]
      calc (cfg.totalCells : ℝ) * (2 * (n : ℝ) * (p : ℝ) + 1)
          ≤ ((stackedSpaceConst : ℝ) * ((n : ℝ) + x * y)) * (3 * (n : ℝ) * (p : ℝ)) := by gcongr
        _ ≤ ((stackedSpaceConst : ℝ) * (2 * (n : ℝ) * (x * y))) * (3 * (n : ℝ) * (p : ℝ)) := by
            gcongr
        _ = 6 * (stackedSpaceConst : ℝ) * (n : ℝ) ^ 2 * x * y * (p : ℝ) := by ring
        _ ≤ 4 * (stackedSpaceConst : ℝ) * (n : ℝ) ^ 3 * x * y * (p : ℝ) := by
            have h6 : 6 * (n : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 3 := by nlinarith
            have hnn : 0 ≤ (stackedSpaceConst : ℝ) * x * y * (p : ℝ) := by positivity
            nlinarith
        _ = 2 * (2 * (stackedSpaceConst : ℝ)) * (n : ℝ) ^ 3 * x * y * (p : ℝ) := by ring
    rw [mul_div_assoc', div_le_iff₀ hq_pos]
    have hqδ : 2 * (subPrimeConst : ℝ) * (n : ℝ) ^ 3 * x * y * (p : ℝ) ≤ δ * (q : ℝ) := by
      have := (div_le_iff₀ hδ0).mp hq
      linarith
    linarith
  -- Step 2: Decompose failure into `E_peel` (`remSet ≠ ∅`) and `E_hash` (`∃ t r j, subCellBad`).
  let E_peel : Set (StackedSeed cfg Seed × (ZMod q)ˣ) :=
    {ωa | remSet cfg (evalStackedHash H ωa.1) (symmDiff S S') cfg.numLevels le_rfl ≠ ∅}
  let E_hash : Set (StackedSeed cfg Seed × (ZMod q)ˣ) :=
    {ωa | ∃ (t : Fin cfg.numLevels) (r : Fin (cfg.rows t)) (j : Fin (cfg.cols t)),
      subCellBad S S' (evalStackedHash H ωa.1) ωa.2 t r j}
  have hfail_sub :
      {ωa : StackedSeed cfg Seed × (ZMod q)ˣ |
        let h := evalStackedHash H ωa.1
        let g := expHash q ωa.2
        subStackedListEntries
          (subStackedSub (subStackedInsert subStackedInit S h g)
            (subStackedInsert subStackedInit S' h g)) h g ≠ symmDiff S S'} ⊆
      E_peel ∪ E_hash := by
    intro ⟨ω, a⟩ hne
    by_contra hnot
    simp only [Set.mem_union, E_peel, E_hash, Set.mem_ofPred_eq, not_or, not_not,
      not_exists] at hnot
    obtain ⟨hrem0, hgood⟩ := hnot
    set h := evalStackedHash H ω
    have haux_eq := subStackedListEntriesAux_expHash_eq_idealHash huniq h a hgood
      cfg.numLevels le_rfl
    obtain ⟨hpos_sub, hneg_sub, hunion_eq⟩ :=
      subStackedListEntriesAux_idealHash_invariant huniq h cfg.numLevels le_rfl
    rw [hrem0] at hunion_eq
    have heq_sd : subStackedListEntries
        (subStackedSub (subStackedInsert subStackedInit S h (expHash q a))
          (subStackedInsert subStackedInit S' h (expHash q a))) h (expHash q a) =
        symmDiff S S' := by
      unfold subStackedListEntries
      rw [haux_eq]
      set res := subStackedListEntriesAux
        (subStackedSub (subStackedInsert subStackedInit S h idealHash)
          (subStackedInsert subStackedInit S' h idealHash)) h idealHash cfg.numLevels le_rfl
      have h1 : (S \ S') \ res.1 = ∅ := (Finset.union_eq_empty.mp hunion_eq).1
      have h2 : (S' \ S) \ res.2 = ∅ := (Finset.union_eq_empty.mp hunion_eq).2
      have he1 : res.1 = S \ S' :=
        Finset.Subset.antisymm hpos_sub (Finset.sdiff_eq_empty_iff_subset.mp h1)
      have he2 : res.2 = S' \ S :=
        Finset.Subset.antisymm hneg_sub (Finset.sdiff_eq_empty_iff_subset.mp h2)
      dsimp only
      rw [he1, he2, Finset.symmDiff_def]
    exact hne heq_sd
  -- Step 3: Bound `Pr[E_peel] ≤ δ` using `remSet_empty_prob_ge`.
  have hpeel_le :
      ((uniformOfFintype (StackedSeed cfg Seed × (ZMod q)ˣ)).toOuterMeasure E_peel).toReal ≤ δ := by
    have huniq_sd : UniqueKeys (symmDiff S S') := huniq.subset fun x hx => by
      simp only [Finset.symmDiff_def, mem_union, mem_sdiff] at hx ⊢; tauto
    have hrem_ge := remSet_empty_prob_ge hn hδ0 hδ4 H hH huniq_sd hcard
    have hrem_fail :
        ((uniformOfFintype (StackedSeed cfg Seed)).toOuterMeasure
          {ω | remSet cfg (evalStackedHash H ω) (symmDiff S S') cfg.numLevels le_rfl ≠ ∅}).toReal ≤
        δ := by
      have hcomp := toOuterMeasure_toReal_add_compl (uniformOfFintype (StackedSeed cfg Seed))
        {ω | remSet cfg (evalStackedHash H ω) (symmDiff S S') cfg.numLevels le_rfl = ∅}
      have hset : ({ω : StackedSeed cfg Seed |
          remSet cfg (evalStackedHash H ω) (symmDiff S S') cfg.numLevels le_rfl = ∅})ᶜ =
          {ω | remSet cfg (evalStackedHash H ω) (symmDiff S S') cfg.numLevels le_rfl ≠ ∅} := rfl
      rw [hset] at hcomp
      linarith
    have hprod_eq :
        ((uniformOfFintype (StackedSeed cfg Seed × (ZMod q)ˣ)).toOuterMeasure E_peel).toReal =
        ((uniformOfFintype (StackedSeed cfg Seed)).toOuterMeasure
          {ω | remSet cfg (evalStackedHash H ω) (symmDiff S S')
            cfg.numLevels le_rfl ≠ ∅}).toReal := by
      have h1 :
          ((uniformOfFintype (StackedSeed cfg Seed × (ZMod q)ˣ)).toOuterMeasure E_peel).toReal =
          𝔼 ωa : StackedSeed cfg Seed × (ZMod q)ˣ, if ωa ∈ E_peel then (1 : ℝ) else 0 := by
        rw [toOuterMeasure_toReal_eq_sum_ite, Fintype.expect_eq_sum_div_card, div_eq_mul_inv,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun ωa _ => ?_
        simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_comm]
      have h2 :
          ((uniformOfFintype (StackedSeed cfg Seed)).toOuterMeasure
            {ω | remSet cfg (evalStackedHash H ω) (symmDiff S S')
              cfg.numLevels le_rfl ≠ ∅}).toReal =
          𝔼 ω : StackedSeed cfg Seed,
            if remSet cfg (evalStackedHash H ω) (symmDiff S S') cfg.numLevels le_rfl ≠ ∅
            then (1 : ℝ) else 0 := by
        rw [toOuterMeasure_toReal_eq_sum_ite, Fintype.expect_eq_sum_div_card, div_eq_mul_inv,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω _ => ?_
        simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          mul_comm, Set.mem_ofPred_eq]
      rw [h1, h2, Fintype.expect_prod_type]
      refine Finset.expect_congr rfl fun ω _ => ?_
      dsimp only [E_peel, Set.mem_ofPred_eq]
      exact Finset.expect_const (s := (Finset.univ : Finset (ZMod q)ˣ))
        Finset.univ_nonempty
        (if remSet cfg (evalStackedHash H ω) (symmDiff S S') cfg.numLevels le_rfl ≠ ∅
          then (1 : ℝ) else 0)
    rw [hprod_eq]
    exact hrem_fail
  -- Step 4: Bound `Pr[E_hash] ≤ δ` by conditioning on `ω` and union bounding over all cells.
  have hhash_le :
      ((uniformOfFintype (StackedSeed cfg Seed × (ZMod q)ˣ)).toOuterMeasure E_hash).toReal ≤ δ := by
    have hexp_eq :
        ((uniformOfFintype (StackedSeed cfg Seed × (ZMod q)ˣ)).toOuterMeasure E_hash).toReal =
        𝔼 ωa : StackedSeed cfg Seed × (ZMod q)ˣ, if ωa ∈ E_hash then (1 : ℝ) else 0 := by
      rw [toOuterMeasure_toReal_eq_sum_ite, Fintype.expect_eq_sum_div_card, div_eq_mul_inv,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun ωa _ => ?_
      simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_comm]
    rw [hexp_eq, Fintype.expect_prod_type]
    refine Finset.expect_le Finset.univ_nonempty fun ω _ => ?_
    set h := evalStackedHash H ω
    have hite_nn : ∀ P : Prop, ∀ [Decidable P], (0 : ℝ) ≤ if P then 1 else 0 := fun _ _ => by
      split_ifs <;> norm_num
    have hinner :
        (𝔼 a : (ZMod q)ˣ, if (ω, a) ∈ E_hash then (1 : ℝ) else 0) ≤
        ∑ t : Fin cfg.numLevels, ∑ r : Fin (cfg.rows t), ∑ j : Fin (cfg.cols t),
          (Finset.dens {a : (ZMod q)ˣ | subCellBad S S' h a t r j} : ℝ) := by
      have hind_le (a : (ZMod q)ˣ) :
          (if (ω, a) ∈ E_hash then (1 : ℝ) else 0) ≤
          ∑ t : Fin cfg.numLevels, ∑ r : Fin (cfg.rows t), ∑ j : Fin (cfg.cols t),
            if subCellBad S S' h a t r j then (1 : ℝ) else 0 := by
        split_ifs with hmem
        · obtain ⟨t₀, r₀, j₀, hbad⟩ := hmem
          have hbad' : subCellBad S S' h a t₀ r₀ j₀ := hbad
          have h1 : (1 : ℝ) ≤ ∑ j : Fin (cfg.cols t₀),
              if subCellBad S S' h a t₀ r₀ j then (1 : ℝ) else 0 := by
            calc (1 : ℝ) = if subCellBad S S' h a t₀ r₀ j₀ then (1 : ℝ) else 0 := by
                  simp [hbad']
              _ ≤ _ := Finset.single_le_sum
                  (f := fun j => if subCellBad S S' h a t₀ r₀ j then (1 : ℝ) else 0)
                  (fun _ _ => hite_nn _) (Finset.mem_univ j₀)
          have h2 : (1 : ℝ) ≤ ∑ r : Fin (cfg.rows t₀), ∑ j : Fin (cfg.cols t₀),
              if subCellBad S S' h a t₀ r j then (1 : ℝ) else 0 :=
            h1.trans (Finset.single_le_sum
              (f := fun r => ∑ j : Fin (cfg.cols t₀),
                if subCellBad S S' h a t₀ r j then (1 : ℝ) else 0)
              (fun _ _ => Finset.sum_nonneg fun _ _ => hite_nn _) (Finset.mem_univ r₀))
          exact h2.trans (Finset.single_le_sum
            (f := fun t => ∑ r : Fin (cfg.rows t), ∑ j : Fin (cfg.cols t),
              if subCellBad S S' h a t r j then (1 : ℝ) else 0)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hite_nn _)
            (Finset.mem_univ t₀))
        · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => hite_nn _
      calc (𝔼 a : (ZMod q)ˣ, if (ω, a) ∈ E_hash then (1 : ℝ) else 0)
          ≤ 𝔼 a : (ZMod q)ˣ, ∑ t : Fin cfg.numLevels, ∑ r : Fin (cfg.rows t),
              ∑ j : Fin (cfg.cols t), if subCellBad S S' h a t r j then (1 : ℝ) else 0 :=
            Finset.expect_le_expect fun a _ => hind_le a
        _ = ∑ t : Fin cfg.numLevels, ∑ r : Fin (cfg.rows t), ∑ j : Fin (cfg.cols t),
              𝔼 a : (ZMod q)ˣ, if subCellBad S S' h a t r j then (1 : ℝ) else 0 := by
            rw [Finset.expect_sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.expect_sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.expect_sum_comm]
        _ = _ := by
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ =>
              Finset.sum_congr rfl fun j _ => ?_
            exact Fintype.expect_boole (𝕜 := ℝ) _
    refine hinner.trans ?_
    have hcell_le (t : Fin cfg.numLevels) (r : Fin (cfg.rows t)) (j : Fin (cfg.cols t)) :
        (Finset.dens {a : (ZMod q)ˣ | subCellBad S S' h a t r j} : ℝ) ≤
          (2 * (n : ℝ) * (p : ℝ) + 1) / (q : ℝ) :=
      dens_subCellBad_le hq_gt_p huniq hcard h t r j
    calc ∑ t : Fin cfg.numLevels, ∑ r : Fin (cfg.rows t), ∑ j : Fin (cfg.cols t),
            (Finset.dens {a : (ZMod q)ˣ | subCellBad S S' h a t r j} : ℝ)
        ≤ ∑ t : Fin cfg.numLevels, ∑ _r : Fin (cfg.rows t), ∑ _j : Fin (cfg.cols t),
            (2 * (n : ℝ) * (p : ℝ) + 1) / (q : ℝ) :=
          Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun r _ =>
            Finset.sum_le_sum fun j _ => hcell_le t r j
      _ = (cfg.totalCells : ℝ) * ((2 * (n : ℝ) * (p : ℝ) + 1) / (q : ℝ)) := by
          simp only [StackedConfig.totalCells_eq, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, mul_assoc]
      _ ≤ δ := hcells_bound
  -- Step 5: Combine `E_peel` and `E_hash` via union bound and complement.
  have hfail_le :
      ((uniformOfFintype (StackedSeed cfg Seed × (ZMod q)ˣ)).toOuterMeasure
        {ωa | let h := evalStackedHash H ωa.1
              let g := expHash q ωa.2
              subStackedListEntries
                (subStackedSub (subStackedInsert subStackedInit S h g)
                  (subStackedInsert subStackedInit S' h g)) h g ≠ symmDiff S S'}).toReal ≤
      2 * δ := by
    have hunion_le :
        ((uniformOfFintype (StackedSeed cfg Seed × (ZMod q)ˣ)).toOuterMeasure
          (E_peel ∪ E_hash)).toReal ≤
        ((uniformOfFintype (StackedSeed cfg Seed × (ZMod q)ˣ)).toOuterMeasure E_peel).toReal +
        ((uniformOfFintype (StackedSeed cfg Seed × (ZMod q)ˣ)).toOuterMeasure E_hash).toReal := by
      have h1 := MeasureTheory.measure_union_le
        (μ := (uniformOfFintype (StackedSeed cfg Seed × (ZMod q)ˣ)).toOuterMeasure) E_peel E_hash
      have h2 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩) h1
      rwa [ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)] at h2
    have hmono := ENNReal.toReal_mono
      (toOuterMeasure_ne_top (uniformOfFintype (StackedSeed cfg Seed × (ZMod q)ˣ)) _)
      (MeasureTheory.measure_mono hfail_sub)
    linarith
  have hcomp := toOuterMeasure_toReal_add_compl
    (uniformOfFintype (StackedSeed cfg Seed × (ZMod q)ˣ))
    {ωa | let h := evalStackedHash H ωa.1
          let g := expHash q ωa.2
          subStackedListEntries
            (subStackedSub (subStackedInsert subStackedInit S h g)
              (subStackedInsert subStackedInit S' h g)) h g = symmDiff S S'}
  have hset : ({ωa : StackedSeed cfg Seed × (ZMod q)ˣ |
      let h := evalStackedHash H ωa.1
      let g := expHash q ωa.2
      subStackedListEntries
        (subStackedSub (subStackedInsert subStackedInit S h g)
          (subStackedInsert subStackedInit S' h g)) h g = symmDiff S S'})ᶜ =
      {ωa | let h := evalStackedHash H ωa.1
            let g := expHash q ωa.2
            subStackedListEntries
              (subStackedSub (subStackedInsert subStackedInit S h g)
                (subStackedInsert subStackedInit S' h g)) h g ≠ symmDiff S S'} := rfl
  rw [hset] at hcomp
  linarith

end Papers.arxiv_2306_07583

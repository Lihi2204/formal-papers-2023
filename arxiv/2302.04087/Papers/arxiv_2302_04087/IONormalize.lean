module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Grobler, Sebastian Siebertz,
   "Büchi-like characterizations for Parikh-recognizable omega-languages", arXiv:2302.04087,
   https://arxiv.org/abs/2302.04087. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04087.BasicProps

import Cslib.Foundations.Data.OmegaSequence.Flatten
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# Section 5 (Part 1): IO-Normalization and Characterization of `𝓛_{PA, PA}^ω`

This module formalizes Lemma 5.1, Theorem 5.1, Corollary 5.1, and the side remark on
property (a) of Theorem 5.2 from Section 5 of `arXiv:2302.04087`:
- **Lemma 5.1** (`lem:AIO`, `exists_ioNormalized`): every PA of dimension `d` admits an
  IO-normalized PA of dimension `d + 1` with `F = {q₀}`, `L(𝒜^{IO}) \ {ε} = L(𝒜) \ {ε}`,
  single SCC (`DigraphIsSingleSCC`), and `S_ω(𝒜^{IO}) = L(𝒜)^ω` (`main.tex:599-629`);
- **Theorem 5.1** (`thm:lpapa`, `lpapa_characterization`): `L ∈ 𝓛_{PA, PA}^ω` iff `L` is
  recognized by an SPBA whose accepting states lie only in leaves of its condensation with at
  most one accepting state per leaf (`HasLeafAccepting`);
- **Remark after Theorem 5.2** (`main.tex:684`, `lpapa_characterization_uniqueLeafEntry`):
  the stronger property (a) (`HasUniqueLeafEntry`) characterizes the same class `𝓛_{PA, PA}^ω`;
- **Corollary 5.1** (`main.tex:666-668`, `spbaLanguage_eq_iSup_singleton_of_hasLeafAccepting`):
  for an SPBA satisfying `HasLeafAccepting`, `S_ω(𝒜) = ⋃_{f ∈ F} S_ω(𝒜_f)`.
-/

public section

namespace Papers.arxiv_2302_04087

open Filter Set Cslib Cslib.ωSequence Cslib.ωLanguage
open scoped Pointwise

/-! ### Finite-run indexing and ω-run gluing helpers -/

theorem list_sum_map_eq_sum_fin {β : Type*} (l : List β) (f : β → ℕ) :
    (l.map f).sum = ∑ k : Fin l.length, f l[k.val] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    symm
    exact Fin.sum_univ_succ (fun k : Fin (l.length + 1) ↦ f (a :: l)[k.val])

theorem FinRunFrom.getElem_sym {Q α : Type*} {d : ℕ}
    {Δ : Set (LabeledTransition Q α d)} {p q : Q} {w : List α}
    {trs : List (LabeledTransition Q α d)} (h : FinRunFrom Δ p q w trs)
    {i : ℕ} (hi : i < trs.length) :
    trs[i].sym = w[i]'(h.length_eq ▸ hi) := by
  induction h generalizing i with
  | nil _ => simp at hi
  | cons _ _ ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using hi)

theorem FinRunFrom.getElem_src_zero {Q α : Type*} {d : ℕ}
    {Δ : Set (LabeledTransition Q α d)} {p q : Q} {w : List α}
    {trs : List (LabeledTransition Q α d)} (h : FinRunFrom Δ p q w trs)
    (hi : 0 < trs.length) :
    trs[0].src = p := by
  cases h with
  | nil _ => simp at hi
  | cons _ _ => rfl

theorem FinRunFrom.getElem_dst_last {Q α : Type*} {d : ℕ}
    {Δ : Set (LabeledTransition Q α d)} {p q : Q} {w : List α}
    {trs : List (LabeledTransition Q α d)} (h : FinRunFrom Δ p q w trs)
    (hi : 0 < trs.length) :
    trs[trs.length - 1].dst = q := by
  induction h with
  | nil _ => simp at hi
  | cons _ hrest ih =>
    cases hrest with
    | nil _ => rfl
    | cons _ _ => simpa using ih (Nat.succ_pos _)

theorem FinRunFrom.getElem_chain {Q α : Type*} {d : ℕ}
    {Δ : Set (LabeledTransition Q α d)} {p q : Q} {w : List α}
    {trs : List (LabeledTransition Q α d)} (h : FinRunFrom Δ p q w trs)
    {i : ℕ} (hi : i + 1 < trs.length) :
    trs[i].dst = trs[i + 1].src := by
  induction h generalizing i with
  | nil _ => simp at hi
  | cons _ hrest ih =>
    cases i with
    | zero =>
      cases hrest with
      | nil _ => simp at hi
      | cons _ _ => rfl
    | succ i => exact ih (by simpa using hi)

theorem FinRunFrom.reaches_of_getElem_dst {Q α : Type*} {d : ℕ}
    {Δ : Set (LabeledTransition Q α d)} {p q : Q} {w : List α}
    {trs : List (LabeledTransition Q α d)} (h : FinRunFrom Δ p q w trs)
    {i : ℕ} (hi : i < trs.length) :
    DigraphReaches (transitionsDigraph Δ) p trs[i].dst ∧
      DigraphReaches (transitionsDigraph Δ) trs[i].dst q := by
  induction h generalizing i with
  | nil _ => simp at hi
  | @cons p' q' r' a v w' trs' hmem hrest ih =>
    have hadj : (transitionsDigraph Δ).Adj p' q' :=
      (transitionsDigraph_adj Δ p' q').mpr ⟨a, v, hmem⟩
    cases i with
    | zero => exact ⟨digraphReaches_single hadj, hrest.reaches⟩
    | succ i =>
      rcases ih (by simpa using hi) with ⟨h₁, h₂⟩
      exact ⟨digraphReaches_trans (digraphReaches_single hadj) h₁, h₂⟩

theorem FinRunFrom.reaches_of_getElem_src {Q α : Type*} {d : ℕ}
    {Δ : Set (LabeledTransition Q α d)} {p q : Q} {w : List α}
    {trs : List (LabeledTransition Q α d)} (h : FinRunFrom Δ p q w trs)
    {i : ℕ} (hi : i < trs.length) :
    DigraphReaches (transitionsDigraph Δ) p trs[i].src ∧
      DigraphReaches (transitionsDigraph Δ) trs[i].src q := by
  induction h generalizing i with
  | nil _ => simp at hi
  | @cons p' q' r' a v w' trs' hmem hrest ih =>
    have hadj : (transitionsDigraph Δ).Adj p' q' :=
      (transitionsDigraph_adj Δ p' q').mpr ⟨a, v, hmem⟩
    cases i with
    | zero =>
      exact ⟨digraphReaches_refl _ p',
        digraphReaches_trans (digraphReaches_single hadj) hrest.reaches⟩
    | succ i =>
      rcases ih (by simpa using hi) with ⟨h₁, h₂⟩
      exact ⟨digraphReaches_trans (digraphReaches_single hadj) h₁, h₂⟩

/-- Sum of a specific 0/1 indicator coordinate along a finite run: if coordinate `j` equals `1`
on transitions entering `f` and `0` elsewhere, then a run ending at `f` with coordinate-`j` sum
equal to `1` is nonempty and never enters `f` at any earlier position. -/
theorem finRun_unique_entry_of_bit {Q α : Type*} {d : ℕ}
    {Δ : Set (LabeledTransition Q α d)} {p f : Q} {w : List α}
    {trs : List (LabeledTransition Q α d)} (h : FinRunFrom Δ p f w trs)
    (j : Fin d) (hbit : ∀ t ∈ Δ, (t.dst = f → t.vec j = 1) ∧ (t.dst ≠ f → t.vec j = 0))
    (hsum : parikhImage trs j = 1) :
    0 < trs.length ∧
      ∀ (i : ℕ) (hi : i < trs.length), trs[i].dst = f ↔ i = trs.length - 1 := by
  have hpos : 0 < trs.length := by
    cases trs with
    | nil => simp at hsum
    | cons _ _ => simp
  refine ⟨hpos, fun i hi ↦ ?_⟩
  constructor
  · intro hdst
    by_contra hne
    have hlt : i < trs.length - 1 := by omega
    have hlast_dst : trs[trs.length - 1].dst = f := h.getElem_dst_last hpos
    have hsum_eq : parikhImage trs j = ∑ k : Fin trs.length, trs[k.val].vec j := by
      rw [parikhImage_apply, list_sum_map_eq_sum_fin]
    have hki_ne : (⟨i, hi⟩ : Fin trs.length) ≠ ⟨trs.length - 1, by omega⟩ := by
      intro heq
      have hval : i = trs.length - 1 := congrArg Fin.val heq
      omega
    have hle : trs[i].vec j + trs[trs.length - 1].vec j ≤
        ∑ k : Fin trs.length, trs[k.val].vec j := by
      have hsub : ({⟨i, hi⟩, ⟨trs.length - 1, by omega⟩} : Finset (Fin trs.length)) ⊆
          Finset.univ := Finset.subset_univ _
      have hle' := Finset.sum_le_sum_of_subset (f := fun k : Fin trs.length ↦ trs[k.val].vec j) hsub
      simpa [Finset.sum_pair hki_ne] using hle'
    have h1 : trs[i].vec j = 1 := (hbit _ (h.mem_transitions (List.getElem_mem hi))).1 hdst
    have h2 : trs[trs.length - 1].vec j = 1 :=
      (hbit _ (h.mem_transitions (List.getElem_mem (show trs.length - 1 < trs.length by omega)))).1
        hlast_dst
    omega
  · intro heq
    subst heq
    exact h.getElem_dst_last hpos

/-- Converse of `finRun_unique_entry_of_bit`: if a nonempty finite run ends at `f` and never
enters `f` earlier, then the indicator coordinate sums to `1`. -/
theorem parikhImage_bit_eq_one_of_unique_entry {Q α : Type*} {d : ℕ}
    {Δ : Set (LabeledTransition Q α d)} {p f : Q} {w : List α}
    {trs : List (LabeledTransition Q α d)} (h : FinRunFrom Δ p f w trs)
    (j : Fin d) (hbit : ∀ t ∈ Δ, (t.dst = f → t.vec j = 1) ∧ (t.dst ≠ f → t.vec j = 0))
    (hpos : 0 < trs.length)
    (huniq : ∀ (i : ℕ) (hi : i < trs.length), trs[i].dst = f → i = trs.length - 1) :
    parikhImage trs j = 1 := by
  have hsum_eq : parikhImage trs j = ∑ k : Fin trs.length, trs[k.val].vec j := by
    rw [parikhImage_apply, list_sum_map_eq_sum_fin]
  rw [hsum_eq, Finset.sum_eq_single ⟨trs.length - 1, by omega⟩]
  · exact (hbit _ (h.mem_transitions (List.getElem_mem _))).1 (h.getElem_dst_last hpos)
  · intro k _ hkne
    have hne : trs[k.val].dst ≠ f := fun hdst ↦
      hkne (Fin.ext (huniq k.val k.isLt hdst))
    exact (hbit _ (h.mem_transitions (List.getElem_mem k.isLt))).2 hne
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

/-- Gluing an infinite sequence of nonempty `FinRunFrom` loops at `f` into an infinite run on
`ws.flatten`, tracking exact segment boundaries and intermediate states. -/
theorem glue_finRuns_omega {Q α : Type*} [Inhabited α] {d : ℕ}
    {Δ : Set (LabeledTransition Q α d)} {f : Q}
    {ws : ωSequence (List α)} {trs : ωSequence (List (LabeledTransition Q α d))}
    (hrun : ∀ m, FinRunFrom Δ f f (ws m) (trs m))
    (hpos : ∀ m, 0 < (ws m).length) :
    ∃ r : ωSequence (LabeledTransition Q α d),
      OmegaRun Δ f ws.flatten r ∧
      (∀ m, r.extract (ws.cumLen m) (ws.cumLen (m + 1)) = trs m) ∧
      (∀ m, runState r (ws.cumLen m) = f) ∧
      (∀ m (i : ℕ) (hi : i < (trs m).length),
        r (ws.cumLen m + i) = (trs m)[i]) := by
  have hlen_eq : ∀ m, (trs m).length = (ws m).length := fun m ↦ (hrun m).length_eq
  have hpos_trs : ∀ m, 0 < (trs m).length := fun m ↦ by rw [hlen_eq m]; exact hpos m
  have hcum_eq : trs.cumLen = ws.cumLen := by
    ext m
    induction m with
    | zero => rfl
    | succ m ih => simp [ωSequence.cumLen_succ, ih, hlen_eq m]
  have : Inhabited (LabeledTransition Q α d) := ⟨(trs 0)[0]'(hpos_trs 0)⟩
  let r : ωSequence (LabeledTransition Q α d) := trs.flatten
  have hget : ∀ m (i : ℕ) (hi : i < (trs m).length), r (ws.cumLen m + i) = (trs m)[i] := by
    intro m i hi
    rw [← hcum_eq]
    exact ωSequence.flatten_get_add trs hi hpos_trs
  have hseg_mono := ωSequence.cumLen_strictMono hpos_trs
  have horun : OmegaRun Δ f ws.flatten r := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 := hget 0 0 (hpos_trs 0)
      simp only [ωSequence.cumLen_zero, Nat.zero_add] at h0
      rw [h0]
      exact (hrun 0).getElem_src_zero (hpos_trs 0)
    · intro n
      let m := Nat.segment trs.cumLen n
      have hlo : trs.cumLen m ≤ n := Nat.segment_lower_bound hseg_mono rfl n
      have hhi : n < trs.cumLen (m + 1) := Nat.segment_upper_bound hseg_mono rfl n
      have hhi' : n - trs.cumLen m < (trs m).length := by
        rw [ωSequence.cumLen_succ] at hhi; omega
      have hrn : r n = (trs m)[n - trs.cumLen m] := by
        have := ωSequence.flatten_get_add trs hhi' hpos_trs
        rwa [Nat.add_sub_of_le hlo] at this
      by_cases hlt : n - trs.cumLen m + 1 < (trs m).length
      · have hrn1 : r (n + 1) = (trs m)[n - trs.cumLen m + 1] := by
          have := ωSequence.flatten_get_add trs hlt hpos_trs
          have hidx : trs.cumLen m + (n - trs.cumLen m + 1) = n + 1 := by omega
          rwa [hidx] at this
        rw [hrn, hrn1]
        exact (hrun m).getElem_chain hlt
      · have hlast : n - trs.cumLen m = (trs m).length - 1 := by omega
        have hnext_eq : n + 1 = trs.cumLen (m + 1) := by
          rw [ωSequence.cumLen_succ]; omega
        have hrn1 : r (n + 1) = (trs (m + 1))[0]'(hpos_trs (m + 1)) := by
          rw [hnext_eq]
          exact ωSequence.flatten_get_cumLen trs hpos_trs
        rw [hrn, hrn1]
        have hdst : (trs m)[n - trs.cumLen m].dst = f := by
          simpa [hlast] using (hrun m).getElem_dst_last (hpos_trs m)
        have hsrc : ((trs (m + 1))[0]'(hpos_trs (m + 1))).src = f :=
          (hrun (m + 1)).getElem_src_zero (hpos_trs (m + 1))
        exact hdst.trans hsrc.symm
    · intro n
      let m := Nat.segment trs.cumLen n
      have hlo : trs.cumLen m ≤ n := Nat.segment_lower_bound hseg_mono rfl n
      have hhi : n < trs.cumLen (m + 1) := Nat.segment_upper_bound hseg_mono rfl n
      have hhi' : n - trs.cumLen m < (trs m).length := by
        rw [ωSequence.cumLen_succ] at hhi; omega
      have hrn : r n = (trs m)[n - trs.cumLen m] := by
        have := ωSequence.flatten_get_add trs hhi' hpos_trs
        rwa [Nat.add_sub_of_le hlo] at this
      have hwn : ws.flatten n = (ws m)[n - trs.cumLen m]'(by rw [← hlen_eq m]; exact hhi') := by
        have := ωSequence.flatten_get_add ws (by rw [← hlen_eq m]; exact hhi') hpos
        rw [← hcum_eq, Nat.add_sub_of_le hlo] at this
        exact this
      rw [hrn, hwn]
      exact (hrun m).getElem_sym hhi'
    · intro n
      let m := Nat.segment trs.cumLen n
      have hlo : trs.cumLen m ≤ n := Nat.segment_lower_bound hseg_mono rfl n
      have hhi : n < trs.cumLen (m + 1) := Nat.segment_upper_bound hseg_mono rfl n
      have hhi' : n - trs.cumLen m < (trs m).length := by
        rw [ωSequence.cumLen_succ] at hhi; omega
      have hrn : r n = (trs m)[n - trs.cumLen m] := by
        have := ωSequence.flatten_get_add trs hhi' hpos_trs
        rwa [Nat.add_sub_of_le hlo] at this
      rw [hrn]
      exact (hrun m).mem_transitions (List.getElem_mem hhi')
  refine ⟨r, horun, ?_, ?_, hget⟩
  · intro m
    rw [← hcum_eq]
    exact ωSequence.extract_flatten hpos_trs m
  · intro m
    have h0 := hget m 0 (hpos_trs m)
    simp only [Nat.add_zero] at h0
    rw [runState_apply, h0]
    exact (hrun m).getElem_src_zero (hpos_trs m)

/-! ### Lemma 5.1 (`lem:AIO`): IO-normalization of Parikh automata -/

/-- **Lemma 5.1** (`lem:AIO`, `main.tex:599-628`): every PA `𝒜` of dimension `d` admits an
*IO-normalized* PA `𝒜^{IO}` of dimension `d + 1` whose initial state is its unique accepting
state, with `L(𝒜^{IO}) = L(𝒜) \ {ε}` (in particular `L(𝒜^{IO}) \ {ε} = L(𝒜) \ {ε}`),
`SCC(𝒜^{IO}) = {Q^{IO}}` (`DigraphIsSingleSCC`), and last coordinate `1` on transitions
entering the initial state (and `0` elsewhere). -/
theorem exists_ioNormalized {Q α : Type*} [Finite Q] {d : ℕ} (A : ParikhAutomaton Q α d) :
    ∃ (Q' : Type) (_ : Finite Q') (AIO : ParikhAutomaton Q' α (d + 1)),
      AIO.accept = {AIO.init} ∧
      AIO.language = A.language - 1 ∧
      AIO.language - 1 = A.language - 1 ∧
      DigraphIsSingleSCC AIO.underlyingDigraph ∧
      (∀ t ∈ AIO.transitions,
        (t.dst = AIO.init → t.vec (Fin.natAdd d 0) = 1) ∧
        (t.dst ≠ AIO.init → t.vec (Fin.natAdd d 0) = 0)) ∧
      (∀ v ∈ AIO.target, v (Fin.natAdd d 0) = 1) := by
  classical
  let vec0 (v : Fin d → ℕ) : Fin (d + 1) → ℕ := Fin.append v (fun _ : Fin 1 ↦ 0)
  let vec1 (v : Fin d → ℕ) : Fin (d + 1) → ℕ := Fin.append v (fun _ : Fin 1 ↦ 1)
  let tr1 (t : LabeledTransition Q α d) : LabeledTransition (Option Q) α (d + 1) :=
    ⟨some t.src, t.sym, vec0 t.vec, some t.dst⟩
  let tr2 (t : LabeledTransition Q α d) : LabeledTransition (Option Q) α (d + 1) :=
    ⟨none, t.sym, vec0 t.vec, some t.dst⟩
  let tr3 (t : LabeledTransition Q α d) : LabeledTransition (Option Q) α (d + 1) :=
    ⟨some t.src, t.sym, vec1 t.vec, none⟩
  let tr4 (t : LabeledTransition Q α d) : LabeledTransition (Option Q) α (d + 1) :=
    ⟨none, t.sym, vec1 t.vec, none⟩
  let Δ_raw : Set (LabeledTransition (Option Q) α (d + 1)) :=
    (tr1 '' A.transitions) ∪
    (tr2 '' { t ∈ A.transitions | t.src = A.init }) ∪
    (tr3 '' { t ∈ A.transitions | t.dst ∈ A.accept }) ∪
    (tr4 '' { t ∈ A.transitions | t.src = A.init ∧ t.dst ∈ A.accept })
  have hΔ_raw_fin : Δ_raw.Finite :=
    (((A.finite_transitions.image tr1).union
      ((A.finite_transitions.subset (Set.sep_subset _ _)).image tr2)).union
      ((A.finite_transitions.subset (Set.sep_subset _ _)).image tr3)).union
      ((A.finite_transitions.subset (Set.sep_subset _ _)).image tr4)
  let G_raw : Digraph (Option Q) := transitionsDigraph Δ_raw
  let Qsub := { x : Option Q // DigraphSameSCC G_raw none x }
  have hQsub_fin : Finite Qsub := inferInstance
  let nQ := Nat.card Qsub
  let eQ : Qsub ≃ Fin nQ := Finite.equivFin Qsub
  let q₀_sub : Qsub :=
    ⟨none, (digraphSameSCC_iff G_raw none none).mpr
      ⟨digraphReaches_refl _ _, digraphReaches_refl _ _⟩⟩
  let q₀' : Fin nQ := eQ q₀_sub
  let Δ' : Set (LabeledTransition (Fin nQ) α (d + 1)) :=
    { t | ⟨(eQ.symm t.src).1, t.sym, t.vec, (eQ.symm t.dst).1⟩ ∈ Δ_raw }
  have hΔ'_fin : Δ'.Finite := by
    let proj : LabeledTransition (Fin nQ) α (d + 1) → LabeledTransition (Option Q) α (d + 1) :=
      fun t ↦ ⟨(eQ.symm t.src).1, t.sym, t.vec, (eQ.symm t.dst).1⟩
    have hinj : Function.Injective proj := by
      intro t₁ t₂ h
      cases t₁; cases t₂
      simp only [proj, LabeledTransition.mk.injEq] at h
      rcases h with ⟨hs, rfl, rfl, hd⟩
      have hs' : eQ.symm _ = eQ.symm _ := Subtype.ext hs
      have hd' : eQ.symm _ = eQ.symm _ := Subtype.ext hd
      rw [eQ.symm.injective hs', eQ.symm.injective hd']
    exact hΔ_raw_fin.preimage hinj.injOn
  let target' : Set (Fin (d + 1) → ℕ) := setVecConcat A.target {fun _ : Fin 1 ↦ 1}
  have htarget'_sl : IsSemilinearSet target' :=
    isSemilinearSet_setVecConcat A.semilinear_target (IsSemilinearSet.singleton _)
  let AIO : ParikhAutomaton (Fin nQ) α (d + 1) := {
    init := q₀'
    transitions := Δ'
    finite_transitions := hΔ'_fin
    accept := {q₀'}
    target := target'
    semilinear_target := htarget'_sl
  }
  -- Bit property on Δ_raw
  have hbit_raw : ∀ t ∈ Δ_raw,
      (t.dst = none → t.vec (Fin.natAdd d 0) = 1) ∧
      (t.dst ≠ none → t.vec (Fin.natAdd d 0) = 0) := by
    rintro t (((⟨t₀, _, rfl⟩ | ⟨t₀, _, rfl⟩) | ⟨t₀, _, rfl⟩) | ⟨t₀, _, rfl⟩) <;>
      simp [tr1, tr2, tr3, tr4, vec0, vec1, Fin.append_right]
  have hbit' : ∀ t ∈ Δ',
      (t.dst = q₀' → t.vec (Fin.natAdd d 0) = 1) ∧
      (t.dst ≠ q₀' → t.vec (Fin.natAdd d 0) = 0) := by
    intro t ht
    have hb := hbit_raw _ ht
    have hiff : (eQ.symm t.dst).1 = none ↔ t.dst = q₀' := by
      constructor
      · intro h
        have hsub : eQ.symm t.dst = q₀_sub := Subtype.ext h
        calc t.dst = eQ (eQ.symm t.dst) := (eQ.apply_symm_apply _).symm
          _ = eQ q₀_sub := by rw [hsub]
      · intro h; rw [h]; simp [q₀', q₀_sub]
    exact ⟨fun h ↦ hb.1 (hiff.mpr h), fun h ↦ hb.2 (fun h' ↦ h (hiff.mp h'))⟩
  have htgt_bit : ∀ v ∈ target', v (Fin.natAdd d 0) = 1 := by
    intro v hv
    rcases (mem_setVecConcat_iff).mp hv with ⟨u, _, c, hc, rfl⟩
    have hc' : c = fun _ : Fin 1 ↦ 1 := hc
    subst hc'
    simp [Fin.append_right]
  -- Single SCC proof for AIO
  have hlift_path : ∀ {x y : Option Q},
      DigraphReaches G_raw none x → DigraphReaches G_raw y none →
      DigraphReaches G_raw x y →
      ∀ (hx : DigraphSameSCC G_raw none x) (hy : DigraphSameSCC G_raw none y),
      DigraphReaches AIO.underlyingDigraph (eQ ⟨x, hx⟩) (eQ ⟨y, hy⟩) := by
    intro x y hnx hyn hxy
    rw [digraphReaches_iff] at hxy
    induction hxy with
    | refl =>
      intro hx hy
      exact digraphReaches_refl _ _
    | @tail b c hxb hbc ih =>
      intro hx hc
      have hxb' : DigraphReaches G_raw x b := (digraphReaches_iff _ _ _).mpr hxb
      have hnb : DigraphReaches G_raw none b := digraphReaches_trans hnx hxb'
      have hbn : DigraphReaches G_raw b none :=
        digraphReaches_trans (digraphReaches_single hbc) hyn
      have hb : DigraphSameSCC G_raw none b := (digraphSameSCC_iff _ _ _).mpr ⟨hnb, hbn⟩
      have hprev := ih hbn hx hb
      rcases (transitionsDigraph_adj _ _ _).mp hbc with ⟨a, v, hmem⟩
      have hadj : AIO.underlyingDigraph.Adj (eQ ⟨b, hb⟩) (eQ ⟨c, hc⟩) :=
        (ParikhAutomaton.underlyingDigraph_adj AIO _ _).mpr ⟨a, v, by
          change LabeledTransition.mk (eQ.symm (eQ ⟨b, hb⟩)).1 a v (eQ.symm (eQ ⟨c, hc⟩)).1 ∈ Δ_raw
          simpa using hmem⟩
      exact digraphReaches_trans hprev (digraphReaches_single hadj)
  have hsingleSCC : DigraphIsSingleSCC AIO.underlyingDigraph := by
    rw [digraphIsSingleSCC_iff]
    intro u v
    have hu_eq : u = eQ (eQ.symm u) := (eQ.apply_symm_apply u).symm
    have hv_eq : v = eQ (eQ.symm v) := (eQ.apply_symm_apply v).symm
    have hu_scc := (digraphSameSCC_iff G_raw _ _).mp (eQ.symm u).2
    have hv_scc := (digraphSameSCC_iff G_raw _ _).mp (eQ.symm v).2
    have hu_to : DigraphReaches AIO.underlyingDigraph u q₀' := by
      rw [hu_eq]
      exact hlift_path hu_scc.1 (digraphReaches_refl _ _) hu_scc.2 (eQ.symm u).2 q₀_sub.2
    have hto_v : DigraphReaches AIO.underlyingDigraph q₀' v := by
      rw [hv_eq]
      exact hlift_path (digraphReaches_refl _ _) hv_scc.2 hv_scc.1 q₀_sub.2 (eQ.symm v).2
    have hv_to : DigraphReaches AIO.underlyingDigraph v q₀' := by
      rw [hv_eq]
      exact hlift_path hv_scc.1 (digraphReaches_refl _ _) hv_scc.2 (eQ.symm v).2 q₀_sub.2
    have hto_u : DigraphReaches AIO.underlyingDigraph q₀' u := by
      rw [hu_eq]
      exact hlift_path (digraphReaches_refl _ _) hu_scc.2 hu_scc.1 q₀_sub.2 (eQ.symm u).2
    exact (digraphSameSCC_iff _ _ _).mpr
      ⟨digraphReaches_trans hu_to hto_v, digraphReaches_trans hv_to hto_u⟩
  -- Language equality AIO.language = A.language - 1
  let mapRaw (t : LabeledTransition (Fin nQ) α (d + 1)) :
      LabeledTransition (Option Q) α (d + 1) :=
    ⟨(eQ.symm t.src).1, t.sym, t.vec, (eQ.symm t.dst).1⟩
  have htoRaw : ∀ {p q : Fin nQ} {w : List α} {trs : List (LabeledTransition (Fin nQ) α (d + 1))},
      FinRunFrom Δ' p q w trs →
      FinRunFrom Δ_raw (eQ.symm p).1 (eQ.symm q).1 w (trs.map mapRaw) := by
    intro p q w trs h
    induction h with
    | nil p => exact FinRunFrom.nil _
    | cons hmem _ ih => exact FinRunFrom.cons hmem ih
  have hfromRaw : ∀ {x y : Option Q} {w : List α}
      {trs : List (LabeledTransition (Option Q) α (d + 1))},
      FinRunFrom Δ_raw x y w trs →
      DigraphReaches G_raw none x → DigraphReaches G_raw y none →
      ∀ (hx : DigraphSameSCC G_raw none x) (hy : DigraphSameSCC G_raw none y),
      ∃ trs', FinRunFrom Δ' (eQ ⟨x, hx⟩) (eQ ⟨y, hy⟩) w trs' ∧
        parikhImage trs' = parikhImage trs := by
    intro x y w trs h
    induction h with
    | nil x =>
      intro _ _ hx hy
      exact ⟨[], FinRunFrom.nil _, rfl⟩
    | @cons p q r a v w' trs' hmem hrest ih =>
      intro hnp hrn hp hr
      have hnq : DigraphReaches G_raw none q :=
        digraphReaches_trans hnp
          (digraphReaches_single ((transitionsDigraph_adj Δ_raw p q).mpr ⟨a, v, hmem⟩))
      have hqn : DigraphReaches G_raw q none := digraphReaches_trans hrest.reaches hrn
      have hq : DigraphSameSCC G_raw none q := (digraphSameSCC_iff _ _ _).mpr ⟨hnq, hqn⟩
      rcases ih hnq hrn hq hr with ⟨trs'', hrun'', hpi''⟩
      refine ⟨⟨eQ ⟨p, hp⟩, a, v, eQ ⟨q, hq⟩⟩ :: trs'',
        FinRunFrom.cons (by simpa [Δ'] using hmem) hrun'', by simp [hpi'']⟩
  have hlang_eq : AIO.language = A.language - 1 := by
    ext w
    rw [ParikhAutomaton.mem_language_iff]
    change (∃ q trs, FinRunFrom Δ' q₀' q w trs ∧ q ∈ ({q₀'} : Set (Fin nQ)) ∧
      parikhImage trs ∈ target') ↔ w ∈ A.language ∧ w ≠ []
    constructor
    · rintro ⟨q, trs, hrun, hq, hpi⟩
      have hqq : q = q₀' := hq
      subst hqq
      have hsum1 : parikhImage trs (Fin.natAdd d 0) = 1 := htgt_bit _ hpi
      have hrun_raw : FinRunFrom Δ_raw none none w (trs.map mapRaw) := by
        simpa [q₀', q₀_sub] using htoRaw hrun
      have hpi_raw : parikhImage (trs.map mapRaw) = parikhImage trs :=
        parikhImage_map_hom trs (fun x ↦ (eQ.symm x).1) (AddMonoidHom.id _)
      rcases finRun_unique_entry_of_bit hrun_raw (Fin.natAdd d 0) hbit_raw
        (hpi_raw.symm ▸ hsum1) with ⟨hpos, huniq⟩
      have hw_ne : w ≠ [] := by
        intro hemp
        have hlen := hrun_raw.length_eq
        rw [hemp, List.length_nil] at hlen
        omega
      -- Helper to recover an A-run from a Δ_raw run ending at `none` with no earlier `none`
      have hrec_some : ∀ {p : Q} {u : List α}
          {ts : List (LabeledTransition (Option Q) α (d + 1))},
          FinRunFrom Δ_raw (some p) none u ts →
          (∀ (i : ℕ) (hi : i < ts.length), ts[i].dst = none → i = ts.length - 1) →
          ∃ f tsA, FinRunFrom A.transitions p f u tsA ∧ f ∈ A.accept ∧
            ∀ j : Fin d, parikhImage ts (Fin.castAdd 1 j) = parikhImage tsA j := by
        intro p u ts hts
        generalize hsrc : some p = sp at hts
        generalize hdst : (none : Option Q) = sn at hts
        induction hts generalizing p with
        | nil _ => rw [← hsrc] at hdst; cases hdst
        | @cons p₁ q₁ r₁ a v u' ts' hmem hrest ih =>
          subst hsrc; subst hdst
          intro hun
          rcases hmem with ((⟨t₀, ht₀, hteq⟩ | ⟨t₀, _, hteq⟩) | ⟨t₀, ⟨ht₀, ht₀acc⟩, hteq⟩) |
            ⟨t₀, _, hteq⟩
          · -- tr1: some t₀.src → some t₀.dst
            cases t₀ with | mk s b u₀ d' =>
            simp only [tr1, LabeledTransition.mk.injEq, Option.some.injEq] at hteq
            rcases hteq with ⟨rfl, rfl, rfl, rfl⟩
            have hun' : ∀ (i : ℕ) (hi : i < ts'.length),
                ts'[i].dst = none → i = ts'.length - 1 := by
              intro i hi hdi
              have := hun (i + 1) (by simpa using hi) (by simpa using hdi)
              simp only [List.length_cons] at this
              omega
            rcases ih rfl rfl hun' with ⟨f, tsA, hrunA, hfacc, hpiA⟩
            refine ⟨f, ⟨s, b, u₀, d'⟩ :: tsA, FinRunFrom.cons ht₀ hrunA, hfacc, fun j ↦ ?_⟩
            simp [parikhImage_cons, vec0, Fin.append_left, hpiA j]
          · simp only [tr2, LabeledTransition.mk.injEq] at hteq; cases hteq.1
          · -- tr3: some t₀.src → none
            cases t₀ with | mk s b u₀ d' =>
            simp only [tr3, LabeledTransition.mk.injEq] at hteq
            rcases hteq with ⟨hs, rfl, rfl, rfl⟩
            have hs' : s = p := Option.some.inj hs
            subst hs'
            have h0 : 0 = (⟨some s, b, vec1 u₀, none⟩ :: ts').length - 1 :=
              hun 0 (Nat.zero_lt_succ _) rfl
            simp only [List.length_cons, Nat.add_sub_cancel] at h0
            cases hrest with
            | nil _ =>
              refine ⟨d', [⟨s, b, u₀, d'⟩], FinRunFrom.cons ht₀ (FinRunFrom.nil d'), ht₀acc,
                fun j ↦ ?_⟩
              simp [vec1, Fin.append_left]
            | cons _ _ => simp at h0
          · simp only [tr4, LabeledTransition.mk.injEq] at hteq; cases hteq.1
      -- Inspect first transition of `hrun_raw`
      generalize hts_raw : trs.map mapRaw = trs_raw at hrun_raw hpos huniq hpi_raw
      cases hrun_raw with
      | nil => simp at hpos
      | @cons _ q₁ _ a v u' ts' hmem hrest =>
        have hrec_top : ∃ f tsA, FinRunFrom A.transitions A.init f (a :: u') tsA ∧ f ∈ A.accept ∧
            ∀ j : Fin d, parikhImage (⟨none, a, v, q₁⟩ :: ts') (Fin.castAdd 1 j) =
              parikhImage tsA j := by
          rcases hmem with ((⟨t₀, _, hteq⟩ | ⟨t₀, ⟨ht₀, ht₀src⟩, hteq⟩) | ⟨t₀, _, hteq⟩) |
            ⟨t₀, ⟨ht₀, ht₀src, ht₀acc⟩, hteq⟩
          · simp only [tr1, LabeledTransition.mk.injEq] at hteq; cases hteq.1
          · cases t₀ with | mk s b u₀ d' =>
            simp only [tr2, LabeledTransition.mk.injEq] at hteq
            rcases hteq with ⟨_, rfl, rfl, rfl⟩
            simp only at ht₀src; subst ht₀src
            have hun' : ∀ (i : ℕ) (hi : i < ts'.length),
                ts'[i].dst = none → i = ts'.length - 1 := by
              intro i hi hdi
              have := (huniq (i + 1) (by simpa using hi)).mp (by simpa using hdi)
              simp only [List.length_cons] at this
              omega
            rcases hrec_some hrest hun' with ⟨f, tsA, hrunA, hfacc, hpiA⟩
            refine ⟨f, ⟨A.init, b, u₀, d'⟩ :: tsA, FinRunFrom.cons ht₀ hrunA, hfacc, fun j ↦ ?_⟩
            simp [parikhImage_cons, vec0, Fin.append_left, hpiA j]
          · simp only [tr3, LabeledTransition.mk.injEq] at hteq; cases hteq.1
          · cases t₀ with | mk s b u₀ d' =>
            simp only [tr4, LabeledTransition.mk.injEq] at hteq
            rcases hteq with ⟨_, rfl, rfl, rfl⟩
            simp only at ht₀src ht₀acc; subst ht₀src
            have h0 : 0 = (⟨none, b, vec1 u₀, none⟩ :: ts').length - 1 :=
              (huniq 0 (Nat.zero_lt_succ _)).mp rfl
            simp only [List.length_cons, Nat.add_sub_cancel] at h0
            cases hrest with
            | nil _ =>
              refine ⟨d', [⟨A.init, b, u₀, d'⟩], FinRunFrom.cons ht₀ (FinRunFrom.nil d'), ht₀acc,
                fun j ↦ ?_⟩
              simp [vec1, Fin.append_left]
            | cons _ _ => simp at h0
        rcases hrec_top with ⟨f, tsA, hrunA, hfacc, hpiA⟩
        have hmemA : parikhImage tsA ∈ A.target := by
          rcases (mem_setVecConcat_iff).mp hpi with ⟨u_t, hu_t, c_t, _, hveq⟩
          have hu_eq : parikhImage tsA = u_t := by
            ext j
            rw [← hpiA j, hpi_raw, hveq, Fin.append_left]
          exact hu_eq.symm ▸ hu_t
        exact ⟨(ParikhAutomaton.mem_language_iff A _).mpr ⟨f, tsA, hrunA, hfacc, hmemA⟩, hw_ne⟩
    · rintro ⟨hw, hwne⟩
      rw [ParikhAutomaton.mem_language_iff] at hw
      rcases hw with ⟨f, trsA, hrunA, hfacc, hpiA⟩
      -- Lift a nonempty run of A ending in A.accept to Δ_raw
      have hlift_some : ∀ {p r : Q} {u : List α} {ts : List (LabeledTransition Q α d)},
          FinRunFrom A.transitions p r u ts → r ∈ A.accept → u ≠ [] →
          ∃ trsR, FinRunFrom Δ_raw (some p) none u trsR ∧
            parikhImage trsR = vec1 (parikhImage ts) := by
        intro p r u ts hts
        induction hts with
        | nil _ => intro _ hne; exact (hne rfl).elim
        | @cons p₁ q₁ r₁ a v u' ts' hmem hrest ih =>
          intro hr₁ _
          cases hrest with
          | nil _ =>
            refine ⟨[⟨some p₁, a, vec1 v, none⟩],
              FinRunFrom.cons (Or.inl (Or.inr ⟨⟨p₁, a, v, q₁⟩, ⟨hmem, hr₁⟩, rfl⟩))
                (FinRunFrom.nil none), by simp [vec1]⟩
          | @cons _ q₂ _ a₂ v₂ u₂ ts₂ hmem₂ hrest₂ =>
            rcases ih hr₁ (List.cons_ne_nil a₂ u₂) with ⟨trsR, hrunR, hpiR⟩
            refine ⟨⟨some p₁, a, vec0 v, some q₁⟩ :: trsR,
              FinRunFrom.cons (Or.inl (Or.inl (Or.inl ⟨⟨p₁, a, v, q₁⟩, hmem, rfl⟩))) hrunR, ?_⟩
            rw [parikhImage_cons, hpiR, parikhImage_cons]
            ext i
            refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
              simp [vec0, vec1, Fin.append_left, Fin.append_right]
      have hlift_top : ∃ trsR, FinRunFrom Δ_raw none none w trsR ∧
          parikhImage trsR = vec1 (parikhImage trsA) := by
        cases hrunA with
        | nil => exact (hwne rfl).elim
        | @cons _ q₁ _ a v u' ts' hmem hrest =>
          cases hrest with
          | nil _ =>
            refine ⟨[⟨none, a, vec1 v, none⟩],
              FinRunFrom.cons (Or.inr ⟨⟨A.init, a, v, f⟩, ⟨hmem, rfl, hfacc⟩, rfl⟩)
                (FinRunFrom.nil none), by simp [vec1]⟩
          | @cons _ q₂ _ a₂ v₂ u₂ ts₂ hmem₂ hrest₂ =>
            rcases hlift_some (FinRunFrom.cons hmem₂ hrest₂) hfacc (List.cons_ne_nil a₂ u₂) with
              ⟨trsR, hrunR, hpiR⟩
            refine ⟨⟨none, a, vec0 v, some q₁⟩ :: trsR,
              FinRunFrom.cons (Or.inl (Or.inl (Or.inr ⟨⟨A.init, a, v, q₁⟩, ⟨hmem, rfl⟩, rfl⟩)))
                hrunR, ?_⟩
            rw [parikhImage_cons, hpiR, parikhImage_cons]
            ext i
            refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
              simp [vec0, vec1, Fin.append_left, Fin.append_right]
      rcases hlift_top with ⟨trsR, hrunR, hpiR⟩
      rcases hfromRaw hrunR (digraphReaches_refl _ _) (digraphReaches_refl _ _)
        q₀_sub.2 q₀_sub.2 with ⟨trs', hrun', hpi'⟩
      refine ⟨q₀', trs', hrun', rfl, ?_⟩
      rw [hpi', hpiR]
      exact (mem_setVecConcat_iff).mpr ⟨parikhImage trsA, hpiA, fun _ ↦ 1, rfl, rfl⟩
  have hlang_sdiff : AIO.language - 1 = A.language - 1 := by
    rw [hlang_eq]
    ext w
    change (w ∈ A.language ∧ w ≠ []) ∧ w ≠ [] ↔ w ∈ A.language ∧ w ≠ []
    tauto
  exact ⟨Fin nQ, inferInstance, AIO, rfl, hlang_eq, hlang_sdiff, hsingleSCC, hbit', htgt_bit⟩

/-- Remark after Lemma 5.1 (`main.tex:629`): an IO-normalized PA `AIO` with indicator counter at
coordinate `Fin.natAdd d 0` recognizes `(A.language)^ω` as an SPBA. -/
theorem spbaLanguage_of_ioNormalized {Q α : Type*} [Inhabited α] {d : ℕ}
    (AIO : ParikhAutomaton Q α (d + 1)) (L : Language α)
    (hacc : AIO.accept = {AIO.init})
    (hlang : AIO.language = L - 1)
    (hbit : ∀ t ∈ AIO.transitions,
      (t.dst = AIO.init → t.vec (Fin.natAdd d 0) = 1) ∧
      (t.dst ≠ AIO.init → t.vec (Fin.natAdd d 0) = 0))
    (htgt : ∀ v ∈ AIO.target, v (Fin.natAdd d 0) = 1) :
    AIO.spbaLanguage = L^ω := by
  apply ωLanguage.mem_ext
  intro w
  rw [ParikhAutomaton.mem_spbaLanguage_iff]
  simp_rw [ParikhAutomaton.spbaAccepts_iff]
  rw [ωLanguage.omegaPow_def, ωLanguage.mem_def]
  constructor
  · rintro ⟨r, hrun, k, hk0, hkmono, hkacc, hkpi⟩
    refine ⟨w.toSegs k, ωSequence.strictMono_flatten hkmono hk0 w, fun m ↦ ?_⟩
    have hlt : k m < k (m + 1) := hkmono (Nat.lt_succ_self m)
    have hstart : runState r (k m) = AIO.init := by
      cases m with
      | zero => rw [hk0]; exact hrun.runState_zero
      | succ m =>
        have hpos : 0 < k (m + 1) := by
          have := hkmono (Nat.succ_pos m); rw [hk0] at this; exact this
        have hm := (hkacc (k (m + 1)) hpos).mpr ⟨m, rfl⟩
        rw [hacc] at hm; exact hm
    have hend : runState r (k (m + 1)) = AIO.init := by
      have hpos : 0 < k (m + 1) := by
        have := hkmono (Nat.succ_pos m); rw [hk0] at this; exact this
      have hm := (hkacc (k (m + 1)) hpos).mpr ⟨m, rfl⟩
      rw [hacc] at hm; exact hm
    have hfin := hrun.extract_finRunFrom (le_of_lt hlt)
    rw [hstart, hend] at hfin
    have hmem : w.toSegs k m ∈ AIO.language := by
      rw [ParikhAutomaton.mem_language_iff]
      exact ⟨AIO.init, r.extract (k m) (k (m + 1)), hfin, by rw [hacc]; rfl, hkpi m⟩
    rw [hlang] at hmem
    exact hmem
  · rintro ⟨ws, rfl, hws⟩
    have hpos : ∀ m, 0 < (ws m).length := fun m ↦ List.length_pos_of_ne_nil (hws m).2
    have hrun_ex : ∀ m, ∃ trs, FinRunFrom AIO.transitions AIO.init AIO.init (ws m) trs ∧
        parikhImage trs ∈ AIO.target := by
      intro m
      have hm : ws m ∈ AIO.language := hlang.symm ▸ hws m
      rw [ParikhAutomaton.mem_language_iff] at hm
      rcases hm with ⟨q, trs, hfin, hq, hpi⟩
      rw [hacc] at hq
      have hqq : q = AIO.init := hq
      subst hqq
      exact ⟨trs, hfin, hpi⟩
    let trs : ωSequence (List (LabeledTransition Q α (d + 1))) :=
      ⟨fun m ↦ Classical.choose (hrun_ex m)⟩
    have htrs_run : ∀ m, FinRunFrom AIO.transitions AIO.init AIO.init (ws m) (trs m) :=
      fun m ↦ (Classical.choose_spec (hrun_ex m)).1
    have htrs_pi : ∀ m, parikhImage (trs m) ∈ AIO.target :=
      fun m ↦ (Classical.choose_spec (hrun_ex m)).2
    rcases glue_finRuns_omega htrs_run hpos with ⟨r, horun, hext, hstate, hget⟩
    have hmono := ωSequence.cumLen_strictMono hpos
    refine ⟨r, horun, ws.cumLen, rfl, hmono, fun i hipos ↦ ?_, fun m ↦ ?_⟩
    · rw [hacc]
      constructor
      · intro hst
        let m := Nat.segment ws.cumLen (i - 1)
        have hlo : ws.cumLen m ≤ i - 1 := Nat.segment_lower_bound hmono rfl (i - 1)
        have hhi : i - 1 < ws.cumLen (m + 1) := Nat.segment_upper_bound hmono rfl (i - 1)
        have hidx : i - 1 - ws.cumLen m < (trs m).length := by
          rw [(htrs_run m).length_eq]; rw [ωSequence.cumLen_succ] at hhi; omega
        have hrm : r (i - 1) = (trs m)[i - 1 - ws.cumLen m] := by
          have := hget m (i - 1 - ws.cumLen m) hidx
          rwa [Nat.add_sub_of_le hlo] at this
        have hdst : (trs m)[i - 1 - ws.cumLen m].dst = AIO.init := by
          rw [← hrm, horun.chain (i - 1), show i - 1 + 1 = i by omega]
          exact hst
        rcases finRun_unique_entry_of_bit (htrs_run m) (Fin.natAdd d 0) hbit
          (htgt _ (htrs_pi m)) with ⟨_, huniq⟩
        have hlast := (huniq (i - 1 - ws.cumLen m) hidx).mp hdst
        rw [(htrs_run m).length_eq] at hlast
        have hpos_m := hpos m
        refine ⟨m, ?_⟩
        rw [ωSequence.cumLen_succ]
        omega
      · rintro ⟨m, rfl⟩
        exact hstate (m + 1)
    · rw [hext m]
      exact htrs_pi m

/-! ### Corollary 5.1 (`main.tex:666-668`) and Theorem 5.1 (`thm:lpapa`) -/

/-- Any SPBA-accepting run of an automaton with `HasLeafAccepting` visits only a single
accepting state throughout the entire run (and can never visit any other accepting state). -/
theorem single_accept_of_hasLeafAccepting {Q α : Type*} {d : ℕ}
    {A : ParikhAutomaton Q α d} (hleaf : A.HasLeafAccepting)
    {w : ωSequence α} {r : ωSequence (LabeledTransition Q α d)}
    (hrun : OmegaRun A.transitions A.init w r)
    {i j : ℕ} (hij : i ≤ j) (hi : runState r i ∈ A.accept) (hj : runState r j ∈ A.accept) :
    runState r i = runState r j := by
  rw [ParikhAutomaton.hasLeafAccepting_iff] at hleaf
  have hreach : DigraphReaches A.underlyingDigraph (runState r i) (runState r j) := by
    rw [A.underlyingDigraph_eq]
    exact (hrun.extract_finRunFrom hij).reaches
  have hsame : DigraphSameSCC A.underlyingDigraph (runState r i) (runState r j) :=
    digraphIsLeafSCC_reaches_closed (hleaf.1 _ hi) hreach
  exact hleaf.2 _ hi _ hj (digraphToSCC_eq_iff.mpr hsame)

/-- **Corollary 5.1** (`main.tex:666-668`): if an SPBA `𝒜` has accepting states only in leaves
of its condensation with at most one accepting state per leaf, then
`S_ω(𝒜) = ⋃_{f ∈ F} S_ω(Q, Σ, q₀, Δ, {f}, C)`. -/
theorem spbaLanguage_eq_iSup_singleton_of_hasLeafAccepting {Q α : Type*} {d : ℕ}
    {A : ParikhAutomaton Q α d} (hleaf : A.HasLeafAccepting) :
    A.spbaLanguage =
      ⨆ f : { q // q ∈ A.accept }, { A with accept := {f.1} }.spbaLanguage := by
  apply ωLanguage.mem_ext
  intro w
  rw [ParikhAutomaton.mem_spbaLanguage_iff, ωLanguage.mem_iSup]
  simp_rw [ParikhAutomaton.mem_spbaLanguage_iff, ParikhAutomaton.spbaAccepts_iff]
  constructor
  · rintro ⟨r, hrun, k, hk0, hkmono, hkacc, hkpi⟩
    have hk1pos : 0 < k 1 := by have := hkmono (Nat.succ_pos 0); rw [hk0] at this; exact this
    have hf : runState r (k 1) ∈ A.accept := (hkacc (k 1) hk1pos).mpr ⟨0, rfl⟩
    refine ⟨⟨runState r (k 1), hf⟩, r, hrun, k, hk0, hkmono, fun i hipos ↦ ?_, hkpi⟩
    constructor
    · intro hif
      have hif' : runState r i = runState r (k 1) := hif
      exact (hkacc i hipos).mp (hif'.symm ▸ hf)
    · rintro ⟨m, rfl⟩
      have hmpos : 0 < k (m + 1) := by have := hkmono (Nat.succ_pos m); rw [hk0] at this; exact this
      have hmacc : runState r (k (m + 1)) ∈ A.accept := (hkacc _ hmpos).mpr ⟨m, rfl⟩
      have hle : k 1 ≤ k (m + 1) := hkmono.monotone (Nat.succ_le_succ (Nat.zero_le m))
      exact (single_accept_of_hasLeafAccepting hleaf hrun hle hf hmacc).symm
  · rintro ⟨⟨f, hf⟩, r, hrun, k, hk0, hkmono, hkacc, hkpi⟩
    refine ⟨r, hrun, k, hk0, hkmono, fun i hipos ↦ ?_, hkpi⟩
    constructor
    · intro hiacc
      -- Since `k` is strictly increasing, some `k (m + 1) ≥ i` visits `f`
      have hle : i ≤ k (i + 1) := le_trans (Nat.le_succ i) (hkmono.id_le (i + 1))
      have hfm : runState r (k (i + 1)) = f :=
        (hkacc (k (i + 1)) (by omega)).mpr ⟨i, rfl⟩
      have heq : runState r i = f := by
        have := single_accept_of_hasLeafAccepting hleaf hrun hle hiacc (hfm.symm ▸ hf)
        rwa [hfm] at this
      exact (hkacc i hipos).mp heq
    · intro hm
      have hif : runState r i = f := (hkacc i hipos).mpr hm
      exact hif.symm ▸ hf

/-- Direction `(2) ⇒ (1)` of **Theorem 5.1** (`thm:lpapa`, `main.tex:639-663`). -/
theorem isLPAPA_of_hasLeafAccepting {Q : Type} {α : Type*} [Finite Q] [Inhabited α] {d : ℕ}
    {A : ParikhAutomaton Q α d} (hleaf : A.HasLeafAccepting) :
    IsLPAPA A.spbaLanguage := by
  classical
  let I := { q // q ∈ A.accept }
  have hIfin : Finite I := inferInstance
  let nI := Nat.card I
  let eI : Fin nI ≃ I := (Finite.equivFin I).symm
  let liftF (f : Q) (t : LabeledTransition Q α d) : LabeledTransition Q α (d + 1) :=
    ⟨t.src, t.sym, Fin.append t.vec (fun _ : Fin 1 ↦ if t.dst = f then 1 else 0), t.dst⟩
  let ΔF (f : Q) : Set (LabeledTransition Q α (d + 1)) := liftF f '' A.transitions
  let targetF : Set (Fin (d + 1) → ℕ) := setVecConcat A.target {fun _ : Fin 1 ↦ 1}
  have htargetF_sl : IsSemilinearSet targetF :=
    isSemilinearSet_setVecConcat A.semilinear_target (IsSemilinearSet.singleton _)
  let Af (f : Q) : ParikhAutomaton Q α (d + 1) := {
    init := A.init
    transitions := ΔF f
    finite_transitions := A.finite_transitions.image (liftF f)
    accept := {f}
    target := targetF
    semilinear_target := htargetF_sl
  }
  let Aff (f : Q) : ParikhAutomaton Q α (d + 1) := {
    init := f
    transitions := ΔF f
    finite_transitions := A.finite_transitions.image (liftF f)
    accept := {f}
    target := targetF
    semilinear_target := htargetF_sl
  }
  have hbitF : ∀ f, ∀ t ∈ ΔF f,
      (t.dst = f → t.vec (Fin.natAdd d 0) = 1) ∧
      (t.dst ≠ f → t.vec (Fin.natAdd d 0) = 0) := by
    rintro f _ ⟨t, _, rfl⟩
    constructor
    · intro h
      have h' : t.dst = f := h
      simp [liftF, Fin.append_right, h']
    · intro h
      have h' : t.dst ≠ f := h
      simp [liftF, Fin.append_right, h']
  have hlift_run : ∀ f {p q : Q} {u : List α} {trs : List (LabeledTransition Q α d)},
      FinRunFrom A.transitions p q u trs →
      FinRunFrom (ΔF f) p q u (trs.map (liftF f)) := by
    intro f p q u trs h
    induction h with
    | nil p => exact FinRunFrom.nil p
    | cons hmem _ ih => exact FinRunFrom.cons ⟨_, hmem, rfl⟩ ih
  let projF (t : LabeledTransition Q α (d + 1)) : LabeledTransition Q α d :=
    ⟨t.src, t.sym, fun j ↦ t.vec (Fin.castAdd 1 j), t.dst⟩
  have hproj_run : ∀ f {p q : Q} {u : List α} {trs : List (LabeledTransition Q α (d + 1))},
      FinRunFrom (ΔF f) p q u trs →
      FinRunFrom A.transitions p q u (trs.map projF) ∧
        ∀ j : Fin d, parikhImage (trs.map projF) j = parikhImage trs (Fin.castAdd 1 j) := by
    intro f p q u trs h
    induction h with
    | nil p => exact ⟨FinRunFrom.nil p, fun _ ↦ rfl⟩
    | @cons p₁ q₁ r₁ a v u' trs' hmem hrest ih =>
      rcases hmem with ⟨t₀, ht₀, hteq⟩
      cases t₀ with | mk s b u₀ d' =>
      simp only [liftF, LabeledTransition.mk.injEq] at hteq
      rcases hteq with ⟨rfl, rfl, rfl, rfl⟩
      have ht' : projF ⟨s, b, Fin.append u₀ (fun _ ↦ if d' = f then 1 else 0), d'⟩ =
          ⟨s, b, u₀, d'⟩ := by
        ext <;> simp [projF, Fin.append_left]
      refine ⟨?_, fun j ↦ ?_⟩
      · rw [List.map_cons, ht']
        exact FinRunFrom.cons ht₀ ih.1
      · simp [parikhImage_cons, projF, ih.2 j]
  have hpi_lift_left : ∀ f (trs : List (LabeledTransition Q α d)) (j : Fin d),
      parikhImage (trs.map (liftF f)) (Fin.castAdd 1 j) = parikhImage trs j := by
    intro f trs j
    induction trs with
    | nil => rfl
    | cons t ts ih => simp [liftF, Fin.append_left, ih]
  rw [isLPAPA_iff, isBuchiForm_iff]
  refine ⟨nI, fun i ↦ (Af (eI i).1).language, fun i ↦ (Aff (eI i).1).language,
    fun i ↦ ⟨(isParikhRecognizable_iff _).mpr ⟨Q, ‹Finite Q›, d + 1, Af (eI i).1, rfl⟩,
      (isParikhRecognizable_iff _).mpr ⟨Q, ‹Finite Q›, d + 1, Aff (eI i).1, rfl⟩⟩, ?_⟩
  apply ωLanguage.mem_ext
  intro w
  rw [ParikhAutomaton.mem_spbaLanguage_iff, ωLanguage.mem_iSup]
  simp_rw [ParikhAutomaton.spbaAccepts_iff, ωLanguage.hmul_def, ωLanguage.mem_def,
    ωLanguage.omegaPow_def]
  constructor
  · rintro ⟨r, hrun, k, hk0, hkmono, hkacc, hkpi⟩
    have hk1pos : 0 < k 1 := by have := hkmono (Nat.succ_pos 0); rw [hk0] at this; exact this
    have hfacc : runState r (k 1) ∈ A.accept := (hkacc (k 1) hk1pos).mpr ⟨0, rfl⟩
    let f : I := ⟨runState r (k 1), hfacc⟩
    have hall_f : ∀ m, runState r (k (m + 1)) = f.1 := by
      intro m
      have hmpos : 0 < k (m + 1) := by have := hkmono (Nat.succ_pos m); rw [hk0] at this; exact this
      have hmacc : runState r (k (m + 1)) ∈ A.accept := (hkacc _ hmpos).mpr ⟨m, rfl⟩
      have hle : k 1 ≤ k (m + 1) := hkmono.monotone (Nat.succ_le_succ (Nat.zero_le m))
      exact (single_accept_of_hasLeafAccepting hleaf hrun hle hfacc hmacc).symm
    refine ⟨eI.symm f, w.extract 0 (k 1), ?_, w.drop (k 1), ?_, ωSequence.append_extract_drop⟩
    · simp only [Equiv.apply_symm_apply]
      change w.extract 0 (k 1) ∈ (Af f.1).language
      rw [ParikhAutomaton.mem_language_iff]
      have hfin0 : FinRunFrom A.transitions A.init f.1 (w.extract 0 (k 1)) (r.extract 0 (k 1)) := by
        have h := hrun.extract_finRunFrom (Nat.zero_le (k 1))
        rwa [hrun.runState_zero] at h
      refine ⟨f.1, (r.extract 0 (k 1)).map (liftF f.1), hlift_run f.1 hfin0, rfl, ?_⟩
      have hbit1 : parikhImage ((r.extract 0 (k 1)).map (liftF f.1)) (Fin.natAdd d 0) = 1 := by
        refine parikhImage_bit_eq_one_of_unique_entry (hlift_run f.1 hfin0) (Fin.natAdd d 0)
          (hbitF f.1) (by simp [length_extract]; omega) fun i hi hdst ↦ ?_
        have hi' : i < k 1 := by simpa [length_extract] using hi
        have hdst' : (r i).dst = f.1 := by
          simpa [List.getElem_map, get_extract (show i < k 1 - 0 by omega), liftF] using hdst
        have hst : runState r (i + 1) ∈ A.accept := by
          rw [runState_apply, ← hrun.chain i, hdst']; exact f.2
        rcases (hkacc (i + 1) (Nat.succ_pos i)).mp hst with ⟨m, hm⟩
        have hge : k 1 ≤ k (m + 1) := hkmono.monotone (Nat.succ_le_succ (Nat.zero_le m))
        simp only [List.length_map, length_extract, Nat.sub_zero]
        omega
      refine (mem_setVecConcat_iff).mpr
        ⟨parikhImage (r.extract 0 (k 1)), by simpa [hk0] using hkpi 0, fun _ ↦ 1, rfl, ?_⟩
      ext c
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) c
      · rw [Fin.append_left, hpi_lift_left]
      · fin_cases j; rw [Fin.append_right]; exact hbit1
    · simp only [Equiv.apply_symm_apply]
      let k' : ℕ → ℕ := fun m ↦ k (m + 1) - k 1
      have hk'0 : k' 0 = 0 := Nat.sub_self _
      have hk'mono : StrictMono k' := by
        intro a b hab
        have h1 : k 1 ≤ k (a + 1) := hkmono.monotone (Nat.succ_le_succ (Nat.zero_le a))
        have h2 : k (a + 1) < k (b + 1) := hkmono (Nat.succ_lt_succ hab)
        dsimp [k']; omega
      refine ⟨(w.drop (k 1)).toSegs k', ωSequence.strictMono_flatten hk'mono hk'0 _, fun m ↦ ?_⟩
      have hseg_eq : (w.drop (k 1)).toSegs k' m = w.extract (k (m + 1)) (k (m + 2)) := by
        rw [ωSequence.toSegs_def, ωSequence.extract_drop]
        have h1 : k 1 ≤ k (m + 1) := hkmono.monotone (Nat.succ_le_succ (Nat.zero_le m))
        have h2 : k 1 ≤ k (m + 2) := hkmono.monotone (Nat.succ_le_succ (Nat.zero_le (m + 1)))
        simp only [k', Nat.add_sub_of_le h1, Nat.add_sub_of_le h2]
      rw [hseg_eq]
      have hlt : k (m + 1) < k (m + 2) := hkmono (Nat.lt_succ_self (m + 1))
      refine ⟨?_, ?_⟩
      · change w.extract (k (m + 1)) (k (m + 2)) ∈ (Aff f.1).language
        rw [ParikhAutomaton.mem_language_iff]
        have hfinm : FinRunFrom A.transitions f.1 f.1
            (w.extract (k (m + 1)) (k (m + 2))) (r.extract (k (m + 1)) (k (m + 2))) := by
          have h := hrun.extract_finRunFrom (le_of_lt hlt)
          rwa [hall_f m, hall_f (m + 1)] at h
        refine ⟨f.1, (r.extract (k (m + 1)) (k (m + 2))).map (liftF f.1),
          hlift_run f.1 hfinm, rfl, ?_⟩
        have hbit1 : parikhImage ((r.extract (k (m + 1)) (k (m + 2))).map (liftF f.1))
            (Fin.natAdd d 0) = 1 := by
          refine parikhImage_bit_eq_one_of_unique_entry (hlift_run f.1 hfinm) (Fin.natAdd d 0)
            (hbitF f.1) (by simp [length_extract]; omega) fun i hi hdst ↦ ?_
          have hi' : i < k (m + 2) - k (m + 1) := by simpa [length_extract] using hi
          have hdst' : (r (k (m + 1) + i)).dst = f.1 := by
            simpa [List.getElem_map, get_extract hi', liftF] using hdst
          have hst : runState r (k (m + 1) + i + 1) ∈ A.accept := by
            rw [runState_apply, ← hrun.chain (k (m + 1) + i), hdst']; exact f.2
          rcases (hkacc _ (Nat.succ_pos _)).mp hst with ⟨m', hm'⟩
          have hgt : m < m' := by
            by_contra hle'
            have := hkmono.monotone (show m' + 1 ≤ m + 1 by omega)
            omega
          have hge : k (m + 2) ≤ k (m' + 1) := hkmono.monotone (show m + 2 ≤ m' + 1 by omega)
          simp only [List.length_map, length_extract]
          omega
        refine (mem_setVecConcat_iff).mpr
          ⟨parikhImage (r.extract (k (m + 1)) (k (m + 2))), hkpi (m + 1), fun _ ↦ 1, rfl, ?_⟩
        ext c
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) c
        · rw [Fin.append_left, hpi_lift_left]
        · fin_cases j; rw [Fin.append_right]; exact hbit1
      · intro hemp
        have hlen := congrArg List.length hemp
        simp [length_extract] at hlen
        omega
  · rintro ⟨idx, u, hu, _, ⟨ws, rfl, hws⟩, rfl⟩
    let f : I := eI idx
    change u ∈ (Af f.1).language at hu
    rw [ParikhAutomaton.mem_language_iff] at hu
    rcases hu with ⟨q₀, trs₀', hrun₀', hq₀, hpi₀'⟩
    have hq₀f : q₀ = f.1 := hq₀
    subst hq₀f
    rcases (mem_setVecConcat_iff).mp hpi₀' with ⟨v₀, hv₀, c₀, hc₀, hveq₀⟩
    have hbit₀ : parikhImage trs₀' (Fin.natAdd d 0) = 1 := by
      have hc₀' : c₀ = fun _ : Fin 1 ↦ 1 := hc₀
      subst hc₀'; rw [hveq₀, Fin.append_right]
    rcases finRun_unique_entry_of_bit hrun₀' (Fin.natAdd d 0) (hbitF f.1) hbit₀ with
      ⟨hpos₀, huniq₀⟩
    rcases hproj_run f.1 hrun₀' with ⟨hrun₀, hpi₀_eq⟩
    let trs₀ := trs₀'.map projF
    have hpi₀_mem : parikhImage trs₀ ∈ A.target := by
      have heq : parikhImage trs₀ = v₀ := by
        ext j; rw [hpi₀_eq j, hveq₀, Fin.append_left]
      exact heq.symm ▸ hv₀
    have hpos_ws : ∀ m, 0 < (ws m).length := fun m ↦ List.length_pos_of_ne_nil (hws m).2
    have hseg_ex : ∀ m, ∃ trs : List (LabeledTransition Q α d),
        FinRunFrom A.transitions f.1 f.1 (ws m) trs ∧
        parikhImage trs ∈ A.target ∧
        (∀ (i : ℕ) (hi : i < trs.length), trs[i].dst = f.1 ↔ i = trs.length - 1) := by
      intro m
      have hm : ws m ∈ (Aff f.1).language := (hws m).1
      rw [ParikhAutomaton.mem_language_iff] at hm
      rcases hm with ⟨q, trs', hrun', hq, hpi'⟩
      have hqf : q = f.1 := hq
      subst hqf
      rcases (mem_setVecConcat_iff).mp hpi' with ⟨v, hv, c, hc, hveq⟩
      have hbitm : parikhImage trs' (Fin.natAdd d 0) = 1 := by
        have hc' : c = fun _ : Fin 1 ↦ 1 := hc
        subst hc'; rw [hveq, Fin.append_right]
      rcases finRun_unique_entry_of_bit hrun' (Fin.natAdd d 0) (hbitF f.1) hbitm with
        ⟨_, huniqm⟩
      rcases hproj_run f.1 hrun' with ⟨hrunm, hpim_eq⟩
      refine ⟨trs'.map projF, hrunm, ?_, fun i hi ↦ ?_⟩
      · have heq : parikhImage (trs'.map projF) = v := by
          ext j; rw [hpim_eq j, hveq, Fin.append_left]
        exact heq.symm ▸ hv
      · have hi' : i < trs'.length := by simpa using hi
        simpa [List.getElem_map, projF] using huniqm i hi'
    let trs : ωSequence (List (LabeledTransition Q α d)) :=
      ⟨fun m ↦ Classical.choose (hseg_ex m)⟩
    have htrs_run : ∀ m, FinRunFrom A.transitions f.1 f.1 (ws m) (trs m) :=
      fun m ↦ (Classical.choose_spec (hseg_ex m)).1
    have htrs_pi : ∀ m, parikhImage (trs m) ∈ A.target :=
      fun m ↦ (Classical.choose_spec (hseg_ex m)).2.1
    have htrs_uniq : ∀ m (i : ℕ) (hi : i < (trs m).length),
        (trs m)[i].dst = f.1 ↔ i = (trs m).length - 1 :=
      fun m ↦ (Classical.choose_spec (hseg_ex m)).2.2
    rcases glue_finRuns_omega htrs_run hpos_ws with ⟨rTail, hrTail, hextTail, hstateTail, hgetTail⟩
    let r := trs₀ ++ω rTail
    have hr : OmegaRun A.transitions A.init (u ++ω ws.flatten) r :=
      hrun₀.prepend_omegaRun hrTail
    have hlen₀_pos : 0 < trs₀.length := by simpa [trs₀] using hpos₀
    let k : ℕ → ℕ := fun m ↦ match m with
      | 0 => 0
      | m + 1 => trs₀.length + ws.cumLen m
    have hkmono : StrictMono k := by
      have hcum_mono := ωSequence.cumLen_strictMono hpos_ws
      refine strictMono_nat_of_lt_succ fun m ↦ ?_
      cases m with
      | zero => simp [k, hlen₀_pos]
      | succ m =>
        simp only [k, Nat.add_lt_add_iff_left]
        exact hcum_mono (Nat.lt_succ_self m)
    -- Any visit to A.accept in `r` must actually be `f.1` (by `HasLeafAccepting`)
    have hacc_eq_f : ∀ i, runState r i ∈ A.accept → runState r i = f.1 := by
      intro i hiacc
      have hle : i ≤ k (i + 1) := le_trans (Nat.le_succ i) (hkmono.id_le (i + 1))
      have hfk : runState r (k (i + 1)) = f.1 := by
        change ((trs₀ ++ω rTail) (trs₀.length + ws.cumLen i)).src = f.1
        have hget : (trs₀ ++ω rTail) (trs₀.length + ws.cumLen i) = rTail (ws.cumLen i) := by
          rw [ωSequence.get_append_right]
        rw [hget]
        exact hstateTail i
      have := single_accept_of_hasLeafAccepting hleaf hr hle hiacc (hfk.symm ▸ f.2)
      rwa [hfk] at this
    refine ⟨r, hr, k, rfl, hkmono, fun i hipos ↦ ?_, fun m ↦ ?_⟩
    · constructor
      · intro hiacc
        have hif : runState r i = f.1 := hacc_eq_f i hiacc
        by_cases hlt : i ≤ trs₀.length
        · have hidx : i - 1 < trs₀.length := by omega
          have hget : r (i - 1) = trs₀[i - 1] :=
            ωSequence.get_append_left (i - 1) trs₀ rTail hidx
          have hdst : trs₀[i - 1].dst = f.1 := by
            rw [← hget, hr.chain (i - 1), show i - 1 + 1 = i by omega]
            exact hif
          have hidx' : i - 1 < trs₀'.length := by simpa [trs₀] using hidx
          have hdst' : trs₀'[i - 1].dst = f.1 := by
            simpa [trs₀, List.getElem_map, projF] using hdst
          have hlast := (huniq₀ (i - 1) hidx').mp hdst'
          refine ⟨0, ?_⟩
          simp only [k, ωSequence.cumLen_zero, Nat.add_zero, trs₀, List.length_map]
          omega
        · have hge : trs₀.length < i := by omega
          let t := i - 1 - trs₀.length
          let m := Nat.segment ws.cumLen t
          have hcum_mono := ωSequence.cumLen_strictMono hpos_ws
          have hlo : ws.cumLen m ≤ t := Nat.segment_lower_bound hcum_mono rfl t
          have hhi : t < ws.cumLen (m + 1) := Nat.segment_upper_bound hcum_mono rfl t
          have hidx : t - ws.cumLen m < (trs m).length := by
            rw [(htrs_run m).length_eq]; rw [ωSequence.cumLen_succ] at hhi; omega
          have hrm : r (i - 1) = (trs m)[t - ws.cumLen m] := by
            have h1 : (trs₀ ++ω rTail) (i - 1) = rTail t :=
              ωSequence.get_append_right' (xl := trs₀) (xs := rTail) (by omega)
            have h2 := hgetTail m (t - ws.cumLen m) hidx
            rw [Nat.add_sub_of_le hlo] at h2
            exact h1.trans h2
          have hdst : (trs m)[t - ws.cumLen m].dst = f.1 := by
            rw [← hrm, hr.chain (i - 1), show i - 1 + 1 = i by omega]
            exact hif
          have hlast := (htrs_uniq m (t - ws.cumLen m) hidx).mp hdst
          rw [(htrs_run m).length_eq] at hlast
          have hpos_m := hpos_ws m
          dsimp only [t] at hlast hlo hhi
          refine ⟨m + 1, ?_⟩
          simp only [k, ωSequence.cumLen_succ]
          omega
      · rintro ⟨m, rfl⟩
        change ((trs₀ ++ω rTail) (trs₀.length + ws.cumLen m)).src ∈ A.accept
        rw [ωSequence.get_append_right, ← runState_apply, hstateTail m]
        exact f.2
    · cases m with
      | zero =>
        simp only [k, ωSequence.cumLen_zero, Nat.add_zero]
        have hext : r.extract 0 trs₀.length = trs₀ := by
          rw [extract_append_zero_right le_rfl, Nat.sub_self, extract_eq_nil, List.append_nil]
        rw [hext]
        exact hpi₀_mem
      | succ m =>
        simp only [k]
        have hext : r.extract (trs₀.length + ws.cumLen m) (trs₀.length + ws.cumLen (m + 1)) =
            trs m := by
          rw [extract_append_right_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
          exact hextTail m
        rw [hext]
        exact htrs_pi m

end Papers.arxiv_2302_04087

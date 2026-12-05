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

public import Papers.arxiv_2302_04087.LRegPAForward

import Cslib.Foundations.Data.OmegaSequence.Flatten
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# Section 5 (Part 3b): Sharp Characterization of `𝓛_{Reg, PA}^ω` (Theorem 5.2)

This module proves direction `(2) ⇒ (1)` (`buchiForm_of_multiInit`) and combines it with
`multiInit_of_isLRegPA` to establish **Theorem 5.2 (sharp repair)** (`lregpa_characterization`,
`main.tex:672-683`): an ω-language over a finite inhabited alphabet belongs to `𝓛_{Reg, PA}^ω`
if and only if it is recognized by a multi-initial-state SPBA satisfying
`HasUniqueLeafEntryOrInit` and `HasLeafOnlyNonzeroVec`.

It also provides reusable finite/ω-language helpers (`ωSequence_append_append`,
`flatten_const_singleton`, `const_mem_omegaPow`, `isParikhRecognizable_an_bn`,
`isParikhRecognizable_singleton_letter`) used in `LRegPACounterexamples.lean` and
`Separations.lean`.
-/

public section

namespace Papers.arxiv_2302_04087

open Filter Set Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Automata
open scoped Pointwise

/-! ### Direction `(2) ⇒ (1)` for multi-initial-state SPBAs -/

/-- Structural decomposition for direction `(2) ⇒ (1)` of Theorem 5.2: every multi-initial-state
SPBA satisfying `HasUniqueLeafEntryOrInit` and `HasLeafOnlyNonzeroVec` decomposes as a finite
union `⨆ i, U i * (V i)^ω` with `U i` regular and `V i` Parikh-recognizable; moreover, if no
initial state lies in a leaf SCC, then `[] ∉ U i` for every `i`. -/
theorem buchiForm_of_multiInit {Q α : Type*} [Finite Q] [Inhabited α] {d : ℕ}
    (A : MultiInitParikhAutomaton Q α d) (hU : A.HasUniqueLeafEntryOrInit)
    (hLV : A.HasLeafOnlyNonzeroVec) :
    ∃ (n : ℕ) (U V : Fin n → Language α),
      (∀ i, (U i).IsRegular ∧ IsParikhRecognizable (V i)) ∧
      ((∀ q ∈ A.init,
          ¬ DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph q)) →
        ∀ i, [] ∉ U i) ∧
      A.spbaLanguage = ⨆ i, U i * (V i)^ω := by
  classical
  rw [MultiInitParikhAutomaton.hasUniqueLeafEntryOrInit_iff] at hU
  rw [MultiInitParikhAutomaton.hasLeafOnlyNonzeroVec_iff] at hLV
  -- Reindex `Q` into `Type 0` via `Fin` so `NA.FinAcc` and `ParikhAutomaton` live in `Type 0`
  let nQ := Nat.card Q
  let eQ : Q ≃ Fin nQ := Finite.equivFin Q
  let isLeaf (q : Q) : Prop :=
    DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph q)
  -- For each `f : Q`, define regular prefix language `U_f` and PA loop language `V_f`
  let Bf (f : Q) : NA.FinAcc (Fin nQ) α := {
    Tr := fun p a q ↦ ¬ isLeaf (eQ.symm p) ∧ (¬ isLeaf (eQ.symm q) ∨ eQ.symm q = f) ∧
      ∃ v, ⟨eQ.symm p, a, v, eQ.symm q⟩ ∈ A.transitions
    start := eQ '' (A.init ∩ { q | ¬ isLeaf q ∨ q = f })
    accept := {eQ f}
  }
  let Uf (f : Q) : Language α :=
    if (0 : Fin d → ℕ) ∈ A.target then Acceptor.language (Bf f)
    else if f ∈ A.init then 1 else 0
  have hUf_reg : ∀ f : Q, (Uf f).IsRegular := by
    intro f; dsimp only [Uf]
    split_ifs
    · exact Cslib.Language.IsRegular.iff_nfa.mpr ⟨Fin nQ, inferInstance, Bf f, rfl⟩
    · exact Cslib.Language.IsRegular.one
    · exact Cslib.Language.IsRegular.zero
  let addBit (f : Q) (t : LabeledTransition Q α d) : LabeledTransition (Fin nQ) α (d + 1) :=
    ⟨eQ t.src, t.sym, Fin.append t.vec (fun _ : Fin 1 ↦ if t.dst = f then 1 else 0), eQ t.dst⟩
  let Aff (f : Q) : ParikhAutomaton (Fin nQ) α (d + 1) := {
    init := eQ f
    transitions := addBit f '' A.transitions
    finite_transitions := A.finite_transitions.image (addBit f)
    accept := {eQ f}
    target := setVecConcat A.target {fun _ : Fin 1 ↦ 1}
    semilinear_target :=
      isSemilinearSet_setVecConcat A.semilinear_target (IsSemilinearSet.singleton _)
  }
  have hAff_bit : ∀ f (t : LabeledTransition (Fin nQ) α (d + 1)), t ∈ (Aff f).transitions →
      (t.dst = eQ f → t.vec (Fin.natAdd d 0) = 1) ∧
      (t.dst ≠ eQ f → t.vec (Fin.natAdd d 0) = 0) := by
    rintro f _ ⟨t₀, _, rfl⟩
    simp only [addBit, Fin.append_right, Equiv.apply_eq_iff_eq]
    exact ⟨fun h ↦ by simp [h],
      fun h ↦ by simp [show t₀.dst ≠ f from fun heq ↦ h (congrArg eQ heq)]⟩
  -- Lift a `FinRunFrom` in `A` from `f` to `f` (`f ∈ accept`) with no earlier `f` visits to `Aff f`
  have hrun_to_Aff : ∀ {f : Q} {w : List α} {trs : List (LabeledTransition Q α d)},
      FinRunFrom A.transitions f f w trs → 0 < trs.length →
      (∀ (i : ℕ) (hi : i < trs.length), trs[i].dst = f → i = trs.length - 1) →
      parikhImage trs ∈ A.target → w ∈ (Aff f).language ∧ w ≠ [] := by
    intro f w trs hrun hpos huniq hpi
    have hlift : ∀ {p q : Q} {w' : List α} {ts : List (LabeledTransition Q α d)},
        FinRunFrom A.transitions p q w' ts →
        FinRunFrom (Aff f).transitions (eQ p) (eQ q) w' (ts.map (addBit f)) := by
      intro p q w' ts h
      induction h with
      | nil p => exact FinRunFrom.nil (eQ p)
      | cons hm _ ih => exact FinRunFrom.cons ⟨_, hm, rfl⟩ ih
    have hrun' := hlift hrun
    have hpi' : parikhImage (trs.map (addBit f)) =
        Fin.append (parikhImage trs) (fun _ : Fin 1 ↦ 1) := by
      ext c
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) c
      · rw [Fin.append_left, parikhImage_apply, parikhImage_apply, List.map_map]
        congr 1; ext t; simp [addBit, Fin.append_left]
      · fin_cases j
        rw [Fin.append_right]
        exact parikhImage_bit_eq_one_of_unique_entry hrun' (Fin.natAdd d 0) (hAff_bit f)
          (by simpa using hpos) (fun i hi hdst ↦ by
            have hi' : i < trs.length := by simpa using hi
            have hdst' : trs[i].dst = f := by
              rw [List.getElem_map] at hdst; exact eQ.injective hdst
            simpa using huniq i hi' hdst')
    refine ⟨(ParikhAutomaton.mem_language_iff (Aff f) w).mpr ⟨eQ f, trs.map (addBit f), hrun', rfl,
      by rw [hpi', fin_append_mem_setVecConcat_iff]; exact ⟨hpi, rfl⟩⟩,
      List.ne_nil_of_length_pos (by rw [← hrun.length_eq]; exact hpos)⟩
  -- Helper: any word in `(Aff f).language` yields a nonempty `FinRunFrom` in `A` from `f` to `f`
  -- visiting `f` only at the end, with `parikhImage ∈ A.target`
  have hAff_to_run : ∀ {f : Q} {w : List α}, w ∈ (Aff f).language →
      ∃ trs, FinRunFrom A.transitions f f w trs ∧ 0 < trs.length ∧
        parikhImage trs ∈ A.target ∧
        (∀ (i : ℕ) (hi : i < trs.length), trs[i].dst = f ↔ i = trs.length - 1) := by
    intro f w hw
    rw [ParikhAutomaton.mem_language_iff] at hw
    rcases hw with ⟨q', trs', hrun', hq'acc, hpi'⟩
    have hq'eq : q' = eQ f := hq'acc
    subst hq'eq
    have hbit1 : parikhImage trs' (Fin.natAdd d 0) = 1 := by
      rcases (mem_setVecConcat_iff).mp hpi' with ⟨u, _, v, hv, heq⟩
      have hv1 : v = fun _ : Fin 1 ↦ 1 := hv
      rw [heq, Fin.append_right, hv1]
    have hpos' : 0 < trs'.length := by
      by_contra h0
      have hnil : trs' = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hnil, parikhImage_nil] at hbit1; cases hbit1
    have huniq' := (finRun_unique_entry_of_bit hrun' (Fin.natAdd d 0) (hAff_bit f) hbit1).2
    -- Unlift `trs'` back to `A.transitions`
    have hunlift : ∀ {p q : Fin nQ} {w' : List α}
        {ts' : List (LabeledTransition (Fin nQ) α (d + 1))},
        FinRunFrom (Aff f).transitions p q w' ts' →
        ∃ ts, FinRunFrom A.transitions (eQ.symm p) (eQ.symm q) w' ts ∧ ts' = ts.map (addBit f) := by
      intro p q w' ts' h
      induction h with
      | nil p => exact ⟨[], FinRunFrom.nil _, rfl⟩
      | @cons p' q' r' a v w₁ ts₁ hmem _ ih =>
        rcases hmem with ⟨t₀, ht₀, hteq⟩
        simp only [addBit, LabeledTransition.mk.injEq] at hteq
        rcases hteq with ⟨rfl, rfl, rfl, rfl⟩
        rcases ih with ⟨ts, hrun, rfl⟩
        simp only [Equiv.symm_apply_apply] at hrun ⊢
        exact ⟨t₀ :: ts, FinRunFrom.cons ht₀ hrun, rfl⟩
    rcases hunlift hrun' with ⟨trs, hrun, rfl⟩
    simp only [Aff, Equiv.symm_apply_apply] at hrun
    have hpi_orig : parikhImage trs ∈ A.target := by
      rcases (mem_setVecConcat_iff).mp hpi' with ⟨u, hu, v, _, heq⟩
      have hu_eq : parikhImage trs = u := by
        ext j
        have h1 := congrFun heq (Fin.castAdd 1 j)
        rw [Fin.append_left] at h1
        rw [← h1, parikhImage_apply, parikhImage_apply, List.map_map]
        congr 1; ext t; simp [addBit, Fin.append_left]
      exact hu_eq ▸ hu
    refine ⟨trs, hrun, by simpa using hpos', hpi_orig, fun i hi ↦ ?_⟩
    have hi' : i < (trs.map (addBit f)).length := by simpa using hi
    have h1 := huniq' i hi'
    rw [List.getElem_map] at h1
    simpa [addBit] using h1
  -- Index over `F = { q : Q // q ∈ A.accept }`
  let F := { q : Q // q ∈ A.accept }
  have hFfin : Finite F := inferInstance
  let nF := Nat.card F
  let eF : F ≃ Fin nF := Finite.equivFin F
  refine ⟨nF, fun i ↦ Uf (eF.symm i).1, fun i ↦ (Aff (eF.symm i).1).language,
    fun i ↦ ⟨hUf_reg _,
      (isParikhRecognizable_iff _).mpr ⟨Fin nQ, inferInstance, d + 1, Aff _, rfl⟩⟩,
    fun hnoLeaf i hnil ↦ ?_, ?_⟩
  · let f := (eF.symm i).1
    have hf_leaf : isLeaf f := hU.1 f (eF.symm i).2
    have hf_init : f ∈ A.init := by
      dsimp only [Uf] at hnil
      split_ifs at hnil with h0 hfin
      · rcases hnil with ⟨s, ⟨q, ⟨hqinit, _⟩, rfl⟩, t, ht, hmtr⟩
        have hst : eQ q = t := LTS.MTr.nil_eq _ hmtr
        have htf : t = eQ f := ht
        exact (eQ.injective (hst.trans htf)) ▸ hqinit
      · exact hfin
      · exact hnil.elim
    exact hnoLeaf f hf_init hf_leaf
  apply ωLanguage.mem_ext
  intro w
  rw [MultiInitParikhAutomaton.mem_spbaLanguage_iff, ωLanguage.mem_iSup]
  simp_rw [MultiInitParikhAutomaton.spbaAccepts_iff, ωLanguage.hmul_def, ωLanguage.mem_def]
  constructor
  · rintro ⟨q₀, hq₀, r, hrun, k, hk0, hkmono, hkacc, hkpi⟩
    have hk1pos : 0 < k 1 := by have := hkmono (Nat.succ_pos 0); rw [hk0] at this; exact this
    let f := runState r (k 1)
    have hf_acc : f ∈ A.accept := (hkacc (k 1) hk1pos).mpr ⟨0, rfl⟩
    have hf_leaf : isLeaf f := hU.1 f hf_acc
    -- Every `k (m + 1)` visits the exact same accepting state `f`
    have hall_f : ∀ m, runState r (k (m + 1)) = f := by
      intro m
      have hge : k 1 ≤ k (m + 1) := hkmono.monotone (Nat.succ_le_succ (Nat.zero_le m))
      have hreach : DigraphReaches A.underlyingDigraph f (runState r (k (m + 1))) := by
        rw [A.underlyingDigraph_eq]
        exact (hrun.extract_finRunFrom hge).reaches
      have hsame := digraphIsLeafSCC_reaches_closed hf_leaf hreach
      have hacc_m : runState r (k (m + 1)) ∈ A.accept := (hkacc (k (m + 1)) (by omega)).mpr ⟨m, rfl⟩
      exact hU.2.1 _ hacc_m f hf_acc (digraphToSCC_eq_iff.mpr hsame).symm
    -- Every segment `k (m + 1) .. k (m + 2)` lies in `(Aff f).language \ {[]}`
    have hseg_Aff : ∀ m, w.extract (k (m + 1)) (k (m + 2)) ∈ (Aff f).language ∧
        w.extract (k (m + 1)) (k (m + 2)) ≠ [] := by
      intro m
      have hlt : k (m + 1) < k (m + 2) := hkmono (Nat.lt_succ_self (m + 1))
      have hfin := hrun.extract_finRunFrom hlt.le
      rw [hall_f m, hall_f (m + 1)] at hfin
      refine hrun_to_Aff hfin (by rw [length_extract]; omega) (fun i hi hdst ↦ ?_) (hkpi (m + 1))
      have hi' : i < k (m + 2) - k (m + 1) := by simpa [length_extract] using hi
      rw [get_extract hi', hrun.chain (k (m + 1) + i)] at hdst
      change runState r (k (m + 1) + i + 1) = f at hdst
      have hacc_i : runState r (k (m + 1) + i + 1) ∈ A.accept := hdst ▸ hf_acc
      rcases (hkacc (k (m + 1) + i + 1) (by omega)).mp hacc_i with ⟨m', hm'⟩
      have hm1 : m + 1 < m' + 1 := hkmono.lt_iff_lt.mp (by omega)
      have hm2 : m' + 1 ≤ m + 2 := hkmono.le_iff_le.mp (by omega)
      have hmeq : m' = m + 1 := by omega
      subst hmeq
      change k (m + 1) + i + 1 = k (m + 2) at hm'
      rw [length_extract]; omega
    let idx : Fin nF := eF ⟨f, hf_acc⟩
    have hidx : (eF.symm idx).1 = f := by simp [idx]
    refine ⟨idx, ?_⟩
    rw [hidx]
    by_cases hq₀_leaf : isLeaf q₀
    · -- `q₀` is in a leaf SCC ⇒ `q₀ ∈ accept`, and reaches `f`, so `q₀ = f`
      have hq₀_acc : q₀ ∈ A.accept := hU.2.2.2 q₀ hq₀ hq₀_leaf
      have hreach0 : DigraphReaches A.underlyingDigraph q₀ f := by
        rw [A.underlyingDigraph_eq, ← hrun.runState_zero]
        exact (hrun.extract_finRunFrom (Nat.zero_le (k 1))).reaches
      have hq₀_eq : q₀ = f :=
        hU.2.1 q₀ hq₀_acc f hf_acc
          (digraphToSCC_eq_iff.mpr (digraphIsLeafSCC_reaches_closed hq₀_leaf hreach0))
      have hseg0_Aff : w.extract 0 (k 1) ∈ (Aff f).language ∧ w.extract 0 (k 1) ≠ [] := by
        have hfin := hrun.extract_finRunFrom (Nat.zero_le (k 1))
        rw [hrun.runState_zero, hq₀_eq] at hfin
        refine hrun_to_Aff hfin (by rw [length_extract]; omega) (fun i hi hdst ↦ ?_)
          (by rw [← hk0]; exact hkpi 0)
        have hi' : i < k 1 := by simpa [length_extract] using hi
        rw [get_extract hi', Nat.zero_add, hrun.chain i] at hdst
        change runState r (i + 1) = f at hdst
        rcases (hkacc (i + 1) (Nat.succ_pos i)).mp (hdst ▸ hf_acc) with ⟨m', hm'⟩
        have hge : k 1 ≤ k (m' + 1) := hkmono.monotone (Nat.succ_le_succ (Nat.zero_le m'))
        rw [length_extract]; omega
      have hnil_Uf : [] ∈ Uf f := by
        dsimp only [Uf]
        split_ifs
        · exact ⟨eQ f, ⟨f, ⟨hq₀_eq ▸ hq₀, Or.inr rfl⟩, rfl⟩, eQ f, rfl, LTS.MTr.refl⟩
        · exact rfl
        · exact (‹f ∉ A.init› (hq₀_eq ▸ hq₀)).elim
      let segs : ωSequence (List α) := ⟨fun m ↦ w.extract (k m) (k (m + 1))⟩
      have hsegs_mem : ∀ m, segs m ∈ (Aff f).language ∧ segs m ≠ [] := by
        intro m; cases m with
        | zero => dsimp [segs]; rw [hk0]; exact hseg0_Aff
        | succ m => exact hseg_Aff m
      have hflat : segs.flatten = w := by
        have hcum : ∀ m, segs.cumLen m = k m := by
          intro m; induction m with
          | zero => exact hk0.symm
          | succ m ih =>
            have hlt : k m < k (m + 1) := hkmono (Nat.lt_succ_self m)
            rw [ωSequence.cumLen_succ, ih]
            change k m + (w.extract (k m) (k (m + 1))).length = k (m + 1)
            rw [length_extract]; omega
        ext i
        have hpos : ∀ m, 0 < (segs m).length := fun m ↦ List.length_pos_of_ne_nil (hsegs_mem m).2
        have hmono_c : StrictMono segs.cumLen :=
          strictMono_nat_of_lt_succ fun m ↦ by simp [ωSequence.cumLen_succ, hpos m]
        let m := Nat.segment (fun j ↦ segs.cumLen j) i
        have hlo : segs.cumLen m ≤ i := Nat.segment_lower_bound hmono_c rfl i
        have hhi : i < segs.cumLen (m + 1) := Nat.segment_upper_bound hmono_c rfl i
        have hsub : i - segs.cumLen m < (segs m).length := by
          rw [ωSequence.cumLen_succ] at hhi; omega
        have heq := ωSequence.flatten_get_add segs hsub hpos
        rw [show segs.cumLen m + (i - segs.cumLen m) = i by omega] at heq
        rw [heq]
        have hsub' : i - segs.cumLen m < k (m + 1) - k m := by
          simpa [segs, length_extract] using hsub
        change (w.extract (k m) (k (m + 1)))[i - segs.cumLen m] = w i
        rw [get_extract hsub']
        congr 1; have hcm := hcum m; omega
      exact ⟨[], hnil_Uf, w, ⟨segs, hflat, hsegs_mem⟩, by simp⟩
    · -- `q₀` is non-leaf ⇒ every `j < k 1` is non-leaf, so `0 ∈ A.target` and prefix ∈ `Bf f`
      have hpre_nonleaf : ∀ j < k 1, ¬ isLeaf (runState r j) := by
        intro j hj hleaf_j
        have hex : ∃ t, isLeaf (runState r t) := ⟨j, hleaf_j⟩
        let t := Nat.find hex
        have ht_leaf : isLeaf (runState r t) := Nat.find_spec hex
        have ht_le : t ≤ j := Nat.find_min' hex hleaf_j
        have ht_pos : 0 < t := by
          by_contra h0; have ht0 : t = 0 := by omega
          rw [ht0, hrun.runState_zero] at ht_leaf; exact hq₀_leaf ht_leaf
        have hprev : ¬ isLeaf (runState r (t - 1)) := Nat.find_min hex (show t - 1 < t by omega)
        have hdst_eq : (r (t - 1)).dst = runState r t := by
          rw [hrun.chain (t - 1), runState_apply, Nat.sub_add_cancel ht_pos]
        have hne_scc : digraphToSCC A.underlyingDigraph (r (t - 1)).src ≠
            digraphToSCC A.underlyingDigraph (r (t - 1)).dst := by
          intro heq; apply hprev; rw [runState_apply]; dsimp only [isLeaf]
          rw [heq, hdst_eq]; exact ht_leaf
        have hacc_t : runState r t ∈ A.accept := by
          rw [← hdst_eq]; exact hU.2.2.1 _ _ _ _ (hrun.mem (t - 1)) (hdst_eq ▸ ht_leaf) hne_scc
        rcases (hkacc t ht_pos).mp hacc_t with ⟨m', hm'⟩
        have hge : k 1 ≤ k (m' + 1) := hkmono.monotone (Nat.succ_le_succ (Nat.zero_le m'))
        omega
      have h0_mem : (0 : Fin d → ℕ) ∈ A.target := by
        have hpi0 := hkpi 0
        rw [hk0] at hpi0
        have hzero : parikhImage (r.extract 0 (k 1)) = 0 := by
          ext c
          rw [parikhImage_apply, list_sum_map_eq_sum_fin]
          have hlr : (r.extract 0 (k 1)).length = k 1 := by simp [length_extract]
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          have hs : s.val < k 1 := by omega
          rw [get_extract hs, Nat.zero_add]
          have hv0 : (r s.val).vec = 0 := by
            by_contra hne
            exact hpre_nonleaf s.val hs (hLV _ (hrun.mem s.val) hne).1
          simp [hv0]
        rwa [hzero] at hpi0
      have hmtr : ∀ m ≤ k 1, (Bf f).MTr (eQ (runState r m)) (w.extract m (k 1)) (eQ f) := by
        intro m hm
        obtain ⟨len, hlen⟩ := Nat.exists_eq_add_of_le hm
        induction len generalizing m with
        | zero =>
          have hm_eq : m = k 1 := by omega
          subst hm_eq
          rw [extract_eq_nil]
          exact LTS.MTr.refl
        | succ len ih =>
          have hmlt : m < k 1 := by omega
          have hw_ext : w.extract m (k 1) = w m :: w.extract (m + 1) (k 1) := by
            refine List.ext_getElem (by simp [length_extract]; omega) fun i hi₁ hi₂ ↦ ?_
            rw [get_extract (by simpa [length_extract] using hi₁)]
            cases i with
            | zero => simp
            | succ i =>
              simp only [List.getElem_cons_succ]
              rw [get_extract (by simp [length_extract] at hi₂ ⊢; omega)]
              congr 1; omega
          rw [hw_ext]
          refine LTS.MTr.stepL ?_ (ih (m + 1) (by omega) (by omega))
          refine ⟨by simpa using hpre_nonleaf m hmlt, ?_, (r m).vec, ?_⟩
          · by_cases hlt1 : m + 1 < k 1
            · left; simpa using hpre_nonleaf (m + 1) hlt1
            · right; have heq : m + 1 = k 1 := by omega
              simp only [Equiv.symm_apply_apply]; rw [heq]
          · simp only [Equiv.symm_apply_apply, ← hrun.sym m]
            rw [runState_apply, runState_apply, ← hrun.chain m]
            exact hrun.mem m
      have hu_Uf : w.extract 0 (k 1) ∈ Uf f := by
        simp only [Uf, h0_mem, ↓reduceIte]
        refine ⟨eQ q₀, ⟨q₀, ⟨hq₀, Or.inl hq₀_leaf⟩, rfl⟩, eQ f, rfl, ?_⟩
        rw [← hrun.runState_zero]
        exact hmtr 0 (Nat.zero_le (k 1))
      let segs : ωSequence (List α) := ⟨fun m ↦ w.extract (k (m + 1)) (k (m + 2))⟩
      have hflat : segs.flatten = w.drop (k 1) := by
        have hpos : ∀ m, 0 < (segs m).length := fun m ↦ List.length_pos_of_ne_nil (hseg_Aff m).2
        have hmono_c : StrictMono segs.cumLen :=
          strictMono_nat_of_lt_succ fun m ↦ by simp [ωSequence.cumLen_succ, hpos m]
        have hcum : ∀ m, segs.cumLen m = k (m + 1) - k 1 := by
          intro m; induction m with
          | zero => simp [ωSequence.cumLen_zero]
          | succ m ih =>
            have h1 : k 1 ≤ k (m + 1) := hkmono.monotone (Nat.succ_le_succ (Nat.zero_le m))
            have hlt : k (m + 1) < k (m + 2) := hkmono (Nat.lt_succ_self (m + 1))
            rw [ωSequence.cumLen_succ, ih]
            change k (m + 1) - k 1 + (w.extract (k (m + 1)) (k (m + 2))).length = k (m + 2) - k 1
            rw [length_extract]; omega
        ext i
        let m := Nat.segment (fun j ↦ segs.cumLen j) i
        have hlo : segs.cumLen m ≤ i := Nat.segment_lower_bound hmono_c rfl i
        have hhi : i < segs.cumLen (m + 1) := Nat.segment_upper_bound hmono_c rfl i
        have hsub : i - segs.cumLen m < (segs m).length := by
          rw [ωSequence.cumLen_succ] at hhi; omega
        have heq := ωSequence.flatten_get_add segs hsub hpos
        rw [show segs.cumLen m + (i - segs.cumLen m) = i by omega] at heq
        rw [heq]
        have h1 : k 1 ≤ k (m + 1) := hkmono.monotone (Nat.succ_le_succ (Nat.zero_le m))
        have hsub' : i - segs.cumLen m < k (m + 2) - k (m + 1) := by
          simpa [segs, length_extract] using hsub
        change (w.extract (k (m + 1)) (k (m + 2)))[i - segs.cumLen m] = (w.drop (k 1)) i
        rw [get_extract hsub']
        change w (k (m + 1) + (i - segs.cumLen m)) = w (i + k 1)
        congr 1; have hcm := hcum m; omega
      exact ⟨w.extract 0 (k 1), hu_Uf, w.drop (k 1), ⟨segs, hflat, hseg_Aff⟩,
        ωSequence.append_extract_drop⟩
  · rintro ⟨idx, u, hu, z, hz, rfl⟩
    let f := (eF.symm idx).1
    have hf_acc : f ∈ A.accept := (eF.symm idx).2
    have hf_leaf : isLeaf f := hU.1 f hf_acc
    change z ∈ (Aff f).language^ω at hz
    rw [ωLanguage.omegaPow_def, ωLanguage.mem_def] at hz
    rcases hz with ⟨vs, rfl, hvs⟩
    -- Lift each `vs m` to a `FinRunFrom A.transitions f f (vs m) (seg m)`
    have hseg : ∀ m, ∃ trs, FinRunFrom A.transitions f f (vs m) trs ∧ 0 < trs.length ∧
        parikhImage trs ∈ A.target ∧
        (∀ (i : ℕ) (hi : i < trs.length), trs[i].dst = f ↔ i = trs.length - 1) :=
      fun m ↦ hAff_to_run (hvs m).1
    let segs : ωSequence (List (LabeledTransition Q α d)) := ⟨fun m ↦ Classical.choose (hseg m)⟩
    have hsegs_run : ∀ m, FinRunFrom A.transitions f f (vs m) (segs m) :=
      fun m ↦ (Classical.choose_spec (hseg m)).1
    have hsegs_pos : ∀ m, 0 < (vs m).length := fun m ↦ List.length_pos_of_ne_nil (hvs m).2
    have hsegs_pi : ∀ m, parikhImage (segs m) ∈ A.target :=
      fun m ↦ (Classical.choose_spec (hseg m)).2.2.1
    have hsegs_uniq : ∀ m (i : ℕ) (hi : i < (segs m).length),
        (segs m)[i].dst = f ↔ i = (segs m).length - 1 :=
      fun m ↦ (Classical.choose_spec (hseg m)).2.2.2
    rcases glue_finRuns_omega hsegs_run hsegs_pos with ⟨r₂, hr₂, hr₂_ext, hr₂_st, hr₂_get⟩
    have hcum_mono : StrictMono vs.cumLen :=
      strictMono_nat_of_lt_succ fun m ↦ by simp [ωSequence.cumLen_succ, hsegs_pos m]
    -- In `r₂`, `runState r₂ i ∈ A.accept ↔ ∃ m, i = vs.cumLen (m + 1)` for `i > 0`
    have hr₂_acc : ∀ i > 0, runState r₂ i ∈ A.accept ↔ ∃ m, i = vs.cumLen (m + 1) := by
      intro i hipos
      have hreach_i : DigraphReaches A.underlyingDigraph f (runState r₂ i) := by
        rw [A.underlyingDigraph_eq, ← hr₂.runState_zero]
        exact (hr₂.extract_finRunFrom (Nat.zero_le i)).reaches
      have hsame_i := digraphIsLeafSCC_reaches_closed hf_leaf hreach_i
      have hiff_f : runState r₂ i ∈ A.accept ↔ runState r₂ i = f :=
        ⟨fun h ↦ hU.2.1 _ h f hf_acc (digraphToSCC_eq_iff.mpr hsame_i).symm, fun h ↦ h ▸ hf_acc⟩
      rw [hiff_f]
      let m := Nat.segment (fun j ↦ vs.cumLen j) (i - 1)
      have hlo : vs.cumLen m ≤ i - 1 := Nat.segment_lower_bound hcum_mono rfl (i - 1)
      have hhi : i - 1 < vs.cumLen (m + 1) := Nat.segment_upper_bound hcum_mono rfl (i - 1)
      have hlen_m : (segs m).length = (vs m).length := (hsegs_run m).length_eq
      have hsub : i - 1 - vs.cumLen m < (segs m).length := by
        rw [hlen_m]; rw [ωSequence.cumLen_succ] at hhi; omega
      have hdst : runState r₂ i = (segs m)[i - 1 - vs.cumLen m].dst := by
        have hget := hr₂_get m (i - 1 - vs.cumLen m) hsub
        rw [show vs.cumLen m + (i - 1 - vs.cumLen m) = i - 1 by omega] at hget
        conv_lhs => rw [show i = i - 1 + 1 by omega]
        rw [runState_apply, ← hr₂.chain (i - 1), hget]
      rw [hdst, hsegs_uniq m (i - 1 - vs.cumLen m) hsub]
      constructor
      · intro heq
        refine ⟨m, ?_⟩
        rw [ωSequence.cumLen_succ, ← hlen_m]; omega
      · rintro ⟨m', hm'⟩
        have hm1 : m < m' + 1 := hcum_mono.lt_iff_lt.mp (by omega)
        have hm2 : m' + 1 ≤ m + 1 := hcum_mono.le_iff_le.mp (by omega)
        have hmeq : m' = m := by omega
        subst hmeq
        rw [ωSequence.cumLen_succ, ← hlen_m] at hm'; omega
    by_cases hu0 : u = []
    · subst hu0
      have hf_init : f ∈ A.init := by
        change [] ∈ Uf f at hu
        dsimp only [Uf] at hu
        split_ifs at hu with h0 hfin
        · rcases hu with ⟨s, ⟨q, ⟨hqinit, _⟩, rfl⟩, t, ht, hmtr⟩
          have hst : eQ q = t := LTS.MTr.nil_eq _ hmtr
          have htf : t = eQ f := ht
          exact (eQ.injective (hst.trans htf)) ▸ hqinit
        · exact hfin
        · exact hu.elim
      exact ⟨f, hf_init, r₂, by simpa using hr₂, vs.cumLen, rfl, hcum_mono, hr₂_acc,
        fun m ↦ by rw [hr₂_ext m]; exact hsegs_pi m⟩
    · -- `u ≠ []`: must have `0 ∈ A.target` and `u ∈ Acceptor.language (Bf f)`
      change u ∈ Uf f at hu
      dsimp only [Uf] at hu
      have h0_mem : (0 : Fin d → ℕ) ∈ A.target := by
        by_contra hnot0
        simp only [hnot0, ↓reduceIte] at hu
        split_ifs at hu with hfin
        · exact hu0 hu
        · exact hu.elim
      simp only [h0_mem, ↓reduceIte] at hu
      rcases hu with ⟨s, ⟨q₀, ⟨hq₀_init, _⟩, rfl⟩, t, ht, hmtr⟩
      have htf : t = eQ f := ht
      subst htf
      -- Lift `Bf.MTr` path on `u ≠ []` into a `0`-vector `FinRunFrom` with no intermediate `accept`
      have hlift_B : ∀ {p q : Fin nQ} {w' : List α}, (Bf f).MTr p w' q → w' ≠ [] →
          ∃ ts, FinRunFrom A.transitions (eQ.symm p) (eQ.symm q) w' ts ∧
            parikhImage ts = 0 ∧
            ∀ (i : ℕ) (hi : i < ts.length), i < ts.length - 1 → ts[i].dst ∉ A.accept := by
        intro p q w' h
        induction h with
        | refl => intro hne; exact (hne rfl).elim
        | @stepL s1 a s2 w₁ s3 htr hrest ih =>
          intro _
          rcases htr with ⟨hs1_nl, _, v, hvmem⟩
          have hv0 : v = 0 := by
            by_contra hne; exact hs1_nl (hLV _ hvmem hne).1
          subst hv0
          cases hrest with
          | refl =>
            exact ⟨[⟨eQ.symm s1, a, 0, eQ.symm s2⟩], FinRunFrom.cons hvmem (FinRunFrom.nil _),
              by simp, fun i hi hlt ↦ by simp at hi hlt⟩
          | @stepL _ b s2' w₂ _ htr₂ hrest₂ =>
            rcases ih (List.cons_ne_nil b w₂) with ⟨ts, hrun_ts, hpi_ts, hnoacc⟩
            refine ⟨⟨eQ.symm s1, a, 0, eQ.symm s2⟩ :: ts, FinRunFrom.cons hvmem hrun_ts,
              by rw [parikhImage_cons, hpi_ts]; simp, fun i hi hlt ↦ ?_⟩
            cases i with
            | zero =>
              intro hacc
              exact htr₂.1 (hU.1 _ hacc)
            | succ i =>
              exact hnoacc i (by simpa using hi) (by simp at hlt; omega)
      rcases hlift_B hmtr hu0 with ⟨ts₁, hrun₁, hpi₁, hnoacc₁⟩
      simp only [Equiv.symm_apply_apply] at hrun₁
      let r := ts₁ ++ω r₂
      have hr : OmegaRun A.transitions q₀ (u ++ω vs.flatten) r := hrun₁.prepend_omegaRun hr₂
      have hlen_pos : 0 < ts₁.length := by
        rw [hrun₁.length_eq]; exact List.length_pos_of_ne_nil hu0
      let k : ℕ → ℕ := fun m ↦ match m with
        | 0 => 0
        | m + 1 => ts₁.length + vs.cumLen m
      have hkmono : StrictMono k := by
        refine strictMono_nat_of_lt_succ fun m ↦ ?_
        cases m with
        | zero => simp [k, ωSequence.cumLen_zero, hlen_pos]
        | succ m =>
          simp only [k, Nat.add_lt_add_iff_left]
          exact hcum_mono (Nat.lt_succ_self m)
      refine ⟨q₀, hq₀_init, r, hr, k, rfl, hkmono, fun i hipos ↦ ?_, fun m ↦ ?_⟩
      · by_cases hle : i ≤ ts₁.length
        · have hidx : i - 1 < ts₁.length := by omega
          have hget : r (i - 1) = ts₁[i - 1] := ωSequence.get_append_left (i - 1) ts₁ r₂ hidx
          have hdst : runState r i = ts₁[i - 1].dst := by
            conv_lhs => rw [show i = i - 1 + 1 by omega]
            rw [runState_apply, ← hr.chain (i - 1), hget]
          rw [hdst]
          constructor
          · intro hacc
            have hlast : i - 1 = ts₁.length - 1 := by
              by_contra hne
              exact hnoacc₁ (i - 1) hidx (by omega) hacc
            exact ⟨0, by simp [k, ωSequence.cumLen_zero]; omega⟩
          · rintro ⟨m, hm⟩
            have hm0 : m = 0 := by
              by_contra hne
              have hpos_m : 0 < vs.cumLen m := hcum_mono (Nat.pos_of_ne_zero hne)
              simp only [k] at hm; omega
            subst hm0
            simp only [k, ωSequence.cumLen_zero, Nat.add_zero] at hm
            have hlast : ts₁[i - 1] = ts₁[ts₁.length - 1] := by congr 1; omega
            rw [hlast, hrun₁.getElem_dst_last hlen_pos]
            exact hf_acc
        · have hget : r i = r₂ (i - ts₁.length) :=
            ωSequence.get_append_right' (xl := ts₁) (xs := r₂) (by omega)
          rw [runState_apply, hget]
          change runState r₂ (i - ts₁.length) ∈ A.accept ↔ _
          rw [hr₂_acc (i - ts₁.length) (by omega)]
          constructor
          · rintro ⟨m, hm⟩; exact ⟨m + 1, by simp [k]; omega⟩
          · rintro ⟨m, hm⟩
            cases m with
            | zero => simp [k, ωSequence.cumLen_zero] at hm; omega
            | succ m => exact ⟨m, by simp [k] at hm; omega⟩
      · cases m with
        | zero =>
          simp only [k, ωSequence.cumLen_zero, Nat.add_zero]
          have hext : r.extract 0 ts₁.length = ts₁ := by
            rw [extract_append_zero_right le_rfl, Nat.sub_self, extract_eq_nil, List.append_nil]
          rw [hext, hpi₁]
          exact h0_mem
        | succ m =>
          simp only [k]
          have hext : r.extract (ts₁.length + vs.cumLen m) (ts₁.length + vs.cumLen (m + 1)) =
              r₂.extract (vs.cumLen m) (vs.cumLen (m + 1)) := by
            rw [extract_append_right_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
          rw [hext, hr₂_ext m]
          exact hsegs_pi m

/-- **Theorem 5.2 (sharp repair)** (`thm:lregpa`, `main.tex:672-683`): An ω-language over a
finite inhabited alphabet belongs to `𝓛_{Reg, PA}^ω` if and only if it is recognized by a
multi-initial-state SPBA satisfying:
- (`a'`) accepting states lie only in leaf SCCs of its condensation with at most one per leaf, and
  every leaf state that is either initial or entered from outside the leaf is that unique accepting
  state (`HasUniqueLeafEntryOrInit`);
- (`b`) only transitions connecting two states in the same leaf SCC may carry a non-zero vector
  (`HasLeafOnlyNonzeroVec`). -/
theorem lregpa_characterization {α : Type*} [Finite α] [Inhabited α] (L : ωLanguage α) :
    IsLRegPA L ↔
      ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : MultiInitParikhAutomaton Q α d),
        A.HasUniqueLeafEntryOrInit ∧ A.HasLeafOnlyNonzeroVec ∧ A.spbaLanguage = L := by
  refine ⟨multiInit_of_isLRegPA, fun ⟨_, _, _, A, hU, hLV, hlang⟩ ↦ ?_⟩
  rcases buchiForm_of_multiInit A hU hLV with ⟨n, U, V, hUV, _, hspba⟩
  rw [← hlang, isLRegPA_iff, isBuchiForm_iff]
  exact ⟨n, U, V, hUV, hspba⟩

/-! ### Reusable ω-sequence and Parikh-recognizability helpers -/

/-- Associativity of prepending two finite lists to an `ωSequence`. -/
theorem ωSequence_append_append {α : Type*} (u v : List α) (s : ωSequence α) :
    (u ++ v) ++ω s = u ++ω (v ++ω s) := by
  ext i
  by_cases h1 : i < u.length
  · rw [ωSequence.get_append_left i (u ++ v) s (by simp; omega),
      List.getElem_append_left h1, ωSequence.get_append_left i u (v ++ω s) h1]
  · rw [ωSequence.get_append_right' (xl := u) (xs := v ++ω s) (by omega)]
    by_cases h2 : i < u.length + v.length
    · rw [ωSequence.get_append_left i (u ++ v) s (by simp; omega),
        List.getElem_append_right (by omega),
        ωSequence.get_append_left (i - u.length) v s (by omega)]
    · rw [ωSequence.get_append_right' (xl := u ++ v) (xs := s) (by simp; omega),
        ωSequence.get_append_right' (xl := v) (xs := s) (by omega), List.length_append]
      congr 1; omega

/-- Flattening the constant sequence of singleton lists `[c]` yields `ωSequence.const c`. -/
theorem flatten_const_singleton {α : Type*} [Inhabited α] (c : α) :
    (ωSequence.const ([c] : List α)).flatten = ωSequence.const c := by
  ext i
  have hpos : ∀ m, 0 < (ωSequence.const ([c] : List α) m).length := fun _ ↦ Nat.one_pos
  have hcum : ∀ m, (ωSequence.const ([c] : List α)).cumLen m = m := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp [ωSequence.cumLen_succ, ih]
  have hget := ωSequence.flatten_get_add (ωSequence.const ([c] : List α)) (n := i) (k := 0)
    Nat.one_pos hpos
  rw [hcum i, Nat.add_zero] at hget
  simpa [ωSequence.const] using hget

/-- If `[c] ∈ V`, then `ωSequence.const c ∈ V^ω`. -/
theorem const_mem_omegaPow {α : Type*} [Inhabited α] {V : Language α} {c : α}
    (hc : [c] ∈ V) : ωSequence.const c ∈ V^ω := by
  rw [ωLanguage.omegaPow_def, ωLanguage.mem_def]
  exact ⟨ωSequence.const [c], flatten_const_singleton c, fun _ ↦ ⟨hc, List.cons_ne_nil _ _⟩⟩

/-- The shifted diagonal set `{ v : Fin 2 → ℕ | k₀ ≤ v 0 ∧ v 0 = v 1 }` is semi-linear. -/
private theorem isSemilinearSet_diag_ge (k₀ : ℕ) :
    IsSemilinearSet ({ v : Fin 2 → ℕ | k₀ ≤ v 0 ∧ v 0 = v 1 }) := by
  have heq : ({ v : Fin 2 → ℕ | k₀ ≤ v 0 ∧ v 0 = v 1 }) =
      (fun _ : Fin 2 ↦ k₀) +ᵥ ({ v : Fin 2 → ℕ | v 0 = v 1 }) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨hk, h01⟩
      refine ⟨fun _ ↦ v 0 - k₀, rfl, ?_⟩
      ext i; fin_cases i <;> simp <;> omega
    · rintro ⟨u, hu, rfl⟩
      simp [hu]
  rw [heq]
  exact isSemilinearSet_diag_nat.vadd (fun _ ↦ k₀)

/-- Every language `{ a^n b^n | n ≥ k₀ }` is Parikh-recognizable. -/
theorem isParikhRecognizable_an_bn {α : Type*} (a b : α) (k₀ : ℕ) :
    IsParikhRecognizable
      ({ w : List α | ∃ n, k₀ ≤ n ∧ w = List.replicate n a ++ List.replicate n b } :
        Language α) := by
  let e₀ : Fin 2 → ℕ := ![1, 0]
  let e₁ : Fin 2 → ℕ := ![0, 1]
  let t₀ : LabeledTransition (Fin 2) α 2 := ⟨0, a, e₀, 0⟩
  let t₁ : LabeledTransition (Fin 2) α 2 := ⟨0, b, e₁, 1⟩
  let t₂ : LabeledTransition (Fin 2) α 2 := ⟨1, b, e₁, 1⟩
  let Δ : Set (LabeledTransition (Fin 2) α 2) := {t₀, t₁, t₂}
  let A : ParikhAutomaton (Fin 2) α 2 := {
    init := 0
    transitions := Δ
    finite_transitions := (Set.finite_singleton t₂).insert t₁ |>.insert t₀
    accept := Set.univ
    target := { v : Fin 2 → ℕ | k₀ ≤ v 0 ∧ v 0 = v 1 }
    semilinear_target := isSemilinearSet_diag_ge k₀
  }
  refine (isParikhRecognizable_iff _).mpr ⟨Fin 2, inferInstance, 2, A, ?_⟩
  have hrun_from1 : ∀ {p q : Fin 2} {w : List α} {trs : List (LabeledTransition (Fin 2) α 2)},
      FinRunFrom Δ p q w trs → p = 1 →
      q = 1 ∧ ∃ r, w = List.replicate r b ∧ parikhImage trs 0 = 0 ∧ parikhImage trs 1 = r := by
    intro p q w trs h
    induction h with
    | nil _ => intro hp; exact ⟨hp, 0, rfl, rfl, rfl⟩
    | @cons p' q' r' x v w₁ ts₁ hmem _ ih =>
      intro hp; subst hp
      simp only [Δ, Set.mem_insert_iff, Set.mem_singleton_iff,
        t₀, t₁, t₂, LabeledTransition.mk.injEq] at hmem
      rcases hmem with ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ | ⟨_, rfl, rfl, rfl⟩
      · cases h
      · cases h
      · rcases ih rfl with ⟨rfl, r, rfl, hpi0, hpi1⟩
        refine ⟨rfl, r + 1, by simp [List.replicate_succ], ?_, ?_⟩
        · simp [parikhImage_cons, e₁, hpi0]
        · simp [parikhImage_cons, e₁, hpi1]; omega
  have hrun_from0 : ∀ {p q : Fin 2} {w : List α} {trs : List (LabeledTransition (Fin 2) α 2)},
      FinRunFrom Δ p q w trs → p = 0 →
      ∃ m r, w = List.replicate m a ++ List.replicate r b ∧
        parikhImage trs 0 = m ∧ parikhImage trs 1 = r := by
    intro p q w trs h
    induction h with
    | nil _ => intro _; exact ⟨0, 0, rfl, rfl, rfl⟩
    | @cons p' q' r' x v w₁ ts₁ hmem hrest ih =>
      intro hp; subst hp
      simp only [Δ, Set.mem_insert_iff, Set.mem_singleton_iff,
        t₀, t₁, t₂, LabeledTransition.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | ⟨h, _, _, _⟩
      · rcases ih rfl with ⟨m, r, rfl, hpi0, hpi1⟩
        refine ⟨m + 1, r, by simp [List.replicate_succ], ?_, ?_⟩
        · simp [parikhImage_cons, e₀, hpi0]; omega
        · simp [parikhImage_cons, e₀, hpi1]
      · rcases hrun_from1 hrest rfl with ⟨rfl, r, rfl, hpi0, hpi1⟩
        refine ⟨0, r + 1, by simp [List.replicate_succ], ?_, ?_⟩
        · simp [parikhImage_cons, e₁, hpi0]
        · simp [parikhImage_cons, e₁, hpi1]; omega
      · cases h
  have hbuild_a : ∀ n, ∃ trs, FinRunFrom Δ 0 0 (List.replicate n a) trs ∧
      parikhImage trs 0 = n ∧ parikhImage trs 1 = 0 := by
    intro n; induction n with
    | zero => exact ⟨[], FinRunFrom.nil 0, rfl, rfl⟩
    | succ n ih =>
      rcases ih with ⟨trs, hrun, h0, h1⟩
      refine ⟨t₀ :: trs, FinRunFrom.cons (Or.inl rfl) hrun, ?_, ?_⟩
      · simp [parikhImage_cons, t₀, e₀, h0]; omega
      · simp [parikhImage_cons, t₀, e₀, h1]
  have hbuild_b1 : ∀ n, ∃ trs, FinRunFrom Δ 1 1 (List.replicate n b) trs ∧
      parikhImage trs 0 = 0 ∧ parikhImage trs 1 = n := by
    intro n; induction n with
    | zero => exact ⟨[], FinRunFrom.nil 1, rfl, rfl⟩
    | succ n ih =>
      rcases ih with ⟨trs, hrun, h0, h1⟩
      refine ⟨t₂ :: trs, FinRunFrom.cons (Or.inr (Or.inr rfl)) hrun, ?_, ?_⟩
      · simp [parikhImage_cons, t₂, e₁, h0]
      · simp [parikhImage_cons, t₂, e₁, h1]; omega
  ext w
  rw [ParikhAutomaton.mem_language_iff]
  change (∃ q trs, FinRunFrom Δ 0 q w trs ∧ q ∈ Set.univ ∧
      k₀ ≤ parikhImage trs 0 ∧ parikhImage trs 0 = parikhImage trs 1) ↔
    ∃ n, k₀ ≤ n ∧ w = List.replicate n a ++ List.replicate n b
  constructor
  · rintro ⟨q, trs, hrun, -, hk, heq⟩
    rcases hrun_from0 hrun rfl with ⟨m, r, rfl, h0, h1⟩
    rw [h0] at hk heq
    rw [h1] at heq
    exact ⟨m, hk, by rw [heq]⟩
  · rintro ⟨n, hkn, rfl⟩
    cases n with
    | zero =>
      exact ⟨0, [], FinRunFrom.nil 0, trivial, by simpa using hkn, rfl⟩
    | succ m =>
      rcases hbuild_a (m + 1) with ⟨trsA, hrunA, hA0, hA1⟩
      rcases hbuild_b1 m with ⟨trsB, hrunB, hB0, hB1⟩
      have hrunB' : FinRunFrom Δ 0 1 (List.replicate (m + 1) b) (t₁ :: trsB) := by
        rw [List.replicate_succ]
        exact FinRunFrom.cons (Or.inr (Or.inl rfl)) hrunB
      refine ⟨1, trsA ++ t₁ :: trsB, hrunA.append hrunB', trivial, ?_, ?_⟩
      · rw [parikhImage_append, parikhImage_cons]
        change k₀ ≤ parikhImage trsA 0 + (t₁.vec 0 + parikhImage trsB 0)
        simp [t₁, e₁, hA0, hB0, hkn]
      · rw [parikhImage_append, parikhImage_cons]
        change parikhImage trsA 0 + (t₁.vec 0 + parikhImage trsB 0) =
          parikhImage trsA 1 + (t₁.vec 1 + parikhImage trsB 1)
        simp [t₁, e₁, hA0, hA1, hB0, hB1]; omega

/-- Every singleton one-letter language `{[c]}` is Parikh-recognizable. -/
theorem isParikhRecognizable_singleton_letter {α : Type*} (c : α) :
    IsParikhRecognizable ({[c]} : Language α) := by
  let t : LabeledTransition (Fin 2) α 1 := ⟨0, c, 0, 1⟩
  let A : ParikhAutomaton (Fin 2) α 1 := {
    init := 0
    transitions := {t}
    finite_transitions := Set.finite_singleton t
    accept := {1}
    target := {0}
    semilinear_target := IsSemilinearSet.singleton 0
  }
  rw [isParikhRecognizable_iff]
  refine ⟨Fin 2, inferInstance, 1, A, ?_⟩
  ext w
  rw [ParikhAutomaton.mem_language_iff]
  change (∃ q trs, FinRunFrom {t} 0 q w trs ∧ q = 1 ∧ parikhImage trs = 0) ↔ w = [c]
  constructor
  · rintro ⟨q, trs, hrun, rfl, -⟩
    cases hrun with
    | cons hmem hrest =>
      simp only [Set.mem_singleton_iff, t, LabeledTransition.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl, _, rfl⟩
      cases hrest with
      | nil _ => rfl
      | cons hmem₂ _ =>
        simp only [Set.mem_singleton_iff, t, LabeledTransition.mk.injEq] at hmem₂
        cases hmem₂.1
  · rintro rfl
    exact ⟨1, [t], FinRunFrom.cons rfl (FinRunFrom.nil 1), rfl, by simp [t]⟩

end Papers.arxiv_2302_04087

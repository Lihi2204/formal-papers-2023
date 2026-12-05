module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17010.PolyTimeMatchingStepsB
public import Papers.arxiv_2311_17010.PolyTimeMatchingInv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Certificate for Edmonds' Weighted Perfect Matching

Assembles the full polynomial-time certificate (`ComputableInPolyTime`) for Edmonds' primal-dual
minimum-weight perfect matching algorithm on binary-encoded integer cost tables (`encIntTable`),
and proves exact equality with `edmondsMinWeightPerfectMatching` on all even-sized symmetric cost
tables.

## Main definitions

* `Papers.arxiv_2311_17010.edmondsMinWeightPerfectMatchingTable`: polynomial-time table-level
  minimum-weight perfect matching solver returning `[]` on odd-sized inputs and the optimal mate
  table on even-sized symmetric inputs.

## Main results

* `Papers.arxiv_2311_17010.computableInPolyTime_edmondsMinWeightPerfectMatchingTable`:
  `ComputableInPolyTime` certificate for `edmondsMinWeightPerfectMatchingTable`.
* `Papers.arxiv_2311_17010.edmondsMinWeightPerfectMatchingTable_eq`: exact equality with
  `edmondsMinWeightPerfectMatching` on even-sized symmetric cost tables.
-/

public section

namespace Papers.arxiv_2311_17010

open Turing.MultiTapeTM ComputableInPolyTime

private lemma int_size_le_of_abs_le_pow {z : ℤ} {e : ℕ} (h : z.natAbs < 2 ^ e) :
    z.natAbs.size ≤ e :=
  Nat.size_le.mpr h

/-- Table-level polynomial-time Edmonds minimum-weight perfect matching solver: returns `[]` when
`cost.length` is odd, and otherwise runs Edmonds' algorithm on the symmetrized shifted cost table
`symShiftCost cost`. -/
@[expose] def edmondsMinWeightPerfectMatchingTable (cost : List (List ℤ)) : List (Option ℕ) :=
  let n := cost.length
  if n % 2 == 0 then
    let cTab := symShiftCost cost
    ((edmondsFlatStep (n, cTab))^[(n / 2) * (5 * n + 2)] (0, initEdmondsState n)).2.mate
  else []

/-- `edmondsMinWeightPerfectMatchingTable` is computable in polynomial time on binary integer cost
matrices (`encIntTable`). -/
theorem computableInPolyTime_edmondsMinWeightPerfectMatchingTable :
    ComputableInPolyTime edmondsMinWeightPerfectMatchingTable
      encIntTable (encList (encOption encUnary)) := by
  let encPar := encPair encUnary encIntTable
  let encSt := encPair encUnary encEdmondsState
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List (List ℤ)) × (ℕ × EdmondsState) => edmondsFlatStep q.1 q.2)
      (encPair encPar encSt) encSt := by
    simp only [edmondsFlatStep_eq]
    have hpar : ComputableInPolyTime (fun q : _ × _ => q.1) (encPair encPar encSt) encPar :=
      fst encPar encSt
    have hst : ComputableInPolyTime (fun q : _ × _ => q.2) (encPair encPar encSt) encSt :=
      snd encPar encSt
    have hn := (fst encUnary encIntTable).comp hpar
    have hr := (fst encUnary encEdmondsState).comp hst
    have hs := (snd encUnary encEdmondsState).comp hst
    have h5n1 := unary_add' (unary_mul' (const 5) hn) (const 1)
    have hph := computableInPolyTime_edmondsPhaseStep.comp (hpar.prod hs)
    exact ComputableInPolyTime.ite (unary_beq hr (const 0))
      ((const 1).prod (computableInPolyTime_initPhase.comp (hn.prod hs)))
      (ComputableInPolyTime.ite (unary_beq hr h5n1) ((const 0).prod hph)
        ((unary_add' hr (const 1)).prod hph))
  have hn : ComputableInPolyTime (fun cost : List (List ℤ) => cost.length) encIntTable encUnary :=
    length_list (encList encIntBin)
  have hcount : ComputableInPolyTime (fun cost : List (List ℤ) =>
      if cost.length % 2 == 0 then (cost.length / 2) * (5 * cost.length + 2) else 0)
      encIntTable encUnary :=
    ComputableInPolyTime.ite (unary_beq (computableInPolyTime_unary_mod' hn (const 2)) (const 0))
      (unary_mul' (computableInPolyTime_unary_div' hn (const 2))
        (unary_add' (unary_mul' (const 5) hn) (const 2)))
      (const 0)
  have hinit : ComputableInPolyTime (fun cost : List (List ℤ) =>
      (0, initEdmondsState cost.length)) encIntTable encSt :=
    (const 0).prod (encEdmondsState_mk_polyTime
      (replicate hn (const (encOut := encOption encUnary) none))
      (replicate hn (const (encOut := encIntBin) (0 : ℤ)))
      (const (encOut := encList encBlossom) [])
      (unary_range' hn) (replicate hn (const (encOut := encUnary) 0))
      (replicate hn (const (encOut := encOption encEdge) none))
      (const (encOut := encBool) false))
  have hsym_props : ∀ cost : List (List ℤ),
      let n := cost.length
      let c := intCostAt (symShiftCost cost)
      let W : ℤ := 2 * (2 ^ (encIntTable cost).length : ℤ)
      0 ≤ W ∧ (∀ u < n, ∀ v < n, c u v = c v u) ∧ (∀ u < n, ∀ v < n, 0 ≤ c u v) ∧
      (∀ u < n, ∀ v < n, Even (c u v)) ∧ (∀ u < n, ∀ v < n, c u v ≤ 2 * W) := by
    intro cost
    set n := cost.length
    set sym := (List.range n).map fun u =>
      (List.range n).map fun v => intCostAt cost (min u v) (max u v)
    set m := minCostEntry n (intCostAt sym)
    set L := (encIntTable cost).length
    have hW0 : (0 : ℤ) ≤ 2 * (2 ^ L : ℤ) := by positivity
    have hsym_at : ∀ u < n, ∀ v < n, intCostAt sym u v = intCostAt cost (min u v) (max u v) := by
      intro u hu v hv
      simp only [sym, intCostAt_eq, getD_map_range _ _ _ _ hu, getD_map_range _ _ _ _ hv]
    have hc_at : ∀ u < n, ∀ v < n,
        intCostAt (symShiftCost cost) u v = 2 * (intCostAt sym u v - m) := by
      intro u hu v hv
      simp only [intCostAt_eq, symShiftCost_eq]
      rw [getD_map_range _ _ _ _ hu, getD_map_range _ _ _ _ hv]
      rfl
    have hsym_abs : ∀ u < n, ∀ v < n,
        -((2 ^ L : ℤ)) ≤ intCostAt sym u v ∧ intCostAt sym u v ≤ (2 ^ L : ℤ) := by
      intro u hu v hv
      rw [hsym_at u hu v hv]
      have hsz : (intCostAt cost (min u v) (max u v)).natAbs.size ≤ L := by
        simp only [intCostAt_eq]
        rcases getD_mem_or_default cost (min u v) [] with hr | hdr
        · rcases getD_mem_or_default (cost.getD (min u v) []) (max u v) 0 with hz | hdz
          · have h1 := SizedListEncoding.length_elem_le (encA := encIntBin)
              (encL := encList encIntBin) _ _ hz
            have h2 := SizedListEncoding.length_elem_le (encA := encList encIntBin)
              (encL := encIntTable) _ _ hr
            rw [length_encIntBin] at h1; omega
          · rw [hdz]; simp
        · rw [hdr]; simp
      have hlt : (intCostAt cost (min u v) (max u v)).natAbs < 2 ^ L := Nat.size_le.mp hsz
      have hltZ : ((intCostAt cost (min u v) (max u v)).natAbs : ℤ) < (2 ^ L : ℤ) := by
        exact_mod_cast hlt
      constructor <;> omega
    have hm_ge : -((2 ^ L : ℤ)) ≤ m := by
      have hfold : ∀ (us : List ℕ) (acc : ℤ),
          (∀ u ∈ us, u < n) → -((2 ^ L : ℤ)) ≤ acc →
          -((2 ^ L : ℤ)) ≤ us.foldl (fun a u =>
            (List.range n).foldl (fun a2 v => min a2 (intCostAt sym u v)) a) acc := by
        intro us; induction us with
        | nil => intro acc _ h; exact h
        | cons u rest ih =>
          intro acc hus ha; simp only [List.foldl_cons]
          refine ih _ (fun x hx => hus x (List.mem_cons_of_mem u hx)) ?_
          have hin : ∀ (vs : List ℕ) (a : ℤ), (∀ v ∈ vs, v < n) → -((2 ^ L : ℤ)) ≤ a →
              -((2 ^ L : ℤ)) ≤ vs.foldl (fun a2 v => min a2 (intCostAt sym u v)) a := by
            intro vs; induction vs with
            | nil => intro a _ h; exact h
            | cons v r ihv =>
              intro a hvs ha; simp only [List.foldl_cons]
              exact ihv _ (fun y hy => hvs y (List.mem_cons_of_mem v hy))
                (le_min ha (hsym_abs u (hus u List.mem_cons_self) v (hvs v List.mem_cons_self)).1)
          exact hin (List.range n) acc (fun v hv => List.mem_range.mp hv) ha
      exact hfold (List.range n) 0 (fun u hu => List.mem_range.mp hu) (by linarith)
    have hm_le := minCostEntry_le n (intCostAt sym)
    refine ⟨hW0, fun u hu v hv => ?_, fun u hu v hv => ?_, fun u hu v hv => ?_, fun u hu v hv => ?_⟩
    · rw [hc_at u hu v hv, hc_at v hv u hu, hsym_at u hu v hv, hsym_at v hv u hu, min_comm,
      max_comm]
    · rw [hc_at u hu v hv]; have := hm_le.2 u hu v hv; linarith
    · rw [hc_at u hu v hv]; exact ⟨intCostAt sym u v - m, by ring⟩
    · rw [hc_at u hu v hv]; have := (hsym_abs u hu v hv).2; linarith
  have hphase_base : ∀ (cost : List (List ℤ)) (heven : Even cost.length) (k : ℕ),
      k ≤ cost.length / 2 →
      let sk := (edmondsPhase cost.length (intCostAt (symShiftCost cost)))^[k]
        (initEdmondsState cost.length)
      EdmondsBaseInv cost.length (intCostAt (symShiftCost cost)) sk ∧
      unmatchedCount cost.length sk + 2 * k = cost.length := by
    intro cost heven k
    obtain ⟨hW0, hsym, hnn, hev, hbd⟩ := hsym_props cost
    induction k with
    | zero =>
      intro _
      refine ⟨edmondsBaseInv_initEdmondsState hnn, ?_⟩
      simp only [unmatchedCount_eq]; rw [Function.iterate_zero_apply]
      have hfil : ((List.range cost.length).filter fun v =>
          ((initEdmondsState cost.length).mate.getD v none).isNone) = List.range cost.length :=
        List.filter_eq_self.mpr fun v hv => by
          have hvlt := List.mem_range.mp hv
          simp only [initEdmondsState_eq, List.getD_eq_getElem?_getD, List.getElem?_replicate, hvlt,
            ↓reduceIte, Option.getD_some, Option.isNone_none]
      rw [hfil, List.length_range]; omega
    | succ k ih =>
      intro hk
      obtain ⟨hbk, hunmk⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      have hunm2 : 2 ≤ unmatchedCount cost.length
          ((edmondsPhase cost.length (intCostAt (symShiftCost cost)))^[k]
            (initEdmondsState cost.length)) := by
        rcases heven with ⟨m, hm⟩; omega
      have hsp := edmondsPhase_spec hW0 hsym hev hbd hbk hunm2
      exact ⟨hsp.1, by omega⟩
  let inv : List (List ℤ) → ℕ → (ℕ × EdmondsState) → Prop := fun cost i st =>
    let n := cost.length
    let cTab := symShiftCost cost
    let c := intCostAt cTab
    let W : ℤ := 2 * (2 ^ (encIntTable cost).length : ℤ)
    let P := 5 * n + 2
    st.1 = i % P ∧
    EdmondsSizeInv n i W st.2 ∧
    (Even n → i ≤ (n / 2) * P →
      if i % P = 0 then
        st.2 = (edmondsPhase n c)^[i / P] (initEdmondsState n)
      else
        st.2 = (edmondsPhaseStep n c)^[i % P - 1]
          (initPhase n ((edmondsPhase n c)^[i / P] (initEdmondsState n))) ∧
        ((st.2.augmented = true ∧ EdmondsBaseInv n c st.2) ∨
         (st.2.augmented = false ∧ EdmondsPhaseInv n c st.2 ∧
          unmatchedCount n st.2 + 2 * (i / P) = n)))
  have hiter := iterateWith_spec (encIn := encIntTable) (encPar := encPar) (encState := encSt)
    (par := fun cost => (cost.length, symShiftCost cost))
    (count := fun cost =>
      if cost.length % 2 == 0 then (cost.length / 2) * (5 * cost.length + 2) else 0)
    (init := fun cost => (0, initEdmondsState cost.length))
    (step := edmondsFlatStep)
    (hn.prod computableInPolyTime_symShiftCost) hcount hinit hstep inv
    (fun cost => ⟨by simp, edmondsSizeInv_initEdmondsState _ _, fun _ _ => by simp⟩)
    (fun cost i st hi hst => by
      set n := cost.length
      set cTab := symShiftCost cost
      set c := intCostAt cTab
      set W : ℤ := 2 * (2 ^ (encIntTable cost).length : ℤ)
      set P := 5 * n + 2
      have hPpos : 0 < P := by omega
      have hev_n : Even n := by
        by_cases hm : (n % 2 == 0) = true
        · have h0 : n % 2 = 0 := beq_iff_eq.mp hm; exact ⟨n / 2, by omega⟩
        · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hi; omega
      have hi_lt : i < (n / 2) * P := by
        have hm : (n % 2 == 0) = true := beq_iff_eq.mpr (by rcases hev_n with ⟨m, hm⟩; omega)
        simpa [hm] using hi
      obtain ⟨hr_eq, hsz, hlog⟩ := hst
      have hlog' := hlog hev_n (le_of_lt hi_lt)
      obtain ⟨hW0, hsym, _, hev, hbd⟩ := hsym_props cost
      set k := i / P
      set r := i % P
      have hr_lt : r < P := Nat.mod_lt i hPpos
      have hk_lt : k < n / 2 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi_lt)
      have hdivmod : P * k + r = i := Nat.div_add_mod i P
      simp only [edmondsFlatStep_eq]
      rw [hr_eq]
      by_cases hr0 : r = 0
      · have hmod1 : (i + 1) % (5 * cost.length + 2) = 1 := by
          have h1 : i + 1 = P * k + 1 := by omega
          rw [show 5 * cost.length + 2 = P from rfl, h1, Nat.mul_add_mod_self_left,
            Nat.mod_eq_of_lt (by omega)]
        have hdiv1 : (i + 1) / (5 * cost.length + 2) = k := by
          have h1 : i + 1 = P * k + 1 := by omega
          rw [show 5 * cost.length + 2 = P from rfl, h1, Nat.mul_add_div hPpos,
            Nat.div_eq_of_lt (by omega), Nat.add_zero]
        simp only [hr0, beq_self_eq_true, ↓reduceIte] at hlog' ⊢
        obtain ⟨hbk, hunmk⟩ := hphase_base cost hev_n k (le_of_lt hk_lt)
        have hph1 := edmondsPhaseInv_initPhase hev (hlog' ▸ hbk)
        refine ⟨hmod1.symm, edmondsSizeInv_mono hW0 (by omega) (edmondsSizeInv_initPhase hsz),
          fun _ _ => ?_⟩
        dsimp only
        rw [hmod1, hdiv1, hlog']
        simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, Function.iterate_zero_apply]
        exact ⟨rfl, Or.inr ⟨hph1.not_aug, by simpa [hlog'] using hph1,
          by simp only [unmatchedCount_eq]; exact hunmk⟩⟩
      · have hne0 : (r == 0) = false := beq_false_of_ne hr0
        simp only [hne0, Bool.false_eq_true, ↓reduceIte]
        simp only [hr0, ↓reduceIte] at hlog'
        obtain ⟨hseq, hbr⟩ := hlog'
        have hstep_res : EdmondsSizeInv n (i + 1) W (edmondsPhaseStep n c st.2) ∧
            (((edmondsPhaseStep n c st.2).augmented = true ∧
              EdmondsBaseInv n c (edmondsPhaseStep n c st.2)) ∨
             ((edmondsPhaseStep n c st.2).augmented = false ∧
              EdmondsPhaseInv n c (edmondsPhaseStep n c st.2) ∧
              unmatchedCount n (edmondsPhaseStep n c st.2) + 2 * k = n)) := by
          rcases hbr with ⟨haug, hbase⟩ | ⟨_, hph, hunm⟩
          · have hfix : edmondsPhaseStep n c st.2 = st.2 := by
              simp only [edmondsPhaseStep_eq]; simp [haug]
            rw [hfix]
            exact ⟨edmondsSizeInv_mono hW0 (by omega) hsz, Or.inl ⟨haug, hbase⟩⟩
          · have hunm2 : 2 ≤ unmatchedCount n st.2 := by
              rcases hev_n with ⟨m, hm⟩
              change n = m + m at hm
              change unmatchedCount n st.2 + 2 * k = n at hunm
              omega
            have hpr := edmondsPhaseStep_preserves_size hW0 hsym hev hbd hph hunm2 hsz
            refine ⟨hpr.1, ?_⟩
            rcases hpr.2 with h1 | ⟨h2, h3, h4⟩
            · exact Or.inl h1
            · exact Or.inr ⟨h2, h3, by
                have h4' : unmatchedCount n (edmondsPhaseStep n c st.2) = unmatchedCount n st.2 :=
                  h4
                change unmatchedCount n st.2 + 2 * k = n at hunm
                omega⟩
        by_cases hrlast : r = 5 * n + 1
        · have hmod0 : (i + 1) % (5 * cost.length + 2) = 0 := by
            have h1 : i + 1 = (k + 1) * P := by dsimp only [P] at hdivmod ⊢; linarith
            rw [show 5 * cost.length + 2 = P from rfl, h1, Nat.mul_mod_left]
          have hdiv1 : (i + 1) / (5 * cost.length + 2) = k + 1 := by
            have h1 : i + 1 = (k + 1) * P := by dsimp only [P] at hdivmod ⊢; linarith
            rw [show 5 * cost.length + 2 = P from rfl, h1, Nat.mul_div_left _ hPpos]
          simp only [hrlast, beq_self_eq_true, ↓reduceIte]
          refine ⟨hmod0.symm, hstep_res.1, fun _ _ => ?_⟩
          dsimp only
          rw [hmod0, hdiv1]
          simp only [↓reduceIte]
          rw [hseq, ← Function.iterate_succ_apply' (edmondsPhaseStep n c) (r - 1)]
          have h5n1 : (r - 1).succ = 5 * n + 1 := by omega
          rw [h5n1, Function.iterate_succ_apply'
            (edmondsPhase cost.length (intCostAt (symShiftCost cost))) k]
          rfl
        · have hneLast : (r == 5 * n + 1) = false := beq_false_of_ne hrlast
          have hmod_inc : (i + 1) % (5 * cost.length + 2) = r + 1 := by
            have h1 : i + 1 = P * k + (r + 1) := by omega
            rw [show 5 * cost.length + 2 = P from rfl, h1, Nat.mul_add_mod_self_left,
              Nat.mod_eq_of_lt (by dsimp only [P]; omega)]
          have hdiv_eq : (i + 1) / (5 * cost.length + 2) = k := by
            have h1 : i + 1 = P * k + (r + 1) := by omega
            rw [show 5 * cost.length + 2 = P from rfl, h1, Nat.mul_add_div hPpos,
              Nat.div_eq_of_lt (by dsimp only [P]; omega), Nat.add_zero]
          simp only [hneLast, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hmod_inc.symm, hstep_res.1, fun _ _ => ?_⟩
          dsimp only
          rw [hmod_inc, hdiv_eq]
          have hne_mod : r + 1 ≠ 0 := by omega
          simp only [hne_mod, ↓reduceIte, Nat.add_sub_cancel]
          refine ⟨?_, hstep_res.2⟩
          rw [hseq, ← Function.iterate_succ_apply' (edmondsPhaseStep n c) (r - 1)]
          have hsub : (r - 1).succ = r := by omega
          rw [hsub])
    (size := fun cost =>
      let L := (encIntTable cost).length
      let K := 3 * L ^ 2 + L
      let Bw := 3 * L + 20
      let bSz := 2 * ((2 * L + 3) * (2 * (L + K) + 1)) + 1 +
        (2 * ((2 * L + 3) * (2 * (3 * L + 1) + 1)) + 1 +
        (2 * (L * (2 * L + 1)) + 1 + (2 * (Bw + 1) + 2)))
      2 * (5 * L + 2) + 1 +
        (2 * (L * (2 * (L + 1) + 1)) + 1 +
        (2 * (L * (2 * (Bw + 1) + 1)) + 1 +
        (2 * (K * (2 * bSz + 1)) + 1 +
        (2 * (L * (2 * (L + K) + 1)) + 1 +
        (2 * ((L + K) * 5) + 1 +
        (2 * ((L + K) * (2 * (3 * L + 2) + 1)) + 2)))))))
    (by
      dsimp only
      refine PolyBounded.of_forall_le 5000 6 fun cost => ?_
      set L := (encIntTable cost).length
      have hpow_le : ∀ a ≤ 6, L ^ a ≤ L ^ 6 + 1 := fun a ha => by
        cases L with
        | zero => cases a <;> simp
        | succ m => exact (Nat.pow_le_pow_right (by omega) ha).trans (Nat.le_succ _)
      have h1 : (L + 1) ^ 6 = L ^ 6 + 6 * L ^ 5 + 15 * L ^ 4 + 20 * L ^ 3 +
          15 * L ^ 2 + 6 * L + 1 := by ring
      have hL1 := hpow_le 1 (by omega)
      have hL2 := hpow_le 2 (by omega)
      have hL3 := hpow_le 3 (by omega)
      have hL4 := hpow_le 4 (by omega)
      have hL5 := hpow_le 5 (by omega)
      have hexp :
          2 * (5 * L + 2) + 1 +
            (2 * (L * (2 * (L + 1) + 1)) + 1 +
            (2 * (L * (2 * (3 * L + 20 + 1) + 1)) + 1 +
            (2 * ((3 * L ^ 2 + L) * (2 * (2 * ((2 * L + 3) * (2 * (L + (3 * L ^ 2 + L)) + 1)) + 1 +
              (2 * ((2 * L + 3) * (2 * (3 * L + 1) + 1)) + 1 +
              (2 * (L * (2 * L + 1)) + 1 + (2 * (3 * L + 20 + 1) + 2)))) + 1)) + 1 +
            (2 * (L * (2 * (L + (3 * L ^ 2 + L)) + 1)) + 1 +
            (2 * ((L + (3 * L ^ 2 + L)) * 5) + 1 +
            (2 * ((L + (3 * L ^ 2 + L)) * (2 * (3 * L + 2) + 1)) + 2)))))) =
          12 + L * 430 + L ^ 2 * 1302 + L ^ 3 * 1376 + L ^ 4 * 1056 + L ^ 5 * 288 := by ring
      omega)
    (fun cost i st hi hst => by
      obtain ⟨hr_eq, hsz, _⟩ := hst
      set n := cost.length
      set L := (encIntTable cost).length
      have hnL : n ≤ L := SizedListEncoding.length_le (encA := encList encIntBin)
        (encL := encIntTable) cost
      have hiK : i ≤ 3 * L ^ 2 + L := by
        by_cases hm : (n % 2 == 0) = true
        · simp only [hm, ↓reduceIte] at hi
          have hdiv : n / 2 ≤ L := (Nat.div_le_self n 2).trans hnL
          have h5 : 5 * n + 2 ≤ 5 * L + 2 := by omega
          have hprod : (n / 2) * (5 * n + 2) ≤ L * (5 * L + 2) := Nat.mul_le_mul hdiv h5
          have hsq : L * (5 * L + 2) = 5 * L ^ 2 + 2 * L := by ring
          -- Actually `n / 2 * (5 * n + 2) ≤ (L / 2) * (5 * L + 2)`:
          have h2 : 2 * (n / 2) ≤ L := by omega
          have h3 : 2 * ((n / 2) * (5 * n + 2)) ≤ L * (5 * L + 2) := by
            calc 2 * ((n / 2) * (5 * n + 2)) = (2 * (n / 2)) * (5 * n + 2) := by ring
              _ ≤ L * (5 * L + 2) := Nat.mul_le_mul h2 h5
          nlinarith
        · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hi; omega
      have hrL : st.1 ≤ 5 * L + 2 := by
        rw [hr_eq]; exact (Nat.mod_lt i (by omega)).le.trans (by omega)
      have hdualSize : ∀ z : ℤ,
          -(2 * (i : ℤ) * (2 * (2 ^ L : ℤ))) ≤ z → z ≤ 2 * (i : ℤ) * (2 * (2 ^ L : ℤ)) →
          z.natAbs.size ≤ 3 * L + 20 := by
        intro z h1 h2
        apply int_size_le_of_abs_le_pow
        have h4i : 4 * i < 2 ^ (2 * L + 20) := by
          have hpowL : L < 2 ^ L := Nat.lt_two_pow_self
          have h2L : 2 ^ (2 * L + 20) = 2 ^ 20 * (2 ^ L * 2 ^ L) := by
            rw [Nat.pow_add, two_mul, Nat.pow_add]; ring
          have hsq : L ^ 2 < 2 ^ L * 2 ^ L := by
            have := Nat.mul_lt_mul_of_lt_of_lt hpowL hpowL; simpa [pow_two] using this
          nlinarith [Nat.one_le_two_pow (n := L)]
        have hmul : 4 * i * 2 ^ L < 2 ^ (3 * L + 20) := by
          have : 2 ^ (3 * L + 20) = 2 ^ (2 * L + 20) * 2 ^ L := by
            rw [← Nat.pow_add]; congr 1; omega
          rw [this]
          exact Nat.mul_lt_mul_of_pos_right h4i (Nat.two_pow_pos L)
        have habs : (z.natAbs : ℤ) ≤ ((4 * i * 2 ^ L : ℕ) : ℤ) :=
          calc (z.natAbs : ℤ) ≤ 2 * (i : ℤ) * (2 * (2 ^ L : ℤ)) := by omega
            _ = ((4 * i * 2 ^ L : ℕ) : ℤ) := by push_cast; ring
        exact lt_of_le_of_lt (Int.ofNat_le.mp habs) hmul
      have hySize : ∀ z ∈ st.2.y, z.natAbs.size ≤ 3 * L + 20 := fun z hz => by
        obtain ⟨h1, h2⟩ := hsz.y_bnd z hz
        have hW0 : (0 : ℤ) ≤ 2 * (2 ^ L : ℤ) := by positivity
        exact hdualSize z (by nlinarith) (by nlinarith)
      set K := 3 * L ^ 2 + L
      set Bw := 3 * L + 20
      set bSz := 2 * ((2 * L + 3) * (2 * (L + K) + 1)) + 1 +
        (2 * ((2 * L + 3) * (2 * (3 * L + 1) + 1)) + 1 +
        (2 * (L * (2 * L + 1)) + 1 + (2 * (Bw + 1) + 2)))
      have hmateL : st.2.mate.length ≤ L := hsz.mate_len ▸ hnL
      have hyL : st.2.y.length ≤ L := hsz.y_len ▸ hnL
      have htopL : st.2.top.length ≤ L := hsz.top_len ▸ hnL
      have hblL : st.2.blossoms.length ≤ K := hsz.bloss_len.trans hiK
      have hlblL : st.2.label.length ≤ L + K := by rw [hsz.lbl_len]; omega
      have hteL : st.2.treeEdge.length ≤ L + K := by rw [hsz.te_len]; omega
      have hmateE := length_encList_optUnary_le st.2.mate L L hmateL
        (fun o ho x hx => (hsz.mate_lt o ho x hx).le.trans hnL)
      have hyE := length_encList_intBin_le st.2.y L Bw hyL hySize
      have hblE : (encList encBlossom st.2.blossoms).length ≤ K * (2 * bSz + 1) := by
        refine (length_encList_le encBlossom st.2.blossoms (b := bSz) fun B hB => ?_).trans
          (Nat.mul_le_mul_right _ hblL)
        have h1 := length_encBlossom_of_sizeInv hsz hdualSize B hB
        have hmul1 : (2 * n + 3) * (2 * (n + i) + 1) ≤ (2 * L + 3) * (2 * (L + K) + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hmul2 : (2 * n + 3) * (2 * (3 * n + 1) + 1) ≤ (2 * L + 3) * (2 * (3 * L + 1) + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hmul3 : n * (2 * n + 1) ≤ L * (2 * L + 1) := Nat.mul_le_mul hnL (by omega)
        omega
      have htopE := length_encList_unary_le st.2.top L (L + K) htopL
        (fun b hb => (hsz.top_lt b hb).le.trans (by omega))
      have hlblE := length_encList_unary_le st.2.label (L + K) 2 hlblL hsz.lbl_le
      have hteE := length_encList_optEdge_le st.2.treeEdge (L + K) L hteL
        (fun o ho e he => let ⟨a, b⟩ := hsz.te_lt o ho e he; ⟨a.le.trans hnL, b.le.trans hnL⟩)
      have hbool : (encBool st.2.augmented).length = 1 := by cases st.2.augmented <;> rfl
      simp only [encSt, length_encPair, encEdmondsState_length_eq,
        encUnary_apply, List.length_replicate, hbool]
      dsimp only [K, Bw, bSz] at hrL hmateE hyE hblE htopE hlblE hteE ⊢
      omega)
  have hres := ComputableInPolyTime.ite
    (unary_beq (computableInPolyTime_unary_mod' hn (const 2)) (const 0))
    (encEdmondsState_mate_polyTime hiter.1.snd')
    (const (encOut := encList (encOption encUnary)) [])
  have hEq : (fun cost : List (List ℤ) =>
      if (cost.length % 2 == 0) = true then
        ((edmondsFlatStep (cost.length, symShiftCost cost))^[
          if (cost.length % 2 == 0) = true then (cost.length / 2) * (5 * cost.length + 2) else 0]
          (0, initEdmondsState cost.length)).2.mate
      else []) = edmondsMinWeightPerfectMatchingTable := by
    funext cost; unfold edmondsMinWeightPerfectMatchingTable; dsimp only
    split_ifs <;> simp
  exact Eq.subst (motive :=
    fun f => ComputableInPolyTime f encIntTable (encList (encOption encUnary)))
    hEq hres

/-- On any even-sized symmetric integer cost matrix `cost`, `edmondsMinWeightPerfectMatchingTable`
produces the same matching as `edmondsMinWeightPerfectMatching cost.length (intCostAt cost)`. -/
theorem edmondsMinWeightPerfectMatchingTable_eq (cost : List (List ℤ))
    (heven : Even cost.length)
    (hsym : ∀ u < cost.length, ∀ v < cost.length, intCostAt cost u v = intCostAt cost v u) :
    edmondsMinWeightPerfectMatchingTable cost =
      edmondsMinWeightPerfectMatching cost.length (intCostAt cost) := by
  set n := cost.length
  have hm : (n % 2 == 0) = true := beq_iff_eq.mpr (by rcases heven with ⟨k, hk⟩; omega)
  unfold edmondsMinWeightPerfectMatchingTable
  simp only [n, hm, ↓reduceIte]
  rw [edmondsFlatStep_solveEven]
  dsimp only
  set sym := (List.range n).map fun u =>
    (List.range n).map fun v => intCostAt cost (min u v) (max u v)
  have hsym_eq : ∀ u < n, ∀ v < n, intCostAt sym u v = intCostAt cost u v := by
    intro u hu v hv
    simp only [sym, intCostAt_eq, getD_map_range _ _ _ _ hu, getD_map_range _ _ _ _ hv]
    by_cases hle : u ≤ v
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle)]
      exact hsym v hv u hu
  have hmin_eq : minCostEntry n (intCostAt sym) = minCostEntry n (intCostAt cost) := by
    simp only [minCostEntry_eq]
    have hfold : ∀ (us : List ℕ) (acc : ℤ), (∀ u ∈ us, u < n) →
        us.foldl (fun a u => (List.range n).foldl (fun a2 v => min a2 (intCostAt sym u v)) a) acc =
        us.foldl (fun a u =>
          (List.range n).foldl (fun a2 v => min a2 (intCostAt cost u v)) a) acc := by
      intro us; induction us with
      | nil => intro acc _; rfl
      | cons u rest ih =>
        intro acc hus; simp only [List.foldl_cons]
        have hin : ∀ (vs : List ℕ) (a : ℤ), (∀ v ∈ vs, v < n) →
            vs.foldl (fun a2 v => min a2 (intCostAt sym u v)) a =
            vs.foldl (fun a2 v => min a2 (intCostAt cost u v)) a := by
          intro vs; induction vs with
          | nil => intro a _; rfl
          | cons v r ihv =>
            intro a hvs; simp only [List.foldl_cons]
            rw [hsym_eq u (hus u List.mem_cons_self) v (hvs v List.mem_cons_self)]
            exact ihv _ (fun y hy => hvs y (List.mem_cons_of_mem v hy))
        rw [hin (List.range n) acc (fun v hv => List.mem_range.mp hv)]
        exact ih _ (fun x hx => hus x (List.mem_cons_of_mem u hx))
    exact hfold (List.range n) 0 (fun u hu => List.mem_range.mp hu)
  have hc_eq : ∀ u < n, ∀ v < n,
      intCostAt (symShiftCost cost) u v =
        2 * (intCostAt cost u v - minCostEntry n (intCostAt cost)) := by
    intro u hu v hv
    simp only [intCostAt_eq, symShiftCost_eq]
    rw [getD_map_range _ _ _ _ hu, getD_map_range _ _ _ _ hv]
    change 2 * (intCostAt sym u v - minCostEntry n (intCostAt sym)) = _
    rw [hsym_eq u hu v hv, hmin_eq]
    rfl
  have hstep_congr : ∀ (c₁ c₂ : ℕ → ℕ → ℤ) (s : EdmondsState),
      (∀ u < n, ∀ v < n, c₁ u v = c₂ u v) →
      edmondsPhaseStep n c₁ s = edmondsPhaseStep n c₂ s := by
    intro c₁ c₂ s hc
    have hte : findTightEdge n c₁ s = findTightEdge n c₂ s := by
      simp only [findTightEdge_eq]
      have h1 : ∀ (us : List ℕ), (∀ u ∈ us, u < n) →
          us.findSome? (fun u =>
            let bu := s.top.getD u u
            if s.label.getD bu 0 == 1 then
              (List.range n).findSome? fun v =>
                let bv := s.top.getD v v
                let lv := s.label.getD bv 0
                if bu != bv && (lv == 0 || lv == 1) &&
                    c₁ u v - s.y.getD u 0 - s.y.getD v 0 == 0 then some (u, v) else none
            else none) =
          us.findSome? (fun u =>
            let bu := s.top.getD u u
            if s.label.getD bu 0 == 1 then
              (List.range n).findSome? fun v =>
                let bv := s.top.getD v v
                let lv := s.label.getD bv 0
                if bu != bv && (lv == 0 || lv == 1) &&
                    c₂ u v - s.y.getD u 0 - s.y.getD v 0 == 0 then some (u, v) else none
            else none) := by
        intro us; induction us with
        | nil => intro _; rfl
        | cons u r ih =>
          intro hus; simp only [List.findSome?_cons]
          have hin : ∀ (vs : List ℕ), (∀ v ∈ vs, v < n) →
              vs.findSome? (fun v =>
                let bv := s.top.getD v v; let lv := s.label.getD bv 0
                if s.top.getD u u != bv && (lv == 0 || lv == 1) &&
                    c₁ u v - s.y.getD u 0 - s.y.getD v 0 == 0 then some (u, v) else none) =
              vs.findSome? (fun v =>
                let bv := s.top.getD v v; let lv := s.label.getD bv 0
                if s.top.getD u u != bv && (lv == 0 || lv == 1) &&
                    c₂ u v - s.y.getD u 0 - s.y.getD v 0 == 0 then some (u, v) else none) := by
            intro vs; induction vs with
            | nil => intro _; rfl
            | cons v rv ihv =>
              intro hvs; simp only [List.findSome?_cons]
              rw [hc u (hus u List.mem_cons_self) v (hvs v List.mem_cons_self),
                ihv (fun y hy => hvs y (List.mem_cons_of_mem v hy))]
          rw [hin (List.range n) (fun v hv => List.mem_range.mp hv),
            ih (fun x hx => hus x (List.mem_cons_of_mem u hx))]
      exact h1 (List.range n) (fun u hu => List.mem_range.mp hu)
    have hcd : computeDelta n c₁ s = computeDelta n c₂ s := by
      simp only [computeDelta_eq]
      have h1 : ∀ (us : List ℕ) (acc : Option ℤ), (∀ u ∈ us, u < n) →
          us.foldl (fun a u =>
            if s.label.getD (s.top.getD u u) 0 == 1 then
              (List.range n).foldl (fun a2 v =>
                let bu := s.top.getD u u; let bv := s.top.getD v v
                if bu != bv then
                  let lv := s.label.getD bv 0; let rc := c₁ u v - s.y.getD u 0 - s.y.getD v 0
                  if lv == 0 then optMinInt a2 (some rc)
                  else if lv == 1 then optMinInt a2 (some (rc / 2)) else a2
                else a2) a
            else a) acc =
          us.foldl (fun a u =>
            if s.label.getD (s.top.getD u u) 0 == 1 then
              (List.range n).foldl (fun a2 v =>
                let bu := s.top.getD u u; let bv := s.top.getD v v
                if bu != bv then
                  let lv := s.label.getD bv 0; let rc := c₂ u v - s.y.getD u 0 - s.y.getD v 0
                  if lv == 0 then optMinInt a2 (some rc)
                  else if lv == 1 then optMinInt a2 (some (rc / 2)) else a2
                else a2) a
            else a) acc := by
        intro us; induction us with
        | nil => intro acc _; rfl
        | cons u r ih =>
          intro acc hus; simp only [List.foldl_cons]
          have hin : ∀ (vs : List ℕ) (a : Option ℤ), (∀ v ∈ vs, v < n) →
              vs.foldl (fun a2 v =>
                let bu := s.top.getD u u; let bv := s.top.getD v v
                if bu != bv then
                  let lv := s.label.getD bv 0; let rc := c₁ u v - s.y.getD u 0 - s.y.getD v 0
                  if lv == 0 then optMinInt a2 (some rc)
                  else if lv == 1 then optMinInt a2 (some (rc / 2)) else a2
                else a2) a =
              vs.foldl (fun a2 v =>
                let bu := s.top.getD u u; let bv := s.top.getD v v
                if bu != bv then
                  let lv := s.label.getD bv 0; let rc := c₂ u v - s.y.getD u 0 - s.y.getD v 0
                  if lv == 0 then optMinInt a2 (some rc)
                  else if lv == 1 then optMinInt a2 (some (rc / 2)) else a2
                else a2) a := by
            intro vs; induction vs with
            | nil => intro a _; rfl
            | cons v rv ihv =>
              intro a hvs; simp only [List.foldl_cons]
              rw [hc u (hus u List.mem_cons_self) v (hvs v List.mem_cons_self)]
              exact ihv _ (fun y hy => hvs y (List.mem_cons_of_mem v hy))
          rw [hin (List.range n) acc (fun v hv => List.mem_range.mp hv)]
          exact ih _ (fun x hx => hus x (List.mem_cons_of_mem u hx))
      have hdEdges := h1 (List.range n) none (fun u hu => List.mem_range.mp hu)
      exact congrArg (fun d => (List.range s.blossoms.length).foldl
        (fun acc idx =>
          let bId := n + idx
          if isTopBlossom n s bId && (s.label.getD bId 0 == 2) then
            optMinInt acc (some ((s.blossoms.getD idx defaultBlossom).dual / 2))
          else acc) d) hdEdges
    simp only [edmondsPhaseStep_eq]; rw [hte, hcd]
  have hph_congr : ∀ s, edmondsPhase n (intCostAt (symShiftCost cost)) s =
      edmondsPhase n (fun u v => 2 * (intCostAt cost u v - minCostEntry n (intCostAt cost))) s := by
    intro s; simp only [edmondsPhase_eq]
    have hiter_eq : ∀ k x, (edmondsPhaseStep n (intCostAt (symShiftCost cost)))^[k] x =
        (edmondsPhaseStep n (fun u v => 2 * (intCostAt cost u v -
          minCostEntry n (intCostAt cost))))^[k] x := by
      intro k; induction k with
      | zero => intro x; rfl
      | succ k ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hstep_congr _ _ _ hc_eq]
    exact hiter_eq _ _
  have hsol_congr : ∀ k x, (edmondsPhase n (intCostAt (symShiftCost cost)))^[k] x =
      (edmondsPhase n (fun u v => 2 * (intCostAt cost u v -
        minCostEntry n (intCostAt cost))))^[k] x := by
    intro k; induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      hph_congr]
  simp only [edmondsMinWeightPerfectMatching_eq, edmondsSolveEven_eq]
  rw [hsol_congr]

end Papers.arxiv_2311_17010

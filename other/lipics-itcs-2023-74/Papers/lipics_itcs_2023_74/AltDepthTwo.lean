module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ikenmeyer, Balagopal Komarath, and
   Nitin Saurabh, "Karchmer-Wigderson Games for Hazard-Free Computation", lipics-itcs-2023-74,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.74. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_74.AltDepthTwoBase
import CslibFrontier.Algorithms.Lean.Huffman.Kraft
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Hazard-Free Alternation-Depth-Two Upper Bound and Theorem 31 (Section 7)

This module proves the matching upper bound for Theorem 31 by constructing a depth-`(2 * n + 2)`
hazard-free DNF for `MUX_n` using balanced conjunctions and the constructive binary Kraft converse
(`Cslib.Algorithms.Lean.Huffman.exists_isPrefixFree_of_kraft_nat`), and establishes:
* **Theorem 31** (`thm31_alt_depth_two`): for all `n ≥ 2`, `depth_2^u(MUX_n) = 2 * n + 2`.
-/

public section

namespace Papers.lipics_itcs_2023_74

open Cslib Cslib.Circuits

/-! ### Kraft Capacity Bound for `muxPrimeImp` Lengths -/

private theorem two_pow_clog_le_two_mul_sub_one {m : ℕ} (hm : 0 < m) :
    2 ^ Nat.clog 2 m ≤ 2 * m - 1 := by
  by_cases hm1 : m = 1
  · subst hm1; norm_num
  · have hm2 : 2 ≤ m := by omega
    have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by decide) hm2
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m := by
      simpa [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 (by omega : 1 < m)
    calc
      2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      _ ≤ 2 * (m - 1) := Nat.mul_le_mul_left 2 (by omega)
      _ ≤ 2 * m - 1 := by omega

private theorem poly_three_pow_le_two_four_pow (n : ℕ) (hn : 1 ≤ n) :
    (4 * n - 3) * 3 ^ (n - 1) ≤ 2 * 4 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have ihm := ih (by omega)
      by_cases hm : m < 3
      · interval_cases m <;> decide
      · have hm3 : 3 ≤ m := by omega
        calc
          (4 * (m + 2) - 3) * 3 ^ (m + 2 - 1)
              = (4 * m + 5) * 3 * 3 ^ m := by
            rw [show m + 2 - 1 = m + 1 by omega,
              show 4 * (m + 2) - 3 = 4 * m + 5 by omega, pow_succ']
            ring
          _ ≤ 4 * (4 * (m + 1) - 3) * 3 ^ m := by
            apply Nat.mul_le_mul_right
            omega
          _ = 4 * ((4 * (m + 1) - 3) * 3 ^ (m + 1 - 1)) := by
            rw [show m + 1 - 1 = m by omega]
            ring
          _ ≤ 4 * (2 * 4 ^ (m + 1)) := Nat.mul_le_mul_left 4 ihm
          _ = 2 * 4 ^ (m + 2) := by
            rw [pow_succ']
            ring

private theorem sum_two_pow_clog_muxPrimeImp_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ σ : TernaryString n, 2 ^ Nat.clog 2 (stableCount (muxPrimeImp σ)) ≤ 2 ^ (2 * n + 2) := by
  have : NeZero n := ⟨by omega⟩
  have h1 : ∀ σ : TernaryString n,
      2 ^ Nat.clog 2 (stableCount (muxPrimeImp σ)) ≤
        2 * stableCount σ + 2 * 2 ^ uCount σ - 1 := by
    intro σ
    rw [stableCount_muxPrimeImp]
    have hpos : 0 < stableCount σ + 2 ^ uCount σ := Nat.add_pos_right _ (Nat.pow_pos (by decide))
    exact (two_pow_clog_le_two_mul_sub_one hpos).trans (by omega)
  calc
    ∑ σ : TernaryString n, 2 ^ Nat.clog 2 (stableCount (muxPrimeImp σ))
        ≤ ∑ σ : TernaryString n, (2 * stableCount σ + 2 * 2 ^ uCount σ - 1) :=
      Finset.sum_le_sum fun σ _ => h1 σ
    _ ≤ ∑ σ : TernaryString n, (2 * stableCount σ + 2 * 2 ^ uCount σ) - 3 ^ n := by
      have hge1 : ∀ σ ∈ (Finset.univ : Finset (TernaryString n)),
          1 ≤ 2 * stableCount σ + 2 * 2 ^ uCount σ := fun σ _ => by
        have : 1 ≤ 2 ^ uCount σ := Nat.one_le_pow _ _ (by decide)
        omega
      have hsub := Finset.sum_tsub_distrib (s := (Finset.univ : Finset (TernaryString n)))
        (f := fun σ => 2 * stableCount σ + 2 * 2 ^ uCount σ) (g := fun _ => 1) hge1
      have hcard : ∑ _ : TernaryString n, 1 = 3 ^ n := by
        simp [Fintype.card_option, Fintype.card_bool]
      omega
    _ = 2 * (2 * n * 3 ^ (n - 1)) + 2 * 4 ^ n - 3 ^ n := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_stableCount n, sum_two_pow_uCount n]
      have hn0 : n ≠ 0 := by omega
      simp [hn0]
    _ = (4 * n - 3) * 3 ^ (n - 1) + 2 * 4 ^ n := by
      have h3 : 3 ^ n = 3 * 3 ^ (n - 1) := by
        cases n with | zero => omega | succ m => simp [pow_succ']
      have hle : 3 ^ n ≤ 2 * (2 * n * 3 ^ (n - 1)) := by
        rw [h3]
        calc
          3 * 3 ^ (n - 1) ≤ (4 * n) * 3 ^ (n - 1) :=
            Nat.mul_le_mul_right (3 ^ (n - 1)) (by omega)
          _ = 2 * (2 * n * 3 ^ (n - 1)) := by ring
      have h4n : 2 * (2 * n * 3 ^ (n - 1)) - 3 ^ n = (4 * n - 3) * 3 ^ (n - 1) := by
        rw [h3, Nat.sub_mul]
        ring_nf
      omega
    _ ≤ 2 * 4 ^ n + 2 * 4 ^ n := Nat.add_le_add_right (poly_three_pow_le_two_four_pow n hn) _
    _ = 2 ^ (2 * n + 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, pow_add]
      ring

/-! ### Balanced Conjunctions and Literal Lists for Prime Implicants -/

private def balancedAnd {m : ℕ} (l : List (Formula Boolean.signature m)) :
    Formula Boolean.signature m :=
  match l with
  | [] => Formula.const true
  | [F] => F
  | a :: b :: rest =>
    let k := (a :: b :: rest).length / 2
    (balancedAnd ((a :: b :: rest).take k)).and (balancedAnd ((a :: b :: rest).drop k))
termination_by l.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop, List.length_cons]
    omega

private theorem isPureAnd_balancedAnd {m : ℕ} (l : List (Formula Boolean.signature m))
    (hl : ∀ F ∈ l, IsPureAnd F) : IsPureAnd (balancedAnd l) := by
  fun_induction balancedAnd l with
  | case1 => exact IsPureAnd.const true
  | case2 F => exact hl F (by simp)
  | case3 a b rest k ih1 ih2 =>
    exact IsPureAnd.and
      (ih1 fun F hF => hl F (List.mem_of_mem_take hF))
      (ih2 fun F hF => hl F (List.mem_of_mem_drop hF))

private theorem deMorganDepth_balancedAnd_le {m : ℕ} (l : List (Formula Boolean.signature m))
    (hne : l ≠ []) (hl : ∀ F ∈ l, deMorganDepth F = 0) :
    deMorganDepth (balancedAnd l) ≤ Nat.clog 2 l.length := by
  fun_induction balancedAnd l with
  | case1 => exact absurd rfl hne
  | case2 F =>
    simp [hl F (by simp)]
  | case3 a b rest k ih1 ih2 =>
    have hlen : 2 ≤ (a :: b :: rest).length := by simp
    have hk_pos : 0 < k := by dsimp [k]; omega
    have htake_ne : (a :: b :: rest).take k ≠ [] := by
      intro h
      have := congrArg List.length h
      simp [List.length_take] at this
      omega
    have hdrop_ne : (a :: b :: rest).drop k ≠ [] := by
      intro h
      have := congrArg List.length h
      rw [List.length_drop] at this
      dsimp [k] at this
      omega
    have h1 := ih1 htake_ne fun F hF => hl F (List.mem_of_mem_take hF)
    have h2 := ih2 hdrop_ne fun F hF => hl F (List.mem_of_mem_drop hF)
    have hclog_pos : 0 < Nat.clog 2 (a :: b :: rest).length := Nat.clog_pos (by decide) hlen
    have hlen_bound : ∀ r ≤ ((a :: b :: rest).length + 1) / 2,
        Nat.clog 2 r + 1 ≤ Nat.clog 2 (a :: b :: rest).length := by
      intro r hr
      have hle : Nat.clog 2 r ≤ Nat.clog 2 (a :: b :: rest).length - 1 := by
        rw [Nat.clog_le_iff_le_pow (by decide)]
        have hpow := Nat.le_pow_clog (by decide : 1 < 2) (a :: b :: rest).length
        have heq : 2 ^ Nat.clog 2 (a :: b :: rest).length =
            2 * 2 ^ (Nat.clog 2 (a :: b :: rest).length - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hclog_pos]
        omega
      omega
    have hlen1 : ((a :: b :: rest).take k).length ≤ ((a :: b :: rest).length + 1) / 2 := by
      rw [List.length_take]
      exact le_trans (Nat.min_le_left _ _) (Nat.div_le_div_right (Nat.le_succ _))
    have hlen2 : ((a :: b :: rest).drop k).length ≤ ((a :: b :: rest).length + 1) / 2 := by
      rw [List.length_drop]
      dsimp [k]
      omega
    have hc1 := hlen_bound _ hlen1
    have hc2 := hlen_bound _ hlen2
    rw [deMorganDepth_and]
    exact Nat.add_le_add_right (max_le (h1.trans (Nat.le_sub_of_add_le hc1))
      (h2.trans (Nat.le_sub_of_add_le hc2))) 1 |>.trans (by omega)

private theorem eval_kleene_balancedAnd_true_iff {m : ℕ}
    (l : List (Formula Boolean.signature m)) (α : TernaryString m) :
    (balancedAnd l).eval kleeneInterpretation α = some true ↔
      ∀ F ∈ l, F.eval kleeneInterpretation α = some true := by
  fun_induction balancedAnd l with
  | case1 => simp
  | case2 F => simp
  | case3 a b rest k ih1 ih2 =>
    rw [eval_kleene_and, kleeneAnd_eq_true_iff, ih1, ih2]
    constructor
    · rintro ⟨h1, h2⟩ F hF
      have hsp := List.take_append_drop k (a :: b :: rest)
      rw [← hsp, List.mem_append] at hF
      rcases hF with hF | hF
      · exact h1 F hF
      · exact h2 F hF
    · intro h
      exact ⟨fun F hF => h F (List.mem_of_mem_take hF),
        fun F hF => h F (List.mem_of_mem_drop hF)⟩

private theorem eval_kleene_balancedAnd_false_of_mem {m : ℕ}
    (l : List (Formula Boolean.signature m)) (α : TernaryString m)
    (F : Formula Boolean.signature m) (hF : F ∈ l)
    (hev : F.eval kleeneInterpretation α = some false) :
    (balancedAnd l).eval kleeneInterpretation α = some false := by
  fun_induction balancedAnd l with
  | case1 => simp at hF
  | case2 G =>
    simp only [List.mem_singleton] at hF
    subst hF
    exact hev
  | case3 a b rest k ih1 ih2 =>
    rw [eval_kleene_and, kleeneAnd_eq_false_iff]
    have hsp := List.take_append_drop k (a :: b :: rest)
    rw [← hsp, List.mem_append] at hF
    rcases hF with hF | hF
    · exact Or.inl (ih1 hF)
    · exact Or.inr (ih2 hF)

private theorem length_filter_finRange_eq {m : ℕ} (p : Fin m → Bool) :
    (List.filter p (List.finRange m)).length = (Finset.univ.filter fun i : Fin m => p i).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter p)]
  congr 1
  ext i
  simp

private noncomputable def litsOfMuxPrimeImp {n : ℕ} (σ : TernaryString n) :
    List (Formula Boolean.signature (n + 2 ^ n)) :=
  ((List.finRange n).filterMap fun i =>
    match σ i with
    | some true => some (Formula.input (selIdx n i))
    | some false => some (Formula.input (selIdx n i)).not
    | none => none) ++
  ((List.finRange (2 ^ n)).filterMap fun j =>
    @ite _ (IsResolution σ (bitsOfFin n j)) (Classical.propDecidable _)
      (some (Formula.input (dataIdx n j) : Formula Boolean.signature (n + 2 ^ n)))
      none)

private theorem length_litsOfMuxPrimeImp {n : ℕ} (σ : TernaryString n) :
    (litsOfMuxPrimeImp σ).length = stableCount (muxPrimeImp σ) := by
  classical
  rw [stableCount_muxPrimeImp, litsOfMuxPrimeImp, List.length_append]
  congr 1
  · have h1 : (List.filterMap (fun i : Fin n => match σ i with
        | some true => some (Formula.input (selIdx n i))
        | some false => some (Formula.input (selIdx n i)).not
        | none => none) (List.finRange n)).length =
        (List.filter (fun i : Fin n => (σ i).isSome) (List.finRange n)).length := by
      induction List.finRange n with
      | nil => rfl
      | cons i xs ih =>
        cases h : σ i with
        | none => simp [h, ih]
        | some b => cases b <;> simp [h, ih]
    rw [h1, length_filter_finRange_eq]
    rfl
  · have h2 : (List.filterMap (fun j : Fin (2 ^ n) =>
        @ite _ (IsResolution σ (bitsOfFin n j)) (Classical.propDecidable _)
          (some (Formula.input (dataIdx n j) : Formula Boolean.signature (n + 2 ^ n)))
          none) (List.finRange (2 ^ n))).length =
        (List.filter (fun j : Fin (2 ^ n) =>
          decide (IsResolution σ (bitsOfFin n j)))
          (List.finRange (2 ^ n))).length := by
      induction List.finRange (2 ^ n) with
      | nil => rfl
      | cons j xs ih =>
        by_cases hj : IsResolution σ (bitsOfFin n j) <;>
          simp [hj, ih]
    rw [h2, ← card_isResolution_fin, length_filter_finRange_eq]
    simp

private theorem litsOfMuxPrimeImp_spec {n : ℕ} (σ : TernaryString n) :
    (∀ F ∈ litsOfMuxPrimeImp σ, IsPureAnd F ∧ deMorganDepth F = 0) ∧
    (∀ F ∈ litsOfMuxPrimeImp σ, F.eval kleeneInterpretation (muxPrimeImp σ) = some true) ∧
    (∀ β k, DiffersStableAt (muxPrimeImp σ) β k →
      ∃ F ∈ litsOfMuxPrimeImp σ, F.eval kleeneInterpretation β = some false) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro F hF
    rw [litsOfMuxPrimeImp, List.mem_append] at hF
    rcases hF with hF | hF
    · rcases List.mem_filterMap.mp hF with ⟨i, _, hi⟩
      cases hσ : σ i with
      | none => rw [hσ] at hi; cases hi
      | some b =>
        cases b <;> simp only [hσ, Option.some.injEq] at hi <;> subst hi
        · exact ⟨IsPureAnd.notInput _, by simp⟩
        · exact ⟨IsPureAnd.input _, by simp⟩
    · rcases List.mem_filterMap.mp hF with ⟨j, _, hj⟩
      split_ifs at hj
      cases hj
      exact ⟨IsPureAnd.input _, by simp⟩
  · intro F hF
    rw [litsOfMuxPrimeImp, List.mem_append] at hF
    rcases hF with hF | hF
    · rcases List.mem_filterMap.mp hF with ⟨i, _, hi⟩
      have hsel : muxPrimeImp σ (selIdx n i) = σ i := muxPrimeImp_selIdx σ i
      cases hσ : σ i with
      | none => rw [hσ] at hi; cases hi
      | some b =>
        cases b <;> simp only [hσ, Option.some.injEq] at hi <;> subst hi
        · simp [Formula.eval_input, hsel, hσ, kleeneNot_some]
        · simp [Formula.eval_input, hsel, hσ]
    · rcases List.mem_filterMap.mp hF with ⟨j, _, hj⟩
      split_ifs at hj with hres
      cases hj
      have hdata : muxPrimeImp σ (dataIdx n j) = some true := by
        rw [muxPrimeImp_dataIdx]
        simp [hres]
      simp [Formula.eval_input, hdata]
  · intro β k hk
    rw [differsStableAt_iff] at hk
    by_cases hkn : k.1 < n
    · let i : Fin n := ⟨k.1, hkn⟩
      have hki : k = selIdx n i := Fin.ext rfl
      rw [hki] at hk
      have hsel : muxPrimeImp σ (selIdx n i) = σ i := muxPrimeImp_selIdx σ i
      rw [hsel] at hk
      rcases hk with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · refine ⟨Formula.input (selIdx n i), ?_, ?_⟩
        · rw [litsOfMuxPrimeImp, List.mem_append]
          exact Or.inl (List.mem_filterMap.mpr ⟨i, List.mem_finRange i, by simp [ha]⟩)
        · simp [Formula.eval_input, hb]
      · refine ⟨(Formula.input (selIdx n i)).not, ?_, ?_⟩
        · rw [litsOfMuxPrimeImp, List.mem_append]
          exact Or.inl (List.mem_filterMap.mpr ⟨i, List.mem_finRange i, by simp [ha]⟩)
        · simp [Formula.eval_input, hb, kleeneNot_some]
    · let j : Fin (2 ^ n) := ⟨k.1 - n, by have := k.isLt; omega⟩
      have hkj : k = dataIdx n j := Fin.ext (by rw [dataIdx_val]; dsimp [j]; omega)
      rw [hkj] at hk
      have hdata : muxPrimeImp σ (dataIdx n j) =
          if IsResolution σ (bitsOfFin n j) then some true else none :=
        muxPrimeImp_dataIdx σ j
      rw [hdata] at hk
      split_ifs at hk with hres
      · rcases hk with ⟨_, hb⟩ | ⟨ha, _⟩
        · refine ⟨Formula.input (dataIdx n j), ?_, ?_⟩
          · rw [litsOfMuxPrimeImp, List.mem_append]
            exact Or.inr (List.mem_filterMap.mpr ⟨j, List.mem_finRange j, by simp [hres]⟩)
          · simp [Formula.eval_input, hb]
        · cases ha
      · rcases hk with ⟨ha, _⟩ | ⟨ha, _⟩ <;> cases ha

private theorem exists_differsStableAt_muxPrimeImp_muxPrimeImp0 {n : ℕ}
    (σ τ : TernaryString n) :
    ∃ k : Fin (n + 2 ^ n), DiffersStableAt (muxPrimeImp σ) (muxPrimeImp0 τ) k := by
  by_cases hdiff : ∃ i : Fin n, DiffersStableAt σ τ i
  · obtain ⟨i, hi⟩ := hdiff
    refine ⟨selIdx n i, ?_⟩
    rw [show DiffersStableAt (muxPrimeImp σ) (muxPrimeImp0 τ) (selIdx n i) ↔
      muxKWRel n σ τ (selIdx n i) from Iff.rfl, muxKWRel_selIdx]
    exact hi
  · push Not at hdiff
    let s : BitString n := fun i =>
      match σ i, τ i with
      | some b, _ => b
      | none, some b => b
      | none, none => false
    have hs1 : IsResolution σ s := by
      intro i b hb
      simp [s, hb]
    have hs2 : IsResolution τ s := by
      intro i b hb
      cases hσ : σ i with
      | none => simp [s, hσ, hb]
      | some c =>
        by_contra hne
        have hsd : DiffersStableAt σ τ i := by
          rw [differsStableAt_iff]
          cases b <;> cases c
          · exact False.elim (hne (by simp [s, hσ]))
          · exact Or.inl ⟨hσ, hb⟩
          · exact Or.inr ⟨hσ, hb⟩
          · exact False.elim (hne (by simp [s, hσ]))
        exact hdiff i hsd
    let j : Fin (2 ^ n) := bin s
    refine ⟨dataIdx n j, ?_⟩
    rw [differsStableAt_iff]
    refine Or.inl ⟨?_, ?_⟩
    · classical
      rw [muxPrimeImp_dataIdx]
      simp [j, bitsOfFin_bin, hs1]
    · classical
      rw [muxPrimeImp0_dataIdx]
      simp [j, bitsOfFin_bin, hs2]

/-! ### Prefix-Free OR-Tree Construction and Upper Bound -/

private def orTree {m : ℕ} (d : ℕ)
    (ps : List (List Bool × Formula Boolean.signature m)) :
    Formula Boolean.signature m :=
  match ps.find? (fun q => q.1.isEmpty) with
  | some (_, C) => C
  | none =>
    match d with
    | 0 => Formula.const false
    | d' + 1 =>
      let left := ps.filterMap fun q =>
        match q.1 with | false :: t => some (t, q.2) | _ => none
      let right := ps.filterMap fun q =>
        match q.1 with | true :: t => some (t, q.2) | _ => none
      (orTree d' left).or (orTree d' right)

private theorem isDNF_orTree {m : ℕ} (d : ℕ)
    (ps : List (List Bool × Formula Boolean.signature m))
    (hps : ∀ p ∈ ps, IsPureAnd p.2) : IsDNF (orTree d ps) := by
  induction d generalizing ps with
  | zero =>
    rw [orTree]
    cases hfind : ps.find? (fun q => q.1.isEmpty) with
    | none => exact IsDNF.ofAnd (IsPureAnd.const false)
    | some q => exact IsDNF.ofAnd (hps q (List.mem_of_find?_eq_some hfind))
  | succ d' ih =>
    rw [orTree]
    cases hfind : ps.find? (fun q => q.1.isEmpty) with
    | some q => exact IsDNF.ofAnd (hps q (List.mem_of_find?_eq_some hfind))
    | none =>
      refine IsDNF.or (ih _ ?_) (ih _ ?_)
      · intro q hq
        rcases List.mem_filterMap.mp hq with ⟨r, hr, hrm⟩
        cases hw : r.1 with
        | nil => simp [hw] at hrm
        | cons b t => cases b <;> simp only [hw] at hrm <;> cases hrm; exact hps r hr
      · intro q hq
        rcases List.mem_filterMap.mp hq with ⟨r, hr, hrm⟩
        cases hw : r.1 with
        | nil => simp [hw] at hrm
        | cons b t => cases b <;> simp only [hw] at hrm <;> cases hrm; exact hps r hr

private theorem deMorganDepth_orTree_le {m : ℕ} (d : ℕ)
    (ps : List (List Bool × Formula Boolean.signature m))
    (hbound : ∀ p ∈ ps, p.1.length + deMorganDepth p.2 ≤ d) :
    deMorganDepth (orTree d ps) ≤ d := by
  induction d generalizing ps with
  | zero =>
    rw [orTree]
    cases hfind : ps.find? (fun q => q.1.isEmpty) with
    | none => simp
    | some q =>
      dsimp only
      have hq := hbound q (List.mem_of_find?_eq_some hfind)
      omega
  | succ d' ih =>
    rw [orTree]
    cases hfind : ps.find? (fun q => q.1.isEmpty) with
    | some q =>
      dsimp only
      have hq := hbound q (List.mem_of_find?_eq_some hfind)
      omega
    | none =>
      dsimp only
      rw [deMorganDepth_or]
      have h1 : deMorganDepth (orTree d' (ps.filterMap fun q =>
          match q.1 with | false :: t => some (t, q.2) | _ => none)) ≤ d' :=
        ih _ fun q hq => by
          rcases List.mem_filterMap.mp hq with ⟨r, hr, hrm⟩
          cases hw : r.1 with
          | nil => simp [hw] at hrm
          | cons b t =>
            cases b <;> simp only [hw] at hrm <;> cases hrm
            have hr' := hbound r hr
            rw [hw, List.length_cons] at hr'
            dsimp only
            omega
      have h2 : deMorganDepth (orTree d' (ps.filterMap fun q =>
          match q.1 with | true :: t => some (t, q.2) | _ => none)) ≤ d' :=
        ih _ fun q hq => by
          rcases List.mem_filterMap.mp hq with ⟨r, hr, hrm⟩
          cases hw : r.1 with
          | nil => simp [hw] at hrm
          | cons b t =>
            cases b <;> simp only [hw] at hrm <;> cases hrm
            have hr' := hbound r hr
            rw [hw, List.length_cons] at hr'
            dsimp only
            omega
      omega

private theorem filterMap_branch_props {m : ℕ} (b0 : Bool) (d' : ℕ)
    (ps : List (List Bool × Formula Boolean.signature m))
    (hlen : ∀ p ∈ ps, p.1.length ≤ d' + 1)
    (hpref : ∀ p ∈ ps, ∀ q ∈ ps, p.1 <+: q.1 → p = q) :
    let ps' := ps.filterMap fun u =>
      match u.1 with
      | c :: s => if c = b0 then some (s, u.2) else none
      | [] => none
    (∀ r ∈ ps', r.1.length ≤ d') ∧ (∀ r₁ ∈ ps', ∀ r₂ ∈ ps', r₁.1 <+: r₂.1 → r₁ = r₂) := by
  intro ps'
  refine ⟨?_, ?_⟩
  · intro r hr
    rcases List.mem_filterMap.mp hr with ⟨u, hu, hum⟩
    cases hu1 : u.1 with
    | nil => simp [hu1] at hum
    | cons c s =>
      simp only [hu1] at hum
      split_ifs at hum with hc
      cases hum
      have hu_len := hlen u hu
      rw [hu1, List.length_cons] at hu_len
      dsimp only
      omega
  · intro r₁ hr₁ r₂ hr₂ hpr
    rcases List.mem_filterMap.mp hr₁ with ⟨u₁, hu₁, hm₁⟩
    rcases List.mem_filterMap.mp hr₂ with ⟨u₂, hu₂, hm₂⟩
    cases hu₁1 : u₁.1 with
    | nil => simp [hu₁1] at hm₁
    | cons c₁ s₁ =>
      cases hu₂1 : u₂.1 with
      | nil => simp [hu₂1] at hm₂
      | cons c₂ s₂ =>
        simp only [hu₁1] at hm₁
        simp only [hu₂1] at hm₂
        split_ifs at hm₁ hm₂ with hc₁ hc₂
        cases hm₁; cases hm₂
        subst hc₁ hc₂
        have hpu : u₁.1 <+: u₂.1 := by
          rw [hu₁1, hu₂1]
          exact List.cons_prefix_cons.mpr ⟨rfl, hpr⟩
        have hu_eq := hpref u₁ hu₁ u₂ hu₂ hpu
        refine Prod.ext ?_ ?_
        · have hfst := congrArg Prod.fst hu_eq
          rw [hu₁1, hu₂1] at hfst
          exact (List.cons.inj hfst).2
        · dsimp only; exact congrArg Prod.snd hu_eq

private theorem eval_kleene_orTree_true_of_mem {m : ℕ} (d : ℕ)
    (ps : List (List Bool × Formula Boolean.signature m))
    (hlen : ∀ p ∈ ps, p.1.length ≤ d)
    (hpref : ∀ p ∈ ps, ∀ q ∈ ps, p.1 <+: q.1 → p = q)
    {p : List Bool × Formula Boolean.signature m} (hp : p ∈ ps)
    {α : TernaryString m} (hev : p.2.eval kleeneInterpretation α = some true) :
    (orTree d ps).eval kleeneInterpretation α = some true := by
  induction d generalizing ps p with
  | zero =>
    have hlen_p := hlen p hp
    have hp0 : p.1.isEmpty = true := by
      cases h : p.1 with | nil => rfl | cons _ _ => simp [h] at hlen_p
    rw [orTree]
    cases hfind : ps.find? (fun r => r.1.isEmpty) with
    | none => exact absurd hp0 (List.find?_eq_none.mp hfind p hp)
    | some r =>
      have hr := List.mem_of_find?_eq_some hfind
      have hre : r.1.isEmpty = true :=
        List.find?_some (p := fun q : List Bool × Formula Boolean.signature m => q.1.isEmpty) hfind
      have hrnil : r.1 = [] := List.isEmpty_iff.mp hre
      have heq : r = p := hpref r hr p hp (by simp [hrnil])
      subst heq
      exact hev
  | succ d' ih =>
    rw [orTree]
    cases hfind : ps.find? (fun r => r.1.isEmpty) with
    | some r =>
      have hr := List.mem_of_find?_eq_some hfind
      have hre : r.1.isEmpty = true :=
        List.find?_some (p := fun q : List Bool × Formula Boolean.signature m => q.1.isEmpty) hfind
      have hrnil : r.1 = [] := List.isEmpty_iff.mp hre
      have heq : r = p := hpref r hr p hp (by simp [hrnil])
      subst heq
      exact hev
    | none =>
      have hp_ne : p.1 ≠ [] := by
        intro hnil
        have := List.find?_eq_none.mp hfind p hp
        simp [hnil] at this
      rw [eval_kleene_or, kleeneOr_eq_true_iff]
      cases hw : p.1 with
      | nil => exact absurd hw hp_ne
      | cons b t =>
        have hprops := filterMap_branch_props b d' ps hlen hpref
        cases b
        · refine Or.inl ?_
          have hm : (t, p.2) ∈ ps.filterMap fun u : List Bool × Formula Boolean.signature m =>
              match u.1 with | false :: s => some (s, u.2) | _ => none :=
            List.mem_filterMap.mpr ⟨p, hp, by simp [hw]⟩
          have hconv : (ps.filterMap fun u : List Bool × Formula Boolean.signature m =>
              match u.1 with | false :: s => some (s, u.2) | _ => none) =
              (ps.filterMap fun u : List Bool × Formula Boolean.signature m =>
                match u.1 with
                | c :: s => if c = false then some (s, u.2) else none
                | [] => none) := by
            congr 1; funext u
            cases u.1 with | nil => rfl | cons c s => cases c <;> rfl
          rw [hconv] at hm ⊢
          exact ih _ hprops.1 hprops.2 hm hev
        · refine Or.inr ?_
          have hm : (t, p.2) ∈ ps.filterMap fun u : List Bool × Formula Boolean.signature m =>
              match u.1 with | true :: s => some (s, u.2) | _ => none :=
            List.mem_filterMap.mpr ⟨p, hp, by simp [hw]⟩
          have hconv : (ps.filterMap fun u : List Bool × Formula Boolean.signature m =>
              match u.1 with | true :: s => some (s, u.2) | _ => none) =
              (ps.filterMap fun u : List Bool × Formula Boolean.signature m =>
                match u.1 with
                | c :: s => if c = true then some (s, u.2) else none
                | [] => none) := by
            congr 1; funext u
            cases u.1 with | nil => rfl | cons c s => cases c <;> rfl
          rw [hconv] at hm ⊢
          exact ih _ hprops.1 hprops.2 hm hev

private theorem eval_kleene_orTree_false_of_all {m : ℕ} (d : ℕ)
    (ps : List (List Bool × Formula Boolean.signature m))
    {β : TernaryString m} (hall : ∀ p ∈ ps, p.2.eval kleeneInterpretation β = some false) :
    (orTree d ps).eval kleeneInterpretation β = some false := by
  induction d generalizing ps with
  | zero =>
    rw [orTree]
    cases hfind : ps.find? (fun q => q.1.isEmpty) with
    | none => simp
    | some q => exact hall q (List.mem_of_find?_eq_some hfind)
  | succ d' ih =>
    rw [orTree]
    cases hfind : ps.find? (fun q => q.1.isEmpty) with
    | some q => exact hall q (List.mem_of_find?_eq_some hfind)
    | none =>
      rw [eval_kleene_or, kleeneOr_eq_false_iff]
      refine ⟨ih _ ?_, ih _ ?_⟩
      · intro q hq
        rcases List.mem_filterMap.mp hq with ⟨r, hr, hrm⟩
        cases hw : r.1 with
        | nil => simp [hw] at hrm
        | cons b t => cases b <;> simp only [hw] at hrm <;> cases hrm; exact hall r hr
      · intro q hq
        rcases List.mem_filterMap.mp hq with ⟨r, hr, hrm⟩
        cases hw : r.1 with
        | nil => simp [hw] at hrm
        | cons b t => cases b <;> simp only [hw] at hrm <;> cases hrm; exact hall r hr

private theorem pushNot_false_of_isDNF {m : ℕ} {F : Formula Boolean.signature m}
    (hF : IsDNF F) : pushNot F false = F := by
  induction hF with
  | ofAnd hC =>
    induction hC with
    | input i => rfl
    | notInput i => rfl
    | const c => rw [pushNot_const]; cases c <;> rfl
    | and _ _ ih1 ih2 => rw [pushNot_and_false, ih1, ih2]
  | or _ _ ih1 ih2 => rw [pushNot_or_false, ih1, ih2]

private theorem thm31_upper_bound {n : ℕ} (hn : 1 ≤ n) :
    hazardFreeAltDepthTwoDepth (mux n) ≤ (2 * n + 2 : ℕ∞) := by
  classical
  let D := 2 * n + 2
  let ℓ : TernaryString n → ℕ := fun σ => Nat.clog 2 (stableCount (muxPrimeImp σ))
  have hsum := sum_two_pow_clog_muxPrimeImp_le hn
  have hle_ℓ : ∀ σ : TernaryString n, ℓ σ ≤ D := fun σ => by
    have h1 : 2 ^ ℓ σ ≤ ∑ τ : TernaryString n, 2 ^ ℓ τ :=
      Finset.single_le_sum (f := fun τ => 2 ^ ℓ τ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ σ)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h1.trans hsum)
  have hleD : ∀ σ ∈ (Finset.univ : Finset (TernaryString n)), D - ℓ σ ≤ D :=
    fun _ _ => Nat.sub_le _ _
  have hkraft : ∑ σ ∈ (Finset.univ : Finset (TernaryString n)), 2 ^ (D - (D - ℓ σ)) ≤ 2 ^ D := by
    refine le_trans (Finset.sum_le_sum fun σ _ => ?_) hsum
    rw [Nat.sub_sub_self (hle_ℓ σ)]
  obtain ⟨code, hcode_inj, hcode_pref, hcode_len⟩ :=
    Cslib.Algorithms.Lean.Huffman.exists_isPrefixFree_of_kraft_nat
      (Finset.univ : Finset (TernaryString n)) (fun σ => D - ℓ σ) D hleD hkraft
  let conj : TernaryString n → Formula Boolean.signature (n + 2 ^ n) :=
    fun σ => balancedAnd (litsOfMuxPrimeImp σ)
  let ps : List (List Bool × Formula Boolean.signature (n + 2 ^ n)) :=
    (Finset.univ : Finset (TernaryString n)).toList.map fun σ => (code σ, conj σ)
  let F := orTree D ps
  have hpure : ∀ p ∈ ps, IsPureAnd p.2 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨σ, _, rfl⟩
    exact isPureAnd_balancedAnd _ (fun G hG => ((litsOfMuxPrimeImp_spec σ).1 G hG).1)
  have hbound : ∀ p ∈ ps, p.1.length + deMorganDepth p.2 ≤ D := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨σ, _, rfl⟩
    have hlen : (code σ).length = D - ℓ σ := hcode_len σ (Finset.mem_univ σ)
    have hne : litsOfMuxPrimeImp σ ≠ [] := by
      intro hnil
      have hlen0 := congrArg List.length hnil
      rw [length_litsOfMuxPrimeImp, stableCount_muxPrimeImp] at hlen0
      have hpow : 0 < 2 ^ uCount σ := Nat.pow_pos (by decide)
      simp at hlen0
    have hc : deMorganDepth (conj σ) ≤ ℓ σ := by
      have hb := deMorganDepth_balancedAnd_le (litsOfMuxPrimeImp σ) hne
        (fun G hG => ((litsOfMuxPrimeImp_spec σ).1 G hG).2)
      rwa [length_litsOfMuxPrimeImp] at hb
    calc
      (code σ, conj σ).1.length + deMorganDepth (code σ, conj σ).2
          = (D - ℓ σ) + deMorganDepth (conj σ) := by rw [hlen]
      _ ≤ (D - ℓ σ) + ℓ σ := Nat.add_le_add_left hc _
      _ = D := Nat.sub_add_cancel (hle_ℓ σ)
  have hpref_ps : ∀ p ∈ ps, ∀ q ∈ ps, p.1 <+: q.1 → p = q := by
    intro p hp q hq hpr
    rcases List.mem_map.mp hp with ⟨σ, _, rfl⟩
    rcases List.mem_map.mp hq with ⟨τ, _, rfl⟩
    have heq_code : code σ = code τ :=
      hcode_pref (code σ) (Set.mem_image_of_mem _ (Finset.mem_univ σ))
        (code τ) (Set.mem_image_of_mem _ (Finset.mem_univ τ)) hpr
    have hσeq : σ = τ := hcode_inj (Finset.mem_univ σ) (Finset.mem_univ τ) heq_code
    subst hσeq
    rfl
  have hhf : IsHazardFree F (mux n) := by
    rw [isHazardFree_iff_implicants_implicates]
    constructor
    · intro α hα
      let σ := selPart α
      have hmem : (code σ, conj σ) ∈ ps :=
        List.mem_map.mpr ⟨σ, Finset.mem_toList.mpr (Finset.mem_univ σ), rfl⟩
      have hev_p : (conj σ).eval kleeneInterpretation (muxPrimeImp σ) = some true :=
        (eval_kleene_balancedAnd_true_iff _ _).mpr fun G hG =>
          (litsOfMuxPrimeImp_spec σ).2.1 G hG
      have hmono := eval_kleene_mono (conj σ) (muxPrimeImp_instabLe_of_isImplicant hα) true hev_p
      exact eval_kleene_orTree_true_of_mem D ps
        (fun p hp => Nat.le_trans (Nat.le_add_right _ _) (hbound p hp)) hpref_ps hmem hmono
    · intro β hβ
      refine eval_kleene_orTree_false_of_all D ps fun p hp => ?_
      rcases List.mem_map.mp hp with ⟨σ, _, rfl⟩
      obtain ⟨k, hk⟩ := exists_differsStableAt_muxPrimeImp_muxPrimeImp0 σ (selPart β)
      have hk' := differsStableAt_mono (instabLe_refl _)
        (muxPrimeImp0_instabLe_of_isImplicate hβ) hk
      obtain ⟨G, hGm, hGf⟩ := (litsOfMuxPrimeImp_spec σ).2.2 β k hk'
      exact eval_kleene_balancedAnd_false_of_mem (litsOfMuxPrimeImp σ) β G hGm hGf
  have hdnf : IsDNF F := isDNF_orTree D ps hpure
  have halt : IsAltDepthTwo F := Or.inl ((pushNot_false_of_isDNF hdnf).symm ▸ hdnf)
  refine (hazardFreeAltDepthTwoDepth_le hhf halt).trans ?_
  exact_mod_cast deMorganDepth_orTree_le D ps hbound

/-- **Theorem 31**: For all `n ≥ 2`, the hazard-free alternation-depth-2 De Morgan formula depth
of the multiplexer `MUX_n` is `2 * n + 2`. -/
public theorem thm31_alt_depth_two {n : ℕ} (hn : 2 ≤ n) :
    hazardFreeAltDepthTwoDepth (mux n) = 2 * n + 2 :=
  le_antisymm (thm31_upper_bound (by omega)) (thm31_lower_bound hn)

end Papers.lipics_itcs_2023_74

end

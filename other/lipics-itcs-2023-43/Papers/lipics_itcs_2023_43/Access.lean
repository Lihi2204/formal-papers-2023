module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Dobrokhotova-Maikova, Alexander
   Kozachinskiy, and Vladimir Podolskii, "Constant-Depth Sorting Networks", lipics-itcs-2023-43,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.43. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_43.Network
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Positivity

/-!
# Access, Stability, and General Depth-vs-Arity Lower Bounds

This module formalizes the notion of access to a cell of a sorting network, access stability,
growing branches, and the general lower bounds from Section 2 of "Constant-Depth Sorting Networks"
(Dobrokhotova-Maikova, Kozachinskiy, and Podolskii; LIPIcs ITCS 2023).

## Main definitions

* `FlipAt x x'`: `x'` is obtained from `x : Fin n → Bool` by flipping one coordinate from `false`
  to `true`.
* `HasAccess N a c x`: Definition 2, cell `(a, c)` has value `false` on `x` and becomes `true`
  after some single-bit `false → true` flip.
* `Reachable N a₁ c₁ a₂ c₂`: directed reachability in the auxiliary comparator graph.
* `IsGrowingBranch x`: Definition 5, a chain of Boolean inputs where consecutive vectors differ
  by a single `false → true` flip.

## Main results

* `hasAccess_of_flipAt`: Lemma 3, access stability under `false → true` flips.
* `arity_ge_of_sorts`: Theorem 4, `k ≥ (n / 2) ^ (1 / ⌈d / 2⌉)` for any sorting network with
  `1 ≤ d`.
* `lastLayerArity_ge_of_growingBranch`: Lemma 6, a growing branch of length `k - 1` with at least
  2 accessed cells before the last layer forces a last-layer comparator of arity at least `k`.
-/

public section

namespace Papers.lipics_itcs_2023_43

/-- `FlipAt x x'` holds when `x'` is obtained from `x` by flipping a single `false` coordinate
to `true`. -/
@[expose]
def FlipAt {n : ℕ} (x x' : Fin n → Bool) : Prop :=
  ∃ j : Fin n, x j = false ∧ x' = Function.update x j true

theorem flipAt_le {n : ℕ} {x x' : Fin n → Bool} (h : FlipAt x x') : x ≤ x' := by
  obtain ⟨j, _, rfl⟩ := h
  intro i
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

theorem flipAt_count_false {n : ℕ} {x x' : Fin n → Bool} (h : FlipAt x x') :
    (Finset.univ.filter fun i => x' i = false).card + 1 =
      (Finset.univ.filter fun i => x i = false).card := by
  obtain ⟨j, hj, rfl⟩ := h
  have hsub : (Finset.univ.filter fun i => x i = false) =
      insert j (Finset.univ.filter fun i => Function.update x j true i = false) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hij : i = j
    · subst hij
      simp [hj]
    · simp [hij]
  have hnot : j ∉ Finset.univ.filter (fun i => Function.update x j true i = false) := by
    simp
  rw [hsub, Finset.card_insert_of_notMem hnot]

/-- **Definition 2 (Access)**: We have access to cell `(a, c)` of `N` on `x` if its value on `x`
is `false` (`0`) and some `FlipAt x x'` changes its value to `true` (`1`). -/
@[expose]
def HasAccess {n d : ℕ} (N : SortingNetwork n d) (a : Fin (d + 1)) (c : Fin n)
    (x : Fin n → Bool) : Prop :=
  N.evalAt x a c = false ∧ ∃ x' : Fin n → Bool, FlipAt x x' ∧ N.evalAt x' a c = true

theorem hasAccess_zero_iff {n d : ℕ} (N : SortingNetwork n d) (c : Fin n) (x : Fin n → Bool) :
    HasAccess N 0 c x ↔ x c = false := by
  constructor
  · rintro ⟨h0, _⟩
    simpa using h0
  · intro hc
    refine ⟨by simpa using hc, Function.update x c true, ⟨c, hc, rfl⟩, by simp⟩

/-- **Lemma 3 (Access stability)**: If we have access to cell `(a, c)` on `x` and `x'` flips one
coordinate of `x` from `false` to `true`, then unless `(a, c)` evaluates to `true` on `x'`, we
still have access to `(a, c)` on `x'`. -/
theorem hasAccess_of_flipAt {n d : ℕ} (N : SortingNetwork n d) (a : Fin (d + 1))
    (c : Fin n) {x x' : Fin n → Bool}
    (hacc : HasAccess N a c x) (hflip : FlipAt x x') (hzero : N.evalAt x' a c = false) :
    HasAccess N a c x' := by
  refine ⟨hzero, ?_⟩
  obtain ⟨_, y, hflipy, hy⟩ := hacc
  obtain ⟨i, hi, rfl⟩ := hflip
  obtain ⟨j, hj, rfl⟩ := hflipy
  have hij : i ≠ j := by
    rintro rfl
    rw [hzero] at hy
    contradiction
  let z := Function.update (Function.update x i true) j true
  refine ⟨z, ⟨j, ?_, rfl⟩, ?_⟩
  · simpa [hij.symm] using hj
  · have hyz : Function.update x j true ≤ z := by
      intro r
      by_cases hrj : r = j
      · subst hrj
        simp [z]
      · by_cases hri : r = i
        · subst hri
          simp [z, hij]
        · simp [z, hri, hrj]
    have hmono := N.evalAt_mono hyz a c
    rw [hy] at hmono
    exact top_le_iff.mp hmono

section FlipPropagation

private lemma card_filter_lt_fin {n : ℕ} (c : Fin n) :
    (Finset.univ.filter fun j : Fin n => j < c).card = c.val := by
  refine (Finset.card_bij (s := Finset.univ.filter fun j : Fin n => j < c)
    (t := Finset.range c.val) (fun (j : Fin n) _ => j.val) ?_ ?_ ?_).trans
    (Finset.card_range c.val)
  · intro j hj
    rw [Finset.mem_filter] at hj
    exact Finset.mem_range.mpr hj.2
  · intro j₁ _ j₂ _ h
    exact Fin.ext h
  · intro r hr
    rw [Finset.mem_range] at hr
    exact ⟨⟨r, lt_trans hr c.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩

private lemma sortSubset_flip_unique {n : ℕ} (I : Finset (Fin n)) (b : Fin n → Bool)
    {j : Fin n} (hjI : j ∈ I) (hjb : b j = false) :
    ∃ c' ∈ I, sortSubset I b c' = false ∧ sortSubset I (Function.update b j true) c' = true ∧
      ∀ r, r ≠ c' → sortSubset I (Function.update b j true) r = sortSubset I b r := by
  have hpos : 0 < (I.filter fun r => b r = false).card :=
    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjI, hjb⟩⟩
  set c₀ := (I.filter fun r => b r = false).card
  have hle_card : c₀ ≤ I.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hcard' : (I.filter fun r => Function.update b j true r = false).card = c₀ - 1 := by
    have hsub : I.filter (fun r => b r = false) =
        insert j (I.filter fun r => Function.update b j true r = false) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_insert]
      by_cases hrj : r = j
      · subst hrj
        simp [hjI, hjb]
      · simp [hrj]
    have hnot : j ∉ I.filter (fun r => Function.update b j true r = false) := by simp
    have hce : c₀ = (I.filter fun r => Function.update b j true r = false).card + 1 := by
      change (I.filter fun r => b r = false).card = _
      rw [hsub, Finset.card_insert_of_notMem hnot]
    omega
  have hlt_len : c₀ - 1 < (I.sort (· ≤ ·)).length := by
    rw [Finset.length_sort]
    omega
  set c' := (I.sort (· ≤ ·))[c₀ - 1]'hlt_len
  have hc'I : c' ∈ I := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlt_len)
  have hrank : (I.filter (· < c')).card = c₀ - 1 := by
    have hle_sort : (I.sort (· ≤ ·)).SortedLE := (I.pairwise_sort (· ≤ ·)).sortedLE
    have hlt_sort : (I.sort (· ≤ ·)).SortedLT :=
      hle_sort.sortedLT_of_nodup (I.sort_nodup (· ≤ ·))
    have hsub : I.filter (· < c') = ((I.sort (· ≤ ·)).take (c₀ - 1)).toFinset := by
      ext r
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_take_iff_getElem]
      constructor
      · rintro ⟨hrI, hrlt⟩
        obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hrI)
        have hklt : k < c₀ - 1 := by
          by_contra hnot
          have hle : (I.sort (· ≤ ·))[c₀ - 1]'hlt_len ≤ (I.sort (· ≤ ·))[k]'hk :=
            hle_sort.monotone_get (a := ⟨c₀ - 1, hlt_len⟩) (b := ⟨k, hk⟩)
              (Fin.mk_le_mk.mpr (not_lt.mp hnot))
          change c' ≤ (I.sort (· ≤ ·))[k]'hk at hle
          rw [hkeq] at hle
          exact not_le.mpr hrlt hle
        exact ⟨k, lt_min hklt hk, hkeq⟩
      · rintro ⟨k, hklt, hkeq⟩
        have hk : k < (I.sort (· ≤ ·)).length := lt_of_lt_of_le hklt (min_le_right _ _)
        refine ⟨?_, ?_⟩
        · rw [← hkeq]
          exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk)
        · rw [← hkeq]
          exact hlt_sort.strictMono_get (Fin.mk_lt_mk.mpr (lt_of_lt_of_le hklt (min_le_left _ _)))
    rw [hsub, List.toFinset_card_of_nodup (I.sort_nodup (· ≤ ·)).take,
      List.length_take_of_le hlt_len.le]
  refine ⟨c', hc'I, ?_, ?_, ?_⟩
  · rw [sortSubset_bool_eq_false_iff I b hc'I, hrank]
    omega
  · rw [sortSubset_bool_eq_true_iff I (Function.update b j true) hc'I, hcard', hrank]
  · intro r hrc'
    by_cases hrI : r ∈ I
    · apply Bool.eq_iff_iff.mpr
      rw [sortSubset_bool_eq_true_iff I (Function.update b j true) hrI,
        sortSubset_bool_eq_true_iff I b hrI, hcard']
      have hne_rank : (I.filter (· < r)).card ≠ c₀ - 1 := by
        intro heq
        rcases lt_trichotomy r c' with hlt | rfl | hgt
        · have hsub : I.filter (· < r) ⊂ I.filter (· < c') := by
            rw [Finset.ssubset_iff_of_subset (fun x hx => by
              rw [Finset.mem_filter] at hx ⊢
              exact ⟨hx.1, hx.2.trans hlt⟩)]
            exact ⟨r, Finset.mem_filter.mpr ⟨hrI, hlt⟩, by simp⟩
          have := Finset.card_lt_card hsub
          omega
        · exact hrc' rfl
        · have hsub : I.filter (· < c') ⊂ I.filter (· < r) := by
            rw [Finset.ssubset_iff_of_subset (fun x hx => by
              rw [Finset.mem_filter] at hx ⊢
              exact ⟨hx.1, hx.2.trans hgt⟩)]
            exact ⟨c', Finset.mem_filter.mpr ⟨hc'I, hgt⟩, by simp⟩
          have := Finset.card_lt_card hsub
          omega
      omega
    · have hrj : r ≠ j := fun h => hrI (h ▸ hjI)
      rw [sortSubset_of_notMem hrI, sortSubset_of_notMem hrI, Function.update_of_ne hrj]

private lemma applyLayer_flip_unique {n : ℕ} (P : ComparatorLayer n) (b : Fin n → Bool)
    {j : Fin n} (hjb : b j = false) :
    ∃ c' ∈ P.part j, applyLayer P b c' = false ∧
      applyLayer P (Function.update b j true) c' = true ∧
      ∀ r, r ≠ c' → applyLayer P (Function.update b j true) r = applyLayer P b r := by
  have hP : P.part j ∈ P.parts := P.part_mem.mpr (Finset.mem_univ j)
  have hjP : j ∈ P.part j := P.mem_part (Finset.mem_univ j)
  obtain ⟨c', hc'P, hfalse, htrue, hrest⟩ := sortSubset_flip_unique (P.part j) b hjP hjb
  refine ⟨c', hc'P, ?_, ?_, ?_⟩
  · rwa [applyLayer_eq_sortSubset P b hP hc'P]
  · rwa [applyLayer_eq_sortSubset P (Function.update b j true) hP hc'P]
  · intro r hrc'
    by_cases hrP : r ∈ P.part j
    · rw [applyLayer_eq_sortSubset P (Function.update b j true) hP hrP,
        applyLayer_eq_sortSubset P b hP hrP]
      exact hrest r hrc'
    · have hpart_ne : P.part r ≠ P.part j := by
        intro heq
        exact hrP (heq ▸ P.mem_part (Finset.mem_univ r))
      have hj_not : j ∉ P.part r := by
        intro hjr
        exact hpart_ne (P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ r)) hjr).symm
      have hrP_mem : P.part r ∈ P.parts := P.part_mem.mpr (Finset.mem_univ r)
      have hrmem : r ∈ P.part r := P.mem_part (Finset.mem_univ r)
      rw [applyLayer_eq_sortSubset P (Function.update b j true) hrP_mem hrmem,
        applyLayer_eq_sortSubset P b hrP_mem hrmem]
      have hcongr : ∀ s ∈ P.part r, Function.update b j true s = b s := by
        intro s hs
        have hsj : s ≠ j := fun h => hj_not (h ▸ hs)
        exact Function.update_of_ne hsj true b
      apply Bool.eq_iff_iff.mpr
      rw [sortSubset_bool_eq_true_iff (P.part r) (Function.update b j true) hrmem,
        sortSubset_bool_eq_true_iff (P.part r) b hrmem]
      have hflt : (P.part r).filter (fun s => Function.update b j true s = false) =
          (P.part r).filter (fun s => b s = false) :=
        Finset.filter_congr fun s hs => by rw [hcongr s hs]
      rw [hflt]

theorem exists_flipPath {n d : ℕ} (N : SortingNetwork n d) {x x' : Fin n → Bool}
    (hflip : FlipAt x x') :
    ∃ c : Fin (d + 1) → Fin n,
      (∀ a : Fin (d + 1), N.evalAt x a (c a) = false ∧ N.evalAt x' a (c a) = true ∧
        ∀ r, r ≠ c a → N.evalAt x' a r = N.evalAt x a r) ∧
      (∀ a : Fin d, c a.succ ∈ (N.layers a).part (c a.castSucc)) := by
  obtain ⟨j, hjx, rfl⟩ := hflip
  have hex : ∀ m : ℕ, (hm : m ≤ d) → ∃ c : Fin (m + 1) → Fin n,
      (∀ a : Fin (m + 1),
        N.evalAt x ⟨a.val, by omega⟩ (c a) = false ∧
        N.evalAt (Function.update x j true) ⟨a.val, by omega⟩ (c a) = true ∧
        ∀ r, r ≠ c a →
          N.evalAt (Function.update x j true) ⟨a.val, by omega⟩ r =
            N.evalAt x ⟨a.val, by omega⟩ r) ∧
      (∀ a : Fin m, c a.succ ∈ (N.layers ⟨a.val, by omega⟩).part (c a.castSucc)) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨fun _ => j, ?_, fun a => Fin.elim0 a⟩
      intro a
      have ha0_val : a.val = 0 := Nat.lt_one_iff.mp a.isLt
      have ha0 : (⟨a.val, by omega⟩ : Fin (d + 1)) = 0 := Fin.ext ha0_val
      rw [ha0, N.evalAt_zero, N.evalAt_zero]
      refine ⟨hjx, by simp, fun r (hr : r ≠ j) =>
        Function.update_of_ne (f := x) hr true⟩
    | succ m ih =>
      obtain ⟨c_prev, hc_prev, hstep_prev⟩ := ih (Nat.le_of_succ_le hm)
      have hm_lt : m < d := hm
      set cm := c_prev (Fin.last m)
      obtain ⟨hf_m, ht_m, hrest_m⟩ := hc_prev (Fin.last m)
      have hcm_eq : (⟨(Fin.last m).val, by omega⟩ : Fin (d + 1)) = ⟨m, by omega⟩ :=
        Fin.ext (Fin.val_last m)
      rw [hcm_eq] at hf_m ht_m hrest_m
      have hupd : N.evalAt (Function.update x j true) ⟨m, by omega⟩ =
          Function.update (N.evalAt x ⟨m, by omega⟩) cm true := by
        ext r
        by_cases hrc : r = cm
        · subst hrc
          rw [Function.update_self]
          exact ht_m
        · rw [Function.update_of_ne hrc]
          exact hrest_m r hrc
      obtain ⟨cm1, hcm1_part, hcm1_f, hcm1_t, hcm1_rest⟩ :=
        applyLayer_flip_unique (N.layers ⟨m, hm_lt⟩) (N.evalAt x ⟨m, by omega⟩) hf_m
      let c_next : Fin (m + 2) → Fin n := Fin.snoc c_prev cm1
      refine ⟨c_next, ?_, ?_⟩
      · intro a
        induction a using Fin.lastCases with
        | last =>
          have ha_succ : (⟨(Fin.last (m + 1)).val, by omega⟩ : Fin (d + 1)) =
              (⟨m, hm_lt⟩ : Fin d).succ := Fin.ext (by simp)
          have ha_cast : (⟨m, by omega⟩ : Fin (d + 1)) = (⟨m, hm_lt⟩ : Fin d).castSucc :=
            Fin.ext rfl
          rw [ha_succ, N.evalAt_succ, N.evalAt_succ, ← ha_cast, hupd]
          simp only [c_next, Fin.snoc_last]
          exact ⟨hcm1_f, hcm1_t, hcm1_rest⟩
        | cast a' =>
          simp only [c_next, Fin.snoc_castSucc, Fin.val_castSucc]
          exact hc_prev a'
      · intro a
        induction a using Fin.lastCases with
        | last =>
          simp only [c_next, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
          have heq_lay : (⟨(Fin.last m).val, by omega⟩ : Fin d) = ⟨m, hm_lt⟩ :=
            Fin.ext (Fin.val_last m)
          rw [heq_lay]
          exact hcm1_part
        | cast a' =>
          simp only [c_next, Fin.snoc_castSucc, Fin.val_castSucc]
          have hsucc : (a'.castSucc.succ : Fin (m + 2)) = (a'.succ).castSucc := rfl
          rw [hsucc, Fin.snoc_castSucc]
          exact hstep_prev a'
  obtain ⟨c, hc, hstep⟩ := hex d le_rfl
  refine ⟨c, fun a => ?_, hstep⟩
  simpa using hc a

theorem hasAccess_last_subsingleton {n d : ℕ} {N : SortingNetwork n d} (hN : N.SortsOn Bool)
    {x : Fin n → Bool} {c₁ c₂ : Fin n}
    (h₁ : HasAccess N (Fin.last d) c₁ x) (h₂ : HasAccess N (Fin.last d) c₂ x) :
    c₁ = c₂ := by
  have heq (c : Fin n) (hc : HasAccess N (Fin.last d) c x) :
      (Finset.univ.filter fun j => j < c).card =
        (Finset.univ.filter fun j => N.output x j = false).card - 1 := by
    obtain ⟨hf, x', hflip, ht⟩ := hc
    obtain ⟨cf, hcf, _⟩ := exists_flipPath N hflip
    obtain ⟨hcf_f, hcf_t, hcf_rest⟩ := hcf (Fin.last d)
    have hcc : c = cf (Fin.last d) := by
      by_contra hne
      have := hcf_rest c hne
      rw [hf, ht] at this
      contradiction
    subst hcc
    have hcount_f : (Finset.univ.filter fun j => N.output x j = false).card =
        (Finset.univ.filter fun j => x j = false).card := by
      rw [N.output_eq_evalAt]
      exact N.evalAt_count_eq x (Fin.last d) false
    have hcount_t : (Finset.univ.filter fun j => N.output x' j = false).card =
        (Finset.univ.filter fun j => x' j = false).card := by
      rw [N.output_eq_evalAt]
      exact N.evalAt_count_eq x' (Fin.last d) false
    have hcount_flip := flipAt_count_false hflip
    have hmono_x := hN x
    have hmono_x' := hN x'
    have hlt_false : ∀ j < cf (Fin.last d), N.output x j = false := by
      intro j hj
      have hle := hmono_x hj.le
      rw [N.output_eq_evalAt, hcf_f] at hle
      cases hval : N.output x j
      · rfl
      · rw [← N.output_eq_evalAt, hval] at hle
        exact absurd hle (not_le_of_gt (by decide : (false : Bool) < true))
    have hge_true' : ∀ j, cf (Fin.last d) ≤ j → N.output x' j = true := by
      intro j hj
      have hle := hmono_x' hj
      rw [N.output_eq_evalAt, hcf_t] at hle
      cases hval : N.output x' j
      · rw [← N.output_eq_evalAt, hval] at hle
        exact absurd hle (not_le_of_gt (by decide : (false : Bool) < true))
      · rfl
    have hsub_eq : (Finset.univ.filter fun j => N.output x' j = false) =
        Finset.univ.filter (· < cf (Fin.last d)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        by_contra hnot
        have hjge := not_lt.mp hnot
        rw [hge_true' j hjge] at hj
        contradiction
      · intro hj
        have hne : j ≠ cf (Fin.last d) := ne_of_lt hj
        rw [N.output_eq_evalAt, hcf_rest j hne, ← N.output_eq_evalAt]
        exact hlt_false j hj
    rw [← hsub_eq, hcount_t]
    omega
  have h1 := heq c₁ h₁
  have h2 := heq c₂ h₂
  have hpos1 : 0 < (Finset.univ.filter fun j => N.output x j = false).card := by
    refine Finset.card_pos.mpr ⟨c₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [N.output_eq_evalAt]
    exact h₁.1
  have hcards : c₁.val = c₂.val := by
    rw [← card_filter_lt_fin c₁, ← card_filter_lt_fin c₂, h1, h2]
  exact Fin.ext hcards

theorem hasAccess_after_layer_of_hasAccess {n d : ℕ} (N : SortingNetwork n d)
    (a : Fin d) {c : Fin n} {x : Fin n → Bool} (hacc : HasAccess N a.castSucc c x) :
    ∃ c' ∈ (N.layers a).part c, HasAccess N a.succ c' x := by
  obtain ⟨h0, x', hflip, h1⟩ := hacc
  obtain ⟨cf, hcf, hstep⟩ := exists_flipPath N hflip
  have hc_eq : c = cf a.castSucc := by
    by_contra hne
    have := (hcf a.castSucc).2.2 c hne
    rw [h0, h1] at this
    contradiction
  subst hc_eq
  refine ⟨cf a.succ, hstep a, (hcf a.succ).1, x', hflip, (hcf a.succ).2.1⟩

theorem hasAccess_level_one_iff {n d : ℕ} (N : SortingNetwork n d) (hd : 0 < d)
    (c' : Fin n) (x : Fin n → Bool) :
    HasAccess N ⟨1, Nat.succ_lt_succ hd⟩ c' x ↔
      N.evalAt x ⟨1, Nat.succ_lt_succ hd⟩ c' = false ∧
        ∀ c'' ∈ (N.layers ⟨0, hd⟩).part c', c' < c'' →
          N.evalAt x ⟨1, Nat.succ_lt_succ hd⟩ c'' = true := by
  set a₀ : Fin d := ⟨0, hd⟩
  set a₁ : Fin (d + 1) := ⟨1, Nat.succ_lt_succ hd⟩
  have ha₁ : a₁ = a₀.succ := Fin.ext rfl
  have ha₀_cast : a₀.castSucc = 0 := Fin.ext rfl
  constructor
  · rintro ⟨hf, x', hflip, ht⟩
    refine ⟨hf, fun c'' hc'' hlt => ?_⟩
    obtain ⟨cf, hcf, _⟩ := exists_flipPath N hflip
    have hcf1 : c' = cf a₁ := by
      by_contra hne
      have := (hcf a₁).2.2 c' hne
      rw [hf, ht] at this
      contradiction
    subst hcf1
    have hP := (N.layers a₀).part_mem.mpr (Finset.mem_univ (cf a₁))
    by_contra hnot
    have hc''_f : N.evalAt x a₁ c'' = false := Bool.eq_false_iff.mpr hnot
    have hc''_f' : N.evalAt x' a₁ c'' = false := by
      rw [← hc''_f]
      exact (hcf a₁).2.2 c'' (ne_of_gt hlt)
    have hmono := applyLayer_monotoneOn (N.layers a₀) (N.evalAt x' a₀.castSucc) hP
      ((N.layers a₀).mem_part (Finset.mem_univ _)) hc'' hlt.le
    rw [← N.evalAt_succ] at hmono
    rw [← ha₁, (hcf a₁).2.1, hc''_f'] at hmono
    exact absurd hmono (not_le_of_gt (by decide : (false : Bool) < true))
  · rintro ⟨hf, hlast⟩
    have hP : (N.layers a₀).part c' ∈ (N.layers a₀).parts :=
      (N.layers a₀).part_mem.mpr (Finset.mem_univ c')
    have hc'_mem : c' ∈ (N.layers a₀).part c' := (N.layers a₀).mem_part (Finset.mem_univ c')
    have hcount_pos : 0 < (((N.layers a₀).part c').filter fun j => x j = false).card := by
      have hf' : applyLayer (N.layers a₀) x c' = false := by
        rw [ha₁, N.evalAt_succ, ha₀_cast, N.evalAt_zero] at hf
        exact hf
      have hnot : ¬ (applyLayer (N.layers a₀) x c' = true) := by simp [hf']
      rw [applyLayer_bool_eq_true_iff (N.layers a₀) x hP hc'_mem, not_le] at hnot
      omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hcount_pos
    rw [Finset.mem_filter] at hj
    let x' := Function.update x j true
    have hflip : FlipAt x x' := ⟨j, hj.2, rfl⟩
    obtain ⟨cf, hcf, hstep⟩ := exists_flipPath N hflip
    have hcf0 : cf a₀.castSucc = j := by
      by_contra hne
      have := (hcf a₀.castSucc).2.2 j (Ne.symm hne)
      rw [ha₀_cast, N.evalAt_zero, N.evalAt_zero] at this
      simp only [x', Function.update_self] at this
      rw [hj.2] at this
      contradiction
    have hcf1_mem : cf a₀.succ ∈ (N.layers a₀).part c' := by
      have h1 := hstep a₀
      rw [hcf0] at h1
      have hpart_eq : (N.layers a₀).part j = (N.layers a₀).part c' :=
        (N.layers a₀).part_eq_of_mem hP hj.1
      rwa [hpart_eq] at h1
    have hcf1_eq : cf a₀.succ = c' := by
      rcases lt_trichotomy (cf a₀.succ) c' with hlt | heq | hgt
      · have hc'_f' : N.evalAt x' a₀.succ c' = false := by
          rw [ha₁] at hf
          rw [(hcf a₀.succ).2.2 c' (ne_of_gt hlt)]
          exact hf
        have hle := applyLayer_monotoneOn (N.layers a₀) (N.evalAt x' a₀.castSucc) hP
          hcf1_mem hc'_mem hlt.le
        rw [← N.evalAt_succ] at hle
        rw [(hcf a₀.succ).2.1, hc'_f'] at hle
        exact absurd hle (not_le_of_gt (by decide : (false : Bool) < true))
      · exact heq
      · have htrue := hlast (cf a₀.succ) hcf1_mem hgt
        rw [ha₁] at htrue
        rw [(hcf a₀.succ).1] at htrue
        contradiction
    refine ⟨hf, x', hflip, ?_⟩
    rw [ha₁, ← hcf1_eq]
    exact (hcf a₀.succ).2.1

end FlipPropagation

section Theorem4

/-- Reachability in the auxiliary directed graph of `N` from `(a₁, c₁)` to `(a₂, c₂)`. -/
inductive Reachable {n d : ℕ} (N : SortingNetwork n d) (a₁ : ℕ) (c₁ : Fin n) :
    ℕ → Fin n → Prop where
  | refl : Reachable N a₁ c₁ a₁ c₁
  | step {a₂ : ℕ} {c₂ c₃ : Fin n} (h : a₂ < d)
      (hreach : Reachable N a₁ c₁ a₂ c₂) (hedge : c₃ ∈ (N.layers ⟨a₂, h⟩).part c₂) :
      Reachable N a₁ c₁ (a₂ + 1) c₃

theorem reachable_le {n d : ℕ} {N : SortingNetwork n d} {a₁ a₂ : ℕ} {c₁ c₂ : Fin n}
    (h : Reachable N a₁ c₁ a₂ c₂) : a₁ ≤ a₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ _ _ ih => omega

theorem reachable_trans {n d : ℕ} {N : SortingNetwork n d} {a₁ a₂ a₃ : ℕ} {c₁ c₂ c₃ : Fin n}
    (h₁ : Reachable N a₁ c₁ a₂ c₂) (h₂ : Reachable N a₂ c₂ a₃ c₃) :
    Reachable N a₁ c₁ a₃ c₃ := by
  induction h₂ with
  | refl => exact h₁
  | step h _ hedge ih => exact Reachable.step h ih hedge

private lemma reachable_self_iff {n d : ℕ} (N : SortingNetwork n d) (a : ℕ) (c₁ c₂ : Fin n) :
    Reachable N a c₁ a c₂ ↔ c₁ = c₂ := by
  constructor
  · intro h
    cases h with
    | refl => rfl
    | step _ hr _ => have := reachable_le hr; omega
  · rintro rfl
    exact Reachable.refl

private lemma reachable_add_one_iff {n d : ℕ} (N : SortingNetwork n d) {a₁ a₂ : ℕ}
    (h₁₂ : a₁ ≤ a₂) (h₂ : a₂ < d) (c₁ c₃ : Fin n) :
    Reachable N a₁ c₁ (a₂ + 1) c₃ ↔
      ∃ c₂ ∈ (N.layers ⟨a₂, h₂⟩).part c₃, Reachable N a₁ c₁ a₂ c₂ := by
  constructor
  · intro h
    cases h with
    | refl => omega
    | step _ hreach hedge =>
      refine ⟨_, ?_, hreach⟩
      exact (N.layers ⟨a₂, h₂⟩).mem_part_iff_part_eq_part
        (Finset.mem_univ _) (Finset.mem_univ _) |>.mpr
        ((N.layers ⟨a₂, h₂⟩).part_eq_of_mem
          ((N.layers ⟨a₂, h₂⟩).part_mem.mpr (Finset.mem_univ _)) hedge).symm
  · rintro ⟨c₂, hc₂, hreach⟩
    refine Reachable.step h₂ hreach ?_
    exact (N.layers ⟨a₂, h₂⟩).mem_part_iff_part_eq_part
      (Finset.mem_univ _) (Finset.mem_univ _) |>.mpr
      ((N.layers ⟨a₂, h₂⟩).part_eq_of_mem
        ((N.layers ⟨a₂, h₂⟩).part_mem.mpr (Finset.mem_univ _)) hc₂).symm

private lemma reachable_of_flipPath {n d : ℕ} {N : SortingNetwork n d}
    {c : Fin (d + 1) → Fin n} (hstep : ∀ a : Fin d, c a.succ ∈ (N.layers a).part (c a.castSucc))
    {a₁ a₂ : Fin (d + 1)} (hle : a₁ ≤ a₂) :
    Reachable N a₁.val (c a₁) a₂.val (c a₂) := by
  have aux : ∀ m : ℕ, ∀ a : Fin (d + 1), a₁ ≤ a → a.val = a₁.val + m →
      Reachable N a₁.val (c a₁) a.val (c a) := by
    intro m
    induction m with
    | zero =>
      intro a _ hm
      have ha : a₁ = a := Fin.ext (by omega)
      subst ha
      exact Reachable.refl
    | succ m ih =>
      intro a hle' hm
      have hpos : 0 < a.val := by omega
      let a' : Fin d := ⟨a.val - 1, by omega⟩
      have ha'_succ : a'.succ = a := Fin.ext (by simp [a']; omega)
      have ha'_le : a₁ ≤ a'.castSucc := by
        rw [Fin.le_iff_val_le_val]
        simp [a']
        omega
      have hreach := ih a'.castSucc ha'_le (by simp [a']; omega)
      have heq : (a'.succ).val = a'.val + 1 := Fin.val_succ a'
      rw [← ha'_succ, heq]
      exact Reachable.step a'.isLt hreach (hstep a')
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hle)
  exact aux m a₂ hle hm

theorem two_mul_arity_pow_ge {n d : ℕ} (hd : 1 ≤ d) {N : SortingNetwork n d} (hN : N.Sorts) :
    n ≤ 2 * N.arity ^ ((d + 1) / 2) := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    exact Nat.zero_le _
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have harity_pos : 0 < N.arity := N.arity_pos hn hd
  rw [SortingNetwork.zero_one_principle] at hN
  by_contra hlt
  push Not at hlt
  set k := N.arity
  set h_left := d / 2
  set h_right := (d + 1) / 2
  have hh : h_left + h_right = d := by omega
  have hle_lr : h_left ≤ h_right := by omega
  have hpow_le : k ^ h_left ≤ k ^ h_right := Nat.pow_le_pow_right harity_pos hle_lr
  have ha_mid : h_left < d + 1 := by omega
  let a_mid : Fin (d + 1) := ⟨h_left, ha_mid⟩
  have hcard_left_le : ∀ {a₁ a₂ : ℕ}, a₁ ≤ a₂ → a₂ ≤ d → ∀ c₂ : Fin n,
      (Finset.univ.filter fun c₁ => Reachable N a₁ c₁ a₂ c₂).card ≤ k ^ (a₂ - a₁) := by
    intro a₁ a₂ h₁₂ h₂d c₂
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h₁₂
    clear h₁₂
    rw [Nat.add_sub_cancel_left]
    induction m generalizing c₂ with
    | zero =>
      simp only [pow_zero]
      have hsub : Finset.univ.filter (fun c₁ => Reachable N a₁ c₁ (a₁ + 0) c₂) ⊆ {c₂} := by
        intro c₁ hc₁
        rw [Finset.mem_filter, Nat.add_zero, reachable_self_iff] at hc₁
        simp [hc₁.2]
      exact (Finset.card_le_card hsub).trans (by simp)
    | succ m ih =>
      have hlt' : a₁ + m < d := by omega
      have hsub : Finset.univ.filter (fun c₁ => Reachable N a₁ c₁ (a₁ + (m + 1)) c₂) ⊆
          ((N.layers ⟨a₁ + m, hlt'⟩).part c₂).biUnion
            (fun c => Finset.univ.filter fun c₁ => Reachable N a₁ c₁ (a₁ + m) c) := by
        intro c₁ hc₁
        rw [Finset.mem_filter] at hc₁
        rw [← add_assoc, reachable_add_one_iff N (by omega) hlt'] at hc₁
        obtain ⟨c, hc, hreach⟩ := hc₁.2
        exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩⟩
      calc
        (Finset.univ.filter fun c₁ => Reachable N a₁ c₁ (a₁ + (m + 1)) c₂).card
            ≤ (((N.layers ⟨a₁ + m, hlt'⟩).part c₂).biUnion
                (fun c => Finset.univ.filter fun c₁ => Reachable N a₁ c₁ (a₁ + m) c)).card :=
              Finset.card_le_card hsub
        _ ≤ ∑ c ∈ (N.layers ⟨a₁ + m, hlt'⟩).part c₂,
              (Finset.univ.filter fun c₁ => Reachable N a₁ c₁ (a₁ + m) c).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ (N.layers ⟨a₁ + m, hlt'⟩).part c₂, k ^ m :=
            Finset.sum_le_sum fun c _ => ih c (by omega)
        _ = ((N.layers ⟨a₁ + m, hlt'⟩).part c₂).card * k ^ m := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ k * k ^ m := by
            gcongr
            exact (card_le_layerArity
              ((N.layers ⟨a₁ + m, hlt'⟩).part_mem.mpr (Finset.mem_univ c₂))).trans
              (N.layerArity_le_arity ⟨a₁ + m, hlt'⟩)
        _ = k ^ (m + 1) := by rw [pow_succ']
  have hcard_right_le : ∀ {a₁ a₂ : ℕ}, a₁ ≤ a₂ → a₂ ≤ d → ∀ c₁ : Fin n,
      (Finset.univ.filter fun c₂ => Reachable N a₁ c₁ a₂ c₂).card ≤ k ^ (a₂ - a₁) := by
    intro a₁ a₂ h₁₂ h₂d c₁
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h₁₂
    clear h₁₂
    rw [Nat.add_sub_cancel_left]
    induction m with
    | zero =>
      simp only [pow_zero]
      have hsub : Finset.univ.filter (fun c₂ => Reachable N a₁ c₁ (a₁ + 0) c₂) ⊆ {c₁} := by
        intro c₂ hc₂
        rw [Finset.mem_filter, Nat.add_zero, reachable_self_iff] at hc₂
        simp [hc₂.2]
      exact (Finset.card_le_card hsub).trans (by simp)
    | succ m ih =>
      have hlt' : a₁ + m < d := by omega
      have hsub : Finset.univ.filter (fun c₂ => Reachable N a₁ c₁ (a₁ + (m + 1)) c₂) ⊆
          (Finset.univ.filter fun c => Reachable N a₁ c₁ (a₁ + m) c).biUnion
            (fun c => (N.layers ⟨a₁ + m, hlt'⟩).part c) := by
        intro c₂ hc₂
        rw [Finset.mem_filter] at hc₂
        rw [← add_assoc, reachable_add_one_iff N (by omega) hlt'] at hc₂
        obtain ⟨c, hc, hreach⟩ := hc₂.2
        refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩, ?_⟩
        exact (N.layers ⟨a₁ + m, hlt'⟩).mem_part_iff_part_eq_part
          (Finset.mem_univ c₂) (Finset.mem_univ c) |>.mpr
          ((N.layers ⟨a₁ + m, hlt'⟩).part_eq_of_mem
            ((N.layers ⟨a₁ + m, hlt'⟩).part_mem.mpr (Finset.mem_univ c₂)) hc).symm
      calc
        (Finset.univ.filter fun c₂ => Reachable N a₁ c₁ (a₁ + (m + 1)) c₂).card
            ≤ ((Finset.univ.filter fun c => Reachable N a₁ c₁ (a₁ + m) c).biUnion
                (fun c => (N.layers ⟨a₁ + m, hlt'⟩).part c)).card := Finset.card_le_card hsub
        _ ≤ ∑ c ∈ Finset.univ.filter (fun c => Reachable N a₁ c₁ (a₁ + m) c),
              ((N.layers ⟨a₁ + m, hlt'⟩).part c).card := Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ Finset.univ.filter (fun c => Reachable N a₁ c₁ (a₁ + m) c), k :=
            Finset.sum_le_sum fun c _ =>
              (card_le_layerArity
                ((N.layers ⟨a₁ + m, hlt'⟩).part_mem.mpr (Finset.mem_univ c))).trans
                (N.layerArity_le_arity ⟨a₁ + m, hlt'⟩)
        _ = (Finset.univ.filter fun c => Reachable N a₁ c₁ (a₁ + m) c).card * k := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ k ^ m * k := by
            gcongr
            exact ih (by omega)
        _ = k ^ (m + 1) := by rw [pow_succ]
  let x₀ : Fin n → Bool := fun _ => false
  have hflip0 : FlipAt x₀ (Function.update x₀ ⟨0, hn⟩ true) := ⟨⟨0, hn⟩, rfl, rfl⟩
  obtain ⟨cf₀, hcf₀, _⟩ := exists_flipPath N hflip0
  let c_mid : Fin n := cf₀ a_mid
  have hacc₀ : HasAccess N a_mid c_mid x₀ :=
    ⟨(hcf₀ a_mid).1, Function.update x₀ ⟨0, hn⟩ true, hflip0, (hcf₀ a_mid).2.1⟩
  let U : Finset (Fin n) := Finset.univ.filter fun j => ¬ Reachable N 0 j a_mid.val c_mid
  have hU_le : U.card ≤ n := (Finset.card_le_univ U).trans_eq (Fintype.card_fin n)
  have hconn_card : (Finset.univ.filter fun j => Reachable N 0 j a_mid.val c_mid).card ≤
      k ^ h_left := by
    simpa [a_mid] using hcard_left_le (Nat.zero_le _) (by omega) c_mid
  have hU_card : n - k ^ h_left ≤ U.card := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun j => Reachable N 0 j a_mid.val c_mid)
    simp only [Finset.card_univ, Fintype.card_fin] at hsplit
    change (Finset.univ.filter fun j => Reachable N 0 j a_mid.val c_mid).card + U.card = n at hsplit
    omega
  have hm_gt : k ^ h_right < U.card := by omega
  let u := U.equivFin.symm
  let seq : ℕ → (Fin n → Bool) := Nat.rec x₀ fun s cur =>
    if hs : s < U.card then Function.update cur (u ⟨s, hs⟩).1 true else cur
  have hseq_succ : ∀ s (hs : s < U.card),
      seq (s + 1) = Function.update (seq s) (u ⟨s, hs⟩).1 true := by
    intro s hs
    change (if h : s < U.card then Function.update (seq s) (u ⟨s, h⟩).1 true else seq s) = _
    rw [dite_eq_left_of_eq_true (eq_true hs)]
  have hseq_false : ∀ r ≤ U.card, ∀ t, r ≤ t → ∀ ht : t < U.card,
      (seq r) (u ⟨t, ht⟩).1 = false := by
    intro r hr
    induction r with
    | zero => intro t _ _; rfl
    | succ r ihr =>
      intro t hrt ht
      have hr_lt : r < U.card := by omega
      have hne : (u ⟨t, ht⟩).1 ≠ (u ⟨r, hr_lt⟩).1 := by
        intro heq
        have hinj := U.equivFin.symm.injective (Subtype.ext heq)
        have hval_eq := congrArg Fin.val hinj
        simp only at hval_eq
        omega
      rw [hseq_succ r hr_lt, Function.update_of_ne hne]
      exact ihr (by omega) t (by omega) ht
  have hseq_eval_mid : ∀ s ≤ U.card, N.evalAt (seq s) a_mid c_mid = false := by
    intro s hs
    induction s with
    | zero => exact hacc₀.1
    | succ s ih =>
      have hs_lt : s < U.card := hs
      have ih' := ih (Nat.le_of_succ_le hs)
      have hsf : (seq s) (u ⟨s, hs_lt⟩).1 = false := hseq_false s (by omega) s le_rfl hs_lt
      have hfl : FlipAt (seq s) (seq (s + 1)) :=
        ⟨(u ⟨s, hs_lt⟩).1, hsf, hseq_succ s hs_lt⟩
      obtain ⟨cf, hcf, hstep⟩ := exists_flipPath N hfl
      have hcf0 : cf 0 = (u ⟨s, hs_lt⟩).1 := by
        by_contra hne
        have := (hcf 0).2.2 (u ⟨s, hs_lt⟩).1 (Ne.symm hne)
        rw [N.evalAt_zero, N.evalAt_zero, hseq_succ s hs_lt, Function.update_self, hsf] at this
        contradiction
      have hne_mid : cf a_mid ≠ c_mid := by
        intro heq
        have hreach := reachable_of_flipPath hstep (Fin.zero_le a_mid)
        rw [hcf0, heq] at hreach
        have hnot := (Finset.mem_filter.mp (u ⟨s, hs_lt⟩).2).2
        exact hnot hreach
      have hsame := (hcf a_mid).2.2 c_mid (Ne.symm hne_mid)
      rw [hsame]
      exact ih'
  have hseq_acc : ∀ s ≤ U.card, HasAccess N a_mid c_mid (seq s) := by
    intro s hs
    induction s with
    | zero => exact hacc₀
    | succ s ih =>
      have hs_lt : s < U.card := hs
      have hfl : FlipAt (seq s) (seq (s + 1)) :=
        ⟨(u ⟨s, hs_lt⟩).1, hseq_false s (by omega) s le_rfl hs_lt, hseq_succ s hs_lt⟩
      exact hasAccess_of_flipAt N a_mid c_mid (ih (Nat.le_of_succ_le hs)) hfl
        (hseq_eval_mid (s + 1) hs)
  have hseq_count_true : ∀ (s : ℕ), s ≤ U.card →
      (@Finset.filter (Fin n) (fun j => seq s j = true)
        (Classical.decPred _) Finset.univ).card = s := by
    intro s hs
    induction s with
    | zero => simp [seq, x₀]
    | succ s ih =>
      have hs_lt : s < U.card := hs
      have hfalse : (seq s) (u ⟨s, hs_lt⟩).1 = false :=
        hseq_false s (by omega) s le_rfl hs_lt
      have hset : @Finset.filter (Fin n) (fun j => seq (s + 1) j = true)
            (Classical.decPred _) Finset.univ =
          insert (u ⟨s, hs_lt⟩).1
            (@Finset.filter (Fin n) (fun j => seq s j = true)
              (Classical.decPred _) Finset.univ) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        rw [hseq_succ s hs_lt]
        by_cases hj : j = (u ⟨s, hs_lt⟩).1
        · subst hj
          simp
        · simp [hj]
      have hnot : (u ⟨s, hs_lt⟩).1 ∉
          @Finset.filter (Fin n) (fun j => seq s j = true)
            (Classical.decPred _) Finset.univ := by
        simp [hfalse]
      rw [hset, Finset.card_insert_of_notMem hnot, ih (Nat.le_of_succ_le hs)]
  have hreach_out : ∀ s : Fin U.card,
      Reachable N a_mid.val c_mid d ⟨n - 1 - s.val, by omega⟩ := by
    intro s
    obtain ⟨_, y, hflip, hy⟩ := hseq_acc s.val s.isLt.le
    obtain ⟨cf, hcf, hstep⟩ := exists_flipPath N hflip
    have hcf_mid : cf a_mid = c_mid := by
      by_contra hne
      have := (hcf a_mid).2.2 c_mid (Ne.symm hne)
      rw [hy, (hseq_acc s.val s.isLt.le).1] at this
      contradiction
    have hreach := reachable_of_flipPath hstep (Fin.le_last a_mid)
    rw [hcf_mid] at hreach
    have hcount_s : (Finset.univ.filter fun j => N.output (seq s.val) j = true).card = s.val := by
      rw [N.output_eq_evalAt, N.evalAt_count_eq (seq s.val) (Fin.last d) true]
      convert hseq_count_true s.val s.isLt.le
    have hcount_y : (Finset.univ.filter fun j => N.output y j = true).card = s.val + 1 := by
      have h1 := N.evalAt_count_eq y (Fin.last d) true
      have h2 := flipAt_count_false hflip
      have hsplit (f : Fin n → Bool) :
          (Finset.univ.filter fun j => f j = false).card +
            (Finset.univ.filter fun j => f j = true).card = n := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (p := fun j => f j = false)
        simpa [Bool.not_eq_false] using this
      have hsub_dec (f : Fin n → Bool) :
          (Finset.univ.filter fun j => f j = true).card =
            (@Finset.filter (Fin n) (fun j => f j = true)
              (Classical.decPred _) Finset.univ).card := by
        congr 1
        ext j
        simp
      have hs1 := hsplit (seq s.val)
      have hs2 := hsplit y
      have hcs := hseq_count_true s.val s.isLt.le
      have hcs' := (hsub_dec (seq s.val)).trans hcs
      rw [N.output_eq_evalAt, h1]
      omega
    have hlast_eq : cf (Fin.last d) = ⟨n - 1 - s.val, by omega⟩ := by
      have hmono_y : Monotone (N.output y) := hN y
      have hmono_s : Monotone (N.output (seq s.val)) := hN (seq s.val)
      have hset_y : (Finset.univ.filter fun j : Fin n => N.output y j = true) =
          Finset.univ.filter (fun j : Fin n => n - 1 - s.val ≤ j.val) := by
        apply Finset.eq_of_subset_of_card_le
        · intro j hj
          rw [Finset.mem_filter] at hj ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hnot
          have hle_j : j.val < n - 1 - s.val := not_le.mp hnot
          have hsub_u : Finset.Ici j ⊆ Finset.univ.filter (fun r => N.output y r = true) := by
            intro r hr
            rw [Finset.mem_Ici] at hr
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have := hmono_y hr
            rw [hj.2] at this
            exact top_le_iff.mp this
          have hcard_ici : (Finset.Ici j).card = n - j.val := by simp
          have := Finset.card_le_card hsub_u
          rw [hcard_ici, hcount_y] at this
          omega
        · rw [hcount_y]
          have hcard_ge : (Finset.univ.filter fun j : Fin n => n - 1 - s.val ≤ j.val).card =
              s.val + 1 := by
            have hbij : Finset.univ.filter (fun j : Fin n => n - 1 - s.val ≤ j.val) =
                Finset.Ici ⟨n - 1 - s.val, by omega⟩ := by
              ext j
              simp [Fin.le_iff_val_le_val]
            rw [hbij]
            simp only [Fin.card_Ici]
            omega
          rw [hcard_ge]
      have hset_s : (Finset.univ.filter fun j : Fin n => N.output (seq s.val) j = true) =
          Finset.univ.filter (fun j : Fin n => n - s.val ≤ j.val) := by
        apply Finset.eq_of_subset_of_card_le
        · intro j hj
          rw [Finset.mem_filter] at hj ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hnot
          have hle_j : j.val < n - s.val := not_le.mp hnot
          have hsub_u : Finset.Ici j ⊆
              Finset.univ.filter (fun r => N.output (seq s.val) r = true) := by
            intro r hr
            rw [Finset.mem_Ici] at hr
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have := hmono_s hr
            rw [hj.2] at this
            exact top_le_iff.mp this
          have hcard_ici : (Finset.Ici j).card = n - j.val := by simp
          have := Finset.card_le_card hsub_u
          rw [hcard_ici, hcount_s] at this
          omega
        · rw [hcount_s]
          have hcard_ge : (Finset.univ.filter fun j : Fin n => n - s.val ≤ j.val).card =
              s.val := by
            by_cases hs0 : s.val = 0
            · simp [hs0]
            · have hbij : Finset.univ.filter (fun j : Fin n => n - s.val ≤ j.val) =
                  Finset.Ici ⟨n - s.val, by omega⟩ := by
                ext j
                simp [Fin.le_iff_val_le_val]
              rw [hbij]
              simp only [Fin.card_Ici]
              omega
          rw [hcard_ge]
      have hin_y :
          cf (Fin.last d) ∈ Finset.univ.filter (fun j : Fin n => n - 1 - s.val ≤ j.val) := by
        rw [← hset_y, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [N.output_eq_evalAt]
        exact (hcf (Fin.last d)).2.1
      have hnot_s : cf (Fin.last d) ∉ Finset.univ.filter (fun j : Fin n => n - s.val ≤ j.val) := by
        rw [← hset_s, Finset.mem_filter]
        intro hmem
        have := hmem.2
        rw [N.output_eq_evalAt, (hcf (Fin.last d)).1] at this
        contradiction
      rw [Finset.mem_filter] at hin_y hnot_s
      simp only [Finset.mem_univ, true_and, not_le] at hin_y hnot_s
      exact Fin.ext (by simp only; omega)
    rw [← hlast_eq]
    simpa [a_mid, Fin.val_last] using hreach
  have hinj : Function.Injective (fun s : Fin U.card => (⟨n - 1 - s.val, by omega⟩ : Fin n)) := by
    intro s₁ s₂ h
    have hval := congrArg Fin.val h
    simp only at hval
    exact Fin.ext (by omega)
  have hsub : Finset.univ.image (fun s : Fin U.card => (⟨n - 1 - s.val, by omega⟩ : Fin n)) ⊆
      Finset.univ.filter fun c₂ => Reachable N a_mid.val c_mid d c₂ := by
    intro c₂ hc₂
    rw [Finset.mem_image] at hc₂
    obtain ⟨s, _, rfl⟩ := hc₂
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_out s⟩
  have hcard_right : U.card ≤ k ^ h_right := by
    calc
      U.card = (Finset.univ.image
          (fun s : Fin U.card => (⟨n - 1 - s.val, by omega⟩ : Fin n))).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      _ ≤ (Finset.univ.filter fun c₂ => Reachable N a_mid.val c_mid d c₂).card :=
        Finset.card_le_card hsub
      _ ≤ k ^ (d - a_mid.val) := hcard_right_le (by simp [a_mid]; omega) le_rfl c_mid
      _ = k ^ h_right := by congr 1; simp [a_mid]; omega
  omega

/-- **Theorem 4**: For any sorting network with `n` inputs, arity `k = N.arity`, and depth
`d ≥ 1`, we have `k ≥ (n / 2) ^ (1 / ⌈d / 2⌉)`. -/
theorem arity_ge_of_sorts {n d : ℕ} (hd : 1 ≤ d) {N : SortingNetwork n d} (hN : N.Sorts) :
    ((n : ℝ) / 2) ^ ((1 : ℝ) / (((d + 1) / 2 : ℕ) : ℝ)) ≤ (N.arity : ℝ) := by
  have hnat := two_mul_arity_pow_ge hd hN
  have hceil_pos : (0 : ℝ) < (((d + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < (d + 1) / 2)
  have hreal : (n : ℝ) / 2 ≤ (N.arity : ℝ) ^ (((d + 1) / 2 : ℕ) : ℝ) := by
    have h1 : (n : ℝ) ≤ 2 * (N.arity : ℝ) ^ ((d + 1) / 2) := by exact_mod_cast hnat
    rw [Real.rpow_natCast]
    linarith
  calc
    ((n : ℝ) / 2) ^ ((1 : ℝ) / (((d + 1) / 2 : ℕ) : ℝ))
        ≤ ((N.arity : ℝ) ^ (((d + 1) / 2 : ℕ) : ℝ)) ^
            ((1 : ℝ) / (((d + 1) / 2 : ℕ) : ℝ)) := by
          gcongr
    _ = (N.arity : ℝ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hceil_pos.ne',
            Real.rpow_one]

end Theorem4

section GrowingBranch

/-- **Definition 5 (Growing branch)**: A sequence of vectors `x 0, ..., x (m - 1) ∈ {0, 1}^n` is
a growing branch if each `x (i + 1)` is obtained from `x i` by flipping some coordinate from
`false` to `true`. -/
@[expose] def IsGrowingBranch {n m : ℕ} (x : Fin m → (Fin n → Bool)) : Prop :=
  ∀ i : ℕ, ∀ hi : i + 1 < m, FlipAt (x ⟨i, Nat.lt_of_succ_lt hi⟩) (x ⟨i + 1, hi⟩)

theorem isGrowingBranch_mono {n m : ℕ} {x : Fin m → (Fin n → Bool)} (hx : IsGrowingBranch x)
    {i j : Fin m} (hij : i ≤ j) : x i ≤ x j := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hij)
  induction r generalizing j with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    rw [heq]
  | succ r ih =>
    have hj_pos : 0 < j.val := by omega
    let j' : Fin m := ⟨j.val - 1, by omega⟩
    have hj'_lt : j'.val + 1 < m := by simp [j']; omega
    have hj'_succ : (⟨j'.val + 1, hj'_lt⟩ : Fin m) = j := Fin.ext (by simp [j']; omega)
    have hle' : i ≤ j' := Fin.le_iff_val_le_val.mpr (by simp [j']; omega)
    have h1 := ih hle' (by simp [j']; omega)
    have h2 := flipAt_le (hx j'.val hj'_lt)
    rw [hj'_succ] at h2
    exact h1.trans h2

/-- **Lemma 6**: If a sorting network of depth `d ≥ 1` has a growing branch of length `k - 1`
(`k ≥ 2`) such that at every step we have access to at least 2 distinct cells before the last
layer, then some comparator in the last layer has arity at least `k`. -/
theorem lastLayerArity_ge_of_growingBranch {n d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k)
    {N : SortingNetwork n d} (hN : N.Sorts)
    {x : Fin (k - 1) → (Fin n → Bool)} (hx : IsGrowingBranch x)
    (hacc : ∀ i : Fin (k - 1), ∃ c₁ c₂ : Fin n, c₁ ≠ c₂ ∧
      HasAccess N ⟨d - 1, by omega⟩ c₁ (x i) ∧ HasAccess N ⟨d - 1, by omega⟩ c₂ (x i)) :
    k ≤ layerArity (N.layers ⟨d - 1, by omega⟩) := by
  classical
  rw [SortingNetwork.zero_one_principle] at hN
  set a_pen : Fin (d + 1) := ⟨d - 1, by omega⟩
  set a_last : Fin d := ⟨d - 1, by omega⟩
  have hlast_succ : a_last.succ = Fin.last d := Fin.ext (by simp [a_last]; omega)
  have hpen_cast : a_last.castSucc = a_pen := Fin.ext (by simp [a_last, a_pen])
  let S : Fin (k - 1) → Finset (Fin n) :=
    fun i => Finset.univ.filter fun c => HasAccess N a_pen c (x i)
  have hS_card : ∀ i : Fin (k - 1), 2 ≤ (S i).card := by
    intro i
    obtain ⟨c₁, c₂, hne, hc₁, hc₂⟩ := hacc i
    have hsub : ({c₁, c₂} : Finset (Fin n)) ⊆ S i := by
      intro c hc
      rw [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₁⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₂⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at this
  have hS_same_part : ∀ i : Fin (k - 1), ∀ c₁ ∈ S i, ∀ c₂ ∈ S i,
      (N.layers a_last).part c₁ = (N.layers a_last).part c₂ := by
    intro i c₁ hc₁ c₂ hc₂
    by_contra hne
    rw [Finset.mem_filter] at hc₁ hc₂
    have h1 := hc₁.2
    have h2 := hc₂.2
    rw [← hpen_cast] at h1 h2
    obtain ⟨c₁', hc₁'_part, hc₁'_acc⟩ := hasAccess_after_layer_of_hasAccess N a_last h1
    obtain ⟨c₂', hc₂'_part, hc₂'_acc⟩ := hasAccess_after_layer_of_hasAccess N a_last h2
    rw [hlast_succ] at hc₁'_acc hc₂'_acc
    have heq := hasAccess_last_subsingleton hN hc₁'_acc hc₂'_acc
    subst heq
    have hp1 := (N.layers a_last).part_eq_of_mem
      ((N.layers a_last).part_mem.mpr (Finset.mem_univ c₁)) hc₁'_part
    have hp2 := (N.layers a_last).part_eq_of_mem
      ((N.layers a_last).part_mem.mpr (Finset.mem_univ c₂)) hc₂'_part
    exact hne (hp1.symm.trans hp2)
  have hstep_drop : ∀ i : ℕ, ∀ hi : i + 1 < k - 1,
      (∃ c ∈ S ⟨i, Nat.lt_of_succ_lt hi⟩,
        ∀ j : Fin (k - 1), i < j.val → c ∉ S j) ∧
      (S ⟨i, Nat.lt_of_succ_lt hi⟩ ∩ S ⟨i + 1, hi⟩).Nonempty := by
    intro i hi
    have hfl := hx i hi
    obtain ⟨cf, hcf, _⟩ := exists_flipPath N hfl
    have hcf_mem : cf a_pen ∈ S ⟨i, Nat.lt_of_succ_lt hi⟩ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcf a_pen).1, x ⟨i + 1, hi⟩, hfl,
        (hcf a_pen).2.1⟩
    have hcf_not : ∀ j : Fin (k - 1), i < j.val → cf a_pen ∉ S j := by
      intro j hj hmem
      rw [Finset.mem_filter] at hmem
      have hle : x ⟨i + 1, hi⟩ ≤ x j :=
        isGrowingBranch_mono hx (Fin.le_iff_val_le_val.mpr hj)
      have hmono := N.evalAt_mono hle a_pen (cf a_pen)
      rw [(hcf a_pen).2.1, hmem.2.1] at hmono
      exact absurd hmono (not_le_of_gt (by decide : (false : Bool) < true))
    have hcard := hS_card ⟨i, Nat.lt_of_succ_lt hi⟩
    have hex_other : ∃ c' ∈ S ⟨i, Nat.lt_of_succ_lt hi⟩, c' ≠ cf a_pen := by
      by_contra hnone
      push Not at hnone
      have hsub : S ⟨i, Nat.lt_of_succ_lt hi⟩ ⊆ {cf a_pen} := fun c hc => by
        simp [hnone c hc]
      have := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at this
      omega
    obtain ⟨c', hc'mem, hc'ne⟩ := hex_other
    have hc'zero : N.evalAt (x ⟨i + 1, hi⟩) a_pen c' = false := by
      rw [(hcf a_pen).2.2 c' hc'ne]
      exact (Finset.mem_filter.mp hc'mem).2.1
    have hc'next : c' ∈ S ⟨i + 1, hi⟩ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hasAccess_of_flipAt N a_pen c' (Finset.mem_filter.mp hc'mem).2 hfl hc'zero⟩
    exact ⟨⟨cf a_pen, hcf_mem, hcf_not⟩, ⟨c', Finset.mem_inter.mpr ⟨hc'mem, hc'next⟩⟩⟩
  have hpos : 0 < k - 1 := by omega
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < 2) (hS_card ⟨0, hpos⟩))
  let I₀ := (N.layers a_last).part c₀
  have hI_mem : I₀ ∈ (N.layers a_last).parts :=
    (N.layers a_last).part_mem.mpr (Finset.mem_univ c₀)
  have hS_sub : ∀ i : ℕ, ∀ hi : i < k - 1, S ⟨i, hi⟩ ⊆ I₀ := by
    intro i
    induction i with
    | zero =>
      intro hi c hc
      have hpeq := hS_same_part ⟨0, hi⟩ c hc c₀ hc₀
      have hc_mem : c ∈ (N.layers a_last).part c := (N.layers a_last).mem_part (Finset.mem_univ c)
      rwa [hpeq] at hc_mem
    | succ i ih =>
      intro hi c hc
      have hi' : i + 1 < k - 1 := hi
      obtain ⟨c_mid, hc_mid⟩ := (hstep_drop i hi').2
      rw [Finset.mem_inter] at hc_mid
      have hc_mid_I : c_mid ∈ I₀ := ih (Nat.lt_of_succ_lt hi') hc_mid.1
      have hpeq1 := hS_same_part ⟨i + 1, hi⟩ c hc c_mid hc_mid.2
      have hpeq2 : (N.layers a_last).part c_mid = I₀ :=
        (N.layers a_last).part_eq_of_mem hI_mem hc_mid_I
      have hc_mem : c ∈ (N.layers a_last).part c := (N.layers a_last).mem_part (Finset.mem_univ c)
      rwa [hpeq1, hpeq2] at hc_mem
  have htail_card : ∀ m : ℕ, m < k - 1 →
      k - 1 - m + 1 ≤
        ((Finset.univ.filter fun i : Fin (k - 1) => m ≤ i.val).biUnion S).card := by
    intro m hm
    have hdiff : ∃ t, k - 1 - 1 - m = t := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ := hdiff
    induction t generalizing m with
    | zero =>
      have hm_eq : m = k - 2 := by omega
      subst hm_eq
      have hsub : S ⟨k - 2, hm⟩ ⊆
          (Finset.univ.filter fun i : Fin (k - 1) => k - 2 ≤ i.val).biUnion S :=
        Finset.subset_biUnion_of_mem S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
      have hcard := (hS_card ⟨k - 2, hm⟩).trans (Finset.card_le_card hsub)
      omega
    | succ t ih =>
      have hm1 : m + 1 < k - 1 := by omega
      have ih' := ih (m + 1) hm1 (by omega)
      obtain ⟨c_drop, hc_drop_in, hc_drop_not⟩ := (hstep_drop m hm1).1
      set T := (Finset.univ.filter fun i : Fin (k - 1) => m + 1 ≤ i.val).biUnion S
      have hT_sub : T ⊆ (Finset.univ.filter fun i : Fin (k - 1) => m ≤ i.val).biUnion S := by
        intro c hc
        rw [Finset.mem_biUnion] at hc ⊢
        obtain ⟨i, hi, hci⟩ := hc
        rw [Finset.mem_filter] at hi
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hci⟩
      have hc_drop_notT : c_drop ∉ T := by
        intro hcT
        rw [Finset.mem_biUnion] at hcT
        obtain ⟨j, hj, hcj⟩ := hcT
        rw [Finset.mem_filter] at hj
        exact hc_drop_not j (by omega) hcj
      have hsub_ins : insert c_drop T ⊆
          (Finset.univ.filter fun i : Fin (k - 1) => m ≤ i.val).biUnion S := by
        intro c hc
        rw [Finset.mem_insert] at hc
        rcases hc with rfl | hcT
        · exact Finset.subset_biUnion_of_mem S
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩) hc_drop_in
        · exact hT_sub hcT
      have hcard := Finset.card_le_card hsub_ins
      rw [Finset.card_insert_of_notMem hc_drop_notT] at hcard
      omega
  have hunion_sub : (Finset.univ.filter fun i : Fin (k - 1) => 0 ≤ i.val).biUnion S ⊆ I₀ := by
    intro c hc
    rw [Finset.mem_biUnion] at hc
    obtain ⟨i, _, hci⟩ := hc
    exact hS_sub i.val i.isLt hci
  have hk_le : k ≤ I₀.card := by
    have h0 := htail_card 0 hpos
    have h1 := Finset.card_le_card hunion_sub
    omega
  exact (le_layerArity_iff (by omega)).mpr ⟨I₀, hI_mem, hk_le⟩

end GrowingBranch

end Papers.lipics_itcs_2023_43

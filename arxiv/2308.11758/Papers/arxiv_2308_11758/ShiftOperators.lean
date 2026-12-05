module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domenico Cantone, Simone Faro, Arianna
   Pavone, Caterina Viola, "Quantum Circuits for Fixed Substring Matching Problems",
   arXiv:2308.11758, https://arxiv.org/abs/2308.11758. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11758.Combinatorics
public import Papers.arxiv_2308_11758.LayeredCircuit
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Range

/-!
# Register Block Helpers, Register Reversal, and Circular Shift Operators (§4.1, §4.3)

This module provides contiguous register-block combinators and constructs the register reversal
operator `≑` (§4.3) and uncontrolled / controlled circular shift operators `ROT_s` / `cROT_s`
(§4.1) of Cantone, Faro, Pavone, and Viola, *Quantum Circuits for Fixed Substring Matching
Problems* (`arXiv:2308.11758`).

## Main definitions

* `Papers.arxiv_2308_11758.inBlock`, `BlocksDisjoint`: contiguous register intervals and
  disjointness predicates.
* `Papers.arxiv_2308_11758.revCircuit`: register reversal `≑` of depth `≤ 3` (§4.3).
* `Papers.arxiv_2308_11758.rotCircuit`: uncontrolled circular shift `ROT_s` of depth `≤ 6` (§4.1).
* `Papers.arxiv_2308_11758.ctrlRotCircuit`: controlled circular shift `cROT_s` of depth
  `≤ 2 * Nat.clog 2 (m / 2 + 1) + 6` with clean ancilla restoration (§4.1).

## Main results

* `Papers.arxiv_2308_11758.readBit_classicalRun_revCircuit`, `revCircuit_depth_le`.
* `Papers.arxiv_2308_11758.readBit_classicalRun_rotCircuit`, `rotCircuit_depth_le`.
* `Papers.arxiv_2308_11758.readBit_classicalRun_ctrlRotCircuit`, `ctrlRotCircuit_depth_le`.
* `Papers.arxiv_2308_11758.rev_upper_limit_even_note`: witness noting that the displayed
  upper index `⌊m / 2⌋` (`main.tex:655`) includes an extra swap duplicating index `m / 2 - 1`
  for even `m`, whereas `0 ≤ i < ⌊m / 2⌋` (`main.tex:658`) performs exact reversal.
-/

public section

namespace Papers.arxiv_2308_11758

open Cslib.Quantum Cslib.Quantum.GateCode

section BlockHelpers

/-- Contiguous register interval predicate: wire `q` lies in `[off, off + m)`. -/
abbrev inBlock (off m q : ℕ) : Prop :=
  off ≤ q ∧ q < off + m

/-- Two contiguous intervals `[o₁, o₁ + m₁)` and `[o₂, o₂ + m₂)` are disjoint. -/
abbrev BlocksDisjoint (o₁ m₁ o₂ m₂ : ℕ) : Prop :=
  o₁ + m₁ ≤ o₂ ∨ o₂ + m₂ ≤ o₁

/-- Two disjoint blocks share no wire. -/
theorem blocksDisjoint_not_both {o₁ m₁ o₂ m₂ q : ℕ} (h : BlocksDisjoint o₁ m₁ o₂ m₂)
    (h₁ : inBlock o₁ m₁ q) (h₂ : inBlock o₂ m₂ q) : False := by
  rcases h with h | h <;> omega

/-- Every wire in `List.range' off m` lies in `[off, off + m)`. -/
theorem mem_range'_iff_inBlock {off m q : ℕ} :
    q ∈ List.range' off m ↔ inBlock off m q := by
  simp only [List.mem_range', inBlock]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨q - off, by omega, by omega⟩

/-- Disjointness of a list of `List.range'` wires from a single wire `c`. -/
theorem nodup_cons_range' {c off m : ℕ} (hc : ¬ inBlock off m c) :
    (c :: List.range' off m).Nodup := by
  rw [List.nodup_cons]
  exact ⟨fun hm => hc (mem_range'_iff_inBlock.mp hm), List.nodup_range'⟩

/-- Disjointness of two `List.range'` lists on disjoint blocks. -/
theorem nodup_append_range' {o₁ m₁ o₂ m₂ : ℕ} (h : BlocksDisjoint o₁ m₁ o₂ m₂) :
    (List.range' o₁ m₁ ++ List.range' o₂ m₂).Nodup := by
  rw [List.nodup_append]
  refine ⟨List.nodup_range', List.nodup_range', fun a ha b hb heq => ?_⟩
  subst heq
  exact blocksDisjoint_not_both h (mem_range'_iff_inBlock.mp ha) (mem_range'_iff_inBlock.mp hb)

/-- Helper for proving `Pairwise GatesDisjoint` on `(l.map f)` from index disjointness. -/
theorem pairwise_map_gatesDisjoint {α : Type*} {l : List α} {f : α → GateCode}
    (hnd : l.Nodup) (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → GatesDisjoint (f a) (f b)) :
    (l.map f).Pairwise GatesDisjoint := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hndl⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih hndl fun x hx y hy =>
      hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
    intro g hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
    exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) (fun heq => ha (heq ▸ hb))

/-- General helper for `parMany` over indexed pairwise wire-disjoint circuits:
running them in parallel updates each wire in block `P i` identically to running `C i` alone,
and leaves wires outside all `P i` unchanged. -/
theorem parMany_range_foldl {N : ℕ} {k : ℕ} (C : ℕ → LayeredCircuit)
    (P : ℕ → ℕ → Prop) (hP : ∀ i < k, ∀ g ∈ (C i).flatten, ∀ q ∈ gateQubits g, P i q)
    (hdisj : ∀ i < k, ∀ j < k, i ≠ j → ∀ q, P i q → ¬ P j q)
    (x : Fin N → Bool) :
    (∀ i < k, ∀ q, P i q →
      readBit ((List.range k).foldl (fun y idx => classicalRun (C idx).flatten y) x) q =
        readBit (classicalRun (C i).flatten x) q) ∧
    (∀ q, (∀ i < k, ¬ P i q) →
      readBit ((List.range k).foldl (fun y idx => classicalRun (C idx).flatten y) x) q =
        readBit x q) := by
  induction k with
  | zero =>
    exact ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | succ k ih =>
    have hP' : ∀ i < k, ∀ g ∈ (C i).flatten, ∀ q ∈ gateQubits g, P i q :=
      fun i hi => hP i (Nat.lt_succ_of_lt hi)
    have hdisj' : ∀ i < k, ∀ j < k, i ≠ j → ∀ q, P i q → ¬ P j q :=
      fun i hi j hj => hdisj i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj)
    obtain ⟨ih1, ih2⟩ := ih hP' hdisj'
    have hfold : (List.range (k + 1)).foldl (fun y idx => classicalRun (C idx).flatten y) x =
        classicalRun (C k).flatten
          ((List.range k).foldl (fun y idx => classicalRun (C idx).flatten y) x) := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hfold]
    set yk := (List.range k).foldl (fun y idx => classicalRun (C idx).flatten y) x
    constructor
    · intro i hi q hq
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | hik
      · have hnt : ∀ g ∈ (C k).flatten, target g ≠ q := by
          intro g hg heq
          exact hdisj i hi k (Nat.lt_succ_self k) (by omega) q hq
            (hP k (Nat.lt_succ_self k) g hg q (by rw [← heq]; exact List.mem_cons_self ..))
        rw [readBit_classicalRun_of_forall_ne hnt yk, ih1 i hlt q hq]
      · subst hik
        exact readBit_classicalRun_congr_on (P i) (hP i (Nat.lt_succ_self i))
          (fun p hp => ih2 p fun j hj hjp =>
            hdisj j (Nat.lt_succ_of_lt hj) i (Nat.lt_succ_self i) (by omega) p hjp hp) q hq
    · intro q hq
      have hnt : ∀ g ∈ (C k).flatten, target g ≠ q := by
        intro g hg heq
        exact hq k (Nat.lt_succ_self k)
          (hP k (Nat.lt_succ_self k) g hg q (by rw [← heq]; exact List.mem_cons_self ..))
      rw [readBit_classicalRun_of_forall_ne hnt yk,
        ih2 q fun j hj => hq j (Nat.lt_succ_of_lt hj)]

/-- Parallel composition of `k` indexed disjoint classical circuits is classical layered. -/
theorem isClassicalLayered_parMany_range {N k : ℕ} (C : ℕ → LayeredCircuit)
    (P : ℕ → ℕ → Prop)
    (hcls : ∀ i < k, IsClassicalLayered N (C i))
    (hP : ∀ i < k, ∀ g ∈ (C i).flatten, ∀ q ∈ gateQubits g, P i q)
    (hdisj : ∀ i < k, ∀ j < k, i ≠ j → ∀ q, P i q → ¬ P j q) :
    IsClassicalLayered N (parMany ((List.range k).map C)) := by
  refine isClassicalLayered_parMany ?_ ?_
  · intro D hD
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hD
    exact hcls i (List.mem_range.mp hi)
  · rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem fun {i j} hi hj hlt => ?_
    intro g₁ hg₁ g₂ hg₂ q hq₁ hq₂
    exact hdisj i (List.mem_range.mp hi) j (List.mem_range.mp hj) (by omega) q
      (hP i (List.mem_range.mp hi) g₁ hg₁ q hq₁) (hP j (List.mem_range.mp hj) g₂ hg₂ q hq₂)

/-- `classicalRun` of `parMany ((List.range k).map C)` equals folding `C 0, ..., C (k - 1)`. -/
theorem classicalRun_parMany_range {N k : ℕ} (C : ℕ → LayeredCircuit)
    (P : ℕ → ℕ → Prop)
    (hP : ∀ i < k, ∀ g ∈ (C i).flatten, ∀ q ∈ gateQubits g, P i q)
    (hdisj : ∀ i < k, ∀ j < k, i ≠ j → ∀ q, P i q → ¬ P j q)
    (x : Fin N → Bool) :
    classicalRun (parMany ((List.range k).map C)).flatten x =
      (List.range k).foldl (fun y idx => classicalRun (C idx).flatten y) x := by
  rw [classicalRun_parMany, List.foldl_map]
  rw [List.pairwise_map]
  refine List.pairwise_lt_range.imp_of_mem fun {i j} hi hj hlt => ?_
  intro g₁ hg₁ g₂ hg₂ q hq₁ hq₂
  exact hdisj i (List.mem_range.mp hi) j (List.mem_range.mp hj) (by omega) q
    (hP i (List.mem_range.mp hi) g₁ hg₁ q hq₁) (hP j (List.mem_range.mp hj) g₂ hg₂ q hq₂)

end BlockHelpers

section ReversalAndRotation

/-! ### §4.3 Register Reversal Operator (`≑`) and §4.1 Circular Shift (`ROT_s`) -/

/-- **Register reversal operator `≑` (§4.3)**: reverses `[off, off + m)` in place via `⌊m / 2⌋`
parallel SWAP gates of depth `≤ 3`. -/
def revCircuit (off m : ℕ) : LayeredCircuit :=
  parMany ((List.range (m / 2)).map fun i => swapCircuit (off + i) (off + (m - 1 - i)))

/-- Depth bound for `revCircuit`: constant depth `≤ 3` (§4.3). -/
theorem revCircuit_depth_le (off m : ℕ) : layeredDepth (revCircuit off m) ≤ 3 :=
  layeredDepth_parMany_le _ 3 fun C hC => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC
    simp [layeredDepth_swapCircuit]

/-- Every gate in `revCircuit off m` touches only wires in `[off, off + m)`. -/
theorem revCircuit_qubits_subset (off m : ℕ) :
    ∀ g ∈ (revCircuit off m).flatten, ∀ q ∈ gateQubits g, inBlock off m q := by
  intro g hg q hq
  obtain ⟨C, hC, hgC⟩ := (mem_parMany_flatten_iff _ g).mp hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hC
  have hi' : i < m / 2 := List.mem_range.mp hi
  rcases swapCircuit_qubits_subset (off + i) (off + (m - 1 - i)) g hgC q hq with rfl | rfl <;>
    exact ⟨by omega, by omega⟩

/-- `revCircuit off m` is a valid classical layered circuit on `N` qubits when `off + m ≤ N`. -/
theorem revCircuit_isClassicalLayered {N off m : ℕ} (hN : off + m ≤ N) :
    IsClassicalLayered N (revCircuit off m) := by
  refine isClassicalLayered_parMany_range
    (fun i => swapCircuit (off + i) (off + (m - 1 - i)))
    (fun i q => q = off + i ∨ q = off + (m - 1 - i)) ?_ ?_ ?_
  · intro i hi
    exact swapCircuit_isClassicalLayered (by omega) (by omega) (by omega)
  · intro i _ g hg q hq
    exact swapCircuit_qubits_subset (off + i) (off + (m - 1 - i)) g hg q hq
  · intro i hi j hj hne q h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> omega

/-- **Semantics of `revCircuit` (§4.3)**: reverses the bits in `[off, off + m)` and leaves every
wire outside `[off, off + m)` unchanged. -/
theorem readBit_classicalRun_revCircuit {N off m : ℕ} (hN : off + m ≤ N)
    (x : Fin N → Bool) (q : ℕ) :
    readBit (classicalRun (revCircuit off m).flatten x) q =
      if inBlock off m q then readBit x (off + (m - 1 - (q - off))) else readBit x q := by
  let C := fun i => swapCircuit (off + i) (off + (m - 1 - i))
  let P := fun i q => q = off + i ∨ q = off + (m - 1 - i)
  have hP : ∀ i < m / 2, ∀ g ∈ (C i).flatten, ∀ p ∈ gateQubits g, P i p :=
    fun i _ g hg p hp => swapCircuit_qubits_subset (off + i) (off + (m - 1 - i)) g hg p hp
  have hdisj : ∀ i < m / 2, ∀ j < m / 2, i ≠ j → ∀ p, P i p → ¬ P j p := by
    intro i hi j hj hne p h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> omega
  rw [revCircuit, classicalRun_parMany_range C P hP hdisj x]
  obtain ⟨h1, h2⟩ := parMany_range_foldl C P hP hdisj x
  by_cases hq : inBlock off m q
  · rw [ite_eq_left hq]
    let k := q - off
    have hkm : k < m := by omega
    by_cases hlt : k < m / 2
    · rw [h1 k hlt q (Or.inl (by omega))]
      have hswap : readBit (classicalRun (C k).flatten x) (off + k) =
          readBit x (off + (m - 1 - k)) := by
        rw [show (C k).flatten = swapWireCodes (off + k) (off + (m - 1 - k)) from rfl]
        exact readBit_classicalRun_swapWireCodes (by omega) (by omega) (by omega) x
      rw [show q = off + k by omega, hswap]
      congr 1; omega
    · by_cases hgt : m - 1 - k < m / 2
      · let i := m - 1 - k
        rw [h1 i hgt q (Or.inr (by omega))]
        have hswap : readBit (classicalRun (C i).flatten x) (off + (m - 1 - i)) =
            readBit x (off + i) :=
          readBit_classicalRun_swapCircuit_snd (by omega) (by omega) (by omega) x
        rw [show q = off + (m - 1 - i) by omega, hswap]
        congr 1; omega
      · have hmid : q = off + (m - 1 - k) := by omega
        rw [← hmid]
        exact h2 q fun i hi hPi => by rcases hPi with h | h <;> omega
  · rw [ite_eq_right hq]
    exact h2 q fun i hi hPi => by
      rcases hPi with rfl | rfl <;> exact hq ⟨by omega, by omega⟩

/-- Formalization note witness (`main.tex:655` vs `main.tex:658`): for even `m = 2 * k` (`k ≥ 1`),
index `i = m / 2` in the displayed upper limit `0 .. ⌊m / 2⌋` swaps the exact same wire pair
`{k - 1, k}` as `i = m / 2 - 1`, undoing the middle swap; the `⌊m / 2⌋` indices `0 ≤ i < m / 2`
(`revCircuit`) perform exact reversal. -/
theorem rev_upper_limit_even_note {k : ℕ} (hk : 1 ≤ k) :
    (k - 1, 2 * k - 1 - (k - 1)) = (2 * k - 1 - k, k) := by
  ext <;> omega

/-- **Uncontrolled circular shift operator `ROT_s` (§4.1)**: shifts `[off, off + m)` right by `s`
positions in constant depth `≤ 6` using two reversal layers (`rev [0,m)`, then `rev [0,s')` in
parallel with `rev [s',m)`). -/
def rotCircuit (off m s : ℕ) : LayeredCircuit :=
  if m = 0 then []
  else
    let s' := s % m
    revCircuit off m ++ parLayers (revCircuit off s') (revCircuit (off + s') (m - s'))

/-- Depth bound for `rotCircuit`: constant depth `≤ 6` (a fortiori `O(log m)`, §4.1). -/
theorem rotCircuit_depth_le (off m s : ℕ) : layeredDepth (rotCircuit off m s) ≤ 6 := by
  unfold rotCircuit
  split_ifs
  · simp
  · simp only [layeredDepth_append, layeredDepth_parLayers]
    have h1 := revCircuit_depth_le off m
    have h2 := revCircuit_depth_le off (s % m)
    have h3 := revCircuit_depth_le (off + s % m) (m - s % m)
    omega

/-- `rotCircuit off m s` is a valid classical layered circuit on `N` qubits when `off + m ≤ N`. -/
theorem rotCircuit_isClassicalLayered {N off m s : ℕ} (hN : off + m ≤ N) :
    IsClassicalLayered N (rotCircuit off m s) := by
  unfold rotCircuit
  split_ifs with hm
  · exact IsClassicalLayered.nil N
  · have hs : s % m < m := Nat.mod_lt s (Nat.pos_of_ne_zero hm)
    refine IsClassicalLayered.append (revCircuit_isClassicalLayered hN) ?_
    refine isClassicalLayered_parLayers (revCircuit_isClassicalLayered (by omega))
      (revCircuit_isClassicalLayered (by omega)) ?_
    intro g₁ hg₁ g₂ hg₂ q hq₁ hq₂
    have h1 := revCircuit_qubits_subset off (s % m) g₁ hg₁ q hq₁
    have h2 := revCircuit_qubits_subset (off + s % m) (m - s % m) g₂ hg₂ q hq₂
    omega

/-- **Semantics of `rotCircuit` (§4.1)**: performs `cyclicShift` by `s` on `[off, off + m)` and
leaves all other wires unchanged. -/
theorem readBit_classicalRun_rotCircuit {N off m s : ℕ} (hN : off + m ≤ N)
    (x : Fin N → Bool) (q : ℕ) :
    readBit (classicalRun (rotCircuit off m s).flatten x) q =
      if inBlock off m q then
        readBit x (off + (q - off + m - s % m) % m)
      else readBit x q := by
  unfold rotCircuit
  by_cases hm : m = 0
  · subst hm
    have hnot : ¬ inBlock off 0 q := by omega
    simp [hnot]
  · simp only [hm, ↓reduceIte]
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hs : s % m < m := Nat.mod_lt s hmpos
    have hdisj : ∀ g₁ ∈ (revCircuit off (s % m)).flatten,
        ∀ g₂ ∈ (revCircuit (off + s % m) (m - s % m)).flatten, GatesDisjoint g₁ g₂ := by
      intro g₁ hg₁ g₂ hg₂ p hp₁ hp₂
      have h1 := revCircuit_qubits_subset off (s % m) g₁ hg₁ p hp₁
      have h2 := revCircuit_qubits_subset (off + s % m) (m - s % m) g₂ hg₂ p hp₂
      omega
    simp only [List.flatten_append, classicalRun_append]
    rw [classicalRun_parLayers hdisj, readBit_classicalRun_revCircuit (by omega)]
    by_cases hq : inBlock off m q
    · rw [ite_eq_left hq]
      by_cases hlt : q - off < s % m
      · have h2 : ¬ inBlock (off + s % m) (m - s % m) q := by omega
        have h1 : inBlock off (s % m) q := ⟨by omega, by omega⟩
        rw [ite_eq_right h2, readBit_classicalRun_revCircuit (by omega), ite_eq_left h1,
          readBit_classicalRun_revCircuit hN]
        have h3 : inBlock off m (off + (s % m - 1 - (q - off))) := ⟨by omega, by omega⟩
        rw [ite_eq_left h3]
        congr 1
        have hmod : (q - off + m - s % m) % m = m - s % m + (q - off) := by
          have hrew : q - off + m - s % m = m - s % m + (q - off) := by omega
          rw [hrew, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
      · have h2 : inBlock (off + s % m) (m - s % m) q := ⟨by omega, by omega⟩
        rw [ite_eq_left h2, readBit_classicalRun_revCircuit (by omega)]
        have h1 : ¬ inBlock off (s % m) (off + s % m + (m - s % m - 1 - (q - (off + s % m)))) := by
          omega
        rw [ite_eq_right h1, readBit_classicalRun_revCircuit hN]
        have h3 : inBlock off m (off + s % m + (m - s % m - 1 - (q - (off + s % m)))) :=
          ⟨by omega, by omega⟩
        rw [ite_eq_left h3]
        congr 1
        have hmod : (q - off + m - s % m) % m = q - off - s % m := by
          have hrew : q - off + m - s % m = (q - off - s % m) + m := by omega
          rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
    · rw [ite_eq_right hq]
      have h1 : ¬ inBlock off (s % m) q := by omega
      have h2 : ¬ inBlock (off + s % m) (m - s % m) q := by omega
      rw [ite_eq_right h2, readBit_classicalRun_revCircuit (by omega), ite_eq_right h1,
        readBit_classicalRun_revCircuit hN, ite_eq_right hq]

/-- Core controlled reversal layer: reverses `[off, off + m)` using `m / 2` parallel Fredkin gates
whose control wires are `anc, anc + 1, ..., anc + m / 2 - 1`. -/
def ctrlRevCore (off m anc : ℕ) : LayeredCircuit :=
  parMany ((List.range (m / 2)).map fun i =>
    fredkinCircuit (anc + i) (off + i) (off + (m - 1 - i)))

/-- Depth bound for `ctrlRevCore`: constant depth `≤ 3`. -/
theorem ctrlRevCore_depth_le (off m anc : ℕ) : layeredDepth (ctrlRevCore off m anc) ≤ 3 :=
  layeredDepth_parMany_le _ 3 fun C hC => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC
    simp [layeredDepth_fredkinCircuit]

private theorem ctrlRevCore_qubits_subset (off m anc : ℕ) :
    ∀ g ∈ (ctrlRevCore off m anc).flatten,
      (∀ q ∈ gateQubits g, inBlock off m q ∨ inBlock anc (m / 2) q) ∧
      inBlock off m (target g) := by
  intro g hg
  obtain ⟨C, hC, hgC⟩ := (mem_parMany_flatten_iff _ g).mp hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hC
  have hi' : i < m / 2 := List.mem_range.mp hi
  obtain ⟨hqsub, htgt⟩ := fredkinCircuit_qubits_subset (anc + i) (off + i) (off + (m - 1 - i)) g hgC
  refine ⟨fun q hq => ?_, ?_⟩
  · rcases hqsub q hq with rfl | rfl | rfl
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
  · rcases htgt with h | h <;> exact ⟨by omega, by omega⟩

private theorem ctrlRevCore_isClassicalLayered {N off m anc : ℕ}
    (hN1 : off + m ≤ N) (hN2 : anc + m / 2 ≤ N) (hdisj : BlocksDisjoint off m anc (m / 2)) :
    IsClassicalLayered N (ctrlRevCore off m anc) := by
  refine isClassicalLayered_parMany_range
    (fun i => fredkinCircuit (anc + i) (off + i) (off + (m - 1 - i)))
    (fun i q => q = anc + i ∨ q = off + i ∨ q = off + (m - 1 - i)) ?_ ?_ ?_
  · intro i hi
    have hca : anc + i ≠ off + i := by rcases hdisj with h | h <;> omega
    have hcb : anc + i ≠ off + (m - 1 - i) := by rcases hdisj with h | h <;> omega
    exact fredkinCircuit_isClassicalLayered hca hcb (by omega) (by omega) (by omega) (by omega)
  · intro i _ g hg q hq
    exact (fredkinCircuit_qubits_subset (anc + i) (off + i) (off + (m - 1 - i)) g hg).1 q hq
  · intro i hi j hj hne q h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
      rcases hdisj with hd | hd <;> omega

private theorem readBit_classicalRun_ctrlRevCore {N off m anc : ℕ}
    (hN1 : off + m ≤ N) (hdisj : BlocksDisjoint off m anc (m / 2))
    (cv : Bool) (x : Fin N → Bool) (hanc : ∀ i < m / 2, readBit x (anc + i) = cv) (q : ℕ) :
    readBit (classicalRun (ctrlRevCore off m anc).flatten x) q =
      if inBlock off m q then
        (if cv then readBit x (off + (m - 1 - (q - off))) else readBit x q)
      else readBit x q := by
  let C := fun i => fredkinCircuit (anc + i) (off + i) (off + (m - 1 - i))
  let P := fun i q => q = anc + i ∨ q = off + i ∨ q = off + (m - 1 - i)
  have hP : ∀ i < m / 2, ∀ g ∈ (C i).flatten, ∀ p ∈ gateQubits g, P i p :=
    fun i _ g hg p hp =>
      (fredkinCircuit_qubits_subset (anc + i) (off + i) (off + (m - 1 - i)) g hg).1 p hp
  have hPdisj : ∀ i < m / 2, ∀ j < m / 2, i ≠ j → ∀ p, P i p → ¬ P j p := by
    intro i hi j hj hne p h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
      rcases hdisj with hd | hd <;> omega
  by_cases hq : inBlock off m q
  · rw [ite_eq_left hq, ctrlRevCore, classicalRun_parMany_range C P hP hPdisj x]
    obtain ⟨h1, h2⟩ := parMany_range_foldl C P hP hPdisj x
    let k := q - off
    have hkm : k < m := by omega
    by_cases hlt : k < m / 2
    · rw [h1 k hlt q (Or.inr (Or.inl (by omega)))]
      have hca : anc + k ≠ off + k := by rcases hdisj with h | h <;> omega
      have hcb : anc + k ≠ off + (m - 1 - k) := by rcases hdisj with h | h <;> omega
      rw [readBit_classicalRun_fredkinCircuit hca hcb (by omega) (by omega) (by omega),
        hanc k hlt]
      simp [show q = off + k by omega]
    · by_cases hgt : m - 1 - k < m / 2
      · let i := m - 1 - k
        rw [h1 i hgt q (Or.inr (Or.inr (by omega)))]
        have hca : anc + i ≠ off + i := by rcases hdisj with h | h <;> omega
        have hcb : anc + i ≠ off + (m - 1 - i) := by rcases hdisj with h | h <;> omega
        rw [readBit_classicalRun_fredkinCircuit hca hcb (by omega) (by omega) (by omega),
          hanc i hgt]
        have hne : q ≠ off + i := by omega
        have heq : q = off + (m - 1 - i) := by omega
        rw [ite_eq_right hne, ite_eq_left heq]
        cases cv
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact congrArg (readBit x) heq.symm
        · simp only [↓reduceIte]; rfl
      · have hmid : q = off + (m - 1 - k) := by omega
        have hnotP : ∀ i < m / 2, ¬ P i q := by
          intro i hi hPi
          rcases hPi with rfl | h | h <;> rcases hdisj with hd | hd <;> omega
        rw [h2 q hnotP, ← hmid]
        cases cv <;> rfl
  · rw [ite_eq_right hq]
    refine readBit_classicalRun_of_forall_ne (fun g hg heq => ?_) x
    exact hq (heq ▸ (ctrlRevCore_qubits_subset off m anc g hg).2)

/-- **Controlled circular shift operator `cROT_s` (§4.1)**: shifts `[off, off + m)` right by `s`
when control wire `c = 1`, using `m / 2` clean ancillas at `[anc, anc + m / 2)` (restored to
`false` by uncomputation), in depth `≤ 2 * Nat.clog 2 (m / 2 + 1) + 6`. -/
def ctrlRotCircuit (c off m s anc : ℕ) : LayeredCircuit :=
  if m = 0 then []
  else
    let s' := s % m
    let fan := fanoutCircuit c (List.range' anc (m / 2))
    fan ++
      ctrlRevCore off m anc ++
      parLayers (ctrlRevCore off s' anc) (ctrlRevCore (off + s') (m - s') (anc + s' / 2)) ++
      layeredRev fan

/-- Depth bound for `ctrlRotCircuit`: `≤ 2 * Nat.clog 2 (m / 2 + 1) + 6` (`O(log m)`, hence
`O(log² m)` as in §4.1). -/
theorem ctrlRotCircuit_depth_le (c off m s anc : ℕ) :
    layeredDepth (ctrlRotCircuit c off m s anc) ≤ 2 * Nat.clog 2 (m / 2 + 1) + 6 := by
  unfold ctrlRotCircuit
  split_ifs
  · simp
  · simp only [layeredDepth_append, layeredDepth_parLayers, layeredDepth_rev]
    have h1 := fanoutCircuit_depth_le c (List.range' anc (m / 2))
    rw [List.length_range'] at h1
    have h2 := ctrlRevCore_depth_le off m anc
    have h3 := ctrlRevCore_depth_le off (s % m) anc
    have h4 := ctrlRevCore_depth_le (off + s % m) (m - s % m) (anc + s % m / 2)
    omega

/-- `ctrlRotCircuit` is a valid classical layered circuit on `N` qubits. -/
theorem ctrlRotCircuit_isClassicalLayered {N c off m s anc : ℕ}
    (hcN : c < N) (hN1 : off + m ≤ N) (hN2 : anc + m / 2 ≤ N)
    (hcAnc : ¬ inBlock anc (m / 2) c) (hdisj : BlocksDisjoint off m anc (m / 2)) :
    IsClassicalLayered N (ctrlRotCircuit c off m s anc) := by
  unfold ctrlRotCircuit
  split_ifs with hm
  · exact IsClassicalLayered.nil N
  · have hfan : IsClassicalLayered N (fanoutCircuit c (List.range' anc (m / 2))) :=
      fanoutCircuit_isClassicalLayered (nodup_cons_range' hcAnc) fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hcN
        · have := mem_range'_iff_inBlock.mp hq'; omega
    have hstage1 : IsClassicalLayered N (ctrlRevCore off m anc) :=
      ctrlRevCore_isClassicalLayered hN1 hN2 hdisj
    have hs : s % m < m := Nat.mod_lt s (Nat.pos_of_ne_zero hm)
    have hsub1 : BlocksDisjoint off (s % m) anc (s % m / 2) := by
      rcases hdisj with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
    have hsub2 : BlocksDisjoint (off + s % m) (m - s % m) (anc + s % m / 2) ((m - s % m) / 2) := by
      rcases hdisj with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
    have hstage2 : IsClassicalLayered N
        (parLayers (ctrlRevCore off (s % m) anc)
          (ctrlRevCore (off + s % m) (m - s % m) (anc + s % m / 2))) := by
      refine isClassicalLayered_parLayers
        (ctrlRevCore_isClassicalLayered (by omega) (by omega) hsub1)
        (ctrlRevCore_isClassicalLayered (by omega) (by omega) hsub2) ?_
      intro g₁ hg₁ g₂ hg₂ q hq₁ hq₂
      have hb1 := (ctrlRevCore_qubits_subset off (s % m) anc g₁ hg₁).1 q hq₁
      have hb2 := (ctrlRevCore_qubits_subset (off + s % m) (m - s % m) (anc + s % m / 2) g₂ hg₂).1
        q hq₂
      rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> rcases hdisj with hd | hd <;> omega
    exact ((hfan.append hstage1).append hstage2).append hfan.rev

/-- **Semantics & clean ancilla restoration of `ctrlRotCircuit` (§4.1)**:
if `[anc, anc + m / 2)` starts at `false`, then `ctrlRotCircuit` applies `cyclicShift` by `s` to
`[off, off + m)` iff `readBit x c = true`, and leaves `c`, all ancillas, and every other wire
completely restored. -/
theorem readBit_classicalRun_ctrlRotCircuit {N c off m s anc : ℕ}
    (hcN : c < N) (hN1 : off + m ≤ N)
    (hcOff : ¬ inBlock off m c) (hcAnc : ¬ inBlock anc (m / 2) c)
    (hdisj : BlocksDisjoint off m anc (m / 2)) (hN2 : anc + m / 2 ≤ N)
    (x : Fin N → Bool) (hanc : ∀ i < m / 2, readBit x (anc + i) = false) (q : ℕ) :
    readBit (classicalRun (ctrlRotCircuit c off m s anc).flatten x) q =
      if inBlock off m q then
        if readBit x c then readBit x (off + (q - off + m - s % m) % m) else readBit x q
      else readBit x q := by
  unfold ctrlRotCircuit
  by_cases hm : m = 0
  · subst hm
    have hnot : ¬ inBlock off 0 q := by omega
    simp [hnot]
  · simp only [hm, ↓reduceIte]
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hs : s % m < m := Nat.mod_lt s hmpos
    let fan := fanoutCircuit c (List.range' anc (m / 2))
    have hfanNd : (c :: List.range' anc (m / 2)).Nodup := nodup_cons_range' hcAnc
    have hfanLt : ∀ p ∈ c :: List.range' anc (m / 2), p < N := fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hcN
      · have := mem_range'_iff_inBlock.mp hp'; omega
    have hfanCls : IsClassicalLayered N fan := fanoutCircuit_isClassicalLayered hfanNd hfanLt
    have hanc' : ∀ p ∈ List.range' anc (m / 2), readBit x p = false := fun p hp => by
      have hpb := mem_range'_iff_inBlock.mp hp
      have := hanc (p - anc) (by omega)
      rwa [show anc + (p - anc) = p by omega] at this
    let x₁ := classicalRun fan.flatten x
    have hx₁ : ∀ p, readBit x₁ p = if inBlock anc (m / 2) p then readBit x c else readBit x p := by
      intro p
      rw [readBit_classicalRun_fanoutCircuit hfanNd hfanLt x hanc' p]
      by_cases hp : p ∈ List.range' anc (m / 2)
      · rw [ite_eq_left hp, ite_eq_left (mem_range'_iff_inBlock.mp hp)]
      · rw [ite_eq_right hp, ite_eq_right (fun h => hp (mem_range'_iff_inBlock.mpr h))]
    let stage1 := ctrlRevCore off m anc
    let stage2 := parLayers (ctrlRevCore off (s % m) anc)
      (ctrlRevCore (off + s % m) (m - s % m) (anc + s % m / 2))
    let x₂ := classicalRun stage1.flatten x₁
    let x₃ := classicalRun stage2.flatten x₂
    have hx₂ : ∀ p, readBit x₂ p =
        if inBlock off m p then
          (if readBit x c then readBit x (off + (m - 1 - (p - off))) else readBit x p)
        else readBit x₁ p := by
      intro p
      rw [readBit_classicalRun_ctrlRevCore hN1 hdisj (readBit x c) x₁
        (fun i hi => by rw [hx₁]; simp [hi])]
      by_cases hp : inBlock off m p
      · rw [ite_eq_left hp, ite_eq_left hp]
        have hnotA1 : ¬ inBlock anc (m / 2) p := fun h => blocksDisjoint_not_both hdisj hp h
        have hnotA2 : ¬ inBlock anc (m / 2) (off + (m - 1 - (p - off))) :=
          fun h => blocksDisjoint_not_both hdisj ⟨by omega, by omega⟩ h
        rw [hx₁, hx₁, ite_eq_right hnotA1, ite_eq_right hnotA2]
      · rw [ite_eq_right hp, ite_eq_right hp]
    have hx₃ : ∀ p, readBit x₃ p =
        if inBlock off m p then
          (if readBit x c then readBit x (off + (p - off + m - s % m) % m) else readBit x p)
        else readBit x₁ p := by
      intro p
      have hsub1 : BlocksDisjoint off (s % m) anc (s % m / 2) := by
        rcases hdisj with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
      have hsub2 : BlocksDisjoint (off + s % m) (m - s % m)
          (anc + s % m / 2) ((m - s % m) / 2) := by
        rcases hdisj with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
      have hstageDisj : ∀ g₁ ∈ (ctrlRevCore off (s % m) anc).flatten,
          ∀ g₂ ∈ (ctrlRevCore (off + s % m) (m - s % m) (anc + s % m / 2)).flatten,
            GatesDisjoint g₁ g₂ := by
        intro g₁ hg₁ g₂ hg₂ w hw₁ hw₂
        have hb1 := (ctrlRevCore_qubits_subset off (s % m) anc g₁ hg₁).1 w hw₁
        have hb2 := (ctrlRevCore_qubits_subset (off + s % m) (m - s % m) (anc + s % m / 2)
          g₂ hg₂).1 w hw₂
        rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> rcases hdisj with hd | hd <;> omega
      have hanc2 : ∀ i < m / 2, readBit x₂ (anc + i) = readBit x c := by
        intro i hi
        have hna : ¬ inBlock off m (anc + i) :=
          fun h => blocksDisjoint_not_both hdisj h ⟨by omega, by omega⟩
        rw [hx₂, ite_eq_right hna, hx₁, ite_eq_left ⟨by omega, by omega⟩]
      have hanc2a : ∀ i < s % m / 2, readBit x₂ (anc + i) = readBit x c :=
        fun i hi => hanc2 i (by omega)
      have hanc2b : ∀ i < (m - s % m) / 2,
          readBit (classicalRun (ctrlRevCore off (s % m) anc).flatten x₂) (anc + s % m / 2 + i) =
            readBit x c := by
        intro i hi
        rw [readBit_classicalRun_ctrlRevCore (by omega) hsub1 (readBit x c) x₂ hanc2a]
        have hno : ¬ inBlock off (s % m) (anc + s % m / 2 + i) :=
          fun h => blocksDisjoint_not_both (q := anc + s % m / 2 + i) hdisj
            ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        rw [ite_eq_right hno, show anc + s % m / 2 + i = anc + (s % m / 2 + i) by omega]
        exact hanc2 (s % m / 2 + i) (by omega)
      change readBit (classicalRun stage2.flatten x₂) p = _
      rw [classicalRun_parLayers hstageDisj,
        readBit_classicalRun_ctrlRevCore (by omega) hsub2 (readBit x c) _ hanc2b]
      by_cases hp : inBlock off m p
      · rw [ite_eq_left hp]
        by_cases hlt : p - off < s % m
        · have h2 : ¬ inBlock (off + s % m) (m - s % m) p := by omega
          have h1 : inBlock off (s % m) p := ⟨by omega, by omega⟩
          rw [ite_eq_right h2, readBit_classicalRun_ctrlRevCore (by omega) hsub1 (readBit x c) x₂
            hanc2a, ite_eq_left h1]
          cases hcv : readBit x c
          · simp [hx₂, hp, hcv]
          · simp only [↓reduceIte]
            have h3 : inBlock off m (off + (s % m - 1 - (p - off))) := ⟨by omega, by omega⟩
            rw [hx₂, ite_eq_left h3, hcv, ite_eq_left rfl]
            congr 1
            have hmod : (p - off + m - s % m) % m = m - s % m + (p - off) := by
              have hrew : p - off + m - s % m = m - s % m + (p - off) := by omega
              rw [hrew, Nat.mod_eq_of_lt (by omega)]
            rw [hmod]; omega
        · have h2 : inBlock (off + s % m) (m - s % m) p := ⟨by omega, by omega⟩
          rw [ite_eq_left h2]
          cases hcv : readBit x c
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [readBit_classicalRun_ctrlRevCore (by omega) hsub1 false x₂ (hcv ▸ hanc2a)]
            have h1 : ¬ inBlock off (s % m) p := by omega
            rw [ite_eq_right h1, hx₂, ite_eq_left hp, hcv, ite_eq_right (by decide)]
          · simp only [↓reduceIte]
            rw [readBit_classicalRun_ctrlRevCore (by omega) hsub1 true x₂ (hcv ▸ hanc2a)]
            have h1 : ¬ inBlock off (s % m)
                (off + s % m + (m - s % m - 1 - (p - (off + s % m)))) := by omega
            rw [ite_eq_right h1, hx₂]
            have h3 : inBlock off m
                (off + s % m + (m - s % m - 1 - (p - (off + s % m)))) := ⟨by omega, by omega⟩
            rw [ite_eq_left h3, hcv, ite_eq_left rfl]
            congr 1
            have hmod : (p - off + m - s % m) % m = p - off - s % m := by
              have hrew : p - off + m - s % m = (p - off - s % m) + m := by omega
              rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod]; omega
      · rw [ite_eq_right hp]
        have h1 : ¬ inBlock off (s % m) p := by omega
        have h2 : ¬ inBlock (off + s % m) (m - s % m) p := by omega
        rw [ite_eq_right h2, readBit_classicalRun_ctrlRevCore (by omega) hsub1 (readBit x c) x₂
          hanc2a, ite_eq_right h1, hx₂, ite_eq_right hp]
    have hfanNotOff : ∀ g ∈ (layeredRev fan).flatten, ∀ p ∈ gateQubits g, ¬ inBlock off m p := by
      intro g hg p hp hpoff
      rw [flatten_layeredRev, List.mem_reverse] at hg
      have hmem := (fanoutCircuit_qubits_subset c (List.range' anc (m / 2)) g hg).1 p hp
      rcases List.mem_cons.mp hmem with rfl | hma
      · exact hcOff hpoff
      · exact blocksDisjoint_not_both hdisj hpoff (mem_range'_iff_inBlock.mp hma)
    simp only [List.flatten_append, classicalRun_append]
    change readBit (classicalRun (layeredRev fan).flatten x₃) q = _
    by_cases hq : inBlock off m q
    · rw [ite_eq_left hq, readBit_classicalRun_of_forall_ne (fun g hg heq =>
        hfanNotOff g hg q (by rw [← heq]; exact List.mem_cons_self ..) hq), hx₃, ite_eq_left hq]
    · rw [ite_eq_right hq]
      have hcongr := readBit_classicalRun_congr_on (fun p => ¬ inBlock off m p) hfanNotOff
        (x := x₃) (y := x₁) (fun p hp => by rw [hx₃, ite_eq_right hp]) q hq
      rw [hcongr, classicalRun_rev_flatten hfanCls x]

/-- Every gate in `ctrlRotCircuit c off m s anc` acts only on `c`, `[off, off + m)`, or
`[anc, anc + m / 2)`. -/
theorem ctrlRotCircuit_qubits_subset (c off m s anc : ℕ) :
    ∀ g ∈ (ctrlRotCircuit c off m s anc).flatten, ∀ q ∈ gateQubits g,
      q = c ∨ inBlock off m q ∨ inBlock anc (m / 2) q := by
  intro g hg q hq
  unfold ctrlRotCircuit at hg
  split_ifs at hg with hm
  · simp at hg
  · have hs : s % m < m := Nat.mod_lt s (Nat.pos_of_ne_zero hm)
    simp only [List.flatten_append, List.mem_append] at hg
    rcases hg with ((hg | hg) | hg) | hg
    · have hmem := (fanoutCircuit_qubits_subset c (List.range' anc (m / 2)) g hg).1 q hq
      rcases List.mem_cons.mp hmem with rfl | hm'
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (mem_range'_iff_inBlock.mp hm'))
    · exact Or.inr ((ctrlRevCore_qubits_subset off m anc g hg).1 q hq)
    · rcases (mem_parLayers_flatten_iff _ _ _).mp hg with h1 | h2
      · rcases (ctrlRevCore_qubits_subset off (s % m) anc g h1).1 q hq with hb | hb
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · rcases (ctrlRevCore_qubits_subset (off + s % m) (m - s % m) (anc + s % m / 2)
          g h2).1 q hq with hb | hb
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · rw [flatten_layeredRev, List.mem_reverse] at hg
      have hmem := (fanoutCircuit_qubits_subset c (List.range' anc (m / 2)) g hg).1 q hq
      rcases List.mem_cons.mp hmem with rfl | hm'
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (mem_range'_iff_inBlock.mp hm'))

end ReversalAndRotation

end Papers.arxiv_2308_11758

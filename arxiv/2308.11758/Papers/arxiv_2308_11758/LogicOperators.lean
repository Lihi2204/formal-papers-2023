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

public import Papers.arxiv_2308_11758.ShiftOperators
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Range

/-!
# Match, Extension, Controlled Conjunction, Copy, and Disjunction Operators (§4.2, §4.4–§4.6)

This module constructs the remaining five quantum operators of Section 4 of Cantone, Faro,
Pavone, and Viola, *Quantum Circuits for Fixed Substring Matching Problems* (`arXiv:2308.11758`),
as explicit layered classical reversible circuits over `{NOT, CNOT, Toffoli}`
(`Cslib.Quantum.GateCode`) with proved wire-disjointness, exact basis-state semantics, clean
ancilla uncomputation, and concrete parallel circuit depth bounds.

## Main definitions

* `Papers.arxiv_2308_11758.matchCircuit`, `matchGeneralCircuit`: binary (`depth = 4`) and
  `w`-bit general-alphabet (`depth ≤ 2 * Nat.clog 2 w + 9`) match operators `M` (§4.2, Obs. 1/3).
* `Papers.arxiv_2308_11758.extCircuit`: extension operator `EXT_i` of exact depth `2` (§4.2).
* `Papers.arxiv_2308_11758.ctrlAndCircuit`: controlled bitwise conjunction `∧` of depth
  `≤ 2 * Nat.clog 2 (m + 1) + 3` (§4.4).
* `Papers.arxiv_2308_11758.crcCircuit`: copy operator with reversal control `C` of depth
  `≤ 2 * Nat.clog 2 (m + 1) + 3` (§4.5).
* `Papers.arxiv_2308_11758.disjCircuit`: register disjunction `∨` of depth
  `≤ 2 * Nat.clog 2 m + 3` (§4.6).

## Main results

* `Papers.arxiv_2308_11758.readBit_classicalRun_matchCircuit`,
  `readBit_classicalRun_matchGeneralCircuit`, `readBit_classicalRun_extCircuit`,
  `readBit_classicalRun_ctrlAndCircuit`, `readBit_classicalRun_crcCircuit`,
  `readBit_classicalRun_disjCircuit`.
* `Papers.arxiv_2308_11758.ext_even_odd_layer_conflict`: counterexample witness showing that
  partitioning `EXT_i` by `j % 2` (`main.tex:575`) has a wire conflict at `i = 2`, whereas
  `(j / 2^(i - 1)) % 2` is conflict-free in exact depth `2`.
-/

public section

namespace Papers.arxiv_2308_11758

open Cslib.Quantum Cslib.Quantum.GateCode

section MatchAndExtension

/-! ### §4.2 Match Operator `M` and Extension Operator `EXT_i` -/

/-- **Binary match operator `M` (§4.2, Fig. 4 left)**:
`(X ⊗ X ⊗ I) CCX (X ⊗ X ⊗ I) CCX` in parallel across all `j < n`, computing
`out[j] ⊕ (x[j] == y[j])` in exact depth `4` with zero ancillas. -/
def matchCircuit (xOff yOff outOff n : ℕ) : LayeredCircuit :=
  [ (List.range n).map fun j => (false, outOff + j, [xOff + j, yOff + j]),
    (List.range n).map (fun j => (false, xOff + j, [])) ++
      (List.range n).map (fun j => (false, yOff + j, [])),
    (List.range n).map fun j => (false, outOff + j, [xOff + j, yOff + j]),
    (List.range n).map (fun j => (false, xOff + j, [])) ++
      (List.range n).map (fun j => (false, yOff + j, [])) ]

@[simp] theorem matchCircuit_depth (xOff yOff outOff n : ℕ) :
    layeredDepth (matchCircuit xOff yOff outOff n) = 4 := by
  simp [matchCircuit]

/-- Helper: a single parallel Toffoli layer `(o1 + i, o2 + i → o3 + i)` on three disjoint blocks
of length `m`. -/
private theorem toffoliBlockLayer_isClassicalLayer {N o1 o2 o3 m : ℕ}
    (h1N : o1 + m ≤ N) (h2N : o2 + m ≤ N) (h3N : o3 + m ≤ N)
    (h12 : BlocksDisjoint o1 m o2 m) (h13 : BlocksDisjoint o1 m o3 m)
    (h23 : BlocksDisjoint o2 m o3 m) :
    IsClassicalLayer N ((List.range m).map fun i => (false, o3 + i, [o1 + i, o2 + i])) := by
  refine ⟨fun g hg => ?_, pairwise_map_gatesDisjoint List.nodup_range fun i hi j hj hne => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hi
    have hne1 : o3 + i ≠ o1 + i := by rcases h13 with h | h <;> omega
    have hne2 : o3 + i ≠ o2 + i := by rcases h23 with h | h <;> omega
    have hne3 : o1 + i ≠ o2 + i := by rcases h12 with h | h <;> omega
    exact ⟨rfl, by
      simp [WellFormed, show o1 + i < N by omega, show o2 + i < N by omega,
        show o3 + i < N by omega]
      omega⟩
  · intro q hq₁ hq₂
    have hi' := List.mem_range.mp hi; have hj' := List.mem_range.mp hj
    simp only [gateQubits_mk, List.mem_cons, List.not_mem_nil, or_false] at hq₁ hq₂
    rcases hq₁ with rfl | rfl | rfl <;> rcases hq₂ with h | h | h
    · omega
    · rcases h13 with hd | hd <;> omega
    · rcases h23 with hd | hd <;> omega
    · rcases h13 with hd | hd <;> omega
    · omega
    · rcases h12 with hd | hd <;> omega
    · rcases h23 with hd | hd <;> omega
    · rcases h12 with hd | hd <;> omega
    · omega

private theorem readBit_classicalRun_toffoliBlockLayer {N o1 o2 o3 m : ℕ}
    (h1N : o1 + m ≤ N) (h2N : o2 + m ≤ N) (h3N : o3 + m ≤ N)
    (h12 : BlocksDisjoint o1 m o2 m) (h13 : BlocksDisjoint o1 m o3 m)
    (h23 : BlocksDisjoint o2 m o3 m) (u : Fin N → Bool) (p : ℕ) :
    readBit (classicalRun ((List.range m).map fun i => (false, o3 + i, [o1 + i, o2 + i])) u) p =
      if inBlock o3 m p then
        (readBit u p ^^ (readBit u (o1 + (p - o3)) && readBit u (o2 + (p - o3))))
      else readBit u p := by
  have hL := toffoliBlockLayer_isClassicalLayer h1N h2N h3N h12 h13 h23
  by_cases hp : inBlock o3 m p
  · rw [ite_eq_left hp]
    have hg : (false, p, [o1 + (p - o3), o2 + (p - o3)]) ∈
        ((List.range m).map fun i => (false, o3 + i, [o1 + i, o2 + i])) :=
      List.mem_map.mpr ⟨p - o3, List.mem_range.mpr (by omega), by
        simp [show o3 + (p - o3) = p by omega]⟩
    simpa using readBit_classicalRun_layer_of_mem hL u hg
  · rw [ite_eq_right hp]
    refine readBit_classicalRun_of_forall_ne (fun g hg heq => ?_) u
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hi
    dsimp only [target_mk] at heq
    exact hp ⟨by omega, by omega⟩

/-- `matchCircuit` is a valid classical layered circuit on `N` qubits. -/
theorem matchCircuit_isClassicalLayered {N xOff yOff outOff n : ℕ}
    (hxN : xOff + n ≤ N) (hyN : yOff + n ≤ N) (hoN : outOff + n ≤ N)
    (hxy : BlocksDisjoint xOff n yOff n) (hxo : BlocksDisjoint xOff n outOff n)
    (hyo : BlocksDisjoint yOff n outOff n) :
    IsClassicalLayered N (matchCircuit xOff yOff outOff n) := by
  have htof := toffoliBlockLayer_isClassicalLayer hxN hyN hoN hxy hxo hyo
  have hnot : IsClassicalLayer N
      ((List.range n).map (fun j => (false, xOff + j, [])) ++
        (List.range n).map (fun j => (false, yOff + j, []))) := by
    refine ⟨IsClassical.append.mpr ⟨fun g hg => ?_, fun g hg => ?_⟩,
      List.pairwise_append.mpr ⟨?_, ?_, ?_⟩⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      have := List.mem_range.mp hj
      exact ⟨rfl, by simp [WellFormed, show xOff + j < N by omega]⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      have := List.mem_range.mp hj
      exact ⟨rfl, by simp [WellFormed, show yOff + j < N by omega]⟩
    · refine pairwise_map_gatesDisjoint List.nodup_range fun i _ j _ hne q h1 h2 => ?_
      simp only [gateQubits_mk, List.mem_singleton] at h1 h2; omega
    · refine pairwise_map_gatesDisjoint List.nodup_range fun i _ j _ hne q h1 h2 => ?_
      simp only [gateQubits_mk, List.mem_singleton] at h1 h2; omega
    · intro g₁ hg₁ g₂ hg₂ q hq₁ hq₂
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg₁
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg₂
      have hi' := List.mem_range.mp hi; have hj' := List.mem_range.mp hj
      simp only [gateQubits_mk, List.mem_singleton] at hq₁ hq₂
      rcases hxy with hd | hd <;> omega
  exact IsClassicalLayered.cons htof (IsClassicalLayered.cons hnot
    (IsClassicalLayered.cons htof (IsClassicalLayered.cons hnot (IsClassicalLayered.nil N))))

/-- **Semantics of `matchCircuit` (§4.2)**: XORs `decide (x[j] = y[j])` into `out[j]` for every
`j < n`, and restores `x`, `y`, and all other wires identically. -/
theorem readBit_classicalRun_matchCircuit {N xOff yOff outOff n : ℕ}
    (hxN : xOff + n ≤ N) (hyN : yOff + n ≤ N) (hoN : outOff + n ≤ N)
    (hxy : BlocksDisjoint xOff n yOff n) (hxo : BlocksDisjoint xOff n outOff n)
    (hyo : BlocksDisjoint yOff n outOff n) (s : Fin N → Bool) (q : ℕ) :
    readBit (classicalRun (matchCircuit xOff yOff outOff n).flatten s) q =
      if inBlock outOff n q then
        (readBit s q ^^ decide (readBit s (xOff + (q - outOff)) = readBit s (yOff + (q - outOff))))
      else readBit s q := by
  have hcls := matchCircuit_isClassicalLayered hxN hyN hoN hxy hxo hyo
  have hL2 := hcls _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  let Lnot : List GateCode := (List.range n).map (fun j => (false, xOff + j, [])) ++
    (List.range n).map (fun j => (false, yOff + j, []))
  have hrunNot : ∀ (u : Fin N → Bool) (p : ℕ), readBit (classicalRun Lnot u) p =
      if inBlock xOff n p ∨ inBlock yOff n p then !readBit u p else readBit u p := by
    intro u p
    by_cases hpx : inBlock xOff n p
    · rw [ite_eq_left (Or.inl hpx)]
      have hg : ((false, p, []) : GateCode) ∈ Lnot := List.mem_append_left _ (List.mem_map.mpr
        ⟨p - xOff, List.mem_range.mpr (by omega), by simp [show xOff + (p - xOff) = p by omega]⟩)
      simpa using readBit_classicalRun_layer_of_mem hL2 u hg
    · by_cases hpy : inBlock yOff n p
      · rw [ite_eq_left (Or.inr hpy)]
        have hg : ((false, p, []) : GateCode) ∈ Lnot := List.mem_append_right _ (List.mem_map.mpr
          ⟨p - yOff, List.mem_range.mpr (by omega), by simp [show yOff + (p - yOff) = p by omega]⟩)
        simpa using readBit_classicalRun_layer_of_mem hL2 u hg
      · rw [ite_eq_right (not_or.mpr ⟨hpx, hpy⟩)]
        refine readBit_classicalRun_of_forall_ne (fun g hg heq => ?_) u
        rcases List.mem_append.mp hg with h | h <;>
          (obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h; have := List.mem_range.mp hj;
            dsimp only [target_mk] at heq)
        · exact hpx ⟨by omega, by omega⟩
        · exact hpy ⟨by omega, by omega⟩
  let Ltof : List GateCode := (List.range n).map fun j => (false, outOff + j, [xOff + j, yOff + j])
  have hflat : (matchCircuit xOff yOff outOff n).flatten = Ltof ++ Lnot ++ Ltof ++ Lnot := by
    simp [matchCircuit, Ltof, Lnot, List.append_assoc]
  rw [hflat, classicalRun_append (gs := Ltof ++ Lnot ++ Ltof) (hs := Lnot),
    classicalRun_append (gs := Ltof ++ Lnot) (hs := Ltof),
    classicalRun_append (gs := Ltof) (hs := Lnot)]
  let s₁ := classicalRun Ltof s
  have hs₁ : ∀ p, readBit s₁ p =
      if inBlock outOff n p then
        (readBit s p ^^ (readBit s (xOff + (p - outOff)) && readBit s (yOff + (p - outOff))))
      else readBit s p :=
    fun p => readBit_classicalRun_toffoliBlockLayer hxN hyN hoN hxy hxo hyo s p
  let s₂ := classicalRun Lnot s₁
  have hs₂ : ∀ p, readBit s₂ p =
      if inBlock xOff n p ∨ inBlock yOff n p then !readBit s₁ p else readBit s₁ p :=
    fun p => hrunNot s₁ p
  let s₃ := classicalRun Ltof s₂
  have hs₃ : ∀ p, readBit s₃ p =
      if inBlock outOff n p then
        (readBit s₂ p ^^ (readBit s₂ (xOff + (p - outOff)) && readBit s₂ (yOff + (p - outOff))))
      else readBit s₂ p :=
    fun p => readBit_classicalRun_toffoliBlockLayer hxN hyN hoN hxy hxo hyo s₂ p
  change readBit (classicalRun Lnot s₃) q = _
  rw [hrunNot s₃ q]
  by_cases hqo : inBlock outOff n q
  · have hqx : ¬ inBlock xOff n q := fun h => blocksDisjoint_not_both hxo h hqo
    have hqy : ¬ inBlock yOff n q := fun h => blocksDisjoint_not_both hyo h hqo
    have hxi : inBlock xOff n (xOff + (q - outOff)) := ⟨by omega, by omega⟩
    have hyi : inBlock yOff n (yOff + (q - outOff)) := ⟨by omega, by omega⟩
    have hxio : ¬ inBlock outOff n (xOff + (q - outOff)) :=
      fun h => blocksDisjoint_not_both hxo hxi h
    have hyio : ¬ inBlock outOff n (yOff + (q - outOff)) :=
      fun h => blocksDisjoint_not_both hyo hyi h
    rw [ite_eq_right (not_or.mpr ⟨hqx, hqy⟩), ite_eq_left hqo,
      hs₃ q, ite_eq_left hqo,
      hs₂ q, ite_eq_right (not_or.mpr ⟨hqx, hqy⟩),
      hs₂ (xOff + (q - outOff)), ite_eq_left (Or.inl hxi),
      hs₂ (yOff + (q - outOff)), ite_eq_left (Or.inr hyi),
      hs₁ q, ite_eq_left hqo,
      hs₁ (xOff + (q - outOff)), ite_eq_right hxio,
      hs₁ (yOff + (q - outOff)), ite_eq_right hyio]
    cases readBit s q <;> cases readBit s (xOff + (q - outOff)) <;>
      cases readBit s (yOff + (q - outOff)) <;> rfl
  · rw [ite_eq_right hqo]
    by_cases hqxy : inBlock xOff n q ∨ inBlock yOff n q
    · rw [ite_eq_left hqxy, hs₃ q, ite_eq_right hqo, hs₂ q, ite_eq_left hqxy,
        hs₁ q, ite_eq_right hqo, Bool.not_not]
    · rw [ite_eq_right hqxy, hs₃ q, ite_eq_right hqo, hs₂ q, ite_eq_right hqxy,
        hs₁ q, ite_eq_right hqo]

/-- **General `w`-bit alphabet match operator `M_w` (Observations 1 & 3)**:
for `w`-bit characters (`w ≥ 1`), compares `n` pairs of `w`-bit characters in parallel using
`matchCircuit` on `n * w` bits, `n` parallel `w`-control `mcnotCircuit`s, and clean uncomputation,
in depth `≤ 2 * Nat.clog 2 w + 9`. -/
def matchGeneralCircuit (xOff yOff outOff eqAncOff treeAncOff n w : ℕ) : LayeredCircuit :=
  let mc := matchCircuit xOff yOff eqAncOff (n * w)
  let andAll := parMany ((List.range n).map fun j =>
    mcnotCircuit (List.range' (eqAncOff + j * w) w) (outOff + j)
      (List.range' (treeAncOff + j * w) w))
  mc ++ andAll ++ layeredRev mc

/-- Depth bound for `matchGeneralCircuit`: `≤ 2 * Nat.clog 2 w + 9` (`O(log w)`). -/
theorem matchGeneralCircuit_depth_le (xOff yOff outOff eqAncOff treeAncOff n w : ℕ) :
    layeredDepth (matchGeneralCircuit xOff yOff outOff eqAncOff treeAncOff n w) ≤
      2 * Nat.clog 2 w + 9 := by
  simp only [matchGeneralCircuit, layeredDepth_append, layeredDepth_rev, matchCircuit_depth]
  have h := layeredDepth_parMany_le
    ((List.range n).map fun j =>
      mcnotCircuit (List.range' (eqAncOff + j * w) w) (outOff + j)
        (List.range' (treeAncOff + j * w) w))
    (2 * Nat.clog 2 w + 1) fun C hC => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC
      simpa [List.length_range'] using
        mcnotCircuit_depth_le (List.range' (eqAncOff + j * w) w) (outOff + j)
          (List.range' (treeAncOff + j * w) w)
  omega

/-- `matchGeneralCircuit` is a valid classical layered circuit on `N` qubits. -/
theorem matchGeneralCircuit_isClassicalLayered
    {N xOff yOff outOff eqAncOff treeAncOff n w : ℕ}
    (hxN : xOff + n * w ≤ N) (hyN : yOff + n * w ≤ N) (hoN : outOff + n ≤ N)
    (heN : eqAncOff + n * w ≤ N) (htN : treeAncOff + n * w ≤ N)
    (hxy : BlocksDisjoint xOff (n * w) yOff (n * w))
    (hxe : BlocksDisjoint xOff (n * w) eqAncOff (n * w))
    (hye : BlocksDisjoint yOff (n * w) eqAncOff (n * w))
    (hoe : BlocksDisjoint outOff n eqAncOff (n * w))
    (hot : BlocksDisjoint outOff n treeAncOff (n * w))
    (het : BlocksDisjoint eqAncOff (n * w) treeAncOff (n * w)) :
    IsClassicalLayered N (matchGeneralCircuit xOff yOff outOff eqAncOff treeAncOff n w) := by
  have hmc := matchCircuit_isClassicalLayered hxN hyN heN hxy hxe hye
  have hblkDisj : ∀ j < n,
      BlocksDisjoint (eqAncOff + j * w) w (treeAncOff + j * w) w := fun j hj => by
    have hmul : (j + 1) * w ≤ n * w := Nat.mul_le_mul_right w (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rcases het with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
  have hnd : ∀ j < n,
      ((outOff + j) :: (List.range' (eqAncOff + j * w) w ++
        List.range' (treeAncOff + j * w) w)).Nodup := by
    intro j hj
    have hmul : (j + 1) * w ≤ n * w := Nat.mul_le_mul_right w (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_append_range' (hblkDisj j hj)⟩
    rcases List.mem_append.mp hm with h1 | h2
    · have hb := mem_range'_iff_inBlock.mp h1; rcases hoe with hd | hd <;> omega
    · have hb := mem_range'_iff_inBlock.mp h2; rcases hot with hd | hd <;> omega
  have hlt : ∀ j < n, ∀ q ∈ (outOff + j) :: (List.range' (eqAncOff + j * w) w ++
      List.range' (treeAncOff + j * w) w), q < N := by
    intro j hj q hq
    have hmul : (j + 1) * w ≤ n * w := Nat.mul_le_mul_right w (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rcases List.mem_cons.mp hq with rfl | hm
    · omega
    · rcases List.mem_append.mp hm with h1 | h2
      · have := mem_range'_iff_inBlock.mp h1; omega
      · have := mem_range'_iff_inBlock.mp h2; omega
  have hand : IsClassicalLayered N
      (parMany ((List.range n).map fun j =>
        mcnotCircuit (List.range' (eqAncOff + j * w) w) (outOff + j)
          (List.range' (treeAncOff + j * w) w))) := by
    refine isClassicalLayered_parMany_range
      (fun j => mcnotCircuit (List.range' (eqAncOff + j * w) w) (outOff + j)
        (List.range' (treeAncOff + j * w) w))
      (fun j q => q = outOff + j ∨ inBlock (eqAncOff + j * w) w q ∨
        inBlock (treeAncOff + j * w) w q) ?_ ?_ ?_
    · intro j hj
      exact mcnotCircuit_isClassicalLayered (by simp) (hnd j hj) (hlt j hj)
    · intro j hj g hg q hq
      have hm := mcnotCircuit_qubits_subset (by simp) (hnd j hj) (hlt j hj) g hg q hq
      rcases List.mem_cons.mp hm with rfl | h1
      · exact Or.inl rfl
      · rcases List.mem_append.mp h1 with h2 | h3
        · exact Or.inr (Or.inl (mem_range'_iff_inBlock.mp h2))
        · exact Or.inr (Or.inr (mem_range'_iff_inBlock.mp h3))
    · intro i hi j hj hne q h1 h2
      have hmulI : (i + 1) * w ≤ n * w := Nat.mul_le_mul_right w (by omega)
      have hmulJ : (j + 1) * w ≤ n * w := Nat.mul_le_mul_right w (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmulI hmulJ
      have hmulSep : ∀ a b, a < b → a * w + w ≤ b * w := fun a b hab => by
        have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hab)
        rwa [Nat.succ_mul] at this
      rcases h1 with rfl | h1 | h1 <;> rcases h2 with h2 | h2 | h2
      · omega
      · rcases hoe with hd | hd <;> omega
      · rcases hot with hd | hd <;> omega
      · rcases hoe with hd | hd <;> omega
      · rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have := hmulSep i j hlt'; omega
        · have := hmulSep j i hgt'; omega
      · rcases het with hd | hd <;> omega
      · rcases hot with hd | hd <;> omega
      · rcases het with hd | hd <;> omega
      · rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have := hmulSep i j hlt'; omega
        · have := hmulSep j i hgt'; omega
  exact (hmc.append hand).append hmc.rev

/-- **Semantics & clean uncomputation of `matchGeneralCircuit` (Observations 1 & 3)**:
XORs `decide (∀ k < w, x[j*w+k] = y[j*w+k])` into `out[j]` for every `j < n`, restoring `x`, `y`,
and all `2 * n * w` ancillas. -/
theorem readBit_classicalRun_matchGeneralCircuit
    {N xOff yOff outOff eqAncOff treeAncOff n w : ℕ}
    (hxN : xOff + n * w ≤ N) (hyN : yOff + n * w ≤ N) (hoN : outOff + n ≤ N)
    (heN : eqAncOff + n * w ≤ N) (htN : treeAncOff + n * w ≤ N)
    (hxy : BlocksDisjoint xOff (n * w) yOff (n * w))
    (hxo : BlocksDisjoint xOff (n * w) outOff n)
    (hyo : BlocksDisjoint yOff (n * w) outOff n)
    (hxe : BlocksDisjoint xOff (n * w) eqAncOff (n * w))
    (hye : BlocksDisjoint yOff (n * w) eqAncOff (n * w))
    (hoe : BlocksDisjoint outOff n eqAncOff (n * w))
    (hot : BlocksDisjoint outOff n treeAncOff (n * w))
    (het : BlocksDisjoint eqAncOff (n * w) treeAncOff (n * w))
    (s : Fin N → Bool)
    (heqZero : ∀ i < n * w, readBit s (eqAncOff + i) = false)
    (htreeZero : ∀ i < n * w, readBit s (treeAncOff + i) = false) (q : ℕ) :
    readBit (classicalRun
      (matchGeneralCircuit xOff yOff outOff eqAncOff treeAncOff n w).flatten s) q =
      if inBlock outOff n q then
        (readBit s q ^^ (List.range w).all fun k =>
          decide (readBit s (xOff + (q - outOff) * w + k) =
            readBit s (yOff + (q - outOff) * w + k)))
      else readBit s q := by
  let mc := matchCircuit xOff yOff eqAncOff (n * w)
  have hmcCls := matchCircuit_isClassicalLayered hxN hyN heN hxy hxe hye
  let C := fun j => mcnotCircuit (List.range' (eqAncOff + j * w) w) (outOff + j)
    (List.range' (treeAncOff + j * w) w)
  let P := fun j p => p = outOff + j ∨ inBlock (eqAncOff + j * w) w p ∨
    inBlock (treeAncOff + j * w) w p
  have hblkDisj : ∀ j < n, BlocksDisjoint (eqAncOff + j * w) w (treeAncOff + j * w) w :=
    fun j hj => by
      have hmul : (j + 1) * w ≤ n * w := Nat.mul_le_mul_right w (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      rcases het with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
  have hnd : ∀ j < n,
      ((outOff + j) :: (List.range' (eqAncOff + j * w) w ++
        List.range' (treeAncOff + j * w) w)).Nodup := by
    intro j hj
    have hmul : (j + 1) * w ≤ n * w := Nat.mul_le_mul_right w (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_append_range' (hblkDisj j hj)⟩
    rcases List.mem_append.mp hm with h1 | h2
    · have hb := mem_range'_iff_inBlock.mp h1; rcases hoe with hd | hd <;> omega
    · have hb := mem_range'_iff_inBlock.mp h2; rcases hot with hd | hd <;> omega
  have hlt : ∀ j < n, ∀ p ∈ (outOff + j) :: (List.range' (eqAncOff + j * w) w ++
      List.range' (treeAncOff + j * w) w), p < N := by
    intro j hj p hp
    have hmul : (j + 1) * w ≤ n * w := Nat.mul_le_mul_right w (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rcases List.mem_cons.mp hp with rfl | hm
    · omega
    · rcases List.mem_append.mp hm with h1 | h2
      · have := mem_range'_iff_inBlock.mp h1; omega
      · have := mem_range'_iff_inBlock.mp h2; omega
  have hP : ∀ j < n, ∀ g ∈ (C j).flatten, ∀ p ∈ gateQubits g, P j p := by
    intro j hj g hg p hp
    have hm := mcnotCircuit_qubits_subset (by simp) (hnd j hj) (hlt j hj) g hg p hp
    rcases List.mem_cons.mp hm with rfl | h1
    · exact Or.inl rfl
    · rcases List.mem_append.mp h1 with h2 | h3
      · exact Or.inr (Or.inl (mem_range'_iff_inBlock.mp h2))
      · exact Or.inr (Or.inr (mem_range'_iff_inBlock.mp h3))
  have hPdisj : ∀ i < n, ∀ j < n, i ≠ j → ∀ p, P i p → ¬ P j p := by
    intro i hi j hj hne p h1 h2
    have hmulI : (i + 1) * w ≤ n * w := Nat.mul_le_mul_right w (by omega)
    have hmulJ : (j + 1) * w ≤ n * w := Nat.mul_le_mul_right w (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmulI hmulJ
    have hmulSep : ∀ a b, a < b → a * w + w ≤ b * w := fun a b hab => by
      have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hab)
      rwa [Nat.succ_mul] at this
    rcases h1 with rfl | h1 | h1 <;> rcases h2 with h2 | h2 | h2
    · omega
    · rcases hoe with hd | hd <;> omega
    · rcases hot with hd | hd <;> omega
    · rcases hoe with hd | hd <;> omega
    · rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · have := hmulSep i j hlt'; omega
      · have := hmulSep j i hgt'; omega
    · rcases het with hd | hd <;> omega
    · rcases hot with hd | hd <;> omega
    · rcases het with hd | hd <;> omega
    · rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · have := hmulSep i j hlt'; omega
      · have := hmulSep j i hgt'; omega
  let s₁ := classicalRun mc.flatten s
  have hs₁ : ∀ p, readBit s₁ p =
      if inBlock eqAncOff (n * w) p then
        decide (readBit s (xOff + (p - eqAncOff)) = readBit s (yOff + (p - eqAncOff)))
      else readBit s p := by
    intro p
    rw [readBit_classicalRun_matchCircuit hxN hyN heN hxy hxe hye s p]
    by_cases hp : inBlock eqAncOff (n * w) p
    · rw [ite_eq_left hp, ite_eq_left hp]
      have hz := heqZero (p - eqAncOff) (by omega)
      rw [show eqAncOff + (p - eqAncOff) = p by omega] at hz
      rw [hz, Bool.false_xor]
    · rw [ite_eq_right hp, ite_eq_right hp]
  let s₂ := classicalRun (parMany ((List.range n).map C)).flatten s₁
  have hs₂ : ∀ p, readBit s₂ p =
      if inBlock outOff n p then
        (readBit s p ^^ (List.range w).all fun k =>
          decide (readBit s (xOff + (p - outOff) * w + k) =
            readBit s (yOff + (p - outOff) * w + k)))
      else readBit s₁ p := by
    intro p
    change readBit (classicalRun (parMany ((List.range n).map C)).flatten s₁) p = _
    rw [classicalRun_parMany_range C P hP hPdisj s₁]
    obtain ⟨h1, h2⟩ := parMany_range_foldl C P hP hPdisj s₁
    have htz : ∀ j < n, ∀ r ∈ List.range' (treeAncOff + j * w) w, readBit s₁ r = false := by
      intro j hj r hr
      have hmul : (j + 1) * w ≤ n * w := Nat.mul_le_mul_right w (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have hrb := mem_range'_iff_inBlock.mp hr
      have hne : ¬ inBlock eqAncOff (n * w) r := by rcases het with hd | hd <;> omega
      rw [hs₁, ite_eq_right hne]
      have hz := htreeZero (r - treeAncOff) (by omega)
      rwa [show treeAncOff + (r - treeAncOff) = r by omega] at hz
    by_cases hp : inBlock outOff n p
    · rw [ite_eq_left hp]
      let j := p - outOff
      have hjn : j < n := by omega
      rw [h1 j hjn p (Or.inl (by omega)),
        readBit_classicalRun_mcnotCircuit (by simp) (hnd j hjn) (hlt j hjn) s₁ (htz j hjn) p,
        ite_eq_left (by omega)]
      have hne : ¬ inBlock eqAncOff (n * w) p := fun h => blocksDisjoint_not_both hoe hp h
      rw [show outOff + j = p by omega, hs₁ p, ite_eq_right hne]
      congr 1
      have hmul : (j + 1) * w ≤ n * w := Nat.mul_le_mul_right w (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      constructor
      · intro hall k hk
        have hk' := List.mem_range.mp hk
        have hmem : eqAncOff + j * w + k ∈ List.range' (eqAncOff + j * w) w :=
          mem_range'_iff_inBlock.mpr ⟨by omega, by omega⟩
        have hr := hall _ hmem
        rw [hs₁, ite_eq_left ⟨by omega, by omega⟩] at hr
        have hsub : eqAncOff + j * w + k - eqAncOff = j * w + k := by omega
        simpa [hsub, Nat.add_assoc] using hr
      · intro hall r hr
        have hrb := mem_range'_iff_inBlock.mp hr
        rw [hs₁, ite_eq_left ⟨by omega, by omega⟩]
        have hr' := hall (r - (eqAncOff + j * w)) (List.mem_range.mpr (by omega))
        have hsub : r - eqAncOff = j * w + (r - (eqAncOff + j * w)) := by omega
        simpa [hsub, Nat.add_assoc] using hr'
    · rw [ite_eq_right hp]
      by_cases hex : ∃ j < n, P j p
      · obtain ⟨j, hjn, hPj⟩ := hex
        rw [h1 j hjn p hPj,
          readBit_classicalRun_mcnotCircuit (by simp) (hnd j hjn) (hlt j hjn) s₁ (htz j hjn) p]
        have hne : p ≠ outOff + j := fun h => hp (h ▸ ⟨by omega, by omega⟩)
        rw [ite_eq_right hne]
      · push Not at hex
        exact h2 p hex
  have hmcNotOut : ∀ g ∈ (layeredRev mc).flatten, ∀ p ∈ gateQubits g, ¬ inBlock outOff n p := by
    intro g hg p hp hpo
    rw [flatten_layeredRev, List.mem_reverse] at hg
    simp only [mc, matchCircuit, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_append] at hg
    rcases hg with hg | (hg | hg) | hg | (hg | hg)
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      have := List.mem_range.mp hj
      simp only [gateQubits_mk, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · rcases hoe with hd | hd <;> omega
      · rcases hxo with hd | hd <;> omega
      · rcases hyo with hd | hd <;> omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      have := List.mem_range.mp hj
      simp only [gateQubits_mk, List.mem_singleton] at hp
      rcases hxo with hd | hd <;> omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      have := List.mem_range.mp hj
      simp only [gateQubits_mk, List.mem_singleton] at hp
      rcases hyo with hd | hd <;> omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      have := List.mem_range.mp hj
      simp only [gateQubits_mk, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · rcases hoe with hd | hd <;> omega
      · rcases hxo with hd | hd <;> omega
      · rcases hyo with hd | hd <;> omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      have := List.mem_range.mp hj
      simp only [gateQubits_mk, List.mem_singleton] at hp
      rcases hxo with hd | hd <;> omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      have := List.mem_range.mp hj
      simp only [gateQubits_mk, List.mem_singleton] at hp
      rcases hyo with hd | hd <;> omega
  simp only [matchGeneralCircuit, List.flatten_append, classicalRun_append]
  change readBit (classicalRun (layeredRev mc).flatten s₂) q = _
  by_cases hq : inBlock outOff n q
  · rw [ite_eq_left hq, readBit_classicalRun_of_forall_ne (fun g hg heq =>
      hmcNotOut g hg q (by rw [← heq]; exact List.mem_cons_self ..) hq), hs₂, ite_eq_left hq]
  · rw [ite_eq_right hq]
    have hcongr := readBit_classicalRun_congr_on (fun p => ¬ inBlock outOff n p) hmcNotOut
      (x := s₂) (y := s₁) (fun p hp => by rw [hs₂, ite_eq_right hp]) q hq
    rw [hcongr, classicalRun_rev_flatten hmcCls s]

/-- **Extension operator `EXT_i` (§4.2, Fig. 4 right)**: computes `out[j] ⊕ (in[j] ∧ in[j + step])`
for all `j` with `j + step < n` (where `step = 2^(i - 1) ≥ 1`) in exact depth `2`, partitioning
positions by `(j / step) % 2`. -/
def extCircuit (inOff outOff n step : ℕ) : LayeredCircuit :=
  [ ((List.range n).filter fun j => decide (j + step < n ∧ (j / step) % 2 = 0)).map
      fun j => (false, outOff + j, [inOff + j, inOff + j + step]),
    ((List.range n).filter fun j => decide (j + step < n ∧ (j / step) % 2 = 1)).map
      fun j => (false, outOff + j, [inOff + j, inOff + j + step]) ]

@[simp] theorem extCircuit_depth (inOff outOff n step : ℕ) :
    layeredDepth (extCircuit inOff outOff n step) = 2 := by
  simp [extCircuit]

/-- `extCircuit` is a valid classical layered circuit of depth `2` for every `step ≥ 1`. -/
theorem extCircuit_isClassicalLayered {N inOff outOff n step : ℕ} (hstep : 0 < step)
    (hiN : inOff + n ≤ N) (hoN : outOff + n ≤ N) (hio : BlocksDisjoint inOff n outOff n) :
    IsClassicalLayered N (extCircuit inOff outOff n step) := by
  have hlayer : ∀ b : ℕ, IsClassicalLayer N
      (((List.range n).filter fun j => decide (j + step < n ∧ (j / step) % 2 = b)).map
        fun j => (false, outOff + j, [inOff + j, inOff + j + step])) := by
    intro b
    refine ⟨fun g hg => ?_,
      pairwise_map_gatesDisjoint (List.Nodup.filter _ List.nodup_range) fun i hi j hj hne => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      obtain ⟨hjn, hcond⟩ := List.mem_filter.mp hj
      have hjn' := List.mem_range.mp hjn
      have ⟨hjs, _⟩ := of_decide_eq_true hcond
      have h1 : outOff + j ≠ inOff + j := by rcases hio with hd | hd <;> omega
      have h2 : outOff + j ≠ inOff + j + step := by rcases hio with hd | hd <;> omega
      exact ⟨rfl, by
        simp [WellFormed, h2, show outOff + j < N by omega,
          show inOff + j < N by omega, show inOff + j + step < N by omega]
        omega⟩
    · obtain ⟨hiR, hiC⟩ := List.mem_filter.mp hi
      obtain ⟨hjR, hjC⟩ := List.mem_filter.mp hj
      have hi' := List.mem_range.mp hiR; have hj' := List.mem_range.mp hjR
      have ⟨his, hib⟩ := of_decide_eq_true hiC
      have ⟨hjs, hjb⟩ := of_decide_eq_true hjC
      intro q hq₁ hq₂
      simp only [gateQubits_mk, List.mem_cons, List.not_mem_nil, or_false] at hq₁ hq₂
      have hne_step : i + step ≠ j ∧ j + step ≠ i := by
        constructor <;> intro heq
        · have hdiv : j / step = i / step + 1 := by
            rw [← heq, Nat.add_div_right _ hstep]
          omega
        · have hdiv : i / step = j / step + 1 := by
            rw [← heq, Nat.add_div_right _ hstep]
          omega
      rcases hq₁ with rfl | rfl | rfl <;> rcases hq₂ with h | h | h
      · omega
      · rcases hio with hd | hd <;> omega
      · rcases hio with hd | hd <;> omega
      · rcases hio with hd | hd <;> omega
      · omega
      · omega
      · rcases hio with hd | hd <;> omega
      · omega
      · omega
  exact IsClassicalLayered.cons (hlayer 0)
    (IsClassicalLayered.cons (hlayer 1) (IsClassicalLayered.nil N))

/-- **Semantics of `extCircuit` (§4.2)**: XORs `in[j] && in[j + step]` into `out[j]` for every
`j` with `j + step < n`, leaving `in`, all positions with `j + step ≥ n`, and all other wires
unchanged. -/
theorem readBit_classicalRun_extCircuit {N inOff outOff n step : ℕ} (hstep : 0 < step)
    (hiN : inOff + n ≤ N) (hoN : outOff + n ≤ N) (hio : BlocksDisjoint inOff n outOff n)
    (s : Fin N → Bool) (q : ℕ) :
    readBit (classicalRun (extCircuit inOff outOff n step).flatten s) q =
      if inBlock outOff n q then
        if q - outOff + step < n then
          (readBit s q ^^ (readBit s (inOff + (q - outOff)) &&
            readBit s (inOff + (q - outOff) + step)))
        else readBit s q
      else readBit s q := by
  have hcls := extCircuit_isClassicalLayered hstep hiN hoN hio
  have hL0 := hcls _ (List.mem_cons_self ..)
  have hL1 := hcls _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  let L := fun b : ℕ =>
    ((List.range n).filter fun j => decide (j + step < n ∧ (j / step) % 2 = b)).map
      fun j => (false, outOff + j, [inOff + j, inOff + j + step])
  have hrunL : ∀ (b : ℕ) (hLb : IsClassicalLayer N (L b)) (u : Fin N → Bool) (p : ℕ),
      readBit (classicalRun (L b) u) p =
        if inBlock outOff n p ∧ p - outOff + step < n ∧ ((p - outOff) / step) % 2 = b then
          (readBit u p ^^ (readBit u (inOff + (p - outOff)) &&
            readBit u (inOff + (p - outOff) + step)))
        else readBit u p := by
    intro b hLb u p
    by_cases hp : inBlock outOff n p ∧ p - outOff + step < n ∧ ((p - outOff) / step) % 2 = b
    · rw [ite_eq_left hp]
      have hg : (false, p, [inOff + (p - outOff), inOff + (p - outOff) + step]) ∈ L b :=
        List.mem_map.mpr ⟨p - outOff,
          List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨hp.2.1, hp.2.2⟩⟩,
          by simp [show outOff + (p - outOff) = p by omega]⟩
      simpa using readBit_classicalRun_layer_of_mem hLb u hg
    · rw [ite_eq_right hp]
      refine readBit_classicalRun_of_forall_ne (fun g hg heq => ?_) u
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      obtain ⟨hjR, hjC⟩ := List.mem_filter.mp hj
      have hj' := List.mem_range.mp hjR
      have ⟨hjs, hjb⟩ := of_decide_eq_true hjC
      dsimp only [target_mk] at heq
      exact hp ⟨⟨by omega, by omega⟩, by omega, by
        have : p - outOff = j := by omega
        rwa [this]⟩
  simp only [extCircuit, List.flatten_cons, List.flatten_nil, List.append_nil,
    classicalRun_append]
  rw [hrunL 1 hL1, hrunL 0 hL0]
  by_cases hqo : inBlock outOff n q
  · rw [ite_eq_left hqo]
    by_cases hqs : q - outOff + step < n
    · rw [ite_eq_left hqs]
      have hni1 : ¬ inBlock outOff n (inOff + (q - outOff)) :=
        fun h => blocksDisjoint_not_both hio ⟨by omega, by omega⟩ h
      have hni2 : ¬ inBlock outOff n (inOff + (q - outOff) + step) :=
        fun h => blocksDisjoint_not_both hio ⟨by omega, by omega⟩ h
      rcases Nat.mod_two_eq_zero_or_one ((q - outOff) / step) with h0 | h1
      · rw [ite_eq_right (by omega), ite_eq_left ⟨hqo, hqs, h0⟩]
      · rw [ite_eq_left ⟨hqo, hqs, h1⟩, ite_eq_right (by omega),
          hrunL 0 hL0, ite_eq_right (fun h => hni1 h.1),
          hrunL 0 hL0, ite_eq_right (fun h => hni2 h.1)]
    · rw [ite_eq_right hqs, ite_eq_right (fun h => hqs h.2.1),
        ite_eq_right (fun h => hqs h.2.1)]
  · rw [ite_eq_right hqo, ite_eq_right (fun h => hqo h.1),
      ite_eq_right (fun h => hqo h.1)]

/-- **Formalization note counterexample (`main.tex:575`)**: for `i = 2` (`step = 2`) and `n = 5`,
even positions `j = 0` and `j = 2` both satisfy `j + step < n` and `j % 2 = 0`, yet their Toffoli
gates share control qubit `inOff + 2` and therefore cannot run in the same parallel layer.
Partitioning by `(j / 2^(i - 1)) % 2` (`extCircuit`) resolves all conflicts in exact depth `2`. -/
theorem ext_even_odd_layer_conflict (inOff outOff : ℕ) :
    ¬ GatesDisjoint (false, outOff + 0, [inOff + 0, inOff + 0 + 2])
        (false, outOff + 2, [inOff + 2, inOff + 2 + 2]) := by
  intro h
  exact h (inOff + 2) (by simp [gateQubits_mk]) (by simp [gateQubits_mk])

/-- Every gate in `extCircuit inOff outOff n step` acts only inside `[inOff, inOff + n)` and
`[outOff, outOff + n)`. -/
theorem extCircuit_qubits_subset (inOff outOff n step : ℕ) :
    ∀ g ∈ (extCircuit inOff outOff n step).flatten, ∀ q ∈ gateQubits g,
      inBlock inOff n q ∨ inBlock outOff n q := by
  intro g hg q hq
  simp only [extCircuit, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.mem_append] at hg
  rcases hg with hg | hg <;>
    (obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
     obtain ⟨hjR, hjC⟩ := List.mem_filter.mp hj
     have hj' := List.mem_range.mp hjR
     have ⟨hjs, _⟩ := of_decide_eq_true hjC
     simp only [gateQubits_mk, List.mem_cons, List.not_mem_nil, or_false] at hq
     rcases hq with rfl | rfl | rfl <;> [exact Or.inr ⟨by omega, by omega⟩;
       exact Or.inl ⟨by omega, by omega⟩; exact Or.inl ⟨by omega, by omega⟩])

end MatchAndExtension

section ConjunctionCopyDisjunction

/-! ### §4.4 Controlled Conjunction (`∧`), §4.5 Copy (`C`), §4.6 Disjunction (`∨`) -/

/-- **Controlled bitwise conjunction operator `∧` (§4.4, Fig. 5 left)**:
when `c = 1`, XORs `a[i] && b[i]` into `q[i]` for `i < m` using `m` fanout ancillas at
`[cAncOff, cAncOff + m)` and `m` work ancillas at `[wAncOff, wAncOff + m)` (all restored to
`false`), in depth `≤ 2 * Nat.clog 2 (m + 1) + 3`. -/
def ctrlAndCircuit (c aOff bOff qOff cAncOff wAncOff m : ℕ) : LayeredCircuit :=
  let fan := fanoutCircuit c (List.range' cAncOff m)
  fan ++
    [ (List.range m).map fun i => (false, wAncOff + i, [aOff + i, bOff + i]),
      (List.range m).map fun i => (false, qOff + i, [cAncOff + i, wAncOff + i]),
      (List.range m).map fun i => (false, wAncOff + i, [aOff + i, bOff + i]) ] ++
    layeredRev fan

/-- Depth bound for `ctrlAndCircuit`: `≤ 2 * Nat.clog 2 (m + 1) + 3` (`O(log m)`, §4.4). -/
theorem ctrlAndCircuit_depth_le (c aOff bOff qOff cAncOff wAncOff m : ℕ) :
    layeredDepth (ctrlAndCircuit c aOff bOff qOff cAncOff wAncOff m) ≤
      2 * Nat.clog 2 (m + 1) + 3 := by
  simp only [ctrlAndCircuit, layeredDepth_append, layeredDepth_rev, layeredDepth_cons,
    layeredDepth_nil]
  have h := fanoutCircuit_depth_le c (List.range' cAncOff m)
  rw [List.length_range'] at h
  omega

/-- `ctrlAndCircuit` is a valid classical layered circuit on `N` qubits. -/
theorem ctrlAndCircuit_isClassicalLayered {N c aOff bOff qOff cAncOff wAncOff m : ℕ}
    (hcN : c < N) (haN : aOff + m ≤ N) (hbN : bOff + m ≤ N) (hqN : qOff + m ≤ N)
    (hcaN : cAncOff + m ≤ N) (hwaN : wAncOff + m ≤ N)
    (hcCa : ¬ inBlock cAncOff m c)
    (hab : BlocksDisjoint aOff m bOff m) (haw : BlocksDisjoint aOff m wAncOff m)
    (hbw : BlocksDisjoint bOff m wAncOff m) (hcaw : BlocksDisjoint cAncOff m wAncOff m)
    (hcaq : BlocksDisjoint cAncOff m qOff m) (hwq : BlocksDisjoint wAncOff m qOff m) :
    IsClassicalLayered N (ctrlAndCircuit c aOff bOff qOff cAncOff wAncOff m) := by
  have hfan : IsClassicalLayered N (fanoutCircuit c (List.range' cAncOff m)) :=
    fanoutCircuit_isClassicalLayered (nodup_cons_range' hcCa) fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hcN
      · have := mem_range'_iff_inBlock.mp hp'; omega
  have h1 := toffoliBlockLayer_isClassicalLayer haN hbN hwaN hab haw hbw
  have h2 := toffoliBlockLayer_isClassicalLayer hcaN hwaN hqN hcaw hcaq hwq
  exact (hfan.append (IsClassicalLayered.cons h1 (IsClassicalLayered.cons h2
    (IsClassicalLayered.cons h1 (IsClassicalLayered.nil N))))).append hfan.rev

/-- **Semantics & clean uncomputation of `ctrlAndCircuit` (§4.4)**:
when `[cAncOff, cAncOff + m)` and `[wAncOff, wAncOff + m)` start at `false`, XORs
`c && a[i] && b[i]` into `q[i]` for `i < m` and restores `c`, `a`, `b`, and all ancillas. -/
theorem readBit_classicalRun_ctrlAndCircuit {N c aOff bOff qOff cAncOff wAncOff m : ℕ}
    (hcN : c < N) (haN : aOff + m ≤ N) (hbN : bOff + m ≤ N) (hqN : qOff + m ≤ N)
    (hcaN : cAncOff + m ≤ N) (hwaN : wAncOff + m ≤ N)
    (hcQ : ¬ inBlock qOff m c) (hcCa : ¬ inBlock cAncOff m c)
    (hab : BlocksDisjoint aOff m bOff m) (haw : BlocksDisjoint aOff m wAncOff m)
    (hbw : BlocksDisjoint bOff m wAncOff m) (hcaw : BlocksDisjoint cAncOff m wAncOff m)
    (hcaq : BlocksDisjoint cAncOff m qOff m) (hwq : BlocksDisjoint wAncOff m qOff m)
    (haCa : BlocksDisjoint aOff m cAncOff m) (hbCa : BlocksDisjoint bOff m cAncOff m)
    (haq : BlocksDisjoint aOff m qOff m) (hbq : BlocksDisjoint bOff m qOff m)
    (s : Fin N → Bool)
    (hcAncZ : ∀ i < m, readBit s (cAncOff + i) = false)
    (hwAncZ : ∀ i < m, readBit s (wAncOff + i) = false) (p : ℕ) :
    readBit (classicalRun (ctrlAndCircuit c aOff bOff qOff cAncOff wAncOff m).flatten s) p =
      if inBlock qOff m p then
        (readBit s p ^^ (readBit s c && readBit s (aOff + (p - qOff)) &&
          readBit s (bOff + (p - qOff))))
      else readBit s p := by
  let fan := fanoutCircuit c (List.range' cAncOff m)
  have hfanNd := nodup_cons_range' hcCa
  have hfanLt : ∀ r ∈ c :: List.range' cAncOff m, r < N := fun r hr => by
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hcN
    · have := mem_range'_iff_inBlock.mp hr'; omega
  have hfanCls := fanoutCircuit_isClassicalLayered hfanNd hfanLt
  let s₁ := classicalRun fan.flatten s
  have hs₁ : ∀ r, readBit s₁ r = if inBlock cAncOff m r then readBit s c else readBit s r := by
    intro r
    rw [readBit_classicalRun_fanoutCircuit hfanNd hfanLt s (fun t ht => by
      have htb := mem_range'_iff_inBlock.mp ht
      have := hcAncZ (t - cAncOff) (by omega)
      rwa [show cAncOff + (t - cAncOff) = t by omega] at this) r]
    simp
  let mid :=
    [ (List.range m).map fun i => (false, wAncOff + i, [aOff + i, bOff + i]),
      (List.range m).map fun i => (false, qOff + i, [cAncOff + i, wAncOff + i]),
      (List.range m).map fun i => (false, wAncOff + i, [aOff + i, bOff + i]) ]
  let s₂ := classicalRun mid.flatten s₁
  have hs₂ : ∀ r, readBit s₂ r =
      if inBlock qOff m r then
        (readBit s r ^^ (readBit s c && readBit s (aOff + (r - qOff)) &&
          readBit s (bOff + (r - qOff))))
      else readBit s₁ r := by
    intro r
    simp only [s₂, mid, List.flatten_cons, List.flatten_nil, List.append_nil, classicalRun_append]
    rw [readBit_classicalRun_toffoliBlockLayer haN hbN hwaN hab haw hbw,
      readBit_classicalRun_toffoliBlockLayer hcaN hwaN hqN hcaw hcaq hwq,
      readBit_classicalRun_toffoliBlockLayer haN hbN hwaN hab haw hbw]
    by_cases hrq : inBlock qOff m r
    · have hrw : ¬ inBlock wAncOff m r := fun h => blocksDisjoint_not_both hwq h hrq
      have hrc : ¬ inBlock cAncOff m r := fun h => blocksDisjoint_not_both hcaq h hrq
      have hwi : inBlock wAncOff m (wAncOff + (r - qOff)) := ⟨by omega, by omega⟩
      have hci : inBlock cAncOff m (cAncOff + (r - qOff)) := ⟨by omega, by omega⟩
      have hcw : ¬ inBlock wAncOff m (cAncOff + (r - qOff)) :=
        fun h => blocksDisjoint_not_both hcaw hci h
      have haw' : ¬ inBlock cAncOff m (aOff + (r - qOff)) :=
        fun h => blocksDisjoint_not_both haCa ⟨by omega, by omega⟩ h
      have hbw' : ¬ inBlock cAncOff m (bOff + (r - qOff)) :=
        fun h => blocksDisjoint_not_both hbCa ⟨by omega, by omega⟩ h
      have hwc' : ¬ inBlock cAncOff m (wAncOff + (r - qOff)) :=
        fun h => blocksDisjoint_not_both hcaw h hwi
      have hwz : readBit s (wAncOff + (r - qOff)) = false := hwAncZ (r - qOff) (by omega)
      rw [ite_eq_right hrw, ite_eq_left hrq, ite_eq_left hrq,
        readBit_classicalRun_toffoliBlockLayer haN hbN hwaN hab haw hbw,
        readBit_classicalRun_toffoliBlockLayer haN hbN hwaN hab haw hbw,
        ite_eq_right hrw, ite_eq_right hcw, ite_eq_left hwi,
        hs₁ r, ite_eq_right hrc, hs₁ (cAncOff + (r - qOff)), ite_eq_left hci,
        hs₁ (wAncOff + (r - qOff)), ite_eq_right hwc', hwz, Bool.false_xor,
        Nat.add_sub_cancel_left, hs₁ (aOff + (r - qOff)), ite_eq_right haw',
        hs₁ (bOff + (r - qOff)), ite_eq_right hbw', Bool.and_assoc]
    · rw [ite_eq_right hrq]
      by_cases hrw : inBlock wAncOff m r
      · have haq' : ¬ inBlock qOff m (aOff + (r - wAncOff)) :=
          fun h => blocksDisjoint_not_both haq ⟨by omega, by omega⟩ h
        have hbq' : ¬ inBlock qOff m (bOff + (r - wAncOff)) :=
          fun h => blocksDisjoint_not_both hbq ⟨by omega, by omega⟩ h
        have haw' : ¬ inBlock wAncOff m (aOff + (r - wAncOff)) :=
          fun h => blocksDisjoint_not_both haw ⟨by omega, by omega⟩ h
        have hbw' : ¬ inBlock wAncOff m (bOff + (r - wAncOff)) :=
          fun h => blocksDisjoint_not_both hbw ⟨by omega, by omega⟩ h
        rw [ite_eq_left hrw, ite_eq_right hrq,
          readBit_classicalRun_toffoliBlockLayer hcaN hwaN hqN hcaw hcaq hwq,
          ite_eq_right haq',
          readBit_classicalRun_toffoliBlockLayer hcaN hwaN hqN hcaw hcaq hwq,
          ite_eq_right hbq',
          ite_eq_left hrw,
          readBit_classicalRun_toffoliBlockLayer haN hbN hwaN hab haw hbw,
          ite_eq_right haw',
          readBit_classicalRun_toffoliBlockLayer haN hbN hwaN hab haw hbw,
          ite_eq_right hbw', Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · rw [ite_eq_right hrw, ite_eq_right hrq, ite_eq_right hrw]
  have hfanNotQ : ∀ g ∈ (layeredRev fan).flatten, ∀ r ∈ gateQubits g, ¬ inBlock qOff m r := by
    intro g hg r hr hrq
    rw [flatten_layeredRev, List.mem_reverse] at hg
    have hm := (fanoutCircuit_qubits_subset c (List.range' cAncOff m) g hg).1 r hr
    rcases List.mem_cons.mp hm with rfl | hma
    · exact hcQ hrq
    · exact blocksDisjoint_not_both hcaq (mem_range'_iff_inBlock.mp hma) hrq
  simp only [ctrlAndCircuit, List.flatten_append, classicalRun_append]
  change readBit (classicalRun (layeredRev fan).flatten s₂) p = _
  by_cases hpq : inBlock qOff m p
  · rw [ite_eq_left hpq, readBit_classicalRun_of_forall_ne (fun g hg heq =>
      hfanNotQ g hg p (by rw [← heq]; exact List.mem_cons_self ..) hpq), hs₂, ite_eq_left hpq]
  · rw [ite_eq_right hpq]
    have hcongr := readBit_classicalRun_congr_on (fun r => ¬ inBlock qOff m r) hfanNotQ
      (x := s₂) (y := s₁) (fun r hr => by rw [hs₂, ite_eq_right hr]) p hpq
    rw [hcongr, classicalRun_rev_flatten hfanCls s]

/-- **Copy operator with reversal control `C` (`CRC`, §4.5, Fig. 5 right)**:
when `c = 0`, XORs `a[i]` into `b[i]` for `i < m` using `m` fanout ancillas at
`[cAncOff, cAncOff + m)` (restored to `false`), in depth `≤ 2 * Nat.clog 2 (m + 1) + 3`. -/
def crcCircuit (c aOff bOff cAncOff m : ℕ) : LayeredCircuit :=
  let fan := fanoutCircuit c (List.range' cAncOff m)
  [[(false, c, [])]] ++
    fan ++
    [(List.range m).map fun i => (false, bOff + i, [cAncOff + i, aOff + i])] ++
    layeredRev fan ++
    [[(false, c, [])]]

/-- Depth bound for `crcCircuit`: `≤ 2 * Nat.clog 2 (m + 1) + 3` (`O(log m)`, §4.5). -/
theorem crcCircuit_depth_le (c aOff bOff cAncOff m : ℕ) :
    layeredDepth (crcCircuit c aOff bOff cAncOff m) ≤ 2 * Nat.clog 2 (m + 1) + 3 := by
  simp only [crcCircuit, layeredDepth_append, layeredDepth_rev, layeredDepth_cons, layeredDepth_nil]
  have h := fanoutCircuit_depth_le c (List.range' cAncOff m)
  rw [List.length_range'] at h
  omega

/-- `crcCircuit` is a valid classical layered circuit on `N` qubits. -/
theorem crcCircuit_isClassicalLayered {N c aOff bOff cAncOff m : ℕ}
    (hcN : c < N) (haN : aOff + m ≤ N) (hbN : bOff + m ≤ N) (hcaN : cAncOff + m ≤ N)
    (hcCa : ¬ inBlock cAncOff m c)
    (hca : BlocksDisjoint cAncOff m aOff m) (hcb : BlocksDisjoint cAncOff m bOff m)
    (hab : BlocksDisjoint aOff m bOff m) :
    IsClassicalLayered N (crcCircuit c aOff bOff cAncOff m) := by
  have hnot : IsClassicalLayered N [[(false, c, [])]] :=
    IsClassicalLayered.cons ⟨fun g hg => by
      obtain rfl := List.mem_singleton.mp hg
      exact ⟨rfl, by simp [WellFormed, hcN]⟩, List.pairwise_singleton _ _⟩
      (IsClassicalLayered.nil N)
  have hfan : IsClassicalLayered N (fanoutCircuit c (List.range' cAncOff m)) :=
    fanoutCircuit_isClassicalLayered (nodup_cons_range' hcCa) fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hcN
      · have := mem_range'_iff_inBlock.mp hp'; omega
  have htof := IsClassicalLayered.cons
    (toffoliBlockLayer_isClassicalLayer hcaN haN hbN hca hcb hab) (IsClassicalLayered.nil N)
  exact (((hnot.append hfan).append htof).append hfan.rev).append hnot

/-- **Semantics & clean uncomputation of `crcCircuit` (§4.5)**:
when `[cAncOff, cAncOff + m)` starts at `false`, XORs `(!c) && a[i]` into `b[i]` for `i < m` and
restores `c`, `a`, and all ancillas. -/
theorem readBit_classicalRun_crcCircuit {N c aOff bOff cAncOff m : ℕ}
    (hcN : c < N) (haN : aOff + m ≤ N) (hbN : bOff + m ≤ N) (hcaN : cAncOff + m ≤ N)
    (hcA : ¬ inBlock aOff m c) (hcB : ¬ inBlock bOff m c) (hcCa : ¬ inBlock cAncOff m c)
    (hca : BlocksDisjoint cAncOff m aOff m) (hcb : BlocksDisjoint cAncOff m bOff m)
    (hab : BlocksDisjoint aOff m bOff m)
    (s : Fin N → Bool) (hcAncZ : ∀ i < m, readBit s (cAncOff + i) = false) (p : ℕ) :
    readBit (classicalRun (crcCircuit c aOff bOff cAncOff m).flatten s) p =
      if inBlock bOff m p then
        (readBit s p ^^ (!readBit s c && readBit s (aOff + (p - bOff))))
      else readBit s p := by
  let fan := fanoutCircuit c (List.range' cAncOff m)
  have hfanNd := nodup_cons_range' hcCa
  have hfanLt : ∀ r ∈ c :: List.range' cAncOff m, r < N := fun r hr => by
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hcN
    · have := mem_range'_iff_inBlock.mp hr'; omega
  have hfanCls := fanoutCircuit_isClassicalLayered hfanNd hfanLt
  let s₀ := classicalStep (false, c, []) s
  have hs₀ : ∀ r, readBit s₀ r = if r = c then !readBit s c else readBit s r := by
    intro r
    rw [readBit_classicalStep]
    by_cases hrc : r = c
    · subst hrc; simp [hcN]
    · simp [hrc]
  let s₁ := classicalRun fan.flatten s₀
  have hs₁ : ∀ r, readBit s₁ r =
      if inBlock cAncOff m r then !readBit s c else readBit s₀ r := by
    intro r
    rw [readBit_classicalRun_fanoutCircuit hfanNd hfanLt s₀ (fun t ht => by
      have htb := mem_range'_iff_inBlock.mp ht
      have hne : t ≠ c := fun h => hcCa (h ▸ htb)
      rw [hs₀, ite_eq_right hne]
      have := hcAncZ (t - cAncOff) (by omega)
      rwa [show cAncOff + (t - cAncOff) = t by omega] at this) r, hs₀ c, ite_eq_left rfl]
    simp
  let s₂ := classicalRun ((List.range m).map fun i => (false, bOff + i, [cAncOff + i, aOff + i])) s₁
  have hs₂ : ∀ r, readBit s₂ r =
      if inBlock bOff m r then
        (readBit s r ^^ (!readBit s c && readBit s (aOff + (r - bOff))))
      else readBit s₁ r := by
    intro r
    rw [readBit_classicalRun_toffoliBlockLayer hcaN haN hbN hca hcb hab]
    by_cases hrb : inBlock bOff m r
    · have hrc : ¬ inBlock cAncOff m r := fun h => blocksDisjoint_not_both hcb h hrb
      have hrneq : r ≠ c := fun h => hcB (h ▸ hrb)
      have hci : inBlock cAncOff m (cAncOff + (r - bOff)) := ⟨by omega, by omega⟩
      have hai : inBlock aOff m (aOff + (r - bOff)) := ⟨by omega, by omega⟩
      have hac : ¬ inBlock cAncOff m (aOff + (r - bOff)) :=
        fun h => blocksDisjoint_not_both hca h hai
      have haneq : aOff + (r - bOff) ≠ c := fun h => hcA (h ▸ hai)
      rw [ite_eq_left hrb, ite_eq_left hrb, hs₁ r, ite_eq_right hrc, hs₀ r, ite_eq_right hrneq,
        hs₁ (cAncOff + (r - bOff)), ite_eq_left hci,
        hs₁ (aOff + (r - bOff)), ite_eq_right hac, hs₀ (aOff + (r - bOff)), ite_eq_right haneq]
    · rw [ite_eq_right hrb, ite_eq_right hrb]
  have hfanNotB : ∀ g ∈ (layeredRev fan).flatten, ∀ r ∈ gateQubits g, ¬ inBlock bOff m r := by
    intro g hg r hr hrb
    rw [flatten_layeredRev, List.mem_reverse] at hg
    have hm := (fanoutCircuit_qubits_subset c (List.range' cAncOff m) g hg).1 r hr
    rcases List.mem_cons.mp hm with rfl | hma
    · exact hcB hrb
    · exact blocksDisjoint_not_both hcb (mem_range'_iff_inBlock.mp hma) hrb
  simp only [crcCircuit, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, classicalRun_append, classicalRun_cons, classicalRun_nil]
  change readBit (classicalStep (false, c, [])
    (classicalRun (layeredRev fan).flatten s₂)) p = _
  rw [readBit_classicalStep]
  by_cases hpb : inBlock bOff m p
  · have hpne : p ≠ c := fun h => hcB (h ▸ hpb)
    simp only [target_mk, controls_mk, List.all_nil, hpne, false_and, decide_false, Bool.false_and,
      Bool.xor_false, ite_eq_left hpb]
    rw [readBit_classicalRun_of_forall_ne (fun g hg heq =>
      hfanNotB g hg p (by rw [← heq]; exact List.mem_cons_self ..) hpb), hs₂, ite_eq_left hpb]
  · rw [ite_eq_right hpb]
    have hcongr := readBit_classicalRun_congr_on (fun r => ¬ inBlock bOff m r) hfanNotB
      (x := s₂) (y := s₁) (fun r hr => by rw [hs₂, ite_eq_right hr]) p hpb
    rw [hcongr, classicalRun_rev_flatten hfanCls s₀, hs₀]
    by_cases hpc : p = c
    · subst hpc; simp [hcN]
    · simp [hpc]

/-- **Register disjunction operator `∨` (§4.6, Fig. 6)**:
computes `r ⊕ ⋁_{i < m} a[i]` via De Morgan's law (parallel `X` on `a`, `mcnotCircuit`, parallel
`X` on `a` and `r`) in depth `≤ 2 * Nat.clog 2 m + 3`, restoring `a` and all ancillas. -/
def disjCircuit (aOff r ancOff m : ℕ) : LayeredCircuit :=
  [(List.range m).map fun i => (false, aOff + i, [])] ++
    mcnotCircuit (List.range' aOff m) r (List.range' ancOff m) ++
    [(false, r, []) :: (List.range m).map fun i => (false, aOff + i, [])]

/-- Depth bound for `disjCircuit`: `≤ 2 * Nat.clog 2 m + 3` (`O(log m)`, §4.6). -/
theorem disjCircuit_depth_le (aOff r ancOff m : ℕ) :
    layeredDepth (disjCircuit aOff r ancOff m) ≤ 2 * Nat.clog 2 m + 3 := by
  simp only [disjCircuit, layeredDepth_append, layeredDepth_cons, layeredDepth_nil]
  have h := mcnotCircuit_depth_le (List.range' aOff m) r (List.range' ancOff m)
  rw [List.length_range'] at h
  omega

private theorem disj_mcnot_hyps {N aOff r ancOff m : ℕ}
    (haN : aOff + m ≤ N) (hrN : r < N) (hancN : ancOff + m ≤ N)
    (hra : ¬ inBlock aOff m r) (hranc : ¬ inBlock ancOff m r)
    (hdisj : BlocksDisjoint aOff m ancOff m) :
    (r :: (List.range' aOff m ++ List.range' ancOff m)).Nodup ∧
    ∀ q ∈ r :: (List.range' aOff m ++ List.range' ancOff m), q < N := by
  refine ⟨?_, fun q hq => ?_⟩
  · rw [List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_append_range' hdisj⟩
    rcases List.mem_append.mp hm with h1 | h2
    · exact hra (mem_range'_iff_inBlock.mp h1)
    · exact hranc (mem_range'_iff_inBlock.mp h2)
  · rcases List.mem_cons.mp hq with rfl | hm
    · exact hrN
    · rcases List.mem_append.mp hm with h1 | h2
      · have := mem_range'_iff_inBlock.mp h1; omega
      · have := mem_range'_iff_inBlock.mp h2; omega

/-- `disjCircuit` is a valid classical layered circuit on `N` qubits. -/
theorem disjCircuit_isClassicalLayered {N aOff r ancOff m : ℕ}
    (haN : aOff + m ≤ N) (hrN : r < N) (hancN : ancOff + m ≤ N)
    (hra : ¬ inBlock aOff m r) (hranc : ¬ inBlock ancOff m r)
    (hdisj : BlocksDisjoint aOff m ancOff m) :
    IsClassicalLayered N (disjCircuit aOff r ancOff m) := by
  have hL1 : IsClassicalLayer N ((List.range m).map fun i => (false, aOff + i, [])) := by
    refine ⟨fun g hg => ?_,
      pairwise_map_gatesDisjoint List.nodup_range fun i _ j _ hne q h1 h2 => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      have := List.mem_range.mp hi
      exact ⟨rfl, by simp [WellFormed, show aOff + i < N by omega]⟩
    · simp only [gateQubits_mk, List.mem_singleton] at h1 h2; omega
  have hL3 : IsClassicalLayer N
      ((false, r, []) :: (List.range m).map fun i => (false, aOff + i, [])) := by
    refine ⟨IsClassical.cons.mpr ⟨⟨rfl, by simp [WellFormed, hrN]⟩, hL1.1⟩,
      List.pairwise_cons.mpr ⟨?_, hL1.2⟩⟩
    intro g hg q hq₁ hq₂
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hi
    simp only [gateQubits_mk, List.mem_singleton] at hq₁ hq₂
    exact hra ⟨by omega, by omega⟩
  obtain ⟨hnd, hlt⟩ := disj_mcnot_hyps haN hrN hancN hra hranc hdisj
  have hmc := mcnotCircuit_isClassicalLayered (by simp) hnd hlt
  exact ((IsClassicalLayered.cons hL1 (IsClassicalLayered.nil N)).append hmc).append
    (IsClassicalLayered.cons hL3 (IsClassicalLayered.nil N))

/-- **Semantics & clean uncomputation of `disjCircuit` (§4.6)**:
when `[ancOff, ancOff + m)` starts at `false`, XORs `⋁_{i < m} a[i]` into `r`, restoring `a` and
all ancillas. -/
theorem readBit_classicalRun_disjCircuit {N aOff r ancOff m : ℕ}
    (haN : aOff + m ≤ N) (hrN : r < N) (hancN : ancOff + m ≤ N)
    (hra : ¬ inBlock aOff m r) (hranc : ¬ inBlock ancOff m r)
    (hdisj : BlocksDisjoint aOff m ancOff m)
    (s : Fin N → Bool) (hancZ : ∀ i < m, readBit s (ancOff + i) = false) (p : ℕ) :
    readBit (classicalRun (disjCircuit aOff r ancOff m).flatten s) p =
      if p = r then (readBit s r ^^ (List.range m).any fun i => readBit s (aOff + i))
      else readBit s p := by
  have hcls := disjCircuit_isClassicalLayered haN hrN hancN hra hranc hdisj
  have hL1 : IsClassicalLayer N ((List.range m).map fun i => (false, aOff + i, [])) :=
    hcls _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..)))
  have hL3 : IsClassicalLayer N
      ((false, r, []) :: (List.range m).map fun i => (false, aOff + i, [])) :=
    hcls _ (List.mem_append_right _ (List.mem_cons_self ..))
  have hrunNotA : ∀ (u : Fin N → Bool) (q : ℕ),
      readBit (classicalRun ((List.range m).map fun i => (false, aOff + i, [])) u) q =
        if inBlock aOff m q then !readBit u q else readBit u q := by
    intro u q
    by_cases hq : inBlock aOff m q
    · rw [ite_eq_left hq]
      have hg : ((false, q, []) : GateCode) ∈
          (List.range m).map fun i => ((false, aOff + i, []) : GateCode) :=
        List.mem_map.mpr ⟨q - aOff, List.mem_range.mpr (by omega), by
          simp [show aOff + (q - aOff) = q by omega]⟩
      simpa using readBit_classicalRun_layer_of_mem hL1 u hg
    · rw [ite_eq_right hq]
      refine readBit_classicalRun_of_forall_ne (fun g hg heq => ?_) u
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      have := List.mem_range.mp hi
      dsimp only [target_mk] at heq
      exact hq ⟨by omega, by omega⟩
  have hrunL3 : ∀ (u : Fin N → Bool) (q : ℕ),
      readBit (classicalRun
        ((false, r, []) :: (List.range m).map fun i => (false, aOff + i, [])) u) q =
        if q = r ∨ inBlock aOff m q then !readBit u q else readBit u q := by
    intro u q
    by_cases hqr : q = r
    · subst hqr
      rw [ite_eq_left (Or.inl rfl)]
      simpa using readBit_classicalRun_layer_of_mem hL3 u (List.mem_cons_self ..)
    · by_cases hqa : inBlock aOff m q
      · rw [ite_eq_left (Or.inr hqa)]
        have hg : ((false, q, []) : GateCode) ∈
            (false, r, []) :: (List.range m).map fun i => ((false, aOff + i, []) : GateCode) :=
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q - aOff, List.mem_range.mpr (by omega), by
            simp [show aOff + (q - aOff) = q by omega]⟩)
        simpa using readBit_classicalRun_layer_of_mem hL3 u hg
      · rw [ite_eq_right (not_or.mpr ⟨hqr, hqa⟩)]
        refine readBit_classicalRun_of_forall_ne (fun g hg heq => ?_) u
        rcases List.mem_cons.mp hg with rfl | hm
        · exact hqr heq.symm
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
          have := List.mem_range.mp hi
          dsimp only [target_mk] at heq
          exact hqa ⟨by omega, by omega⟩
  obtain ⟨hnd, hlt⟩ := disj_mcnot_hyps haN hrN hancN hra hranc hdisj
  let s₁ := classicalRun ((List.range m).map fun i => (false, aOff + i, [])) s
  have hanc1 : ∀ q ∈ List.range' ancOff m, readBit s₁ q = false := fun q hq => by
    have hqb := mem_range'_iff_inBlock.mp hq
    have hna : ¬ inBlock aOff m q := fun h => blocksDisjoint_not_both hdisj h hqb
    rw [hrunNotA, ite_eq_right hna]
    have := hancZ (q - ancOff) (by omega)
    rwa [show ancOff + (q - ancOff) = q by omega] at this
  simp only [disjCircuit, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, classicalRun_append]
  rw [hrunL3, readBit_classicalRun_mcnotCircuit (by simp) hnd hlt s₁ hanc1]
  by_cases hpr : p = r
  · subst hpr
    rw [ite_eq_left (Or.inl rfl), ite_eq_left rfl, ite_eq_left rfl, hrunNotA, ite_eq_right hra]
    have hdem : (List.range' aOff m).all (readBit s₁) =
        !((List.range m).any fun i => readBit s (aOff + i)) := by
      rw [Bool.eq_iff_iff, List.all_eq_true, Bool.not_eq_true', List.any_eq_false]
      constructor
      · intro hall i hi
        have hi' := List.mem_range.mp hi
        have hmem : aOff + i ∈ List.range' aOff m := mem_range'_iff_inBlock.mpr ⟨by omega, by omega⟩
        have hr := hall _ hmem
        rw [hrunNotA, ite_eq_left ⟨by omega, by omega⟩] at hr
        simpa using hr
      · intro hnone q hq
        have hqb := mem_range'_iff_inBlock.mp hq
        rw [hrunNotA, ite_eq_left hqb]
        have hr := hnone (q - aOff) (List.mem_range.mpr (by omega))
        rw [show aOff + (q - aOff) = q by omega] at hr
        simp [hr]
    rw [hdem]
    cases readBit s p <;> cases ((List.range m).any fun i => readBit s (aOff + i)) <;> rfl
  · rw [ite_eq_right hpr, ite_eq_right hpr]
    by_cases hpa : inBlock aOff m p
    · rw [ite_eq_left (Or.inr hpa), hrunNotA, ite_eq_left hpa, Bool.not_not]
    · rw [ite_eq_right (not_or.mpr ⟨hpr, hpa⟩), hrunNotA, ite_eq_right hpa]

/-- Every gate in `ctrlAndCircuit` acts only on `c` or the five length-`m` blocks. -/
theorem ctrlAndCircuit_qubits_subset (c aOff bOff qOff cAncOff wAncOff m : ℕ) :
    ∀ g ∈ (ctrlAndCircuit c aOff bOff qOff cAncOff wAncOff m).flatten, ∀ p ∈ gateQubits g,
      p = c ∨ inBlock aOff m p ∨ inBlock bOff m p ∨ inBlock qOff m p ∨
        inBlock cAncOff m p ∨ inBlock wAncOff m p := by
  intro g hg p hp
  simp only [ctrlAndCircuit, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.mem_append] at hg
  rcases hg with (hg | (hg | hg | hg)) | hg
  · have hm := (fanoutCircuit_qubits_subset c (List.range' cAncOff m) g hg).1 p hp
    rcases List.mem_cons.mp hm with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_range'_iff_inBlock.mp h')))))
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hi
    simp only [gateQubits_mk, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hi
    simp only [gateQubits_mk, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hi
    simp only [gateQubits_mk, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · rw [flatten_layeredRev, List.mem_reverse] at hg
    have hm := (fanoutCircuit_qubits_subset c (List.range' cAncOff m) g hg).1 p hp
    rcases List.mem_cons.mp hm with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_range'_iff_inBlock.mp h')))))

/-- Every gate in `crcCircuit` acts only on `c` or the three length-`m` blocks. -/
theorem crcCircuit_qubits_subset (c aOff bOff cAncOff m : ℕ) :
    ∀ g ∈ (crcCircuit c aOff bOff cAncOff m).flatten, ∀ p ∈ gateQubits g,
      p = c ∨ inBlock aOff m p ∨ inBlock bOff m p ∨ inBlock cAncOff m p := by
  intro g hg p hp
  simp only [crcCircuit, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.mem_append, List.mem_singleton] at hg
  rcases hg with (((rfl | hg) | hg) | hg) | rfl
  · simp only [gateQubits_mk, List.mem_singleton] at hp; exact Or.inl hp
  · have hm := (fanoutCircuit_qubits_subset c (List.range' cAncOff m) g hg).1 p hp
    rcases List.mem_cons.mp hm with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (mem_range'_iff_inBlock.mp h')))
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hi
    simp only [gateQubits_mk, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · rw [flatten_layeredRev, List.mem_reverse] at hg
    have hm := (fanoutCircuit_qubits_subset c (List.range' cAncOff m) g hg).1 p hp
    rcases List.mem_cons.mp hm with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (mem_range'_iff_inBlock.mp h')))
  · simp only [gateQubits_mk, List.mem_singleton] at hp; exact Or.inl hp

/-- Every gate in `disjCircuit` acts only on `r`, `[aOff, aOff + m)`, or `[ancOff, ancOff + m)`. -/
theorem disjCircuit_qubits_subset {N aOff r ancOff m : ℕ}
    (haN : aOff + m ≤ N) (hrN : r < N) (hancN : ancOff + m ≤ N)
    (hra : ¬ inBlock aOff m r) (hranc : ¬ inBlock ancOff m r)
    (hdisj : BlocksDisjoint aOff m ancOff m) :
    ∀ g ∈ (disjCircuit aOff r ancOff m).flatten, ∀ p ∈ gateQubits g,
      p = r ∨ inBlock aOff m p ∨ inBlock ancOff m p := by
  obtain ⟨hnd, hlt⟩ := disj_mcnot_hyps haN hrN hancN hra hranc hdisj
  intro g hg p hp
  simp only [disjCircuit, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.mem_append, List.mem_cons] at hg
  rcases hg with (hg | hg) | (rfl | hg)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hi
    simp only [gateQubits_mk, List.mem_singleton] at hp
    exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · have hm := mcnotCircuit_qubits_subset (by simp) hnd hlt g hg p hp
    rcases List.mem_cons.mp hm with rfl | h1
    · exact Or.inl rfl
    · rcases List.mem_append.mp h1 with h2 | h3
      · exact Or.inr (Or.inl (mem_range'_iff_inBlock.mp h2))
      · exact Or.inr (Or.inr (mem_range'_iff_inBlock.mp h3))
  · simp only [gateQubits_mk, List.mem_singleton] at hp; exact Or.inl hp
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hi
    simp only [gateQubits_mk, List.mem_singleton] at hp
    exact Or.inr (Or.inl ⟨by omega, by omega⟩)

end ConjunctionCopyDisjunction

end Papers.arxiv_2308_11758

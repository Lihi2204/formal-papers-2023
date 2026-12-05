module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouta Okabe, Takuya Mieno, Yuto Nakashima,
   Shunsuke Inenaga, Hideo Bannai, "Linear-time computation of generalized minimal absent words
   for multiple strings", arXiv:2307.01967, https://arxiv.org/abs/2307.01967. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01967.WordRAM.DAWGProg
public import Papers.arxiv_2307_01967.WordRAM.TwoStringMawProg
public import Papers.arxiv_2307_01967.WordRAM.GeneralKMawProg
public import Papers.arxiv_2307_01967.WordRAM.OVBarrierProg
public import Papers.arxiv_2307_01967.GeneralKTheory
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi

/-!
# Unconditional Non-Degenerate Joint-Hypothesis Witnesses

Provides concrete, non-degenerate ground-instance witnesses (strings of length `≥ 3`, alphabet size
`≥ 2`, `k ∈ {2, 3}`, non-trivial MAWs, and both YES and NO non-trivial `d = 2` OV instances)
discharging every hypothesis of every headline theorem and refutation in `Papers.arxiv_2307_01967`
simultaneously, demonstrating non-vacuity on intended-domain objects.

## Main results

* `witness_theorem1_dawg_construction`: concrete `k = 2` unique-end-marker witness for Theorem 1.
* `witness_lemma1_maw_B10`, `witness_lemma2_maw_B11`, `witness_theorem2_two_strings`:
  concrete `k = 2` witnesses for Lemmas 1–2 and Theorem 2 exhibiting concrete output MAWs.
* `witness_corollary1_all`: concrete `k = 2` witnesses for all three set operations of Corollary 1.
* `witness_theorem3_allOnes`, `witness_theorem3_oneZero`:
  concrete `k = 3` witnesses for both valid regimes of Theorem 3.
* `witness_ov_reduction_yes_no`, `witness_section6_disproof`:
  concrete witnesses for the OV reduction barrier and the unconditional Section 6 disproof.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.Complexity

/-! ### Finite cardinality and word-fit helpers -/

private theorem fits20_of_le {m : ℕ} (hm : m ≤ 100000) : Fits 20 m := by
  change m < 2 ^ 20; omega

private theorem length_le_succ_of_mem_maw {S w : List ℕ} (hw : w ∈ maw S) :
    w.length ≤ S.length + 1 := by
  by_cases hlen : w.length ≤ 1
  · omega
  · have hdl : w.dropLast <:+: S := (mem_maw_iff_dropLast_tail.mp hw).2.2.1
    have hle := hdl.length_le
    rw [List.length_dropLast] at hle
    omega

private theorem ncard_bounded_words_le_pos {L σ : ℕ} (hσ : 1 ≤ σ) :
    { x : List ℕ | x.length ≤ L ∧ ∀ ch ∈ x, ch < σ }.ncard ≤ (L + 1) * σ ^ L := by
  let α := Σ l : Fin (L + 1), Fin l.val → Fin σ
  let f : α → List ℕ := fun p => List.ofFn (fun i : Fin p.1.val => (p.2 i).val)
  let img : Finset (List ℕ) := Finset.univ.image f
  have hsub : { x : List ℕ | x.length ≤ L ∧ ∀ ch ∈ x, ch < σ } ⊆ (img : Set (List ℕ)) := by
    intro x ⟨hlen, hch⟩
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ?_)
    refine ⟨⟨⟨x.length, by omega⟩, fun i => ⟨x[i.val], hch _ (List.getElem_mem i.isLt)⟩⟩,
      Finset.mem_univ _, ?_⟩
    apply List.ext_getElem (by simp [f])
    intro i _ _; simp [f]
  have hcard : img.card ≤ (L + 1) * σ ^ L := by
    calc img.card ≤ Fintype.card α := Finset.card_image_le
      _ = ∑ l : Fin (L + 1), σ ^ l.val := by simp [α, Fintype.card_sigma, Fintype.card_pi]
      _ ≤ ∑ _l : Fin (L + 1), σ ^ L :=
          Finset.sum_le_sum fun l _ => Nat.pow_le_pow_right hσ (Nat.lt_succ_iff.mp l.isLt)
      _ = (L + 1) * σ ^ L := by simp
  calc { x : List ℕ | x.length ≤ L ∧ ∀ ch ∈ x, ch < σ }.ncard
      ≤ (img : Set (List ℕ)).ncard := Set.ncard_le_ncard hsub img.finite_toSet
    _ = img.card := Set.ncard_coe_finset img
    _ ≤ (L + 1) * σ ^ L := hcard

private theorem ncard_maw_subset_le {P : List ℕ → Prop} {L σ : ℕ} (hσ : 1 ≤ σ)
    (hP : ∀ x, P x → x.length ≤ L) :
    { x | P x ∧ ∀ ch ∈ x, ch < σ }.ncard ≤ (L + 1) * σ ^ L := by
  have hsub : { x | P x ∧ ∀ ch ∈ x, ch < σ } ⊆ { x | x.length ≤ L ∧ ∀ ch ∈ x, ch < σ } :=
    fun x ⟨hp, hch⟩ => ⟨hP x hp, hch⟩
  have hfin : { x : List ℕ | x.length ≤ L ∧ ∀ ch ∈ x, ch < σ }.Finite := by
    let α := Σ l : Fin (L + 1), Fin l.val → Fin σ
    let f : α → List ℕ := fun p => List.ofFn (fun i : Fin p.1.val => (p.2 i).val)
    exact (Set.finite_range f).subset fun x ⟨hlen, hch⟩ =>
      ⟨⟨⟨x.length, by omega⟩, fun i => ⟨x[i.val], hch _ (List.getElem_mem i.isLt)⟩⟩, by
        apply List.ext_getElem (by simp [f]); intro i _ _; simp [f]⟩
  exact le_trans (Set.ncard_le_ncard hsub hfin) (ncard_bounded_words_le_pos hσ)

private theorem mem_concatStrings_lt {k : ℕ} {S : Fin k → List ℕ} {B : ℕ}
    (hB : ∀ i : Fin k, ∀ ch ∈ S i, ch < B) {v : ℕ} (hv : v ∈ concatStrings S) : v < B := by
  obtain ⟨pos, hpos, hget⟩ := List.getElem_of_mem hv
  obtain ⟨⟨idx, r⟩, ⟨hr, hsum⟩, _⟩ := concatStrings_locate S hpos
  dsimp only at hr hsum
  have h1 : (concatStrings S)[pos]'hpos = (S idx)[r]'hr := by
    convert getElem_concatStrings_at S idx hr using 2; exact hsum.symm
  rw [← hget, h1]
  exact hB idx _ (List.getElem_mem hr)

/-! ### Concrete ground strings and membership facts -/

private def witS0 : List ℕ := [0, 1, 0]
private def witS1 : List ℕ := [0, 0, 1]
private def witS2 : List ℕ := [1, 0, 1]

private theorem wit00_mem_maw_S0 : [0, 0] ∈ maw witS0 :=
  mem_maw_iff_dropLast_tail.mpr ⟨by decide, by decide, by decide, by decide⟩

private theorem wit00_not_mem_maw_S1 : [0, 0] ∉ maw witS1 :=
  fun h => (mem_maw_iff.mp h).1 (by decide)

private theorem wit00_mem_maw_S2 : [0, 0] ∈ maw witS2 :=
  mem_maw_iff_dropLast_tail.mpr ⟨by decide, by decide, by decide, by decide⟩

private theorem wit11_mem_maw_S0 : [1, 1] ∈ maw witS0 :=
  mem_maw_iff_dropLast_tail.mpr ⟨by decide, by decide, by decide, by decide⟩

private theorem wit11_mem_maw_S1 : [1, 1] ∈ maw witS1 :=
  mem_maw_iff_dropLast_tail.mpr ⟨by decide, by decide, by decide, by decide⟩

private theorem wit11_mem_maw_S2 : [1, 1] ∈ maw witS2 :=
  mem_maw_iff_dropLast_tail.mpr ⟨by decide, by decide, by decide, by decide⟩

private theorem wit00_mem_B10 : [0, 0] ∈ mawFamily ![witS0, witS1] ![true, false] := by
  rw [mem_mawFamily_iff]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · fin_cases i
    · exact wit00_mem_maw_S0
    · simp at hi
  · fin_cases i
    · simp at hi
    · exact wit00_not_mem_maw_S1

private theorem wit11_mem_B11 : [1, 1] ∈ mawFamily ![witS0, witS1] ![true, true] := by
  rw [mem_mawFamily_iff]
  refine ⟨fun i _ => ?_, fun i hi => ?_⟩
  · fin_cases i
    · exact wit11_mem_maw_S0
    · exact wit11_mem_maw_S1
  · fin_cases i <;> simp at hi

private theorem wit_inputFits_two : InputFits 20 (encodeTwoStringInput witS0 witS1 2) := by
  refine ⟨fits20_of_le (by rw [length_encodeTwoStringInput]; simp [witS0, witS1]), fun v hv => ?_⟩
  simp only [encodeTwoStringInput_val, witS0, witS1, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hv
  rcases hv with (((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) <;>
    exact fits20_of_le (by simp)

private theorem wit_inputFits_twoBits :
    InputFits 20 (encodeTwoStringWithBits witS0 witS1 ![true, false] 2) := by
  refine ⟨fits20_of_le (by rw [length_encodeTwoStringWithBits]; simp [witS0, witS1]),
    fun v hv => ?_⟩
  simp only [encodeTwoStringWithBits_val, witS0, witS1, Matrix.cons_val_zero, Matrix.cons_val_one,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, ↓reduceIte] at hv
  rcases hv with ((((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl))) <;>
    exact fits20_of_le (by simp)

public section

/-- **Non-vacuity witness for Theorem 1 (`theorem1_dawg_construction`)**:
Discharges all hypotheses of `theorem1_dawg_construction` on the concrete 2-string family
`S = ![[0, 1, 2], [1, 0, 3]]` with unique end-markers `seps = ![2, 3]`, `c = 1`, and `w = 20`. -/
theorem witness_theorem1_dawg_construction :
    let S : Fin 2 → List ℕ := ![[0, 1, 2], [1, 0, 3]]
    ∃ (r C_t C_s : ℕ) (prog : Program .standard r) (frontier : Fin r)
      (ol : List ℕ) (st : ℕ) (y : State r),
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      Runs 20 prog (State.init (encodeStringFamily S)) y (st - 1) ∧
      ExecutesList 20 prog (State.init (encodeStringFamily S)) ol st ∧
      st ≤ C_t * (2 * totalLen S + 1) ∧
      y.data.regs frontier ≤ C_s * (totalLen S + 1) ∧
      IsEdgeSortedDAWG S (decodeDawgOutput ol) := by
  dsimp only
  let S : Fin 2 → List ℕ := ![[0, 1, 2], [1, 0, 3]]
  let seps : Fin 2 → ℕ := ![2, 3]
  obtain ⟨r, C_t, C_s, prog, frontier, hnw, hrf, hmain⟩ := theorem1_dawg_construction
  have hsep : HasUniqueEndMarkers S seps := by
    refine ⟨?_, ?_⟩
    · intro i; fin_cases i
      · exact ⟨[0, 1], rfl⟩
      · exact ⟨[1, 0], rfl⟩
    · intro i j pos hpos hget
      fin_cases i <;> fin_cases j <;> simp [S, seps] at hpos hget <;> interval_cases pos <;>
        simp_all [S]
  have htot : totalLen S = 6 := by rw [totalLen_eq_sum, Fin.sum_univ_two]; simp [S]
  have hbound : ∀ i : Fin 2, ∀ ch ∈ S i, ch < (totalLen S + 1) ^ 1 := by
    rw [htot]; intro i ch hch; fin_cases i <;> simp [S] at hch <;> omega
  have hfit : Fits 20 (100 * totalLen S + 20) := fits20_of_le (by rw [htot]; omega)
  have hin : InputFits 20 (encodeStringFamily S) := by
    refine ⟨fits20_of_le (by rw [length_encodeStringFamily, htot]; omega), fun v hv => ?_⟩
    rcases (mem_encodeStringFamily_iff S).mp hv with rfl | ⟨i, rfl⟩ | hcat
    · exact fits20_of_le (by omega)
    · fin_cases i <;> exact fits20_of_le (by simp [S])
    · have hlt := mem_concatStrings_lt hbound hcat
      rw [htot] at hlt; exact fits20_of_le (by omega)
  obtain ⟨ol, st, y, hr, he, hst, hsp, hdawg⟩ :=
    hmain (c := 1) S seps hsep hbound 20 hfit hin
  exact ⟨r, C_t, C_s, prog, frontier, ol, st, y, hnw, hrf, hr, he, hst, hsp, hdawg⟩

/-- **Non-vacuity witness for Lemma 1 (`lemma1_maw_B10`)**:
Instantiates `lemma1_maw_B10` on `S₀ = [0, 1, 0]`, `S₁ = [0, 0, 1]`, `σ = 2`, `c = 1`, `w = 20`,
exhibiting `[0, 0]` in the verified decoded output list. -/
theorem witness_lemma1_maw_B10 :
    ∃ (r C_t C_s : ℕ) (prog : Program .standard r) (frontier : Fin r)
      (outList : List ℕ) (steps : ℕ) (y : State r),
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ExecutesList 20 prog (State.init (encodeTwoStringInput [0, 1, 0] [0, 0, 1] 2))
        outList steps ∧
      [0, 0] ∈ decodeMawTriples ([0, 1, 0] ++ [0, 0, 1]) outList ∧
      steps ≤ C_t * (14 + (decodeMawTriples ([0, 1, 0] ++ [0, 0, 1]) outList).length) ∧
      y.data.regs frontier - outList.length ≤ C_s * 7 := by
  obtain ⟨r, C_t, C_s, prog, frontier, hnw, hrf, hmain⟩ := lemma1_maw_B10
  have hnc : { x | x ∈ mawFamily ![witS0, witS1] ![true, false] ∧ ∀ ch ∈ x, ch < 2 }.ncard ≤ 80 :=
    ncard_maw_subset_le (L := 4) (σ := 2) (by omega) fun x hx =>
      length_le_succ_of_mem_maw ((mem_mawFamily_iff.mp hx).1 0 (by simp))
  have hfit : Fits 20 (250 * (witS0.length + witS1.length + 1) +
      3 * { x | x ∈ mawFamily ![witS0, witS1] ![true, false] ∧ ∀ ch ∈ x, ch < 2 }.ncard) :=
    fits20_of_le (by
      have hlen : witS0.length + witS1.length + 1 = 7 := rfl
      rw [hlen]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hnc) _).trans (by omega))
  obtain ⟨ol, st, y, _, he, _, hst, hsp, _, hmem⟩ :=
    hmain (c := 1) witS0 witS1 2 (by simp [witS0]) (by simp [witS1]) (by simp [witS0, witS1]) 20
      hfit (fits20_of_le (by omega)) wit_inputFits_two
  exact ⟨r, C_t, C_s, prog, frontier, ol, st, y, hnw, hrf, he,
    (hmem [0, 0]).mpr ⟨wit00_mem_B10, by decide⟩, hst, hsp⟩

/-- **Non-vacuity witness for Lemma 2 (`lemma2_maw_B11`)**:
Instantiates `lemma2_maw_B11` on `S₀ = [0, 1, 0]`, `S₁ = [0, 0, 1]`, `σ = 2`, `c = 1`, `w = 20`,
exhibiting `[1, 1]` in the verified decoded output list. -/
theorem witness_lemma2_maw_B11 :
    ∃ (r C_t C_s : ℕ) (prog : Program .standard r) (frontier : Fin r)
      (outList : List ℕ) (steps : ℕ) (y : State r),
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ExecutesList 20 prog (State.init (encodeTwoStringInput [0, 1, 0] [0, 0, 1] 2))
        outList steps ∧
      [1, 1] ∈ decodeMawTriples ([0, 1, 0] ++ [0, 0, 1]) outList ∧
      steps ≤ C_t * (14 + (decodeMawTriples ([0, 1, 0] ++ [0, 0, 1]) outList).length) ∧
      y.data.regs frontier - outList.length ≤ C_s * 7 := by
  obtain ⟨r, C_t, C_s, prog, frontier, hnw, hrf, hmain⟩ := lemma2_maw_B11
  have hnc : { x | x ∈ mawFamily ![witS0, witS1] ![true, true] ∧ ∀ ch ∈ x, ch < 2 }.ncard ≤ 80 :=
    ncard_maw_subset_le (L := 4) (σ := 2) (by omega) fun x hx =>
      length_le_succ_of_mem_maw ((mem_mawFamily_iff.mp hx).1 0 (by simp))
  have hfit : Fits 20 (250 * (witS0.length + witS1.length + 1) +
      3 * { x | x ∈ mawFamily ![witS0, witS1] ![true, true] ∧ ∀ ch ∈ x, ch < 2 }.ncard) :=
    fits20_of_le (by
      have hlen : witS0.length + witS1.length + 1 = 7 := rfl
      rw [hlen]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hnc) _).trans (by omega))
  obtain ⟨ol, st, y, _, he, _, hst, hsp, _, hmem⟩ :=
    hmain (c := 1) witS0 witS1 2 (by simp [witS0]) (by simp [witS1]) (by simp [witS0, witS1]) 20
      hfit (fits20_of_le (by omega)) wit_inputFits_two
  exact ⟨r, C_t, C_s, prog, frontier, ol, st, y, hnw, hrf, he,
    (hmem [1, 1]).mpr ⟨wit11_mem_B11, by decide⟩, hst, hsp⟩

/-- **Non-vacuity witness for Theorem 2 (`theorem2_two_strings`)**:
Instantiates `theorem2_two_strings` on `S₀ = [0, 1, 0]`, `S₁ = [0, 0, 1]`, `B = ![true, false]`,
`σ = 2`, `c = 1`, `w = 20`, exhibiting `[0, 0]` in the verified decoded output list. -/
theorem witness_theorem2_two_strings :
    ∃ (r C_t C_s : ℕ) (prog : Program .standard r) (frontier : Fin r)
      (outList : List ℕ) (steps : ℕ) (y : State r),
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ExecutesList 20 prog
        (State.init (encodeTwoStringWithBits [0, 1, 0] [0, 0, 1] ![true, false] 2))
        outList steps ∧
      [0, 0] ∈ decodeMawTriples ([0, 1, 0] ++ [0, 0, 1]) outList ∧
      steps ≤ C_t * (14 + (decodeMawTriples ([0, 1, 0] ++ [0, 0, 1]) outList).length) ∧
      y.data.regs frontier - outList.length ≤ C_s * 7 := by
  obtain ⟨r, C_t, C_s, prog, frontier, hnw, hrf, hmain⟩ := theorem2_two_strings
  have hnc : { x | x ∈ mawFamily ![witS0, witS1] ![true, false] ∧ ∀ ch ∈ x, ch < 2 }.ncard ≤ 80 :=
    ncard_maw_subset_le (L := 4) (σ := 2) (by omega) fun x hx =>
      length_le_succ_of_mem_maw ((mem_mawFamily_iff.mp hx).1 0 (by simp))
  have hfit : Fits 20 (250 * (witS0.length + witS1.length + 1) +
      3 * { x | x ∈ mawFamily ![witS0, witS1] ![true, false] ∧ ∀ ch ∈ x, ch < 2 }.ncard) :=
    fits20_of_le (by
      have hlen : witS0.length + witS1.length + 1 = 7 := rfl
      rw [hlen]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hnc) _).trans (by omega))
  obtain ⟨ol, st, y, _, he, _, hst, hsp, _, hmem⟩ :=
    hmain (c := 1) witS0 witS1 ![true, false] 2 ⟨0, by simp⟩
      (by simp [witS0]) (by simp [witS1]) (by simp [witS0, witS1]) 20 hfit
      (fits20_of_le (by omega)) wit_inputFits_twoBits
  exact ⟨r, C_t, C_s, prog, frontier, ol, st, y, hnw, hrf, he,
    (hmem [0, 0]).mpr ⟨wit00_mem_B10, by decide⟩, hst, hsp⟩

/-- **Non-vacuity witness for Corollary 1 (Intersection, Symmetric Difference & Union)**:
Simultaneously instantiates `corollary1_two_strings_inter`, `corollary1_two_strings_symmDiff`,
and `corollary1_two_strings_union` on `S₀ = [0, 1, 0]`, `S₁ = [0, 0, 1]`, `σ = 2`, `c = 1`,
`w = 20`. -/
theorem witness_corollary1_all :
    (∃ (r : ℕ) (prog : Program .standard r) (ol : List ℕ) (st : ℕ),
      ExecutesList 20 prog (State.init (encodeTwoStringInput [0, 1, 0] [0, 0, 1] 2)) ol st ∧
      [1, 1] ∈ decodeMawTriples ([0, 1, 0] ++ [0, 0, 1]) ol) ∧
    (∃ (r : ℕ) (prog : Program .standard r) (ol : List ℕ) (st : ℕ),
      ExecutesList 20 prog (State.init (encodeTwoStringInput [0, 1, 0] [0, 0, 1] 2)) ol st ∧
      [0, 0] ∈ decodeMawTriples ([0, 1, 0] ++ [0, 0, 1]) ol) ∧
    (∃ (r : ℕ) (prog : Program .standard r) (ol : List ℕ) (st : ℕ),
      ExecutesList 20 prog (State.init (encodeTwoStringInput [0, 1, 0] [0, 0, 1] 2)) ol st ∧
      [0, 0] ∈ decodeMawTriples ([0, 1, 0] ++ [0, 0, 1]) ol ∧
      [1, 1] ∈ decodeMawTriples ([0, 1, 0] ++ [0, 0, 1]) ol) := by
  have hnc_inter : { x | x ∈ maw witS0 ∩ maw witS1 ∧ ∀ ch ∈ x, ch < 2 }.ncard ≤ 80 :=
    ncard_maw_subset_le (L := 4) (σ := 2) (by omega) fun x hx =>
      length_le_succ_of_mem_maw hx.1
  have hnc_sd : { x | x ∈ symmDiff (maw witS0) (maw witS1) ∧ ∀ ch ∈ x, ch < 2 }.ncard ≤ 80 :=
    ncard_maw_subset_le (L := 4) (σ := 2) (by omega) fun x hx => by
      rcases hx with ⟨h0, _⟩ | ⟨h1, _⟩
      · exact length_le_succ_of_mem_maw h0
      · exact length_le_succ_of_mem_maw h1
  have hnc_un : { x | x ∈ maw witS0 ∪ maw witS1 ∧ ∀ ch ∈ x, ch < 2 }.ncard ≤ 80 :=
    ncard_maw_subset_le (L := 4) (σ := 2) (by omega) fun x hx => by
      rcases hx with h0 | h1
      · exact length_le_succ_of_mem_maw h0
      · exact length_le_succ_of_mem_maw h1
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨r, _, _, prog, _, _, _, hmain⟩ := corollary1_two_strings_inter
    have hfit : Fits 20 (250 * (witS0.length + witS1.length + 1) +
        3 * { x | x ∈ maw witS0 ∩ maw witS1 ∧ ∀ ch ∈ x, ch < 2 }.ncard) :=
      fits20_of_le (by
        have hlen : witS0.length + witS1.length + 1 = 7 := rfl
        rw [hlen]
        exact (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hnc_inter) _).trans (by omega))
    obtain ⟨ol, st, _, _, he, _, _, _, _, hmem⟩ :=
      hmain (c := 1) witS0 witS1 2 (by simp [witS0]) (by simp [witS1]) (by simp [witS0, witS1]) 20
        hfit (fits20_of_le (by omega)) wit_inputFits_two
    exact ⟨r, prog, ol, st, he, (hmem [1, 1]).mpr ⟨⟨wit11_mem_maw_S0, wit11_mem_maw_S1⟩, by decide⟩⟩
  · obtain ⟨r, _, _, prog, _, _, _, hmain⟩ := corollary1_two_strings_symmDiff
    have hfit : Fits 20 (250 * (witS0.length + witS1.length + 1) +
        3 * { x | x ∈ symmDiff (maw witS0) (maw witS1) ∧ ∀ ch ∈ x, ch < 2 }.ncard) :=
      fits20_of_le (by
        have hlen : witS0.length + witS1.length + 1 = 7 := rfl
        rw [hlen]
        exact (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hnc_sd) _).trans (by omega))
    obtain ⟨ol, st, _, _, he, _, _, _, _, hmem⟩ :=
      hmain (c := 1) witS0 witS1 2 (by simp [witS0]) (by simp [witS1]) (by simp [witS0, witS1]) 20
        hfit (fits20_of_le (by omega)) wit_inputFits_two
    exact ⟨r, prog, ol, st, he,
      (hmem [0, 0]).mpr ⟨Or.inl ⟨wit00_mem_maw_S0, wit00_not_mem_maw_S1⟩, by decide⟩⟩
  · obtain ⟨r, _, _, prog, _, _, _, hmain⟩ := corollary1_two_strings_union
    have hfit : Fits 20 (250 * (witS0.length + witS1.length + 1) +
        3 * { x | x ∈ maw witS0 ∪ maw witS1 ∧ ∀ ch ∈ x, ch < 2 }.ncard) :=
      fits20_of_le (by
        have hlen : witS0.length + witS1.length + 1 = 7 := rfl
        rw [hlen]
        exact (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hnc_un) _).trans (by omega))
    obtain ⟨ol, st, _, _, he, _, _, _, _, hmem⟩ :=
      hmain (c := 1) witS0 witS1 2 (by simp [witS0]) (by simp [witS1]) (by simp [witS0, witS1]) 20
        hfit (fits20_of_le (by omega)) wit_inputFits_two
    exact ⟨r, prog, ol, st, he,
      (hmem [0, 0]).mpr ⟨Or.inl wit00_mem_maw_S0, by decide⟩,
      (hmem [1, 1]).mpr ⟨Or.inl wit11_mem_maw_S0, by decide⟩⟩

/-- **Non-vacuity witness for Theorem 3 (`theorem3_allOnes`, `k = 3`, `B = 111`)**:
Instantiates `theorem3_allOnes` on `S = ![[0, 1, 0], [0, 0, 1], [1, 0, 1]]`, `σ = 2`, `c = 1`,
`w = 20`, exhibiting `[1, 1]` in the verified decoded output list. -/
theorem witness_theorem3_allOnes :
    let S : Fin 3 → List ℕ := ![[0, 1, 0], [0, 0, 1], [1, 0, 1]]
    let B : Fin 3 → Bool := ![true, true, true]
    ∃ (r : ℕ) (prog : Program .standard r) (ol : List ℕ) (st : ℕ),
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ExecutesList 20 prog (State.init (encodeGeneralKQuery S B 2)) ol st ∧
      [1, 1] ∈ decodeMawTriples (concatStrings S) ol := by
  dsimp only
  let S : Fin 3 → List ℕ := ![witS0, witS1, witS2]
  let B : Fin 3 → Bool := ![true, true, true]
  obtain ⟨r, _, _, prog, _, hnw, hrf, hmain⟩ := theorem3_allOnes
  have hall : ∀ i : Fin 3, B i = true := fun i => by fin_cases i <;> rfl
  have hchar : ∀ i : Fin 3, ∀ ch ∈ S i, ch < 2 := fun i ch hch => by
    fin_cases i <;> simp [S, witS0, witS1, witS2] at hch <;> omega
  have htot : totalLen S = 9 := by
    rw [totalLen_eq_sum, Fin.sum_univ_three]; simp [S, witS0, witS1, witS2]
  have hσ_pow : 2 ≤ (totalLen S + 1) ^ 1 := by rw [htot]; omega
  have hnc : { x | x ∈ mawFamily S B ∧ ∀ ch ∈ x, ch < 2 }.ncard ≤ 80 :=
    ncard_maw_subset_le (L := 4) (σ := 2) (by omega) fun x hx =>
      length_le_succ_of_mem_maw ((mem_mawFamily_iff.mp hx).1 0 (by simp [B]))
  have hfit : Fits 20 (150 * ((totalLen S + 3) *
      ((3 + Nat.log 2 (totalLen S + 3 + 2) - 1) / Nat.log 2 (totalLen S + 3 + 2) + 1) + 1) +
      3 * { x | x ∈ mawFamily S B ∧ ∀ ch ∈ x, ch < 2 }.ncard) := by
    rw [htot]
    have hlog : (3 + Nat.log 2 (9 + 3 + 2) - 1) / Nat.log 2 (9 + 3 + 2) = 1 := by decide
    rw [hlog]
    exact fits20_of_le ((Nat.add_le_add_left (Nat.mul_le_mul_left 3 hnc) _).trans (by omega))
  have hin : InputFits 20 (encodeGeneralKQuery S B 2) := by
    refine ⟨fits20_of_le (by rw [length_encodeGeneralKQuery, htot]; omega), fun v hv => ?_⟩
    rw [encodeGeneralKQuery_val] at hv
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_finRange, true_and] at hv
    rcases hv with (((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | hcat
    · exact fits20_of_le (by omega)
    · exact fits20_of_le (by omega)
    · split_ifs <;> exact fits20_of_le (by omega)
    · fin_cases i <;> exact fits20_of_le (by simp [S, witS0, witS1, witS2])
    · have hlt := mem_concatStrings_lt hchar hcat; exact fits20_of_le (by omega)
  have h11 : [1, 1] ∈ mawFamily S B := by
    rw [mem_mawFamily_iff]
    refine ⟨fun i _ => ?_, fun i hi => ?_⟩
    · fin_cases i
      · exact wit11_mem_maw_S0
      · exact wit11_mem_maw_S1
      · exact wit11_mem_maw_S2
    · fin_cases i <;> simp [B] at hi
  obtain ⟨ol, st, _, _, he, _, _, _, _, hmem⟩ :=
    hmain (c := 1) S B 2 hall hchar hσ_pow 20 hfit (fits20_of_le (by omega)) hin
  exact ⟨r, prog, ol, st, hnw, hrf, he, (hmem [1, 1]).mpr ⟨h11, by decide⟩⟩

/-- **Non-vacuity witness for Theorem 3 (`theorem3_oneZero`, `k = 3`, `B = 110`)**:
Instantiates `theorem3_oneZero` on `S = ![[0, 1, 0], [1, 0, 1], [0, 0, 1]]`, `B = ![true, true,
false]` (`i₀ = 2`), `σ = 2`, `c = 1`, `w = 20`, exhibiting `[0, 0]` in the verified output list. -/
theorem witness_theorem3_oneZero :
    let S : Fin 3 → List ℕ := ![[0, 1, 0], [1, 0, 1], [0, 0, 1]]
    let B : Fin 3 → Bool := ![true, true, false]
    ∃ (r : ℕ) (prog : Program .standard r) (ol : List ℕ) (st : ℕ),
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ExecutesList 20 prog (State.init (encodeGeneralKQuery S B 2)) ol st ∧
      [0, 0] ∈ decodeMawTriples (concatStrings S) ol := by
  dsimp only
  let S : Fin 3 → List ℕ := ![witS0, witS2, witS1]
  let B : Fin 3 → Bool := ![true, true, false]
  obtain ⟨r, _, _, prog, _, hnw, hrf, hmain⟩ := theorem3_oneZero
  have hi0 : ∀ i : Fin 3, B i = false ↔ i = 2 := fun i => by fin_cases i <;> simp [B]
  have hchar : ∀ i : Fin 3, ∀ ch ∈ S i, ch < 2 := fun i ch hch => by
    fin_cases i <;> simp [S, witS0, witS1, witS2] at hch <;> omega
  have htot : totalLen S = 9 := by
    rw [totalLen_eq_sum, Fin.sum_univ_three]; simp [S, witS0, witS1, witS2]
  have hσ_pow : 2 ≤ (totalLen S + 1) ^ 1 := by rw [htot]; omega
  have hnc : { x | x ∈ mawFamily S B ∧ ∀ ch ∈ x, ch < 2 }.ncard ≤ 80 :=
    ncard_maw_subset_le (L := 4) (σ := 2) (by omega) fun x hx =>
      length_le_succ_of_mem_maw ((mem_mawFamily_iff.mp hx).1 0 (by simp [B]))
  have hfit : Fits 20 (150 * ((totalLen S + 3) *
      ((3 + Nat.log 2 (totalLen S + 3 + 2) - 1) / Nat.log 2 (totalLen S + 3 + 2) + 1) + 1) +
      3 * { x | x ∈ mawFamily S B ∧ ∀ ch ∈ x, ch < 2 }.ncard) := by
    rw [htot]
    have hlog : (3 + Nat.log 2 (9 + 3 + 2) - 1) / Nat.log 2 (9 + 3 + 2) = 1 := by decide
    rw [hlog]
    exact fits20_of_le ((Nat.add_le_add_left (Nat.mul_le_mul_left 3 hnc) _).trans (by omega))
  have hin : InputFits 20 (encodeGeneralKQuery S B 2) := by
    refine ⟨fits20_of_le (by rw [length_encodeGeneralKQuery, htot]; omega), fun v hv => ?_⟩
    rw [encodeGeneralKQuery_val] at hv
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_finRange, true_and] at hv
    rcases hv with (((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | hcat
    · exact fits20_of_le (by omega)
    · exact fits20_of_le (by omega)
    · split_ifs <;> exact fits20_of_le (by omega)
    · fin_cases i <;> exact fits20_of_le (by simp [S, witS0, witS1, witS2])
    · have hlt := mem_concatStrings_lt hchar hcat; exact fits20_of_le (by omega)
  have h00 : [0, 0] ∈ mawFamily S B := by
    rw [mem_mawFamily_iff]
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · fin_cases i
      · exact wit00_mem_maw_S0
      · exact wit00_mem_maw_S2
      · simp [B] at hi
    · fin_cases i
      · simp [B] at hi
      · simp [B] at hi
      · exact wit00_not_mem_maw_S1
  obtain ⟨ol, st, _, _, he, _, _, _, _, hmem⟩ :=
    hmain (c := 1) S B 2 2 hi0 ⟨0, by decide⟩ hchar hσ_pow 20 hfit
      (fits20_of_le (by omega)) hin
  exact ⟨r, prog, ol, st, hnw, hrf, he, (hmem [0, 0]).mpr ⟨h00, by decide⟩⟩

/-- **Non-vacuity witnesses for the OV reduction (`ov_reduction_nonempty_iff`)**:
Exhibits concrete non-trivial `d = 2` YES and NO instances of `Cslib.Complexity.OV` and their
corresponding nonempty and empty `mawFamily (ovStrings A B) (ovBitVec d)` sets. -/
theorem witness_ov_reduction_yes_no :
    let A_yes : List (List Bool) := [[true, false], [true, true]]
    let B_yes : List (List Bool) := [[false, true], [true, true]]
    let A_no : List (List Bool) := [[true, false], [true, true]]
    let B_no : List (List Bool) := [[true, false], [true, true]]
    OV.dim (A_yes, B_yes) = 2 ∧
      (A_yes, B_yes) ∈ Cslib.Complexity.OV ∧
      [ovLeft 0, ovPivot, ovRight 2 0] ∈
        mawFamily (ovStrings A_yes B_yes) (ovBitVec (OV.dim (A_yes, B_yes))) ∧
      OV.dim (A_no, B_no) = 2 ∧
      (A_no, B_no) ∉ Cslib.Complexity.OV ∧
      mawFamily (ovStrings A_no B_no) (ovBitVec (OV.dim (A_no, B_no))) = ∅ := by
  dsimp only
  let A_yes : List (List Bool) := [[true, false], [true, true]]
  let B_yes : List (List Bool) := [[false, true], [true, true]]
  let A_no : List (List Bool) := [[true, false], [true, true]]
  let B_no : List (List Bool) := [[true, false], [true, true]]
  have hdim_yes : OV.dim (A_yes, B_yes) = 2 := by decide
  have hdim_no : OV.dim (A_no, B_no) = 2 := by decide
  have hyes : (A_yes, B_yes) ∈ Cslib.Complexity.OV :=
    ⟨[true, false], by simp [A_yes], [false, true], by simp [B_yes], fun i => by
      cases i with
      | zero => exact Or.inr rfl
      | succ i' => cases i' <;> exact Or.inl rfl⟩
  have hno : (A_no, B_no) ∉ Cslib.Complexity.OV := by
    rintro ⟨a, ha, b, hb, horth⟩
    simp only [A_no, B_no, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      have h0 := horth 0 <;> simp at h0
  have hmem_yes : [ovLeft 0, ovPivot, ovRight 2 0] ∈
      mawFamily (ovStrings A_yes B_yes) (ovBitVec (OV.dim (A_yes, B_yes))) :=
    (ov_reduction_mem_maw_iff A_yes B_yes).mpr
      ⟨⟨0, by simp [A_yes]⟩, ⟨0, by simp [B_yes]⟩, rfl, fun i => by
        cases i with
        | zero => exact Or.inr rfl
        | succ i' => cases i' <;> exact Or.inl rfl⟩
  have hemp_no : mawFamily (ovStrings A_no B_no) (ovBitVec (OV.dim (A_no, B_no))) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    exact hno ((ov_reduction_nonempty_iff A_no B_no).mp ⟨x, hx⟩)
  exact ⟨hdim_yes, hyes, hmem_yes, hdim_no, hno, hemp_no⟩

/-- **Non-vacuity witness for the Section 6 disproof (`section6_algorithm_not_linear`)**:
Instantiates `section6_algorithm_not_linear` at `C = 1`, certifying a concrete valid 3-string
family with `MAW(𝒮_{100}) = ∅` whose Section 6 discarded comparisons strictly exceed `3 · n`. -/
theorem witness_section6_disproof :
    ∃ m : ℕ, 1 ≤ m ∧
      HasUniqueEndMarkers (sec6Family m) (sec6Seps m) ∧
      mawFamily (sec6BodyFamily m) ![true, false, false] = ∅ ∧
      totalLen (sec6Family m) * 3 < m * m := by
  obtain ⟨m, hm, hsep, _, hemp, _, hgt⟩ := section6_algorithm_not_linear 1
  exact ⟨m, hm, hsep, hemp, by simpa using hgt⟩

end

end Papers.arxiv_2307_01967

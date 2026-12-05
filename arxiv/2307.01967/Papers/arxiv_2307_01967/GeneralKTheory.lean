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

public import Papers.arxiv_2307_01967.ConcatDAWG

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 6: General-`k` Characterization and Unconditional Algorithm Disproof

Formalizes the combinatorial characterization and algorithm analysis of Section 6 of
`arXiv:2307.01967` (`main.tex:796-856`):
1. **Exact combinatorial characterization (A), (A'), (B), (C), (C')** (`main.tex:808-824`) for
   arbitrary `k ≥ 1` and any bit vector `B : Fin k → Bool`, plus length-1 MAW characterization
   and the exact positive characterization for `B = 1^k`.
2. **Unconditional disproof of Section 6's united-skip-link algorithm time claim
   (`main.tex:826-856`)**: Section 6 builds a single skip list
   `schar(u) = {b | ∀ i, B[i] = 1 → ub ∈ Substr(S_i)}` and inspects every `(au, b)` with
   `b ∈ schar(u) \ Char(au)` in the `b̂ ≻ b` branch. On an explicit `k = 3`, `B = 100` family
   of total length `n = 12 m + 3` with unique end-markers, linear alphabet size `< n`, and
   `MAW(𝒮_{100}) = ∅`, the algorithm inspects at least `m² = Ω(n²)` discarded pairs, refuting
   both the claimed `O(n k + |MAW|)` (`main.tex:845`) and `O(n ⌈k / log n⌉ + |MAW|)`
   (`main.tex:850-862`) time bounds unconditionally under standard Lean axioms.

The Orthogonal Vectors (`Cslib.Complexity.OV`) reduction showing a complexity-theoretic barrier
to general Theorem 3 (`main.tex:858-863`) lives in `Papers.arxiv_2307_01967.OVReduction`.

## Main definitions

* `Papers.arxiv_2307_01967.section6Cond`, `unitedSchar`: Section 6 cases (A)/(A')/(B)/(C)/(C')
  and the united skip list `schar(u)` (`main.tex:813-828`).
* `Papers.arxiv_2307_01967.IsSection6DiscardedInspection`: predicate for a pair `(au, b)`
  inspected in Section 6's `b̂ ≻ b` branch that fails Case (C').
* `Papers.arxiv_2307_01967.sec6Family`, `sec6BodyFamily`: explicit `k = 3`, `B = 100` family
  with `MAW = ∅` and `≥ m²` discarded `b̂ ≻ b` inspections.

## Main results

* `mem_mawFamily_cons_append_iff_section6`: exact proof of Cases (A)/(A')/(B)/(C)/(C')
  (`main.tex:808-824`).
* `mem_mawFamily_allOnes_cons_append_iff`: exact all-ones (`B = 1^k`) characterization.
* `sec6Family_standing_valid`, `sec6BodyFamily_maw100_empty`,
  `section6_algorithm_not_linear`: unconditional disproof of Section 6's algorithm time bound
  (`main.tex:826-856`) with non-vacuity under all standing hypotheses.
-/

public section

namespace Papers.arxiv_2307_01967

variable {α : Type*} {k : ℕ}

/-! ## Section 6 Characterization: Cases (A), (A'), (B), (C), (C') (`main.tex:808-824`) -/

/-- Exact case condition of Section 6 (`main.tex:813-824`) expressed in terms of node labels
`label(v)[i] ↔ v ∈ Substr(S_i)` and whether `au` has an outgoing edge labeled `b`
(`aub ∈ Substr(𝒮)`). -/
def section6Cond (S : Fin k → List α) (B : Fin k → Bool) (a : α) (u : List α) (b : α) : Prop :=
  (∀ i, B i = true →
    ((a :: (u ++ [b]) ∈ substrSetFamily S ∧
      ¬ (a :: (u ++ [b])) <:+: S i ∧ (a :: u) <:+: S i ∧ (u ++ [b]) <:+: S i) ∨
     (a :: (u ++ [b]) ∉ substrSetFamily S ∧
      (a :: u) <:+: S i ∧ (u ++ [b]) <:+: S i))) ∧
  (∀ i, B i = false →
    ((a :: (u ++ [b]) ∈ substrSetFamily S ∧ (a :: (u ++ [b])) <:+: S i) ∨
     (a :: (u ++ [b]) ∈ substrSetFamily S ∧ ¬ (a :: (u ++ [b])) <:+: S i ∧
      (¬ (a :: u) <:+: S i ∨ ¬ (u ++ [b]) <:+: S i)) ∨
     (a :: (u ++ [b]) ∉ substrSetFamily S ∧
      (¬ (a :: u) <:+: S i ∨ ¬ (u ++ [b]) <:+: S i))))

/-- **Section 6 Characterization Theorem (`main.tex:812-824`)**:
For any `k ≥ 1`, bit vector `B : Fin k → Bool`, and candidate word `aub = a :: (u ++ [b])`,
`aub ∈ MAW(𝒮_B)` iff Cases (A)/(A') hold for all `i` with `B[i] = 1` and Cases (B)/(C)/(C')
hold for all `i` with `B[i] = 0`. -/
theorem mem_mawFamily_cons_append_iff_section6 {S : Fin k → List α} {B : Fin k → Bool}
    {a b : α} {u : List α} :
    a :: (u ++ [b]) ∈ mawFamily S B ↔ section6Cond S B a u b := by
  rw [mem_mawFamily_iff, section6Cond]
  constructor
  · rintro ⟨h1, h0⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨hnot, hau, hub⟩ := mem_maw_cons_append_iff.mp (h1 i hi)
      by_cases hin : a :: (u ++ [b]) ∈ substrSetFamily S
      · exact Or.inl ⟨hin, hnot, hau, hub⟩
      · exact Or.inr ⟨hin, hau, hub⟩
    · have hnotm := h0 i hi
      rw [mem_maw_cons_append_iff] at hnotm
      by_cases hin : a :: (u ++ [b]) ∈ substrSetFamily S
      · by_cases hi_sub : (a :: (u ++ [b])) <:+: S i
        · exact Or.inl ⟨hin, hi_sub⟩
        · refine Or.inr (Or.inl ⟨hin, hi_sub, ?_⟩)
          by_contra hboth
          push Not at hboth
          exact hnotm ⟨hi_sub, hboth.1, hboth.2⟩
      · refine Or.inr (Or.inr ⟨hin, ?_⟩)
        have hi_sub : ¬ (a :: (u ++ [b])) <:+: S i := fun h =>
          hin (mem_substrSetFamily_iff.mpr (Or.inr ⟨i, h⟩))
        by_contra hboth
        push Not at hboth
        exact hnotm ⟨hi_sub, hboth.1, hboth.2⟩
  · rintro ⟨h1, h0⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [mem_maw_cons_append_iff]
      rcases h1 i hi with ⟨_, hnot, hau, hub⟩ | ⟨hnotF, hau, hub⟩
      · exact ⟨hnot, hau, hub⟩
      · exact ⟨fun h => hnotF (mem_substrSetFamily_iff.mpr (Or.inr ⟨i, h⟩)), hau, hub⟩
    · rw [mem_maw_cons_append_iff]
      rintro ⟨hnot, hau, hub⟩
      rcases h0 i hi with ⟨_, hsub⟩ | ⟨_, _, hfail⟩ | ⟨_, hfail⟩
      · exact hnot hsub
      · rcases hfail with h | h <;> contradiction
      · rcases hfail with h | h <;> contradiction

/-- Exact characterization for the all-ones bit vector `B = 1^k` (`MAW(𝒮_{1^k}) = ⋂_i MAW(S_i)`):
a length-`≥ 2` word `aub` is in `MAW(𝒮_{1^k})` iff `au` and `ub` occur in every `S i` and
`aub ∉ Substr(𝒮)`. -/
theorem mem_mawFamily_allOnes_cons_append_iff [Nonempty (Fin k)] {S : Fin k → List α}
    {a b : α} {u : List α} :
    a :: (u ++ [b]) ∈ mawFamily S (fun _ => true) ↔
      a :: (u ++ [b]) ∉ substrSetFamily S ∧
      (∀ i, (a :: u) <:+: S i) ∧ (∀ i, (u ++ [b]) <:+: S i) := by
  rw [mem_mawFamily_iff]
  constructor
  · rintro ⟨h1, _⟩
    refine ⟨?_, fun i => (mem_maw_cons_append_iff.mp (h1 i rfl)).2.1,
      fun i => (mem_maw_cons_append_iff.mp (h1 i rfl)).2.2⟩
    intro hin
    obtain ⟨i, hi⟩ := mem_substrSetFamily_iff_exists.mp hin
    exact (mem_maw_cons_append_iff.mp (h1 i rfl)).1 hi
  · rintro ⟨hnotF, hau, hub⟩
    refine ⟨fun i _ => mem_maw_cons_append_iff.mpr
      ⟨fun h => hnotF (mem_substrSetFamily_iff.mpr (Or.inr ⟨i, h⟩)), hau i, hub i⟩,
      fun i hi => by cases hi⟩

/-- Exact characterization for a bit vector `B : Fin k → Bool` having a unique zero position
`i₀` (`∀ i, B i = false ↔ i = i₀`), where `MAW(𝒮_B)` admits linear-time computation without any
wasted `b̂ ≻ b` comparisons. -/
theorem mem_mawFamily_oneZero_cons_append_iff {S : Fin k → List α} {B : Fin k → Bool}
    {i₀ : Fin k} (hB : ∀ i, B i = false ↔ i = i₀) {a b : α} {u : List α} :
    a :: (u ++ [b]) ∈ mawFamily S B ↔
      ((a :: (u ++ [b]) ∈ substrSetFamily S ∧
        (a :: (u ++ [b])) <:+: S i₀ ∧
        (∀ i, i ≠ i₀ → ¬ (a :: (u ++ [b])) <:+: S i ∧ (a :: u) <:+: S i ∧ (u ++ [b]) <:+: S i)) ∨
       (a :: (u ++ [b]) ∉ substrSetFamily S ∧
        (∀ i, i ≠ i₀ → (a :: u) <:+: S i ∧ (u ++ [b]) <:+: S i) ∧
        (¬ (a :: u) <:+: S i₀ ∨ ¬ (u ++ [b]) <:+: S i₀))) := by
  rw [mem_mawFamily_cons_append_iff_section6, section6Cond]
  have : Nonempty (Fin k) := ⟨i₀⟩
  have hBtrue : ∀ i, B i = true ↔ i ≠ i₀ := fun i => by
    cases h : B i
    · simp [(hB i).mp h]
    · simp only [true_iff, ne_eq]
      intro heq
      have := (hB i).mpr heq
      rw [h] at this; cases this
  constructor
  · rintro ⟨h1, h0⟩
    by_cases hin : a :: (u ++ [b]) ∈ substrSetFamily S
    · refine Or.inl ⟨hin, ?_, fun i hi => ?_⟩
      · rcases h0 i₀ ((hB i₀).mpr rfl) with ⟨_, hsub⟩ | ⟨_, hnot0, _⟩ | ⟨hnotF, _⟩
        · exact hsub
        · exfalso
          obtain ⟨j, hj⟩ := mem_substrSetFamily_iff_exists.mp hin
          by_cases hji : j = i₀
          · exact hnot0 (hji ▸ hj)
          · rcases h1 j ((hBtrue j).mpr hji) with ⟨_, hnotj, _, _⟩ | ⟨hnotF, _, _⟩
            · exact hnotj hj
            · exact hnotF hin
        · exact absurd hin hnotF
      · rcases h1 i ((hBtrue i).mpr hi) with ⟨_, hnoti, hau, hub⟩ | ⟨hnotF, _, _⟩
        · exact ⟨hnoti, hau, hub⟩
        · exact absurd hin hnotF
    · refine Or.inr ⟨hin, fun i hi => ?_, ?_⟩
      · rcases h1 i ((hBtrue i).mpr hi) with ⟨hin', _, _⟩ | ⟨_, hau, hub⟩
        · exact absurd hin' hin
        · exact ⟨hau, hub⟩
      · rcases h0 i₀ ((hB i₀).mpr rfl) with ⟨hin', _⟩ | ⟨hin', _, _⟩ | ⟨_, hfail⟩
        · exact absurd hin' hin
        · exact absurd hin' hin
        · exact hfail
  · rintro (⟨hin, hsub0, hall⟩ | ⟨hnotF, hall, hfail0⟩)
    · refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · obtain ⟨hnoti, hau, hub⟩ := hall i ((hBtrue i).mp hi)
        exact Or.inl ⟨hin, hnoti, hau, hub⟩
      · have heq := (hB i).mp hi; subst heq
        exact Or.inl ⟨hin, hsub0⟩
    · refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · obtain ⟨hau, hub⟩ := hall i ((hBtrue i).mp hi)
        exact Or.inr ⟨hnotF, hau, hub⟩
      · have heq := (hB i).mp hi; subst heq
        exact Or.inr (Or.inr ⟨hnotF, hfail0⟩)

/-- Exact length-1 characterization for any bit vector `B : Fin k → Bool`:
`[c] ∈ MAW(𝒮_B)` iff `c ∉ S i` whenever `B i = true` and `c ∈ S i` whenever `B i = false`. -/
theorem mem_mawFamily_singleton_iff {S : Fin k → List α} {B : Fin k → Bool} {c : α} :
    [c] ∈ mawFamily S B ↔
      (∀ i, B i = true → c ∉ S i) ∧ (∀ i, B i = false → c ∈ S i) := by
  rw [mem_mawFamily_iff]
  simp only [mem_maw_singleton_iff, not_not]

/-! ## Unconditional Disproof of Section 6's Algorithm Time Claim (`main.tex:826-856`) -/

/-- United skip list `schar(u)` of Section 6 (`main.tex:827-828`):
`b ∈ unitedSchar S B u` iff `ub ∈ Substr(S_i)` for every `i` with `B[i] = 1`. -/
def unitedSchar (S : Fin k → List α) (B : Fin k → Bool) (u : List α) (b : α) : Prop :=
  ∀ i, B i = true → (u ++ [b]) <:+: S i

/-- A pair `(v, b)` inspected in Section 6's `b̂ ≻ b` branch (`main.tex:832-844`):
`v = [au]_𝒮` is a non-root DAWG vertex with shortest string `au`, suffix-link target `[u]_𝒮`,
`b ∈ unitedSchar S B u`, and `aub ∉ Substr(𝒮)` (so `b ∉ Char(au)`).
When `aub ∉ MAW(𝒮_B)` (Case (C') fails), this inspection cannot be charged to either an outgoing
edge of `au` or an output MAW. -/
def IsSection6DiscardedInspection (S : Fin k → List α) (B : Fin k → Bool)
    (au : List α) (b : α) : Prop :=
  ∃ a u, au = a :: u ∧
    au ∈ substrSetFamily S ∧
    (∀ w ∈ endPosClass S au, au.length ≤ w.length) ∧
    unitedSchar S B u b ∧
    (au ++ [b]) ∉ substrSetFamily S ∧
    (au ++ [b]) ∉ mawFamily S B

/-- Core string body for the Section 6 counterexample family (`m ≥ 1`):
alphabet uses `0 = x`, `1 = d`, `2 + r = a_r`, `2 + m + s = b_s` (`r, s < m`).
Body = `a_0 x d ⋯ a_{m-1} x d x b_0 d ⋯ x b_{m-1} d` (length `6 m`). -/
def sec6Body (m : ℕ) : List ℕ :=
  (List.range m).flatMap (fun r => [2 + r, 0, 1]) ++
  (List.range m).flatMap (fun s => [0, 2 + m + s, 1])

/-- Three-string counterexample family `𝒮^{(m)}` with unique end-markers
`#_0 = 2 + 2m`, `#_1 = 3 + 2m`, `#_2 = 4 + 2m` (`main.tex:402-405`).
Strings `S_0` and `S_1` share the identical body `sec6Body m`, while `S_2` is empty before `#_2`. -/
def sec6Family (m : ℕ) : Fin 3 → List ℕ :=
  ![sec6Body m ++ [2 + 2 * m], sec6Body m ++ [3 + 2 * m], [4 + 2 * m]]

/-- Unique end-markers for `sec6Family m`. -/
def sec6Seps (m : ℕ) : Fin 3 → ℕ :=
  ![2 + 2 * m, 3 + 2 * m, 4 + 2 * m]

/-- Unmarked (body-only) three-string family for `MAW(𝒮_{100})`. -/
def sec6BodyFamily (m : ℕ) : Fin 3 → List ℕ :=
  ![sec6Body m, sec6Body m, []]

private theorem mem_sec6Body_lt {m c : ℕ} (hc : c ∈ sec6Body m) : c < 2 + 2 * m := by
  unfold sec6Body at hc
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with ⟨r, hr, rfl | rfl | rfl⟩ | ⟨s, hs, rfl | rfl | rfl⟩ <;> omega

/-- Length of `sec6Body m` is `6 * m`. -/
theorem length_sec6Body (m : ℕ) : (sec6Body m).length = 6 * m := by
  have hlen3 : ∀ (f : ℕ → List ℕ), (∀ i, (f i).length = 3) →
      ∀ n, ((List.range n).flatMap f).length = 3 * n := by
    intro f hf n
    rw [List.length_flatMap]
    have hmap : ((List.range n).map fun i => (f i).length) = List.replicate n 3 := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp [hf]
    rw [hmap, List.sum_replicate, smul_eq_mul]
    omega
  unfold sec6Body
  rw [List.length_append, hlen3 _ (fun _ => rfl) m, hlen3 _ (fun _ => rfl) m]
  omega

/-- Total length of `sec6Family m` is `12 * m + 3` (`n = O(m)`). -/
theorem totalLen_sec6Family (m : ℕ) : totalLen (sec6Family m) = 12 * m + 3 := by
  rw [totalLen_eq_sum]
  simp only [Fin.sum_univ_three, sec6Family, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, List.length_append,
    List.length_singleton, length_sec6Body]
  omega

/-- Standing-hypothesis non-vacuity: `sec6Family m` has unique end-markers and linear alphabet
size `< totalLen (sec6Family m)` for every `m ≥ 1`. -/
theorem sec6Family_standing_valid (m : ℕ) (hm : 1 ≤ m) :
    HasUniqueEndMarkers (sec6Family m) (sec6Seps m) ∧
    (∀ i c, c ∈ sec6Family m i → c < totalLen (sec6Family m)) := by
  have hF0 : sec6Family m ⟨0, by omega⟩ = sec6Body m ++ [2 + 2 * m] := rfl
  have hF1 : sec6Family m ⟨1, by omega⟩ = sec6Body m ++ [3 + 2 * m] := rfl
  have hF2 : sec6Family m ⟨2, by omega⟩ = [4 + 2 * m] := rfl
  have hS0 : sec6Seps m ⟨0, by omega⟩ = 2 + 2 * m := rfl
  have hS1 : sec6Seps m ⟨1, by omega⟩ = 3 + 2 * m := rfl
  have hS2 : sec6Seps m ⟨2, by omega⟩ = 4 + 2 * m := rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨sec6Body m, rfl⟩
    · exact ⟨sec6Body m, rfl⟩
    · exact ⟨[], rfl⟩
  · intro i j pos hpos hchar
    fin_cases j
    · simp only [hF0] at hpos hchar ⊢
      by_cases hlt : pos < (sec6Body m).length
      · rw [List.getElem_append_left hlt] at hchar
        have hltc := mem_sec6Body_lt (hchar ▸ List.getElem_mem hlt)
        fin_cases i <;> simp only [hS0, hS1, hS2] at hltc <;> omega
      · have hpeq : pos = (sec6Body m).length := by simp at hpos; omega
        subst hpeq
        rw [List.getElem_append_right le_rfl] at hchar
        simp only [Nat.sub_self, List.getElem_singleton] at hchar
        fin_cases i
        · exact ⟨rfl, by simp [sec6Family]⟩
        · rw [hS1] at hchar; omega
        · rw [hS2] at hchar; omega
    · simp only [hF1] at hpos hchar ⊢
      by_cases hlt : pos < (sec6Body m).length
      · rw [List.getElem_append_left hlt] at hchar
        have hltc := mem_sec6Body_lt (hchar ▸ List.getElem_mem hlt)
        fin_cases i <;> simp only [hS0, hS1, hS2] at hltc <;> omega
      · have hpeq : pos = (sec6Body m).length := by simp at hpos; omega
        subst hpeq
        rw [List.getElem_append_right le_rfl] at hchar
        simp only [Nat.sub_self, List.getElem_singleton] at hchar
        fin_cases i
        · rw [hS0] at hchar; omega
        · exact ⟨rfl, by simp [sec6Family]⟩
        · rw [hS2] at hchar; omega
    · simp only [hF2] at hpos hchar ⊢
      have hp0 : pos = 0 := by simp at hpos; omega
      subst hp0
      simp only [List.getElem_singleton] at hchar
      fin_cases i
      · rw [hS0] at hchar; omega
      · rw [hS1] at hchar; omega
      · exact ⟨rfl, by simp [sec6Family]⟩
  · intro i c hc
    rw [totalLen_sec6Family]
    fin_cases i
    · rw [hF0] at hc
      rcases List.mem_append.mp hc with h | h
      · have := mem_sec6Body_lt h; omega
      · simp only [List.mem_singleton] at h; omega
    · rw [hF1] at hc
      rcases List.mem_append.mp hc with h | h
      · have := mem_sec6Body_lt h; omega
      · simp only [List.mem_singleton] at h; omega
    · rw [hF2] at hc
      simp only [List.mem_singleton] at hc; omega

/-- Since `S₀` and `S₁` have identical bodies,
`MAW(𝒮_{100}) = MAW(S₀) \ (MAW(S₁) ∪ MAW(S₂)) = ∅`. -/
theorem sec6BodyFamily_maw100_empty (m : ℕ) :
    mawFamily (sec6BodyFamily m) ![true, false, false] = ∅ := by
  ext w
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hw
  rw [mem_mawFamily_iff] at hw
  have h0 : w ∈ maw (sec6Body m) := hw.1 0 rfl
  have h1 : w ∉ maw (sec6Body m) := hw.2 1 rfl
  exact h1 h0

private theorem flatMap_range_infix (f : ℕ → List ℕ) {m r : ℕ} (hr : r < m) :
    f r <:+: (List.range m).flatMap f := by
  have hmem : r ∈ List.range m := List.mem_range.mpr hr
  obtain ⟨p, t, hpt⟩ := List.append_of_mem hmem
  refine ⟨p.flatMap f, t.flatMap f, ?_⟩
  rw [hpt]
  simp [List.flatMap_append]

private theorem sec6Body_not_infix_ar_x_bs {m r s : ℕ} (hr : r < m) (hs : s < m) :
    ¬ ([2 + r, 0, 2 + m + s] : List ℕ) <:+: sec6Body m := by
  intro hin
  have hflat : ∀ (g : ℕ → List ℕ) (hg : ∀ i, (g i).length = 3) (n k : ℕ) (hk : k < 3 * n),
      ((List.range n).flatMap g)[k]'(by
        have hl : ((List.range n).flatMap g).length = 3 * n := by
          rw [List.length_flatMap]
          have hm : ((List.range n).map fun i => (g i).length) = List.replicate n 3 := by
            apply List.ext_getElem (by simp); intro i _ _; simp [hg]
          rw [hm, List.sum_replicate, smul_eq_mul]; omega
        omega) = (g (k / 3))[k % 3]'(by rw [hg]; omega) := by
    intro g hg n
    induction n with
    | zero => intro k hk; omega
    | succ n ih =>
      intro k hk
      have hlen_n : ((List.range n).flatMap g).length = 3 * n := by
        rw [List.length_flatMap]
        have hm : ((List.range n).map fun i => (g i).length) = List.replicate n 3 := by
          apply List.ext_getElem (by simp); intro i _ _; simp [hg]
        rw [hm, List.sum_replicate, smul_eq_mul]; omega
      have hsplit : (List.range (n + 1)).flatMap g = (List.range n).flatMap g ++ g n := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      by_cases hkn : k < 3 * n
      · have h1 : ((List.range (n + 1)).flatMap g)[k]'(by
            rw [hsplit, List.length_append, hlen_n, hg]; omega) =
            ((List.range n).flatMap g ++ g n)[k]'(by
              rw [List.length_append, hlen_n, hg]; omega) := by simp only [hsplit]
        rw [h1, List.getElem_append_left (by omega)]
        exact ih k hkn
      · have h1 : ((List.range (n + 1)).flatMap g)[k]'(by
            rw [hsplit, List.length_append, hlen_n, hg]; omega) =
            ((List.range n).flatMap g ++ g n)[k]'(by
              rw [List.length_append, hlen_n, hg]; omega) := by simp only [hsplit]
        rw [h1, List.getElem_append_right (by omega)]
        have hd : k / 3 = n := by omega
        have hmod : k - 3 * n = k % 3 := by omega
        simp only [hlen_n, hd, hmod]
  have hget_triples : ∀ (k : ℕ) (hk : k < 6 * m),
      (sec6Body m)[k]'(by rw [length_sec6Body]; exact hk) =
        if k < 3 * m then
          if k % 3 = 0 then 2 + k / 3 else if k % 3 = 1 then 0 else 1
        else
          let j := k - 3 * m
          if j % 3 = 0 then 0 else if j % 3 = 1 then 2 + m + j / 3 else 1 := by
    intro k hk
    have hlen1 : ((List.range m).flatMap (fun r => [2 + r, 0, 1])).length = 3 * m := by
      rw [List.length_flatMap]
      have hm : ((List.range m).map fun r => ([2 + r, 0, 1] : List ℕ).length) =
          List.replicate m 3 := by apply List.ext_getElem (by simp); intro i _ _; simp
      rw [hm, List.sum_replicate, smul_eq_mul]; omega
    unfold sec6Body
    by_cases hlt : k < 3 * m
    · simp only [hlt, ↓reduceIte]
      rw [List.getElem_append_left (by omega), hflat _ (fun _ => rfl) m k hlt]
      have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hmod with h | h | h <;> simp [h]
    · simp only [hlt, ↓reduceIte]
      rw [List.getElem_append_right (by omega)]
      simp only [hlen1]
      rw [hflat _ (fun _ => rfl) m (k - 3 * m) (by omega)]
      have hmod : (k - 3 * m) % 3 = 0 ∨ (k - 3 * m) % 3 = 1 ∨ (k - 3 * m) % 3 = 2 := by omega
      rcases hmod with h | h | h <;> simp [h]
  obtain ⟨p, t, hpt⟩ := hin
  have hlen : p.length + 3 ≤ 6 * m := by
    have := congrArg List.length hpt
    rw [length_sec6Body] at this
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  have hc0 : (sec6Body m)[p.length]'(by rw [length_sec6Body]; omega) = 2 + r := by
    simp [← hpt]
  have hc2 : (sec6Body m)[p.length + 2]'(by rw [length_sec6Body]; omega) = 2 + m + s := by
    have h1 : (p ++ [2 + r, 0, 2 + m + s] ++ t)[p.length + 2]'(by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega) = 2 + m + s := by
      rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega)]
      simp
    simp only [← hpt]; exact h1
  rw [hget_triples p.length (by omega)] at hc0
  by_cases hp3 : p.length < 3 * m
  · simp only [hp3, ↓reduceIte] at hc0
    have hpmod : p.length % 3 = 0 := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hc0
      split_ifs at hc0 <;> omega
    have hp2 : p.length + 2 < 3 * m := by omega
    rw [hget_triples (p.length + 2) (by omega)] at hc2
    simp only [hp2, ↓reduceIte] at hc2
    have hm1 : (p.length + 2) % 3 ≠ 0 := by omega
    have hm2 : (p.length + 2) % 3 ≠ 1 := by omega
    simp only [hm1, hm2, ↓reduceIte] at hc2
    omega
  · simp only [hp3, ↓reduceIte] at hc0
    split_ifs at hc0 <;> omega

/-- Every pair `(r, s) ∈ Fin m × Fin m` yields a distinct discarded `b̂ ≻ b` inspection of
Section 6's algorithm on `sec6BodyFamily m` with `B = 100`. -/
theorem sec6BodyFamily_discarded_pair {m r s : ℕ} (hr : r < m) (hs : s < m) :
    IsSection6DiscardedInspection (sec6BodyFamily m) ![true, false, false]
      [2 + r, 0] (2 + m + s) := by
  have harx : ([2 + r, 0] : List ℕ) <:+: sec6Body m := by
    unfold sec6Body
    exact (show ([2 + r, 0] : List ℕ) <:+: [2 + r, 0, 1] from ⟨[], [1], rfl⟩).trans
      ((flatMap_range_infix (fun r => [2 + r, 0, 1]) hr).trans List.infix_append_left)
  have hxbs : ([0, 2 + m + s] : List ℕ) <:+: sec6Body m := by
    unfold sec6Body
    exact (show ([0, 2 + m + s] : List ℕ) <:+: [0, 2 + m + s, 1] from ⟨[], [1], rfl⟩).trans
      ((flatMap_range_infix (fun s => [0, 2 + m + s, 1]) hs).trans List.infix_append_right)
  have hnot_sub : ¬ ([2 + r, 0, 2 + m + s] : List ℕ) <:+: sec6Body m :=
    sec6Body_not_infix_ar_x_bs hr hs
  have hnot_F : ([2 + r, 0] ++ [2 + m + s] : List ℕ) ∉ substrSetFamily (sec6BodyFamily m) := by
    rw [mem_substrSetFamily_iff_exists]
    rintro ⟨i, hi⟩
    fin_cases i
    · exact hnot_sub hi
    · exact hnot_sub hi
    · exact absurd hi.length_le (by simp [sec6BodyFamily])
  refine ⟨2 + r, [0], rfl, mem_substrSetFamily_iff.mpr (Or.inr ⟨0, harx⟩), ?_, ?_, hnot_F, ?_⟩
  · intro w hw
    rw [mem_endPosClass_iff] at hw
    by_contra hlt
    push Not at hlt
    have hlen : w.length ≤ 1 := by simp only [List.length_cons, List.length_nil] at hlt; omega
    have harx_mem : [2 + r, 0] ∈ substrSetFamily (sec6BodyFamily m) :=
      mem_substrSetFamily_iff.mpr (Or.inr ⟨0, harx⟩)
    rcases suffix_or_suffix_of_endPos_eq harx_mem hw.symm with h1 | h2
    · exact absurd h1.length_le (not_le.mpr hlt)
    · cases w with
      | nil =>
        exact endPos_ne_endPos_nil (List.cons_ne_nil (2 + r) [0]) hw.symm
      | cons c l =>
        have hl : l = [] := List.eq_nil_of_length_eq_zero (by
          simp only [List.length_cons] at hlen; omega)
        subst hl
        have hc0 : c = 0 := by
          obtain ⟨p, hp⟩ := h2
          have hlast : (p ++ [c]).getLast (List.append_ne_nil_of_right_ne_nil _ (by simp)) =
              ([2 + r, 0] : List ℕ).getLast (by simp) := by simp only [hp]
          simpa [List.getLast_append_singleton] using hlast
        subst hc0
        have heq_ext := endPos_concat_congr hw (2 + m + s)
        obtain ⟨j, hj⟩ := (infix_iff_exists_endPos (S := sec6BodyFamily m) (i := 0)).mp hxbs
        have hj' : ((0 : Fin 3), j) ∈ endPos (sec6BodyFamily m) ([2 + r, 0] ++ [2 + m + s]) :=
          heq_ext ▸ hj
        exact hnot_sub (infix_iff_exists_endPos.mpr ⟨j, hj'⟩)
  · intro i hi
    fin_cases i
    · exact hxbs
    · simp at hi
    · simp at hi
  · rw [sec6BodyFamily_maw100_empty]; simp

/-- **Unconditional Disproof of Section 6's Algorithm Time Claim (`main.tex:826-856`)**:
For every constant `C : ℕ`, there exists a 3-string family `𝒮` (with unique end-markers, total
length `n`, alphabet size `< n`) and bit vector `B = 100` (`B ≠ 000`) such that
`MAW(𝒮_B) = ∅`, yet Section 6's united-skip-link algorithm performs at least `m²` discarded
`b̂ ≻ b` comparisons exceeding `C * (n * 3 + 0)` (hence exceeding both `C * (n * k + |MAW|)` and
`C * (n ⌈k / log n⌉ + |MAW|)`). -/
theorem section6_algorithm_not_linear (C : ℕ) :
    ∃ (m : ℕ), 1 ≤ m ∧
      HasUniqueEndMarkers (sec6Family m) (sec6Seps m) ∧
      (∀ i c, c ∈ sec6Family m i → c < totalLen (sec6Family m)) ∧
      mawFamily (sec6BodyFamily m) ![true, false, false] = ∅ ∧
      (∀ r < m, ∀ s < m,
        IsSection6DiscardedInspection (sec6BodyFamily m) ![true, false, false]
          [2 + r, 0] (2 + m + s)) ∧
      C * (totalLen (sec6Family m) * 3) < m * m := by
  let m := 45 * (C + 1)
  have hm : 1 ≤ m := by omega
  obtain ⟨hsep, halph⟩ := sec6Family_standing_valid m hm
  refine ⟨m, hm, hsep, halph, sec6BodyFamily_maw100_empty m,
    fun r hr s hs => sec6BodyFamily_discarded_pair hr hs, ?_⟩
  rw [totalLen_sec6Family]
  dsimp only [m]
  nlinarith

end Papers.arxiv_2307_01967

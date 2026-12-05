module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jovial Cheukam-Ngouonou, Ramiz Gindullin,
   Nicolas Beldiceanu, Rémi Douence, Claude-Guy Quimper, "Proving Conjectures Acquired by
   Composing Multiple Biases", arXiv:2312.08990 (v1), https://arxiv.org/abs/2312.08990. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Components
public import Mathlib.Data.Rat.Floor

/-!
# Digraph Component Bounds (Conjectures 1–4)

Formalizes Section 2 of Cheukam-Ngouonou et al. (`arXiv:2312.08990v1`),
proving four sharp structural lower bounds relating the number of vertices `v`, weakly connected
components `c`, strongly connected components `s`, minimum and maximum weakly connected component
sizes `\underline{c}`, `\overline{c}`, and minimum and maximum strongly connected component sizes
`\underline{s}`, `\overline{s}` of a finite directed graph `D : Digraph V`, together with the
complete disjoint case decompositions of Tables 1–3.

## Main declarations

- `vertexCount`, `wccCount`, `sccCount`, `minWCCSize`, `maxWCCSize`, `minSCCSize`, `maxSCCSize`,
  `iverson`
- `conj1Cond1`, `conj1Cond2`, `conj1Cond3`, `not_conj1_case_111`,
  `conjecture1_case1`–`conjecture1_case7`, `conjecture1`
- `conjecture2`
- `conj3Cond1`, `conj3Cond2`, `not_conj3_case_10`, `not_conj3_case_01`,
  `conjecture3_case1`, `conjecture3_case2`, `conjecture3`
- `conj4Cond1`, `conj4Cond2`, `conjecture4_case1`–`conjecture4_case3`, `conjecture4`

## Source correspondence

- `main.tex`:
  - Notations (`[e]` Iverson bracket): `iverson`.
  - Conjecture 1, conditions
    `\ding{172}`–`\ding{174}`, and Table 1: `conj1Cond1`, `conj1Cond2`,
    `conj1Cond3`, `not_conj1_case_111`, `conjecture1_case1`–`conjecture1_case7`, `conjecture1`.
  - Conjecture 2: `conjecture2`.
  - Conjecture 3, conditions
    `\ding{175}`–`\ding{176}`, and Table 2: `conj3Cond1`, `conj3Cond2`,
    `not_conj3_case_10`, `not_conj3_case_01`, `conjecture3_case1`, `conjecture3_case2`,
    `conjecture3`.
  - Conjecture 4, conditions
    `\ding{177}`–`\ding{178}`, and Table 3: `conj4Cond1`, `conj4Cond2`,
    `conjecture4_case1`–`conjecture4_case3`, `conjecture4`.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2312_08990

section Invariants

/-- Iverson bracket `[P]`, defined as `1` if `P` holds and `0` otherwise. -/
def iverson (P : Prop) [Decidable P] : ℕ := if P then 1 else 0

lemma iverson_def (P : Prop) [Decidable P] : iverson P = if P then 1 else 0 := rfl

@[simp] theorem iverson_pos {P : Prop} [Decidable P] (h : P) : iverson P = 1 :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn

@[simp] theorem iverson_neg {P : Prop} [Decidable P] (h : ¬ P) : iverson P = 0 :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h

theorem iverson_le_one (P : Prop) [Decidable P] : iverson P ≤ 1 := by
  unfold iverson; split_ifs <;> omega

/-- Number of vertices `v` of a finite vertex type `V`. -/
def vertexCount (V : Type*) [Fintype V] : ℕ := Fintype.card V

variable {V : Type*} [Fintype V]

/-- Finite set of all weakly connected components of `D`. -/
noncomputable def wccFinset (D : Digraph V) : Finset D.WCC := by
  classical exact Finset.univ.image D.toWCC

lemma wccFinset_def (D : Digraph V) :
    wccFinset D = @Finset.image V D.WCC (Classical.decEq D.WCC) D.toWCC Finset.univ := rfl

/-- Finite set of all strongly connected components of `D`. -/
noncomputable def sccFinset (D : Digraph V) : Finset D.SCC := by
  classical exact Finset.univ.image D.toSCC

lemma sccFinset_def (D : Digraph V) :
    sccFinset D = @Finset.image V D.SCC (Classical.decEq D.SCC) D.toSCC Finset.univ := rfl

/-- Number of weakly connected components `c` of `D`. -/
noncomputable def wccCount (D : Digraph V) : ℕ := (wccFinset D).card

lemma wccCount_def (D : Digraph V) : wccCount D = (wccFinset D).card := rfl

/-- Number of strongly connected components `s` of `D`. -/
noncomputable def sccCount (D : Digraph V) : ℕ := (sccFinset D).card

lemma sccCount_def (D : Digraph V) : sccCount D = (sccFinset D).card := rfl

/-- Smallest number of vertices `\underline{c}` in a weakly connected component of `D`
(defaulting to `0` when `V` is empty). -/
noncomputable def minWCCSize (D : Digraph V) : ℕ :=
  if h : (wccFinset D).Nonempty then (wccFinset D).inf' h (fun W : D.WCC ↦ W.finset.card) else 0

lemma minWCCSize_def (D : Digraph V) :
    minWCCSize D =
      if h : (wccFinset D).Nonempty then (wccFinset D).inf' h (fun W : D.WCC ↦ W.finset.card)
      else 0 := rfl

/-- Greatest number of vertices `\overline{c}` in a weakly connected component of `D`
(defaulting to `0` when `V` is empty). -/
noncomputable def maxWCCSize (D : Digraph V) : ℕ :=
  (wccFinset D).sup (fun W : D.WCC ↦ W.finset.card)

lemma maxWCCSize_def (D : Digraph V) :
    maxWCCSize D = (wccFinset D).sup (fun W : D.WCC ↦ W.finset.card) := rfl

/-- Smallest number of vertices `\underline{s}` in a strongly connected component of `D`
(defaulting to `0` when `V` is empty). -/
noncomputable def minSCCSize (D : Digraph V) : ℕ :=
  if h : (sccFinset D).Nonempty then (sccFinset D).inf' h (fun C : D.SCC ↦ C.finset.card) else 0

lemma minSCCSize_def (D : Digraph V) :
    minSCCSize D =
      if h : (sccFinset D).Nonempty then (sccFinset D).inf' h (fun C : D.SCC ↦ C.finset.card)
      else 0 := rfl

/-- Maximum number of vertices `\overline{s}` in a strongly connected component of `D`
(defaulting to `0` when `V` is empty). -/
noncomputable def maxSCCSize (D : Digraph V) : ℕ :=
  (sccFinset D).sup (fun C : D.SCC ↦ C.finset.card)

lemma maxSCCSize_def (D : Digraph V) :
    maxSCCSize D = (sccFinset D).sup (fun C : D.SCC ↦ C.finset.card) := rfl

private lemma wccFinset_eq_empty [IsEmpty V] (D : Digraph V) : wccFinset D = ∅ := by
  classical
  simp [wccFinset]

private lemma sccFinset_eq_empty [IsEmpty V] (D : Digraph V) : sccFinset D = ∅ := by
  classical
  simp [sccFinset]

private lemma minWCCSize_of_isEmpty [IsEmpty V] (D : Digraph V) : minWCCSize D = 0 := by
  simp [minWCCSize, wccFinset_eq_empty]

private lemma maxWCCSize_of_isEmpty [IsEmpty V] (D : Digraph V) : maxWCCSize D = 0 := by
  simp [maxWCCSize, wccFinset_eq_empty]

private lemma minSCCSize_of_isEmpty [IsEmpty V] (D : Digraph V) : minSCCSize D = 0 := by
  simp [minSCCSize, sccFinset_eq_empty]

private lemma maxSCCSize_of_isEmpty [IsEmpty V] (D : Digraph V) : maxSCCSize D = 0 := by
  simp [maxSCCSize, sccFinset_eq_empty]

private lemma wccCount_of_isEmpty [IsEmpty V] (D : Digraph V) : wccCount D = 0 := by
  simp [wccCount, wccFinset_eq_empty]

private lemma sccCount_of_isEmpty [IsEmpty V] (D : Digraph V) : sccCount D = 0 := by
  simp [sccCount, sccFinset_eq_empty]

private lemma mem_wccFinset (D : Digraph V) (W : D.WCC) : W ∈ wccFinset D := by
  classical
  rw [wccFinset, Finset.mem_image]
  obtain ⟨v, rfl⟩ := D.toWCC_surjective W
  exact ⟨v, Finset.mem_univ v, rfl⟩

private lemma mem_sccFinset (D : Digraph V) (C : D.SCC) : C ∈ sccFinset D := by
  classical
  rw [sccFinset, Finset.mem_image]
  obtain ⟨v, rfl⟩ := D.toSCC_surjective C
  exact ⟨v, Finset.mem_univ v, rfl⟩

private lemma wccFinset_nonempty [Nonempty V] (D : Digraph V) : (wccFinset D).Nonempty := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨D.toWCC v, mem_wccFinset D _⟩

private lemma sccFinset_nonempty [Nonempty V] (D : Digraph V) : (sccFinset D).Nonempty := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨D.toSCC v, mem_sccFinset D _⟩

private lemma wccCount_pos [Nonempty V] (D : Digraph V) : 0 < wccCount D :=
  (wccFinset_nonempty D).card_pos

private lemma sccCount_pos [Nonempty V] (D : Digraph V) : 0 < sccCount D :=
  (sccFinset_nonempty D).card_pos

private lemma minWCCSize_le (D : Digraph V) (W : D.WCC) : minWCCSize D ≤ W.finset.card := by
  have hne : (wccFinset D).Nonempty := ⟨W, mem_wccFinset D W⟩
  rw [minWCCSize, dite_eq_left hne]
  exact Finset.inf'_le _ (mem_wccFinset D W)

private lemma card_le_maxWCCSize (D : Digraph V) (W : D.WCC) : W.finset.card ≤ maxWCCSize D :=
  Finset.le_sup (f := fun W : D.WCC ↦ W.finset.card) (mem_wccFinset D W)

private lemma minSCCSize_le (D : Digraph V) (C : D.SCC) : minSCCSize D ≤ C.finset.card := by
  have hne : (sccFinset D).Nonempty := ⟨C, mem_sccFinset D C⟩
  rw [minSCCSize, dite_eq_left hne]
  exact Finset.inf'_le _ (mem_sccFinset D C)

private lemma card_le_maxSCCSize (D : Digraph V) (C : D.SCC) : C.finset.card ≤ maxSCCSize D :=
  Finset.le_sup (f := fun C : D.SCC ↦ C.finset.card) (mem_sccFinset D C)

private lemma minWCCSize_pos [Nonempty V] (D : Digraph V) : 0 < minWCCSize D := by
  have hne := wccFinset_nonempty D
  rw [minWCCSize, dite_eq_left hne, Finset.lt_inf'_iff]
  exact fun W _ ↦ W.card_finset_pos

private lemma maxWCCSize_pos [Nonempty V] (D : Digraph V) : 0 < maxWCCSize D := by
  obtain ⟨W, _⟩ := wccFinset_nonempty D
  exact lt_of_lt_of_le W.card_finset_pos (card_le_maxWCCSize D W)

private lemma minSCCSize_pos [Nonempty V] (D : Digraph V) : 0 < minSCCSize D := by
  have hne := sccFinset_nonempty D
  rw [minSCCSize, dite_eq_left hne, Finset.lt_inf'_iff]
  exact fun C _ ↦ C.card_finset_pos

private lemma maxSCCSize_pos [Nonempty V] (D : Digraph V) : 0 < maxSCCSize D := by
  obtain ⟨C, _⟩ := sccFinset_nonempty D
  exact lt_of_lt_of_le C.card_finset_pos (card_le_maxSCCSize D C)

private lemma exists_wcc_card_eq_minWCCSize [Nonempty V] (D : Digraph V) :
    ∃ W : D.WCC, W.finset.card = minWCCSize D := by
  have hne := wccFinset_nonempty D
  rw [minWCCSize, dite_eq_left hne]
  obtain ⟨W, _, hW⟩ := Finset.exists_mem_eq_inf' hne (fun W : D.WCC ↦ W.finset.card)
  exact ⟨W, hW.symm⟩

private lemma exists_scc_card_eq_minSCCSize [Nonempty V] (D : Digraph V) :
    ∃ C : D.SCC, C.finset.card = minSCCSize D := by
  have hne := sccFinset_nonempty D
  rw [minSCCSize, dite_eq_left hne]
  obtain ⟨C, _, hC⟩ := Finset.exists_mem_eq_inf' hne (fun C : D.SCC ↦ C.finset.card)
  exact ⟨C, hC.symm⟩

private lemma sum_wcc_card (D : Digraph V) :
    ∑ W ∈ wccFinset D, W.finset.card = vertexCount V := by
  classical
  have hunion : (wccFinset D).biUnion Digraph.WCC.finset = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Digraph.WCC.mem_finset, Finset.mem_univ, iff_true]
    exact ⟨D.toWCC v, mem_wccFinset D _, rfl⟩
  rw [vertexCount, ← Finset.card_univ, ← hunion, Finset.card_biUnion]
  exact fun _ _ _ _ hne ↦ Digraph.WCC.disjoint_finset_of_ne hne

private lemma sum_scc_card (D : Digraph V) :
    ∑ C ∈ sccFinset D, C.finset.card = vertexCount V := by
  classical
  have hunion : (sccFinset D).biUnion Digraph.SCC.finset = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Digraph.SCC.mem_finset, Finset.mem_univ, iff_true]
    exact ⟨D.toSCC v, mem_sccFinset D _, rfl⟩
  rw [vertexCount, ← Finset.card_univ, ← hunion, Finset.card_biUnion]
  exact fun _ _ _ _ hne ↦ Digraph.SCC.disjoint_finset_of_ne hne

private lemma vertexCount_le_wccCount_mul_maxWCCSize (D : Digraph V) :
    vertexCount V ≤ wccCount D * maxWCCSize D := by
  calc vertexCount V
      = ∑ W ∈ wccFinset D, W.finset.card := (sum_wcc_card D).symm
    _ ≤ ∑ _W ∈ wccFinset D, maxWCCSize D :=
        Finset.sum_le_sum fun W _ ↦ card_le_maxWCCSize D W
    _ = wccCount D * maxWCCSize D := by simp [wccCount]

private lemma wccCount_mul_minWCCSize_le_vertexCount (D : Digraph V) :
    wccCount D * minWCCSize D ≤ vertexCount V := by
  calc wccCount D * minWCCSize D
      = ∑ _W ∈ wccFinset D, minWCCSize D := by simp [wccCount]
    _ ≤ ∑ W ∈ wccFinset D, W.finset.card :=
        Finset.sum_le_sum fun W _ ↦ minWCCSize_le D W
    _ = vertexCount V := sum_wcc_card D

private lemma maxSCCSize_le_maxWCCSize (D : Digraph V) :
    maxSCCSize D ≤ maxWCCSize D := by
  apply Finset.sup_le
  intro C _
  exact le_trans (Finset.card_le_card (Digraph.SCC.finset_subset_toWCC_finset C))
    (card_le_maxWCCSize D C.toWCC)

private lemma wcc_finset_biUnion_scc (D : Digraph V) (W : D.WCC) :
    by
      classical
      exact ((sccFinset D).filter fun C : D.SCC ↦ C.toWCC = W).biUnion Digraph.SCC.finset =
        W.finset := by
  classical
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_filter, Digraph.SCC.mem_finset,
    Digraph.WCC.mem_finset]
  refine ⟨?_, fun hv ↦ ⟨D.toSCC v, ⟨mem_sccFinset D _, hv⟩, rfl⟩⟩
  rintro ⟨C, ⟨_, hCW⟩, rfl⟩
  exact hCW

private lemma wcc_card_eq_sum_scc (D : Digraph V) (W : D.WCC) :
    by
      classical
      exact W.finset.card =
        ∑ C ∈ (sccFinset D).filter (fun C : D.SCC ↦ C.toWCC = W), C.finset.card := by
  classical
  rw [← wcc_finset_biUnion_scc D W, Finset.card_biUnion]
  exact fun _ _ _ _ hne ↦ Digraph.SCC.disjoint_finset_of_ne hne

private lemma wcc_scc_fiber_card_mul_minSCCSize_le (D : Digraph V) (W : D.WCC) :
    by
      classical
      exact ((sccFinset D).filter fun C : D.SCC ↦ C.toWCC = W).card * minSCCSize D ≤
        W.finset.card := by
  classical
  rw [wcc_card_eq_sum_scc D W]
  calc ((sccFinset D).filter fun C : D.SCC ↦ C.toWCC = W).card * minSCCSize D
      = ∑ _C ∈ (sccFinset D).filter (fun C : D.SCC ↦ C.toWCC = W), minSCCSize D := by simp
    _ ≤ ∑ C ∈ (sccFinset D).filter (fun C : D.SCC ↦ C.toWCC = W), C.finset.card :=
        Finset.sum_le_sum fun C _ ↦ minSCCSize_le D C

private lemma wcc_card_eq_minSCCSize_of_lt_two_mul [Nonempty V] (D : Digraph V)
    (h : maxWCCSize D < 2 * minSCCSize D) :
    ∃ W : D.WCC, W.finset.card = minSCCSize D := by
  classical
  obtain ⟨C₀, hC₀⟩ := exists_scc_card_eq_minSCCSize D
  refine ⟨C₀.toWCC, ?_⟩
  let fib := (sccFinset D).filter fun C : D.SCC ↦ C.toWCC = C₀.toWCC
  have hmem : C₀ ∈ fib := Finset.mem_filter.mpr ⟨mem_sccFinset D C₀, rfl⟩
  have hfib_le1 : fib.card ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ fib.card := by omega
    have hmul : 2 * minSCCSize D ≤ fib.card * minSCCSize D := Nat.mul_le_mul_right _ h2
    have hle := le_trans (le_trans hmul (wcc_scc_fiber_card_mul_minSCCSize_le D C₀.toWCC))
      (card_le_maxWCCSize D C₀.toWCC)
    omega
  have hfib_eq1 : fib.card = 1 := le_antisymm hfib_le1 (Finset.card_pos.mpr ⟨C₀, hmem⟩)
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hfib_eq1
  have hxeq : C₀ = x := Finset.mem_singleton.mp (hx ▸ hmem)
  have hfib_singleton : fib = {C₀} := hxeq ▸ hx
  rw [wcc_card_eq_sum_scc D C₀.toWCC]
  change ∑ C ∈ fib, C.finset.card = minSCCSize D
  rw [hfib_singleton, Finset.sum_singleton, hC₀]

private lemma ceil_nat_div_eq_div_add {a b : ℕ} (hb : 0 < b) :
    Nat.ceil ((a : ℚ) / (b : ℚ)) = if a % b = 0 then a / b else a / b + 1 := by
  have hbQ : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  split_ifs with hmod
  · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hdiv : b * k / b = k := Nat.mul_div_cancel_left k hb
    rw [hdiv]
    have hq : ((b * k : ℕ) : ℚ) / (b : ℚ) = (k : ℚ) := by
      rw [Nat.cast_mul, mul_div_cancel_left₀ _ (ne_of_gt hbQ)]
    rw [hq, Nat.ceil_natCast]
  · apply le_antisymm
    · rw [Nat.ceil_le, div_le_iff₀ hbQ]
      have hdiv := Nat.div_add_mod a b
      have hrem : a % b ≤ b - 1 := Nat.le_pred_of_lt (Nat.mod_lt a hb)
      have hnat : a ≤ (a / b + 1) * b := by
        rw [add_mul, one_mul, mul_comm]
        omega
      exact_mod_cast hnat
    · by_contra hlt
      have hle : Nat.ceil ((a : ℚ) / (b : ℚ)) ≤ a / b := by omega
      rw [Nat.ceil_le, div_le_iff₀ hbQ] at hle
      have hnat : a ≤ (a / b) * b := by exact_mod_cast hle
      have hdiv := Nat.div_add_mod a b
      have hmod_pos : 0 < a % b := Nat.pos_of_ne_zero hmod
      rw [mul_comm] at hnat
      omega

end Invariants

section Conjecture1

variable {V : Type*} [Fintype V]

/-- Condition ① of Conjecture 1: `v mod \overline{c} = 0`. -/
noncomputable def conj1Cond1 (D : Digraph V) : Prop :=
  vertexCount V % maxWCCSize D = 0

lemma conj1Cond1_def (D : Digraph V) :
    conj1Cond1 D ↔ vertexCount V % maxWCCSize D = 0 := Iff.rfl

/-- Condition ② of Conjecture 1:
`\underline{s} ≥ (v mod \overline{c} = 0 ? \overline{c} : v mod \overline{c})`. -/
noncomputable def conj1Cond2 (D : Digraph V) : Prop :=
  let v := vertexCount V
  let maxc := maxWCCSize D
  minSCCSize D ≥ if v % maxc = 0 then maxc else v % maxc

lemma conj1Cond2_def (D : Digraph V) :
    conj1Cond2 D ↔
      minSCCSize D ≥
        if vertexCount V % maxWCCSize D = 0 then maxWCCSize D
        else vertexCount V % maxWCCSize D := Iff.rfl

/-- Condition ③ of Conjecture 1: `2 * \underline{s} ≤ \overline{c}`. -/
noncomputable def conj1Cond3 (D : Digraph V) : Prop :=
  2 * minSCCSize D ≤ maxWCCSize D

lemma conj1Cond3_def (D : Digraph V) :
    conj1Cond3 D ↔ 2 * minSCCSize D ≤ maxWCCSize D := Iff.rfl

/-- Infeasibility of case `① ∧ ② ∧ ③` on any nonempty finite digraph. -/
theorem not_conj1_case_111 [Nonempty V] (D : Digraph V) :
    ¬ (conj1Cond1 D ∧ conj1Cond2 D ∧ conj1Cond3 D) := by
  rintro ⟨h1, h2, h3⟩
  dsimp only [conj1Cond1, conj1Cond2, conj1Cond3] at h1 h2 h3
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn] at h2
  have hpos := minSCCSize_pos D
  omega

/-- Table 1, Row 1 (`① ∧ ② ∧ ¬③`): `c ≥ ⌊v / \overline{c}⌋`. -/
theorem conjecture1_case1 (D : Digraph V)
    (_h1 : conj1Cond1 D) (_h2 : conj1Cond2 D) (_h3 : ¬ conj1Cond3 D) :
    vertexCount V / maxWCCSize D ≤ wccCount D := by
  by_cases hemp : IsEmpty V
  · simp [vertexCount]
  · have : Nonempty V := not_isEmpty_iff.mp hemp
    have hmaxc := maxWCCSize_pos D
    have hv := vertexCount_le_wccCount_mul_maxWCCSize D
    exact Nat.div_le_of_le_mul (by rwa [mul_comm])

/-- Table 1, Row 2 (`① ∧ ¬② ∧ ③`): `c ≥ ⌊v / \overline{c}⌋`. -/
theorem conjecture1_case2 (D : Digraph V)
    (_h1 : conj1Cond1 D) (_h2 : ¬ conj1Cond2 D) (_h3 : conj1Cond3 D) :
    vertexCount V / maxWCCSize D ≤ wccCount D := by
  by_cases hemp : IsEmpty V
  · simp [vertexCount]
  · have : Nonempty V := not_isEmpty_iff.mp hemp
    have hmaxc := maxWCCSize_pos D
    have hv := vertexCount_le_wccCount_mul_maxWCCSize D
    exact Nat.div_le_of_le_mul (by rwa [mul_comm])

/-- Table 1, Row 3 (`① ∧ ¬② ∧ ¬③`): `c ≥ ⌊v / \overline{c}⌋ + 1`. -/
theorem conjecture1_case3 (D : Digraph V)
    (h1 : conj1Cond1 D) (h2 : ¬ conj1Cond2 D) (h3 : ¬ conj1Cond3 D) :
    vertexCount V / maxWCCSize D + 1 ≤ wccCount D := by
  classical
  by_cases hemp : IsEmpty V
  · exfalso; apply h3
    simp [conj1Cond3, minSCCSize_of_isEmpty, maxWCCSize_of_isEmpty]
  · have : Nonempty V := not_isEmpty_iff.mp hemp
    dsimp only [conj1Cond1, conj1Cond2, conj1Cond3] at h1 h2 h3
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn] at h2
    have hmins_lt : minSCCSize D < maxWCCSize D := by omega
    by_contra hlt
    have hc_le : wccCount D ≤ vertexCount V / maxWCCSize D := by omega
    have hmaxc := maxWCCSize_pos D
    have hv_lo : wccCount D * maxWCCSize D ≤ vertexCount V :=
      le_trans (Nat.mul_le_mul_right _ hc_le) (Nat.div_mul_le_self _ _)
    obtain ⟨W₀, hW₀⟩ := wcc_card_eq_minSCCSize_of_lt_two_mul D (by omega)
    have hW₀_mem : W₀ ∈ wccFinset D := mem_wccFinset D W₀
    have herase_card : ((wccFinset D).erase W₀).card = wccCount D - 1 := by
      rw [Finset.card_erase_of_mem hW₀_mem, wccCount]
    have hv_hi : vertexCount V ≤ minSCCSize D + (wccCount D - 1) * maxWCCSize D := by
      rw [← sum_wcc_card D, ← Finset.add_sum_erase _ _ hW₀_mem, hW₀]
      calc minSCCSize D + ∑ W ∈ (wccFinset D).erase W₀, W.finset.card
          ≤ minSCCSize D + ∑ _W ∈ (wccFinset D).erase W₀, maxWCCSize D :=
            Nat.add_le_add_left (Finset.sum_le_sum fun W _ ↦ card_le_maxWCCSize D W) _
        _ = minSCCSize D + (wccCount D - 1) * maxWCCSize D := by
            rw [Finset.sum_const, smul_eq_mul, herase_card]
    have hc_pos := wccCount_pos D
    have hsplit : wccCount D * maxWCCSize D = maxWCCSize D + (wccCount D - 1) * maxWCCSize D := by
      cases hc : wccCount D with
      | zero => omega
      | succ k => simp [Nat.succ_mul, Nat.add_comm]
    omega

private lemma conjecture1_not_c1 (D : Digraph V) (h1 : ¬ conj1Cond1 D) :
    vertexCount V / maxWCCSize D + 1 ≤ wccCount D := by
  by_cases hemp : IsEmpty V
  · exfalso; apply h1; simp [conj1Cond1, vertexCount, maxWCCSize_of_isEmpty]
  · have : Nonempty V := not_isEmpty_iff.mp hemp
    dsimp only [conj1Cond1] at h1
    have hmaxc := maxWCCSize_pos D
    have hv := vertexCount_le_wccCount_mul_maxWCCSize D
    have hdiv := Nat.div_add_mod (vertexCount V) (maxWCCSize D)
    have hrem : 0 < vertexCount V % maxWCCSize D := Nat.pos_of_ne_zero h1
    by_contra hlt
    have hc_le : wccCount D ≤ vertexCount V / maxWCCSize D := by omega
    have hmul : wccCount D * maxWCCSize D ≤ (vertexCount V / maxWCCSize D) * maxWCCSize D :=
      Nat.mul_le_mul_right _ hc_le
    nlinarith

/-- Table 1, Row 4 (`¬① ∧ ② ∧ ③`): `c ≥ ⌊v / \overline{c}⌋ + 1`. -/
theorem conjecture1_case4 (D : Digraph V)
    (h1 : ¬ conj1Cond1 D) (_h2 : conj1Cond2 D) (_h3 : conj1Cond3 D) :
    vertexCount V / maxWCCSize D + 1 ≤ wccCount D :=
  conjecture1_not_c1 D h1

/-- Table 1, Row 5 (`¬① ∧ ② ∧ ¬③`): `c ≥ ⌊v / \overline{c}⌋ + 1`. -/
theorem conjecture1_case5 (D : Digraph V)
    (h1 : ¬ conj1Cond1 D) (_h2 : conj1Cond2 D) (_h3 : ¬ conj1Cond3 D) :
    vertexCount V / maxWCCSize D + 1 ≤ wccCount D :=
  conjecture1_not_c1 D h1

/-- Table 1, Row 6 (`¬① ∧ ¬② ∧ ③`): `c ≥ ⌊v / \overline{c}⌋ + 1`. -/
theorem conjecture1_case6 (D : Digraph V)
    (h1 : ¬ conj1Cond1 D) (_h2 : ¬ conj1Cond2 D) (_h3 : conj1Cond3 D) :
    vertexCount V / maxWCCSize D + 1 ≤ wccCount D :=
  conjecture1_not_c1 D h1

/-- Table 1, Row 7 (`¬① ∧ ¬② ∧ ¬③`): `c ≥ ⌊v / \overline{c}⌋ + 2`. -/
theorem conjecture1_case7 (D : Digraph V)
    (h1 : ¬ conj1Cond1 D) (h2 : ¬ conj1Cond2 D) (h3 : ¬ conj1Cond3 D) :
    vertexCount V / maxWCCSize D + 2 ≤ wccCount D := by
  classical
  by_cases hemp : IsEmpty V
  · exfalso; apply h1; simp [conj1Cond1, vertexCount, maxWCCSize_of_isEmpty]
  · have : Nonempty V := not_isEmpty_iff.mp hemp
    dsimp only [conj1Cond1, conj1Cond2, conj1Cond3] at h1 h2 h3
    rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h1] at h2
    have hmins_lt : minSCCSize D < vertexCount V % maxWCCSize D := by omega
    have hmaxc := maxWCCSize_pos D
    have hv := vertexCount_le_wccCount_mul_maxWCCSize D
    have hdiv := Nat.div_add_mod (vertexCount V) (maxWCCSize D)
    have hrem : 0 < vertexCount V % maxWCCSize D := Nat.pos_of_ne_zero h1
    have hc_ge1 : vertexCount V / maxWCCSize D + 1 ≤ wccCount D := by
      by_contra hlt
      have hc_le : wccCount D ≤ vertexCount V / maxWCCSize D := by omega
      have hmul : wccCount D * maxWCCSize D ≤ (vertexCount V / maxWCCSize D) * maxWCCSize D :=
        Nat.mul_le_mul_right _ hc_le
      nlinarith
    by_contra hlt2
    have hc_eq : wccCount D = vertexCount V / maxWCCSize D + 1 := by omega
    obtain ⟨W₀, hW₀⟩ := wcc_card_eq_minSCCSize_of_lt_two_mul D (by omega)
    have hW₀_mem : W₀ ∈ wccFinset D := mem_wccFinset D W₀
    have herase_card : ((wccFinset D).erase W₀).card = wccCount D - 1 := by
      rw [Finset.card_erase_of_mem hW₀_mem, wccCount]
    have hv_hi : vertexCount V ≤ minSCCSize D + (wccCount D - 1) * maxWCCSize D := by
      rw [← sum_wcc_card D, ← Finset.add_sum_erase _ _ hW₀_mem, hW₀]
      calc minSCCSize D + ∑ W ∈ (wccFinset D).erase W₀, W.finset.card
          ≤ minSCCSize D + ∑ _W ∈ (wccFinset D).erase W₀, maxWCCSize D :=
            Nat.add_le_add_left (Finset.sum_le_sum fun W _ ↦ card_le_maxWCCSize D W) _
        _ = minSCCSize D + (wccCount D - 1) * maxWCCSize D := by
            rw [Finset.sum_const, smul_eq_mul, herase_card]
    have hsub : wccCount D - 1 = vertexCount V / maxWCCSize D := by rw [hc_eq, Nat.add_sub_cancel]
    rw [hsub, mul_comm] at hv_hi
    omega

/-- **Conjecture 1**: sharp lower bound on the
number of weakly connected components `c` in terms of `v`, `\overline{c}`, and `\underline{s}`. -/
theorem conjecture1 (D : Digraph V) :
    let v := vertexCount V
    let c := wccCount D
    let maxc := maxWCCSize D
    let mins := minSCCSize D
    let rem := if v % maxc = 0 then maxc else v % maxc
    Nat.ceil ((v : ℚ) / (maxc : ℚ)) +
      iverson (¬ (2 * mins ≤ maxc ∨ mins ≥ rem)) ≤ c := by
  dsimp only
  by_cases hemp : IsEmpty V
  · simp [vertexCount, wccCount_of_isEmpty, maxWCCSize_of_isEmpty, minSCCSize_of_isEmpty]
  · have : Nonempty V := not_isEmpty_iff.mp hemp
    have hmaxc := maxWCCSize_pos D
    rw [ceil_nat_div_eq_div_add hmaxc]
    by_cases h1 : conj1Cond1 D <;> by_cases h2 : conj1Cond2 D <;> by_cases h3 : conj1Cond3 D
    · exact absurd ⟨h1, h2, h3⟩ (not_conj1_case_111 D)
    · have hcase := conjecture1_case1 D h1 h2 h3
      have hc1 : vertexCount V % maxWCCSize D = 0 := h1
      have hc2 : minSCCSize D ≥ maxWCCSize D := by
        simpa [conj1Cond2, hc1] using h2
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hc1 hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd hc1 hn]
      have hiv : iverson (¬ (2 * minSCCSize D ≤ maxWCCSize D ∨
          minSCCSize D ≥ maxWCCSize D)) = 0 := iverson_neg (by omega)
      omega
    · have hcase := conjecture1_case2 D h1 h2 h3
      have hc1 : vertexCount V % maxWCCSize D = 0 := h1
      have hc3 : 2 * minSCCSize D ≤ maxWCCSize D := h3
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hc1 hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd hc1 hn]
      have hiv : iverson (¬ (2 * minSCCSize D ≤ maxWCCSize D ∨
          minSCCSize D ≥ maxWCCSize D)) = 0 := iverson_neg (by omega)
      omega
    · have hcase := conjecture1_case3 D h1 h2 h3
      have hc1 : vertexCount V % maxWCCSize D = 0 := h1
      have hc2 : ¬ (minSCCSize D ≥ maxWCCSize D) := by
        simpa [conj1Cond2, hc1] using h2
      have hc3 : ¬ (2 * minSCCSize D ≤ maxWCCSize D) := h3
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hc1 hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd hc1 hn]
      have hiv : iverson (¬ (2 * minSCCSize D ≤ maxWCCSize D ∨
          minSCCSize D ≥ maxWCCSize D)) = 1 := iverson_pos (by omega)
      omega
    · have hcase := conjecture1_case4 D h1 h2 h3
      have hc1 : vertexCount V % maxWCCSize D ≠ 0 := h1
      have hc3 : 2 * minSCCSize D ≤ maxWCCSize D := h3
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hc1,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp hc1]
      have hiv : iverson (¬ (2 * minSCCSize D ≤ maxWCCSize D ∨
          minSCCSize D ≥ vertexCount V % maxWCCSize D)) = 0 := iverson_neg (by omega)
      omega
    · have hcase := conjecture1_case5 D h1 h2 h3
      have hc1 : vertexCount V % maxWCCSize D ≠ 0 := h1
      have hc2 : minSCCSize D ≥ vertexCount V % maxWCCSize D := by
        simpa [conj1Cond2, hc1] using h2
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hc1,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp hc1]
      have hiv : iverson (¬ (2 * minSCCSize D ≤ maxWCCSize D ∨
          minSCCSize D ≥ vertexCount V % maxWCCSize D)) = 0 := iverson_neg (by omega)
      omega
    · have hcase := conjecture1_case6 D h1 h2 h3
      have hc1 : vertexCount V % maxWCCSize D ≠ 0 := h1
      have hc3 : 2 * minSCCSize D ≤ maxWCCSize D := h3
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hc1,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp hc1]
      have hiv : iverson (¬ (2 * minSCCSize D ≤ maxWCCSize D ∨
          minSCCSize D ≥ vertexCount V % maxWCCSize D)) = 0 := iverson_neg (by omega)
      omega
    · have hcase := conjecture1_case7 D h1 h2 h3
      have hc1 : vertexCount V % maxWCCSize D ≠ 0 := h1
      have hc2 : ¬ (minSCCSize D ≥ vertexCount V % maxWCCSize D) := by
        simpa [conj1Cond2, hc1] using h2
      have hc3 : ¬ (2 * minSCCSize D ≤ maxWCCSize D) := h3
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hc1,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp hc1]
      have hiv : iverson (¬ (2 * minSCCSize D ≤ maxWCCSize D ∨
          minSCCSize D ≥ vertexCount V % maxWCCSize D)) = 1 := iverson_pos (by omega)
      omega

end Conjecture1

section Conjecture2

variable {V : Type*} [Fintype V]

/-- **Conjecture 2**: sharp lower bound on the
number of weakly connected components `c` in terms of the number of strongly connected components
`s` and the ratio `⌊\overline{c} / \underline{s}⌋`. -/
theorem conjecture2 (D : Digraph V) :
    let c := wccCount D
    let s := sccCount D
    let maxc := maxWCCSize D
    let mins := minSCCSize D
    Nat.ceil ((s : ℚ) / (Nat.floor ((maxc : ℚ) / (mins : ℚ)) : ℚ)) ≤ c := by
  classical
  dsimp only
  by_cases hemp : IsEmpty V
  · simp [wccCount_of_isEmpty, sccCount_of_isEmpty, maxWCCSize_of_isEmpty, minSCCSize_of_isEmpty]
  · have : Nonempty V := not_isEmpty_iff.mp hemp
    have hmins := minSCCSize_pos D
    have hmaxc := maxWCCSize_pos D
    have hfloor : Nat.floor ((maxWCCSize D : ℚ) / (minSCCSize D : ℚ)) =
        maxWCCSize D / minSCCSize D := by
      rw [Nat.floor_eq_iff (by positivity)]
      have hminsQ : (0 : ℚ) < (minSCCSize D : ℚ) := Nat.cast_pos.mpr hmins
      refine ⟨(le_div_iff₀ hminsQ).2 ?_, (div_lt_iff₀ hminsQ).2 ?_⟩
      · exact_mod_cast Nat.div_mul_le_self (maxWCCSize D) (minSCCSize D)
      · have hdm := Nat.div_add_mod (maxWCCSize D) (minSCCSize D)
        have hml := Nat.mod_lt (maxWCCSize D) hmins
        exact_mod_cast (show maxWCCSize D < (maxWCCSize D / minSCCSize D + 1) * minSCCSize D by
          nlinarith)
    rw [hfloor]
    have hmins_le_maxc : minSCCSize D ≤ maxWCCSize D := by
      obtain ⟨C, _⟩ := sccFinset_nonempty D
      exact le_trans (minSCCSize_le D C) (le_trans (card_le_maxSCCSize D C)
        (maxSCCSize_le_maxWCCSize D))
    have hq_pos : 0 < maxWCCSize D / minSCCSize D := Nat.div_pos hmins_le_maxc hmins
    have hfib_le : ∀ W ∈ wccFinset D,
        ((sccFinset D).filter fun C : D.SCC ↦ C.toWCC = W).card ≤ maxWCCSize D / minSCCSize D := by
      intro W _
      apply (Nat.le_div_iff_mul_le hmins).mpr
      exact le_trans (wcc_scc_fiber_card_mul_minSCCSize_le D W) (card_le_maxWCCSize D W)
    have hs_part : sccCount D =
        ∑ W ∈ wccFinset D, ((sccFinset D).filter fun C : D.SCC ↦ C.toWCC = W).card := by
      rw [sccCount, ← Finset.card_biUnion]
      · congr 1
        ext C
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hC ↦ ⟨C.toWCC, mem_wccFinset D _, hC, rfl⟩, fun ⟨_, _, hC, _⟩ ↦ hC⟩
      · intro W₁ _ W₂ _ hne
        exact Finset.disjoint_left.mpr fun C h₁ h₂ ↦
          hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    have hs_le : sccCount D ≤ wccCount D * (maxWCCSize D / minSCCSize D) := by
      calc sccCount D
          = ∑ W ∈ wccFinset D, ((sccFinset D).filter fun C : D.SCC ↦ C.toWCC = W).card := hs_part
        _ ≤ ∑ _W ∈ wccFinset D, (maxWCCSize D / minSCCSize D) := Finset.sum_le_sum hfib_le
        _ = wccCount D * (maxWCCSize D / minSCCSize D) := by simp [wccCount]
    rw [Nat.ceil_le, div_le_iff₀ (Nat.cast_pos.mpr hq_pos)]
    exact_mod_cast hs_le

end Conjecture2

section Conjecture3

variable {V : Type*} [Fintype V]

/-- Condition ⑤ of Conjecture 3: `v = \underline{s}`. -/
noncomputable def conj3Cond1 (D : Digraph V) : Prop :=
  vertexCount V = minSCCSize D

lemma conj3Cond1_def (D : Digraph V) :
    conj3Cond1 D ↔ vertexCount V = minSCCSize D := Iff.rfl

/-- Condition ⑥ of Conjecture 3: `s = 1`. -/
noncomputable def conj3Cond2 (D : Digraph V) : Prop :=
  sccCount D = 1

lemma conj3Cond2_def (D : Digraph V) :
    conj3Cond2 D ↔ sccCount D = 1 := Iff.rfl

/-- Infeasibility of `⑤ ∧ ¬⑥` on any nonempty finite digraph. -/
theorem not_conj3_case_10 [Nonempty V] (D : Digraph V) :
    ¬ (conj3Cond1 D ∧ ¬ conj3Cond2 D) := by
  rintro ⟨h1, h2⟩
  dsimp only [conj3Cond1, conj3Cond2] at h1 h2
  have hs_pos := sccCount_pos D
  have hs_ge2 : 2 ≤ sccCount D := by omega
  have hmins_pos := minSCCSize_pos D
  have hsum : sccCount D * minSCCSize D ≤ vertexCount V := by
    calc sccCount D * minSCCSize D
        = ∑ _C ∈ sccFinset D, minSCCSize D := by simp [sccCount]
      _ ≤ ∑ C ∈ sccFinset D, C.finset.card :=
          Finset.sum_le_sum fun C _ ↦ minSCCSize_le D C
      _ = vertexCount V := sum_scc_card D
  nlinarith

/-- Infeasibility of `¬⑤ ∧ ⑥` on any nonempty finite digraph. -/
theorem not_conj3_case_01 [Nonempty V] (D : Digraph V) :
    ¬ (¬ conj3Cond1 D ∧ conj3Cond2 D) := by
  rintro ⟨h1, h2⟩
  apply h1
  dsimp only [conj3Cond1, conj3Cond2] at h2 ⊢
  obtain ⟨C₀, hC₀⟩ := Finset.card_eq_one.mp h2
  have hmin : minSCCSize D = C₀.finset.card := by
    unfold minSCCSize
    rw [dite_eq_left (sccFinset_nonempty D)]
    simp [hC₀]
  have hsum : vertexCount V = C₀.finset.card := by
    rw [← sum_scc_card D, hC₀, Finset.sum_singleton]
  exact hsum.trans hmin.symm

/-- Table 2, Row 1 (`⑤ ∧ ⑥`): `\overline{s} ≥ v`. -/
theorem conjecture3_case1 (D : Digraph V) (_h1 : conj3Cond1 D) (h2 : conj3Cond2 D) :
    vertexCount V ≤ maxSCCSize D := by
  dsimp only [conj3Cond2] at h2
  obtain ⟨C₀, hC₀⟩ := Finset.card_eq_one.mp h2
  have hsum : vertexCount V = C₀.finset.card := by
    rw [← sum_scc_card D, hC₀, Finset.sum_singleton]
  rw [hsum]
  exact card_le_maxSCCSize D C₀

/-- Table 2, Row 2 (`¬⑤ ∧ ¬⑥`): `\overline{s} ≥ ⌈(v - \underline{s}) / (s - 1)⌉`. -/
theorem conjecture3_case2 (D : Digraph V) (_h1 : ¬ conj3Cond1 D) (h2 : ¬ conj3Cond2 D) :
    Nat.ceil (((vertexCount V - minSCCSize D : ℕ) : ℚ) / ((sccCount D - 1 : ℕ) : ℚ)) ≤
      maxSCCSize D := by
  classical
  by_cases hemp : IsEmpty V
  · simp [vertexCount, minSCCSize_of_isEmpty, sccCount_of_isEmpty, maxSCCSize_of_isEmpty]
  · have : Nonempty V := not_isEmpty_iff.mp hemp
    dsimp only [conj3Cond2] at h2
    have hs_pos := sccCount_pos D
    have hs_ge2 : 2 ≤ sccCount D := by omega
    obtain ⟨C₀, hC₀⟩ := exists_scc_card_eq_minSCCSize D
    have hC₀_mem : C₀ ∈ sccFinset D := mem_sccFinset D C₀
    have herase_card : ((sccFinset D).erase C₀).card = sccCount D - 1 := by
      rw [Finset.card_erase_of_mem hC₀_mem, sccCount]
    have hsum : vertexCount V = minSCCSize D + ∑ C ∈ (sccFinset D).erase C₀, C.finset.card := by
      rw [← sum_scc_card D, ← Finset.add_sum_erase _ _ hC₀_mem, hC₀]
    have hrem_le : vertexCount V - minSCCSize D ≤ maxSCCSize D * (sccCount D - 1) := by
      calc vertexCount V - minSCCSize D
          = ∑ C ∈ (sccFinset D).erase C₀, C.finset.card := by omega
        _ ≤ ∑ _C ∈ (sccFinset D).erase C₀, maxSCCSize D :=
            Finset.sum_le_sum fun C _ ↦ card_le_maxSCCSize D C
        _ = maxSCCSize D * (sccCount D - 1) := by
            rw [Finset.sum_const, smul_eq_mul, herase_card, mul_comm]
    have hden_pos : (0 : ℚ) < ((sccCount D - 1 : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < sccCount D - 1 by omega)
    rw [Nat.ceil_le, div_le_iff₀ hden_pos]
    exact_mod_cast hrem_le

/-- **Conjecture 3**: sharp lower bound on the
maximum strongly connected component size `\overline{s}` in terms of `v`, `s`, and `\underline{s}`.
-/
theorem conjecture3 (D : Digraph V) :
    let v := vertexCount V
    let s := sccCount D
    let mins := minSCCSize D
    let maxs := maxSCCSize D
    let num := if v = mins then v else v - mins
    let den := s - 1 + iverson (s = 1)
    Nat.ceil ((num : ℚ) / (den : ℚ)) ≤ maxs := by
  dsimp only
  by_cases hemp : IsEmpty V
  · simp [vertexCount, sccCount_of_isEmpty, minSCCSize_of_isEmpty, maxSCCSize_of_isEmpty]
  · have : Nonempty V := not_isEmpty_iff.mp hemp
    by_cases h1 : conj3Cond1 D <;> by_cases h2 : conj3Cond2 D
    · have hcase := conjecture3_case1 D h1 h2
      have hc1 : vertexCount V = minSCCSize D := h1
      have hc2 : sccCount D = 1 := h2
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hc1 hn, hc2, iverson_pos rfl]
      simpa using hcase
    · exact absurd ⟨h1, h2⟩ (not_conj3_case_10 D)
    · exact absurd ⟨h1, h2⟩ (not_conj3_case_01 D)
    · have hcase := conjecture3_case2 D h1 h2
      have hc1 : vertexCount V ≠ minSCCSize D := h1
      have hc2 : sccCount D ≠ 1 := h2
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hc1, iverson_neg hc2, Nat.add_zero]
      exact hcase

end Conjecture3

section Conjecture4

variable {V : Type*} [Fintype V]

/-- Condition ⑦ of Conjecture 4: `v = c * \underline{c}`. -/
noncomputable def conj4Cond1 (D : Digraph V) : Prop :=
  vertexCount V = wccCount D * minWCCSize D

lemma conj4Cond1_def (D : Digraph V) :
    conj4Cond1 D ↔ vertexCount V = wccCount D * minWCCSize D := Iff.rfl

/-- Condition ⑧ of Conjecture 4: `\overline{s} ≥ ⌈(v - \underline{c}) / (c - 1)⌉`. -/
noncomputable def conj4Cond2 (D : Digraph V) : Prop :=
  maxSCCSize D ≥
    Nat.ceil (((vertexCount V - minWCCSize D : ℕ) : ℚ) / ((wccCount D - 1 : ℕ) : ℚ))

lemma conj4Cond2_def (D : Digraph V) :
    conj4Cond2 D ↔
      maxSCCSize D ≥
        Nat.ceil (((vertexCount V - minWCCSize D : ℕ) : ℚ) / ((wccCount D - 1 : ℕ) : ℚ)) :=
  Iff.rfl

/-- Table 3, Row 1 (`⑦ ∧ (⑧ ∨ ¬⑧)`): `\overline{c} ≥ \underline{c}`. -/
theorem conjecture4_case1 (D : Digraph V) (_h1 : conj4Cond1 D) :
    minWCCSize D ≤ maxWCCSize D := by
  by_cases hemp : IsEmpty V
  · simp [minWCCSize_of_isEmpty, maxWCCSize_of_isEmpty]
  · have : Nonempty V := not_isEmpty_iff.mp hemp
    obtain ⟨W, _⟩ := wccFinset_nonempty D
    exact le_trans (minWCCSize_le D W) (card_le_maxWCCSize D W)

/-- Table 3, Row 2 (`¬⑦ ∧ ⑧`): `\overline{c} ≥ \overline{s}`. -/
theorem conjecture4_case2 (D : Digraph V) (_h1 : ¬ conj4Cond1 D) (_h2 : conj4Cond2 D) :
    maxSCCSize D ≤ maxWCCSize D :=
  maxSCCSize_le_maxWCCSize D

/-- Table 3, Row 3 (`¬⑦ ∧ ¬⑧`): `\overline{c} ≥ ⌈(v - \underline{c}) / (c - 1)⌉`. -/
theorem conjecture4_case3 (D : Digraph V) (h1 : ¬ conj4Cond1 D) (_h2 : ¬ conj4Cond2 D) :
    Nat.ceil (((vertexCount V - minWCCSize D : ℕ) : ℚ) / ((wccCount D - 1 : ℕ) : ℚ)) ≤
      maxWCCSize D := by
  classical
  by_cases hemp : IsEmpty V
  · exfalso; apply h1
    simp [conj4Cond1, vertexCount, wccCount_of_isEmpty, minWCCSize_of_isEmpty]
  · have : Nonempty V := not_isEmpty_iff.mp hemp
    dsimp only [conj4Cond1] at h1
    have hc_pos := wccCount_pos D
    have hc_ne1 : wccCount D ≠ 1 := by
      intro hc1
      apply h1
      obtain ⟨W₀, hW₀⟩ := Finset.card_eq_one.mp hc1
      have hmin : minWCCSize D = W₀.finset.card := by
        unfold minWCCSize
        rw [dite_eq_left (wccFinset_nonempty D)]
        simp [hW₀]
      have hsum : vertexCount V = W₀.finset.card := by
        rw [← sum_wcc_card D, hW₀, Finset.sum_singleton]
      rw [hc1, one_mul, hsum, hmin]
    have hc_ge2 : 2 ≤ wccCount D := by omega
    obtain ⟨W₀, hW₀⟩ := exists_wcc_card_eq_minWCCSize D
    have hW₀_mem : W₀ ∈ wccFinset D := mem_wccFinset D W₀
    have herase_card : ((wccFinset D).erase W₀).card = wccCount D - 1 := by
      rw [Finset.card_erase_of_mem hW₀_mem, wccCount]
    have hsum : vertexCount V = minWCCSize D + ∑ W ∈ (wccFinset D).erase W₀, W.finset.card := by
      rw [← sum_wcc_card D, ← Finset.add_sum_erase _ _ hW₀_mem, hW₀]
    have hrem_le : vertexCount V - minWCCSize D ≤ maxWCCSize D * (wccCount D - 1) := by
      calc vertexCount V - minWCCSize D
          = ∑ W ∈ (wccFinset D).erase W₀, W.finset.card := by omega
        _ ≤ ∑ _W ∈ (wccFinset D).erase W₀, maxWCCSize D :=
            Finset.sum_le_sum fun W _ ↦ card_le_maxWCCSize D W
        _ = maxWCCSize D * (wccCount D - 1) := by
            rw [Finset.sum_const, smul_eq_mul, herase_card, mul_comm]
    have hden_pos : (0 : ℚ) < ((wccCount D - 1 : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < wccCount D - 1 by omega)
    rw [Nat.ceil_le, div_le_iff₀ hden_pos]
    exact_mod_cast hrem_le

/-- **Conjecture 4**: sharp lower bound on the
maximum weakly connected component size `\overline{c}` in terms of `v`, `c`, `\underline{c}`, and
`\overline{s}`. -/
theorem conjecture4 (D : Digraph V) :
    let v := vertexCount V
    let c := wccCount D
    let minc := minWCCSize D
    let maxc := maxWCCSize D
    let maxs := maxSCCSize D
    (if v = c * minc then minc
     else max maxs (Nat.ceil (((v - minc : ℕ) : ℚ) / ((c - 1 : ℕ) : ℚ)))) ≤ maxc := by
  dsimp only
  by_cases h1 : vertexCount V = wccCount D * minWCCSize D
  · rw [ite_eq_left h1]
    exact conjecture4_case1 D h1
  · rw [ite_eq_right h1]
    apply max_le
    · exact maxSCCSize_le_maxWCCSize D
    · by_cases h2 : conj4Cond2 D
      · exact le_trans h2 (maxSCCSize_le_maxWCCSize D)
      · exact conjecture4_case3 D h1 h2

end Conjecture4

end Papers.arxiv_2312_08990

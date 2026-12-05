module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Mantas Ališauskas, Giedrius
   Alkauskas, Valdas Dičiūnas, "Full Grid Lattice Polygons with Maximal Sum of Squares of
   Edge-Lengths", arXiv:2311.03011, https://arxiv.org/abs/2311.03011. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03011.FjordGain
public import Papers.arxiv_2311_03011.LatticeCycles

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Diagonal Zigzags for General Fjord Polygons

Constructs the anti-diagonal vertex lists `diagPts n p q c`, the effective diagonal parameter
`fjordKEff n p q c`, the optimal zigzag depth `fjordJ n p q c`, and the concatenated diagonal
loop `fjordDiagLoop n p q`, together with coordinate bounds, edge primitivity, linear
monotonicity, permutation decompositions, and exact squared edge-length sums.

## Main declarations

* `Papers.arxiv_2311_03011.diagPts`: admissible lattice points on anti-diagonal `x + y = c`.
* `Papers.arxiv_2311_03011.fjordKEff`: effective diagonal length $k_{\mathrm{eff}}(c)$.
* `Papers.arxiv_2311_03011.fjordJ`: optimal zigzag count $j(c) = \max(1, \lceil k/3 \rceil)$.
* `Papers.arxiv_2311_03011.fjordDiagStep`, `Papers.arxiv_2311_03011.fjordDiagLoop`:
  diagonal zigzag step and full diagonal loop.
* `Papers.arxiv_2311_03011.diagChain`, `Papers.arxiv_2311_03011.diagChain_props`:
  open diagonal step chain and its edge, orientation, and squared-sum invariants.
* `Papers.arxiv_2311_03011.init_diagLoop_props_aux`,
  `Papers.arxiv_2311_03011.init_diagLoop_perm`:
  inductive decomposition of the initial boundary plus diagonal loop.

## Source correspondence

* `full-grid.tex` Section 3.1 (`lines 288-319`) and Section 3.2
  Proposition 2 (`\label{antras}`, `lines 320-333`).

## Formalization Notes

* None in the diagonal zigzag construction and sum decomposition for `5 ≤ n`,
  `1 ≤ p, q ≤ n - 3`.
-/

public section

namespace Papers.arxiv_2311_03011

/-! ### Diagonal coordinates, parameters, and zigzag steps -/

/-- Lattice points `(x, c - x)` on anti-diagonal `x + y = c` inside `{1..n-1} × {2..n}`,
omitting the bottom-fjord vertices `(x, 2)` (`2 ≤ x ≤ p + 1`) and the right-fjord vertices
`(n - 1, y)` (`n - q ≤ y ≤ n - 1`). -/
def diagPts (n p q c : ℕ) : List (ℤ × ℤ) :=
  let xLo := max 1 (c - n)
  let xHi := min (n - 1) (c - 2)
  (List.range' xLo (xHi + 1 - xLo)).filterMap fun x ↦
    let y := c - x
    if (y = 2 ∧ 2 ≤ x ∧ x ≤ p + 1) ∨ (x = n - 1 ∧ n - q ≤ y ∧ y ≤ n - 1) then none
    else some ((x : ℤ), (y : ℤ))

/-- Definitional equation for `diagPts`. -/
lemma diagPts_def (n p q c : ℕ) :
    diagPts n p q c =
      let xLo := max 1 (c - n)
      let xHi := min (n - 1) (c - 2)
      (List.range' xLo (xHi + 1 - xLo)).filterMap fun x ↦
        let y := c - x
        if (y = 2 ∧ 2 ≤ x ∧ x ≤ p + 1) ∨ (x = n - 1 ∧ n - q ≤ y ∧ y ≤ n - 1) then none
        else some ((x : ℤ), (y : ℤ)) := by rfl

/-- Effective diagonal parameter $k_{\mathrm{eff}}(c)$ controlling the zigzag depth. -/
def fjordKEff (n p q c : ℕ) : ℕ :=
  if c ≤ p + 2 then c - 2
  else if c = p + 3 then p + 1
  else if c ≤ n then c - 1
  else if c ≤ 2 * n - q - 2 then 2 * n - c
  else 2 * n - 1 - c

/-- Definitional equation for `fjordKEff`. -/
lemma fjordKEff_def (n p q c : ℕ) :
    fjordKEff n p q c =
      if c ≤ p + 2 then c - 2 else if c = p + 3 then p + 1 else if c ≤ n then c - 1
      else if c ≤ 2 * n - q - 2 then 2 * n - c else 2 * n - 1 - c := by rfl

/-- Zigzag point count `max 1 ⌈fjordKEff / 3⌉` at diagonal `c`. -/
def fjordJ (n p q c : ℕ) : ℕ := max 1 ((fjordKEff n p q c + 2) / 3)

/-- Definitional equation for `fjordJ`. -/
lemma fjordJ_def (n p q c : ℕ) :
    fjordJ n p q c = max 1 ((fjordKEff n p q c + 2) / 3) := by rfl

/-- Starting index on diagonal `c` after the zigzag transition from diagonal `c - 1`. -/
def fjordStartIdx (n p q c : ℕ) : ℕ :=
  if c ≤ 5 then 0 else fjordJ n p q (c - 1) - 1

/-- Definitional equation for `fjordStartIdx`. -/
lemma fjordStartIdx_def (n p q c : ℕ) :
    fjordStartIdx n p q c = if c ≤ 5 then 0 else fjordJ n p q (c - 1) - 1 := by rfl

private def diagZigzagFrom (Lc Lc1 : List (ℤ × ℤ)) (e j s k : ℕ) : List (ℤ × ℤ) :=
  (List.range' s k).flatMap fun i ↦
    (match Lc1[i]? with | some a => [a] | none => []) ++
      if i + 1 < j then match Lc[e + i + 1]? with | some b => [b] | none => [] else []

private def diagZigzag (Lc Lc1 : List (ℤ × ℤ)) (e j : ℕ) : List (ℤ × ℤ) :=
  diagZigzagFrom Lc Lc1 e j 0 j

/-- Vertices visited in the `c`-th diagonal run and zigzag transition to diagonal `c + 1`. -/
def fjordDiagStep (n p q c : ℕ) : List (ℤ × ℤ) :=
  let Lc := diagPts n p q c
  let Lc1 := diagPts n p q (c + 1)
  let s := fjordStartIdx n p q c
  let j := fjordJ n p q c
  let e := Lc.length - j
  (Lc.drop (s + 1)).take (e - s) ++ diagZigzag Lc Lc1 e j

/-- Definitional equation for `fjordDiagStep`. -/
lemma fjordDiagStep_def (n p q c : ℕ) :
    fjordDiagStep n p q c =
      let Lc := diagPts n p q c
      let Lc1 := diagPts n p q (c + 1)
      let s := fjordStartIdx n p q c
      let j := fjordJ n p q c
      let e := Lc.length - j
      (Lc.drop (s + 1)).take (e - s) ++
        ((List.range' 0 j).flatMap fun i ↦
          (match Lc1[i]? with | some a => [a] | none => []) ++
            if i + 1 < j then
              match Lc[e + i + 1]? with | some b => [b] | none => []
            else []) := by rfl

/-- Concatenated diagonal zigzag steps for diagonals `c = 5, ..., 2 * n - 3`. -/
def fjordDiagLoop (n p q : ℕ) : List (ℤ × ℤ) :=
  (List.range' 5 (2 * n - 7)).flatMap (fjordDiagStep n p q)

/-- Definitional equation for `fjordDiagLoop`. -/
lemma fjordDiagLoop_def (n p q : ℕ) :
    fjordDiagLoop n p q = (List.range' 5 (2 * n - 7)).flatMap (fjordDiagStep n p q) := by rfl

/-- Minimum admissible `x`-coordinate on diagonal `x + y = c` inside `{1..n-1} × {2..n}`. -/
def diagXLo (n c : ℕ) : ℕ := max 1 (c - n)

/-- Definitional equation for `diagXLo`. -/
lemma diagXLo_def (n c : ℕ) : diagXLo n c = max 1 (c - n) := by rfl

/-- Maximum admissible `x`-coordinate on diagonal `x + y = c` avoiding both fjords. -/
def diagXHi (n p q c : ℕ) : ℕ :=
  if c ≤ p + 3 then c - 3 else if c ≤ n + 1 then c - 2
  else if c ≤ 2 * n - q - 2 then n - 1 else n - 2

/-- Definitional equation for `diagXHi`. -/
lemma diagXHi_def (n p q c : ℕ) :
    diagXHi n p q c =
      if c ≤ p + 3 then c - 3 else if c ≤ n + 1 then c - 2
      else if c ≤ 2 * n - q - 2 then n - 1 else n - 2 := by rfl

/-! ### Diagonal coordinate bounds and memberships -/

private lemma range'_filterMap_all {α : Type*} (f : ℕ → Option α) (g : ℕ → α) (s k : ℕ)
    (h : ∀ x, s ≤ x → x < s + k → f x = some (g x)) :
    (List.range' s k).filterMap f = (List.range' s k).map g := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.filterMap_cons, h s le_rfl (by omega), List.map_cons,
      ih (s + 1) (fun x _ _ ↦ h x (by omega) (by omega))]

private lemma diagPts_eq_map_range' {n p q c : ℕ} (hn : 5 ≤ n)
    (_hp1 : 1 ≤ p) (hpn : p ≤ n - 3) (_hq1 : 1 ≤ q) (hqn : q ≤ n - 3)
    (hc5 : 5 ≤ c) (hc2 : c ≤ 2 * n - 2) :
    diagPts n p q c =
      (List.range' (diagXLo n c) (diagXHi n p q c + 1 - diagXLo n c)).map
        (fun x : ℕ ↦ ((x : ℤ), (c : ℤ) - x)) := by
  have hle : diagXLo n c ≤ diagXHi n p q c := by dsimp [diagXLo, diagXHi]; split_ifs <;> omega
  let f : ℕ → Option (ℤ × ℤ) := fun x ↦
    let y := c - x
    if (y = 2 ∧ 2 ≤ x ∧ x ≤ p + 1) ∨ (x = n - 1 ∧ n - q ≤ y ∧ y ≤ n - 1) then none
    else some ((x : ℤ), (y : ℤ))
  let g : ℕ → ℤ × ℤ := fun x ↦ ((x : ℤ), (c : ℤ) - x)
  have hf_eq : ∀ x, diagXLo n c ≤ x → x ≤ diagXHi n p q c → f x = some (g x) := by
    intro x hx1 hx2; dsimp [diagXHi] at hx2
    have hxc : x ≤ c := by split_ifs at hx2 <;> omega
    have hcond : ¬ ((c - x = 2 ∧ 2 ≤ x ∧ x ≤ p + 1) ∨
        (x = n - 1 ∧ n - q ≤ c - x ∧ c - x ≤ n - 1)) := by split_ifs at hx2 <;> omega
    dsimp [f, g]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]; congr 2; omega
  have hf_drop : ∀ b, b = diagXHi n p q c + 1 → f b = none →
      (List.range' (diagXLo n c) (b + 1 - diagXLo n c)).filterMap f =
        (List.range' (diagXLo n c) (diagXHi n p q c + 1 - diagXLo n c)).map g := by
    intro b hb1 hfn
    rw [show b + 1 - diagXLo n c = (diagXHi n p q c + 1 - diagXLo n c) + 1 by omega,
      List.range'_concat, one_mul, List.filterMap_append,
      show diagXLo n c + (diagXHi n p q c + 1 - diagXLo n c) = b by omega,
      List.filterMap_cons, hfn, List.filterMap_nil, List.append_nil]
    exact range'_filterMap_all f g _ _ (fun x hx1 hx2 ↦ hf_eq x hx1 (by omega))
  rw [diagPts_def]
  change (List.range' (diagXLo n c) (min (n - 1) (c - 2) + 1 - diagXLo n c)).filterMap f =
    (List.range' (diagXLo n c) (diagXHi n p q c + 1 - diagXLo n c)).map g
  by_cases h1 : c ≤ p + 3
  · rw [show min (n - 1) (c - 2) = c - 2 by omega]
    exact hf_drop (c - 2) (by dsimp [diagXHi]; split_ifs; omega)
      (ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl (by omega)) h)
  · by_cases h2 : 2 * n - q - 1 ≤ c
    · rw [show min (n - 1) (c - 2) = n - 1 by omega]
      exact hf_drop (n - 1) (by dsimp [diagXHi]; split_ifs <;> omega)
        (ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (by omega)) h)
    · rw [show min (n - 1) (c - 2) + 1 - diagXLo n c = diagXHi n p q c + 1 - diagXLo n c by
        dsimp [diagXHi, diagXLo] at hle ⊢; split_ifs <;> omega]
      exact range'_filterMap_all f g _ _ (fun x hx1 hx2 ↦ hf_eq x hx1 (by omega))

/-- Exact length of `diagPts n p q c` in terms of `diagXLo` and `diagXHi`. -/
lemma diagPts_length {n p q c : ℕ} (hn : 5 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n - 3)
    (hq1 : 1 ≤ q) (hqn : q ≤ n - 3) (hc5 : 5 ≤ c) (hc2 : c ≤ 2 * n - 2) :
    (diagPts n p q c).length = diagXHi n p q c + 1 - diagXLo n c := by
  rw [diagPts_eq_map_range' hn hp1 hpn hq1 hqn hc5 hc2, List.length_map, List.length_range']

/-- Explicit `i`-th element of `diagPts n p q c`. -/
lemma diagPts_getElem {n p q c i : ℕ} (hn : 5 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n - 3)
    (hq1 : 1 ≤ q) (hqn : q ≤ n - 3) (hc5 : 5 ≤ c) (hc2 : c ≤ 2 * n - 2)
    (hi : i < (diagPts n p q c).length) :
    (diagPts n p q c)[i]'hi =
      (((diagXLo n c + i : ℕ) : ℤ), (c : ℤ) - (diagXLo n c + i : ℕ)) := by
  have hi' : i < diagXHi n p q c + 1 - diagXLo n c := by
    rwa [diagPts_length hn hp1 hpn hq1 hqn hc5 hc2] at hi
  simp only [diagPts_eq_map_range' hn hp1 hpn hq1 hqn hc5 hc2, List.getElem_map,
    List.getElem_range', one_mul, Nat.cast_add]

/-- Every point list `diagPts n p q c` has distinct elements. -/
lemma diagPts_nodup {n p q c : ℕ} (hn : 5 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n - 3)
    (hq1 : 1 ≤ q) (hqn : q ≤ n - 3) (hc5 : 5 ≤ c) (hc2 : c ≤ 2 * n - 2) :
    (diagPts n p q c).Nodup := by
  rw [diagPts_eq_map_range' hn hp1 hpn hq1 hqn hc5 hc2]
  exact List.Nodup.map (fun _ _ h ↦ Int.ofNat.inj (congrArg Prod.fst h)) List.nodup_range'

/-- Membership characterization for `diagPts n p q c`. -/
lemma mem_diagPts_iff {n p q c : ℕ} (hn : 5 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n - 3)
    (hq1 : 1 ≤ q) (hqn : q ≤ n - 3) (hc5 : 5 ≤ c) (hc2 : c ≤ 2 * n - 2) (pt : ℤ × ℤ) :
    pt ∈ diagPts n p q c ↔
      pt.1 + pt.2 = c ∧ (diagXLo n c : ℤ) ≤ pt.1 ∧ pt.1 ≤ diagXHi n p q c := by
  rw [diagPts_eq_map_range' hn hp1 hpn hq1 hqn hc5 hc2, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; rw [List.mem_range'] at hx; rcases hx with ⟨k, _, rfl⟩
    refine ⟨by ring, ?_, ?_⟩ <;> omega
  · rintro ⟨_, _, _⟩
    exact ⟨pt.1.toNat, List.mem_range'.mpr ⟨pt.1.toNat - diagXLo n c, by omega, by omega⟩,
      by ext <;> omega⟩

/-- Grid containment and fjord-exclusion properties for elements of `diagPts n p q c`. -/
lemma mem_diagPts_props {n p q c : ℕ} (hn : 5 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n - 3)
    (hq1 : 1 ≤ q) (hqn : q ≤ n - 3) (hc5 : 5 ≤ c) (hc2 : c ≤ 2 * n - 2) {pt : ℤ × ℤ}
    (hpt : pt ∈ diagPts n p q c) :
    pt ∈ gridFinset n ∧ pt.1 ≤ n - 1 ∧ 2 ≤ pt.2 ∧ pt.1 + pt.2 = c ∧
      ¬ (pt.2 = 2 ∧ 2 ≤ pt.1 ∧ pt.1 ≤ p + 1) ∧
      ¬ (pt.1 = n - 1 ∧ (n : ℤ) - q ≤ pt.2 ∧ pt.2 ≤ n - 1) := by
  rw [mem_diagPts_iff hn hp1 hpn hq1 hqn hc5 hc2] at hpt
  rcases hpt with ⟨hsum, hx1, hx2⟩
  dsimp [diagXLo, diagXHi] at hx1 hx2
  split_ifs at hx2 <;> exact ⟨mem_gridFinset_iff.mpr ⟨by omega, by omega, by omega, by omega⟩,
    by omega, by omega, hsum, by omega, by omega⟩

private lemma diagPts_length_eq_kEff {n p q c : ℕ} (hn : 5 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n - 3)
    (hq1 : 1 ≤ q) (hqn : q ≤ n - 3) (hc5 : 5 ≤ c) (hc2 : c ≤ 2 * n - 2) :
    (diagPts n p q c).length =
      if c ≤ n then fjordKEff n p q c - 1 else fjordKEff n p q c := by
  rw [diagPts_length hn hp1 hpn hq1 hqn hc5 hc2]
  dsimp [diagXLo, diagXHi, fjordKEff]; split_ifs <;> omega

private lemma fjordKEff_ge_two {n p q c : ℕ} (hn : 5 ≤ n) (hc5 : 5 ≤ c) (hc3 : c ≤ 2 * n - 3) :
    2 ≤ fjordKEff n p q c := by dsimp [fjordKEff]; split_ifs <;> omega

private lemma fjordKEff_eq_coords {n p q c : ℕ} (hn : 5 ≤ n) (hpn : p ≤ n - 3) (hqn : q ≤ n - 3)
    (hc5 : 5 ≤ c) (hc3 : c ≤ 2 * n - 3) :
    fjordKEff n p q c = diagXHi n p q c + 2 - diagXLo n (c + 1) ∧
      diagXLo n (c + 1) ≤ diagXHi n p q c + 2 := by
  dsimp [fjordKEff, diagXHi, diagXLo]; split_ifs <;> omega

private lemma fjordJ_eq {n p q c : ℕ} (hn : 5 ≤ n) (hc5 : 5 ≤ c) (hc3 : c ≤ 2 * n - 3) :
    fjordJ n p q c = (fjordKEff n p q c + 2) / 3 := by
  have hk := fjordKEff_ge_two (p := p) (q := q) hn hc5 hc3
  rw [fjordJ_def]; omega

/-- Feasible range `1 ≤ fjordJ` and `2 * fjordJ ≤ fjordKEff` on diagonals `5 ≤ c ≤ 2 * n - 3`. -/
lemma fjordJ_bounds {n p q c : ℕ} (hn : 5 ≤ n) (hc5 : 5 ≤ c) (hc3 : c ≤ 2 * n - 3) :
    1 ≤ fjordJ n p q c ∧ 2 * fjordJ n p q c ≤ fjordKEff n p q c := by
  rw [fjordJ_eq hn hc5 hc3]
  exact ceil_div_three_bounds (fjordKEff_ge_two hn hc5 hc3)

private lemma fjordJ_le_diagPts_succ {n p q c : ℕ} (hn : 5 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n - 3)
    (hq1 : 1 ≤ q) (hqn : q ≤ n - 3) (hc5 : 5 ≤ c) (hc3 : c ≤ 2 * n - 3) :
    fjordJ n p q c ≤ (diagPts n p q (c + 1)).length := by
  rw [diagPts_length_eq_kEff hn hp1 hpn hq1 hqn (by omega) (by omega), fjordJ_eq hn hc5 hc3]
  dsimp [fjordKEff]; split_ifs <;> omega

private lemma fjordStartIdx_le_endIdx {n p q c : ℕ} (hn : 5 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n - 3)
    (hq1 : 1 ≤ q) (hqn : q ≤ n - 3) (hc5 : 5 ≤ c) (hc3 : c ≤ 2 * n - 3) :
    fjordStartIdx n p q c ≤ (diagPts n p q c).length - fjordJ n p q c ∧
      fjordJ n p q c ≤ (diagPts n p q c).length := by
  rw [diagPts_length_eq_kEff hn hp1 hpn hq1 hqn hc5 (by omega), fjordJ_eq hn hc5 hc3]
  dsimp [fjordStartIdx]
  by_cases hc5' : c ≤ 5
  · obtain rfl : c = 5 := by omega
    simp only [le_refl, hn, ↓reduceIte, fjordKEff_def]; split_ifs <;> omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc5'), fjordJ_eq hn (by omega) (by omega)]
    by_cases hcn : c ≤ n
    · simp only [hcn, ↓reduceIte]
      have : fjordKEff n p q (c - 1) ≤ fjordKEff n p q c - 1 := by
        dsimp [fjordKEff]; split_ifs <;> omega
      have : 2 ≤ fjordKEff n p q c - 1 := by dsimp [fjordKEff]; split_ifs <;> omega
      omega
    · simp only [hcn, ↓reduceIte]
      have : fjordKEff n p q (c - 1) ≤ fjordKEff n p q c + 2 := by
        dsimp [fjordKEff]; split_ifs <;> omega
      have : 2 ≤ fjordKEff n p q c := fjordKEff_ge_two hn hc5 hc3
      omega

/-- At the last zigzag diagonal `c = 2 * n - 3`, the zigzag depth is `1`. -/
lemma fjordJ_last {n p q : ℕ} (hn : 5 ≤ n) (hpn : p ≤ n - 3) :
    fjordJ n p q (2 * n - 3) = 1 := by
  rw [fjordJ_def, fjordKEff_def]; split_ifs <;> omega

/-! ### Diagonal zigzag chain invariants and loop decomposition -/

private lemma list_getLast_congr {α : Type*} {xs ys : List α} (h : xs = ys)
    (hx : xs ≠ []) (hy : ys ≠ []) : xs.getLast hx = ys.getLast hy := by subst h; rfl

private lemma list_getElem_congr {α : Type*} {xs : List α} {i j : ℕ} (h : i = j)
    (hi : i < xs.length) (hj : j < xs.length) : xs[i]'hi = xs[j]'hj := by subst h; rfl

private lemma diagZigzagFrom_props (Lc Lc1 : List (ℤ × ℤ)) (e j x0 x1 c : ℕ)
    (h1 : j ≤ Lc1.length) (h2 : e + j = Lc.length)
    (hLc : ∀ i (hi : i < j),
      Lc[e + i]'(by omega) = (((x0 + e + i : ℕ) : ℤ), (c : ℤ) - (x0 + e + i : ℕ)))
    (hLc1 : ∀ i (hi : i < j),
      Lc1[i]'(by omega) = (((x1 + i : ℕ) : ℤ), (c + 1 : ℤ) - (x1 + i : ℕ)))
    (s k : ℕ) (hsk : s + k = j) (hk : 0 < k) :
    let zs := diagZigzagFrom Lc Lc1 e j s k
    let A : ℤ := (x0 : ℤ) + e - x1
    zs ≠ [] ∧
      (∀ hne : zs ≠ [], zs.getLast hne = Lc1[j - 1]'(by omega)) ∧
      zs.Perm (Lc.drop (e + s + 1) ++ (Lc1.drop s).take k) ∧
      (∀ hes : e + s < Lc.length,
        (∀ ed ∈ chainEdges (Lc[e + s]'hes :: zs), IsPrimitiveStep ed.1 ed.2 ∧
          (A + 1) * ed.1.1 + A * ed.1.2 ≤ (A + 1) * ed.2.1 + A * ed.2.2) ∧
        (chainSqSum (Lc[e + s]'hes :: zs) : ℤ) =
          (A ^ 2 + (A + 1) ^ 2) * k + ((A + 1) ^ 2 + (A + 2) ^ 2) * (k - 1)) := by
  let A : ℤ := (x0 : ℤ) + e - x1
  have hedge1 : ∀ (i : ℕ) (hi : i < j),
      let u := Lc[e + i]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi e) h2.le)
      let w := Lc1[i]'(Nat.lt_of_lt_of_le hi h1)
      IsPrimitiveStep u w ∧ (A + 1) * u.1 + A * u.2 ≤ (A + 1) * w.1 + A * w.2 ∧
        (edgeSqLen (u, w) : ℤ) = A ^ 2 + (A + 1) ^ 2 := by
    intro i hi u w
    have hu := hLc i hi; have hw := hLc1 i hi
    have hdx : w.1 - u.1 = -A := by dsimp [u, w, A]; rw [hu, hw]; push_cast; ring
    have hdy : w.2 - u.2 = A + 1 := by dsimp [u, w, A]; rw [hu, hw]; push_cast; ring
    refine ⟨isPrimitiveStep_of_sum_eq (Or.inl (by linarith [hdx, hdy])),
      by linear_combination -((A + 1) * hdx + A * hdy), ?_⟩
    rw [edgeSqLen_def, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq,
      hdx, hdy]; ring
  have hedge2 : ∀ (i : ℕ) (hi : i + 1 < j),
      let u := Lc1[i]'(Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hi) h1)
      let w := Lc[e + i + 1]'(Nat.lt_of_lt_of_le
        (by rw [Nat.add_assoc]; exact Nat.add_lt_add_left hi e) h2.le)
      IsPrimitiveStep u w ∧ (A + 1) * u.1 + A * u.2 ≤ (A + 1) * w.1 + A * w.2 ∧
        (edgeSqLen (u, w) : ℤ) = (A + 1) ^ 2 + (A + 2) ^ 2 := by
    intro i hi u w
    have hu := hLc1 i (by omega)
    have hw : w = Lc[e + (i + 1)]'(by omega) := list_getElem_congr (by omega) _ _
    rw [hLc (i + 1) hi] at hw
    have hdx : w.1 - u.1 = A + 1 := by dsimp [u, A]; rw [hu, hw]; push_cast; ring
    have hdy : w.2 - u.2 = -(A + 2) := by dsimp [u, A]; rw [hu, hw]; push_cast; ring
    refine ⟨isPrimitiveStep_of_sum_eq (Or.inr (by linarith [hdx, hdy])), ?_, ?_⟩
    · have : (A + 1) * (w.1 - u.1) + A * (w.2 - u.2) = 1 := by rw [hdx, hdy]; ring
      linarith
    · rw [edgeSqLen_def, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq,
        hdx, hdy]; ring
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    dsimp only
    rcases eq_or_ne k 0 with rfl | hkpos
    · have hsj : s = j - 1 := by omega
      have hs1 : s < Lc1.length := by omega
      have hz : diagZigzagFrom Lc Lc1 e j s 1 = [Lc1[s]'hs1] := by
        simp [diagZigzagFrom, List.range'_one, List.getElem?_eq_getElem hs1,
          show ¬ s + 1 < j by omega]
      have htake : (Lc1.drop s).take 1 = [Lc1[s]'hs1] := by
        rw [List.drop_eq_getElem_cons hs1, List.take_succ_cons, List.take_zero]
      refine ⟨by rw [hz]; simp,
        fun hne ↦ (list_getLast_congr hz hne (List.cons_ne_nil _ _)).trans (by simp [hsj]),
        ?_, fun hes ↦ ?_⟩
      · rw [hz, List.drop_eq_nil_of_le (by omega), List.nil_append, htake]
      · obtain ⟨hpr, hlin, hsq⟩ := hedge1 s (by omega)
        refine ⟨fun ed hed ↦ ?_, ?_⟩
        · rw [hz, chainEdges_cons_cons, chainEdges_singleton, List.mem_cons,
            List.mem_nil_iff, or_false] at hed
          subst hed; exact ⟨hpr, hlin⟩
        · rw [hz, chainSqSum_cons_cons, chainSqSum_singleton, add_zero, hsq]; push_cast; ring
    · have hk0 : 0 < k := Nat.pos_of_ne_zero hkpos
      have hs1 : s < Lc1.length := by omega
      have hes1 : e + s + 1 < Lc.length := by omega
      have hstep : diagZigzagFrom Lc Lc1 e j s (k + 1) =
          [Lc1[s]'hs1, Lc[e + s + 1]'hes1] ++ diagZigzagFrom Lc Lc1 e j (s + 1) k := by
        simp [diagZigzagFrom, List.range'_succ, List.getElem?_eq_getElem hs1,
          List.getElem?_eq_getElem hes1, show s + 1 < j by omega]
      obtain ⟨ih_ne, ih_last, ih_perm, ih_ch⟩ := ih (s + 1) (by omega) hk0
      refine ⟨by rw [hstep]; simp, fun _ ↦ ?_, ?_, fun hes ↦ ?_⟩
      · refine (list_getLast_congr hstep (by rw [hstep]; simp)
          (List.append_ne_nil_of_right_ne_nil _ ih_ne)).trans ?_
        exact (List.getLast_append_of_ne_nil _ ih_ne).trans (ih_last ih_ne)
      · rw [hstep]
        have hdrop : Lc[e + s + 1]'hes1 :: Lc.drop (e + (s + 1) + 1) = Lc.drop (e + s + 1) := by
          simpa [Nat.add_assoc] using List.getElem_cons_drop hes1
        have htake : Lc1[s]'hs1 :: (Lc1.drop (s + 1)).take k = (Lc1.drop s).take (k + 1) := by
          rw [List.drop_eq_getElem_cons hs1, List.take_succ_cons]
        rw [← hdrop, ← htake]
        refine (List.Perm.append_left _ ih_perm).trans ?_
        simp only [List.cons_append, List.nil_append]
        exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ List.perm_middle.symm)
      · obtain ⟨ih_ed, ih_sum⟩ := ih_ch (by omega)
        obtain ⟨hp1, hl1, hs1'⟩ := hedge1 s (by omega)
        obtain ⟨hp2, hl2, hs2'⟩ := hedge2 s (by omega)
        have hmid : Lc[e + s + 1]'hes1 = Lc[e + (s + 1)]'(by omega) :=
          list_getElem_congr (by omega) _ _
        have hcons : Lc[e + s]'hes :: diagZigzagFrom Lc Lc1 e j s (k + 1) =
            Lc[e + s]'hes :: Lc1[s]'hs1 ::
              (Lc[e + (s + 1)]'(by omega) :: diagZigzagFrom Lc Lc1 e j (s + 1) k) := by
          rw [hstep, ← hmid]; rfl
        refine ⟨fun ed hed ↦ ?_, ?_⟩
        · rw [hcons, chainEdges_cons_cons, chainEdges_cons_cons, List.mem_cons,
            List.mem_cons] at hed
          rcases hed with rfl | rfl | hed
          · exact ⟨hp1, hl1⟩
          · rw [hmid] at hp2 hl2; exact ⟨hp2, hl2⟩
          · exact ih_ed ed hed
        · rw [hmid] at hs2'
          rw [hcons, chainSqSum_cons_cons, chainSqSum_cons_cons, Nat.cast_add, Nat.cast_add,
            hs1', hs2', ih_sum]; push_cast; ring

private lemma diagRun_props (c a m : ℕ) (A : ℤ) :
    (∀ ed ∈ chainEdges ((List.range' a (m + 1)).map (fun x : ℕ ↦ ((x : ℤ), (c : ℤ) - x))),
      IsPrimitiveStep ed.1 ed.2 ∧
        (A + 1) * ed.1.1 + A * ed.1.2 ≤ (A + 1) * ed.2.1 + A * ed.2.2) ∧
    (chainSqSum ((List.range' a (m + 1)).map (fun x : ℕ ↦ ((x : ℤ), (c : ℤ) - x))) : ℤ) =
      2 * m := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    obtain ⟨ih_ed, ih_sum⟩ := ih (a + 1)
    have hcons : (List.range' a (m + 1 + 1)).map (fun x : ℕ ↦ ((x : ℤ), (c : ℤ) - x)) =
        ((a : ℤ), (c : ℤ) - a) :: (((a + 1 : ℕ) : ℤ), (c : ℤ) - (a + 1 : ℕ)) ::
          (List.range' (a + 2) m).map (fun x : ℕ ↦ ((x : ℤ), (c : ℤ) - x)) := by
      rw [List.range'_succ, List.range'_succ, List.map_cons, List.map_cons]
    have hcons1 : (List.range' (a + 1) (m + 1)).map (fun x : ℕ ↦ ((x : ℤ), (c : ℤ) - x)) =
        (((a + 1 : ℕ) : ℤ), (c : ℤ) - (a + 1 : ℕ)) ::
          (List.range' (a + 2) m).map (fun x : ℕ ↦ ((x : ℤ), (c : ℤ) - x)) := by
      rw [List.range'_succ, List.map_cons]
    have hed0 : edgeSqLen (((a : ℤ), (c : ℤ) - a), (((a + 1 : ℕ) : ℤ), (c : ℤ) - (a + 1 : ℕ))) =
        2 := by
      rw [edgeSqLen_def]; push_cast
      rw [show (a : ℤ) + 1 - a = 1 by ring, show (c : ℤ) - (a + 1) - ((c : ℤ) - a) = -1 by ring]
      norm_num
    refine ⟨fun ed hed ↦ ?_, ?_⟩
    · rw [hcons, chainEdges_cons_cons, ← hcons1, List.mem_cons] at hed
      rcases hed with rfl | hed
      · exact ⟨isPrimitiveStep_of_abs_dx_eq_one (by push_cast; omega), by dsimp; linarith⟩
      · exact ih_ed ed hed
    · rw [hcons, chainSqSum_cons_cons, ← hcons1, Nat.cast_add, hed0, ih_sum]; push_cast; ring

/-- Open polygonal chain for diagonal step `c`, prepending its starting vertex on `x + y = c`. -/
def diagChain (n p q c : ℕ) : List (ℤ × ℤ) :=
  (((diagXLo n c + fjordStartIdx n p q c : ℕ) : ℤ),
    (c : ℤ) - (diagXLo n c + fjordStartIdx n p q c : ℕ)) :: fjordDiagStep n p q c

/-- Definitional equation for `diagChain`. -/
lemma diagChain_def (n p q c : ℕ) :
    diagChain n p q c =
      (((diagXLo n c + fjordStartIdx n p q c : ℕ) : ℤ),
        (c : ℤ) - (diagXLo n c + fjordStartIdx n p q c : ℕ)) ::
          fjordDiagStep n p q c := by rfl

/-- `diagChain n p q c` is always nonempty. -/
lemma diagChain_ne_nil (n p q c : ℕ) : diagChain n p q c ≠ [] := by
  rw [diagChain_def]; exact List.cons_ne_nil _ _

/-- Permutation, endpoint, primitivity, linear monotonicity, and squared-sum invariants for
`diagChain n p q c`. -/
lemma diagChain_props {n p q c : ℕ} (hn : 5 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n - 3)
    (hq1 : 1 ≤ q) (hqn : q ≤ n - 3) (hc5 : 5 ≤ c) (hc3 : c ≤ 2 * n - 3) :
    let Lc := diagPts n p q c; let Lc1 := diagPts n p q (c + 1)
    let s := fjordStartIdx n p q c; let j := fjordJ n p q c
    let A : ℤ := (fjordKEff n p q c : ℤ) - j - 1
    (fjordDiagStep n p q c ≠ []) ∧
      (fjordDiagStep n p q c).Perm (Lc.drop (s + 1) ++ Lc1.take j) ∧
      (diagChain n p q c).getLast (diagChain_ne_nil n p q c) =
        (((diagXLo n (c + 1) + fjordStartIdx n p q (c + 1) : ℕ) : ℤ),
          ((c + 1 : ℕ) : ℤ) - (diagXLo n (c + 1) + fjordStartIdx n p q (c + 1) : ℕ)) ∧
      (∀ ed ∈ chainEdges (diagChain n p q c), IsPrimitiveStep ed.1 ed.2 ∧
        (A + 1) * ed.1.1 + A * ed.1.2 ≤ (A + 1) * ed.2.1 + A * ed.2.2 ∧
        ed.1.1 ≤ n - 1 ∧ ed.2.1 ≤ n - 1 ∧ 2 ≤ ed.1.2 ∧ 2 ≤ ed.2.2 ∧
        (c : ℤ) ≤ ed.1.1 + ed.1.2 ∧ ed.1.1 + ed.1.2 ≤ c + 1 ∧
        (c : ℤ) ≤ ed.2.1 + ed.2.2 ∧ ed.2.1 + ed.2.2 ≤ c + 1) ∧
      (chainSqSum (diagChain n p q c) : ℤ) =
        gainU (fjordKEff n p q c) + 2 * ((Lc.length : ℤ) - 1) + 2 * ((j : ℤ) - 1) - 2 * s := by
  intro Lc Lc1 s j A
  let e := Lc.length - j
  have hjb := fjordJ_bounds (p := p) (q := q) hn hc5 hc3
  have hj1 := fjordJ_le_diagPts_succ hn hp1 hpn hq1 hqn hc5 hc3
  have hse := fjordStartIdx_le_endIdx hn hp1 hpn hq1 hqn hc5 hc3
  have hk_eq := fjordKEff_eq_coords (n := n) (p := p) (q := q) (c := c) hn hpn hqn hc5 hc3
  have hlen_c := diagPts_length hn hp1 hpn hq1 hqn hc5 (by omega)
  have hA : A = (diagXLo n c : ℤ) + e - diagXLo n (c + 1) := by dsimp [A, e, j, Lc]; omega
  have hs_lt : s < Lc.length := by dsimp [Lc, s, j] at *; omega
  have he_lt : e < Lc.length := by dsimp [Lc, e, j] at *; omega
  have hzig := diagZigzagFrom_props Lc Lc1 e j (diagXLo n c) (diagXLo n (c + 1)) c
    hj1 (Nat.sub_add_cancel hse.2)
    (fun i hi ↦ by
      rw [diagPts_getElem hn hp1 hpn hq1 hqn hc5 (by omega)]
      congr 2
      · omega
      · simp only [Nat.cast_add]; ring)
    (fun i hi ↦ by
      rw [diagPts_getElem hn hp1 hpn hq1 hqn (by omega) (by omega)]
      congr 2)
    0 j (zero_add j) hjb.1
  simp only [Nat.add_zero, List.drop_zero] at hzig
  rw [← hA] at hzig
  obtain ⟨hne_z, hlast_z, hperm_z, hch_z⟩ := hzig
  obtain ⟨hed_z, hsum_z⟩ := hch_z (by omega)
  have htake_r : ∀ a n m : ℕ, (List.range' a n).take m = List.range' a (min m n) := by
    intro a n m; apply List.ext_getElem <;> simp [List.length_take]
  have hrun_eq : (Lc.drop s).take (e - s + 1) =
      (List.range' (diagXLo n c + s) (e - s + 1)).map (fun x : ℕ ↦ ((x : ℤ), (c : ℤ) - x)) := by
    dsimp [Lc]
    rw [diagPts_eq_map_range' hn hp1 hpn hq1 hqn hc5 (by omega), ← List.map_drop, ← List.map_take,
      List.drop_range', htake_r, mul_one]
    congr 2; dsimp [e, s, j, Lc] at *; omega
  have hrun_ne : (Lc.drop s).take (e - s + 1) ≠ [] := by rw [hrun_eq]; simp
  have hrun_last : ((Lc.drop s).take (e - s + 1)).getLast hrun_ne = Lc[e]'he_lt := by
    refine (list_getLast_congr hrun_eq hrun_ne (by simp)).trans ?_
    have hidx : diagXLo n c + s + (e - s + 1) - 1 = diagXLo n c + e := by
      dsimp [s, e, j, Lc] at *; omega
    rw [List.getLast_map, List.getLast_range',
      diagPts_getElem hn hp1 hpn hq1 hqn hc5 (by omega) he_lt, hidx]
  have hdrop : (Lc.drop (s + 1)).take (e - s) ++ Lc.drop (e + 1) = Lc.drop (s + 1) := by
    have htake := List.take_append_drop (e - s) (Lc.drop (s + 1))
    rwa [List.drop_drop, show s + 1 + (e - s) = e + 1 by omega] at htake
  have heq_head : (((diagXLo n c + s : ℕ) : ℤ), (c : ℤ) - (diagXLo n c + s : ℕ)) =
      Lc[s]'hs_lt := (diagPts_getElem hn hp1 hpn hq1 hqn hc5 (by omega) hs_lt).symm
  have hdiag_eq : diagChain n p q c =
      (Lc.drop s).take (e - s + 1) ++ (Lc[e]'he_lt :: diagZigzag Lc Lc1 e j).tail := by
    change (((diagXLo n c + s : ℕ) : ℤ), (c : ℤ) - (diagXLo n c + s : ℕ)) ::
        fjordDiagStep n p q c = _
    rw [heq_head, fjordDiagStep, List.tail_cons, ← List.cons_append, ← List.take_succ_cons,
      ← List.drop_eq_getElem_cons hs_lt]
  have hrun := diagRun_props c (diagXLo n c + s) (e - s) A
  rw [← hrun_eq] at hrun
  have hne_zt : (Lc[e]'he_lt :: diagZigzag Lc Lc1 e j).tail ≠ [] := hne_z
  have hmem_pt : ∀ pt ∈ diagChain n p q c, pt ∈ Lc ∨ pt ∈ Lc1 := by
    intro pt hpt; rw [hdiag_eq, List.mem_append, List.tail_cons] at hpt
    rcases hpt with h | h
    · exact Or.inl (List.drop_subset _ _ (List.take_subset _ _ h))
    · rw [diagZigzag, hperm_z.mem_iff, List.mem_append] at h
      rcases h with h | h
      · exact Or.inl (List.drop_subset _ _ h)
      · exact Or.inr (List.take_subset _ _ h)
  refine ⟨by rw [fjordDiagStep]; exact List.append_ne_nil_of_right_ne_nil _ hne_z, ?_, ?_, ?_, ?_⟩
  · have hp := List.Perm.append_left ((Lc.drop (s + 1)).take (e - s)) hperm_z
    rwa [← List.append_assoc, hdrop] at hp
  · refine (list_getLast_congr hdiag_eq (List.cons_ne_nil _ _)
      (List.append_ne_nil_of_right_ne_nil _ hne_zt)).trans ?_
    rw [List.getLast_append_of_ne_nil _ hne_zt]
    simp only [List.tail_cons, diagZigzag]
    rw [hlast_z, diagPts_getElem hn hp1 hpn hq1 hqn (by omega) (by omega)]
    have hs1 : fjordStartIdx n p q (c + 1) = j - 1 := by
      dsimp [fjordStartIdx]; exact ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))
    rw [hs1]
  · intro ed hed
    have hm := chainEdges_mem hed
    have hbd : ∀ pt ∈ diagChain n p q c,
        pt.1 ≤ n - 1 ∧ 2 ≤ pt.2 ∧ (c : ℤ) ≤ pt.1 + pt.2 ∧ pt.1 + pt.2 ≤ c + 1 := fun pt hp ↦ by
      rcases hmem_pt pt hp with h | h
      · have m := mem_diagPts_props hn hp1 hpn hq1 hqn hc5 (by omega) h; omega
      · have m := mem_diagPts_props hn hp1 hpn hq1 hqn (by omega) (by omega) h; omega
    have b1 := hbd _ hm.1; have b2 := hbd _ hm.2
    rw [hdiag_eq, chainEdges_append_tail hrun_ne (List.cons_ne_nil _ _) hrun_last,
      List.mem_append] at hed
    rcases hed with h | h
    · exact ⟨(hrun.1 ed h).1, (hrun.1 ed h).2, b1.1, b2.1, b1.2.1, b2.2.1, b1.2.2.1, b1.2.2.2,
        b2.2.2.1, b2.2.2.2⟩
    · exact ⟨(hed_z ed h).1, (hed_z ed h).2, b1.1, b2.1, b1.2.1, b2.2.1, b1.2.2.1, b1.2.2.2,
        b2.2.2.1, b2.2.2.2⟩
  · rw [hdiag_eq, chainSqSum_append_tail hrun_ne (List.cons_ne_nil _ _) hrun_last, Nat.cast_add,
      hrun.2]; dsimp only [diagZigzag]; rw [hsum_z]
    have hgainU : gainU (fjordKEff n p q c) = gainF (fjordKEff n p q c) (j : ℤ) := by
      dsimp [j]; rw [fjordJ_eq hn hc5 hc3, gainU_eq_gainF_ceil]
    rw [hgainU, gainF_def]; dsimp [A, e]
    zify [show j ≤ Lc.length from hse.2, show s ≤ Lc.length - j from hse.1]; ring

/-- Initial vertical boundary prefix `[(1, 1), (1, 2), (1, 3), (1, 4)]` of `fjordVertices`. -/
def fjordInit : List (ℤ × ℤ) := [(1, 1), (1, 2), (1, 3), (1, 4)]

/-- Definitional equation for `fjordInit`. -/
lemma fjordInit_def : fjordInit = [(1, 1), (1, 2), (1, 3), (1, 4)] := by rfl

/-- Inductive endpoint, permutation, edge-list, and squared-sum properties for the first `k`
diagonal steps appended to `fjordInit`. -/
lemma init_diagLoop_props_aux {n p q : ℕ} (hn : 5 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n - 3)
    (hq1 : 1 ≤ q) (hqn : q ≤ n - 3) (k : ℕ) (hk : 5 + k ≤ 2 * n - 2) :
    let ch := fjordInit ++ (List.range' 5 k).flatMap (fjordDiagStep n p q)
    ch ≠ [] ∧
      (∀ hne : ch ≠ [], ch.getLast hne =
        (((diagXLo n (5 + k) + fjordStartIdx n p q (5 + k) : ℕ) : ℤ),
          ((5 + k : ℕ) : ℤ) - (diagXLo n (5 + k) + fjordStartIdx n p q (5 + k) : ℕ))) ∧
      ch.Perm ([(1, 1), (1, 2), (1, 3)] ++ (List.range' 5 k).flatMap (diagPts n p q) ++
        (diagPts n p q (5 + k)).take (fjordStartIdx n p q (5 + k) + 1)) ∧
      chainEdges ch =
        chainEdges fjordInit ++ (List.range' 5 k).flatMap (fun c ↦ chainEdges (diagChain n p q c)) ∧
      (chainSqSum ch : ℤ) =
        3 + ∑ c ∈ Finset.Ico 5 (5 + k), (chainSqSum (diagChain n p q c) : ℤ) := by
  induction k with
  | zero =>
    have h5_len : 0 < (diagPts n p q 5).length := by
      rw [diagPts_length hn hp1 hpn hq1 hqn (by omega) (by omega)]
      dsimp [diagXLo, diagXHi]; split_ifs <;> omega
    have h5_0 : (diagPts n p q 5)[0]'h5_len = (1, 4) := by
      rw [diagPts_getElem hn hp1 hpn hq1 hqn (by omega) (by omega)]
      dsimp [diagXLo]; rw [show max 1 (5 - n) = 1 by omega]; norm_num
    have htake : (diagPts n p q 5).take 1 = [(1, 4)] := by
      rw [← List.drop_zero (l := diagPts n p q 5), ← List.getElem_cons_drop h5_len, h5_0,
        List.take_succ_cons, List.take_zero]
    simp only [List.range'_zero, List.flatMap_nil, List.append_nil, Finset.Ico_self,
      Finset.sum_empty, add_zero]
    refine ⟨by simp [fjordInit], fun _ ↦ ?_, ?_, by simp, ?_⟩
    · simp [fjordInit, diagXLo, fjordStartIdx]; omega
    · simp only [fjordInit, fjordStartIdx, le_refl, ↓reduceIte, zero_add, htake]; rfl
    · simp [fjordInit, chainSqSum_cons_cons, edgeSqLen_def]
  | succ k ih =>
    obtain ⟨ih_ne, ih_last, ih_perm, ih_ed, ih_sum⟩ := ih (by omega)
    obtain ⟨hstep_ne, hstep_perm, hstep_last, _, _⟩ :=
      diagChain_props (n := n) (p := p) (q := q) (c := 5 + k) hn hp1 hpn hq1 hqn (by omega)
        (by omega)
    have hs1 : fjordStartIdx n p q (5 + k + 1) + 1 = fjordJ n p q (5 + k) := by
      have hj := (fjordJ_bounds (p := p) (q := q) hn (c := 5 + k) (by omega) (by omega)).1
      dsimp [fjordStartIdx]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]; omega
    have hdc_ne : diagChain n p q (5 + k) ≠ [] := List.cons_ne_nil _ _
    have hgl : (fjordInit ++ (List.range' 5 k).flatMap (fjordDiagStep n p q)).getLast ih_ne =
        (diagChain n p q (5 + k)).head hdc_ne := by
      rw [ih_last ih_ne]; rfl
    have hcat : fjordInit ++ (List.range' 5 (k + 1)).flatMap (fjordDiagStep n p q) =
        (fjordInit ++ (List.range' 5 k).flatMap (fjordDiagStep n p q)) ++
          (diagChain n p q (5 + k)).tail := by
      rw [List.range'_concat, one_mul, List.flatMap_append, List.flatMap_singleton,
        List.append_assoc]; rfl
    have hstep_t : (diagChain n p q (5 + k)).tail ≠ [] := hstep_ne
    refine ⟨by rw [hcat]; exact List.append_ne_nil_of_left_ne_nil ih_ne _, fun hne ↦ ?_, ?_, ?_, ?_⟩
    · refine (list_getLast_congr hcat hne (List.append_ne_nil_of_right_ne_nil _ hstep_t)).trans ?_
      rw [List.getLast_append_of_ne_nil _ hstep_t, List.getLast_tail hstep_t, hstep_last]
      congr 2
    · rw [List.range'_concat, one_mul, List.flatMap_append, List.flatMap_singleton,
        ← List.append_assoc]
      refine (List.Perm.append ih_perm hstep_perm).trans ?_
      have hjoin : ((diagPts n p q (5 + k)).take (fjordStartIdx n p q (5 + k) + 1)) ++
          (diagPts n p q (5 + k)).drop (fjordStartIdx n p q (5 + k) + 1) = diagPts n p q (5 + k) :=
        List.take_append_drop _ _
      have hcat_pts : (List.range' 5 k).flatMap (diagPts n p q) ++ diagPts n p q (5 + k) =
          (List.range' 5 (k + 1)).flatMap (diagPts n p q) := by
        rw [List.range'_concat, one_mul, List.flatMap_append, List.flatMap_singleton]
      simp only [List.append_assoc]
      rw [← List.append_assoc ((diagPts n p q (5 + k)).take _), hjoin,
        ← List.append_assoc ((List.range' 5 k).flatMap _), hcat_pts,
        show 5 + (k + 1) = 5 + k + 1 by omega, hs1,
        show List.range' 5 k ++ [5 + k] = List.range' 5 (k + 1) by rw [List.range'_concat, one_mul]]
    · rw [hcat, chainEdges_append_tail ih_ne hdc_ne hgl, ih_ed,
        List.range'_concat, one_mul, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    · rw [hcat, chainSqSum_append_tail ih_ne hdc_ne hgl, Nat.cast_add, ih_sum,
        show 5 + (k + 1) = (5 + k) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]; ring

/-- Permutation decomposing `fjordInit ++ fjordDiagLoop n p q` into `[(1, 1), (1, 2), (1, 3)]` plus
all anti-diagonals `diagPts n p q c` for `5 ≤ c ≤ 2 * n - 2`. -/
lemma init_diagLoop_perm {n p q : ℕ} (hn : 5 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n - 3)
    (hq1 : 1 ≤ q) (hqn : q ≤ n - 3) :
    ([(1, 1), (1, 2), (1, 3), (1, 4)] ++ fjordDiagLoop n p q).Perm
      ([(1, 1), (1, 2), (1, 3)] ++ (List.range' 5 (2 * n - 6)).flatMap (diagPts n p q)) := by
  have hp := (init_diagLoop_props_aux hn hp1 hpn hq1 hqn (2 * n - 7) (by omega)).2.2.1
  have hs : fjordStartIdx n p q (5 + (2 * n - 7)) + 1 = 1 := by
    dsimp [fjordStartIdx]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      show 5 + (2 * n - 7) - 1 = 2 * n - 3 by omega, fjordJ_last hn hpn]
  have hlen1 : (diagPts n p q (5 + (2 * n - 7))).length = 1 := by
    rw [diagPts_length hn hp1 hpn hq1 hqn (by omega) (by omega)]
    dsimp [diagXLo, diagXHi]; split_ifs <;> omega
  rw [hs, List.take_of_length_le (by omega), List.append_assoc] at hp
  rwa [show 2 * n - 6 = (2 * n - 7) + 1 by omega, List.range'_concat, one_mul,
    List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]

end Papers.arxiv_2311_03011

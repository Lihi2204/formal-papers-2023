module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Aram Tangboonduangjit,
   "Arndt and De Morgan Integer Compositions", arXiv:2307.12434,
   https://arxiv.org/abs/2307.12434, DOI: https://doi.org/10.5281/zenodo.20597443. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12434.Defs
public import Papers.arxiv_2307_12434.RunDecomp

/-!
# The Second Composition Permutation V

Formalization of the second composition permutation $V : C(n) \to C(n)$ together with its
$h$-statistic and parity characterizations, following Section 3 (Theorem 3.4, Table 6, and
$h$-statistic remarks) and Section 4 (Theorem 4.5) of Brian Hopkins and Aram Tangboonduangjit,
*Arndt and De Morgan Integer Compositions* (`arXiv:2307.12434`):

- **Permutation $V$ on $C(n)$**: defines the forward pairwise map `permVPair` and reverse run map
  `permVRunInv`, proves their inverse and validity properties between `IsValidPairList` and
  `IsValidRunListV`, and packages them into `permV : Equiv.Perm (Composition n)`.
- **Erratum 1 counterexample**: defines the literal `oneRunsU`-based inverse candidate
  `permVLiteralPaperInv` and proves `exists_counterexample_permV_literal_paper_inv` on
  `Composition 2`.
- **Parity and $h$-statistic characterizations**: proves `hasEvenOrBoundedOddParts_permV_iff`,
  equating `HasEvenOrBoundedOddParts (permV n c) j` with `IsGenArndt c (-(2 * j + 1))` for all
  `n, j : ℕ`, together with `hasEvenOrBoundedOddParts_permV_of_maxPairwiseDiff_eq`,
  `two_mul_add_one_mem_blocks_permV_of_maxPairwiseDiff_eq`, and `permV_table6_checks`.

## Main declarations

- `Papers.arxiv_2307_12434.permVPair`, `Papers.arxiv_2307_12434.permVRunInv`,
  `Papers.arxiv_2307_12434.permV`: pairwise forward map, run-based inverse map, and bundled
  permutation `Equiv.Perm (Composition n)`.
- `Papers.arxiv_2307_12434.blocks_permV_apply`,
  `Papers.arxiv_2307_12434.oneRunsV_expandRuns_map_permVPair`,
  `Papers.arxiv_2307_12434.oneRunsV_blocks_permV`,
  `Papers.arxiv_2307_12434.evenPaddedPairs_permV_symm_apply`,
  `Papers.arxiv_2307_12434.blocks_permV_symm_apply`,
  `Papers.arxiv_2307_12434.two_le_snd_permVPair_of_pos`.
- `Papers.arxiv_2307_12434.permVLiteralPaperInv`,
  `Papers.arxiv_2307_12434.exists_counterexample_permV_literal_paper_inv`.
- `Papers.arxiv_2307_12434.hasEvenOrBoundedOddParts_permV_iff`,
  `Papers.arxiv_2307_12434.hasEvenOrBoundedOddParts_permV_of_maxPairwiseDiff_eq`,
  `Papers.arxiv_2307_12434.two_mul_add_one_mem_blocks_permV_of_maxPairwiseDiff_eq`,
  `Papers.arxiv_2307_12434.permV_table6_checks`.

## Source correspondence

Source file: `main.tex` (`arXiv:2307.12434`):

- Section 3, Theorem 3.4 (, `main.tex:311-344`): `permVPair`,
  `permVPair_of_two_mul_sub_one_le`, `permVRunInv`, `permV`, `blocks_permV_apply`,
  `oneRunsV_blocks_permV`, `evenPaddedPairs_permV_symm_apply`, `blocks_permV_symm_apply`.
- Section 3, Table 6 (, `main.tex:319-336`): `permV_table6_checks`.
- Section 3, $h$-statistic remark and Section 4, Theorem 4.5 (`main.tex:346, 553`):
  `hasEvenOrBoundedOddParts_permV_iff`, `hasEvenOrBoundedOddParts_permV_of_maxPairwiseDiff_eq`,
  `two_mul_add_one_mem_blocks_permV_of_maxPairwiseDiff_eq`.

## Formalization Notes

1. Proof of Theorem 3.4 (`main.tex:339-343`): the proof describes partitioning `c` into runs
   `(1^j, ℓ)` with a terminal run `1^j` treated as `(1^{j-1}, 1)` (`oneRunsU`), and then applying
   the three-case run formula (`main.tex:340-342`). On compositions ending in `1^j` (such as
   `[1, 1]` for `n = 2`), `(1, 1)` falls in the third branch and maps back to `[1, 1]` instead of
   `[2]`, so the literal formula fails to invert `permV` and fails to be injective on
   `Composition 2` (`exists_counterexample_permV_literal_paper_inv`). Representing a terminal run
   `1^j` as `(1^j, 0)` (`oneRunsV`) places it in the `ℓ = 2 * m` (`m = 0`) branch and yields the
   true inverse of `permV`.
-/

public section

namespace Papers.arxiv_2307_12434

open Composition
open scoped Finset

/-! ### Pairwise and run-level maps for permutation V -/

/-- Pairwise forward map for the permutation $V$: sends `(a, b)` to `(a - b, 2 * b)` when
`b ≤ a` (i.e. `(b : ℤ) - (a : ℤ) < 1`), and to `(a + b - 2 * k - 1, 2 * k + 1)` with
`k = (b - a + 1) / 2` when `a < b`. -/
def permVPair (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 ≤ p.1 then (p.1 - p.2, 2 * p.2)
  else
    let k := (p.2 - p.1 + 1) / 2
    (p.1 + p.2 - 2 * k - 1, 2 * k + 1)

theorem permVPair_def (p : ℕ × ℕ) :
    permVPair p =
      if p.2 ≤ p.1 then (p.1 - p.2, 2 * p.2)
      else
        let k := (p.2 - p.1 + 1) / 2
        (p.1 + p.2 - 2 * k - 1, 2 * k + 1) := by rfl

@[simp, grind =] theorem permVPair_of_le {p : ℕ × ℕ} (hp : p.2 ≤ p.1) :
    permVPair p = (p.1 - p.2, 2 * p.2) := by
  simp [permVPair_def, hp]

theorem permVPair_of_lt {p : ℕ × ℕ} (hp : p.1 < p.2) :
    permVPair p =
      (p.1 + p.2 - 2 * ((p.2 - p.1 + 1) / 2) - 1, 2 * ((p.2 - p.1 + 1) / 2) + 1) := by
  simp [permVPair_def, not_le.mpr hp]

/-- Piecewise interval evaluation of `permVPair`: when `1 ≤ k` and
`2 * k - 1 ≤ (p.2 : ℤ) - (p.1 : ℤ) < 2 * k + 1`,
`permVPair p = (p.1 + p.2 - 2 * k - 1, 2 * k + 1)`. -/
theorem permVPair_of_two_mul_sub_one_le {p : ℕ × ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hle : 2 * (k : ℤ) - 1 ≤ (p.2 : ℤ) - (p.1 : ℤ))
    (hlt : (p.2 : ℤ) - (p.1 : ℤ) < 2 * (k : ℤ) + 1) :
    permVPair p = (p.1 + p.2 - 2 * k - 1, 2 * k + 1) := by
  have hlt_nat : p.1 < p.2 := by omega
  have hk_eq : (p.2 - p.1 + 1) / 2 = k := by omega
  rw [permVPair_of_lt hlt_nat, hk_eq]

/-- Reverse run map for the permutation $V$ on `V`-run descriptors `(j, ℓ)` (where a terminal
run of `j` ones is encoded as `(j, 0)`):
- if `ℓ = 2 * m` (even, including `m = 0`): `(j + m, m)`;
- if `j = 2 * k` and `ℓ = 2 * m - 1`: `(k + 1, k + 2 * m - 2)`;
- if `j = 2 * k - 1` and `ℓ = 2 * m - 1`: `(k, k + 2 * m - 2)`. -/
def permVRunInv (r : ℕ × ℕ) : ℕ × ℕ :=
  if r.2 % 2 = 0 then (r.1 + r.2 / 2, r.2 / 2)
  else if r.1 % 2 = 0 then (r.1 / 2 + 1, r.1 / 2 + 2 * ((r.2 + 1) / 2) - 2)
  else ((r.1 + 1) / 2, (r.1 + 1) / 2 + 2 * ((r.2 + 1) / 2) - 2)

theorem permVRunInv_def (r : ℕ × ℕ) :
    permVRunInv r =
      if r.2 % 2 = 0 then (r.1 + r.2 / 2, r.2 / 2)
      else if r.1 % 2 = 0 then (r.1 / 2 + 1, r.1 / 2 + 2 * ((r.2 + 1) / 2) - 2)
      else ((r.1 + 1) / 2, (r.1 + 1) / 2 + 2 * ((r.2 + 1) / 2) - 2) := by rfl

@[simp] theorem permVRunInv_of_snd_even {r : ℕ × ℕ} (hr : r.2 % 2 = 0) :
    permVRunInv r = (r.1 + r.2 / 2, r.2 / 2) := by
  simp [permVRunInv_def, hr]

theorem permVRunInv_of_snd_odd_fst_even {r : ℕ × ℕ} (hr2 : r.2 % 2 ≠ 0) (hr1 : r.1 % 2 = 0) :
    permVRunInv r = (r.1 / 2 + 1, r.1 / 2 + 2 * ((r.2 + 1) / 2) - 2) := by
  simp [permVRunInv_def, hr2, hr1]

theorem permVRunInv_of_snd_odd_fst_odd {r : ℕ × ℕ} (hr2 : r.2 % 2 ≠ 0) (hr1 : r.1 % 2 ≠ 0) :
    permVRunInv r = ((r.1 + 1) / 2, (r.1 + 1) / 2 + 2 * ((r.2 + 1) / 2) - 2) := by
  simp [permVRunInv_def, hr2, hr1]

/-- For any pair `p` with `0 < p.1`, `permVRunInv (permVPair p) = p`. -/
theorem permVRunInv_permVPair {p : ℕ × ℕ} (hp : 0 < p.1) : permVRunInv (permVPair p) = p := by
  by_cases hle : p.2 ≤ p.1
  · rw [permVPair_of_le hle, permVRunInv_of_snd_even (by omega)]
    ext <;> dsimp only <;> omega
  · have hlt : p.1 < p.2 := not_le.mp hle
    rw [permVPair_of_lt hlt]
    have hodd : (2 * ((p.2 - p.1 + 1) / 2) + 1) % 2 ≠ 0 := by omega
    by_cases hev : (p.1 + p.2 - 2 * ((p.2 - p.1 + 1) / 2) - 1) % 2 = 0
    · rw [permVRunInv_of_snd_odd_fst_even hodd hev]
      ext <;> dsimp only <;> omega
    · rw [permVRunInv_of_snd_odd_fst_odd hodd hev]
      ext <;> dsimp only <;> omega

/-- For any valid `V`-run entry `r` (`2 ≤ r.2 ∨ (r.2 = 0 ∧ 1 ≤ r.1)`),
`permVPair (permVRunInv r) = r`. -/
theorem permVPair_permVRunInv {r : ℕ × ℕ} (hr : 2 ≤ r.2 ∨ (r.2 = 0 ∧ 1 ≤ r.1)) :
    permVPair (permVRunInv r) = r := by
  by_cases hr2 : r.2 % 2 = 0
  · rw [permVRunInv_of_snd_even hr2, permVPair_of_le (by dsimp only; omega)]
    ext <;> dsimp only <;> omega
  · have hge3 : 3 ≤ r.2 := by omega
    by_cases hr1 : r.1 % 2 = 0
    · rw [permVRunInv_of_snd_odd_fst_even hr2 hr1]
      rw [permVPair_of_lt (by dsimp only; omega)]
      ext <;> dsimp only <;> omega
    · rw [permVRunInv_of_snd_odd_fst_odd hr2 hr1]
      rw [permVPair_of_lt (by dsimp only; omega)]
      ext <;> dsimp only <;> omega

/-- For `0 < p.1`, `permVPair p` preserves the coordinate sum `p.1 + p.2`. -/
theorem sum_permVPair {p : ℕ × ℕ} (hp : 0 < p.1) :
    (permVPair p).1 + (permVPair p).2 = p.1 + p.2 := by
  by_cases hle : p.2 ≤ p.1
  · rw [permVPair_of_le hle]; dsimp only; omega
  · rw [permVPair_of_lt (not_le.mp hle)]; dsimp only; omega

/-- For `2 ≤ r.2 ∨ (r.2 = 0 ∧ 1 ≤ r.1)`, `permVRunInv r` preserves the coordinate sum
`r.1 + r.2`. -/
theorem sum_permVRunInv {r : ℕ × ℕ} (hr : 2 ≤ r.2 ∨ (r.2 = 0 ∧ 1 ≤ r.1)) :
    (permVRunInv r).1 + (permVRunInv r).2 = r.1 + r.2 := by
  by_cases hr2 : r.2 % 2 = 0
  · rw [permVRunInv_of_snd_even hr2]; dsimp only; omega
  · have hge3 : 3 ≤ r.2 := by omega
    by_cases hr1 : r.1 % 2 = 0
    · rw [permVRunInv_of_snd_odd_fst_even hr2 hr1]; dsimp only; omega
    · rw [permVRunInv_of_snd_odd_fst_odd hr2 hr1]; dsimp only; omega

/-- Every entry `r` in a valid `V`-run list satisfies `2 ≤ r.2 ∨ (r.2 = 0 ∧ 1 ≤ r.1)`. -/
theorem spec_of_mem_of_isValidRunListV {rs : List (ℕ × ℕ)} (hrs : IsValidRunListV rs)
    {r : ℕ × ℕ} (hr : r ∈ rs) : 2 ≤ r.2 ∨ (r.2 = 0 ∧ 1 ≤ r.1) := by
  match rs with
  | [] => simp at hr
  | [s] =>
    simp only [List.mem_singleton] at hr
    exact hr ▸ (isValidRunListV_singleton_iff s).mp hrs
  | s :: t :: rest =>
    rw [isValidRunListV_cons_cons_iff] at hrs
    exact (List.mem_cons.mp hr).elim (fun h ↦ h ▸ Or.inl hrs.1)
      (spec_of_mem_of_isValidRunListV hrs.2)

/-- Any pair `p` with positive second coordinate is mapped by `permVPair` to a run descriptor
whose second coordinate is at least `2`. -/
theorem two_le_snd_permVPair_of_pos {p : ℕ × ℕ} (hp2 : 0 < p.2) :
    2 ≤ (permVPair p).2 := by
  by_cases hle : p.2 ≤ p.1
  · rw [permVPair_of_le hle]; dsimp only; omega
  · rw [permVPair_of_lt (not_le.mp hle)]; dsimp only; omega

private lemma pos_fst_permVRunInv_of_spec {r : ℕ × ℕ} (hr : 2 ≤ r.2 ∨ (r.2 = 0 ∧ 1 ≤ r.1)) :
    0 < (permVRunInv r).1 := by
  by_cases hr2 : r.2 % 2 = 0
  · rw [permVRunInv_of_snd_even hr2]; dsimp only; omega
  · by_cases hr1 : r.1 % 2 = 0
    · rw [permVRunInv_of_snd_odd_fst_even hr2 hr1]; dsimp only; omega
    · rw [permVRunInv_of_snd_odd_fst_odd hr2 hr1]; dsimp only; omega

private lemma pos_snd_permVRunInv_of_two_le {r : ℕ × ℕ} (hr : 2 ≤ r.2) :
    0 < (permVRunInv r).2 := by
  by_cases hr2 : r.2 % 2 = 0
  · rw [permVRunInv_of_snd_even hr2]; dsimp only; omega
  · by_cases hr1 : r.1 % 2 = 0
    · rw [permVRunInv_of_snd_odd_fst_even hr2 hr1]; dsimp only; omega
    · rw [permVRunInv_of_snd_odd_fst_odd hr2 hr1]; dsimp only; omega

/-- Mapping a valid pair list by `permVPair` produces a valid `V`-run list. -/
theorem isValidRunListV_map_permVPair {ps : List (ℕ × ℕ)} (hps : IsValidPairList ps) :
    IsValidRunListV (ps.map permVPair) := by
  match ps with
  | [] => simp
  | [p] =>
    rw [isValidPairList_singleton_iff] at hps
    rw [List.map_singleton, isValidRunListV_singleton_iff]
    by_cases hp0 : p.2 = 0
    · rw [permVPair_of_le (by omega)]; dsimp only; omega
    · exact Or.inl (two_le_snd_permVPair_of_pos (Nat.pos_of_ne_zero hp0))
  | p :: q :: rest =>
    rw [isValidPairList_cons_cons_iff] at hps
    rw [List.map_cons, List.map_cons, isValidRunListV_cons_cons_iff]
    exact ⟨two_le_snd_permVPair_of_pos hps.2.1, isValidRunListV_map_permVPair hps.2.2⟩

/-- Mapping a valid `V`-run list by `permVRunInv` produces a valid pair list. -/
theorem isValidPairList_map_permVRunInv {rs : List (ℕ × ℕ)} (hrs : IsValidRunListV rs) :
    IsValidPairList (rs.map permVRunInv) := by
  match rs with
  | [] => simp
  | [r] =>
    rw [isValidRunListV_singleton_iff] at hrs
    rw [List.map_singleton, isValidPairList_singleton_iff]
    exact pos_fst_permVRunInv_of_spec hrs
  | r :: s :: rest =>
    rw [isValidRunListV_cons_cons_iff] at hrs
    rw [List.map_cons, List.map_cons, isValidPairList_cons_cons_iff]
    exact ⟨pos_fst_permVRunInv_of_spec (Or.inl hrs.1), pos_snd_permVRunInv_of_two_le hrs.1,
      isValidPairList_map_permVRunInv hrs.2⟩

/-- The permutation $V$ of `Composition n`: maps each pair `(a, b)` in `evenPaddedPairs c` via
`permVPair` and expands the resulting `V`-run list via `expandRuns`. Its inverse decomposes
`d.blocks` via `oneRunsV` and applies `permVRunInv` to each run descriptor. -/
def permV (n : ℕ) : Equiv.Perm (Composition n) where
  toFun c :=
    { blocks := expandRuns ((evenPaddedPairs c).map permVPair)
      blocks_pos := fun hx ↦ pos_of_mem_expandRuns hx
      blocks_sum := by
        rw [sum_expandRuns, List.map_map]
        have hmap :
            ((evenPaddedPairs c).map ((fun r ↦ r.1 + r.2) ∘ permVPair)) =
              (evenPaddedPairs c).map fun p ↦ p.1 + p.2 :=
          List.map_congr_left fun p hp ↦
            sum_permVPair (pos_fst_of_mem_of_isValidPairList (isValidPairList_evenPaddedPairs c) hp)
        rw [hmap, sum_evenPaddedPairs] }
  invFun d :=
    let rs := oneRunsV d.blocks
    have hrs : IsValidRunListV rs := isValidRunListV_oneRunsV fun _ hx ↦ d.blocks_pos hx
    have hps : IsValidPairList (rs.map permVRunInv) := isValidPairList_map_permVRunInv hrs
    have hsum : ((rs.map permVRunInv).map fun p ↦ p.1 + p.2).sum = n := by
      rw [List.map_map]
      have hmap :
          (rs.map ((fun p ↦ p.1 + p.2) ∘ permVRunInv)) = rs.map fun r ↦ r.1 + r.2 :=
        List.map_congr_left fun r hr ↦ sum_permVRunInv (spec_of_mem_of_isValidRunListV hrs hr)
      rw [hmap, sum_oneRunsV, d.blocks_sum]
    ofValidPairList (rs.map permVRunInv) hps hsum
  left_inv c := by
    apply evenPaddedPairs_injective
    dsimp only
    rw [evenPaddedPairs_ofValidPairList]
    have hvalid : IsValidRunListV ((evenPaddedPairs c).map permVPair) :=
      isValidRunListV_map_permVPair (isValidPairList_evenPaddedPairs c)
    rw [oneRunsV_expandRuns hvalid, List.map_map]
    have hmap :
        ((evenPaddedPairs c).map (permVRunInv ∘ permVPair)) = (evenPaddedPairs c).map id :=
      List.map_congr_left fun p hp ↦
        permVRunInv_permVPair
          (pos_fst_of_mem_of_isValidPairList (isValidPairList_evenPaddedPairs c) hp)
    simpa using hmap
  right_inv d := by
    ext1
    dsimp only
    rw [evenPaddedPairs_ofValidPairList, List.map_map]
    have hrs : IsValidRunListV (oneRunsV d.blocks) :=
      isValidRunListV_oneRunsV fun _ hx ↦ d.blocks_pos hx
    have hmap :
        ((oneRunsV d.blocks).map (permVPair ∘ permVRunInv)) = (oneRunsV d.blocks).map id :=
      List.map_congr_left fun r hr ↦
        permVPair_permVRunInv (spec_of_mem_of_isValidRunListV hrs hr)
    rw [hmap, List.map_id, expandRuns_oneRunsV fun _ hx ↦ d.blocks_pos hx]

@[simp] theorem blocks_permV_apply (n : ℕ) (c : Composition n) :
    (permV n c).blocks = expandRuns ((evenPaddedPairs c).map permVPair) := by rfl

@[simp] theorem oneRunsV_expandRuns_map_permVPair (n : ℕ) (c : Composition n) :
    oneRunsV (expandRuns ((evenPaddedPairs c).map permVPair)) =
      (evenPaddedPairs c).map permVPair :=
  oneRunsV_expandRuns (isValidRunListV_map_permVPair (isValidPairList_evenPaddedPairs c))

theorem oneRunsV_blocks_permV (n : ℕ) (c : Composition n) :
    oneRunsV (permV n c).blocks = (evenPaddedPairs c).map permVPair := by
  simp

@[simp] theorem evenPaddedPairs_permV_symm_apply (n : ℕ) (d : Composition n) :
    evenPaddedPairs ((permV n).symm d) = (oneRunsV d.blocks).map permVRunInv := by
  dsimp only [permV, Equiv.coe_fn_symm_mk]
  rw [evenPaddedPairs_ofValidPairList]

theorem blocks_permV_symm_apply (n : ℕ) (d : Composition n) :
    ((permV n).symm d).blocks = unpadPairs ((oneRunsV d.blocks).map permVRunInv) := by
  dsimp only [permV, Equiv.coe_fn_symm_mk]
  rw [blocks_ofValidPairList]

/-! ### Counterexample to the literal `oneRunsU`-based inverse formula -/

/-- Literal reverse block-list formula decomposing `d.blocks` via `oneRunsU` (representing a
terminal run `1^j` as `(j - 1, 1)`) before applying `permVRunInv`. -/
def permVLiteralPaperInv (n : ℕ) (d : Composition n) : List ℕ :=
  unpadPairs ((oneRunsU d.blocks).map permVRunInv)

theorem permVLiteralPaperInv_def (n : ℕ) (d : Composition n) :
    permVLiteralPaperInv n d = unpadPairs ((oneRunsU d.blocks).map permVRunInv) := by rfl

/-- Counterexample on `Composition 2` showing that `permVLiteralPaperInv 2` fails to invert
`permV 2` and fails to be injective: `permV 2 (single 2 _) = ones 2`, while
`permVLiteralPaperInv 2` maps both `single 2 _` (`[2]`) and `ones 2` (`[1, 1]`) to `[1, 1]`. -/
theorem exists_counterexample_permV_literal_paper_inv :
    ∃ c d : Composition 2, c ≠ d ∧
      permV 2 c = ones 2 ∧
      permVLiteralPaperInv 2 (permV 2 c) ≠ c.blocks ∧
      permVLiteralPaperInv 2 c = permVLiteralPaperInv 2 d := by
  refine ⟨single 2 (by omega), ones 2, ?_, ?_, ?_, ?_⟩
  · intro h
    have hb := congrArg Composition.blocks h
    simp at hb
  · ext1
    simp [evenPaddedPairs_def]
  · have hV : (permV 2 (single 2 (by omega))).blocks = [1, 1] := by
      simp [evenPaddedPairs_def]
    have hrun : oneRunsU [1, 1] = [(1, 1)] := by
      simp only [oneRunsU_one_cons, oneRunsU_nil]
    have hval : permVLiteralPaperInv 2 (permV 2 (single 2 (by omega))) = [1, 1] := by
      rw [permVLiteralPaperInv_def, hV, hrun]
      simp [permVRunInv_of_snd_odd_fst_odd]
    rw [hval]
    simp
  · have hrun_c : oneRunsU (single 2 (by omega)).blocks = [(0, 2)] := by
      simp only [single_blocks, oneRunsU_cons_of_ne_one (by decide : 2 ≠ 1), oneRunsU_nil]
    have hrun_d : oneRunsU (ones 2).blocks = [(1, 1)] := by
      simp only [ones_blocks, List.replicate_succ, List.replicate_zero, oneRunsU_one_cons,
        oneRunsU_nil]
    rw [permVLiteralPaperInv_def, permVLiteralPaperInv_def, hrun_c, hrun_d]
    simp [permVRunInv_of_snd_even, permVRunInv_of_snd_odd_fst_odd]

/-! ### Parity and h-statistic characterizations of V -/

private lemma permVPair_part_cond_iff {p : ℕ × ℕ} {j : ℕ} :
    (∀ x ∈ expandRun (permVPair p), Even x ∨ (Odd x ∧ x ≤ 2 * j + 1)) ↔
      (p.2 : ℤ) + (-(2 * (j : ℤ) + 1)) < (p.1 : ℤ) := by
  by_cases hle : p.2 ≤ p.1
  · rw [permVPair_of_le hle]
    refine ⟨fun _ ↦ by omega, fun _ x hx ↦ ?_⟩
    rcases mem_expandRun_iff.mp hx with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inr ⟨odd_one, by omega⟩
    · exact Or.inl ⟨p.2, by dsimp only; omega⟩
  · have hlt : p.1 < p.2 := not_le.mp hle
    rw [permVPair_of_lt hlt]
    set k := (p.2 - p.1 + 1) / 2
    have hmem : 2 * k + 1 ∈ expandRun (p.1 + p.2 - 2 * k - 1, 2 * k + 1) :=
      mem_expandRun_iff.mpr (Or.inr ⟨by omega, rfl⟩)
    constructor
    · intro hall
      rcases hall (2 * k + 1) hmem with heven | ⟨_, hle_j⟩
      · exfalso
        rcases heven with ⟨m, hm⟩
        omega
      · omega
    · intro hlt_int x hx
      rcases mem_expandRun_iff.mp hx with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr ⟨odd_one, by omega⟩
      · exact Or.inr ⟨⟨k, rfl⟩, by omega⟩

/-- Exact parity-boundedness characterization of `permV`: for all `n, j : ℕ` and
`c : Composition n`, `permV n c` has parts even or odd `≤ 2 * j + 1` iff
`IsGenArndt c (-(2 * j + 1))`. -/
theorem hasEvenOrBoundedOddParts_permV_iff {n j : ℕ} {c : Composition n} :
    HasEvenOrBoundedOddParts (permV n c) j ↔ IsGenArndt c (-(2 * (j : ℤ) + 1)) := by
  rw [hasEvenOrBoundedOddParts_def, blocks_permV_apply,
    isGenArndt_iff_evenPaddedPairs_of_nonpos (by omega)]
  constructor
  · intro hall p hp
    refine permVPair_part_cond_iff.mp fun x hx ↦ hall x ?_
    exact mem_expandRuns_iff.mpr ⟨permVPair p, List.mem_map_of_mem hp, hx⟩
  · intro hall x hx
    rcases mem_expandRuns_iff.mp hx with ⟨r, hr, hrx⟩
    rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
    exact permVPair_part_cond_iff.mpr (hall p hp) x hrx

/-- For `1 ≤ n`, if `maxPairwiseDiff c` is `2 * j - 1` or `2 * j`, then `permV n c` has parts
that are even or odd integers at most `2 * j + 1`. -/
theorem hasEvenOrBoundedOddParts_permV_of_maxPairwiseDiff_eq {n j : ℕ} (hn : 1 ≤ n)
    {c : Composition n}
    (hc : maxPairwiseDiff c = 2 * (j : ℤ) - 1 ∨ maxPairwiseDiff c = 2 * (j : ℤ)) :
    HasEvenOrBoundedOddParts (permV n c) j := by
  rw [hasEvenOrBoundedOddParts_permV_iff,
    isGenArndt_iff_maxPairwiseDiff_lt hn (by omega : -(2 * (j : ℤ) + 1) ≤ 0)]
  rcases hc with h | h <;> omega

/-- Sharpness of `hasEvenOrBoundedOddParts_permV_of_maxPairwiseDiff_eq`: when `1 ≤ n`, `1 ≤ j`,
and `maxPairwiseDiff c` is `2 * j - 1` or `2 * j`, the odd part `2 * j + 1` actually occurs in
`(permV n c).blocks`. -/
theorem two_mul_add_one_mem_blocks_permV_of_maxPairwiseDiff_eq {n j : ℕ} (hn : 1 ≤ n)
    (hj : 1 ≤ j) {c : Composition n}
    (hc : maxPairwiseDiff c = 2 * (j : ℤ) - 1 ∨ maxPairwiseDiff c = 2 * (j : ℤ)) :
    2 * j + 1 ∈ (permV n c).blocks := by
  obtain ⟨p, hp, hdiff⟩ := exists_mem_evenPaddedPairs_eq_maxPairwiseDiff hn c
  have hle : 2 * (j : ℤ) - 1 ≤ (p.2 : ℤ) - (p.1 : ℤ) := by rcases hc with h | h <;> omega
  have hlt : (p.2 : ℤ) - (p.1 : ℤ) < 2 * (j : ℤ) + 1 := by rcases hc with h | h <;> omega
  have hp_eq := permVPair_of_two_mul_sub_one_le hj hle hlt
  rw [blocks_permV_apply, mem_expandRuns_iff]
  refine ⟨permVPair p, List.mem_map_of_mem hp, ?_⟩
  rw [hp_eq, mem_expandRun_iff]
  exact Or.inr ⟨by omega, rfl⟩

/-! ### Small-value benchmarks for `permV 5` (Table 6) -/

/-- Small-value Table 6 benchmark checks for `permV 5` on `[4, 1]`, `[2, 3]`, `[1, 4]`, and
`[1, 3, 1]`. -/
theorem permV_table6_checks :
    (∃ c : Composition 5, c.blocks = [4, 1] ∧ (permV 5 c).blocks = [1, 1, 1, 2]) ∧
      (∃ c : Composition 5, c.blocks = [2, 3] ∧ (permV 5 c).blocks = [1, 1, 3]) ∧
      (∃ c : Composition 5, c.blocks = [1, 4] ∧ (permV 5 c).blocks = [5]) ∧
      (∃ c : Composition 5, c.blocks = [1, 3, 1] ∧ permV 5 c = c) := by
  refine ⟨⟨⟨[4, 1], by decide, by decide⟩, rfl, ?_⟩,
    ⟨⟨[2, 3], by decide, by decide⟩, rfl, ?_⟩,
    ⟨⟨[1, 4], by decide, by decide⟩, rfl, ?_⟩,
    ⟨⟨[1, 3, 1], by decide, by decide⟩, rfl, ?_⟩⟩
  · simp [evenPaddedPairs_def, expandRun_of_ne_zero]
  · simp [evenPaddedPairs_def, permVPair_of_lt (p := (2, 3)) (by decide)]
  · simp [evenPaddedPairs_def, permVPair_of_lt (p := (1, 4)) (by decide)]
  · ext1
    simp [evenPaddedPairs_def, permVPair_of_lt (p := (1, 3)) (by decide)]

end Papers.arxiv_2307_12434

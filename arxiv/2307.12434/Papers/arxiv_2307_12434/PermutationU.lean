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
# The First Composition Permutation U

Formalization of the first composition permutation $U : C(n) \to C(n)$ together with its
$h$-statistic and parity characterizations, following Section 3 (Theorem 3.1 and $h$-statistic
remarks) and Section 4 (Theorem 4.4) of Brian Hopkins and Aram Tangboonduangjit,
*Arndt and De Morgan Integer Compositions* (`arXiv:2307.12434`).

## Main declarations

- `Papers.arxiv_2307_12434.permUPair`, `Papers.arxiv_2307_12434.permURunInv`,
  `Papers.arxiv_2307_12434.permU`: pairwise forward map, run-based inverse map, and bundled
  permutation `Equiv.Perm (Composition n)`.
- `Papers.arxiv_2307_12434.blocks_permU_apply`, `Papers.arxiv_2307_12434.oneRunsU_blocks_permU`,
  `Papers.arxiv_2307_12434.evenPaddedPairs_permU_symm_apply`,
  `Papers.arxiv_2307_12434.blocks_permU_symm_apply`.
- `Papers.arxiv_2307_12434.hasOddOrBoundedEvenParts_permU_iff`,
  `Papers.arxiv_2307_12434.hasOddParts_permU_iff`,
  `Papers.arxiv_2307_12434.hasOddOrBoundedEvenParts_permU_iff_maxPairwiseDiff_lt`,
  `Papers.arxiv_2307_12434.hasOddParts_permU_of_maxPairwiseDiff_lt_zero`,
  `Papers.arxiv_2307_12434.hasOddOrBoundedEvenParts_permU_of_maxPairwiseDiff_eq`,
  `Papers.arxiv_2307_12434.two_mul_mem_blocks_permU_of_maxPairwiseDiff_eq`.

## Source correspondence

Source file: `main.tex` (`arXiv:2307.12434`):

- Section 3, Theorem 3.1 (, `main.tex:203-241`): `permUPair`,
  `permUPair_of_two_mul_sub_two_le`, `permURunInv`, `permURunInv_of_odd`,
  `permURunInv_of_even_even`, `permURunInv_of_odd_even`, `permU`.
- Section 3, Table 3 (, `main.tex:211-227`): `blocks_permU_five_23`,
  `blocks_permU_five_131`, `blocks_permU_five_14`.
- Section 3, $h$-statistic remarks (`main.tex:251`) and Section 4, Theorem 4.4
  (, `main.tex:541-544`): `hasOddOrBoundedEvenParts_permU_iff`,
  `hasOddParts_permU_iff`, `hasOddOrBoundedEvenParts_permU_iff_maxPairwiseDiff_lt`,
  `hasOddParts_permU_of_maxPairwiseDiff_lt_zero`,
  `hasOddOrBoundedEvenParts_permU_of_maxPairwiseDiff_eq`,
  `two_mul_mem_blocks_permU_of_maxPairwiseDiff_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_12434

open Composition
open scoped Finset

/-! ### Pairwise and run maps for the permutation U -/

/-- Pairwise map sending a pair `(a, b)` to a run `(j, ℓ)` of `j` ones followed by `ℓ` under the
permutation `U`: if `b < a`, `(a - b - 1, 2 * b + 1)`; otherwise `(a + b - 2 * k, 2 * k)` where
`k = (b - a) / 2 + 1`. -/
def permUPair (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 < p.1 then (p.1 - p.2 - 1, 2 * p.2 + 1)
  else let k := (p.2 - p.1) / 2 + 1; (p.1 + p.2 - 2 * k, 2 * k)

theorem permUPair_def (p : ℕ × ℕ) :
    permUPair p =
      if p.2 < p.1 then (p.1 - p.2 - 1, 2 * p.2 + 1)
      else let k := (p.2 - p.1) / 2 + 1; (p.1 + p.2 - 2 * k, 2 * k) := by rfl

@[simp] theorem permUPair_of_lt {p : ℕ × ℕ} (hp : p.2 < p.1) :
    permUPair p = (p.1 - p.2 - 1, 2 * p.2 + 1) := by
  simp [permUPair_def, hp]

/-- Evaluation of `permUPair` on pairs `(a, b)` with `a ≤ b`. -/
theorem permUPair_of_le {p : ℕ × ℕ} (hp : p.1 ≤ p.2) :
    permUPair p =
      (p.1 + p.2 - 2 * ((p.2 - p.1) / 2 + 1), 2 * ((p.2 - p.1) / 2 + 1)) := by
  simp [permUPair_def, Nat.not_lt.mpr hp]

/-- Specification of `permUPair` on the band `2 * k - 2 ≤ p.2 - p.1 < 2 * k` for `1 ≤ k`. -/
theorem permUPair_of_two_mul_sub_two_le {p : ℕ × ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hle : 2 * (k : ℤ) - 2 ≤ (p.2 : ℤ) - (p.1 : ℤ))
    (hlt : (p.2 : ℤ) - (p.1 : ℤ) < 2 * (k : ℤ)) :
    permUPair p = (p.1 + p.2 - 2 * k, 2 * k) := by
  have hp : p.1 ≤ p.2 := by omega
  have hk_eq : (p.2 - p.1) / 2 + 1 = k := by omega
  rw [permUPair_of_le hp, hk_eq]

/-- Every image run `permUPair p` has second coordinate at least `1`. -/
theorem one_le_snd_permUPair (p : ℕ × ℕ) : 1 ≤ (permUPair p).2 := by
  by_cases hp : p.2 < p.1
  · simp [hp]
  · rw [permUPair_of_le (Nat.le_of_not_lt hp)]; dsimp; omega

/-- The image run `permUPair p` has second coordinate at least `2` iff `0 < p.2`
(assuming `0 < p.1`). -/
theorem two_le_snd_permUPair_iff {p : ℕ × ℕ} (hp : 0 < p.1) :
    2 ≤ (permUPair p).2 ↔ 0 < p.2 := by
  by_cases hlt : p.2 < p.1
  · rw [permUPair_of_lt hlt]; dsimp; omega
  · rw [permUPair_of_le (Nat.le_of_not_lt hlt)]; dsimp; omega

/-- When `0 < p.1`, `permUPair p` preserves the sum of the two coordinates. -/
theorem sum_permUPair {p : ℕ × ℕ} (hp : 0 < p.1) :
    (permUPair p).1 + (permUPair p).2 = p.1 + p.2 := by
  by_cases hlt : p.2 < p.1
  · simp [hlt]; omega
  · rw [permUPair_of_le (Nat.le_of_not_lt hlt)]; dsimp; omega

/-- Explicit reverse run map for `U`, converting a run `(j, ℓ)` back to a pair of parts:
`(j + m, m - 1)` when `ℓ = 2 * m - 1`, `(k + 1, k + 2 * m - 1)` when `j = 2 * k` and `ℓ = 2 * m`,
and `(k, k + 2 * m - 1)` when `j = 2 * k - 1` and `ℓ = 2 * m`. -/
def permURunInv (r : ℕ × ℕ) : ℕ × ℕ :=
  if r.2 % 2 = 1 then (r.1 + (r.2 + 1) / 2, (r.2 + 1) / 2 - 1)
  else if r.1 % 2 = 0 then (r.1 / 2 + 1, r.1 / 2 + 2 * (r.2 / 2) - 1)
  else ((r.1 + 1) / 2, (r.1 + 1) / 2 + 2 * (r.2 / 2) - 1)

theorem permURunInv_def (r : ℕ × ℕ) :
    permURunInv r =
      if r.2 % 2 = 1 then (r.1 + (r.2 + 1) / 2, (r.2 + 1) / 2 - 1)
      else if r.1 % 2 = 0 then (r.1 / 2 + 1, r.1 / 2 + 2 * (r.2 / 2) - 1)
      else ((r.1 + 1) / 2, (r.1 + 1) / 2 + 2 * (r.2 / 2) - 1) := by rfl

/-- Evaluation of `permURunInv` on an odd-part run `(j, 2 * m - 1)` with `1 ≤ m`. -/
theorem permURunInv_of_odd {j m : ℕ} (hm : 1 ≤ m) :
    permURunInv (j, 2 * m - 1) = (j + m, m - 1) := by
  rw [permURunInv_def]
  have hmod : (2 * m - 1) % 2 = 1 := by omega
  have hdiv : (2 * m - 1 + 1) / 2 = m := by omega
  simp [hmod, hdiv]

/-- Evaluation of `permURunInv` on an even-run-count, even-part run `(2 * k, 2 * m)`. -/
theorem permURunInv_of_even_even (k m : ℕ) :
    permURunInv (2 * k, 2 * m) = (k + 1, k + 2 * m - 1) := by
  rw [permURunInv_def]
  have hmod2 : (2 * m) % 2 = 0 := by omega
  have hmod1 : (2 * k) % 2 = 0 := by omega
  simp [hmod2, hmod1]

/-- Evaluation of `permURunInv` on an odd-run-count, even-part run `(2 * k - 1, 2 * m)` with
`1 ≤ k`. -/
theorem permURunInv_of_odd_even {k m : ℕ} (hk : 1 ≤ k) :
    permURunInv (2 * k - 1, 2 * m) = (k, k + 2 * m - 1) := by
  rw [permURunInv_def]
  have hmod2 : (2 * m) % 2 = 0 := by omega
  have hmod1 : (2 * k - 1) % 2 = 1 := by omega
  have hdiv1 : (2 * k - 1 + 1) / 2 = k := by omega
  simp [hmod2, hmod1, hdiv1]

/-- Whenever `1 ≤ r.2`, `(permURunInv r).1` is strictly positive. -/
theorem pos_fst_permURunInv {r : ℕ × ℕ} (hr : 1 ≤ r.2) : 0 < (permURunInv r).1 := by
  rw [permURunInv_def]
  split_ifs <;> omega

/-- Whenever `1 ≤ r.2`, `(permURunInv r).2` is strictly positive iff `2 ≤ r.2`. -/
theorem pos_snd_permURunInv_iff {r : ℕ × ℕ} (hr : 1 ≤ r.2) :
    0 < (permURunInv r).2 ↔ 2 ≤ r.2 := by
  rw [permURunInv_def]
  split_ifs <;> omega

/-- Whenever `1 ≤ r.2`, `permURunInv r` preserves the sum of the two coordinates. -/
theorem sum_permURunInv {r : ℕ × ℕ} (hr : 1 ≤ r.2) :
    (permURunInv r).1 + (permURunInv r).2 = r.1 + r.2 := by
  rw [permURunInv_def]
  split_ifs <;> omega

/-- `permURunInv` is a left inverse to `permUPair` whenever `0 < p.1`. -/
theorem permURunInv_permUPair {p : ℕ × ℕ} (hp : 0 < p.1) : permURunInv (permUPair p) = p := by
  rcases p with ⟨a, b⟩
  dsimp at hp
  by_cases hlt : b < a
  · rw [permUPair_of_lt hlt]
    have h2b : 2 * b + 1 = 2 * (b + 1) - 1 := by omega
    rw [h2b, permURunInv_of_odd (j := a - b - 1) (m := b + 1) (by omega)]
    ext <;> omega
  · have hle : a ≤ b := Nat.le_of_not_lt hlt
    rw [permUPair_of_le hle]
    set k := (b - a) / 2 + 1
    have hsum : 2 * k ≤ a + b := by omega
    by_cases heven : (b - a) % 2 = 0
    · have hfst : a + b - 2 * k = 2 * (a - 1) := by omega
      rw [hfst, permURunInv_of_even_even]
      ext <;> omega
    · have hfst : a + b - 2 * k = 2 * a - 1 := by omega
      rw [hfst, permURunInv_of_odd_even (by omega)]
      ext <;> omega

/-- `permUPair` is a left inverse to `permURunInv` whenever `1 ≤ r.2`. -/
theorem permUPair_permURunInv {r : ℕ × ℕ} (hr : 1 ≤ r.2) : permUPair (permURunInv r) = r := by
  rcases r with ⟨j, ℓ⟩
  dsimp at hr
  by_cases hodd : ℓ % 2 = 1
  · set m := (ℓ + 1) / 2
    have hℓ : ℓ = 2 * m - 1 := by omega
    rw [hℓ, permURunInv_of_odd (by omega), permUPair_of_lt (by omega)]
    ext <;> omega
  · set m := ℓ / 2
    have hm : 1 ≤ m := by omega
    have hℓ : ℓ = 2 * m := by omega
    rw [hℓ]
    by_cases hj : j % 2 = 0
    · set k := j / 2
      have hjk : j = 2 * k := by omega
      rw [hjk, permURunInv_of_even_even]
      have heq := permUPair_of_two_mul_sub_two_le (p := (k + 1, k + 2 * m - 1)) hm
        (by omega) (by omega)
      rw [heq]
      ext <;> omega
    · set k := (j + 1) / 2
      have hk : 1 ≤ k := by omega
      have hjk : j = 2 * k - 1 := by omega
      rw [hjk, permURunInv_of_odd_even hk]
      have heq := permUPair_of_two_mul_sub_two_le (p := (k, k + 2 * m - 1)) hm
        (by omega) (by omega)
      rw [heq]
      ext <;> omega

/-- Mapping `permUPair` over a valid pair list yields a valid `U`-run list. -/
theorem isValidRunListU_map_permUPair {ps : List (ℕ × ℕ)} (hps : IsValidPairList ps) :
    IsValidRunListU (ps.map permUPair) := by
  match ps with
  | [] => simp
  | [p] =>
    rw [List.map_singleton, isValidRunListU_singleton_iff]
    exact one_le_snd_permUPair p
  | p :: q :: rest =>
    rw [isValidPairList_cons_cons_iff] at hps
    rw [List.map_cons, List.map_cons, isValidRunListU_cons_cons_iff]
    refine ⟨(two_le_snd_permUPair_iff hps.1).mpr hps.2.1, ?_⟩
    simpa using isValidRunListU_map_permUPair hps.2.2

/-- Mapping `permURunInv` over a valid `U`-run list yields a valid pair list. -/
theorem isValidPairList_map_permURunInv {rs : List (ℕ × ℕ)} (hrs : IsValidRunListU rs) :
    IsValidPairList (rs.map permURunInv) := by
  match rs with
  | [] => simp
  | [r] =>
    rw [isValidRunListU_singleton_iff] at hrs
    rw [List.map_singleton, isValidPairList_singleton_iff]
    exact pos_fst_permURunInv hrs
  | r :: s :: rest =>
    rw [isValidRunListU_cons_cons_iff] at hrs
    rw [List.map_cons, List.map_cons, isValidPairList_cons_cons_iff]
    have hr1 : 1 ≤ r.2 := by omega
    refine ⟨pos_fst_permURunInv hr1, (pos_snd_permURunInv_iff hr1).mpr hrs.1, ?_⟩
    simpa using isValidPairList_map_permURunInv hrs.2

/-- On a valid pair list, `List.map permURunInv` is a left inverse to `List.map permUPair`. -/
theorem map_permURunInv_map_permUPair {ps : List (ℕ × ℕ)} (hps : IsValidPairList ps) :
    (ps.map permUPair).map permURunInv = ps := by
  rw [List.map_map]
  calc
    ps.map (permURunInv ∘ permUPair) = ps.map id :=
      List.map_congr_left fun p hp ↦
        permURunInv_permUPair (pos_fst_of_mem_of_isValidPairList hps hp)
    _ = ps := List.map_id ps

/-- On a valid `U`-run list, `List.map permUPair` is a left inverse to `List.map permURunInv`. -/
theorem map_permUPair_map_permURunInv {rs : List (ℕ × ℕ)} (hrs : IsValidRunListU rs) :
    (rs.map permURunInv).map permUPair = rs := by
  rw [List.map_map]
  calc
    rs.map (permUPair ∘ permURunInv) = rs.map id :=
      List.map_congr_left fun r hr ↦
        permUPair_permURunInv (one_le_snd_of_mem_of_isValidRunListU hrs hr)
    _ = rs := List.map_id rs

private lemma sum_map_permUPair_of_isValidPairList {ps : List (ℕ × ℕ)} (hps : IsValidPairList ps) :
    ((ps.map permUPair).map fun r ↦ r.1 + r.2).sum = (ps.map fun p ↦ p.1 + p.2).sum := by
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun p hp ↦
    sum_permUPair (pos_fst_of_mem_of_isValidPairList hps hp)

private lemma sum_map_permURunInv_of_isValidRunListU {rs : List (ℕ × ℕ)}
    (hrs : IsValidRunListU rs) :
    ((rs.map permURunInv).map fun p ↦ p.1 + p.2).sum = (rs.map fun r ↦ r.1 + r.2).sum := by
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun r hr ↦
    sum_permURunInv (one_le_snd_of_mem_of_isValidRunListU hrs hr)

/-- The permutation `U` on `Composition n`, mapping each even-padded pair `(c_{2i-1}, c_{2i})` via
`permUPair` and expanding the resulting run list. -/
def permU (n : ℕ) : Equiv.Perm (Composition n) where
  toFun c :=
    ⟨expandRuns ((evenPaddedPairs c).map permUPair),
      fun hx ↦ pos_of_mem_expandRuns_of_isValidRunListU
        (isValidRunListU_map_permUPair (isValidPairList_evenPaddedPairs c)) hx,
      by
        rw [sum_expandRuns,
          sum_map_permUPair_of_isValidPairList (isValidPairList_evenPaddedPairs c),
          sum_evenPaddedPairs c]⟩
  invFun d :=
    ofValidPairList ((oneRunsU d.blocks).map permURunInv)
      (isValidPairList_map_permURunInv (isValidRunListU_oneRunsU fun _ hx ↦ d.blocks_pos hx))
      (by
        rw [sum_map_permURunInv_of_isValidRunListU
          (isValidRunListU_oneRunsU fun _ hx ↦ d.blocks_pos hx),
          sum_oneRunsU, d.blocks_sum])
  left_inv c := by
    ext1
    dsimp
    rw [blocks_ofValidPairList,
      oneRunsU_expandRuns (isValidRunListU_map_permUPair (isValidPairList_evenPaddedPairs c)),
      map_permURunInv_map_permUPair (isValidPairList_evenPaddedPairs c),
      unpadPairs_evenPaddedPairs]
  right_inv d := by
    ext1
    dsimp
    rw [evenPaddedPairs_ofValidPairList,
      map_permUPair_map_permURunInv (isValidRunListU_oneRunsU fun _ hx ↦ d.blocks_pos hx),
      expandRuns_oneRunsU fun _ hx ↦ d.blocks_pos hx]

@[simp, grind =] theorem blocks_permU_apply {n : ℕ} (c : Composition n) :
    (permU n c).blocks = expandRuns ((evenPaddedPairs c).map permUPair) := by rfl

@[simp↓, grind =] theorem oneRunsU_blocks_permU {n : ℕ} (c : Composition n) :
    oneRunsU (permU n c).blocks = (evenPaddedPairs c).map permUPair := by
  rw [blocks_permU_apply,
    oneRunsU_expandRuns (isValidRunListU_map_permUPair (isValidPairList_evenPaddedPairs c))]

@[simp, grind =] theorem evenPaddedPairs_permU_symm_apply {n : ℕ} (d : Composition n) :
    evenPaddedPairs ((permU n).symm d) = (oneRunsU d.blocks).map permURunInv := by
  dsimp [permU]
  rw [evenPaddedPairs_ofValidPairList]

/-- Blocks of `(permU n).symm d` expressed via `unpadPairs` and `permURunInv`. -/
theorem blocks_permU_symm_apply {n : ℕ} (d : Composition n) :
    ((permU n).symm d).blocks = unpadPairs ((oneRunsU d.blocks).map permURunInv) := by
  dsimp [permU]
  rw [blocks_ofValidPairList]

/-! ### Parity and $h$-statistic characterizations of $U$ -/

private lemma odd_or_even_le_snd_permUPair_iff (p : ℕ × ℕ) (j : ℕ) :
    Odd (permUPair p).2 ∨ (Even (permUPair p).2 ∧ (permUPair p).2 ≤ 2 * j) ↔
      (p.2 : ℤ) + -(2 * (j : ℤ)) < (p.1 : ℤ) := by
  by_cases hlt : p.2 < p.1
  · rw [permUPair_of_lt hlt]
    refine iff_of_true (Or.inl ⟨p.2, by omega⟩) (by omega)
  · have hle : p.1 ≤ p.2 := Nat.le_of_not_lt hlt
    rw [permUPair_of_le hle]
    dsimp
    set k := (p.2 - p.1) / 2 + 1
    have hnot_odd : ¬Odd (2 * k) := Nat.not_odd_iff_even.mpr ⟨k, by omega⟩
    have heven : Even (2 * k) := ⟨k, by omega⟩
    rw [or_iff_right hnot_odd, and_iff_right heven]
    omega

/-- For all `n j : ℕ` and `c : Composition n`, `permU n c` has parts odd or even at most `2 * j`
iff `c` is a generalized Arndt composition with parameter `-(2 * j)`. -/
theorem hasOddOrBoundedEvenParts_permU_iff {n j : ℕ} {c : Composition n} :
    HasOddOrBoundedEvenParts (permU n c) j ↔ IsGenArndt c (-(2 * (j : ℤ))) := by
  rw [hasOddOrBoundedEvenParts_def, blocks_permU_apply,
    isGenArndt_iff_evenPaddedPairs_of_nonpos (by omega)]
  constructor
  · intro h p hp
    have hmem : (permUPair p).2 ∈ expandRuns ((evenPaddedPairs c).map permUPair) := by
      rw [mem_expandRuns_iff]
      refine ⟨permUPair p, List.mem_map_of_mem hp, ?_⟩
      rw [mem_expandRun_iff]
      exact Or.inr ⟨Nat.ne_of_gt (one_le_snd_permUPair p), rfl⟩
    exact (odd_or_even_le_snd_permUPair_iff p j).mp (h _ hmem)
  · intro h x hx
    rw [mem_expandRuns_iff] at hx
    rcases hx with ⟨r, hr, hrx⟩
    rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
    rcases mem_expandRun_iff.mp hrx with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl odd_one
    · exact (odd_or_even_le_snd_permUPair_iff p j).mpr (h p hp)

@[simp] theorem hasOddParts_permU_iff {n : ℕ} {c : Composition n} :
    HasOddParts (permU n c) ↔ IsArndt c := by
  simpa using hasOddOrBoundedEvenParts_permU_iff (j := 0) (c := c)

/-- For `1 ≤ n`, `HasOddOrBoundedEvenParts (permU n c) j` holds iff
`maxPairwiseDiff c < 2 * j`. -/
theorem hasOddOrBoundedEvenParts_permU_iff_maxPairwiseDiff_lt {n j : ℕ} (hn : 1 ≤ n)
    {c : Composition n} :
    HasOddOrBoundedEvenParts (permU n c) j ↔ maxPairwiseDiff c < 2 * (j : ℤ) := by
  rw [hasOddOrBoundedEvenParts_permU_iff, isGenArndt_iff_maxPairwiseDiff_lt hn (by omega)]
  simp

/-- For `1 ≤ n`, if `maxPairwiseDiff c < 0`, then `permU n c` has only odd parts. -/
theorem hasOddParts_permU_of_maxPairwiseDiff_lt_zero {n : ℕ} (hn : 1 ≤ n) {c : Composition n}
    (hc : maxPairwiseDiff c < 0) : HasOddParts (permU n c) :=
  hasOddParts_permU_iff.mpr ((maxPairwiseDiff_lt_zero_iff hn).mp hc)

/-- For `1 ≤ n` and `1 ≤ j`, if `maxPairwiseDiff c` is `2 * j - 2` or `2 * j - 1`, then
`permU n c` has parts odd or even at most `2 * j`. -/
theorem hasOddOrBoundedEvenParts_permU_of_maxPairwiseDiff_eq {n j : ℕ} (hn : 1 ≤ n)
    (hj : 1 ≤ j) {c : Composition n}
    (hc : maxPairwiseDiff c = 2 * (j : ℤ) - 2 ∨ maxPairwiseDiff c = 2 * (j : ℤ) - 1) :
    HasOddOrBoundedEvenParts (permU n c) j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [hasOddOrBoundedEvenParts_permU_iff_maxPairwiseDiff_lt hn]
  rcases hc with h | h <;> omega

/-- Sharpness of `hasOddOrBoundedEvenParts_permU_of_maxPairwiseDiff_eq`: when `1 ≤ n`, `1 ≤ j`,
and `maxPairwiseDiff c` is `2 * j - 2` or `2 * j - 1`, the even part `2 * j` appears in
`(permU n c).blocks`. -/
theorem two_mul_mem_blocks_permU_of_maxPairwiseDiff_eq {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j)
    {c : Composition n}
    (hc : maxPairwiseDiff c = 2 * (j : ℤ) - 2 ∨ maxPairwiseDiff c = 2 * (j : ℤ) - 1) :
    2 * j ∈ (permU n c).blocks := by
  obtain ⟨p, hp, hpdiff⟩ := exists_mem_evenPaddedPairs_eq_maxPairwiseDiff hn c
  have hle : 2 * (j : ℤ) - 2 ≤ (p.2 : ℤ) - (p.1 : ℤ) := by
    rw [hpdiff]; rcases hc with h | h <;> omega
  have hlt : (p.2 : ℤ) - (p.1 : ℤ) < 2 * (j : ℤ) := by
    rw [hpdiff]; rcases hc with h | h <;> omega
  rw [blocks_permU_apply, mem_expandRuns_iff]
  refine ⟨permUPair p, List.mem_map_of_mem hp, ?_⟩
  rw [permUPair_of_two_mul_sub_two_le hj hle hlt, mem_expandRun_iff]
  exact Or.inr ⟨by omega, rfl⟩

/-! ### Table 3 benchmarks for `permU 5` -/

/-- Table 3 benchmark: `permU 5` sends `(2, 3)` (`h = 1`) to `(1, 1, 1, 2)`. -/
theorem blocks_permU_five_23 {c : Composition 5} (h : c.blocks = [2, 3]) :
    (permU 5 c).blocks = [1, 1, 1, 2] := by
  simp [evenPaddedPairs_def, h, permUPair_of_le (p := (2, 3)) (by decide), expandRun_of_ne_zero]

/-- Table 3 benchmark: `permU 5` sends `(1, 3, 1)` (`h = 2`) to `(4, 1)`. -/
theorem blocks_permU_five_131 {c : Composition 5} (h : c.blocks = [1, 3, 1]) :
    (permU 5 c).blocks = [4, 1] := by
  simp [evenPaddedPairs_def, h, permUPair_of_le (p := (1, 3)) (by decide), expandRun_of_ne_zero]

/-- Table 3 benchmark: `permU 5` fixes `(1, 4)` (`h = 3`). -/
theorem blocks_permU_five_14 {c : Composition 5} (h : c.blocks = [1, 4]) :
    (permU 5 c).blocks = [1, 4] := by
  simp [evenPaddedPairs_def, h, permUPair_of_le (p := (1, 4)) (by decide), expandRun_of_ne_zero]

end Papers.arxiv_2307_12434

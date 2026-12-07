module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501v1, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00501.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Order.WithBot
import Mathlib.Tactic.Linarith

/-!
# Section 6: Weighted Path Characteristic Matrix Definitions (`PathMatrixDefs`)

Defines the path graph $P_\ell$, the class $\mathcal{P}_\ell$ of weighted paths, optimal WBDD
deletion size $\mathrm{opt}(P_\ell, w)$, boundary-constrained minima $s_{x, y}$, and the
$3 \times 3$ characteristic matrix $M(P_\ell, w)$ (Definition 18, `def:charm`, `main.tex:868–878`),
together with capacity-list conversion utilities (`capsToWeight`, `weightToCaps`).

## Main definitions

* `Papers.«arxiv-2308.00501».pathGraph`: path graph $P_\ell$ on `Fin ℓ`.
* `Papers.«arxiv-2308.00501».IsValidPathWeight`: membership of $(P_\ell, w)$ in $\mathcal{P}_\ell$.
* `Papers.«arxiv-2308.00501».pathOpt`, `pathBoundaryMin`, `charMatrix`: Definition 18 quantities.
* `Papers.«arxiv-2308.00501».capsToWeight`, `weightToCaps`: inner capacity list conversions.

## Main results

* `Papers.«arxiv-2308.00501».isWBDDSolution_pathGraph_iff`: equivalence between
  `IsWBDDSolution (pathGraph ℓ)` and `IsPathWBDDValid`.
* `Papers.«arxiv-2308.00501».pathOpt_attained`, `pathBoundaryMin_attained`,
  `pathBoundaryMin_of_charMatrix_eq_coe`: attainment and recovery lemmas for `charMatrix`.
-/

public section

namespace Papers.arxiv_2308_00501

open SimpleGraph

/-! ### Path graph and Definition 18 (`def:charm`) -/

/-- The path graph $P_\ell$ on `Fin ℓ` with edges between consecutive indices. -/
def pathGraph (ℓ : ℕ) : SimpleGraph (Fin ℓ) where
  Adj u v := u.1 + 1 = v.1 ∨ v.1 + 1 = u.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

/-- Decidability of adjacency in `pathGraph ℓ`. -/
instance instDecidableRelPathGraphAdj (ℓ : ℕ) : DecidableRel (pathGraph ℓ).Adj :=
  fun u v => inferInstanceAs (Decidable (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1))

/-- Adjacency characterization for `pathGraph`. -/
theorem pathGraph_adj_iff {ℓ : ℕ} {u v : Fin ℓ} :
    (pathGraph ℓ).Adj u v ↔ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 := Iff.rfl

/-- Membership of a weighted path `(P_ℓ, w)` in $\mathcal{P}_\ell$ (`main.tex:870`): `5 ≤ ℓ`,
endpoint weights equal `r - 1`, and inner weights lie in `[r - 2, r]`. -/
def IsValidPathWeight (r ℓ : ℕ) (w : Fin ℓ → ℕ) : Prop :=
  ∃ hℓ : 5 ≤ ℓ,
    w ⟨0, by omega⟩ = r - 1 ∧
    w ⟨ℓ - 1, by omega⟩ = r - 1 ∧
    ∀ i : Fin ℓ, 0 < i.1 → i.1 + 1 < ℓ → r - 2 ≤ w i ∧ w i ≤ r

theorem isValidPathWeight_iff {r ℓ : ℕ} {w : Fin ℓ → ℕ} :
    IsValidPathWeight r ℓ w ↔
      ∃ hℓ : 5 ≤ ℓ,
        w ⟨0, by omega⟩ = r - 1 ∧
        w ⟨ℓ - 1, by omega⟩ = r - 1 ∧
        ∀ i : Fin ℓ, 0 < i.1 → i.1 + 1 < ℓ → r - 2 ≤ w i ∧ w i ≤ r := Iff.rfl

/-- Condition (i) of Definition 18 (`main.tex:873`) at the left boundary `(v_1, v_2)` (`0`-indexed
as `⟨0, _⟩, ⟨1, _⟩`), with `0, 1, 2` corresponding to `x = 1, 2, 3`. -/
def MatchesLeftBoundary (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (S : Finset (Fin ℓ)) (x : Fin 3) : Prop :=
  match x.1 with
  | 0 => ⟨0, by omega⟩ ∈ S
  | 1 => ⟨0, by omega⟩ ∉ S ∧ ⟨1, by omega⟩ ∈ S
  | _ => ⟨0, by omega⟩ ∉ S ∧ ⟨1, by omega⟩ ∉ S

/-- Condition (ii) of Definition 18 (`main.tex:874`) at the right boundary `(v_ℓ, v_{ℓ-1})`
(`0`-indexed as `⟨ℓ - 1, _⟩, ⟨ℓ - 2, _⟩`), with `0, 1, 2` for `y = 1, 2, 3`. -/
def MatchesRightBoundary (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (S : Finset (Fin ℓ)) (y : Fin 3) : Prop :=
  match y.1 with
  | 0 => ⟨ℓ - 1, by omega⟩ ∈ S
  | 1 => ⟨ℓ - 1, by omega⟩ ∉ S ∧ ⟨ℓ - 2, by omega⟩ ∈ S
  | _ => ⟨ℓ - 1, by omega⟩ ∉ S ∧ ⟨ℓ - 2, by omega⟩ ∉ S

theorem matchesLeftBoundary_iff {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {S : Finset (Fin ℓ)} {x : Fin 3} :
    MatchesLeftBoundary ℓ hℓ S x ↔
      (x.1 = 0 ∧ ⟨0, by omega⟩ ∈ S) ∨
      (x.1 = 1 ∧ ⟨0, by omega⟩ ∉ S ∧ ⟨1, by omega⟩ ∈ S) ∨
      (x.1 = 2 ∧ ⟨0, by omega⟩ ∉ S ∧ ⟨1, by omega⟩ ∉ S) := by
  fin_cases x <;> simp [MatchesLeftBoundary]

theorem matchesRightBoundary_iff {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {S : Finset (Fin ℓ)} {y : Fin 3} :
    MatchesRightBoundary ℓ hℓ S y ↔
      (y.1 = 0 ∧ ⟨ℓ - 1, by omega⟩ ∈ S) ∨
      (y.1 = 1 ∧ ⟨ℓ - 1, by omega⟩ ∉ S ∧ ⟨ℓ - 2, by omega⟩ ∈ S) ∨
      (y.1 = 2 ∧ ⟨ℓ - 1, by omega⟩ ∉ S ∧ ⟨ℓ - 2, by omega⟩ ∉ S) := by
  fin_cases y <;> simp [MatchesRightBoundary]

theorem matchesLeftBoundary_zero_iff {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {S : Finset (Fin ℓ)} :
    MatchesLeftBoundary ℓ hℓ S 0 ↔ ⟨0, by omega⟩ ∈ S := Iff.rfl

theorem matchesLeftBoundary_one_iff {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {S : Finset (Fin ℓ)} :
    MatchesLeftBoundary ℓ hℓ S 1 ↔ ⟨0, by omega⟩ ∉ S ∧ ⟨1, by omega⟩ ∈ S := Iff.rfl

theorem matchesLeftBoundary_two_iff {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {S : Finset (Fin ℓ)} :
    MatchesLeftBoundary ℓ hℓ S 2 ↔ ⟨0, by omega⟩ ∉ S ∧ ⟨1, by omega⟩ ∉ S := Iff.rfl

theorem matchesRightBoundary_zero_iff {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {S : Finset (Fin ℓ)} :
    MatchesRightBoundary ℓ hℓ S 0 ↔ ⟨ℓ - 1, by omega⟩ ∈ S := Iff.rfl

theorem matchesRightBoundary_one_iff {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {S : Finset (Fin ℓ)} :
    MatchesRightBoundary ℓ hℓ S 1 ↔ ⟨ℓ - 1, by omega⟩ ∉ S ∧ ⟨ℓ - 2, by omega⟩ ∈ S := Iff.rfl

theorem matchesRightBoundary_two_iff {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {S : Finset (Fin ℓ)} :
    MatchesRightBoundary ℓ hℓ S 2 ↔ ⟨ℓ - 1, by omega⟩ ∉ S ∧ ⟨ℓ - 2, by omega⟩ ∉ S := Iff.rfl

/-- Condition (iii) of Definition 18 (`main.tex:875`): every surviving vertex `v ∉ S` satisfies
`deg_{P - S}(v) + w v ≤ r`. -/
def IsPathWBDDValid (r ℓ : ℕ) (w : Fin ℓ → ℕ) (S : Finset (Fin ℓ)) : Prop :=
  ∀ v : Fin ℓ, v ∉ S →
    (Finset.univ.filter (fun u : Fin ℓ => (pathGraph ℓ).Adj v u ∧ u ∉ S)).card + w v ≤ r

theorem isPathWBDDValid_iff {r ℓ : ℕ} {w : Fin ℓ → ℕ} {S : Finset (Fin ℓ)} :
    IsPathWBDDValid r ℓ w S ↔
      ∀ v : Fin ℓ, v ∉ S →
        (Finset.univ.filter (fun u : Fin ℓ =>
          (pathGraph ℓ).Adj v u ∧ u ∉ S)).card + w v ≤ r :=
  Iff.rfl

/-- `IsWBDDSolution (pathGraph ℓ) r k w S ↔ S.card ≤ k ∧ IsPathWBDDValid r ℓ w S`. -/
theorem isWBDDSolution_pathGraph_iff {r ℓ k : ℕ} {w : Fin ℓ → ℕ} {S : Finset (Fin ℓ)} :
    IsWBDDSolution (pathGraph ℓ) r k w S ↔ S.card ≤ k ∧ IsPathWBDDValid r ℓ w S := by
  classical
  rw [isWBDDSolution_iff, isPathWBDDValid_iff]
  refine and_congr_right fun _ => forall_congr' fun v => imp_congr_right fun _ => ?_
  let F : Finset (Fin ℓ) :=
    Finset.univ.filter (fun u : Fin ℓ => (pathGraph ℓ).Adj v u ∧ u ∉ S)
  have hset : ((pathGraph ℓ).neighborSet v \ (S : Set (Fin ℓ))) = (F : Set (Fin ℓ)) := by
    ext u; simp [F]
  rw [hset, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Iff.rfl

/-- Optimal \textsc{WBDD} solution size $\mathrm{opt}(P_\ell, w)$ (`main.tex:859`). -/
noncomputable def pathOpt (r ℓ : ℕ) (w : Fin ℓ → ℕ) : ℕ :=
  sInf { k : ℕ | ∃ S : Finset (Fin ℓ), IsPathWBDDValid r ℓ w S ∧ S.card = k }

theorem pathOpt_eq (r ℓ : ℕ) (w : Fin ℓ → ℕ) :
    pathOpt r ℓ w =
      sInf { k : ℕ | ∃ S : Finset (Fin ℓ), IsPathWBDDValid r ℓ w S ∧ S.card = k } := by
  rfl

/-- Minimum deletion size $s_{x, y} \in \mathbb{N} \cup \{\infty\}$ for boundary modes `(x, y)`
(Definition 18, `main.tex:871–877`). -/
noncomputable def pathBoundaryMin (r ℓ : ℕ) (hℓ : 2 ≤ ℓ) (w : Fin ℓ → ℕ)
    (x y : Fin 3) : WithTop ℕ :=
  sInf { m : WithTop ℕ | ∃ S : Finset (Fin ℓ),
    IsPathWBDDValid r ℓ w S ∧ MatchesLeftBoundary ℓ hℓ S x ∧
    MatchesRightBoundary ℓ hℓ S y ∧ m = (S.card : WithTop ℕ) }

theorem pathBoundaryMin_eq (r ℓ : ℕ) (hℓ : 2 ≤ ℓ) (w : Fin ℓ → ℕ) (x y : Fin 3) :
    pathBoundaryMin r ℓ hℓ w x y =
      sInf { m : WithTop ℕ | ∃ S : Finset (Fin ℓ),
        IsPathWBDDValid r ℓ w S ∧ MatchesLeftBoundary ℓ hℓ S x ∧
        MatchesRightBoundary ℓ hℓ S y ∧ m = (S.card : WithTop ℕ) } := by rfl

/-- **Definition 18 (`def:charm`, `main.tex:868–878`)**: the $3 \times 3$ characteristic matrix
$M(P_\ell, w)_{x, y} = s_{x, y} - \mathrm{opt}(P_\ell, w) \in \mathbb{N} \cup \{\infty\}$. -/
noncomputable def charMatrix (r ℓ : ℕ) (hℓ : 2 ≤ ℓ) (w : Fin ℓ → ℕ)
    (x y : Fin 3) : WithTop ℕ :=
  (pathBoundaryMin r ℓ hℓ w x y).map (· - pathOpt r ℓ w)

theorem charMatrix_eq (r ℓ : ℕ) (hℓ : 2 ≤ ℓ) (w : Fin ℓ → ℕ) (x y : Fin 3) :
    charMatrix r ℓ hℓ w x y =
      (pathBoundaryMin r ℓ hℓ w x y).map (· - pathOpt r ℓ w) := by rfl

/-- `Finset.univ` is always valid for `IsPathWBDDValid`, so `pathOpt` is attained. -/
theorem pathOpt_attained (r ℓ : ℕ) (w : Fin ℓ → ℕ) :
    ∃ S : Finset (Fin ℓ), IsPathWBDDValid r ℓ w S ∧ S.card = pathOpt r ℓ w := by
  have hne : ({ k : ℕ | ∃ S : Finset (Fin ℓ),
      IsPathWBDDValid r ℓ w S ∧ S.card = k }).Nonempty :=
    ⟨ℓ, Finset.univ, fun v hv => (hv (Finset.mem_univ v)).elim, by simp⟩
  rw [pathOpt_eq]
  exact Nat.sInf_mem hne

/-- Every valid deletion set on $P_\ell$ has cardinality at least `pathOpt r ℓ w`. -/
theorem pathOpt_le_card {r ℓ : ℕ} {w : Fin ℓ → ℕ} {S : Finset (Fin ℓ)}
    (hS : IsPathWBDDValid r ℓ w S) : pathOpt r ℓ w ≤ S.card := by
  rw [pathOpt_eq]
  exact Nat.sInf_le ⟨S, hS, rfl⟩

/-- Every valid deletion set matching boundary `(x, y)` has size at least `pathBoundaryMin`. -/
theorem pathBoundaryMin_le_card {r ℓ : ℕ} {hℓ : 2 ≤ ℓ} {w : Fin ℓ → ℕ} {x y : Fin 3}
    {S : Finset (Fin ℓ)} (hS : IsPathWBDDValid r ℓ w S)
    (hx : MatchesLeftBoundary ℓ hℓ S x) (hy : MatchesRightBoundary ℓ hℓ S y) :
    pathBoundaryMin r ℓ hℓ w x y ≤ (S.card : WithTop ℕ) := by
  rw [pathBoundaryMin_eq]
  exact csInf_le (OrderBot.bddBelow _) ⟨S, hS, hx, hy, rfl⟩

/-- Whenever `pathBoundaryMin r ℓ hℓ w x y = (s : WithTop ℕ)`, it is attained by a valid set `S`
of cardinality `s` matching boundary `(x, y)`. -/
theorem pathBoundaryMin_attained {r ℓ : ℕ} {hℓ : 2 ≤ ℓ} {w : Fin ℓ → ℕ}
    {x y : Fin 3} {s : ℕ} (hs : pathBoundaryMin r ℓ hℓ w x y = (s : WithTop ℕ)) :
    ∃ S : Finset (Fin ℓ), IsPathWBDDValid r ℓ w S ∧ MatchesLeftBoundary ℓ hℓ S x ∧
      MatchesRightBoundary ℓ hℓ S y ∧ S.card = s := by
  let A : Set (WithTop ℕ) := { m | ∃ S : Finset (Fin ℓ),
    IsPathWBDDValid r ℓ w S ∧ MatchesLeftBoundary ℓ hℓ S x ∧
    MatchesRightBoundary ℓ hℓ S y ∧ m = (S.card : WithTop ℕ) }
  have hA_ne : A.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [pathBoundaryMin_eq] at hs
    change sInf A = (s : WithTop ℕ) at hs
    rw [hempty, sInf_empty] at hs
    exact WithTop.top_ne_coe hs
  let B : Set ℕ := { k | ∃ S : Finset (Fin ℓ),
    IsPathWBDDValid r ℓ w S ∧ MatchesLeftBoundary ℓ hℓ S x ∧
    MatchesRightBoundary ℓ hℓ S y ∧ S.card = k }
  have hB_ne : B.Nonempty := by
    obtain ⟨m, S, h1, h2, h3, hm⟩ := hA_ne
    exact ⟨S.card, S, h1, h2, h3, rfl⟩
  obtain ⟨S₀, h1, h2, h3, hcard⟩ := Nat.sInf_mem hB_ne
  have hsInf_eq : sInf A = ((sInf B : ℕ) : WithTop ℕ) := by
    apply le_antisymm
    · exact csInf_le (OrderBot.bddBelow _) ⟨S₀, h1, h2, h3, congrArg Nat.cast hcard.symm⟩
    · refine le_csInf hA_ne ?_
      rintro m ⟨S, hS1, hS2, hS3, rfl⟩
      exact WithTop.coe_le_coe.mpr (Nat.sInf_le ⟨S, hS1, hS2, hS3, rfl⟩)
  rw [pathBoundaryMin_eq] at hs
  change sInf A = (s : WithTop ℕ) at hs
  rw [hsInf_eq] at hs
  have hseq : sInf B = s := WithTop.coe_injective hs
  exact ⟨S₀, h1, h2, h3, hcard.trans hseq⟩

/-- Recovering `pathBoundaryMin` from `charMatrix`: whenever `charMatrix x y = (d : ℕ)`,
`pathBoundaryMin x y = ((pathOpt + d : ℕ) : WithTop ℕ)`. -/
theorem pathBoundaryMin_of_charMatrix_eq_coe {r ℓ : ℕ} {hℓ : 2 ≤ ℓ} {w : Fin ℓ → ℕ}
    {x y : Fin 3} {d : ℕ} (hM : charMatrix r ℓ hℓ w x y = (d : WithTop ℕ)) :
    pathBoundaryMin r ℓ hℓ w x y = ((pathOpt r ℓ w + d : ℕ) : WithTop ℕ) := by
  rw [charMatrix_eq] at hM
  cases h : pathBoundaryMin r ℓ hℓ w x y with
  | top => rw [h] at hM; simp at hM
  | coe s =>
    rw [h] at hM
    have hsub : s - pathOpt r ℓ w = d := Nat.cast_inj.mp (by exact hM)
    obtain ⟨S, hS, _, _, rfl⟩ := pathBoundaryMin_attained h
    have hopt := pathOpt_le_card hS
    exact congrArg Nat.cast (by omega : S.card = pathOpt r ℓ w + d)

/-- Exact degree of a vertex in `pathGraph ℓ` outside `S`, expressed in terms of its neighbors. -/
theorem pathGraph_deg_eq {ℓ : ℕ} (_hℓ : 2 ≤ ℓ) (S : Finset (Fin ℓ)) (v : Fin ℓ) :
    (Finset.univ.filter (fun u : Fin ℓ => (pathGraph ℓ).Adj v u ∧ u ∉ S)).card =
      (if h0 : 0 < v.1 then (if ⟨v.1 - 1, by omega⟩ ∈ S then 0 else 1) else 0) +
      (if h1 : v.1 + 1 < ℓ then (if ⟨v.1 + 1, by omega⟩ ∈ S then 0 else 1) else 0) := by
  let L : Finset (Fin ℓ) :=
    if h0 : 0 < v.1 then
      (if ⟨v.1 - 1, by omega⟩ ∈ S then ∅ else {⟨v.1 - 1, by omega⟩})
    else ∅
  let R : Finset (Fin ℓ) :=
    if h1 : v.1 + 1 < ℓ then
      (if ⟨v.1 + 1, by omega⟩ ∈ S then ∅ else {⟨v.1 + 1, by omega⟩})
    else ∅
  have hEq :
      Finset.univ.filter (fun u : Fin ℓ => (pathGraph ℓ).Adj v u ∧ u ∉ S) = L ∪ R := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathGraph_adj_iff, Finset.mem_union]
    constructor
    · rintro ⟨hvu | huv, huS⟩
      · right
        have h1 : v.1 + 1 < ℓ := by omega
        have hueq : u = ⟨v.1 + 1, h1⟩ := Fin.ext hvu.symm
        rw [hueq] at huS ⊢; simp [R, h1, huS]
      · left
        have h0 : 0 < v.1 := by omega
        have hueq : u = ⟨v.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hueq] at huS ⊢; simp [L, h0, huS]
    · rintro (huL | huR)
      · dsimp only [L] at huL
        split_ifs at huL with h0 hmem
        · cases huL
        · rw [Finset.mem_singleton.mp huL]; exact ⟨Or.inr (by dsimp only; omega), hmem⟩
        · cases huL
      · dsimp only [R] at huR
        split_ifs at huR with h1 hmem
        · cases huR
        · rw [Finset.mem_singleton.mp huR]; exact ⟨Or.inl rfl, hmem⟩
        · cases huR
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]; intro u huL huR
    dsimp only [L] at huL; dsimp only [R] at huR
    split_ifs at huL with h0 hmem0
    · cases huL
    · rw [Finset.mem_singleton.mp huL] at huR
      split_ifs at huR with h1 hmem1
      · cases huR
      · have h := congrArg Fin.val (Finset.mem_singleton.mp huR); dsimp only at h; omega
      · cases huR
    · cases huL
  rw [hEq, Finset.card_union_of_disjoint hdisj]
  have hL :
      L.card = if h0 : 0 < v.1 then (if ⟨v.1 - 1, by omega⟩ ∈ S then 0 else 1) else 0 := by
    dsimp only [L]; split_ifs <;> simp
  have hR :
      R.card = if h1 : v.1 + 1 < ℓ then (if ⟨v.1 + 1, by omega⟩ ∈ S then 0 else 1) else 0 := by
    dsimp only [R]; split_ifs <;> simp
  rw [hL, hR]

/-! ### Inner capacity list conversions -/

/-- Build a weighted path weight function on `Fin (cs.length + 2)` from inner capacities `cs`. -/
def capsToWeight (r : ℕ) (cs : List ℕ) (v : Fin (cs.length + 2)) : ℕ :=
  if h0 : v.1 = 0 then r - 1
  else if h1 : v.1 = cs.length + 1 then r - 1
  else r - cs[v.1 - 1]'(by omega)

theorem capsToWeight_zero (r : ℕ) (cs : List ℕ) :
    capsToWeight r cs ⟨0, by omega⟩ = r - 1 := by simp [capsToWeight]

theorem capsToWeight_last (r : ℕ) (cs : List ℕ) :
    capsToWeight r cs ⟨cs.length + 1, by omega⟩ = r - 1 := by simp [capsToWeight]

theorem capsToWeight_inner (r : ℕ) (cs : List ℕ) (k : ℕ) (hk : k < cs.length) :
    capsToWeight r cs ⟨k + 1, by omega⟩ = r - cs[k]'hk := by
  simp [capsToWeight, Nat.ne_of_lt hk]

/-- Extract the inner capacity list `k ↦ r - w (k + 1)` from a weighted path on `Fin ℓ`. -/
def weightToCaps (r ℓ : ℕ) (w : Fin ℓ → ℕ) : List ℕ :=
  (List.range (ℓ - 2)).map fun k =>
    if hk : k + 1 < ℓ then r - w ⟨k + 1, hk⟩ else 0

theorem weightToCaps_length (r ℓ : ℕ) (w : Fin ℓ → ℕ) :
    (weightToCaps r ℓ w).length = ℓ - 2 := by
  simp [weightToCaps]

theorem capsToWeight_isValid {r : ℕ} {cs : List ℕ}
    (hlen : 3 ≤ cs.length) (hcap : ∀ c ∈ cs, c ≤ min 2 r) :
    IsValidPathWeight r (cs.length + 2) (capsToWeight r cs) := by
  refine ⟨by omega, by simp [capsToWeight], by simp [capsToWeight], fun i h0 h1 => ?_⟩
  have hle := hcap _ (List.getElem_mem (show i.1 - 1 < cs.length by omega))
  have hne0 : i.1 ≠ 0 := by omega
  have hne1 : i.1 ≠ cs.length + 1 := by omega
  simp only [capsToWeight, hne0, ↓reduceDIte, hne1]
  omega

theorem weightToCaps_le {r ℓ : ℕ} {w : Fin ℓ → ℕ} (hw : IsValidPathWeight r ℓ w) :
    ∀ c ∈ weightToCaps r ℓ w, c ≤ min 2 r := by
  obtain ⟨hℓ, _, _, hinner⟩ := hw
  intro c hc
  simp only [weightToCaps, List.mem_map, List.mem_range] at hc
  obtain ⟨k, hk, rfl⟩ := hc
  have hk1 : k + 1 < ℓ := by omega
  simp only [hk1, ↓reduceDIte]
  have h := hinner ⟨k + 1, hk1⟩ (by dsimp only; omega) (by dsimp only; omega)
  omega

theorem capsToWeight_weightToCaps {r ℓ : ℕ} {w : Fin ℓ → ℕ} (hw : IsValidPathWeight r ℓ w)
    (v : Fin ((weightToCaps r ℓ w).length + 2)) :
    capsToWeight r (weightToCaps r ℓ w) v =
      w ⟨v.1, by have hv := v.2; have hlen := weightToCaps_length r ℓ w
                 have ⟨hℓ, _⟩ := hw; omega⟩ := by
  obtain ⟨hℓ, hw0, hw1, hinner⟩ := hw
  have hlen := weightToCaps_length r ℓ w
  have hv := v.2
  dsimp only [capsToWeight]
  split_ifs with h0 h1
  · have heq : (⟨v.1, by omega⟩ : Fin ℓ) = ⟨0, by omega⟩ := Fin.ext h0
    rw [heq, hw0]
  · have heq : (⟨v.1, by omega⟩ : Fin ℓ) = ⟨ℓ - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq, hw1]
  · have hk : v.1 - 1 < ℓ - 2 := by omega
    have hget : (weightToCaps r ℓ w)[v.1 - 1]'(by omega) = r - w ⟨v.1, by omega⟩ := by
      simp only [weightToCaps, List.getElem_map, List.getElem_range]
      have hk1 : v.1 - 1 + 1 < ℓ := by omega
      simp only [hk1, ↓reduceDIte]
      have hidx : (⟨v.1 - 1 + 1, hk1⟩ : Fin ℓ) = ⟨v.1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx]
    rw [hget]
    have hb := hinner ⟨v.1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    omega

end Papers.arxiv_2308_00501

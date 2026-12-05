module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Ovcharov, "OBDD(Join) Proofs Cannot Be
   Balanced", lipics-mfcs-2023-72, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2023.72. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_mfcs_2023_72.GridExpansion
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Hard Configurations for OBDDs on `Peb(Grid_n)` (Subsection 3.1)

This module formalizes the construction of the well-separated special node set `W_π` and partner
set `U_π` inside the bottom-right `k × k` subgrid `[m - k, m - 1] × [m - k, m - 1]` of `Grid_n`
for an arbitrary variable order `π`, proves path connectivity outside the `ℓ_∞`-balls (Claim 14),
and proves the `2^d` OBDD size lower bound for hard configurations (Lemma 13).

## Main definitions

* `Papers.«lipics-mfcs-2023-72».linfDist`: `ℓ_∞` distance on `Fin n × Fin n`.
* `Papers.«lipics-mfcs-2023-72».gridBall`: `ℓ_∞` ball `B(v)` of radius `1`.
* `Papers.«lipics-mfcs-2023-72».SpecialSetData`: the separated special set `W_π`, partner map
  `partner`, and prefix cut `prefixCut` constructed in Subsection 3.1.

## Main results

* `Papers.«lipics-mfcs-2023-72».exists_specialSetData`: constructs `W_π` of size `≥ k / 9464`
  for `2 ≤ k ≤ m ≤ n - 1`.
* `Papers.«lipics-mfcs-2023-72».exists_path_in_L`: Claim 14, directed paths from `z` to every
  vertex in `L`.
* `Papers.«lipics-mfcs-2023-72».obdd_size_ge_two_pow_of_hard_config`: Lemma 13.
-/

public section

namespace Papers.lipics_mfcs_2023_72

open Cslib.Logic.PL

/-! ### `ℓ_∞` Distance, Balls, and Greedy Independent Sets -/

/-- The `ℓ_∞` distance between two vertices of `Grid_n`. -/
@[expose] def linfDist {n : ℕ} (u v : Fin n × Fin n) : ℕ :=
  max (Int.natAbs ((u.1.val : ℤ) - v.1.val)) (Int.natAbs ((u.2.val : ℤ) - v.2.val))

/-- Symmetry of `linfDist`. -/
theorem linfDist_symm {n : ℕ} (u v : Fin n × Fin n) : linfDist u v = linfDist v u := by
  unfold linfDist
  have h1 : Int.natAbs ((u.1.val : ℤ) - v.1.val) = Int.natAbs ((v.1.val : ℤ) - u.1.val) := by
    rw [← Int.natAbs_neg]; congr 1; omega
  have h2 : Int.natAbs ((u.2.val : ℤ) - v.2.val) = Int.natAbs ((v.2.val : ℤ) - u.2.val) := by
    rw [← Int.natAbs_neg]; congr 1; omega
  rw [h1, h2]

/-- The `ℓ_∞` ball `B(v)` of radius `1` around `v` in `Grid_n`. -/
@[expose] def gridBall {n : ℕ} (v : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun u => linfDist u v ≤ 1

/-- Membership in `gridBall v`. -/
theorem mem_gridBall_iff {n : ℕ} {u v : Fin n × Fin n} :
    u ∈ gridBall v ↔ linfDist u v ≤ 1 := by
  simp [gridBall]

/-- General greedy independent-set bound: if every element of `S` has closed neighborhood of size
at most `C` under a symmetric conflict relation `adj`, then `S` contains an independent subset `I`
with `S.card ≤ C * I.card`. -/
private theorem exists_large_independent_set {α : Type*} [DecidableEq α] (S : Finset α)
    (adj : α → α → Prop) [DecidableRel adj] (C : ℕ)
    (hdeg : ∀ x ∈ S, (S.filter fun y => y = x ∨ adj x y).card ≤ C)
    (hsym : ∀ x y, adj x y → adj y x) :
    ∃ I ⊆ S, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ adj x y) ∧ S.card ≤ C * I.card := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨x, hxS⟩ := hne
      let Nx : Finset α := S.filter fun y => y = x ∨ adj x y
      have hxNx : x ∈ Nx := Finset.mem_filter.mpr ⟨hxS, Or.inl rfl⟩
      have hNx_le : Nx.card ≤ C := hdeg x hxS
      let S' : Finset α := S \ Nx
      have hS'_sub : S' ⊆ S := Finset.sdiff_subset
      have hS'_card : S'.card < m := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset (Finset.filter_subset _ S) ⟨x, hxNx⟩)
      have hdeg' : ∀ z ∈ S', (S'.filter fun y => y = z ∨ adj z y).card ≤ C := by
        intro z hz
        calc (S'.filter fun y => y = z ∨ adj z y).card
            ≤ (S.filter fun y => y = z ∨ adj z y).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ hS'_sub)
          _ ≤ C := hdeg z (hS'_sub hz)
      obtain ⟨I', hI'sub, hI'ind, hI'card⟩ := ih S'.card hS'_card S' hdeg' rfl
      have hxI' : x ∉ I' := fun hx => (Finset.mem_sdiff.mp (hI'sub hx)).2 hxNx
      refine ⟨insert x I', Finset.insert_subset hxS (hI'sub.trans hS'_sub), ?_, ?_⟩
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact absurd rfl hab
        · intro hadj
          exact (Finset.mem_sdiff.mp (hI'sub hb')).2
            (Finset.mem_filter.mpr ⟨hS'_sub (hI'sub hb'), Or.inr hadj⟩)
        · intro hadj
          exact (Finset.mem_sdiff.mp (hI'sub ha')).2
            (Finset.mem_filter.mpr ⟨hS'_sub (hI'sub ha'), Or.inr (hsym _ _ hadj)⟩)
        · exact hI'ind a ha' b hb' hab
      · have hdiff : S'.card + Nx.card = S.card := by
          have h := Finset.card_sdiff_add_card_inter S Nx
          rwa [Finset.inter_eq_right.mpr (Finset.filter_subset _ S)] at h
        rw [Finset.card_insert_of_notMem hxI', mul_add, mul_one]
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simp only [Finset.card_empty] at hcard
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp [← hcard]⟩

/-- Every vertex in `Grid_n` has at most `4` incident edges. -/
private theorem card_incident_gridEdges_le_four {n : ℕ} (v : Fin n × Fin n)
    [DecidablePred fun e : (Fin n × Fin n) × (Fin n × Fin n) =>
      (gridDigraph n).Adj e.1 e.2 ∧ (e.1 = v ∨ e.2 = v)] :
    (Finset.univ.filter fun e : (Fin n × Fin n) × (Fin n × Fin n) =>
      (gridDigraph n).Adj e.1 e.2 ∧ (e.1 = v ∨ e.2 = v)).card ≤ 4 := by
  classical
  let E := Finset.univ.filter fun e : (Fin n × Fin n) × (Fin n × Fin n) =>
    (gridDigraph n).Adj e.1 e.2 ∧ (e.1 = v ∨ e.2 = v)
  let tag : (Fin n × Fin n) × (Fin n × Fin n) → Fin 4 := fun e =>
    if e.1 = v then
      if e.1.1.val + 1 = e.2.1.val then 0 else 1
    else
      if e.1.1.val + 1 = e.2.1.val then 2 else 3
  have hinj : Set.InjOn tag E := by
    intro e₁ he₁ e₂ he₂ htag
    rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
    obtain ⟨hadj₁, hinc₁⟩ := he₁.2
    obtain ⟨hadj₂, hinc₂⟩ := he₂.2
    dsimp only [tag] at htag
    by_cases h1 : e₁.1 = v <;> by_cases h2 : e₂.1 = v
    · by_cases d1 : e₁.1.1.val + 1 = e₁.2.1.val <;>
        by_cases d2 : e₂.1.1.val + 1 = e₂.2.1.val
      · rcases hadj₁ with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
        · rcases hadj₂ with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩
          · exact Prod.ext (h1.trans h2.symm)
              (Prod.ext (Fin.ext (by rw [← hx1, ← hx2, h1, h2])) (by rw [← hy1, ← hy2, h1, h2]))
          · exfalso; rw [hx2] at d2; omega
        · exfalso; rw [hx1] at d1; omega
      · split_ifs at htag; contradiction
      · split_ifs at htag; contradiction
      · rcases hadj₁ with ⟨hx1, _⟩ | ⟨hx1, hy1⟩
        · exact absurd hx1 d1
        · rcases hadj₂ with ⟨hx2, _⟩ | ⟨hx2, hy2⟩
          · exact absurd hx2 d2
          · exact Prod.ext (h1.trans h2.symm)
              (Prod.ext (by rw [← hx1, ← hx2, h1, h2]) (Fin.ext (by rw [← hy1, ← hy2, h1, h2])))
    · split_ifs at htag <;> contradiction
    · split_ifs at htag <;> contradiction
    · have h1' : e₁.2 = v := hinc₁.resolve_left h1
      have h2' : e₂.2 = v := hinc₂.resolve_left h2
      by_cases d1 : e₁.1.1.val + 1 = e₁.2.1.val <;>
        by_cases d2 : e₂.1.1.val + 1 = e₂.2.1.val
      · rcases hadj₁ with ⟨hx1, hy1⟩ | ⟨hx1, _⟩
        · rcases hadj₂ with ⟨hx2, hy2⟩ | ⟨hx2, _⟩
          · exact Prod.ext
              (Prod.ext (Fin.ext (by rw [h1'] at hx1; rw [h2'] at hx2; omega))
                (by rw [hy1, hy2, h1', h2']))
              (h1'.trans h2'.symm)
          · exfalso; rw [hx2] at d2; omega
        · exfalso; rw [hx1] at d1; omega
      · split_ifs at htag; contradiction
      · split_ifs at htag; contradiction
      · rcases hadj₁ with ⟨hx1, _⟩ | ⟨hx1, hy1⟩
        · exact absurd hx1 d1
        · rcases hadj₂ with ⟨hx2, _⟩ | ⟨hx2, hy2⟩
          · exact absurd hx2 d2
          · exact Prod.ext
              (Prod.ext (by rw [hx1, hx2, h1', h2'])
                (Fin.ext (by rw [h1'] at hy1; rw [h2'] at hy2; omega)))
              (h1'.trans h2'.symm)
  calc (Finset.univ.filter fun e : (Fin n × Fin n) × (Fin n × Fin n) =>
        (gridDigraph n).Adj e.1 e.2 ∧ (e.1 = v ∨ e.2 = v)).card
      ≤ (Finset.univ : Finset (Fin 4)).card :=
        Finset.card_le_card_of_injOn tag (fun _ _ => Finset.mem_univ _) hinj
    _ = 4 := by simp

/-- Every `ℓ_∞`-ball of radius `6` in `Grid_n` contains at most `169 = 13²` vertices. -/
private theorem card_linfBall6_le {n : ℕ} (v : Fin n × Fin n) :
    (Finset.univ.filter fun u : Fin n × Fin n => linfDist u v ≤ 6).card ≤ 169 := by
  let S := Finset.univ.filter fun u : Fin n × Fin n => linfDist u v ≤ 6
  let emb : Fin n × Fin n → Fin 13 × Fin 13 := fun u =>
    if h : linfDist u v ≤ 6 then
      (⟨(u.1.val + 6 - v.1.val), by
          have h1 : Int.natAbs ((u.1.val : ℤ) - v.1.val) ≤ 6 := le_trans (le_max_left _ _) h
          omega⟩,
       ⟨(u.2.val + 6 - v.2.val), by
          have h2 : Int.natAbs ((u.2.val : ℤ) - v.2.val) ≤ 6 := le_trans (le_max_right _ _) h
          omega⟩)
    else (0, 0)
  have hinj : Set.InjOn emb S := by
    intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
    simp only [emb, hu₁.2, hu₂.2, ↓reduceDIte, Prod.mk.injEq, Fin.ext_iff] at heq
    have h1a : Int.natAbs ((u₁.1.val : ℤ) - v.1.val) ≤ 6 := le_trans (le_max_left _ _) hu₁.2
    have h2a : Int.natAbs ((u₁.2.val : ℤ) - v.2.val) ≤ 6 := le_trans (le_max_right _ _) hu₁.2
    have h1b : Int.natAbs ((u₂.1.val : ℤ) - v.1.val) ≤ 6 := le_trans (le_max_left _ _) hu₂.2
    have h2b : Int.natAbs ((u₂.2.val : ℤ) - v.2.val) ≤ 6 := le_trans (le_max_right _ _) hu₂.2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  calc S.card ≤ (Finset.univ : Finset (Fin 13 × Fin 13)).card :=
        Finset.card_le_card_of_injOn emb (fun _ _ => Finset.mem_univ _) hinj
    _ = 169 := by simp

/-! ### Construction of `W_π`, `U_π`, and Prefix Cut `P₁` -/

/-- The separated special-node structure constructed in Subsection 3.1 for a variable order `π`
and subgrid parameters `m, k` with `2 ≤ k ≤ m ≤ n - 1`. -/
structure SpecialSetData (n m k : ℕ) (π : LinearOrder (Fin n × Fin n)) where
  /-- The set `W_π` of `ℓ_∞`-distance-`7`-separated special nodes inside `[m-k, m-1]²`. -/
  special : Finset (Fin n × Fin n)
  /-- For each `w ∈ special`, the unique matching predecessor `u ∈ U_π` with `(u, w) ∈ E_{1,π}`. -/
  partner : Fin n × Fin n → Fin n × Fin n
  /-- Downward-closed prefix of `π` separating `A_π` from `B_π`. -/
  prefixCut : Set (Fin n × Fin n)
  /-- Majority edge direction (`true`: `partner w ∈ prefixCut, w ∉ prefixCut`; `false`: reverse). -/
  dirFwd : Bool
  /-- `W_π` lies in `[m - k, m - 1] × [m - k, m - 1]`. -/
  mem_subgrid : ∀ w ∈ special,
    m - k ≤ w.1.val ∧ w.1.val < m ∧ m - k ≤ w.2.val ∧ w.2.val < m
  /-- Every `(partner w, w)` is a directed edge of `Grid_n`. -/
  partner_adj : ∀ w ∈ special, (gridDigraph n).Adj (partner w) w
  /-- Any two distinct nodes in `W_π` have `ℓ_∞` distance at least `7`. -/
  dist_ge_seven : ∀ w₁ ∈ special, ∀ w₂ ∈ special, w₁ ≠ w₂ → 7 ≤ linfDist w₁ w₂
  /-- `prefixCut` is downward-closed with respect to `π`. -/
  prefixCut_downward : ∀ a ∈ prefixCut, ∀ b, b ∉ prefixCut → π.lt a b
  /-- All matching edges cross `prefixCut` in the same direction given by `dirFwd`. -/
  crosses_cut : ∀ w ∈ special,
    if dirFwd then partner w ∈ prefixCut ∧ w ∉ prefixCut
    else w ∈ prefixCut ∧ partner w ∉ prefixCut
  /-- Size lower bound `|W_π| ≥ k / 9464`. -/
  card_lower : k ≤ 9464 * special.card

/-- Helper: split `Fin k × Fin k` into its lower half `A₀` of size `⌊k² / 2⌋` and `A₀ᶜ` along a
linear order `πk`. -/
private theorem exists_balanced_cut_of_linearOrder (k : ℕ)
    (πk : LinearOrder (Fin k × Fin k)) :
    ∃ A₀ : Finset (Fin k × Fin k),
      A₀.card = k ^ 2 / 2 ∧ ∀ a ∈ A₀, ∀ b ∉ A₀, πk.lt a b := by
  classical
  have : IsTrans (Fin k × Fin k) πk.le := ⟨πk.le_trans⟩
  have : Std.Antisymm πk.le := ⟨πk.le_antisymm⟩
  have : Std.Total πk.le := ⟨πk.le_total⟩
  let L : List (Fin k × Fin k) := (Finset.univ : Finset (Fin k × Fin k)).sort πk.le
  have hL_len : L.length = k ^ 2 := by
    change (Finset.univ.sort πk.le).length = k ^ 2
    rw [Finset.length_sort, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  have hL_nodup : L.Nodup := Finset.sort_nodup Finset.univ πk.le
  have hL_pair : L.Pairwise πk.lt := by
    have hle : L.Pairwise πk.le := Finset.pairwise_sort Finset.univ πk.le
    exact (hle.and hL_nodup).imp fun {a b} h => (πk.lt_iff_le_not_ge a b).mpr
      ⟨h.1, fun hge => h.2 (πk.le_antisymm a b h.1 hge)⟩
  have hL_mem : ∀ p : Fin k × Fin k, p ∈ L := fun p =>
    (Finset.mem_sort πk.le).mpr (Finset.mem_univ p)
  let A₀ : Finset (Fin k × Fin k) := (L.take (k ^ 2 / 2)).toFinset
  refine ⟨A₀, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup (hL_nodup.take), List.length_take, hL_len]
    omega
  · intro a ha b hb
    have haL : a ∈ L.take (k ^ 2 / 2) := List.mem_toFinset.mp ha
    have hbL : b ∉ L.take (k ^ 2 / 2) := fun h => hb (List.mem_toFinset.mpr h)
    obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem haL
    have hia_lt : ia < k ^ 2 / 2 := by
      have := List.length_take (i := k ^ 2 / 2) (l := L); omega
    have hia_L : ia < L.length := by omega
    have ha_eq : (L.take (k ^ 2 / 2))[ia] = L[ia] := List.getElem_take
    obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem (hL_mem b)
    have hib_ge : k ^ 2 / 2 ≤ ib := by
      by_contra hlt
      push Not at hlt
      have hmem : L[ib] ∈ L.take (k ^ 2 / 2) := by
        have hidx : ib < (L.take (k ^ 2 / 2)).length := by rw [List.length_take, hL_len]; omega
        rw [← List.getElem_take (xs := L) (i := ib) (j := k ^ 2 / 2) (h := hidx)]
        exact List.getElem_mem hidx
      exact hbL hmem
    rw [ha_eq]
    exact List.pairwise_iff_getElem.mp hL_pair ia ib hia_L hib (by omega)

/-- **Subsection 3.1 construction**: For every `2 ≤ k ≤ m ≤ n - 1` and every variable order `π`
on `V(Grid_n)`, there exists `SpecialSetData n m k π` with `k ≤ 9464 * |W_π|`. -/
theorem exists_specialSetData {n m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n - 1)
    (π : LinearOrder (Fin n × Fin n)) : Nonempty (SpecialSetData n m k π) := by
  classical
  -- Step 1: Embed `Grid_k` into `[m - k, m - 1] × [m - k, m - 1]` of `Grid_n`
  let shift : Fin k × Fin k ↪ Fin n × Fin n :=
    { toFun := fun p => (⟨m - k + p.1.val, by omega⟩, ⟨m - k + p.2.val, by omega⟩)
      inj' := fun p q hpq => by
        have h1 : m - k + p.1.val = m - k + q.1.val := congrArg (fun r => r.1.val) hpq
        have h2 : m - k + p.2.val = m - k + q.2.val := congrArg (fun r => r.2.val) hpq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)) }
  have hshift_adj : ∀ a b : Fin k × Fin k,
      (gridDigraph k).Adj a b → (gridDigraph n).Adj (shift a) (shift b) := by
    intro a b hab
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      change m - k + a.1.val + 1 = m - k + b.1.val ∧ (shift a).2 = (shift b).2
      exact ⟨by omega, Fin.ext (by dsimp [shift]; exact congrArg (m - k + Fin.val ·) h2)⟩
    · right
      change (shift a).1 = (shift b).1 ∧ m - k + a.2.val + 1 = m - k + b.2.val
      exact ⟨Fin.ext (by dsimp [shift]; exact congrArg (m - k + Fin.val ·) h1), by omega⟩
  -- Step 2: Split `Fin k × Fin k` into `A₀` (first `⌊k²/2⌋` under `π`) and `A₀ᶜ`
  let πk : LinearOrder (Fin k × Fin k) := @LinearOrder.lift' _ _ π shift shift.injective
  obtain ⟨A₀, hA₀_card, hA₀_lt⟩ := exists_balanced_cut_of_linearOrder k πk
  -- Step 3: Apply Lemma 11 (`gridDigraph_cutEdges_lower_bound`) to get `k ≤ 4 * |E(A₀, B₀)|`
  have hsq : 4 ≤ k ^ 2 := by nlinarith
  have hcut : k ≤ 4 * (cutEdges (gridDigraph k) A₀ A₀ᶜ).card :=
    gridDigraph_cutEdges_lower_bound A₀ (by rw [hA₀_card]; omega) (by rw [hA₀_card]; omega)
  -- Step 4: Pick majority direction `E₀` (`k ≤ 8 * |E₀|`)
  let Efwd := (cutEdges (gridDigraph k) A₀ A₀ᶜ).filter fun e => e.1 ∈ A₀ ∧ e.2 ∉ A₀
  let Ebwd := (cutEdges (gridDigraph k) A₀ A₀ᶜ).filter fun e => e.1 ∉ A₀ ∧ e.2 ∈ A₀
  have hcut_sub : cutEdges (gridDigraph k) A₀ A₀ᶜ ⊆ Efwd ∪ Ebwd := by
    intro e he
    have he' := (mem_cutEdges_iff.mp he).2
    rw [Finset.mem_union]
    rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨he, h1, Finset.mem_compl.mp h2⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨he, Finset.mem_compl.mp h1, h2⟩)
  have hcut_le : (cutEdges (gridDigraph k) A₀ A₀ᶜ).card ≤ Efwd.card + Ebwd.card :=
    le_trans (Finset.card_le_card hcut_sub) (Finset.card_union_le Efwd Ebwd)
  let dirFwd : Bool := decide (Ebwd.card ≤ Efwd.card)
  let E0k : Finset ((Fin k × Fin k) × (Fin k × Fin k)) := if dirFwd then Efwd else Ebwd
  have hE0k_card : k ≤ 8 * E0k.card := by
    dsimp only [E0k]
    by_cases h : Ebwd.card ≤ Efwd.card
    · have hd : dirFwd = true := decide_eq_true h
      rw [hd]
      simp only [↓reduceIte]
      omega
    · have hd : dirFwd = false := decide_eq_false h
      rw [hd]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
  -- Map `E0k` to `Grid_n`
  let mapEdge : (Fin k × Fin k) × (Fin k × Fin k) → (Fin n × Fin n) × (Fin n × Fin n) :=
    fun e => (shift e.1, shift e.2)
  have hmapEdge_inj : Function.Injective mapEdge := fun e₁ e₂ h =>
    Prod.ext (shift.injective (congrArg Prod.fst h)) (shift.injective (congrArg Prod.snd h))
  let E0 : Finset ((Fin n × Fin n) × (Fin n × Fin n)) := E0k.image mapEdge
  have hE0_card : k ≤ 8 * E0.card := by
    rw [Finset.card_image_of_injective E0k hmapEdge_inj]
    exact hE0k_card
  have hE0_adj : ∀ e ∈ E0, (gridDigraph n).Adj e.1 e.2 := by
    intro e he
    obtain ⟨ek, hek, rfl⟩ := Finset.mem_image.mp he
    have hek_cut : ek ∈ cutEdges (gridDigraph k) A₀ A₀ᶜ := by
      dsimp only [E0k] at hek
      split_ifs at hek <;> exact (Finset.mem_filter.mp hek).1
    exact hshift_adj ek.1 ek.2 (mem_cutEdges_iff.mp hek_cut).1
  -- Step 5: Greedy matching `E1 ⊆ E0` (`k ≤ 56 * |E1|`)
  let shareEnd (e₁ e₂ : (Fin n × Fin n) × (Fin n × Fin n)) : Prop :=
    e₁.1 = e₂.1 ∨ e₁.1 = e₂.2 ∨ e₁.2 = e₂.1 ∨ e₁.2 = e₂.2
  have hdegE0 : ∀ e ∈ E0, (E0.filter fun e' => e' = e ∨ shareEnd e e').card ≤ 7 := by
    intro e he
    let inc1 := Finset.univ.filter fun e' : (Fin n × Fin n) × (Fin n × Fin n) =>
      (gridDigraph n).Adj e'.1 e'.2 ∧ (e'.1 = e.1 ∨ e'.2 = e.1)
    let inc2 := Finset.univ.filter fun e' : (Fin n × Fin n) × (Fin n × Fin n) =>
      (gridDigraph n).Adj e'.1 e'.2 ∧ (e'.1 = e.2 ∨ e'.2 = e.2)
    have hsub : (E0.filter fun e' => e' = e ∨ shareEnd e e') ⊆ inc1 ∪ inc2 := by
      intro e' he'
      obtain ⟨he'0, hor⟩ := Finset.mem_filter.mp he'
      have hadj' := hE0_adj e' he'0
      rw [Finset.mem_union]
      rcases hor with rfl | hsh
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj', Or.inl rfl⟩)
      · rcases hsh with h | h | h | h
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj', Or.inl h.symm⟩)
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj', Or.inr h.symm⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj', Or.inl h.symm⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj', Or.inr h.symm⟩)
    have he_inter : e ∈ inc1 ∩ inc2 := Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE0_adj e he, Or.inl rfl⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE0_adj e he, Or.inr rfl⟩⟩
    have h1 : inc1.card ≤ 4 := by convert card_incident_gridEdges_le_four e.1
    have h2 : inc2.card ≤ 4 := by convert card_incident_gridEdges_le_four e.2
    have hunion := Finset.card_union_add_card_inter inc1 inc2
    have hpos : 1 ≤ (inc1 ∩ inc2).card := Finset.card_pos.mpr ⟨e, he_inter⟩
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨E1, hE1_sub, hE1_match, hE1_card⟩ :=
    exists_large_independent_set E0 shareEnd 7 hdegE0 (by
      intro a b h; rcases h with h | h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr (Or.inl h.symm))
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr (Or.inr h.symm)))
  -- Step 6: Special nodes `S = E1.image Prod.snd`, then `ℓ_∞`-distance-7 subset `W ⊆ S`
  let S : Finset (Fin n × Fin n) := E1.image Prod.snd
  have hsnd_inj : Set.InjOn Prod.snd (E1 : Set ((Fin n × Fin n) × (Fin n × Fin n))) := by
    intro e₁ he₁ e₂ he₂ hsnd
    rw [Finset.mem_coe] at he₁ he₂
    by_contra hne
    exact hE1_match e₁ he₁ e₂ he₂ hne (Or.inr (Or.inr (Or.inr hsnd)))
  have hS_card : S.card = E1.card := Finset.card_image_of_injOn hsnd_inj
  let close6 (u v : Fin n × Fin n) : Prop := linfDist u v ≤ 6
  have hdegS : ∀ v ∈ S, (S.filter fun u => u = v ∨ close6 v u).card ≤ 169 := by
    intro v _
    have hsub : (S.filter fun u => u = v ∨ close6 v u) ⊆
        Finset.univ.filter fun u : Fin n × Fin n => linfDist u v ≤ 6 := by
      intro u hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases (Finset.mem_filter.mp hu).2 with rfl | hc
      · simp [linfDist]
      · rw [linfDist_symm]; exact hc
    exact le_trans (Finset.card_le_card hsub) (card_linfBall6_le v)
  obtain ⟨W, hW_sub, hW_ind, hW_card⟩ :=
    exists_large_independent_set S close6 169 hdegS
      (fun u v h => by dsimp [close6] at h ⊢; rwa [linfDist_symm])
  -- Step 7: Define `partner` and `prefixCut` and verify all fields of `SpecialSetData`
  have hW_edge : ∀ w ∈ W, ∃ u : Fin n × Fin n, (u, w) ∈ E1 := by
    intro w hw
    obtain ⟨⟨u, w'⟩, he, heq⟩ := Finset.mem_image.mp (hW_sub hw)
    dsimp only at heq
    subst heq
    exact ⟨u, he⟩
  let partner : Fin n × Fin n → Fin n × Fin n := fun w =>
    if hw : w ∈ W then (hW_edge w hw).choose else w
  let prefixCut : Set (Fin n × Fin n) := { v | ∃ a ∈ A₀, π.le v (shift a) }
  have hshift_in_cut : ∀ a ∈ A₀, shift a ∈ prefixCut := fun a ha =>
    ⟨a, ha, π.le_refl _⟩
  have hshift_not_cut : ∀ b ∉ A₀, shift b ∉ prefixCut := by
    intro b hb ⟨a, ha, hle⟩
    have hlt : π.lt (shift a) (shift b) := hA₀_lt a ha b hb
    exact ((π.lt_iff_le_not_ge (shift a) (shift b)).mp hlt).2 hle
  refine ⟨{
    special := W
    partner := partner
    prefixCut := prefixCut
    dirFwd := dirFwd
    mem_subgrid := ?_
    partner_adj := ?_
    dist_ge_seven := ?_
    prefixCut_downward := ?_
    crosses_cut := ?_
    card_lower := ?_
  }⟩
  · intro w hw
    have h1 : (partner w, w) ∈ E0 := hE1_sub (by
      simp only [partner, hw, ↓reduceDIte]
      exact (hW_edge w hw).choose_spec)
    obtain ⟨ek, _, hek⟩ := Finset.mem_image.mp h1
    have hw_eq : w = shift ek.2 := (congrArg Prod.snd hek).symm
    have hval1 : w.1.val = m - k + ek.2.1.val := by rw [hw_eq]; rfl
    have hval2 : w.2.val = m - k + ek.2.2.val := by rw [hw_eq]; rfl
    have h1lt := ek.2.1.isLt
    have h2lt := ek.2.2.isLt
    omega
  · intro w hw
    have h1 : (partner w, w) ∈ E0 := hE1_sub (by
      simp only [partner, hw, ↓reduceDIte]
      exact (hW_edge w hw).choose_spec)
    exact hE0_adj (partner w, w) h1
  · intro w₁ hw₁ w₂ hw₂ hne
    have hnot := hW_ind w₁ hw₁ w₂ hw₂ hne
    dsimp [close6] at hnot
    omega
  · intro a ⟨a₀, ha₀, ha_le⟩ b hb
    have hb_gt : π.lt (shift a₀) b := by
      by_cases hba : π.le b (shift a₀)
      · exact absurd ⟨a₀, ha₀, hba⟩ hb
      · exact (π.lt_iff_le_not_ge (shift a₀) b).mpr
          ⟨(π.le_total b (shift a₀)).resolve_left hba, hba⟩
    have h1 := (π.lt_iff_le_not_ge (shift a₀) b).mp hb_gt
    exact (π.lt_iff_le_not_ge a b).mpr
      ⟨π.le_trans a (shift a₀) b ha_le h1.1,
        fun hba => h1.2 (π.le_trans b a (shift a₀) hba ha_le)⟩
  · intro w hw
    have h1 : (partner w, w) ∈ E0 := hE1_sub (by
      simp only [partner, hw, ↓reduceDIte]
      exact (hW_edge w hw).choose_spec)
    obtain ⟨ek, hek, heq⟩ := Finset.mem_image.mp h1
    have hu_eq : partner w = shift ek.1 := (congrArg Prod.fst heq).symm
    have hw_eq : w = shift ek.2 := (congrArg Prod.snd heq).symm
    rw [hu_eq, hw_eq]
    cases hdir : dirFwd
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [E0k, hdir, Bool.false_eq_true, ↓reduceIte] at hek
      have hprop := (Finset.mem_filter.mp hek).2
      exact ⟨hshift_in_cut ek.2 hprop.2, hshift_not_cut ek.1 hprop.1⟩
    · simp only [↓reduceIte]
      simp only [E0k, hdir, ↓reduceIte] at hek
      have hprop := (Finset.mem_filter.mp hek).2
      exact ⟨hshift_in_cut ek.1 hprop.1, hshift_not_cut ek.2 hprop.2⟩
  · omega

/-! ### Claim 14: Directed Paths in `L` -/

/-- The region `L = ([x₀, n-1] × [y₀, n-1]) \ ⋃_{w ∈ W'} B(w)` from Subsection 3.1. -/
@[expose] def regionL {n : ℕ} (z : Fin n × Fin n) (W' : Finset (Fin n × Fin n)) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun v => z.1.val ≤ v.1.val ∧ z.2.val ≤ v.2.val ∧ ∀ w ∈ W', v ∉ gridBall w

/-- Helper for Claim 14: every vertex `v ∈ L \ {z}` has an immediate predecessor in `L`. -/
theorem exists_pred_in_regionL {n m k : ℕ} {π : LinearOrder (Fin n × Fin n)}
    (D : SpecialSetData n m k π) {W' : Finset (Fin n × Fin n)} (hW' : W' ⊆ D.special)
    {z : Fin n × Fin n} (hz1 : z.1.val + k + 1 < m) (hz2 : z.2.val + k + 1 < m)
    {v : Fin n × Fin n} (hvL : v ∈ regionL z W') (hvz : v ≠ z) :
    ∃ p ∈ regionL z W', (gridDigraph n).Adj p v := by
  have hv := (Finset.mem_filter.mp hvL).2
  have hball_gt : ∀ w ∈ W', ∀ u ∈ gridBall w, z.1.val < u.1.val ∧ z.2.val < u.2.val := by
    intro w hw u hu
    have hwm := D.mem_subgrid w (hW' hw)
    have hdist := mem_gridBall_iff.mp hu
    have h1 : Int.natAbs ((u.1.val : ℤ) - w.1.val) ≤ 1 := le_trans (le_max_left _ _) hdist
    have h2 : Int.natAbs ((u.2.val : ℤ) - w.2.val) ≤ 1 := le_trans (le_max_right _ _) hdist
    omega
  by_cases hx : v.1.val = z.1.val
  · have hy : z.2.val < v.2.val := by
      have hne : v.2.val ≠ z.2.val := fun h => hvz (Prod.ext (Fin.ext hx) (Fin.ext h))
      omega
    let p : Fin n × Fin n := (v.1, ⟨v.2.val - 1, by have := v.2.isLt; omega⟩)
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [p]; omega, by dsimp [p]; omega,
      fun w hw hp => ?_⟩, Or.inr ⟨rfl, by dsimp [p]; omega⟩⟩
    have hgt := (hball_gt w hw p hp).1
    dsimp [p] at hgt
    omega
  · by_cases hy : v.2.val = z.2.val
    · have hx' : z.1.val < v.1.val := by omega
      let p : Fin n × Fin n := (⟨v.1.val - 1, by have := v.1.isLt; omega⟩, v.2)
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [p]; omega,
        by dsimp [p]; omega, fun w hw hp => ?_⟩, Or.inl ⟨by dsimp [p]; omega, rfl⟩⟩
      have hgt := (hball_gt w hw p hp).2
      dsimp [p] at hgt
      omega
    · let p₁ : Fin n × Fin n := (⟨v.1.val - 1, by have := v.1.isLt; omega⟩, v.2)
      let p₂ : Fin n × Fin n := (v.1, ⟨v.2.val - 1, by have := v.2.isLt; omega⟩)
      by_cases hp1 : p₁ ∈ regionL z W'
      · exact ⟨p₁, hp1, Or.inl ⟨by dsimp [p₁]; omega, rfl⟩⟩
      · by_cases hp2 : p₂ ∈ regionL z W'
        · exact ⟨p₂, hp2, Or.inr ⟨rfl, by dsimp [p₂]; omega⟩⟩
        · exfalso
          simp only [regionL, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
            Classical.not_forall, not_not] at hp1 hp2
          obtain ⟨w₁, hw₁, h1ball⟩ := hp1 (by dsimp [p₁]; omega) (by dsimp [p₁]; omega)
          obtain ⟨w₂, hw₂, h2ball⟩ := hp2 (by dsimp [p₂]; omega) (by dsimp [p₂]; omega)
          have hd1 := mem_gridBall_iff.mp h1ball
          have hd2 := mem_gridBall_iff.mp h2ball
          have h1x : Int.natAbs ((p₁.1.val : ℤ) - w₁.1.val) ≤ 1 := le_trans (le_max_left _ _) hd1
          have h1y : Int.natAbs ((p₁.2.val : ℤ) - w₁.2.val) ≤ 1 := le_trans (le_max_right _ _) hd1
          have h2x : Int.natAbs ((p₂.1.val : ℤ) - w₂.1.val) ≤ 1 := le_trans (le_max_left _ _) hd2
          have h2y : Int.natAbs ((p₂.2.val : ℤ) - w₂.2.val) ≤ 1 := le_trans (le_max_right _ _) hd2
          dsimp only [p₁, p₂] at h1x h1y h2x h2y
          by_cases heqw : w₁ = w₂
          · subst heqw
            have hvball : v ∈ gridBall w₁ := by
              rw [mem_gridBall_iff]
              unfold linfDist
              exact max_le (by omega) (by omega)
            exact hv.2.2 w₁ hw₁ hvball
          · have hsep := D.dist_ge_seven w₁ (hW' hw₁) w₂ (hW' hw₂) heqw
            unfold linfDist at hsep
            have hle3 : max (Int.natAbs ((w₁.1.val : ℤ) - w₂.1.val))
                (Int.natAbs ((w₁.2.val : ℤ) - w₂.2.val)) ≤ 3 :=
              max_le (by omega) (by omega)
            omega

/-- **Claim 14**: For every node `v ∈ L`, there exists a directed path in `Grid_n` from `z` to `v`
lying completely inside `L`. -/
theorem exists_path_in_L {n m k : ℕ} {π : LinearOrder (Fin n × Fin n)}
    (D : SpecialSetData n m k π) {W' : Finset (Fin n × Fin n)} (hW' : W' ⊆ D.special)
    {z : Fin n × Fin n} (hz1 : z.1.val + k + 1 < m) (hz2 : z.2.val + k + 1 < m)
    {v : Fin n × Fin n} (hvL : v ∈ regionL z W') :
    ∃ p : List (Fin n × Fin n), p.head? = some z ∧ p.getLast? = some v ∧
      (∀ u ∈ p, u ∈ regionL z W') ∧ p.IsChain (gridDigraph n).Adj := by
  induction hs : v.1.val + v.2.val using Nat.strong_induction_on generalizing v with
  | ind s ih =>
    by_cases hvz : v = z
    · subst hvz
      exact ⟨[v], rfl, rfl, fun u hu => by rw [List.mem_singleton.mp hu]; exact hvL,
        List.isChain_singleton _⟩
    · obtain ⟨u, huL, huv⟩ := exists_pred_in_regionL D hW' hz1 hz2 hvL hvz
      have hlt : u.1.val + u.2.val < s := hs ▸ gridDigraph_adj_sum_lt huv
      obtain ⟨p, hhead, hlast, hmemL, hchain⟩ := ih _ hlt huL rfl
      have hp_ne : p ≠ [] := fun h => by rw [h] at hhead; cases hhead
      refine ⟨p ++ [v], ?_, ?_, ?_, ?_⟩
      · rw [List.head?_append_of_ne_nil p hp_ne, hhead]
      · simp
      · intro w hw
        rcases List.mem_append.mp hw with hwp | hws
        · exact hmemL w hwp
        · rw [List.mem_singleton.mp hws]; exact hvL
      · rw [List.isChain_append]
        refine ⟨hchain, List.isChain_singleton _, fun x hx y hy => ?_⟩
        rw [hlast] at hx
        cases hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        exact huv

/-! ### Lemma 13: `2^d` Size Lower Bound for Hard Configurations -/

/-- For an interior vertex `w = (a, b)` (`1 ≤ a, b`) with an immediate predecessor `u`, return the
other immediate predecessor `r` of `w` in `Grid_n`. -/
private def otherPred {n : ℕ} (w u : Fin n × Fin n) : Fin n × Fin n :=
  if u.1.val + 1 = w.1.val then
    (w.1, ⟨w.2.val - 1, by have := w.2.isLt; omega⟩)
  else
    (⟨w.1.val - 1, by have := w.1.isLt; omega⟩, w.2)

private theorem otherPred_props {n : ℕ} {w u : Fin n × Fin n}
    (hw1 : 1 ≤ w.1.val) (hw2 : 1 ≤ w.2.val) (hadj : (gridDigraph n).Adj u w) :
    (gridDigraph n).Adj (otherPred w u) w ∧
    otherPred w u ≠ u ∧
    otherPred w u ∈ gridBall w ∧
    ∀ p : Fin n × Fin n, (gridDigraph n).Adj p w ↔ p = u ∨ p = otherPred w u := by
  rcases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hcond : u.1.val + 1 = w.1.val := hx
    have hdef : otherPred w u = (w.1, ⟨w.2.val - 1, by have := w.2.isLt; omega⟩) := by
      unfold otherPred; simp [hcond]
    rw [hdef]
    refine ⟨Or.inr ⟨rfl, by dsimp; omega⟩, fun heq => ?_, ?_, fun p => ?_⟩
    · have h2 : w.2.val - 1 = u.2.val := congrArg (fun r => r.2.val) heq
      omega
    · rw [mem_gridBall_iff]; unfold linfDist; dsimp; exact max_le (by omega) (by omega)
    · constructor
      · rintro (⟨px, py⟩ | ⟨px, py⟩)
        · left; exact Prod.ext (Fin.ext (by omega)) (py.trans hy.symm)
        · right; exact Prod.ext px (Fin.ext (by dsimp; omega))
      · rintro (rfl | rfl)
        · exact Or.inl ⟨hx, hy⟩
        · exact Or.inr ⟨rfl, by dsimp; omega⟩
  · have hcond : ¬ u.1.val + 1 = w.1.val := by rw [hx]; omega
    have hdef : otherPred w u = (⟨w.1.val - 1, by have := w.1.isLt; omega⟩, w.2) := by
      unfold otherPred; simp [hcond]
    rw [hdef]
    refine ⟨Or.inl ⟨by dsimp; omega, rfl⟩, fun heq => ?_, ?_, fun p => ?_⟩
    · have h1 : w.1.val - 1 = u.1.val := congrArg (fun r => r.1.val) heq
      omega
    · rw [mem_gridBall_iff]; unfold linfDist; dsimp; exact max_le (by omega) (by omega)
    · constructor
      · rintro (⟨px, py⟩ | ⟨px, py⟩)
        · right; exact Prod.ext (Fin.ext (by dsimp; omega)) py
        · left; exact Prod.ext (px.trans hx.symm) (Fin.ext (by omega))
      · rintro (rfl | rfl)
        · exact Or.inr ⟨hx, hy⟩
        · exact Or.inl ⟨by dsimp; omega, rfl⟩

/-- **Lemma 13**: Let `S` be a subset of clauses of `Peb(Grid_n)`. Suppose at least one first-type
clause associated with a vertex `z ∈ [0, m - k - 2] × [0, m - k - 2]` is missing from `S`, and
suppose `S` contains all first-type clauses of a subset `W' ⊆ D.special` of cardinality `d`.
Then every `π`-OBDD `B` representing `⋀_{c ∈ S} c` has size at least `2^d`. -/
theorem obdd_size_ge_two_pow_of_hard_config {n m k : ℕ} (hmn : m ≤ n - 1)
    {π : LinearOrder (Fin n × Fin n)} (D : SpecialSetData n m k π)
    {S : Finset (Clause (Fin n × Fin n))} (hSsub : ∀ c ∈ S, c ∈ pebblingCNF (gridDigraph n))
    {z : Fin n × Fin n} (hz1 : z.1.val + k + 1 < m) (hz2 : z.2.val + k + 1 < m)
    (hz_miss : firstTypeClause (gridDigraph n) z ∉ S)
    {W' : Finset (Fin n × Fin n)} (hW'sub : W' ⊆ D.special)
    (hW'in : ∀ w ∈ W', firstTypeClause (gridDigraph n) w ∈ S)
    (B : OBDD (Fin n × Fin n)) (hBord : B.order = π)
    (hBeval : ∀ x : Fin n × Fin n → Bool, B.eval x = true ↔ ∀ c ∈ S, c.eval x = true) :
    2 ^ W'.card ≤ B.size := by
  classical
  have hn : 1 ≤ n := by omega
  -- Basic geometric separation properties of `W'` and its balls
  have hw_bounds : ∀ w ∈ W',
      z.1.val + 2 ≤ w.1.val ∧ w.1.val + 2 ≤ n ∧ z.2.val + 2 ≤ w.2.val ∧ w.2.val + 2 ≤ n := by
    intro w hw
    have hm := D.mem_subgrid w (hW'sub hw)
    omega
  have hpartner_ball : ∀ w ∈ W', D.partner w ∈ gridBall w := by
    intro w hw
    rw [mem_gridBall_iff]; unfold linfDist
    rcases D.partner_adj w (hW'sub hw) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2]; exact max_le (by omega) (by omega)
    · rw [h1]; exact max_le (by omega) (by omega)
  have hballs_disj : ∀ w₁ ∈ W', ∀ w₂ ∈ W', w₁ ≠ w₂ →
      ∀ u ∈ gridBall w₁, u ∉ gridBall w₂ := by
    intro w₁ hw₁ w₂ hw₂ hne u hu₁ hu₂
    have hsep := D.dist_ge_seven w₁ (hW'sub hw₁) w₂ (hW'sub hw₂) hne
    have hd1 := mem_gridBall_iff.mp hu₁
    have hd2 := mem_gridBall_iff.mp hu₂
    unfold linfDist at hsep hd1 hd2
    have h1x : Int.natAbs ((u.1.val : ℤ) - w₁.1.val) ≤ 1 := le_trans (le_max_left _ _) hd1
    have h1y : Int.natAbs ((u.2.val : ℤ) - w₁.2.val) ≤ 1 := le_trans (le_max_right _ _) hd1
    have h2x : Int.natAbs ((u.1.val : ℤ) - w₂.1.val) ≤ 1 := le_trans (le_max_left _ _) hd2
    have h2y : Int.natAbs ((u.2.val : ℤ) - w₂.2.val) ≤ 1 := le_trans (le_max_right _ _) hd2
    have hle2 : max (Int.natAbs ((w₁.1.val : ℤ) - w₂.1.val))
        (Int.natAbs ((w₁.2.val : ℤ) - w₂.2.val)) ≤ 2 := max_le (by omega) (by omega)
    omega
  have hw_in_ball : ∀ w : Fin n × Fin n, w ∈ gridBall w := fun w => by
    rw [mem_gridBall_iff]; simp [linfDist]
  have hpartner_ne_w : ∀ w ∈ W', D.partner w ≠ w := fun w hw heq => by
    have hlt := gridDigraph_adj_sum_lt (D.partner_adj w (hW'sub hw))
    rw [heq] at hlt; omega
  have hother_props : ∀ w ∈ W',
      (gridDigraph n).Adj (otherPred w (D.partner w)) w ∧
      otherPred w (D.partner w) ≠ D.partner w ∧
      otherPred w (D.partner w) ∈ gridBall w ∧
      ∀ p, (gridDigraph n).Adj p w ↔ p = D.partner w ∨ p = otherPred w (D.partner w) := by
    intro w hw
    have hb := hw_bounds w hw
    exact otherPred_props (by omega) (by omega) (D.partner_adj w (hW'sub hw))
  have hother_ne_w : ∀ w ∈ W', otherPred w (D.partner w) ≠ w := fun w hw heq => by
    have hlt := gridDigraph_adj_sum_lt (hother_props w hw).1
    rw [heq] at hlt; omega
  -- Master assignment parameterized by values `fU, fW : W' → Bool` on `U'` and `W'`
  let assign (fU fW : W' → Bool) (v : Fin n × Fin n) : Bool :=
    if v.1.val < z.1.val ∨ v.2.val < z.2.val then true
    else if hw : v ∈ W' then fW ⟨v, hw⟩
    else if hu : ∃ w ∈ W', D.partner w = v then fU ⟨hu.choose, hu.choose_spec.1⟩
    else if ∃ w ∈ W', otherPred w (D.partner w) = v then true
    else false
  -- Helper lemmas for `assign fU fW`
  have hassign_w : ∀ fU fW (w : Fin n × Fin n) (hw : w ∈ W'),
      assign fU fW w = fW ⟨w, hw⟩ := by
    intro fU fW w hw
    have hb := hw_bounds w hw
    have hnot : ¬ (w.1.val < z.1.val ∨ w.2.val < z.2.val) := by omega
    simp only [assign, hnot, hw, ↓reduceIte, ↓reduceDIte]
  have hassign_u : ∀ fU fW (w : Fin n × Fin n) (hw : w ∈ W'),
      assign fU fW (D.partner w) = fU ⟨w, hw⟩ := by
    intro fU fW w hw
    have hb := hw_bounds w hw
    have hpb := hpartner_ball w hw
    have hpd := mem_gridBall_iff.mp hpb
    have hpx : Int.natAbs (((D.partner w).1.val : ℤ) - w.1.val) ≤ 1 :=
      le_trans (le_max_left _ _) hpd
    have hpy : Int.natAbs (((D.partner w).2.val : ℤ) - w.2.val) ≤ 1 :=
      le_trans (le_max_right _ _) hpd
    have hnot1 : ¬ ((D.partner w).1.val < z.1.val ∨ (D.partner w).2.val < z.2.val) := by omega
    have hnotW : D.partner w ∉ W' := fun hmem => by
      by_cases heq : D.partner w = w
      · exact hpartner_ne_w w hw heq
      · exact hballs_disj w hw (D.partner w) hmem (Ne.symm heq) (D.partner w) hpb (hw_in_ball _)
    have hex : ∃ w' ∈ W', D.partner w' = D.partner w := ⟨w, hw, rfl⟩
    simp only [assign, hnot1, hnotW, hex, ↓reduceIte, ↓reduceDIte]
    have huniq : hex.choose = w := by
      by_contra hne
      have hball_c : D.partner w ∈ gridBall hex.choose :=
        Eq.subst (motive := fun x => x ∈ gridBall hex.choose) hex.choose_spec.2
          (hpartner_ball hex.choose hex.choose_spec.1)
      exact hballs_disj hex.choose hex.choose_spec.1 w hw hne (D.partner w) hball_c hpb
    congr 1
    exact Subtype.ext huniq
  have hassign_r : ∀ fU fW (w : Fin n × Fin n) (hw : w ∈ W'),
      assign fU fW (otherPred w (D.partner w)) = true := by
    intro fU fW w hw
    let r := otherPred w (D.partner w)
    have hr := hother_props w hw
    have hb := hw_bounds w hw
    have hrd := mem_gridBall_iff.mp hr.2.2.1
    have hrx : Int.natAbs ((r.1.val : ℤ) - w.1.val) ≤ 1 := le_trans (le_max_left _ _) hrd
    have hry : Int.natAbs ((r.2.val : ℤ) - w.2.val) ≤ 1 := le_trans (le_max_right _ _) hrd
    have hnot1 : ¬ (r.1.val < z.1.val ∨ r.2.val < z.2.val) := by omega
    have hnotW : r ∉ W' := fun hmem => by
      by_cases heq : r = w
      · exact hother_ne_w w hw heq
      · exact hballs_disj w hw r hmem (Ne.symm heq) r hr.2.2.1 (hw_in_ball _)
    have hnotU : ¬ ∃ w' ∈ W', D.partner w' = r := by
      rintro ⟨w', hw', heq⟩
      by_cases hww : w' = w
      · subst hww; exact hr.2.1 heq.symm
      · exact hballs_disj w' hw' w hw hww r (heq ▸ hpartner_ball w' hw') hr.2.2.1
    have hexR : ∃ w' ∈ W', otherPred w' (D.partner w') = r := ⟨w, hw, rfl⟩
    dsimp only [r] at hnot1 hnotW hnotU hexR
    simp only [assign, hnot1, hnotW, hnotU, hexR, ↓reduceIte, ↓reduceDIte]
  have hassign_L : ∀ fU fW {v : Fin n × Fin n}, v ∈ regionL z W' → assign fU fW v = false := by
    intro fU fW v hvL
    have hv := (Finset.mem_filter.mp hvL).2
    have hnot1 : ¬ (v.1.val < z.1.val ∨ v.2.val < z.2.val) := by omega
    have hnotW : v ∉ W' := fun h => hv.2.2 v h (hw_in_ball v)
    have hnotU : ¬ ∃ w ∈ W', D.partner w = v := fun ⟨w, hw, heq⟩ =>
      hv.2.2 w hw (heq ▸ hpartner_ball w hw)
    have hnotR : ¬ ∃ w ∈ W', otherPred w (D.partner w) = v := fun ⟨w, hw, heq⟩ =>
      hv.2.2 w hw (heq ▸ (hother_props w hw).2.2.1)
    simp only [assign, hnot1, hnotW, hnotU, hnotR, ↓reduceIte, ↓reduceDIte]
  have hassign_ball_zero : ∀ fU fW {w v : Fin n × Fin n}, w ∈ W' → v ∈ gridBall w →
      v ≠ w → v ≠ D.partner w → v ≠ otherPred w (D.partner w) → assign fU fW v = false := by
    intro fU fW w v hw hvball hvw hvu hvr
    have hb := hw_bounds w hw
    have hvd := mem_gridBall_iff.mp hvball
    have hvx : Int.natAbs ((v.1.val : ℤ) - w.1.val) ≤ 1 := le_trans (le_max_left _ _) hvd
    have hvy : Int.natAbs ((v.2.val : ℤ) - w.2.val) ≤ 1 := le_trans (le_max_right _ _) hvd
    have hnot1 : ¬ (v.1.val < z.1.val ∨ v.2.val < z.2.val) := by omega
    have hnotW : v ∉ W' := fun h => hballs_disj w hw v h (Ne.symm hvw) v hvball (hw_in_ball v)
    have hnotU : ¬ ∃ w' ∈ W', D.partner w' = v := by
      rintro ⟨w', hw', heq⟩
      by_cases hww : w' = w
      · subst hww; exact hvu heq.symm
      · exact hballs_disj w' hw' w hw hww v (heq ▸ hpartner_ball w' hw') hvball
    have hnotR : ¬ ∃ w' ∈ W', otherPred w' (D.partner w') = v := by
      rintro ⟨w', hw', heq⟩
      by_cases hww : w' = w
      · subst hww; exact hvr heq.symm
      · exact hballs_disj w' hw' w hw hww v (heq ▸ (hother_props w' hw').2.2.1) hvball
    simp only [assign, hnot1, hnotW, hnotU, hnotR, ↓reduceIte, ↓reduceDIte]
  -- Core semantic characterization: `assign fU fW` satisfies `S` iff `fU w = true → fW w = true`
  have hassign_eval : ∀ fU fW : W' → Bool,
      (∀ c ∈ S, c.eval (assign fU fW) = true) ↔
        ∀ w : W', fU w = true → fW w = true := by
    intro fU fW
    constructor
    · intro hall ⟨w, hw⟩ hfu
      have hcl := hall (firstTypeClause (gridDigraph n) w) (hW'in w hw)
      rw [eval_firstTypeClause_eq_true_iff] at hcl
      rw [← hassign_w fU fW w hw]
      refine hcl fun p hpw => ?_
      rcases ((hother_props w hw).2.2.2 p).mp hpw with rfl | rfl
      · rw [hassign_u fU fW w hw]; exact hfu
      · exact hassign_r fU fW w hw
    · intro himp c hcS
      rcases mem_pebblingCNF_iff.mp (hSsub c hcS) with ⟨v, rfl⟩ | ⟨s, hs, rfl⟩
      · -- First-type clause for `v`
        rw [eval_firstTypeClause_eq_true_iff]
        intro hpreds
        by_cases htl : v.1.val < z.1.val ∨ v.2.val < z.2.val
        · simp only [assign, htl, ↓reduceIte]
        · by_cases hvL : v ∈ regionL z W'
          · exfalso
            have hvz : v ≠ z := fun heq => hz_miss (heq ▸ hcS)
            obtain ⟨p, hpL, hpv⟩ := exists_pred_in_regionL D hW'sub hz1 hz2 hvL hvz
            have hpt := hpreds p hpv
            rw [hassign_L fU fW hpL] at hpt
            cases hpt
          · -- `v` lies in `gridBall w` for some `w ∈ W'`
            have hexw : ∃ w ∈ W', v ∈ gridBall w := by
              simp only [regionL, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
                Classical.not_forall, not_not] at hvL
              obtain ⟨w, hw, hball⟩ := hvL (by omega) (by omega)
              exact ⟨w, hw, hball⟩
            obtain ⟨w, hw, hvball⟩ := hexw
            by_cases hvw : v = w
            · subst hvw
              rw [hassign_w fU fW v hw]
              refine himp ⟨v, hw⟩ ?_
              rw [← hassign_u fU fW v hw]
              exact hpreds (D.partner v) (D.partner_adj v (hW'sub hw))
            · by_cases hvr : v = otherPred w (D.partner w)
              · rw [hvr]; exact hassign_r fU fW w hw
              · -- Every other vertex in `gridBall w` has an immediate predecessor assigned `false`
                exfalso
                have hb := hw_bounds w hw
                have hvd := mem_gridBall_iff.mp hvball
                have hvx : Int.natAbs ((v.1.val : ℤ) - w.1.val) ≤ 1 :=
                  le_trans (le_max_left _ _) hvd
                have hvy : Int.natAbs ((v.2.val : ℤ) - w.2.val) ≤ 1 :=
                  le_trans (le_max_right _ _) hvd
                -- Check if `v` is on the top edge (`v.1 = w.1 - 1`) or left edge (`v.2 = w.2 - 1`)
                have hnot_other_ball : ∀ p : Fin n × Fin n, linfDist p w = 2 →
                    z.1.val ≤ p.1.val → z.2.val ≤ p.2.val → p ∈ regionL z W' := by
                  intro p hdp hp1 hp2
                  refine Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, hp1, hp2, fun w' hw' hpball => ?_⟩
                  by_cases hww' : w' = w
                  · subst hww'
                    have := mem_gridBall_iff.mp hpball; omega
                  · have hsep := D.dist_ge_seven w (hW'sub hw) w' (hW'sub hw') (Ne.symm hww')
                    have hpbd := mem_gridBall_iff.mp hpball
                    unfold linfDist at hdp hpbd hsep
                    have h1x : Int.natAbs ((p.1.val : ℤ) - w.1.val) ≤ 2 :=
                      le_trans (le_max_left _ _) (le_of_eq hdp)
                    have h1y : Int.natAbs ((p.2.val : ℤ) - w.2.val) ≤ 2 :=
                      le_trans (le_max_right _ _) (le_of_eq hdp)
                    have h2x : Int.natAbs ((p.1.val : ℤ) - w'.1.val) ≤ 1 :=
                      le_trans (le_max_left _ _) hpbd
                    have h2y : Int.natAbs ((p.2.val : ℤ) - w'.2.val) ≤ 1 :=
                      le_trans (le_max_right _ _) hpbd
                    have hle3 : max (Int.natAbs ((w.1.val : ℤ) - w'.1.val))
                        (Int.natAbs ((w.2.val : ℤ) - w'.2.val)) ≤ 3 :=
                      max_le (by omega) (by omega)
                    omega
                by_cases htop : v.1.val + 1 = w.1.val
                · let p : Fin n × Fin n := (⟨v.1.val - 1, by have := v.1.isLt; omega⟩, v.2)
                  have hpL : p ∈ regionL z W' := hnot_other_ball p (by
                    unfold linfDist; dsimp [p]
                    have h1 : Int.natAbs (((v.1.val - 1 : ℕ) : ℤ) - w.1.val) = 2 := by omega
                    rw [h1]; omega) (by dsimp [p]; omega) (by dsimp [p]; omega)
                  have hpt := hpreds p (Or.inl ⟨by dsimp [p]; omega, rfl⟩)
                  rw [hassign_L fU fW hpL] at hpt; cases hpt
                · by_cases hleft : v.2.val + 1 = w.2.val
                  · let p : Fin n × Fin n := (v.1, ⟨v.2.val - 1, by have := v.2.isLt; omega⟩)
                    have hpL : p ∈ regionL z W' := hnot_other_ball p (by
                      unfold linfDist; dsimp [p]
                      have h2 : Int.natAbs (((v.2.val - 1 : ℕ) : ℤ) - w.2.val) = 2 := by omega
                      rw [h2]; omega) (by dsimp [p]; omega) (by dsimp [p]; omega)
                    have hpt := hpreds p (Or.inr ⟨rfl, by dsimp [p]; omega⟩)
                    rw [hassign_L fU fW hpL] at hpt; cases hpt
                  · -- Remaining 3 cells in `gridBall w`: `(a, b+1)`, `(a+1, b)`, `(a+1, b+1)`
                    -- All have a predecessor `p ∈ gridBall w \ {w, partner w, otherPred w}`!
                    have hge1 : w.1.val ≤ v.1.val := by omega
                    have hge2 : w.2.val ≤ v.2.val := by omega
                    have hpre_zero : ∀ p : Fin n × Fin n, p ∈ gridBall w →
                        (w.1.val < p.1.val ∨ w.2.val < p.2.val) →
                        (gridDigraph n).Adj p v → False := by
                      intro p hpball hpgt hpv
                      have hpw : p ≠ w := fun heq => by rw [heq] at hpgt; omega
                      have hpu : p ≠ D.partner w := fun heq => by
                        have hlt := D.partner_adj w (hW'sub hw)
                        rw [← heq] at hlt
                        rcases hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
                      have hpr : p ≠ otherPred w (D.partner w) := fun heq => by
                        have hlt := (hother_props w hw).1
                        rw [← heq] at hlt
                        rcases hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
                      have hpt := hpreds p hpv
                      rw [hassign_ball_zero fU fW hw hpball hpw hpu hpr] at hpt
                      cases hpt
                    by_cases hv1eq : v.1.val = w.1.val
                    · -- `v = (a, b + 1)`: predecessor `(a - 1, b + 1)`
                      have hv2eq : v.2.val = w.2.val + 1 := by
                        have hne : v.2.val ≠ w.2.val := fun h =>
                          hvw (Prod.ext (Fin.ext hv1eq) (Fin.ext h))
                        omega
                      let p : Fin n × Fin n := (⟨w.1.val - 1, by omega⟩, v.2)
                      exact hpre_zero p
                        (by rw [mem_gridBall_iff]; unfold linfDist; dsimp [p]
                            exact max_le (by omega) (by omega))
                        (Or.inr (by dsimp [p]; omega))
                        (Or.inl ⟨by dsimp [p]; omega, rfl⟩)
                    · by_cases hv2eq : v.2.val = w.2.val
                      · -- `v = (a + 1, b)`: predecessor `(a + 1, b - 1)`
                        have hv1eq' : v.1.val = w.1.val + 1 := by omega
                        let p : Fin n × Fin n := (v.1, ⟨w.2.val - 1, by omega⟩)
                        exact hpre_zero p
                          (by rw [mem_gridBall_iff]; unfold linfDist; dsimp [p]
                              exact max_le (by omega) (by omega))
                          (Or.inl (by dsimp [p]; omega))
                          (Or.inr ⟨rfl, by dsimp [p]; omega⟩)
                      · -- `v = (a + 1, b + 1)`: predecessor `(a, b + 1)`
                        have hv1eq' : v.1.val = w.1.val + 1 := by omega
                        have hv2eq' : v.2.val = w.2.val + 1 := by omega
                        let p : Fin n × Fin n := (w.1, v.2)
                        exact hpre_zero p
                          (by rw [mem_gridBall_iff]; unfold linfDist; dsimp [p]
                              exact max_le (by omega) (by omega))
                          (Or.inr (by dsimp [p]; omega))
                          (Or.inl ⟨by dsimp [p]; omega, rfl⟩)
      · -- Second-type clause for sink `s = (n - 1, n - 1)`
        have hseq : s = (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) :=
          (gridDigraph_sink_iff hn s).mp hs
        rw [hseq, eval_secondTypeClause_eq_true_iff]
        let sk : Fin n × Fin n := (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩)
        have hnot1 : ¬ (sk.1.val < z.1.val ∨ sk.2.val < z.2.val) := by
          dsimp [sk]; omega
        have hnotW : sk ∉ W' := fun h => by
          have hb := hw_bounds sk h; dsimp [sk] at hb; omega
        have hnotU : ¬ ∃ w ∈ W', D.partner w = sk := by
          rintro ⟨w, hw, heq⟩
          have hb := hw_bounds w hw
          have hadj := D.partner_adj w (hW'sub hw)
          rw [heq] at hadj
          rcases hadj with ⟨h1, _⟩ | ⟨_, h2⟩
          · dsimp [sk] at h1; omega
          · dsimp [sk] at h2; omega
        have hnotR : ¬ ∃ w ∈ W', otherPred w (D.partner w) = sk := by
          rintro ⟨w, hw, heq⟩
          have hb := hw_bounds w hw
          have hadj := (hother_props w hw).1
          rw [heq] at hadj
          rcases hadj with ⟨h1, _⟩ | ⟨_, h2⟩
          · dsimp [sk] at h1; omega
          · dsimp [sk] at h2; omega
        dsimp only [sk] at hnot1 hnotW hnotU hnotR
        simp only [assign, hnot1, hnotW, hnotU, hnotR, ↓reduceIte, ↓reduceDIte]
  -- Apply the OBDD fooling-set lower bound (`OBDD.card_le_size_of_fooling`) on `W' → Bool`
  have hcard_fn : Fintype.card (W' → Bool) = 2 ^ W'.card := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [← hcard_fn]
  have hdown : ∀ a ∈ D.prefixCut, ∀ b, b ∉ D.prefixCut → B.order.lt a b := by
    rw [hBord]; exact D.prefixCut_downward
  -- Notice `assign` agrees on all vertices outside `W' ∪ partner '' W'` regardless of `fU, fW`
  have hassign_mix_fwd : D.dirFwd = true → ∀ fU fW v,
      (@ite _ (v ∈ D.prefixCut) (Classical.propDecidable _)
        (assign fU (fun _ => false) v) (assign (fun _ => false) fW v)) = assign fU fW v := by
    intro hdir fU fW v
    by_cases hv : v.1.val < z.1.val ∨ v.2.val < z.2.val
    · simp only [assign, hv, ↓reduceIte, ite_self]
    · by_cases hw : v ∈ W'
      · have hcr := D.crosses_cut v (hW'sub hw)
        simp only [hdir, ↓reduceIte] at hcr
        simp only [hcr.2, ↓reduceIte]
        rw [hassign_w (fun _ => false) fW v hw, hassign_w fU fW v hw]
      · by_cases hu : ∃ w ∈ W', D.partner w = v
        · obtain ⟨w, hw', rfl⟩ := hu
          have hcr := D.crosses_cut w (hW'sub hw')
          simp only [hdir, ↓reduceIte] at hcr
          simp only [hcr.1, ↓reduceIte]
          rw [hassign_u fU (fun _ => false) w hw', hassign_u fU fW w hw']
        · simp only [assign, hv, hw, hu, ↓reduceIte, ↓reduceDIte, ite_self]
  have hassign_mix_bwd : D.dirFwd = false → ∀ fU fW v,
      (@ite _ (v ∈ D.prefixCut) (Classical.propDecidable _)
        (assign (fun _ => false) fW v) (assign fU (fun _ => false) v)) = assign fU fW v := by
    intro hdir fU fW v
    by_cases hv : v.1.val < z.1.val ∨ v.2.val < z.2.val
    · simp only [assign, hv, ↓reduceIte, ite_self]
    · by_cases hw : v ∈ W'
      · have hcr := D.crosses_cut v (hW'sub hw)
        simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hcr
        simp only [hcr.1, ↓reduceIte]
        rw [hassign_w (fun _ => false) fW v hw, hassign_w fU fW v hw]
      · by_cases hu : ∃ w ∈ W', D.partner w = v
        · obtain ⟨w, hw', rfl⟩ := hu
          have hcr := D.crosses_cut w (hW'sub hw')
          simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hcr
          simp only [hcr.2, ↓reduceIte]
          rw [hassign_u fU (fun _ => false) w hw', hassign_u fU fW w hw']
        · simp only [assign, hv, hw, hu, ↓reduceIte, ↓reduceDIte, ite_self]
  cases hdir : D.dirFwd with
  | true =>
    -- Case 1: `U'` in `prefixCut`, `W'` in `prefixCutᶜ`
    refine B.card_le_size_of_fooling D.prefixCut hdown (fun f => assign f (fun _ => false)) ?_
    intro f g hne
    have hex : ∃ w : W', f w ≠ g w := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨w₀, hw₀⟩ := hex
    cases hfw : f w₀ <;> cases hgw : g w₀
    · exact absurd (hfw.trans hgw.symm) hw₀
    · refine ⟨assign (fun _ => false) f, ?_⟩
      have h1 : (fun v => @ite _ (v ∈ D.prefixCut) (Classical.propDecidable _)
          (assign f (fun _ => false) v) (assign (fun _ => false) f v)) = assign f f :=
        funext (hassign_mix_fwd hdir f f)
      have h2 : (fun v => @ite _ (v ∈ D.prefixCut) (Classical.propDecidable _)
          (assign g (fun _ => false) v) (assign (fun _ => false) f v)) = assign g f :=
        funext (hassign_mix_fwd hdir g f)
      rw [h1, h2]
      have ht : B.eval (assign f f) = true := (hBeval _).mpr ((hassign_eval f f).mpr fun _ h => h)
      have hf : B.eval (assign g f) = false := Bool.eq_false_iff.mpr fun h => by
        rw [hBeval, hassign_eval] at h
        have := h w₀ hgw
        rw [hfw] at this; cases this
      rw [ht, hf]; decide
    · refine ⟨assign (fun _ => false) g, ?_⟩
      have h1 : (fun v => @ite _ (v ∈ D.prefixCut) (Classical.propDecidable _)
          (assign f (fun _ => false) v) (assign (fun _ => false) g v)) = assign f g :=
        funext (hassign_mix_fwd hdir f g)
      have h2 : (fun v => @ite _ (v ∈ D.prefixCut) (Classical.propDecidable _)
          (assign g (fun _ => false) v) (assign (fun _ => false) g v)) = assign g g :=
        funext (hassign_mix_fwd hdir g g)
      rw [h1, h2]
      have ht : B.eval (assign g g) = true := (hBeval _).mpr ((hassign_eval g g).mpr fun _ h => h)
      have hf : B.eval (assign f g) = false := Bool.eq_false_iff.mpr fun h => by
        rw [hBeval, hassign_eval] at h
        have := h w₀ hfw
        rw [hgw] at this; cases this
      rw [hf, ht]; decide
    · exact absurd (hfw.trans hgw.symm) hw₀
  | false =>
    -- Case 2: `W'` in `prefixCut`, `U'` in `prefixCutᶜ`
    refine B.card_le_size_of_fooling D.prefixCut hdown (fun f => assign (fun _ => false) f) ?_
    intro f g hne
    have hex : ∃ w : W', f w ≠ g w := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨w₀, hw₀⟩ := hex
    cases hfw : f w₀ <;> cases hgw : g w₀
    · exact absurd (hfw.trans hgw.symm) hw₀
    · refine ⟨assign g (fun _ => false), ?_⟩
      have h1 : (fun v => @ite _ (v ∈ D.prefixCut) (Classical.propDecidable _)
          (assign (fun _ => false) f v) (assign g (fun _ => false) v)) = assign g f :=
        funext (hassign_mix_bwd hdir g f)
      have h2 : (fun v => @ite _ (v ∈ D.prefixCut) (Classical.propDecidable _)
          (assign (fun _ => false) g v) (assign g (fun _ => false) v)) = assign g g :=
        funext (hassign_mix_bwd hdir g g)
      rw [h1, h2]
      have ht : B.eval (assign g g) = true := (hBeval _).mpr ((hassign_eval g g).mpr fun _ h => h)
      have hf : B.eval (assign g f) = false := Bool.eq_false_iff.mpr fun h => by
        rw [hBeval, hassign_eval] at h
        have := h w₀ hgw
        rw [hfw] at this; cases this
      rw [hf, ht]; decide
    · refine ⟨assign f (fun _ => false), ?_⟩
      have h1 : (fun v => @ite _ (v ∈ D.prefixCut) (Classical.propDecidable _)
          (assign (fun _ => false) f v) (assign f (fun _ => false) v)) = assign f f :=
        funext (hassign_mix_bwd hdir f f)
      have h2 : (fun v => @ite _ (v ∈ D.prefixCut) (Classical.propDecidable _)
          (assign (fun _ => false) g v) (assign f (fun _ => false) v)) = assign f g :=
        funext (hassign_mix_bwd hdir f g)
      rw [h1, h2]
      have ht : B.eval (assign f f) = true := (hBeval _).mpr ((hassign_eval f f).mpr fun _ h => h)
      have hf : B.eval (assign f g) = false := Bool.eq_false_iff.mpr fun h => by
        rw [hBeval, hassign_eval] at h
        have := h w₀ hfw
        rw [hgw] at this; cases this
      rw [ht, hf]; decide
    · exact absurd (hfw.trans hgw.symm) hw₀

end Papers.lipics_mfcs_2023_72

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsvi Kopelowitz, Ariel Korin, Liam Roditty,
   "On the Space Usage of Approximate Distance Oracles with Sub-2 Stretch", arXiv:2310.12239,
   https://arxiv.org/abs/2310.12239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12239.HittingSet
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1: The New Approximate Distance Oracle, Claim 4.1, and Claim 4.2

This module formalizes the parameterized approximate distance oracle of Section 4.1 of Tsvi
Kopelowitz, Ariel Korin, and Liam Roditty, *On the Space Usage of Approximate Distance Oracles
with Sub-2 Stretch* (`arXiv:2310.12239`), together with Claim 4.1 (space complexity), Claim 4.2
(stretch analysis), and a concrete counterexample on `C_{20}` witnessing the necessity of the
`max {d(u, v), ...}` wrapper in the literal inequality printed at `main.tex:559`.

## Main definitions

- `Papers.arxiv_2310_12239.newADOS₁`, `newADOS₂`, `newADOSBig` (with unfolding equations
  `newADOS₁_eq`, `newADOS₂_eq`, `newADOSBig_eq`): size thresholds for bunches, partial radius,
  and truncated BFS prefixes (`main.tex:536-547`).
- `Papers.arxiv_2310_12239.newADOStoredPairs`, `newADOQuery`: stored pairs and query algorithm
  (`main.tex:538-545`).
- `Papers.arxiv_2310_12239.cycleGraph20`: the 20-cycle `C_{20}`.

## Main results

- `Papers.arxiv_2310_12239.card_newADOStoredPairs_le`: **Claim 4.1** (`clm:new ADO, space`,
  `main.tex:549-555`).
- `Papers.arxiv_2310_12239.newADOQuery_stretch`, `newADOQuery_le_of_not_exact`:
  **Claim 4.2** (`clm:stretch analysis`, `main.tex:558-597`).
- `Papers.arxiv_2310_12239.claim_stretch_analysis_literal_counterexample`: concrete counterexample
  to the un-maxed inequality printed at `main.tex:559`.
-/

public section

namespace Papers.arxiv_2310_12239

open SimpleGraph Finset

/-! ### Threshold parameters -/

/-- Bunch/cluster size threshold `s₁ = ⌊4 n^{1/3 - α}⌋₊` (`main.tex:536`). -/
noncomputable def newADOS₁ (n : ℕ) (α : ℝ) : ℕ :=
  ⌊4 * (n : ℝ) ^ (1 / 3 - α)⌋₊

theorem newADOS₁_eq (n : ℕ) (α : ℝ) : newADOS₁ n α = ⌊4 * (n : ℝ) ^ (1 / 3 - α)⌋₊ := by rfl

/-- Partial-radius argument `s₂ = ⌊cHat n^{3α}⌋₊` (`main.tex:547`). -/
noncomputable def newADOS₂ (n : ℕ) (α cHat : ℝ) : ℕ :=
  ⌊cHat * (n : ℝ) ^ (3 * α)⌋₊

theorem newADOS₂_eq (n : ℕ) (α cHat : ℝ) :
    newADOS₂ n α cHat = ⌊cHat * (n : ℝ) ^ (3 * α)⌋₊ := by rfl

/-- Truncated-BFS scan size `s_big = ⌊8 cHat n^{1/3 + 2α}⌋₊` (`main.tex:538`). -/
noncomputable def newADOSBig (n : ℕ) (α cHat : ℝ) : ℕ :=
  ⌊8 * cHat * (n : ℝ) ^ (1 / 3 + 2 * α)⌋₊

theorem newADOSBig_eq (n : ℕ) (α cHat : ℝ) :
    newADOSBig n α cHat = ⌊8 * cHat * (n : ℝ) ^ (1 / 3 + 2 * α)⌋₊ := by rfl

/-- Arithmetic comparison `s₁ * (s₂ + 1) ≤ s_big` for all `n ≥ 1`, `0 ≤ α`, `cHat ≥ 1`. -/
theorem newADOS₁_mul_succ_le_newADOSBig {n : ℕ} (hn : 1 ≤ n) {α cHat : ℝ}
    (hα0 : 0 ≤ α) (hc : 1 ≤ cHat) :
    newADOS₁ n α * (newADOS₂ n α cHat + 1) ≤ newADOSBig n α cHat := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (3 * α) := Real.one_le_rpow hn1 (by linarith)
  have hs2_ge1 : (1 : ℝ) ≤ cHat * (n : ℝ) ^ (3 * α) := by nlinarith
  have hs2_nat : 1 ≤ newADOS₂ n α cHat := Nat.le_floor (by exact_mod_cast hs2_ge1)
  have hs1_le : (newADOS₁ n α : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 3 - α) :=
    Nat.floor_le (by positivity)
  have hs2_le : (newADOS₂ n α cHat : ℝ) ≤ cHat * (n : ℝ) ^ (3 * α) :=
    Nat.floor_le (by positivity)
  have hs2_succ : ((newADOS₂ n α cHat + 1 : ℕ) : ℝ) ≤ 2 * (cHat * (n : ℝ) ^ (3 * α)) := by
    have h1r : (1 : ℝ) ≤ (newADOS₂ n α cHat : ℝ) := by exact_mod_cast hs2_nat
    push_cast
    linarith
  have hpow : (n : ℝ) ^ (1 / 3 - α) * (n : ℝ) ^ (3 * α) = (n : ℝ) ^ (1 / 3 + 2 * α) := by
    rw [← Real.rpow_add hn_pos]
    ring_nf
  have hprod : ((newADOS₁ n α * (newADOS₂ n α cHat + 1) : ℕ) : ℝ) ≤
      8 * cHat * (n : ℝ) ^ (1 / 3 + 2 * α) := by
    push_cast
    calc (newADOS₁ n α : ℝ) * ((newADOS₂ n α cHat : ℝ) + 1)
        ≤ (4 * (n : ℝ) ^ (1 / 3 - α)) * (2 * (cHat * (n : ℝ) ^ (3 * α))) :=
          mul_le_mul hs1_le (by simpa using hs2_succ) (by positivity) (by positivity)
      _ = 8 * cHat * ((n : ℝ) ^ (1 / 3 - α) * (n : ℝ) ^ (3 * α)) := by ring
      _ = 8 * cHat * (n : ℝ) ^ (1 / 3 + 2 * α) := by rw [hpow]
  exact Nat.le_floor hprod

section ConnectedADO

variable {V : Type*} [Fintype V]

/-- Pairs `(v, u)` whose exact distance is stored by the Section 4.1 ADO (`main.tex:538`):
all pairs with `u ∈ A` or `u ∈ C_A(N_G(v, sBig))`. -/
noncomputable def newADOStoredPairs (G : SimpleGraph V) (ord : LinearOrder V) (A : Finset V)
    (sBig : ℕ) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun p =>
    p.2 ∈ A ∨ p.2 ∈ clusterUnion G A (bfsPrefix G ord p.1 sBig)

/-- Query evaluation of the Section 4.1 ADO (`main.tex:540-545`) on a connected graph `G`. -/
noncomputable def newADOQuery (G : SimpleGraph V) (ord : LinearOrder V) (A : Finset V)
    (hA : A.Nonempty) (sBig : ℕ) (u v : V) : ℕ := by
  classical
  exact if u = v then 0
    else if u ∈ A ∨ v ∈ A ∨
        u ∈ clusterUnion G A (bfsPrefix G ord v sBig) ∨
        v ∈ clusterUnion G A (bfsPrefix G ord u sBig) then
      G.dist u v
    else
      min (G.dist u (pivot G A hA u) + G.dist (pivot G A hA u) v)
          (G.dist u (pivot G A hA v) + G.dist (pivot G A hA v) v)

@[simp]
theorem newADOQuery_self (G : SimpleGraph V) (ord : LinearOrder V) (A : Finset V)
    (hA : A.Nonempty) (sBig : ℕ) (u : V) :
    newADOQuery G ord A hA sBig u u = 0 := by
  classical
  unfold newADOQuery
  simp

theorem newADOQuery_eq_dist_of_mem (G : SimpleGraph V) (ord : LinearOrder V) (A : Finset V)
    (hA : A.Nonempty) (sBig : ℕ) {u v : V}
    (h : u ∈ A ∨ v ∈ A ∨
      u ∈ clusterUnion G A (bfsPrefix G ord v sBig) ∨
      v ∈ clusterUnion G A (bfsPrefix G ord u sBig)) :
    newADOQuery G ord A hA sBig u v = G.dist u v := by
  classical
  unfold newADOQuery
  by_cases huv : u = v
  · subst huv; simp
  · rw [ite_eq_right huv, ite_eq_left h]

theorem newADOQuery_eq_min_of_not_mem (G : SimpleGraph V) (ord : LinearOrder V) (A : Finset V)
    (hA : A.Nonempty) (sBig : ℕ) {u v : V} (huv : u ≠ v)
    (h : ¬ (u ∈ A ∨ v ∈ A ∨
      u ∈ clusterUnion G A (bfsPrefix G ord v sBig) ∨
      v ∈ clusterUnion G A (bfsPrefix G ord u sBig))) :
    newADOQuery G ord A hA sBig u v =
      min (G.dist u (pivot G A hA u) + G.dist (pivot G A hA u) v)
          (G.dist u (pivot G A hA v) + G.dist (pivot G A hA v) v) := by
  classical
  unfold newADOQuery
  rw [ite_eq_right huv, ite_eq_right h]

/-- **Claim 4.1** (`clm:new ADO, space`, `main.tex:549-555`): storing `V × A` and
`{(v, u) | u ∈ C_A(N_G(v, s_big))}` uses at most `35 * cHat * n^{5/3 + α} * (log₂ n + 1)`
entries. -/
theorem card_newADOStoredPairs_le [Nonempty V] {G : SimpleGraph V} (ord : LinearOrder V)
    {α cHat : ℝ} (_hα0 : 0 ≤ α) (_hα1 : α < 1 / 3) (hc : 1 ≤ cHat) {A : Finset V}
    (hA_card : A.card ≤ 3 * ⌊(Fintype.card V : ℝ) ^ (2 / 3 + α)⌋₊ *
      (Nat.log 2 (Fintype.card V) + 1))
    (hC_card : ∀ w : V, ((cluster G A w).card : ℝ) ≤
      4 * (Fintype.card V : ℝ) ^ (1 / 3 - α)) :
    ((newADOStoredPairs G ord A (newADOSBig (Fintype.card V) α cHat)).card : ℝ) ≤
      35 * cHat * (Fintype.card V : ℝ) ^ (5 / 3 + α) *
        ((Nat.log 2 (Fintype.card V) + 1 : ℕ) : ℝ) := by
  classical
  set n := Fintype.card V
  set sBig := newADOSBig n α cHat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hpow_n : (n : ℝ) * (n : ℝ) ^ (2 / 3 + α) = (n : ℝ) ^ (5 / 3 + α) := by
    calc (n : ℝ) * (n : ℝ) ^ (2 / 3 + α)
        = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (2 / 3 + α) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (1 + (2 / 3 + α)) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ (5 / 3 + α) := by ring_nf
  have hsub : newADOStoredPairs G ord A sBig ⊆
      (Finset.univ ×ˢ A) ∪
      Finset.univ.biUnion (fun v : V =>
        (clusterUnion G A (bfsPrefix G ord v sBig)).image (fun u => (v, u))) := by
    intro ⟨v, u⟩ hp
    unfold newADOStoredPairs at hp
    rw [Finset.mem_filter] at hp
    rcases hp.2 with huA | huC
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, huA⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, Finset.mem_image.mpr ⟨u, huC, rfl⟩⟩)
  have hcard_le : (newADOStoredPairs G ord A sBig).card ≤
      n * A.card + ∑ v : V, (clusterUnion G A (bfsPrefix G ord v sBig)).card := by
    calc (newADOStoredPairs G ord A sBig).card
        ≤ ((Finset.univ ×ˢ A) ∪ Finset.univ.biUnion (fun v : V =>
            (clusterUnion G A (bfsPrefix G ord v sBig)).image (fun u => (v, u)))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ ×ˢ A).card + (Finset.univ.biUnion (fun v : V =>
            (clusterUnion G A (bfsPrefix G ord v sBig)).image (fun u => (v, u)))).card :=
          Finset.card_union_le _ _
      _ ≤ n * A.card + ∑ v : V,
            ((clusterUnion G A (bfsPrefix G ord v sBig)).image (fun u => (v, u))).card := by
          rw [Finset.card_product, Finset.card_univ]
          exact Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ n * A.card + ∑ v : V, (clusterUnion G A (bfsPrefix G ord v sBig)).card :=
          Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => Finset.card_image_le) _
  have hpart1 : ((n * A.card : ℕ) : ℝ) ≤
      3 * (n : ℝ) ^ (5 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    have hA_r : (A.card : ℝ) ≤
        3 * (n : ℝ) ^ (2 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
      have hfl : (⌊(n : ℝ) ^ (2 / 3 + α)⌋₊ : ℝ) ≤ (n : ℝ) ^ (2 / 3 + α) :=
        Nat.floor_le (by positivity)
      calc (A.card : ℝ)
          ≤ ((3 * ⌊(n : ℝ) ^ (2 / 3 + α)⌋₊ * (Nat.log 2 n + 1) : ℕ) : ℝ) := by
            exact_mod_cast hA_card
        _ = 3 * (⌊(n : ℝ) ^ (2 / 3 + α)⌋₊ : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ 3 * (n : ℝ) ^ (2 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by gcongr
    calc ((n * A.card : ℕ) : ℝ) = (n : ℝ) * (A.card : ℝ) := by push_cast; ring
      _ ≤ (n : ℝ) * (3 * (n : ℝ) ^ (2 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ)) := by gcongr
      _ = 3 * ((n : ℝ) * (n : ℝ) ^ (2 / 3 + α)) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by ring
      _ = 3 * (n : ℝ) ^ (5 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by rw [hpow_n]
  have hpart2_v : ∀ v : V, ((clusterUnion G A (bfsPrefix G ord v sBig)).card : ℝ) ≤
      32 * cHat * (n : ℝ) ^ (2 / 3 + α) := by
    intro v
    have hcu : (clusterUnion G A (bfsPrefix G ord v sBig)).card ≤
        ∑ w ∈ bfsPrefix G ord v sBig, (cluster G A w).card :=
      card_clusterUnion_le G A _
    have hN_card : (bfsPrefix G ord v sBig).card ≤ sBig := by
      by_cases hle : sBig ≤ n - 1
      · rw [card_bfsPrefix hle]
      · rw [bfsPrefix_eq_erase_of_ge (by omega), Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ]
        omega
    have hsBig_le : (sBig : ℝ) ≤ 8 * cHat * (n : ℝ) ^ (1 / 3 + 2 * α) :=
      Nat.floor_le (by positivity)
    have hpow : (n : ℝ) ^ (1 / 3 + 2 * α) * (n : ℝ) ^ (1 / 3 - α) = (n : ℝ) ^ (2 / 3 + α) := by
      rw [← Real.rpow_add hn_pos]
      ring_nf
    calc ((clusterUnion G A (bfsPrefix G ord v sBig)).card : ℝ)
        ≤ ((∑ w ∈ bfsPrefix G ord v sBig, (cluster G A w).card : ℕ) : ℝ) := by exact_mod_cast hcu
      _ = ∑ w ∈ bfsPrefix G ord v sBig, ((cluster G A w).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _w ∈ bfsPrefix G ord v sBig, (4 * (n : ℝ) ^ (1 / 3 - α)) :=
          Finset.sum_le_sum fun w _ => hC_card w
      _ = ((bfsPrefix G ord v sBig).card : ℝ) * (4 * (n : ℝ) ^ (1 / 3 - α)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (sBig : ℝ) * (4 * (n : ℝ) ^ (1 / 3 - α)) := by gcongr
      _ ≤ (8 * cHat * (n : ℝ) ^ (1 / 3 + 2 * α)) * (4 * (n : ℝ) ^ (1 / 3 - α)) := by gcongr
      _ = 32 * cHat * ((n : ℝ) ^ (1 / 3 + 2 * α) * (n : ℝ) ^ (1 / 3 - α)) := by ring
      _ = 32 * cHat * (n : ℝ) ^ (2 / 3 + α) := by rw [hpow]
  have hpart2 : ((∑ v : V, (clusterUnion G A (bfsPrefix G ord v sBig)).card : ℕ) : ℝ) ≤
      32 * cHat * (n : ℝ) ^ (5 / 3 + α) := by
    calc ((∑ v : V, (clusterUnion G A (bfsPrefix G ord v sBig)).card : ℕ) : ℝ)
        = ∑ v : V, ((clusterUnion G A (bfsPrefix G ord v sBig)).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _v : V, (32 * cHat * (n : ℝ) ^ (2 / 3 + α)) :=
          Finset.sum_le_sum fun v _ => hpart2_v v
      _ = (n : ℝ) * (32 * cHat * (n : ℝ) ^ (2 / 3 + α)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 32 * cHat * ((n : ℝ) * (n : ℝ) ^ (2 / 3 + α)) := by ring
      _ = 32 * cHat * (n : ℝ) ^ (5 / 3 + α) := by rw [hpow_n]
  have hlog1 : (1 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos (Nat.log 2 n)
  calc ((newADOStoredPairs G ord A sBig).card : ℝ)
      ≤ ((n * A.card + ∑ v : V, (clusterUnion G A (bfsPrefix G ord v sBig)).card : ℕ) : ℝ) := by
        exact_mod_cast hcard_le
    _ = ((n * A.card : ℕ) : ℝ) +
          ((∑ v : V, (clusterUnion G A (bfsPrefix G ord v sBig)).card : ℕ) : ℝ) := by
        push_cast; ring
    _ ≤ 3 * (n : ℝ) ^ (5 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ) +
          32 * cHat * (n : ℝ) ^ (5 / 3 + α) := add_le_add hpart1 hpart2
    _ ≤ 3 * cHat * (n : ℝ) ^ (5 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ) +
          32 * cHat * (n : ℝ) ^ (5 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
        have h1 : 3 * (n : ℝ) ^ (5 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤
            3 * cHat * (n : ℝ) ^ (5 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
          have ha : 3 * (n : ℝ) ^ (5 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ) =
              1 * (3 * (n : ℝ) ^ (5 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ)) := by ring
          have hb : 3 * cHat * (n : ℝ) ^ (5 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ) =
              cHat * (3 * (n : ℝ) ^ (5 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ)) := by ring
          rw [ha, hb]
          exact mul_le_mul_of_nonneg_right hc (by positivity)
        have h2 : 32 * cHat * (n : ℝ) ^ (5 / 3 + α) ≤
            32 * cHat * (n : ℝ) ^ (5 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ) :=
          le_mul_of_one_le_right (by positivity) hlog1
        linarith
    _ = 35 * cHat * (n : ℝ) ^ (5 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by ring

/-- Lower bound of Claim 4.2 (`main.tex:561`): the ADO never underestimates `d_G(u, v)`. -/
theorem newADOQuery_ge_dist {G : SimpleGraph V} (hconn : G.Connected) (ord : LinearOrder V)
    {A : Finset V} (hA : A.Nonempty) (sBig : ℕ) (u v : V) :
    G.dist u v ≤ newADOQuery G ord A hA sBig u v := by
  classical
  unfold newADOQuery
  split_ifs with huv hEX
  · subst huv; simp
  · exact le_rfl
  · exact le_min hconn.dist_triangle hconn.dist_triangle

omit [Fintype V] in
private theorem dist_getVert_le {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (P : G.Walk u v) : ∀ r : ℕ, G.dist u (P.getVert r) ≤ r := by
  induction P with
  | nil => intro r; simp
  | @cons a b c hadj rest ih =>
    intro r
    cases r with
    | zero => simp
    | succ r =>
      have hstep : G.dist a b = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      have htri : G.dist a (rest.getVert r) ≤ G.dist a b + G.dist b (rest.getVert r) :=
        hconn.dist_triangle
      have hih := ih r
      simpa [SimpleGraph.Walk.getVert_cons_succ, hstep] using htri.trans (by omega)

omit [Fintype V] in
/-- For a shortest walk `P` from `u` to `v` and `r ≤ P.length`, `w = P.getVert r` satisfies
`G.dist u w = r` and `G.dist v w = P.length - r`. -/
private theorem dist_getVert_of_shortest_walk {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (P : G.Walk u v) (hP : P.length = G.dist u v) {r : ℕ} (hr : r ≤ P.length) :
    G.dist u (P.getVert r) = r ∧ G.dist v (P.getVert r) = P.length - r := by
  have h1 : G.dist u (P.getVert r) ≤ r := dist_getVert_le hconn P r
  have hrev : P.reverse.getVert (P.length - r) = P.getVert r := by
    have := P.getVert_reverse (P.length - r)
    rwa [Nat.sub_sub_self hr] at this
  have h2 : G.dist v (P.getVert r) ≤ P.length - r := by
    rw [← hrev]
    exact dist_getVert_le hconn P.reverse (P.length - r)
  have htri : P.length ≤ G.dist u (P.getVert r) + G.dist (P.getVert r) v := by
    rw [hP]
    exact hconn.dist_triangle
  rw [G.dist_comm (u := P.getVert r) (v := v)] at htri
  exact ⟨by omega, by omega⟩

/-- Generalized non-exact stretch bound allowing an external scale parameter `N ≥ 1` (used both
with `N = |V|` for Claim 4.2 and with `N = n` on each large connected component in Theorem 1.4). -/
theorem newADOQuery_le_of_not_exact_gen [Nonempty V] {G : SimpleGraph V}
    (hconn : G.Connected) (ord : LinearOrder V) {N : ℕ} (hN : 1 ≤ N)
    {α cHat : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 3) (hc : 1 ≤ cHat)
    {A : Finset V} (hA : A.Nonempty)
    (hB_card : ∀ w : V, ((bunch G A w).card : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 3 - α))
    {u v : V} (huv : u ≠ v) (huA : u ∉ A) (hvA : v ∉ A)
    (hvC : v ∉ clusterUnion G A (bfsPrefix G ord u (newADOSBig N α cHat))) :
    (newADOQuery G ord A hA (newADOSBig N α cHat) u v : ℝ) ≤
      2 * (G.dist u v : ℝ) + 1 -
        (partialRadReal G ord (cHat * (N : ℝ) ^ (3 * α)) : ℝ) ∧
    newADOSBig N α cHat < Fintype.card V - 1 := by
  classical
  set n := Fintype.card V
  set s₁ := newADOS₁ N α
  set s₂ := newADOS₂ N α cHat
  set sBig := newADOSBig N α cHat
  have hdisj : Disjoint (bfsPrefix G ord u sBig) (bunch G A v) := by
    rw [Finset.disjoint_left]
    intro w hwN hwB
    exact hvC (mem_clusterUnion_iff.mpr ⟨w, hwN, hwB⟩)
  have hv_mem_Bv : v ∈ bunch G A v := by
    rw [mem_bunch_iff, G.edist_self]
    exact distToSet_pos_of_notMem hvA
  have hsBig_lt : sBig < n - 1 := by
    by_contra hge
    push Not at hge
    have hv_mem_N : v ∈ bfsPrefix G ord u sBig := by
      rw [bfsPrefix_eq_erase_of_ge hge]
      exact Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩
    exact Finset.disjoint_left.mp hdisj hv_mem_N hv_mem_Bv
  refine ⟨?_, hsBig_lt⟩
  have hs_prod_le : s₁ * (s₂ + 1) ≤ sBig := newADOS₁_mul_succ_le_newADOSBig hN hα0 hc
  have hs_prod_lt : s₁ * (s₂ + 1) < n - 1 := lt_of_le_of_lt hs_prod_le hsBig_lt
  have hs₁_ge1 : 1 ≤ s₁ := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hpow : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 - α) := Real.one_le_rpow hN1 (by linarith)
    exact Nat.le_floor (by linarith)
  have hs₁_le : s₁ ≤ n - 1 := by
    have : s₁ ≤ s₁ * (s₂ + 1) := Nat.le_mul_of_pos_right s₁ (Nat.succ_pos _)
    omega
  set pu := pivot G A hA u
  set pv := pivot G A hA v
  have hdu_pos : 1 ≤ G.dist u pu := by
    have hne : u ≠ pu := fun h => huA (h ▸ pivot_mem G A hA u)
    exact (hconn u pu).pos_dist_of_ne hne
  have hdv_pos : 1 ≤ G.dist v pv := by
    have hne : v ≠ pv := fun h => hvA (h ▸ pivot_mem G A hA v)
    exact (hconn v pv).pos_dist_of_ne hne
  set ru := G.dist u pu - 1
  set rv := G.dist v pv - 1
  have hru_succ : ru + 1 = G.dist u pu := Nat.sub_add_cancel hdu_pos
  have hrv_succ : rv + 1 = G.dist v pv := Nat.sub_add_cancel hdv_pos
  have hru_le_ecc1 : ru ≤ partialEcc G ord u s₁ := by
    have hball_sub : puncturedBall G u ru ⊆ bunch G A u := by
      intro w hw
      rw [mem_puncturedBall_iff_ne] at hw
      rw [mem_bunch_iff, ← edist_pivot_eq G A hA u,
        ← (hconn u w).coe_dist_eq_edist, ← (hconn u pu).coe_dist_eq_edist]
      have hw_d : G.dist u w ≤ ru := by
        rw [← (hconn u w).coe_dist_eq_edist] at hw
        exact_mod_cast hw.2
      exact_mod_cast (by omega : G.dist u w < G.dist u pu)
    have hcard_ball : (puncturedBall G u ru).card ≤ s₁ :=
      (Finset.card_le_card hball_sub).trans (Nat.le_floor (hB_card u))
    have hsub_N : puncturedBall G u ru ⊆ bfsPrefix G ord u s₁ :=
      (puncturedBall_subset_bfsPrefix_iff hs₁_le).mpr hcard_ball
    have hru_le_ecc : (ru : ℕ∞) ≤ G.eccent u := by
      calc (ru : ℕ∞) ≤ (G.dist u pu : ℕ∞) := by exact_mod_cast (by omega : ru ≤ G.dist u pu)
        _ = G.edist u pu := (hconn u pu).coe_dist_eq_edist
        _ ≤ G.eccent u := G.edist_le_eccent
    exact le_partialEcc_of_connected hconn hru_le_ecc hsub_N
  set rad₂ := partialRad G ord s₂
  set rBig := partialEcc G ord u sBig
  have hru_rad_le : ru + rad₂ ≤ rBig := by
    calc ru + rad₂
        ≤ partialEcc G ord u s₁ + rad₂ := Nat.add_le_add_right hru_le_ecc1 rad₂
      _ ≤ partialEcc G ord u (s₁ * (s₂ + 1)) :=
          partialEcc_add_partialRad_le_partialEcc_mul_succ hconn ord u hs₁_ge1 hs_prod_lt
      _ ≤ rBig := partialEcc_mono hconn hs_prod_le
  have hq_le_min_piv : newADOQuery G ord A hA sBig u v ≤
      min (G.dist u pu + G.dist pu v) (G.dist u pv + G.dist pv v) := by
    unfold newADOQuery
    split_ifs
    · exact Nat.zero_le _
    · exact le_min hconn.dist_triangle hconn.dist_triangle
    · exact le_rfl
  have hrad_eq : partialRadReal G ord (cHat * (N : ℝ) ^ (3 * α)) = rad₂ :=
    partialRadReal_eq G ord (cHat * (N : ℝ) ^ (3 * α))
  rw [hrad_eq]
  have hq_le_u : newADOQuery G ord A hA sBig u v ≤ 2 * (ru + 1) + G.dist u v := by
    have htri : G.dist pu v ≤ G.dist pu u + G.dist u v := hconn.dist_triangle
    rw [G.dist_comm (u := pu) (v := u)] at htri
    exact hq_le_min_piv.trans ((min_le_left _ _).trans (by omega))
  have hq_le_v : newADOQuery G ord A hA sBig u v ≤ 2 * (rv + 1) + G.dist u v := by
    have htri : G.dist u pv ≤ G.dist u v + G.dist v pv := hconn.dist_triangle
    rw [G.dist_comm (u := pv) (v := v)] at hq_le_min_piv
    exact hq_le_min_piv.trans ((min_le_right _ _).trans (by omega))
  rcases Nat.eq_zero_or_pos rBig with hr0 | hr_pos
  · have hru0 : ru = 0 := by omega
    have hrad0 : rad₂ = 0 := by omega
    have hduv_pos : 1 ≤ G.dist u v := (hconn u v).pos_dist_of_ne huv
    have hbound_nat : newADOQuery G ord A hA sBig u v ≤ 2 * G.dist u v + 1 := by omega
    rw [hrad0]
    simp only [Nat.cast_zero, sub_zero]
    exact_mod_cast hbound_nat
  · have hdist_ge : rBig + rv + 1 ≤ G.dist u v := by
      by_contra hlt
      push Not at hlt
      by_cases hd_le : G.dist u v ≤ rBig
      · have hv_ball : v ∈ puncturedBall G u rBig := by
          rw [mem_puncturedBall_iff_ne, ← (hconn u v).coe_dist_eq_edist]
          exact ⟨huv.symm, by exact_mod_cast hd_le⟩
        have hv_N : v ∈ bfsPrefix G ord u sBig :=
          puncturedBall_partialEcc_subset_bfsPrefix hconn ord u sBig hv_ball
        exact Finset.disjoint_left.mp hdisj hv_N hv_mem_Bv
      · push Not at hd_le
        obtain ⟨P, hP⟩ := (hconn u v).exists_walk_length_eq_dist
        have hr_le_P : rBig ≤ P.length := by omega
        obtain ⟨hduw, hdvw⟩ := dist_getVert_of_shortest_walk hconn P hP hr_le_P
        set w := P.getVert rBig
        have hw_ne_u : w ≠ u := by
          intro hEq
          rw [hEq, G.dist_self] at hduw
          omega
        have hw_ball : w ∈ puncturedBall G u rBig := by
          rw [mem_puncturedBall_iff_ne, ← (hconn u w).coe_dist_eq_edist]
          exact ⟨hw_ne_u, by exact_mod_cast hduw.le⟩
        have hw_N : w ∈ bfsPrefix G ord u sBig :=
          puncturedBall_partialEcc_subset_bfsPrefix hconn ord u sBig hw_ball
        have hw_Bv : w ∈ bunch G A v := by
          rw [mem_bunch_iff, ← edist_pivot_eq G A hA v,
            ← (hconn v w).coe_dist_eq_edist, ← (hconn v pv).coe_dist_eq_edist]
          exact_mod_cast (by omega : G.dist v w < G.dist v pv)
        exact Finset.disjoint_left.mp hdisj hw_N hw_Bv
    have hmin_bound : 2 * min ru rv + rad₂ + 1 ≤ G.dist u v := by
      have : 2 * min ru rv ≤ ru + rv := by omega
      omega
    have hq_le_min : newADOQuery G ord A hA sBig u v ≤ 2 * min ru rv + 2 + G.dist u v := by
      rcases le_total ru rv with hle | hle
      · rw [min_eq_left hle]; omega
      · rw [min_eq_right hle]; omega
    have hq_add : newADOQuery G ord A hA sBig u v + rad₂ ≤ 2 * G.dist u v + 1 := by omega
    have hq_add_r : (newADOQuery G ord A hA sBig u v : ℝ) + (rad₂ : ℝ) ≤
        2 * (G.dist u v : ℝ) + 1 := by exact_mod_cast hq_add
    linarith

/-- Core non-exact branch of **Claim 4.2** (`clm:stretch analysis`, `main.tex:558-597`):
whenever exact distance is not stored,
`newADOQuery u v ≤ 2 * d_G(u, v) + 1 - rad_G(cHat * n^{3α})`. -/
theorem newADOQuery_le_of_not_exact [Nonempty V] {G : SimpleGraph V} (hconn : G.Connected)
    (ord : LinearOrder V) {α cHat : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 3) (hc : 1 ≤ cHat)
    {A : Finset V} (hA : A.Nonempty)
    (hB_card : ∀ w : V, ((bunch G A w).card : ℝ) ≤ 4 * (Fintype.card V : ℝ) ^ (1 / 3 - α))
    {u v : V} (huv : u ≠ v) (huA : u ∉ A) (hvA : v ∉ A)
    (_huC : u ∉ clusterUnion G A (bfsPrefix G ord v (newADOSBig (Fintype.card V) α cHat)))
    (hvC : v ∉ clusterUnion G A (bfsPrefix G ord u (newADOSBig (Fintype.card V) α cHat))) :
    (newADOQuery G ord A hA (newADOSBig (Fintype.card V) α cHat) u v : ℝ) ≤
      2 * (G.dist u v : ℝ) + 1 -
        (partialRadReal G ord (cHat * (Fintype.card V : ℝ) ^ (3 * α)) : ℝ) :=
  (newADOQuery_le_of_not_exact_gen hconn ord Fintype.card_pos hα0 hα1 hc hA hB_card
    huv huA hvA hvC).1

/-- **Claim 4.2** (`clm:stretch analysis`, `main.tex:558-597`, with the paper's `max {d(u, v), ...}`
definition of `(\alpha, \beta)`-stretch from `main.tex:173`):
`d_G(u, v) ≤ d̂(u, v) ≤ max(d_G(u, v), 2 d_G(u, v) + 1 - rad_G(cHat * n^{3α}))`. -/
theorem newADOQuery_stretch [Nonempty V] {G : SimpleGraph V} (hconn : G.Connected)
    (ord : LinearOrder V) {α cHat : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 3) (hc : 1 ≤ cHat)
    {A : Finset V} (hA : A.Nonempty)
    (hB_card : ∀ w : V, ((bunch G A w).card : ℝ) ≤ 4 * (Fintype.card V : ℝ) ^ (1 / 3 - α))
    (u v : V) :
    (G.dist u v : ℝ) ≤ (newADOQuery G ord A hA (newADOSBig (Fintype.card V) α cHat) u v : ℝ) ∧
    (newADOQuery G ord A hA (newADOSBig (Fintype.card V) α cHat) u v : ℝ) ≤
      max (G.dist u v : ℝ)
        (2 * (G.dist u v : ℝ) + 1 -
          (partialRadReal G ord (cHat * (Fintype.card V : ℝ) ^ (3 * α)) : ℝ)) := by
  classical
  refine ⟨by exact_mod_cast newADOQuery_ge_dist hconn ord hA _ u v, ?_⟩
  set sBig := newADOSBig (Fintype.card V) α cHat
  by_cases huv : u = v
  · subst huv
    unfold newADOQuery
    simp
  · by_cases hEX : u ∈ A ∨ v ∈ A ∨
        u ∈ clusterUnion G A (bfsPrefix G ord v sBig) ∨
        v ∈ clusterUnion G A (bfsPrefix G ord u sBig)
    · unfold newADOQuery
      rw [ite_eq_right huv, ite_eq_left hEX]
      exact le_max_left _ _
    · push Not at hEX
      exact (newADOQuery_le_of_not_exact hconn ord hα0 hα1 hc hA hB_card huv
        hEX.1 hEX.2.1 hEX.2.2.1 hEX.2.2.2).trans (le_max_right _ _)

/-! ### Compiling counterexample to literal Claim 4.2 without `max` (`main.tex:559`) -/

/-- The 20-cycle graph `C_{20}` on `Fin 20`, used to witness the necessity of `max {d(u, v), ...}`
in Claim 4.2 (`main.tex:559`). -/
def cycleGraph20 : SimpleGraph (Fin 20) where
  Adj i j := (i.1 + 1) % 20 = j.1 ∨ (j.1 + 1) % 20 = i.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by have hi := i.2; rcases h with h | h <;> omega⟩

instance : DecidableRel cycleGraph20.Adj :=
  fun i j => inferInstanceAs (Decidable ((i.1 + 1) % 20 = j.1 ∨ (j.1 + 1) % 20 = i.1))

private theorem cycleGraph20_connected : cycleGraph20.Connected := by
  refine SimpleGraph.Connected.mk fun i j => ?_
  have hreach0 : ∀ (k : ℕ) (hk : k < 20), cycleGraph20.Reachable 0 ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl 0
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hadj : cycleGraph20.Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := Or.inl (Nat.mod_eq_of_lt hk)
      exact hprev.trans hadj.reachable
  exact (hreach0 i.1 i.2).symm.trans (hreach0 j.1 j.2)

private theorem cycleGraph20_maxDegree : cycleGraph20.maxDegree = 2 := by
  have hdeg : ∀ i : Fin 20, cycleGraph20.degree i = 2 := by
    intro i
    have hnb : cycleGraph20.neighborFinset i =
        {⟨(i.1 + 1) % 20, Nat.mod_lt _ (by decide)⟩,
         ⟨(i.1 + 19) % 20, Nat.mod_lt _ (by decide)⟩} := by
      ext j
      rw [SimpleGraph.mem_neighborFinset]
      simp only [cycleGraph20, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      have hi := i.2
      have hj := j.2
      omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair]
    intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    have hi := i.2
    omega
  refine le_antisymm ?_ ?_
  · exact cycleGraph20.maxDegree_le_of_forall_degree_le 2 fun v => (hdeg v).le
  · calc 2 = cycleGraph20.degree 0 := (hdeg 0).symm
      _ ≤ cycleGraph20.maxDegree := cycleGraph20.degree_le_maxDegree 0

/-- **Counterexample to the literal un-maxed inequality of Claim 4.2** (`main.tex:559`):
On the connected 20-cycle `C_{20}` (`α = 1/6 ∈ [0, 1/3)`, `cHat = 4 ≥ 1`), for adjacent distinct
vertices `u = 0` and `v = 1`, `d(0, 1) = 1` while `rad_{C_{20}}(4 · 20^{1/2}) ≥ 3`, so
`2 d(0, 1) + 1 - rad_{C_{20}}(4 · 20^{1/2}) ≤ 0 < 1 = d(0, 1)`. Thus no estimator `d̂` can satisfy
the literal inequality `d(u, v) ≤ d̂ ≤ 2 d(u, v) + 1 - rad(cHat · n^{3α})` without the `max`
wrapper from `main.tex:173`. -/
theorem claim_stretch_analysis_literal_counterexample :
    ∃ (G : SimpleGraph (Fin 20)) (_ : G.Connected) (α cHat : ℝ) (u v : Fin 20),
      0 ≤ α ∧ α < 1 / 3 ∧ 1 ≤ cHat ∧ u ≠ v ∧ G.Adj u v ∧
      ∀ dHat : ℕ, ¬ ((G.dist u v : ℝ) ≤ (dHat : ℝ) ∧
        (dHat : ℝ) ≤ 2 * (G.dist u v : ℝ) + 1 -
          (partialRadReal G inferInstance (cHat * (Fintype.card (Fin 20) : ℝ) ^ (3 * α)) : ℝ)) := by
  refine ⟨cycleGraph20, cycleGraph20_connected, 1 / 6, 4, 0, 1,
    by norm_num, by norm_num, by norm_num, by decide, Or.inl (by decide), ?_⟩
  have hd01 : cycleGraph20.dist 0 1 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (Or.inl (by decide))
  have hs_val : 4 * (Fintype.card (Fin 20) : ℝ) ^ (3 * (1 / 6 : ℝ)) = 4 * Real.sqrt 20 := by
    simp only [Fintype.card_fin]
    rw [show (3 * (1 / 6 : ℝ)) = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
    norm_num
  have h16_lt : (16 : ℝ) < 4 * Real.sqrt 20 := by
    have hsq : (4 : ℝ) < Real.sqrt 20 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have hlt_20 : 4 * Real.sqrt 20 < (20 : ℝ) := by
    have hsq : Real.sqrt 20 < (5 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hrad_ge3 : 3 ≤ partialRadReal cycleGraph20 inferInstance
      (4 * (Fintype.card (Fin 20) : ℝ) ^ (3 * (1 / 6 : ℝ))) := by
    rw [hs_val, partialRadReal_eq]
    have hfl_ge : 2 * cycleGraph20.maxDegree ^ 3 ≤ ⌊4 * Real.sqrt 20⌋₊ := by
      rw [cycleGraph20_maxDegree]
      exact Nat.le_floor (by norm_num; linarith)
    have hfl_lt : ⌊4 * Real.sqrt 20⌋₊ < Fintype.card (Fin 20) := by
      have h1 : (⌊4 * Real.sqrt 20⌋₊ : ℝ) ≤ 4 * Real.sqrt 20 := Nat.floor_le (by positivity)
      have h2 : (⌊4 * Real.sqrt 20⌋₊ : ℝ) < (20 : ℝ) := h1.trans_lt hlt_20
      simpa using (by exact_mod_cast h2 : ⌊4 * Real.sqrt 20⌋₊ < 20)
    exact le_partialRad_of_two_mul_maxDegree_pow_le cycleGraph20_connected inferInstance
      (by rw [cycleGraph20_maxDegree]) hfl_ge hfl_lt
  intro dHat ⟨hlo, hhi⟩
  rw [hd01] at hlo hhi
  have hrad_r : (3 : ℝ) ≤
      (partialRadReal cycleGraph20 inferInstance
        (4 * (Fintype.card (Fin 20) : ℝ) ^ (3 * (1 / 6 : ℝ))) : ℝ) := by
    exact_mod_cast hrad_ge3
  push_cast at hlo hhi
  linarith

end ConnectedADO

end Papers.arxiv_2310_12239

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Kumar Gautam, Anjeneya Swami Kare, S.
   Durga Bhavani, "Approximation Algorithms for the Graph Burning on Cactus and Directed Trees",
   arXiv:2307.08505, https://arxiv.org/abs/2307.08505. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08505.CactusDP

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Range

/-!
# Exact Leaf-Cycle Peeling DP Proof (`arXiv:2307.08505`)

Proves `tableExact_peelCycle`: exactness of `runPathTables` and `peelCycleTable` for reducing a
leaf cycle `(p, v₀, …, v_{m-1})` (`m ≥ 2`) in the cactus `r`-dominating set dynamic program.
-/

public section

namespace Papers.arxiv_2307_08505

open SimpleGraph

section DPValidity

variable {n : ℕ}

/-! ### Exactness of `runPathTables` and `peelCycleTable` on a leaf cycle -/

section CyclePeeling

/-- Open-path distance between two vertices `x ∈ R i` and `y ∈ R j` along a sequence of regions
`R 0, …, R (m - 1)` attached to portals `v 0, …, v (m - 1)`:
if `i = j`, use `G.dist x y`; otherwise `G.dist x (v i) + |i - j| + G.dist (v j) y`. -/
@[expose] noncomputable def openPathDist (G : SimpleGraph (Fin n)) {m : ℕ} (v : Fin m → Fin n)
    (i j : Fin m) (x y : Fin n) : ℕ :=
  if i = j then G.dist x y
  else G.dist x (v i) + (if i.val ≤ j.val then j.val - i.val else i.val - j.val) + G.dist (v j) y

lemma openPathDist_eq_ite (G : SimpleGraph (Fin n)) {m : ℕ} (v : Fin m → Fin n)
    (i j : Fin m) (x y : Fin n) :
    openPathDist G v i j x y =
      if i = j then G.dist x y
      else G.dist x (v i) + (if i.val ≤ j.val then j.val - i.val else i.val - j.val) +
        G.dist (v j) y := rfl

private lemma openPathDist_comm (G : SimpleGraph (Fin n)) {m : ℕ} (v : Fin m → Fin n)
    (i j : Fin m) (x y : Fin n) :
    openPathDist G v i j x y = openPathDist G v j i y x := by
  unfold openPathDist
  by_cases hij : i = j
  · subst hij; simp [G.dist_comm]
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    have h1 : G.dist x (v i) = G.dist (v i) x := G.dist_comm
    have h2 : G.dist (v j) y = G.dist y (v j) := G.dist_comm
    split_ifs <;> omega

private lemma openPathDist_split (G : SimpleGraph (Fin n)) {m : ℕ} (v : Fin m → Fin n)
    {i j k : Fin m} (hi : i.val < k.val) (hj : j = k) (x y : Fin n) :
    openPathDist G v i j x y = G.dist x (v i) + (k.val - i.val) + G.dist (v k) y := by
  subst j
  have hne : i ≠ k := fun h ↦ by omega
  simp only [openPathDist, hne, ↓reduceIte, le_of_lt hi]

/-- Prefix union `P k = ⋃_{i < k} R i`. -/
def prefixUnion {m : ℕ} (R : Fin m → Finset (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin m ↦ i.val < k).biUnion R

lemma mem_prefixUnion {m : ℕ} {R : Fin m → Finset (Fin n)} {k : ℕ} {x : Fin n} :
    x ∈ prefixUnion R k ↔ ∃ i : Fin m, i.val < k ∧ x ∈ R i := by
  simp [prefixUnion]

private lemma prefixUnion_zero {m : ℕ} (R : Fin m → Finset (Fin n)) :
    prefixUnion R 0 = ∅ := by
  ext x; simp [mem_prefixUnion]

private lemma prefixUnion_succ {m : ℕ} (R : Fin m → Finset (Fin n)) {k : ℕ} (hk : k < m) :
    prefixUnion R (k + 1) = prefixUnion R k ∪ R ⟨k, hk⟩ := by
  ext x
  simp only [Finset.mem_union, mem_prefixUnion]
  constructor
  · rintro ⟨i, hi, hx⟩
    by_cases heq : i.val = k
    · right; rwa [show (⟨k, hk⟩ : Fin m) = i from Fin.ext heq.symm]
    · left; exact ⟨i, by omega, hx⟩
  · rintro (⟨i, hi, hx⟩ | hx)
    · exact ⟨i, by omega, hx⟩
    · exact ⟨⟨k, hk⟩, by dsimp; omega, hx⟩

/-- Feasibility of `S ⊆ P_k` for `prov(e)` in the open-path fold after `k` vertices
(`0 ≤ k ≤ m`) with left-boundary free spare reach `dL`. -/
private def OpenProv (G : SimpleGraph (Fin n)) (r dL : ℕ) {m : ℕ} (v : Fin m → Fin n)
    (R : Fin m → Finset (Fin n)) (k : ℕ) (S : Finset (Fin n)) (e : ℕ) : Prop :=
  S ⊆ prefixUnion R k ∧
  (∀ i : Fin m, i.val < k → ∀ w ∈ R i,
    (i.val + 1) + G.dist (v i) w ≤ dL ∨
    ∃ j : Fin m, j.val < k ∧ ∃ c ∈ S ∩ R j, openPathDist G v j i c w ≤ r) ∧
  (k + e ≤ dL ∨
    ∃ j : Fin m, j.val < k ∧ ∃ c ∈ S ∩ R j, G.dist c (v j) + (k - 1 - j.val) + e ≤ r)

/-- Feasibility of `S ⊆ P_k` for `need(d)` in the open-path fold after `k` vertices
(`0 ≤ k ≤ m`) with left-boundary free spare reach `dL`. -/
private def OpenNeed (G : SimpleGraph (Fin n)) (r dL : ℕ) {m : ℕ} (v : Fin m → Fin n)
    (R : Fin m → Finset (Fin n)) (k : ℕ) (S : Finset (Fin n)) (d : ℕ) : Prop :=
  S ⊆ prefixUnion R k ∧
  ∀ i : Fin m, i.val < k → ∀ w ∈ R i,
    (i.val + 1) + G.dist (v i) w ≤ dL ∨
    (k - 1 - i.val) + G.dist (v i) w ≤ d ∨
    ∃ j : Fin m, j.val < k ∧ ∃ c ∈ S ∩ R j, openPathDist G v j i c w ≤ r

/-- Exactness invariant for the `k`-th step of the fold inside `runPathTables`. -/
private structure OpenPathExact (G : SimpleGraph (Fin n)) (r dL : ℕ) {m : ℕ}
    (v : Fin m → Fin n) (R : Fin m → Finset (Fin n)) (k : ℕ) (t : DPTable) : Prop where
  prov_len : t.1.length = r + 1
  need_len : t.2.length = r + 1
  prov_sound : ∀ e ≤ r,
    let ent := getEntry n t.1 e
    ent.1 ≤ n → ent.2.length = ent.1 ∧ (∀ x ∈ ent.2, x < n) ∧
      OpenProv G r dL v R k (listToVertSet n ent.2) e
  prov_opt : ∀ e ≤ r, ∀ S : Finset (Fin n),
    OpenProv G r dL v R k S e → (getEntry n t.1 e).1 ≤ S.card
  need_sound : ∀ d ≤ r,
    let ent := getEntry n t.2 d
    ent.1 ≤ n → ent.2.length = ent.1 ∧ (∀ x ∈ ent.2, x < n) ∧
      OpenNeed G r dL v R k (listToVertSet n ent.2) d
  need_opt : ∀ d ≤ r, ∀ S : Finset (Fin n),
    OpenNeed G r dL v R k S d → (getEntry n t.2 d).1 ≤ S.card

private lemma openPathExact_zero (G : SimpleGraph (Fin n)) (r dL : ℕ) {m : ℕ}
    (v : Fin m → Fin n) (R : Fin m → Finset (Fin n)) :
    OpenPathExact G r dL v R 0 (dummyBoundaryTable n r dL) where
  prov_len := by simp [dummyBoundaryTable_fst]
  need_len := by simp [dummyBoundaryTable_snd]
  prov_sound := by
    intro e he
    simp only [dummyBoundaryTable_fst, getEntry_map_range _ _ _ _ (by omega : e < r + 1)]
    split_ifs with hle
    · intro _
      refine ⟨rfl, by simp, by simp [listToVertSet_nil], fun _ hi ↦ by omega, Or.inl (by omega)⟩
    · intro h; simp [infEntry_fst] at h
  prov_opt := by
    intro e he S ⟨_, _, hreach⟩
    simp only [dummyBoundaryTable_fst, getEntry_map_range _ _ _ _ (by omega : e < r + 1)]
    rcases hreach with hle | ⟨_, hj, _⟩
    · have : e ≤ dL := by omega
      simp [this]
    · omega
  need_sound := by
    intro d hd
    simp only [dummyBoundaryTable_snd, getEntry_replicate _ _ _ _ (by omega : d < r + 1)]
    intro _
    exact ⟨rfl, by simp, by simp [listToVertSet_nil], fun _ hi ↦ by omega⟩
  need_opt := by
    intro d hd S _
    simp only [dummyBoundaryTable_snd, getEntry_replicate _ _ _ _ (by omega : d < r + 1)]
    exact Nat.zero_le _

/-- Inductive step `k → k + 1`: advancing the open-path fold across edge `(k - 1, k)` and
combining with `TableExact G r (v k) (R k) t_k`. -/
private lemma openPathExact_step {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {r dL : ℕ} (hdL : dL ≤ r) {m : ℕ} {v : Fin m → Fin n} {R : Fin m → Finset (Fin n)}
    (hdisj : Pairwise fun i j ↦ Disjoint (R i) (R j))
    (hvR : ∀ i, v i ∈ R i)
    {k : ℕ} (hk : k < m) {acc tk : DPTable}
    (hacc : OpenPathExact G r dL v R k acc)
    (htk : TableExact G r (v ⟨k, hk⟩) (R ⟨k, hk⟩) tk) :
    OpenPathExact G r dL v R (k + 1) (combinePointTable n r (shiftEdgeTable n r acc) tk) := by
  set ik : Fin m := ⟨k, hk⟩
  have hik_val : ik.val = k := rfl
  have hdisj_k : Disjoint (prefixUnion R k) (R ik) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨i, hi, hxi⟩ := mem_prefixUnion.mp hx1
    have hne : i ≠ ik := fun h ↦ by have := congrArg Fin.val h; dsimp [ik] at this; omega
    exact Finset.disjoint_left.mp (hdisj hne) hxi hx2
  -- First characterize `tS := shiftEdgeTable n r acc` at portal `k`:
  set tS := shiftEdgeTable n r acc
  have htS_prov_sound : ∀ e ≤ r, (getEntry n tS.1 e).1 ≤ n →
      (getEntry n tS.1 e).2.length = (getEntry n tS.1 e).1 ∧
      (∀ x ∈ (getEntry n tS.1 e).2, x < n) ∧
      (e < r ∧ OpenProv G r dL v R k (listToVertSet n (getEntry n tS.1 e).2) (e + 1)) := by
    intro e he hle
    simp only [tS, shiftEdgeTable_fst, getEntry_map_range _ _ _ _ (by omega : e < r + 1)] at hle ⊢
    split_ifs at hle ⊢ with hlt
    · obtain ⟨h1, h2, h3⟩ := hacc.prov_sound (e + 1) (by omega) hle
      exact ⟨h1, h2, hlt, h3⟩
    · simp [infEntry_fst] at hle
  have htS_need_sound : ∀ d ≤ r, (getEntry n tS.2 d).1 ≤ n →
      (getEntry n tS.2 d).2.length = (getEntry n tS.2 d).1 ∧
      (∀ x ∈ (getEntry n tS.2 d).2, x < n) ∧
      (listToVertSet n (getEntry n tS.2 d).2 ⊆ prefixUnion R k ∧
       ∀ i : Fin m, i.val < k → ∀ w ∈ R i,
         (i.val + 1) + G.dist (v i) w ≤ dL ∨
         (k - i.val) + G.dist (v i) w ≤ d ∨
         ∃ j : Fin m, j.val < k ∧ ∃ c ∈ listToVertSet n (getEntry n tS.2 d).2 ∩ R j,
           openPathDist G v j i c w ≤ r) := by
    intro d hd hle
    simp only [tS, shiftEdgeTable_snd, getEntry_map_range _ _ _ _ (by omega : d < r + 1)] at hle ⊢
    split_ifs at hle ⊢ with hd0
    · subst hd0
      obtain ⟨h1, h2, hsub, hcov, -⟩ := hacc.prov_sound 0 (Nat.zero_le r) hle
      refine ⟨h1, h2, hsub, fun i hi w hw ↦ ?_⟩
      rcases hcov i hi w hw with hL | hS
      · exact Or.inl hL
      · exact Or.inr (Or.inr hS)
    · obtain ⟨h1, h2, hsub, hcov⟩ := hacc.need_sound (d - 1) (by omega) hle
      refine ⟨h1, h2, hsub, fun i hi w hw ↦ ?_⟩
      rcases hcov i hi w hw with hL | hR | hS
      · exact Or.inl hL
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr hS)
  have htS_need_opt : ∀ d ≤ r, ∀ S : Finset (Fin n),
      S ⊆ prefixUnion R k →
      (∀ i : Fin m, i.val < k → ∀ w ∈ R i,
        (i.val + 1) + G.dist (v i) w ≤ dL ∨
        (k - i.val) + G.dist (v i) w ≤ d ∨
        ∃ j : Fin m, j.val < k ∧ ∃ c ∈ S ∩ R j, openPathDist G v j i c w ≤ r) →
      (getEntry n tS.2 d).1 ≤ S.card := by
    intro d hd S hsub hcov
    simp only [tS, shiftEdgeTable_snd, getEntry_map_range _ _ _ _ (by omega : d < r + 1)]
    split_ifs with hd0
    · subst hd0
      have hall : ∀ i : Fin m, i.val < k → ∀ w ∈ R i,
          (i.val + 1) + G.dist (v i) w ≤ dL ∨
          ∃ j : Fin m, j.val < k ∧ ∃ c ∈ S ∩ R j, openPathDist G v j i c w ≤ r := by
        intro i hi w hw
        rcases hcov i hi w hw with hL | hR | hS
        · exact Or.inl hL
        · omega
        · exact Or.inr hS
      refine hacc.prov_opt 0 (Nat.zero_le r) S ⟨hsub, hall, ?_⟩
      by_cases hk0 : k = 0
      · subst hk0; exact Or.inl (by omega)
      · let ip : Fin m := ⟨k - 1, by omega⟩
        rcases hall ip (by dsimp [ip]; omega) (v ip) (hvR ip) with hL | ⟨j, hj, c, hc, hcd⟩
        · simp only [ip, SimpleGraph.dist_self, add_zero] at hL
          exact Or.inl (by omega)
        · right
          refine ⟨j, hj, c, hc, ?_⟩
          by_cases hjeq : j = ip
          · subst hjeq
            simp only [openPathDist, ↓reduceIte] at hcd
            dsimp [ip] at *; omega
          · have hlt : j.val ≤ ip.val := by dsimp [ip]; omega
            simp only [openPathDist, hjeq, ↓reduceIte, hlt, SimpleGraph.dist_self, add_zero] at hcd
            dsimp [ip] at *; omega
    · refine hacc.need_opt (d - 1) (by omega) S ⟨hsub, fun i hi w hw ↦ ?_⟩
      rcases hcov i hi w hw with hL | hR | hS
      · exact Or.inl hL
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr hS)
  have htS_prov_opt : ∀ e ≤ r, ∀ S : Finset (Fin n),
      S ⊆ prefixUnion R k →
      (∀ i : Fin m, i.val < k → ∀ w ∈ R i,
        (i.val + 1) + G.dist (v i) w ≤ dL ∨
        ∃ j : Fin m, j.val < k ∧ ∃ c ∈ S ∩ R j, openPathDist G v j i c w ≤ r) →
      (k + 1 + e ≤ dL ∨
        ∃ j : Fin m, j.val < k ∧ ∃ c ∈ S ∩ R j, G.dist c (v j) + (k - j.val) + e ≤ r) →
      (getEntry n tS.1 e).1 ≤ S.card := by
    intro e he S hsub hcov hreach
    simp only [tS, shiftEdgeTable_fst, getEntry_map_range _ _ _ _ (by omega : e < r + 1)]
    have hlt : e < r := by
      rcases hreach with hL | ⟨j, hj, c, _, hcd⟩ <;> omega
    simp only [hlt, ↓reduceIte]
    refine hacc.prov_opt (e + 1) (by omega) S ⟨hsub, hcov, ?_⟩
    rcases hreach with hL | ⟨j, hj, c, hc, hcd⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨j, hj, c, hc, by omega⟩
  -- Prove `prov_sound` for `combinePointTable n r tS tk`:
  have hprov_sound : ∀ e ≤ r,
      let ent := getEntry n (combinePointTable n r tS tk).1 e
      ent.1 ≤ n → ent.2.length = ent.1 ∧ (∀ x ∈ ent.2, x < n) ∧
        OpenProv G r dL v R (k + 1) (listToVertSet n ent.2) e := by
    intro e he
    simp only [combinePointTable_fst, getEntry_map_range _ _ _ _ (by omega : e < r + 1)]
    refine foldl_minEntry_prop
      (P := fun ent ↦ ent.1 ≤ n → ent.2.length = ent.1 ∧ (∀ x ∈ ent.2, x < n) ∧
        OpenProv G r dL v R (k + 1) (listToVertSet n ent.2) e)
      (fun off ↦
        let q := e + off
        minEntry (addEntry n (getEntry n tS.1 q) (getEntry n tk.2 q))
                 (addEntry n (getEntry n tS.2 q) (getEntry n tk.1 q)))
      (List.range (r + 1 - e)) (infEntry n)
      (fun h ↦ by simp [infEntry_fst] at h) (fun off hoff ↦ ?_)
    have hoff_lt : off < r + 1 - e := List.mem_range.mp hoff
    have hq_le : e + off ≤ r := by omega
    refine minEntry_mem (P := fun ent ↦ ent.1 ≤ n → ent.2.length = ent.1 ∧
      (∀ x ∈ ent.2, x < n) ∧ OpenProv G r dL v R (k + 1) (listToVertSet n ent.2) e) ?_ ?_
    · intro hsum
      refine addEntry_sound_aux (P := fun S ↦ OpenProv G r dL v R (k + 1) S e)
        (fun h ↦ let x := htS_prov_sound _ hq_le h; ⟨x.1, x.2.1⟩)
        (fun h ↦ let x := htk.need_sound _ hq_le h; ⟨x.1, x.2.1⟩) hsum ?_
      intro h1 h2
      obtain ⟨_, _, hq_lt, hsub1, hcov1, hreach1⟩ := htS_prov_sound _ hq_le h1
      obtain ⟨_, _, hsub2, hcov2⟩ := htk.need_sound _ hq_le h2
      refine ⟨by rw [prefixUnion_succ R hk]; exact Finset.union_subset_union hsub1 hsub2,
        fun i hi w hw ↦ ?_, ?_⟩
      · by_cases hik : i = ik
        · subst hik
          by_cases hgt : e + off < G.dist (v ik) w
          · obtain ⟨c, hc, hcd⟩ := hcov2 w hw hgt
            refine Or.inr ⟨ik, by dsimp [ik]; omega, c,
              Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hc, hsub2 hc⟩, ?_⟩
            simpa [openPathDist] using hcd
          · rcases hreach1 with hL | ⟨j, hj, c, hc, hcd⟩
            · left; dsimp [ik] at *; omega
            · right
              obtain ⟨hcS, hcR⟩ := Finset.mem_inter.mp hc
              refine ⟨j, by omega, c, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hcS, hcR⟩, ?_⟩
              rw [openPathDist_split G v hj rfl c w]
              dsimp [ik] at *; omega
        · have hilt : i.val < k := by
            have : i.val ≠ k := fun h ↦ hik (Fin.ext h)
            omega
          rcases hcov1 i hilt w hw with hL | ⟨j, hj, c, hc, hcd⟩
          · exact Or.inl hL
          · obtain ⟨hcS, hcR⟩ := Finset.mem_inter.mp hc
            exact Or.inr ⟨j, by omega, c,
              Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hcS, hcR⟩, hcd⟩
      · rcases hreach1 with hL | ⟨j, hj, c, hc, hcd⟩
        · exact Or.inl (by omega)
        · obtain ⟨hcS, hcR⟩ := Finset.mem_inter.mp hc
          exact Or.inr ⟨j, by omega, c,
            Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hcS, hcR⟩, by omega⟩
    · intro hsum
      refine addEntry_sound_aux (P := fun S ↦ OpenProv G r dL v R (k + 1) S e)
        (fun h ↦ let x := htS_need_sound _ hq_le h; ⟨x.1, x.2.1⟩)
        (fun h ↦ let x := htk.prov_sound _ hq_le h; ⟨x.1, x.2.1⟩) hsum ?_
      intro h1 h2
      obtain ⟨_, _, hsub1, hcov1⟩ := htS_need_sound _ hq_le h1
      obtain ⟨_, _, hsub2, hcov2, c2, hc2, hd2⟩ := htk.prov_sound _ hq_le h2
      refine ⟨by rw [prefixUnion_succ R hk]; exact Finset.union_subset_union hsub1 hsub2,
        fun i hi w hw ↦ ?_, ?_⟩
      · by_cases hik : i = ik
        · subst hik
          obtain ⟨c, hc, hcd⟩ := hcov2 w hw
          refine Or.inr ⟨ik, by dsimp [ik]; omega, c,
            Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hc, hsub2 hc⟩, ?_⟩
          simpa [openPathDist] using hcd
        · have hilt : i.val < k := by
            have : i.val ≠ k := fun h ↦ hik (Fin.ext h)
            omega
          rcases hcov1 i hilt w hw with hL | hR | ⟨j, hj, c, hc, hcd⟩
          · exact Or.inl hL
          · right
            refine ⟨ik, by dsimp [ik]; omega, c2,
              Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hc2, hsub2 hc2⟩, ?_⟩
            rw [openPathDist_comm, openPathDist_split G v hilt rfl w c2]
            have hc1 : G.dist w (v i) = G.dist (v i) w := G.dist_comm
            have hc2' : G.dist (v ik) c2 = G.dist c2 (v ik) := G.dist_comm
            omega
          · obtain ⟨hcS, hcR⟩ := Finset.mem_inter.mp hc
            exact Or.inr ⟨j, by omega, c,
              Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hcS, hcR⟩, hcd⟩
      · right
        refine ⟨ik, by omega, c2,
          Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hc2, hsub2 hc2⟩, ?_⟩
        omega
  -- Helper: given any `S ⊆ P (k + 1)`, compute minimum distance from `S` (and the free left
  -- source `dL`) to portal `ik`!
  have hprov_opt : ∀ e ≤ r, ∀ S : Finset (Fin n),
      OpenProv G r dL v R (k + 1) S e →
      (getEntry n (combinePointTable n r tS tk).1 e).1 ≤ S.card := by
    intro e he S ⟨hsub, hcov, hreach⟩
    simp only [combinePointTable_fst, getEntry_map_range _ _ _ _ (by omega : e < r + 1)]
    rw [prefixUnion_succ R hk] at hsub
    set S₁ := S ∩ prefixUnion R k
    set S₂ := S ∩ R ik
    have hcardS : S₁.card + S₂.card = S.card :=
      card_inter_add_inter_of_subset_union hdisj_k hsub
    have hScard_le := card_finset_le_n S
    -- Directly inspect the finite set of achieved spare reaches `Q ⊆ Fin (r + 1)`.
    let Q : Finset ℕ :=
      (Finset.range (r + 1)).filter fun q ↦
        (k + 1 + q ≤ dL) ∨
        (∃ j : Fin m, j.val < k ∧ ∃ c ∈ S₁ ∩ R j, G.dist c (v j) + (k - j.val) + q ≤ r) ∨
        (∃ c ∈ S₂, G.dist c (v ik) + q ≤ r)
    have he_mem_Q : e ∈ Q := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rcases hreach with hL | ⟨j, hj, c, hc, hcd⟩
      · exact Or.inl hL
      · obtain ⟨hcS, hcR⟩ := Finset.mem_inter.mp hc
        by_cases hjk : j = ik
        · subst hjk
          right; right
          refine ⟨c, Finset.mem_inter.mpr ⟨hcS, hcR⟩, ?_⟩
          dsimp [ik] at hcd ⊢; omega
        · have hjlt : j.val < k := by
            have : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
            omega
          right; left
          refine ⟨j, hjlt, c, Finset.mem_inter.mpr
            ⟨Finset.mem_inter.mpr ⟨hcS, mem_prefixUnion.mpr ⟨j, hjlt, hcR⟩⟩, hcR⟩, by omega⟩
    obtain ⟨qStar, hqStar_mem, hqStar_max⟩ := Q.exists_max_image id ⟨e, he_mem_Q⟩
    dsimp only [id] at hqStar_max
    have hq_ge : e ≤ qStar := hqStar_max e he_mem_Q
    rw [Finset.mem_filter, Finset.mem_range] at hqStar_mem
    obtain ⟨hq_lt, hq_case⟩ := hqStar_mem
    have hq_le : qStar ≤ r := by omega
    have hno_bigger_L : ∀ q, qStar < q → q ≤ r → ¬ (k + 1 + q ≤ dL) := fun q hgt hqr hL ↦ by
      have : q ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl hL⟩
      have := hqStar_max q this; omega
    have hno_bigger_S1 : ∀ j : Fin m, j.val < k → ∀ c ∈ S₁ ∩ R j,
        r < G.dist c (v j) + (k - j.val) + (qStar + 1) := by
      intro j hj c hc
      by_contra hle
      have hq1 : qStar + 1 ≤ r := by omega
      have : qStar + 1 ∈ Q := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), Or.inr (Or.inl ⟨j, hj, c, hc, by omega⟩)⟩
      have := hqStar_max (qStar + 1) this; omega
    have hno_bigger_S2 : ∀ c ∈ S₂, r < G.dist c (v ik) + (qStar + 1) := by
      intro c hc
      by_contra hle
      have hq1 : qStar + 1 ≤ r := by omega
      have : qStar + 1 ∈ Q := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), Or.inr (Or.inr ⟨c, hc, by omega⟩)⟩
      have := hqStar_max (qStar + 1) this; omega
    have hoff_mem : qStar - e ∈ List.range (r + 1 - e) := List.mem_range.mpr (by omega)
    have hfold := (foldl_minEntry_le (fun off ↦
      let q' := e + off
      minEntry (addEntry n (getEntry n tS.1 q') (getEntry n tk.2 q'))
               (addEntry n (getEntry n tS.2 q') (getEntry n tk.1 q')))
      (List.range (r + 1 - e)) (infEntry n)).2 (qStar - e) hoff_mem
    have hqeq : e + (qStar - e) = qStar := by omega
    rw [hqeq, minEntry_fst] at hfold
    -- Helper: split membership of `c ∈ S ∩ R j` into `j < k` (`S₁`) vs `j = ik` (`S₂`).
    rcases hq_case with hL_star | ⟨jStar, hjStar, cStar, hcStar, hdStar⟩ | ⟨cStar, hcStar, hdStar⟩
    · -- Achieved by left boundary `k + 1 + qStar ≤ dL` (so `tS.prov(qStar)` + `tk.need(qStar)`).
      have h1 : (getEntry n tS.1 qStar).1 ≤ S₁.card := by
        refine htS_prov_opt qStar hq_le S₁ Finset.inter_subset_right ?_ (Or.inl hL_star)
        intro i hi w hw
        rcases hcov i (by omega) w hw with hL | ⟨j, hj, c, hc, hcd⟩
        · exact Or.inl hL
        · obtain ⟨hcS, hcR⟩ := Finset.mem_inter.mp hc
          by_cases hjk : j = ik
          · subst hjk
            rw [openPathDist_comm, openPathDist_split G v hi rfl w c] at hcd
            have hc1 : G.dist w (v i) = G.dist (v i) w := G.dist_comm
            have hc2 : G.dist (v ik) c = G.dist c (v ik) := G.dist_comm
            have hnb := hno_bigger_S2 c (Finset.mem_inter.mpr ⟨hcS, hcR⟩)
            left; omega
          · have hjlt : j.val < k := by
              have : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
              omega
            exact Or.inr ⟨j, hjlt, c, Finset.mem_inter.mpr
              ⟨Finset.mem_inter.mpr ⟨hcS, mem_prefixUnion.mpr ⟨j, hjlt, hcR⟩⟩, hcR⟩, hcd⟩
      have h2 : (getEntry n tk.2 qStar).1 ≤ S₂.card := by
        refine htk.need_opt qStar hq_le S₂ ⟨Finset.inter_subset_right, fun w hw hgt ↦ ?_⟩
        rcases hcov ik (by omega) w hw with hL | ⟨j, hj, c, hc, hcd⟩
        · have hnb : ¬ (k + 1 + (qStar + 1) ≤ dL) := by
            by_cases hq1 : qStar + 1 ≤ r
            · exact hno_bigger_L (qStar + 1) (by omega) hq1
            · omega
          omega
        · obtain ⟨hcS, hcR⟩ := Finset.mem_inter.mp hc
          by_cases hjk : j = ik
          · subst hjk
            simp only [openPathDist, ↓reduceIte] at hcd
            exact ⟨c, Finset.mem_inter.mpr ⟨hcS, hcR⟩, hcd⟩
          · have hjlt : j.val < k := by
              have : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
              omega
            rw [openPathDist_split G v hjlt rfl c w] at hcd
            have hnb := hno_bigger_S1 j hjlt c (Finset.mem_inter.mpr
              ⟨Finset.mem_inter.mpr ⟨hcS, mem_prefixUnion.mpr ⟨j, hjlt, hcR⟩⟩, hcR⟩)
            omega
      exact le_trans hfold (le_trans (min_le_left _ _) (addEntry_fst_le hScard_le (by omega)))
    · -- Achieved by `cStar ∈ S₁ ∩ R jStar` (so `tS.prov(qStar)` + `tk.need(qStar)`).
      have h1 : (getEntry n tS.1 qStar).1 ≤ S₁.card := by
        refine htS_prov_opt qStar hq_le S₁ Finset.inter_subset_right ?_
          (Or.inr ⟨jStar, hjStar, cStar, hcStar, hdStar⟩)
        intro i hi w hw
        rcases hcov i (by omega) w hw with hL | ⟨j, hj, c, hc, hcd⟩
        · exact Or.inl hL
        · obtain ⟨hcS, hcR⟩ := Finset.mem_inter.mp hc
          by_cases hjk : j = ik
          · subst hjk
            rw [openPathDist_comm, openPathDist_split G v hi rfl w c] at hcd
            have hc1 : G.dist w (v i) = G.dist (v i) w := G.dist_comm
            have hc2 : G.dist (v ik) c = G.dist c (v ik) := G.dist_comm
            have hnb := hno_bigger_S2 c (Finset.mem_inter.mpr ⟨hcS, hcR⟩)
            -- `cStar` already covers `w` since `G.dist cStar (v jStar) + (k - jStar) ≤ r - qStar`
            -- and `(k - i) + G.dist (v i) w ≤ qStar`!
            right
            refine ⟨jStar, hjStar, cStar, hcStar, ?_⟩
            unfold openPathDist
            by_cases hjeq : jStar = i
            · subst hjeq
              simp only [↓reduceIte]
              have htri := hconn.dist_triangle (u := cStar) (v := v jStar) (w := w)
              omega
            · simp only [hjeq, ↓reduceIte]
              split_ifs <;> omega
          · have hjlt : j.val < k := by
              have : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
              omega
            exact Or.inr ⟨j, hjlt, c, Finset.mem_inter.mpr
              ⟨Finset.mem_inter.mpr ⟨hcS, mem_prefixUnion.mpr ⟨j, hjlt, hcR⟩⟩, hcR⟩, hcd⟩
      have h2 : (getEntry n tk.2 qStar).1 ≤ S₂.card := by
        refine htk.need_opt qStar hq_le S₂ ⟨Finset.inter_subset_right, fun w hw hgt ↦ ?_⟩
        rcases hcov ik (by omega) w hw with hL | ⟨j, hj, c, hc, hcd⟩
        · have hnb : ¬ (k + 1 + (qStar + 1) ≤ dL) := by
            by_cases hq1 : qStar + 1 ≤ r
            · exact hno_bigger_L (qStar + 1) (by omega) hq1
            · omega
          omega
        · obtain ⟨hcS, hcR⟩ := Finset.mem_inter.mp hc
          by_cases hjk : j = ik
          · subst hjk
            simp only [openPathDist, ↓reduceIte] at hcd
            exact ⟨c, Finset.mem_inter.mpr ⟨hcS, hcR⟩, hcd⟩
          · have hjlt : j.val < k := by
              have : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
              omega
            rw [openPathDist_split G v hjlt rfl c w] at hcd
            have hnb := hno_bigger_S1 j hjlt c (Finset.mem_inter.mpr
              ⟨Finset.mem_inter.mpr ⟨hcS, mem_prefixUnion.mpr ⟨j, hjlt, hcR⟩⟩, hcR⟩)
            omega
      exact le_trans hfold (le_trans (min_le_left _ _) (addEntry_fst_le hScard_le (by omega)))
    · -- Achieved by `cStar ∈ S₂` (so `tS.need(qStar)` + `tk.prov(qStar)`).
      have h1 : (getEntry n tS.2 qStar).1 ≤ S₁.card := by
        refine htS_need_opt qStar hq_le S₁ Finset.inter_subset_right fun i hi w hw ↦ ?_
        rcases hcov i (by omega) w hw with hL | ⟨j, hj, c, hc, hcd⟩
        · exact Or.inl hL
        · obtain ⟨hcS, hcR⟩ := Finset.mem_inter.mp hc
          by_cases hjk : j = ik
          · subst hjk
            rw [openPathDist_comm, openPathDist_split G v hi rfl w c] at hcd
            have hc1 : G.dist w (v i) = G.dist (v i) w := G.dist_comm
            have hc2 : G.dist (v ik) c = G.dist c (v ik) := G.dist_comm
            have hnb := hno_bigger_S2 c (Finset.mem_inter.mpr ⟨hcS, hcR⟩)
            exact Or.inr (Or.inl (by omega))
          · have hjlt : j.val < k := by
              have : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
              omega
            exact Or.inr (Or.inr ⟨j, hjlt, c, Finset.mem_inter.mpr
              ⟨Finset.mem_inter.mpr ⟨hcS, mem_prefixUnion.mpr ⟨j, hjlt, hcR⟩⟩, hcR⟩, hcd⟩)
      have h2 : (getEntry n tk.1 qStar).1 ≤ S₂.card := by
        refine htk.prov_opt qStar hq_le S₂ ⟨Finset.inter_subset_right, fun w hw ↦ ?_,
          ⟨cStar, hcStar, hdStar⟩⟩
        rcases hcov ik (by omega) w hw with hL | ⟨j, hj, c, hc, hcd⟩
        · have hnb : ¬ (k + 1 + (qStar + 1) ≤ dL) := by
            by_cases hq1 : qStar + 1 ≤ r
            · exact hno_bigger_L (qStar + 1) (by omega) hq1
            · omega
          refine ⟨cStar, hcStar, ?_⟩
          have htri := hconn.dist_triangle (u := cStar) (v := v ik) (w := w)
          omega
        · obtain ⟨hcS, hcR⟩ := Finset.mem_inter.mp hc
          by_cases hjk : j = ik
          · subst hjk
            simp only [openPathDist, ↓reduceIte] at hcd
            exact ⟨c, Finset.mem_inter.mpr ⟨hcS, hcR⟩, hcd⟩
          · have hjlt : j.val < k := by
              have : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
              omega
            rw [openPathDist_split G v hjlt rfl c w] at hcd
            have hnb := hno_bigger_S1 j hjlt c (Finset.mem_inter.mpr
              ⟨Finset.mem_inter.mpr ⟨hcS, mem_prefixUnion.mpr ⟨j, hjlt, hcR⟩⟩, hcR⟩)
            refine ⟨cStar, hcStar, ?_⟩
            have htri := hconn.dist_triangle (u := cStar) (v := v ik) (w := w)
            omega
      exact le_trans hfold (le_trans (min_le_right _ _) (addEntry_fst_le hScard_le (by omega)))
  -- Finally prove `need_sound` and `need_opt`:
  refine ⟨by simp [combinePointTable_fst], by simp [combinePointTable_snd], hprov_sound, hprov_opt,
    ?_, ?_⟩
  · intro d hd
    rw [combinePointTable_snd, getEntry_map_range _ _ _ _ (by omega : d < r + 1)]
    refine minEntry_mem (P := fun ent ↦ ent.1 ≤ n → ent.2.length = ent.1 ∧
      (∀ x ∈ ent.2, x < n) ∧ OpenNeed G r dL v R (k + 1) (listToVertSet n ent.2) d) ?_ ?_
    · intro hsum
      refine addEntry_sound_aux (P := fun S ↦ OpenNeed G r dL v R (k + 1) S d)
        (fun h ↦ let x := htS_need_sound d hd h; ⟨x.1, x.2.1⟩)
        (fun h ↦ let x := htk.need_sound d hd h; ⟨x.1, x.2.1⟩) hsum ?_
      intro h1 h2
      obtain ⟨_, _, hsub1, hcov1⟩ := htS_need_sound d hd h1
      obtain ⟨_, _, hsub2, hcov2⟩ := htk.need_sound d hd h2
      refine ⟨by rw [prefixUnion_succ R hk]; exact Finset.union_subset_union hsub1 hsub2,
        fun i hi w hw ↦ ?_⟩
      by_cases hik : i = ik
      · subst hik
        by_cases hgt : d < G.dist (v ik) w
        · obtain ⟨c, hc, hcd⟩ := hcov2 w hw hgt
          refine Or.inr (Or.inr ⟨ik, by omega, c,
            Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hc, hsub2 hc⟩, ?_⟩)
          simpa [openPathDist] using hcd
        · exact Or.inr (Or.inl (by omega))
      · have hilt : i.val < k := by
          have : i.val ≠ k := fun h ↦ hik (Fin.ext h)
          omega
        rcases hcov1 i hilt w hw with hL | hR | ⟨j, hj, c, hc, hcd⟩
        · exact Or.inl hL
        · exact Or.inr (Or.inl (by omega))
        · obtain ⟨hcS, hcR⟩ := Finset.mem_inter.mp hc
          exact Or.inr (Or.inr ⟨j, by omega, c,
            Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hcS, hcR⟩, hcd⟩)
    · intro hle
      obtain ⟨hlen, hltV, hsub, hcov, -⟩ := hprov_sound d hd hle
      refine ⟨hlen, hltV, hsub, fun i hi w hw ↦ ?_⟩
      rcases hcov i hi w hw with hL | hS
      · exact Or.inl hL
      · exact Or.inr (Or.inr hS)
  · intro d hd S ⟨hsub, hcov⟩
    rw [combinePointTable_snd, getEntry_map_range _ _ _ _ (by omega : d < r + 1), minEntry_fst]
    by_cases hreach : (k + 1 + d ≤ dL) ∨
        (∃ j : Fin m, j.val < k + 1 ∧ ∃ c ∈ S ∩ R j, G.dist c (v j) + (k - j.val) + d ≤ r)
    · -- `S` reaches `ik` with spare radius `≥ d`, so `S` actually satisfies `OpenProv (k + 1) S d`!
      have hall : ∀ i : Fin m, i.val < k + 1 → ∀ w ∈ R i,
          (i.val + 1) + G.dist (v i) w ≤ dL ∨
          ∃ j : Fin m, j.val < k + 1 ∧ ∃ c ∈ S ∩ R j, openPathDist G v j i c w ≤ r := by
        intro i hi w hw
        rcases hcov i hi w hw with hL | hR | hS
        · exact Or.inl hL
        · rcases hreach with hLd | ⟨j, hj, c, hc, hcd⟩
          · exact Or.inl (by omega)
          · right
            refine ⟨j, hj, c, hc, ?_⟩
            unfold openPathDist
            by_cases hjeq : j = i
            · subst hjeq
              simp only [↓reduceIte]
              have htri := hconn.dist_triangle (u := c) (v := v j) (w := w)
              omega
            · simp only [hjeq, ↓reduceIte]
              split_ifs <;> omega
        · exact Or.inr hS
      exact le_trans (min_le_right _ _) (hprov_opt d hd S ⟨hsub, hall, hreach⟩)
    · push Not at hreach
      obtain ⟨hL_no, hS_no⟩ := hreach
      rw [prefixUnion_succ R hk] at hsub
      set S₁ := S ∩ prefixUnion R k
      set S₂ := S ∩ R ik
      have hcardS : S₁.card + S₂.card = S.card :=
        card_inter_add_inter_of_subset_union hdisj_k hsub
      have hScard_le := card_finset_le_n S
      have h1 : (getEntry n tS.2 d).1 ≤ S₁.card := by
        refine htS_need_opt d hd S₁ Finset.inter_subset_right fun i hi w hw ↦ ?_
        rcases hcov i (by omega) w hw with hL | hR | ⟨j, hj, c, hc, hcd⟩
        · exact Or.inl hL
        · exact Or.inr (Or.inl (by omega))
        · obtain ⟨hcS, hcR⟩ := Finset.mem_inter.mp hc
          by_cases hjk : j = ik
          · subst hjk
            rw [openPathDist_comm, openPathDist_split G v hi rfl w c] at hcd
            have hc1 : G.dist w (v i) = G.dist (v i) w := G.dist_comm
            have hc2 : G.dist (v ik) c = G.dist c (v ik) := G.dist_comm
            have := hS_no ik (by dsimp [ik]; omega) c (Finset.mem_inter.mpr ⟨hcS, hcR⟩)
            dsimp [ik] at this hcd hc2
            exact Or.inr (Or.inl (by omega))
          · have hjlt : j.val < k := by
              have : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
              omega
            exact Or.inr (Or.inr ⟨j, hjlt, c, Finset.mem_inter.mpr
              ⟨Finset.mem_inter.mpr ⟨hcS, mem_prefixUnion.mpr ⟨j, hjlt, hcR⟩⟩, hcR⟩, hcd⟩)
      have h2 : (getEntry n tk.2 d).1 ≤ S₂.card := by
        refine htk.need_opt d hd S₂ ⟨Finset.inter_subset_right, fun w hw hgt ↦ ?_⟩
        rcases hcov ik (by omega) w hw with hL | hR | ⟨j, hj, c, hc, hcd⟩
        · omega
        · omega
        · obtain ⟨hcS, hcR⟩ := Finset.mem_inter.mp hc
          by_cases hjk : j = ik
          · subst hjk
            simp only [openPathDist, ↓reduceIte] at hcd
            exact ⟨c, Finset.mem_inter.mpr ⟨hcS, hcR⟩, hcd⟩
          · have hjlt : j.val < k := by
              have : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
              omega
            rw [openPathDist_split G v hjlt rfl c w] at hcd
            have := hS_no j (by omega) c hc
            omega
      exact le_trans (min_le_left _ _) (addEntry_fst_le hScard_le (by omega))

/-- Full open-path fold exactness over a list `vs : List ℕ` corresponding to `v : Fin m → Fin n`. -/
private lemma openPathExact_foldl {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {r dL : ℕ} (hdL : dL ≤ r) {m : ℕ} {v : Fin m → Fin n} {R : Fin m → Finset (Fin n)}
    (hdisj : Pairwise fun i j ↦ Disjoint (R i) (R j))
    (hvR : ∀ i, v i ∈ R i)
    {tables : List DPTable}
    (htab : ∀ i : Fin m, TableExact G r (v i) (R i)
      (tables.getD (v i).val (initVertexTable r (v i).val))) :
    ∀ k, k ≤ m →
      OpenPathExact G r dL v R k
        (((List.finRange m).take k).foldl (fun cur i ↦
          combinePointTable n r (shiftEdgeTable n r cur)
            (tables.getD (v i).val (initVertexTable r (v i).val)))
          (dummyBoundaryTable n r dL)) := by
  intro k
  induction k with
  | zero => intro _; simpa using openPathExact_zero G r dL v R
  | succ k ih =>
    intro hk
    have hklt : k < m := by omega
    have htake : (List.finRange m).take (k + 1) =
        (List.finRange m).take k ++ [⟨k, hklt⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact openPathExact_step hconn hdL hdisj hvR hklt (ih (by omega)) (htab ⟨k, hklt⟩)

/-- **Exactness of `peelCycleTable`**: given a leaf cycle `(p, v 0, …, v (m - 1))` with `2 ≤ m`
(cycle length `L = m + 1 ≥ 3`) whose vertex regions `R 0, …, R (m - 1)` are pairwise disjoint,
exact in `tables`, and satisfy the exact cactus-cycle distance formulas for `G.dist p x` and
`G.dist x y`, `peelCycleTable n r vs tables` is exact for `R_C = ⋃ i, R i` viewed from `p`! -/
theorem tableExact_peelCycle {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {r m : ℕ} (hm : 2 ≤ m) {p : Fin n}
    {v : Fin m → Fin n} {R : Fin m → Finset (Fin n)} {vs : List ℕ} {tables : List DPTable}
    (hvs : vs = (List.finRange m).map fun i ↦ (v i).val)
    (hdisj : Pairwise fun i j ↦ Disjoint (R i) (R j))
    (hvR : ∀ i, v i ∈ R i)
    (htab : ∀ i : Fin m, TableExact G r (v i) (R i)
      (tables.getD (v i).val (initVertexTable r (v i).val)))
    (hdist_p : ∀ i : Fin m, ∀ x ∈ R i,
      G.dist p x = min ((i.val + 1) + G.dist (v i) x) ((m - i.val) + G.dist (v i) x))
    (hdist_xy : ∀ i j : Fin m, ∀ x ∈ R i, ∀ y ∈ R j,
      G.dist x y = min (openPathDist G v i j x y) (G.dist x p + G.dist p y)) :
    TableExact G r p (prefixUnion R m) (peelCycleTable n r vs tables) := by
  let revIdx : Fin m → Fin m := fun i ↦ ⟨m - 1 - i.val, by omega⟩
  have hrev_invol : ∀ i : Fin m, revIdx (revIdx i) = i := fun i ↦
    Fin.ext (by dsimp [revIdx]; omega)
  let vRev : Fin m → Fin n := fun i ↦ v (revIdx i)
  let RRev : Fin m → Finset (Fin n) := fun i ↦ R (revIdx i)
  have hdisjRev : Pairwise fun i j ↦ Disjoint (RRev i) (RRev j) := fun i j hij ↦
    hdisj fun h ↦ hij (by rw [← hrev_invol i, ← hrev_invol j, h])
  have hvRRev : ∀ i, vRev i ∈ RRev i := fun i ↦ hvR (revIdx i)
  have htabRev : ∀ i, TableExact G r (vRev i) (RRev i)
      (tables.getD (vRev i).val (initVertexTable r (vRev i).val)) := fun i ↦ htab (revIdx i)
  have hprefRev : prefixUnion RRev m = prefixUnion R m := by
    ext x
    simp only [mem_prefixUnion]
    constructor
    · rintro ⟨i, -, hx⟩; exact ⟨revIdx i, (revIdx i).isLt, hx⟩
    · rintro ⟨i, -, hx⟩
      refine ⟨revIdx i, (revIdx i).isLt, ?_⟩
      simpa [RRev, hrev_invol] using hx
  have hopenRev : ∀ i j : Fin m, ∀ x y : Fin n,
      openPathDist G vRev i j x y = openPathDist G v (revIdx i) (revIdx j) x y := by
    intro i j x y
    unfold openPathDist
    by_cases hij : i = j
    · subst hij; simp
    · have hne : revIdx i ≠ revIdx j := fun h ↦ hij (by rw [← hrev_invol i, ← hrev_invol j, h])
      simp only [hij, hne, ↓reduceIte, vRev, revIdx]
      split_ifs <;> omega
  have hvsRev : vs.reverse = (List.finRange m).map fun i ↦ (vRev i).val := by
    rw [hvs, ← List.map_reverse]
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_map, List.length_reverse, List.length_finRange] at hi1
      simp only [List.getElem_map, List.getElem_reverse, List.getElem_finRange,
        List.length_finRange]
      rfl
  -- Fold evaluation lemma for both `vs` and `vs.reverse`:
  have hrpFwd_exact : ∀ dL ≤ r,
      ∃ acc, runPathTables n r dL vs tables = shiftEdgeTable n r acc ∧
        OpenPathExact G r dL v R m acc := by
    intro dL hdL
    refine ⟨((List.finRange m).take m).foldl (fun cur i ↦
      combinePointTable n r (shiftEdgeTable n r cur)
        (tables.getD (v i).val (initVertexTable r (v i).val)))
      (dummyBoundaryTable n r dL), ?_, openPathExact_foldl hconn hdL hdisj hvR htab m le_rfl⟩
    simp only [runPathTables_eq_foldl, hvs, List.foldl_map, List.take_of_length_le
      (show (List.finRange m).length ≤ m by simp)]
  have hrpRev_exact : ∀ dL ≤ r,
      ∃ acc, runPathTables n r dL vs.reverse tables = shiftEdgeTable n r acc ∧
        OpenPathExact G r dL vRev RRev m acc := by
    intro dL hdL
    refine ⟨((List.finRange m).take m).foldl (fun cur i ↦
      combinePointTable n r (shiftEdgeTable n r cur)
        (tables.getD (vRev i).val (initVertexTable r (vRev i).val)))
      (dummyBoundaryTable n r dL), ?_,
      openPathExact_foldl hconn hdL hdisjRev hvRRev htabRev m le_rfl⟩
    simp only [runPathTables_eq_foldl, hvsRev, List.foldl_map, List.take_of_length_le
      (show (List.finRange m).length ≤ m by simp)]
  -- Helper: key cycle-wrapping soundness for `(runPathTables n r k vs tables).prov[k]` (`k < r`).
  have hrpFwd_prov_sound : ∀ k < r,
      let ent := getEntry n (runPathTables n r k vs tables).1 k
      ent.1 ≤ n → ent.2.length = ent.1 ∧ (∀ x ∈ ent.2, x < n) ∧
        IsProvCover G r p (prefixUnion R m) (listToVertSet n ent.2) k := by
    intro k hk
    obtain ⟨acc, hrp_eq, hacc⟩ := hrpFwd_exact k (by omega)
    rw [hrp_eq]
    simp only [shiftEdgeTable_fst, getEntry_map_range _ _ _ _ (by omega : k < r + 1),
      hk, ↓reduceIte]
    intro hle
    obtain ⟨hlen, hltV, hsub, hcov, hreach⟩ := hacc.prov_sound (k + 1) (by omega) hle
    -- Because `m ≥ 2`, `m + (k + 1) > k`, so the free left boundary CANNOT achieve `k + 1`!
    rcases hreach with hL | ⟨jStar, hjStar, cStar, hcStar, hdStar⟩
    · omega
    · obtain ⟨hcStarS, hcStarR⟩ := Finset.mem_inter.mp hcStar
      have hdist_cStar_p : G.dist cStar p + k ≤ r := by
        have hc1 : G.dist cStar p = G.dist p cStar := G.dist_comm
        have hc2 : G.dist (v jStar) cStar = G.dist cStar (v jStar) := G.dist_comm
        have hdp := hdist_p jStar cStar hcStarR
        omega
      refine ⟨hlen, hltV, hsub, fun w hw ↦ ?_, ⟨cStar, hcStarS, hdist_cStar_p⟩⟩
      obtain ⟨i, hi, hwR⟩ := mem_prefixUnion.mp hw
      rcases hcov i hi w hwR with hLw | ⟨j, hj, c, hc, hcd⟩
      · refine ⟨cStar, hcStarS, ?_⟩
        have htri := hconn.dist_triangle (u := cStar) (v := p) (w := w)
        have hpw := hdist_p i w hwR
        omega
      · obtain ⟨hcS, hcR⟩ := Finset.mem_inter.mp hc
        refine ⟨c, hcS, ?_⟩
        rw [hdist_xy j i c hcR w hwR]
        exact le_trans (min_le_left _ _) hcd
  have hrpRev_prov_sound : ∀ k < r,
      let ent := getEntry n (runPathTables n r k vs.reverse tables).1 k
      ent.1 ≤ n → ent.2.length = ent.1 ∧ (∀ x ∈ ent.2, x < n) ∧
        IsProvCover G r p (prefixUnion R m) (listToVertSet n ent.2) k := by
    intro k hk
    obtain ⟨acc, hrp_eq, hacc⟩ := hrpRev_exact k (by omega)
    rw [hrp_eq]
    simp only [shiftEdgeTable_fst, getEntry_map_range _ _ _ _ (by omega : k < r + 1),
      hk, ↓reduceIte]
    intro hle
    obtain ⟨hlen, hltV, hsub, hcov, hreach⟩ := hacc.prov_sound (k + 1) (by omega) hle
    rcases hreach with hL | ⟨jStar, hjStar, cStar, hcStar, hdStar⟩
    · omega
    · obtain ⟨hcStarS, hcStarR⟩ := Finset.mem_inter.mp hcStar
      have hdist_cStar_p : G.dist cStar p + k ≤ r := by
        have hc1 : G.dist cStar p = G.dist p cStar := G.dist_comm
        have hc2 : G.dist (v (revIdx jStar)) cStar = G.dist cStar (v (revIdx jStar)) := G.dist_comm
        have hdp := hdist_p (revIdx jStar) cStar hcStarR
        have hjlt := jStar.isLt
        dsimp only [vRev, revIdx] at hdStar hdp hc2 ⊢
        omega
      refine ⟨hlen, hltV, hprefRev ▸ hsub, fun w hw ↦ ?_, ⟨cStar, hcStarS, hdist_cStar_p⟩⟩
      obtain ⟨i, hi, hwR⟩ := mem_prefixUnion.mp (hprefRev.symm ▸ hw)
      rcases hcov i hi w hwR with hLw | ⟨j, hj, c, hc, hcd⟩
      · refine ⟨cStar, hcStarS, ?_⟩
        have htri := hconn.dist_triangle (u := cStar) (v := p) (w := w)
        have hpw := hdist_p (revIdx i) w hwR
        dsimp [vRev, revIdx] at hLw hpw
        omega
      · obtain ⟨hcS, hcR⟩ := Finset.mem_inter.mp hc
        refine ⟨c, hcS, ?_⟩
        rw [hdist_xy (revIdx j) (revIdx i) c hcR w hwR, ← hopenRev j i c w]
        exact le_trans (min_le_left _ _) hcd
  -- Prove `prov_sound` for `peelCycleTable`:
  have hprov_sound : ∀ e ≤ r,
      let ent := getEntry n (peelCycleTable n r vs tables).1 e
      ent.1 ≤ n → ent.2.length = ent.1 ∧ (∀ x ∈ ent.2, x < n) ∧
        IsProvCover G r p (prefixUnion R m) (listToVertSet n ent.2) e := by
    intro e he
    simp only [peelCycleTable_fst, getEntry_map_range _ _ _ _ (by omega : e < r + 1)]
    refine foldl_minEntry_prop
      (P := fun ent ↦ ent.1 ≤ n → ent.2.length = ent.1 ∧ (∀ x ∈ ent.2, x < n) ∧
        IsProvCover G r p (prefixUnion R m) (listToVertSet n ent.2) e)
      (fun off ↦
        let k := e + off
        minEntry (getEntry n (((List.range (r + 1)).map
            fun k ↦ runPathTables n r k vs tables).getD k ([], [])).1 k)
          (getEntry n (((List.range (r + 1)).map
            fun k ↦ runPathTables n r k vs.reverse tables).getD k ([], [])).1 k))
      (List.range (r - e)) (infEntry n)
      (fun h ↦ by simp [infEntry_fst] at h) (fun off hoff ↦ ?_)
    have hoff_lt : off < r - e := List.mem_range.mp hoff
    have hk_lt : e + off < r := by omega
    have hget1 : (((List.range (r + 1)).map fun k ↦ runPathTables n r k vs tables).getD
        (e + off) ([], [])) = runPathTables n r (e + off) vs tables := by
      simp [List.getD_eq_getElem?_getD, show e + off < r + 1 by omega]
    have hget2 : (((List.range (r + 1)).map fun k ↦ runPathTables n r k vs.reverse tables).getD
        (e + off) ([], [])) = runPathTables n r (e + off) vs.reverse tables := by
      simp [List.getD_eq_getElem?_getD, show e + off < r + 1 by omega]
    dsimp only
    rw [hget1, hget2]
    refine minEntry_mem (P := fun ent ↦ ent.1 ≤ n → ent.2.length = ent.1 ∧
      (∀ x ∈ ent.2, x < n) ∧ IsProvCover G r p (prefixUnion R m) (listToVertSet n ent.2) e) ?_ ?_
    · intro hle
      obtain ⟨h1, h2, hsub, hcov, c, hc, hd⟩ := hrpFwd_prov_sound (e + off) hk_lt hle
      exact ⟨h1, h2, hsub, hcov, c, hc, by omega⟩
    · intro hle
      obtain ⟨h1, h2, hsub, hcov, c, hc, hd⟩ := hrpRev_prov_sound (e + off) hk_lt hle
      exact ⟨h1, h2, hsub, hcov, c, hc, by omega⟩
  -- Prove `prov_opt` for `peelCycleTable`:
  have hprov_opt : ∀ e ≤ r, ∀ S : Finset (Fin n),
      IsProvCover G r p (prefixUnion R m) S e →
      (getEntry n (peelCycleTable n r vs tables).1 e).1 ≤ S.card := by
    intro e he S ⟨hsub, hcov, c0, hc0, hd0⟩
    simp only [peelCycleTable_fst, getEntry_map_range _ _ _ _ (by omega : e < r + 1)]
    obtain ⟨cStar, hcStar, hmin⟩ := S.exists_min_image (fun c ↦ G.dist c p) ⟨c0, hc0⟩
    have hcdStar : G.dist cStar p ≤ G.dist c0 p := hmin c0 hc0
    obtain ⟨jStar, -, hcStarR⟩ := mem_prefixUnion.mp (hsub hcStar)
    have hdist_cStar_pos : 1 ≤ G.dist cStar p := by
      rw [G.dist_comm, hdist_p jStar cStar hcStarR]
      have := jStar.isLt; omega
    set kStar := r - G.dist cStar p
    have hk_ge : e ≤ kStar := by omega
    have hk_lt : kStar < r := by omega
    have hoff_mem : kStar - e ∈ List.range (r - e) := List.mem_range.mpr (by omega)
    have hfold := (foldl_minEntry_le (fun off ↦
      let k := e + off
      minEntry (getEntry n (((List.range (r + 1)).map
          fun k ↦ runPathTables n r k vs tables).getD k ([], [])).1 k)
        (getEntry n (((List.range (r + 1)).map
          fun k ↦ runPathTables n r k vs.reverse tables).getD k ([], [])).1 k))
      (List.range (r - e)) (infEntry n)).2 (kStar - e) hoff_mem
    have hkeq : e + (kStar - e) = kStar := by omega
    dsimp only at hfold
    rw [hkeq] at hfold
    have hget1 : (((List.range (r + 1)).map fun k ↦ runPathTables n r k vs tables).getD
        kStar ([], [])) = runPathTables n r kStar vs tables := by
      simp [List.getD_eq_getElem?_getD, show kStar < r + 1 by omega]
    have hget2 : (((List.range (r + 1)).map fun k ↦ runPathTables n r k vs.reverse tables).getD
        kStar ([], [])) = runPathTables n r kStar vs.reverse tables := by
      simp [List.getD_eq_getElem?_getD, show kStar < r + 1 by omega]
    rw [hget1, hget2, minEntry_fst] at hfold
    have hp_cStar := hdist_p jStar cStar hcStarR
    have hc1_p : G.dist p cStar = G.dist cStar p := G.dist_comm
    have hc2_p : G.dist (v jStar) cStar = G.dist cStar (v jStar) := G.dist_comm
    rw [hc1_p, hc2_p] at hp_cStar
    -- Split on whether `cStar` achieves `G.dist cStar p` via the right arc or the left arc!
    by_cases hright : (m - jStar.val) + G.dist cStar (v jStar) ≤
        (jStar.val + 1) + G.dist cStar (v jStar)
    · -- Right arc: use `hrpFwd_exact kStar`!
      have hcStar_R : G.dist cStar (v jStar) + (m - 1 - jStar.val) + (kStar + 1) ≤ r := by
        have := jStar.isLt; omega
      obtain ⟨acc, hrp_eq, hacc⟩ := hrpFwd_exact kStar (by omega)
      refine le_trans hfold (le_trans (min_le_left _ _) ?_)
      rw [hrp_eq]
      simp only [shiftEdgeTable_fst, getEntry_map_range _ _ _ _ (by omega : kStar < r + 1),
        hk_lt, ↓reduceIte]
      refine hacc.prov_opt (kStar + 1) (by omega) S ⟨hsub, fun i hi w hw ↦ ?_,
        Or.inr ⟨jStar, jStar.isLt, cStar, Finset.mem_inter.mpr ⟨hcStar, hcStarR⟩, hcStar_R⟩⟩
      obtain ⟨c, hcS, hdcw⟩ := hcov w (mem_prefixUnion.mpr ⟨i, hi, hw⟩)
      obtain ⟨j, hj, hcR⟩ := mem_prefixUnion.mp (hsub hcS)
      rw [hdist_xy j i c hcR w hw] at hdcw
      rcases min_le_iff.mp hdcw with hopen | hwrap
      · exact Or.inr ⟨j, hj, c, Finset.mem_inter.mpr ⟨hcS, hcR⟩, hopen⟩
      · have hle_c := hmin c hcS
        have hpw : G.dist p w ≤ kStar := by omega
        rw [hdist_p i w hw] at hpw
        rcases min_le_iff.mp hpw with hL | hR
        · exact Or.inl hL
        · -- `rightDist w ≤ kStar`, so `cStar` already covers `w` via `openPathDist`!
          right
          refine ⟨jStar, jStar.isLt, cStar, Finset.mem_inter.mpr ⟨hcStar, hcStarR⟩, ?_⟩
          unfold openPathDist
          by_cases hjeq : jStar = i
          · subst hjeq
            simp only [↓reduceIte]
            have htri := hconn.dist_triangle (u := cStar) (v := v jStar) (w := w)
            have := jStar.isLt; omega
          · simp only [hjeq, ↓reduceIte]
            have := jStar.isLt; have := i.isLt
            split_ifs <;> omega
    · -- Left arc: use `hrpRev_exact kStar`!
      have hcStar_L : G.dist cStar (v jStar) + jStar.val + (kStar + 1) ≤ r := by
        have := jStar.isLt; omega
      obtain ⟨acc, hrp_eq, hacc⟩ := hrpRev_exact kStar (by omega)
      refine le_trans hfold (le_trans (min_le_right _ _) ?_)
      rw [hrp_eq]
      simp only [shiftEdgeTable_fst, getEntry_map_range _ _ _ _ (by omega : kStar < r + 1),
        hk_lt, ↓reduceIte]
      have hcStar_R' : G.dist cStar (vRev (revIdx jStar)) + (m - 1 - (revIdx jStar).val) +
          (kStar + 1) ≤ r := by
        dsimp only [vRev]; rw [hrev_invol]; dsimp only [revIdx]; have := jStar.isLt; omega
      refine hacc.prov_opt (kStar + 1) (by omega) S ⟨hprefRev.symm ▸ hsub, fun i hi w hw ↦ ?_,
        Or.inr ⟨revIdx jStar, (revIdx jStar).isLt, cStar,
          Finset.mem_inter.mpr ⟨hcStar, by simpa [RRev, hrev_invol] using hcStarR⟩, hcStar_R'⟩⟩
      obtain ⟨c, hcS, hdcw⟩ := hcov w (mem_prefixUnion.mpr ⟨revIdx i, (revIdx i).isLt, hw⟩)
      obtain ⟨j, hj, hcR⟩ := mem_prefixUnion.mp (hsub hcS)
      rw [hdist_xy j (revIdx i) c hcR w hw] at hdcw
      rcases min_le_iff.mp hdcw with hopen | hwrap
      · right
        refine ⟨revIdx j, (revIdx j).isLt, c,
          Finset.mem_inter.mpr ⟨hcS, by simpa [RRev, hrev_invol] using hcR⟩, ?_⟩
        rw [hopenRev, hrev_invol]
        exact hopen
      · have hle_c := hmin c hcS
        have hpw : G.dist p w ≤ kStar := by omega
        rw [hdist_p (revIdx i) w hw] at hpw
        rcases min_le_iff.mp hpw with hL | hR
        · -- `leftDist w ≤ kStar`, so `cStar` already covers `w` via `openPathDist` on `vRev`!
          right
          refine ⟨revIdx jStar, (revIdx jStar).isLt, cStar,
            Finset.mem_inter.mpr ⟨hcStar, by simpa [RRev, hrev_invol] using hcStarR⟩, ?_⟩
          rw [hopenRev, hrev_invol]
          unfold openPathDist
          by_cases hjeq : jStar = revIdx i
          · simp only [hjeq, ↓reduceIte]
            have htri := hconn.dist_triangle (u := cStar) (v := v (revIdx i)) (w := w)
            rw [hjeq] at hcStar_L
            have := (revIdx i).isLt; omega
          · simp only [hjeq, ↓reduceIte]
            have := jStar.isLt; have := (revIdx i).isLt
            split_ifs <;> omega
        · left
          dsimp [vRev, revIdx] at hR ⊢
          have := i.isLt; omega
  -- Finally prove `need_sound` and `need_opt` for `peelCycleTable`:
  refine ⟨by simp [peelCycleTable_fst], by simp [peelCycleTable_snd], hprov_sound, hprov_opt,
    ?_, ?_⟩
  · intro d hd
    rw [peelCycleTable_snd, getEntry_map_range _ _ _ _ (by omega : d < r + 1)]
    have hget : (((List.range (r + 1)).map fun k ↦ runPathTables n r k vs tables).getD d
        ([], [])) = runPathTables n r d vs tables := by
      simp [List.getD_eq_getElem?_getD, show d < r + 1 by omega]
    rw [hget]
    refine minEntry_mem (P := fun ent ↦ ent.1 ≤ n → ent.2.length = ent.1 ∧
      (∀ x ∈ ent.2, x < n) ∧ IsNeedCover G r p (prefixUnion R m) (listToVertSet n ent.2) d) ?_ ?_
    · obtain ⟨acc, hrp_eq, hacc⟩ := hrpFwd_exact d hd
      rw [hrp_eq]
      simp only [shiftEdgeTable_snd, getEntry_map_range _ _ _ _ (by omega : d < r + 1)]
      split_ifs with hd0
      · subst hd0
        intro hle
        obtain ⟨hlen, hltV, hsub, hcov, -⟩ := hacc.prov_sound 0 (Nat.zero_le r) hle
        refine ⟨hlen, hltV, hsub, fun w hw _ ↦ ?_⟩
        obtain ⟨i, hi, hwR⟩ := mem_prefixUnion.mp hw
        rcases hcov i hi w hwR with hL | ⟨j, hj, c, hc, hcd⟩
        · omega
        · obtain ⟨hcS, hcR⟩ := Finset.mem_inter.mp hc
          refine ⟨c, hcS, ?_⟩
          rw [hdist_xy j i c hcR w hwR]
          exact le_trans (min_le_left _ _) hcd
      · intro hle
        obtain ⟨hlen, hltV, hsub, hcov⟩ := hacc.need_sound (d - 1) (by omega) hle
        refine ⟨hlen, hltV, hsub, fun w hw hgt ↦ ?_⟩
        obtain ⟨i, hi, hwR⟩ := mem_prefixUnion.mp hw
        have hpw := hdist_p i w hwR
        rcases hcov i hi w hwR with hL | hR | ⟨j, hj, c, hc, hcd⟩
        · omega
        · omega
        · obtain ⟨hcS, hcR⟩ := Finset.mem_inter.mp hc
          refine ⟨c, hcS, ?_⟩
          rw [hdist_xy j i c hcR w hwR]
          exact le_trans (min_le_left _ _) hcd
    · intro hle
      obtain ⟨hlen, hltV, hsub, hcov, -⟩ := hprov_sound d hd hle
      exact ⟨hlen, hltV, hsub, fun w hw _ ↦ hcov w hw⟩
  · intro d hd S ⟨hsub, hcov⟩
    rw [peelCycleTable_snd, getEntry_map_range _ _ _ _ (by omega : d < r + 1), minEntry_fst]
    have hget : (((List.range (r + 1)).map fun k ↦ runPathTables n r k vs tables).getD d
        ([], [])) = runPathTables n r d vs tables := by
      simp [List.getD_eq_getElem?_getD, show d < r + 1 by omega]
    rw [hget]
    by_cases hreach : ∃ c ∈ S, G.dist c p + d ≤ r
    · obtain ⟨c0, hc0, hd0⟩ := hreach
      have hall : ∀ w ∈ prefixUnion R m, ∃ c ∈ S, G.dist c w ≤ r := by
        intro w hw
        by_cases hgt : d < G.dist p w
        · exact hcov w hw hgt
        · refine ⟨c0, hc0, ?_⟩
          have htri := hconn.dist_triangle (u := c0) (v := p) (w := w)
          omega
      exact le_trans (min_le_right _ _) (hprov_opt d hd S ⟨hsub, hall, c0, hc0, hd0⟩)
    · push Not at hreach
      obtain ⟨acc, hrp_eq, hacc⟩ := hrpFwd_exact d hd
      refine le_trans (min_le_left _ _) ?_
      rw [hrp_eq]
      simp only [shiftEdgeTable_snd, getEntry_map_range _ _ _ _ (by omega : d < r + 1)]
      split_ifs with hd0
      · subst hd0
        have hall_open : ∀ i : Fin m, i.val < m → ∀ w ∈ R i,
            (i.val + 1) + G.dist (v i) w ≤ 0 ∨
            ∃ j : Fin m, j.val < m ∧ ∃ c ∈ S ∩ R j, openPathDist G v j i c w ≤ r := by
          intro i hi w hw
          have hpw_pos : 0 < G.dist p w := by rw [hdist_p i w hw]; omega
          obtain ⟨c, hcS, hdcw⟩ := hcov w (mem_prefixUnion.mpr ⟨i, hi, hw⟩) hpw_pos
          obtain ⟨j, hj, hcR⟩ := mem_prefixUnion.mp (hsub hcS)
          rw [hdist_xy j i c hcR w hw] at hdcw
          rcases min_le_iff.mp hdcw with hopen | hwrap
          · exact Or.inr ⟨j, hj, c, Finset.mem_inter.mpr ⟨hcS, hcR⟩, hopen⟩
          · have := hreach c hcS; omega
        refine hacc.prov_opt 0 (Nat.zero_le r) S ⟨hsub, hall_open, ?_⟩
        let ilast : Fin m := ⟨m - 1, by omega⟩
        rcases hall_open ilast (by dsimp [ilast]; omega) (v ilast) (hvR ilast) with
          hL | ⟨j, hj, c, hc, hcd⟩
        · omega
        · right
          refine ⟨j, hj, c, hc, ?_⟩
          unfold openPathDist at hcd
          by_cases hjeq : j = ilast
          · subst hjeq
            simp only [↓reduceIte] at hcd
            dsimp [ilast] at *; omega
          · have hle : j.val ≤ ilast.val := by dsimp [ilast]; omega
            simp only [hjeq, ↓reduceIte, hle, SimpleGraph.dist_self, add_zero] at hcd
            dsimp [ilast] at hcd; omega
      · refine hacc.need_opt (d - 1) (by omega) S ⟨hsub, fun i hi w hw ↦ ?_⟩
        by_cases hgt : d < G.dist p w
        · obtain ⟨c, hcS, hdcw⟩ := hcov w (mem_prefixUnion.mpr ⟨i, hi, hw⟩) hgt
          obtain ⟨j, hj, hcR⟩ := mem_prefixUnion.mp (hsub hcS)
          rw [hdist_xy j i c hcR w hw] at hdcw
          rcases min_le_iff.mp hdcw with hopen | hwrap
          · exact Or.inr (Or.inr ⟨j, hj, c, Finset.mem_inter.mpr ⟨hcS, hcR⟩, hopen⟩)
          · have := hreach c hcS; omega
        · rw [hdist_p i w hw] at hgt
          have hle : min ((i.val + 1) + G.dist (v i) w) ((m - i.val) + G.dist (v i) w) ≤ d :=
            by omega
          rcases min_le_iff.mp hle with hL | hR
          · exact Or.inl hL
          · exact Or.inr (Or.inl (by omega))

end CyclePeeling

end DPValidity

end Papers.arxiv_2307_08505

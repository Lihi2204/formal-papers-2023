module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Arag\~ao, Maur\'icio Collares,
   Gabriel Dahia, Jo\~ao Pedro Marciano, "The diameter of randomly twisted hypercubes",
   arXiv:2306.01728 (v2), https://arxiv.org/abs/2306.01728v2 (DOI:
   https://doi.org/10.1016/j.ejc.2024.104078). Original paper copyright (c) 2023-2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2306_01728.Defs

/-!
# Randomly Twisted Hypercubes: Matching Involution, Coordinates, and Subcubes

Matching partners $\eta_k$, largest differing coordinates $\alpha(u, v)$, induced subcube
embeddings, and the quasirandomness event $E_{k, t}$ for Aragão, Collares, Dahia, and Marciano,
*The diameter of randomly twisted hypercubes* (`arXiv:2306.01728v2`,
`main.tex`).

## Main declarations

* **Matching involution $\eta_k$**:
  `Papers.arxiv_2306_01728.flipPartner`, `Papers.arxiv_2306_01728.flipPartner_def`,
  `Papers.arxiv_2306_01728.flipPartner_eq_of_existsUnique`,
  `Papers.arxiv_2306_01728.existsUnique_flipPartner`,
  `Papers.arxiv_2306_01728.flipPartner_twistJoin_last_false`,
  `Papers.arxiv_2306_01728.flipPartner_twistJoin_last_true`,
  `Papers.arxiv_2306_01728.adj_flipPartner`,
  `Papers.arxiv_2306_01728.flipPartner_self`,
  `Papers.arxiv_2306_01728.flipPartner_of_lt`,
  `Papers.arxiv_2306_01728.flipPartner_eq_iff`.
* **Largest differing coordinate $\alpha(u, v)$**:
  `Papers.arxiv_2306_01728.maxDiffCoord`, `Papers.arxiv_2306_01728.maxDiffCoord_def`,
  `Papers.arxiv_2306_01728.maxDiffCoord_self`, `Papers.arxiv_2306_01728.maxDiffCoord_le`,
  `Papers.arxiv_2306_01728.maxDiffCoord_eq_zero_iff`,
  `Papers.arxiv_2306_01728.maxDiffCoord_pos_iff`,
  `Papers.arxiv_2306_01728.maxDiffCoord_comm`,
  `Papers.arxiv_2306_01728.maxDiffCoord_le_iff`,
  `Papers.arxiv_2306_01728.eq_of_maxDiffCoord_le`,
  `Papers.arxiv_2306_01728.ne_of_succ_val_eq_maxDiffCoord`,
  `Papers.arxiv_2306_01728.maxDiffCoord_apply_pred_ne`,
  `Papers.arxiv_2306_01728.maxDiffCoord_eq_iff_of_pos`,
  `Papers.arxiv_2306_01728.maxDiffCoord_eq_succ_iff`,
  `Papers.arxiv_2306_01728.maxDiffCoord_snoc_same`,
  `Papers.arxiv_2306_01728.maxDiffCoord_snoc_false_true`,
  `Papers.arxiv_2306_01728.maxDiffCoord_snoc_true_false`.
* **Subcube embeddings, induced graphs, and quasirandomness event $E_{k, t}$**:
  `Papers.arxiv_2306_01728.subcubeVerts`, `Papers.arxiv_2306_01728.subcubeEmbed`,
  `Papers.arxiv_2306_01728.subcubeProj`, `Papers.arxiv_2306_01728.subcubeGraph`,
  `Papers.arxiv_2306_01728.subcubeIsoInduce`,
  `Papers.arxiv_2306_01728.subcubeGraph_twistJoin_false`,
  `Papers.arxiv_2306_01728.subcubeGraph_twistJoin_true`,
  `Papers.arxiv_2306_01728.subcubeGraph_isTwistedHypercube`,
  `Papers.arxiv_2306_01728.subcubeEmbed_flipPartner`,
  `Papers.arxiv_2306_01728.subcubeGraph_subcubeEmbed`,
  `Papers.arxiv_2306_01728.quasirandomEvent`,
  `Papers.arxiv_2306_01728.mem_quasirandomEvent_iff_of_pos_le`,
  `Papers.arxiv_2306_01728.mem_quasirandomEvent_iff_metricBall`.

## Source correspondence

* `arXiv:2306.01728v2` (`main.tex`, Section 1 & Section 2,
  lines 71–185):
  * Matching neighbours $\eta_k(v)$ (lines 73, 155–161): `Papers.arxiv_2306_01728.flipPartner`,
    `Papers.arxiv_2306_01728.existsUnique_flipPartner`.
  * Largest differing coordinate $\alpha(u, v)$ (lines 163–170):
    `Papers.arxiv_2306_01728.maxDiffCoord`.
  * Induced subcubes and quasirandomness event $E_{k, t}$ (`\label{lem:whp}`, lines 152–153,
    179–184): `Papers.arxiv_2306_01728.subcubeVerts`,
    `Papers.arxiv_2306_01728.subcubeGraph`, `Papers.arxiv_2306_01728.subcubeIsoInduce`,
    `Papers.arxiv_2306_01728.quasirandomEvent`.
-/

public section

namespace Papers.arxiv_2306_01728

open Finset Function SimpleGraph

/-! ### Matching involution $\eta_k$ (`flipPartner`) -/

section FlipPartner

/-- Matching partner $\eta_k(v)$ of vertex `v` in step `k`: the unique neighbor `w` of `v` in `G`
with `w k = !(v k)` and `w j = v j` for all `j > k` (defaulting to `v` if none/non-unique). -/
noncomputable def flipPartner {n : ℕ} (G : SimpleGraph (Fin n → Bool)) (k : Fin n)
    (v : Fin n → Bool) : Fin n → Bool := by
  classical
  exact if h : ∃ w, G.Adj v w ∧ w k = !(v k) ∧ ∀ j : Fin n, k < j → w j = v j then
    Classical.choose h
  else v

/-- Definitional expansion of `Papers.arxiv_2306_01728.flipPartner`. -/
theorem flipPartner_def {n : ℕ} (G : SimpleGraph (Fin n → Bool)) (k : Fin n) (v : Fin n → Bool) :
    flipPartner G k v = by
      classical
      exact if h : ∃ w, G.Adj v w ∧ w k = !(v k) ∧ ∀ j : Fin n, k < j → w j = v j then
        Classical.choose h
      else v := (rfl)

/-- Evaluating `Papers.arxiv_2306_01728.flipPartner` from an `ExistsUnique` witness. -/
theorem flipPartner_eq_of_existsUnique {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    {k : Fin n} {v w : Fin n → Bool}
    (huniq : ∃! z, G.Adj v z ∧ z k = !(v k) ∧ ∀ j : Fin n, k < j → z j = v j)
    (hw : G.Adj v w ∧ w k = !(v k) ∧ ∀ j : Fin n, k < j → w j = v j) :
    flipPartner G k v = w := by
  classical
  have hex : ∃ z, G.Adj v z ∧ z k = !(v k) ∧ ∀ j : Fin n, k < j → z j = v j := ⟨w, hw⟩
  rw [flipPartner_def]
  split_ifs
  · exact huniq.unique (Classical.choose_spec ‹_›) hw

/-- In any twisted hypercube, every `(k, v)` admits a unique matching partner `w`. -/
theorem existsUnique_flipPartner {n : ℕ}
    {G : SimpleGraph (Fin n → Bool)} (hG : SimpleGraph.IsTwistedHypercube G) (k : Fin n)
    (v : Fin n → Bool) :
    ∃! w, G.Adj v w ∧ w k = !(v k) ∧ ∀ j : Fin n, k < j → w j = v j := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    obtain ⟨G₀, G₁, μ, h₀, h₁, rfl⟩ := (PaperLib.SimpleGraph.isTwistedHypercube_succ_iff _).mp hG
    induction k using Fin.lastCases with
    | last =>
      cases hv : v (Fin.last n)
      · have hv' : v = Fin.snoc (Fin.init v) false := (Fin.snoc_init_self v).symm.trans (by rw [hv])
        refine ⟨Fin.snoc (μ (Fin.init v)) true,
          ⟨by rw [hv']; simp, by simp,
            fun j hj ↦ absurd hj (not_lt_of_ge (Fin.le_last j))⟩, ?_⟩
        rintro w ⟨hadj, hwk, _⟩
        have hw1 : w (Fin.last n) = true := by simpa [hv] using hwk
        rw [hv', ← Fin.snoc_init_self w, hw1,
          PaperLib.SimpleGraph.twistJoin_adj_snoc_false_true] at hadj
        rw [← Fin.snoc_init_self w, hw1, hadj]
      · have hv' : v = Fin.snoc (Fin.init v) true := (Fin.snoc_init_self v).symm.trans (by rw [hv])
        refine ⟨Fin.snoc (μ.symm (Fin.init v)) false,
          ⟨by rw [hv']; simp, by simp,
            fun j hj ↦ absurd hj (not_lt_of_ge (Fin.le_last j))⟩, ?_⟩
        rintro w ⟨hadj, hwk, _⟩
        have hw0 : w (Fin.last n) = false := by simpa [hv] using hwk
        rw [hv', ← Fin.snoc_init_self w, hw0,
          PaperLib.SimpleGraph.twistJoin_adj_snoc_true_false] at hadj
        rw [← Fin.snoc_init_self w, hw0, (μ.symm_apply_eq.mpr hadj).symm]
    | cast k₀ =>
      have hklt : k₀.castSucc < Fin.last n := k₀.castSucc_lt_last
      cases hv : v (Fin.last n)
      · have hv' : v = Fin.snoc (Fin.init v) false := (Fin.snoc_init_self v).symm.trans (by rw [hv])
        obtain ⟨y, ⟨hy_adj, hy_k, hy_gt⟩, hy_uniq⟩ := ih h₀ k₀ (Fin.init v)
        refine ⟨Fin.snoc y false, ⟨by rw [hv']; simpa using hy_adj,
          by simp [Fin.init, hy_k], fun j hj ↦ ?_⟩, ?_⟩
        · induction j using Fin.lastCases with
          | last => simpa using hv.symm
          | cast j₀ => simpa [Fin.init] using hy_gt j₀ (Fin.castSucc_lt_castSucc_iff.mp hj)
        · rintro w ⟨hadj, hwk, hwgt⟩
          have hw0 : w (Fin.last n) = false := (hwgt (Fin.last n) hklt).trans hv
          rw [hv', ← Fin.snoc_init_self w, hw0,
            PaperLib.SimpleGraph.twistJoin_adj_snoc_false] at hadj
          have hyw := hy_uniq (Fin.init w) ⟨hadj, by simpa [Fin.init] using hwk, fun j₀ hj₀ ↦ by
            simpa [Fin.init] using hwgt j₀.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj₀)⟩
          rw [← Fin.snoc_init_self w, hw0, hyw]
      · have hv' : v = Fin.snoc (Fin.init v) true := (Fin.snoc_init_self v).symm.trans (by rw [hv])
        obtain ⟨y, ⟨hy_adj, hy_k, hy_gt⟩, hy_uniq⟩ := ih h₁ k₀ (Fin.init v)
        refine ⟨Fin.snoc y true, ⟨by rw [hv']; simpa using hy_adj,
          by simp [Fin.init, hy_k], fun j hj ↦ ?_⟩, ?_⟩
        · induction j using Fin.lastCases with
          | last => simpa using hv.symm
          | cast j₀ => simpa [Fin.init] using hy_gt j₀ (Fin.castSucc_lt_castSucc_iff.mp hj)
        · rintro w ⟨hadj, hwk, hwgt⟩
          have hw1 : w (Fin.last n) = true := (hwgt (Fin.last n) hklt).trans hv
          rw [hv', ← Fin.snoc_init_self w, hw1,
            PaperLib.SimpleGraph.twistJoin_adj_snoc_true] at hadj
          have hyw := hy_uniq (Fin.init w) ⟨hadj, by simpa [Fin.init] using hwk, fun j₀ hj₀ ↦ by
            simpa [Fin.init] using hwgt j₀.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj₀)⟩
          rw [← Fin.snoc_init_self w, hw1, hyw]

/-- At step `Fin.last n`, `flipPartner` sends `(x, false)` to `(μ x, true)`. -/
@[simp] theorem flipPartner_twistJoin_last_false {n : ℕ}
    (G₀ G₁ : SimpleGraph (Fin n → Bool)) (μ : (Fin n → Bool) ≃ (Fin n → Bool))
    (x : Fin n → Bool) :
    flipPartner (SimpleGraph.twistJoin G₀ G₁ μ) (Fin.last n) (Fin.snoc x false) =
      Fin.snoc (μ x) true := by
  refine flipPartner_eq_of_existsUnique ⟨Fin.snoc (μ x) true,
    ⟨by simp, by simp, fun j hj ↦ absurd hj (not_lt_of_ge (Fin.le_last j))⟩, ?_⟩
    ⟨by simp, by simp, fun j hj ↦ absurd hj (not_lt_of_ge (Fin.le_last j))⟩
  rintro w ⟨hadj, hwk, _⟩
  have hw1 : w (Fin.last n) = true := by simpa using hwk
  rw [← Fin.snoc_init_self w, hw1, PaperLib.SimpleGraph.twistJoin_adj_snoc_false_true] at hadj
  rw [← Fin.snoc_init_self w, hw1, hadj]

/-- At step `Fin.last n`, `flipPartner` sends `(x, true)` to `(μ.symm x, false)`. -/
@[simp] theorem flipPartner_twistJoin_last_true {n : ℕ}
    (G₀ G₁ : SimpleGraph (Fin n → Bool)) (μ : (Fin n → Bool) ≃ (Fin n → Bool))
    (x : Fin n → Bool) :
    flipPartner (SimpleGraph.twistJoin G₀ G₁ μ) (Fin.last n) (Fin.snoc x true) =
      Fin.snoc (μ.symm x) false := by
  refine flipPartner_eq_of_existsUnique ⟨Fin.snoc (μ.symm x) false,
    ⟨by simp, by simp, fun j hj ↦ absurd hj (not_lt_of_ge (Fin.le_last j))⟩, ?_⟩
    ⟨by simp, by simp, fun j hj ↦ absurd hj (not_lt_of_ge (Fin.le_last j))⟩
  rintro w ⟨hadj, hwk, _⟩
  have hw0 : w (Fin.last n) = false := by simpa using hwk
  rw [← Fin.snoc_init_self w, hw0, PaperLib.SimpleGraph.twistJoin_adj_snoc_true_false] at hadj
  rw [← Fin.snoc_init_self w, hw0, (μ.symm_apply_eq.mpr hadj).symm]

/-- Adjacency of `v` and `flipPartner G k v` in any twisted hypercube. -/
theorem adj_flipPartner {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    (hG : SimpleGraph.IsTwistedHypercube G) (k : Fin n) (v : Fin n → Bool) :
    G.Adj v (flipPartner G k v) := by
  classical
  have hex := (existsUnique_flipPartner hG k v).exists
  rw [flipPartner_def]; split_ifs; exact (Classical.choose_spec hex).1

/-- Coordinate `k` is negated by `flipPartner G k` in any twisted hypercube. -/
theorem flipPartner_self {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    (hG : SimpleGraph.IsTwistedHypercube G) (k : Fin n) (v : Fin n → Bool) :
    flipPartner G k v k = !(v k) := by
  classical
  have hex := (existsUnique_flipPartner hG k v).exists
  rw [flipPartner_def]; split_ifs; exact (Classical.choose_spec hex).2.1

/-- Coordinates strictly above `k` are preserved by `flipPartner G k` in any twisted hypercube. -/
theorem flipPartner_of_lt {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    (hG : SimpleGraph.IsTwistedHypercube G) {k j : Fin n} (hkj : k < j) (v : Fin n → Bool) :
    flipPartner G k v j = v j := by
  classical
  have hex := (existsUnique_flipPartner hG k v).exists
  rw [flipPartner_def]; split_ifs; exact (Classical.choose_spec hex).2.2 j hkj

/-- Characterization of `flipPartner G k v = w` in any twisted hypercube. -/
theorem flipPartner_eq_iff {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    (hG : SimpleGraph.IsTwistedHypercube G) (k : Fin n) (v w : Fin n → Bool) :
    flipPartner G k v = w ↔ G.Adj v w ∧ w k = !(v k) ∧ ∀ j : Fin n, k < j → w j = v j :=
  ⟨fun h ↦ h ▸ ⟨adj_flipPartner hG k v, flipPartner_self hG k v,
      fun _ hj ↦ flipPartner_of_lt hG hj v⟩,
    fun hw ↦ flipPartner_eq_of_existsUnique (existsUnique_flipPartner hG k v) hw⟩

end FlipPartner

/-! ### Largest differing coordinate $\alpha(u, v)$ (`maxDiffCoord`) -/

section MaxDiffCoord

/-- The `1`-indexed largest differing coordinate $\alpha(u, v)$ between `u, v : Fin n → Bool`,
equal to `0` when `u = v`. -/
noncomputable def maxDiffCoord {n : ℕ} (u v : Fin n → Bool) : ℕ := by
  classical
  exact if h : u = v then 0
  else ((Finset.univ.filter fun j : Fin n ↦ u j ≠ v j).max'
    (by obtain ⟨j, hj⟩ := Function.ne_iff.mp h
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)).1 + 1

/-- Definitional expansion of `Papers.arxiv_2306_01728.maxDiffCoord`. -/
theorem maxDiffCoord_def {n : ℕ} (u v : Fin n → Bool) :
    maxDiffCoord u v = by
      classical
      exact if h : u = v then 0
      else ((Finset.univ.filter fun j : Fin n ↦ u j ≠ v j).max'
        (by obtain ⟨j, hj⟩ := Function.ne_iff.mp h
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)).1 + 1 := (rfl)

/-- `maxDiffCoord u u = 0`. -/
@[simp] theorem maxDiffCoord_self {n : ℕ} (u : Fin n → Bool) : maxDiffCoord u u = 0 := by
  classical simp [maxDiffCoord_def]

/-- `maxDiffCoord u v ≤ n`. -/
theorem maxDiffCoord_le {n : ℕ} (u v : Fin n → Bool) : maxDiffCoord u v ≤ n := by
  classical
  rw [maxDiffCoord_def]; split_ifs with h
  · exact Nat.zero_le n
  · exact ((Finset.univ.filter fun j : Fin n ↦ u j ≠ v j).max' _).isLt

/-- `maxDiffCoord u v = 0 ↔ u = v`. -/
@[simp, grind =] theorem maxDiffCoord_eq_zero_iff {n : ℕ} (u v : Fin n → Bool) :
    maxDiffCoord u v = 0 ↔ u = v := by
  classical
  rw [maxDiffCoord_def]; split_ifs with h <;> simp [h]

/-- `0 < maxDiffCoord u v ↔ u ≠ v`. -/
theorem maxDiffCoord_pos_iff {n : ℕ} (u v : Fin n → Bool) : 0 < maxDiffCoord u v ↔ u ≠ v :=
  Nat.pos_iff_ne_zero.trans (maxDiffCoord_eq_zero_iff u v).not

/-- Symmetry of `maxDiffCoord`. -/
theorem maxDiffCoord_comm {n : ℕ} (u v : Fin n → Bool) :
    maxDiffCoord u v = maxDiffCoord v u := by
  classical
  rw [maxDiffCoord_def, maxDiffCoord_def]
  split_ifs with huv hvu hvu
  · rfl
  · exact absurd huv.symm hvu
  · exact absurd hvu.symm huv
  · congr 3; ext j; simp [ne_comm]

/-- `maxDiffCoord u v ≤ m` holds iff `u` and `v` agree at all coordinates `j ≥ m`. -/
theorem maxDiffCoord_le_iff {n m : ℕ} {u v : Fin n → Bool} :
    maxDiffCoord u v ≤ m ↔ ∀ j : Fin n, m ≤ j.1 → u j = v j := by
  classical
  rw [maxDiffCoord_def]
  split_ifs with h
  · subst h; simp
  · have hs : (Finset.univ.filter fun j : Fin n ↦ u j ≠ v j).Nonempty := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp h
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    constructor
    · intro hle j hj
      by_contra hne
      have hmax : j ≤ (Finset.univ.filter fun j : Fin n ↦ u j ≠ v j).max' hs :=
        Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      have hval : j.1 ≤ ((Finset.univ.filter fun j : Fin n ↦ u j ≠ v j).max' hs).1 := hmax
      omega
    · intro heq
      have hne : u ((Finset.univ.filter fun j : Fin n ↦ u j ≠ v j).max' hs) ≠
          v ((Finset.univ.filter fun j : Fin n ↦ u j ≠ v j).max' hs) :=
        (Finset.mem_filter.mp (Finset.max'_mem _ hs)).2
      have hlt : ((Finset.univ.filter fun j : Fin n ↦ u j ≠ v j).max' hs).1 < m := by
        by_contra hge
        exact hne (heq _ (Nat.le_of_not_lt hge))
      omega

/-- Agreement on coordinates `j ≥ m` deduced from `maxDiffCoord u v ≤ m`. -/
theorem eq_of_maxDiffCoord_le {n m : ℕ} {u v : Fin n → Bool}
    (h : maxDiffCoord u v ≤ m) {j : Fin n} (hj : m ≤ j.1) : u j = v j :=
  maxDiffCoord_le_iff.mp h j hj

/-- Any coordinate `j : Fin n` with `j.1 + 1 = maxDiffCoord u v` satisfies `u j ≠ v j`. -/
theorem ne_of_succ_val_eq_maxDiffCoord {n : ℕ} {u v : Fin n → Bool} {j : Fin n}
    (hj : j.1 + 1 = maxDiffCoord u v) : u j ≠ v j := by
  classical
  have huv : u ≠ v := (maxDiffCoord_pos_iff u v).mp (by omega)
  have hs : (Finset.univ.filter fun j : Fin n ↦ u j ≠ v j).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp huv
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hm : maxDiffCoord u v =
      ((Finset.univ.filter fun j : Fin n ↦ u j ≠ v j).max' hs).1 + 1 := by
    rw [maxDiffCoord_def]
    split_ifs with h
    · exact absurd h huv
    · rfl
  have hfin : j = (Finset.univ.filter fun j : Fin n ↦ u j ≠ v j).max' hs := Fin.ext (by omega)
  rw [hfin]
  exact (Finset.mem_filter.mp (Finset.max'_mem _ hs)).2

/-- When `0 < maxDiffCoord u v`, `u` and `v` disagree at coordinate `maxDiffCoord u v - 1`. -/
theorem maxDiffCoord_apply_pred_ne {n : ℕ} {u v : Fin n → Bool} (h : 0 < maxDiffCoord u v) :
    u ⟨maxDiffCoord u v - 1,
        Nat.lt_of_lt_of_le (Nat.sub_lt h Nat.zero_lt_one) (maxDiffCoord_le u v)⟩ ≠
      v ⟨maxDiffCoord u v - 1,
        Nat.lt_of_lt_of_le (Nat.sub_lt h Nat.zero_lt_one) (maxDiffCoord_le u v)⟩ :=
  ne_of_succ_val_eq_maxDiffCoord (Nat.sub_add_cancel h)

/-- Characterization of `maxDiffCoord u v = m` for `0 < m`. -/
theorem maxDiffCoord_eq_iff_of_pos {n m : ℕ} (hm : 0 < m) {u v : Fin n → Bool} :
    maxDiffCoord u v = m ↔
      (∃ j : Fin n, j.1 + 1 = m ∧ u j ≠ v j) ∧ ∀ j : Fin n, m ≤ j.1 → u j = v j := by
  constructor
  · intro heq
    have hpos : 0 < maxDiffCoord u v := heq ▸ hm
    refine ⟨⟨⟨maxDiffCoord u v - 1,
      Nat.lt_of_lt_of_le (Nat.sub_lt hpos Nat.zero_lt_one) (maxDiffCoord_le u v)⟩,
      Nat.sub_add_cancel hpos |>.trans heq, maxDiffCoord_apply_pred_ne hpos⟩,
      fun j hj ↦ eq_of_maxDiffCoord_le heq.le hj⟩
  · rintro ⟨⟨j, hj1, hjne⟩, hge⟩
    have hle : maxDiffCoord u v ≤ m := maxDiffCoord_le_iff.mpr hge
    have hgt : j.1 < maxDiffCoord u v := by
      by_contra hnot
      exact hjne (eq_of_maxDiffCoord_le (Nat.le_of_not_lt hnot) le_rfl)
    omega

/-- Characterization of `maxDiffCoord u v = j.1 + 1` for `j : Fin n`. -/
theorem maxDiffCoord_eq_succ_iff {n : ℕ} {u v : Fin n → Bool} (j : Fin n) :
    maxDiffCoord u v = j.1 + 1 ↔ u j ≠ v j ∧ ∀ i : Fin n, j < i → u i = v i := by
  rw [maxDiffCoord_eq_iff_of_pos (Nat.succ_pos j.1)]
  refine ⟨fun ⟨⟨j', hj', hne⟩, hge⟩ ↦ ⟨(Fin.ext (by omega) : j' = j) ▸ hne,
      fun i hi ↦ hge i hi⟩,
    fun ⟨hne, hgt⟩ ↦ ⟨⟨j, rfl, hne⟩, fun i hi ↦ hgt i hi⟩⟩

/-- Appending the same bit preserves `maxDiffCoord`. -/
@[simp] theorem maxDiffCoord_snoc_same {n : ℕ} (x y : Fin n → Bool) (b : Bool) :
    maxDiffCoord (Fin.snoc x b) (Fin.snoc y b) = maxDiffCoord x y := by
  have hle : ∀ m : ℕ,
      maxDiffCoord (Fin.snoc x b) (Fin.snoc y b) ≤ m ↔ maxDiffCoord x y ≤ m := by
    intro m; simp only [maxDiffCoord_le_iff]
    exact ⟨fun h j hj ↦ by simpa using h j.castSucc hj,
      fun h j hj ↦ Fin.lastCases (by simp) (fun j₀ ↦ by simpa using h j₀) j hj⟩
  exact le_antisymm ((hle (maxDiffCoord x y)).mpr le_rfl)
    ((hle (maxDiffCoord (Fin.snoc x b) (Fin.snoc y b))).mp le_rfl)

/-- Appending `false` and `true` gives `maxDiffCoord = n + 1`. -/
@[simp] theorem maxDiffCoord_snoc_false_true {n : ℕ} (x y : Fin n → Bool) :
    maxDiffCoord (Fin.snoc x false) (Fin.snoc y true) = n + 1 := by
  refine le_antisymm (maxDiffCoord_le _ _) ?_
  by_contra hnot
  have heq := eq_of_maxDiffCoord_le
    (by omega : maxDiffCoord (Fin.snoc x false) (Fin.snoc y true) ≤ n) (j := Fin.last n) le_rfl
  simp at heq

/-- Appending `true` and `false` gives `maxDiffCoord = n + 1`. -/
@[simp] theorem maxDiffCoord_snoc_true_false {n : ℕ} (x y : Fin n → Bool) :
    maxDiffCoord (Fin.snoc x true) (Fin.snoc y false) = n + 1 := by
  rw [maxDiffCoord_comm, maxDiffCoord_snoc_false_true]

end MaxDiffCoord

/-! ### Subcube embeddings, induced graphs, and quasirandomness event $E_{k, t}$ -/

section Subcubes

/-- The vertex set of the `m`-dimensional subcube containing `u` (fixing `i ≥ m` to `u i`). -/
def subcubeVerts {n : ℕ} (m : ℕ) (u : Fin n → Bool) : Set (Fin n → Bool) :=
  {w | ∀ i : Fin n, m ≤ i.1 → w i = u i}

/-- Definitional expansion of `Papers.arxiv_2306_01728.subcubeVerts`. -/
theorem subcubeVerts_def {n : ℕ} (m : ℕ) (u : Fin n → Bool) :
    subcubeVerts m u = {w | ∀ i : Fin n, m ≤ i.1 → w i = u i} := (rfl)

/-- Membership characterization of `Papers.arxiv_2306_01728.subcubeVerts`. -/
@[simp, grind =] theorem mem_subcubeVerts_iff {n : ℕ} (m : ℕ) (u w : Fin n → Bool) :
    w ∈ subcubeVerts m u ↔ ∀ i : Fin n, m ≤ i.1 → w i = u i := Iff.rfl

/-- Every vertex lies in its own subcube. -/
theorem self_mem_subcubeVerts {n : ℕ} (m : ℕ) (u : Fin n → Bool) : u ∈ subcubeVerts m u :=
  fun _ _ ↦ rfl

/-- Membership in `subcubeVerts m u` is equivalent to `maxDiffCoord w u ≤ m`. -/
theorem mem_subcubeVerts_iff_maxDiffCoord_le {n : ℕ} (m : ℕ) (u w : Fin n → Bool) :
    w ∈ subcubeVerts m u ↔ maxDiffCoord w u ≤ m := maxDiffCoord_le_iff.symm

/-- Two vertices with `maxDiffCoord u v ≤ m` determine the same subcube `subcubeVerts m`. -/
theorem subcubeVerts_eq_of_maxDiffCoord_le {n m : ℕ} {u v : Fin n → Bool}
    (h : maxDiffCoord u v ≤ m) : subcubeVerts m u = subcubeVerts m v := by
  ext w; simp only [mem_subcubeVerts_iff]
  exact ⟨fun hw i hi ↦ (hw i hi).trans (eq_of_maxDiffCoord_le h hi),
    fun hw i hi ↦ (hw i hi).trans (eq_of_maxDiffCoord_le h hi).symm⟩

/-- Canonical embedding of `Fin m → Bool` into `Fin n → Bool` (`m ≤ n`) fixing `i ≥ m` to `u i`. -/
def subcubeEmbed {m n : ℕ} (hmn : m ≤ n) (u : Fin n → Bool) (x : Fin m → Bool) : Fin n → Bool :=
  fun i ↦ Fin.addCases x (fun j : Fin (n - m) ↦ u ⟨m + j.1, by omega⟩)
    (i.cast (Nat.add_sub_of_le hmn).symm)

/-- Value of `subcubeEmbed` on coordinates `< m`. -/
@[simp, grind =] theorem subcubeEmbed_apply_lt {m n : ℕ} (hmn : m ≤ n) (u : Fin n → Bool)
    (x : Fin m → Bool) {i : Fin n} (hi : i.1 < m) :
    subcubeEmbed hmn u x i = x ⟨i.1, hi⟩ := by
  unfold subcubeEmbed Fin.addCases; simp only [Fin.val_cast, hi, ↓reduceDIte]; rfl

/-- Value of `subcubeEmbed` on coordinates `≥ m`. -/
@[simp, grind =] theorem subcubeEmbed_apply_ge {m n : ℕ} (hmn : m ≤ n) (u : Fin n → Bool)
    (x : Fin m → Bool) {i : Fin n} (hi : m ≤ i.1) :
    subcubeEmbed hmn u x i = u i := by
  have hcast : i.cast (Nat.add_sub_of_le hmn).symm = Fin.natAdd m ⟨i.1 - m, by omega⟩ :=
    Fin.ext (by simp [Nat.add_sub_cancel' hi])
  unfold subcubeEmbed; rw [hcast, Fin.addCases_right]
  exact congrArg u (Fin.ext (Nat.add_sub_cancel' hi))

/-- Definitional characterization of `Papers.arxiv_2306_01728.subcubeEmbed`. -/
theorem subcubeEmbed_def {m n : ℕ} (hmn : m ≤ n) (u : Fin n → Bool) (x : Fin m → Bool) :
    subcubeEmbed hmn u x = fun i ↦ if hi : i.1 < m then x ⟨i.1, hi⟩ else u i := by
  ext i; by_cases hi : i.1 < m <;> simp [hi, Nat.not_lt.mp]

/-- `Papers.arxiv_2306_01728.subcubeEmbed` is injective. -/
theorem subcubeEmbed_injective {m n : ℕ} (hmn : m ≤ n) (u : Fin n → Bool) :
    Function.Injective (subcubeEmbed hmn u) := by
  intro x y h; ext i; simpa [i.isLt] using congrFun h (Fin.castLE hmn i)

/-- Every image of `subcubeEmbed hmn u` belongs to `subcubeVerts m u`. -/
theorem subcubeEmbed_mem_subcubeVerts {m n : ℕ} (hmn : m ≤ n) (u : Fin n → Bool)
    (x : Fin m → Bool) : subcubeEmbed hmn u x ∈ subcubeVerts m u :=
  fun _ hi ↦ subcubeEmbed_apply_ge hmn u x hi

/-- The range of `subcubeEmbed hmn u` is `subcubeVerts m u`. -/
theorem range_subcubeEmbed {m n : ℕ} (hmn : m ≤ n) (u : Fin n → Bool) :
    Set.range (subcubeEmbed hmn u) = subcubeVerts m u := by
  ext w
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ subcubeEmbed_mem_subcubeVerts hmn u x, fun hw ↦ ?_⟩
  refine ⟨fun i ↦ w (Fin.castLE hmn i), funext fun i ↦ ?_⟩
  by_cases hi : i.1 < m
  · simp [hi]
  · simp [Nat.not_lt.mp hi, hw i (Nat.not_lt.mp hi)]

/-- `subcubeEmbed` preserves `maxDiffCoord`. -/
@[simp] theorem maxDiffCoord_subcubeEmbed {m n : ℕ} (hmn : m ≤ n) (u : Fin n → Bool)
    (x y : Fin m → Bool) :
    maxDiffCoord (subcubeEmbed hmn u x) (subcubeEmbed hmn u y) = maxDiffCoord x y := by
  have hle : ∀ k : ℕ,
      maxDiffCoord (subcubeEmbed hmn u x) (subcubeEmbed hmn u y) ≤ k ↔ maxDiffCoord x y ≤ k := by
    intro k; simp only [maxDiffCoord_le_iff]
    refine ⟨fun h j hj ↦ by simpa [j.isLt] using h (Fin.castLE hmn j) hj, fun h i hi ↦ ?_⟩
    by_cases hilt : i.1 < m
    · simp only [subcubeEmbed_apply_lt hmn u _ hilt]; exact h ⟨i.1, hilt⟩ hi
    · simp [Nat.not_lt.mp hilt]
  exact le_antisymm ((hle (maxDiffCoord x y)).mpr le_rfl)
    ((hle (maxDiffCoord (subcubeEmbed hmn u x) (subcubeEmbed hmn u y))).mp le_rfl)

/-- Projection onto the first `m` coordinates (`m ≤ n`). -/
def subcubeProj {m n : ℕ} (hmn : m ≤ n) (w : Fin n → Bool) : Fin m → Bool :=
  fun i ↦ w (Fin.castLE hmn i)

/-- Definitional expansion of `Papers.arxiv_2306_01728.subcubeProj`. -/
theorem subcubeProj_def {m n : ℕ} (hmn : m ≤ n) (w : Fin n → Bool) :
    subcubeProj hmn w = fun i ↦ w (Fin.castLE hmn i) := (rfl)

/-- Evaluation of `Papers.arxiv_2306_01728.subcubeProj`. -/
@[simp, grind =] theorem subcubeProj_apply {m n : ℕ} (hmn : m ≤ n) (w : Fin n → Bool) (i : Fin m) :
    subcubeProj hmn w i = w (Fin.castLE hmn i) := (rfl)

/-- `subcubeProj` is a left inverse to `subcubeEmbed`. -/
@[simp] theorem subcubeProj_subcubeEmbed {m n : ℕ} (hmn : m ≤ n) (u : Fin n → Bool)
    (x : Fin m → Bool) : subcubeProj hmn (subcubeEmbed hmn u x) = x := by
  ext i; simp [subcubeProj_apply, i.isLt]

/-- `subcubeEmbed` is a right inverse to `subcubeProj` on `subcubeVerts m u`. -/
theorem subcubeEmbed_subcubeProj_of_mem {m n : ℕ} (hmn : m ≤ n) {u w : Fin n → Bool}
    (hw : w ∈ subcubeVerts m u) : subcubeEmbed hmn u (subcubeProj hmn w) = w := by
  ext i; by_cases hi : i.1 < m
  · simp [hi]
  · simp [Nat.not_lt.mp hi, (hw i (Nat.not_lt.mp hi)).symm]

/-- Full-dimension `subcubeEmbed` is the identity. -/
@[simp] theorem subcubeEmbed_le_self {n : ℕ} (hnn : n ≤ n) (u : Fin n → Bool) :
    subcubeEmbed hnn u = id := by funext x i; simp [i.isLt]

/-- Composing two `subcubeEmbed` maps yields a single `subcubeEmbed`. -/
theorem subcubeEmbed_subcubeEmbed {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    (u : Fin n → Bool) (x : Fin m → Bool) (y : Fin k → Bool) :
    subcubeEmbed hmn u (subcubeEmbed hkm x y) =
      subcubeEmbed (hkm.trans hmn) (subcubeEmbed hmn u x) y := by
  ext i; by_cases hik : i.1 < k
  · have him : i.1 < m := Nat.lt_of_lt_of_le hik hkm; simp [hik, him]
  · have hge_k : k ≤ i.1 := Nat.not_lt.mp hik
    rw [subcubeEmbed_apply_ge (hkm.trans hmn) _ y hge_k]
    by_cases him : i.1 < m
    · rw [subcubeEmbed_apply_lt hmn u _ him, subcubeEmbed_apply_lt hmn u _ him,
        subcubeEmbed_apply_ge hkm x y hge_k]
    · have hge_m : m ≤ i.1 := Nat.not_lt.mp him
      rw [subcubeEmbed_apply_ge hmn u _ hge_m, subcubeEmbed_apply_ge hmn u _ hge_m]

/-- The `m`-dimensional subcube graph induced by `G` on `subcubeVerts m u`. -/
def subcubeGraph {m n : ℕ} (G : SimpleGraph (Fin n → Bool)) (hmn : m ≤ n) (u : Fin n → Bool) :
    SimpleGraph (Fin m → Bool) := G.comap (subcubeEmbed hmn u)

/-- Definitional expansion of `Papers.arxiv_2306_01728.subcubeGraph`. -/
theorem subcubeGraph_def {m n : ℕ} (G : SimpleGraph (Fin n → Bool)) (hmn : m ≤ n)
    (u : Fin n → Bool) : subcubeGraph G hmn u = G.comap (subcubeEmbed hmn u) := (rfl)

/-- Adjacency characterization of `Papers.arxiv_2306_01728.subcubeGraph`. -/
@[simp, grind =] theorem subcubeGraph_adj {m n : ℕ} (G : SimpleGraph (Fin n → Bool)) (hmn : m ≤ n)
    (u : Fin n → Bool) (x y : Fin m → Bool) :
    (subcubeGraph G hmn u).Adj x y ↔ G.Adj (subcubeEmbed hmn u x) (subcubeEmbed hmn u y) := Iff.rfl

/-- Canonical graph isomorphism between `subcubeGraph G hmn u` and `G.induce (subcubeVerts m u)`. -/
def subcubeIsoInduce {m n : ℕ} (G : SimpleGraph (Fin n → Bool)) (hmn : m ≤ n) (u : Fin n → Bool) :
    subcubeGraph G hmn u ≃g G.induce (subcubeVerts m u) where
  toFun x := ⟨subcubeEmbed hmn u x, subcubeEmbed_mem_subcubeVerts hmn u x⟩
  invFun w := subcubeProj hmn w.1
  left_inv x := subcubeProj_subcubeEmbed hmn u x
  right_inv w := Subtype.ext (subcubeEmbed_subcubeProj_of_mem hmn w.2)
  map_rel_iff' := Iff.rfl

/-- Forward application of `Papers.arxiv_2306_01728.subcubeIsoInduce`. -/
@[simp] theorem subcubeIsoInduce_apply {m n : ℕ} (G : SimpleGraph (Fin n → Bool)) (hmn : m ≤ n)
    (u : Fin n → Bool) (x : Fin m → Bool) :
    subcubeIsoInduce G hmn u x = ⟨subcubeEmbed hmn u x, subcubeEmbed_mem_subcubeVerts hmn u x⟩ :=
  (rfl)

/-- Inverse application of `Papers.arxiv_2306_01728.subcubeIsoInduce`. -/
@[simp] theorem subcubeIsoInduce_symm_apply {m n : ℕ} (G : SimpleGraph (Fin n → Bool))
    (hmn : m ≤ n) (u : Fin n → Bool) (w : subcubeVerts m u) :
    (subcubeIsoInduce G hmn u).symm w = subcubeProj hmn w.1 := (rfl)

/-- Full-dimension `subcubeGraph` recovers `G`. -/
@[simp] theorem subcubeGraph_le_self {n : ℕ} (G : SimpleGraph (Fin n → Bool)) (hnn : n ≤ n)
    (u : Fin n → Bool) : subcubeGraph G hnn u = G := by ext x y; simp [subcubeGraph_adj]

private theorem subcubeEmbed_snoc_of_last {m n : ℕ} (hmn : m ≤ n) (hmn' : m ≤ n + 1)
    {u : Fin (n + 1) → Bool} {b : Bool} (hu : u (Fin.last n) = b) (z : Fin m → Bool) :
    subcubeEmbed hmn' u z = Fin.snoc (subcubeEmbed hmn (Fin.init u) z) b := by
  ext i
  induction i using Fin.lastCases with
  | last => rw [Fin.snoc_last, subcubeEmbed_apply_ge hmn' u z (by simp [hmn]), hu]
  | cast i₀ =>
    simp only [Fin.snoc_castSucc]
    by_cases hi : i₀.1 < m
    · simp [hi]
    · simp [Nat.not_lt.mp hi, Fin.init]

/-- Descending one step into the `false`-half of a `SimpleGraph.twistJoin` subcube. -/
theorem subcubeGraph_twistJoin_false {m n : ℕ} (hmn : m ≤ n) (hmn' : m ≤ n + 1)
    (G₀ G₁ : SimpleGraph (Fin n → Bool)) (μ : (Fin n → Bool) ≃ (Fin n → Bool))
    {u : Fin (n + 1) → Bool} (hu : u (Fin.last n) = false) :
    subcubeGraph (SimpleGraph.twistJoin G₀ G₁ μ) hmn' u = subcubeGraph G₀ hmn (Fin.init u) := by
  ext x y; simp only [subcubeGraph_adj, subcubeEmbed_snoc_of_last hmn hmn' hu,
    PaperLib.SimpleGraph.twistJoin_adj_snoc_false]

/-- Descending one step into the `true`-half of a `SimpleGraph.twistJoin` subcube. -/
theorem subcubeGraph_twistJoin_true {m n : ℕ} (hmn : m ≤ n) (hmn' : m ≤ n + 1)
    (G₀ G₁ : SimpleGraph (Fin n → Bool)) (μ : (Fin n → Bool) ≃ (Fin n → Bool))
    {u : Fin (n + 1) → Bool} (hu : u (Fin.last n) = true) :
    subcubeGraph (SimpleGraph.twistJoin G₀ G₁ μ) hmn' u = subcubeGraph G₁ hmn (Fin.init u) := by
  ext x y; simp only [subcubeGraph_adj, subcubeEmbed_snoc_of_last hmn hmn' hu,
    PaperLib.SimpleGraph.twistJoin_adj_snoc_true]

/-- Every subcube of a twisted hypercube is a twisted hypercube. -/
theorem subcubeGraph_isTwistedHypercube {m n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    (hG : SimpleGraph.IsTwistedHypercube G) (hmn : m ≤ n) (u : Fin n → Bool) :
    SimpleGraph.IsTwistedHypercube (subcubeGraph G hmn u) := by
  induction n with
  | zero => obtain rfl : m = 0 := Nat.le_zero.mp hmn; exact isTwistedHypercube_zero _
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rw [subcubeGraph_le_self]; exact hG
    · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
      obtain ⟨G₀, G₁, μ, h₀, h₁, rfl⟩ :=
        (PaperLib.SimpleGraph.isTwistedHypercube_succ_iff _).mp hG
      cases hu : u (Fin.last n)
      · rw [subcubeGraph_twistJoin_false hmn' hmn G₀ G₁ μ hu]
        exact ih h₀ hmn' (Fin.init u)
      · rw [subcubeGraph_twistJoin_true hmn' hmn G₀ G₁ μ hu]
        exact ih h₁ hmn' (Fin.init u)

/-- `flipPartner` inside `subcubeGraph G hmn u` commutes with `subcubeEmbed`. -/
theorem subcubeEmbed_flipPartner {m n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    (hG : SimpleGraph.IsTwistedHypercube G) (hmn : m ≤ n) (u : Fin n → Bool) (k : Fin m)
    (x : Fin m → Bool) :
    subcubeEmbed hmn u (flipPartner (subcubeGraph G hmn u) k x) =
      flipPartner G (Fin.castLE hmn k) (subcubeEmbed hmn u x) := by
  have hsub := subcubeGraph_isTwistedHypercube hG hmn u
  symm
  refine (flipPartner_eq_iff hG (Fin.castLE hmn k) (subcubeEmbed hmn u x) _).mpr ⟨?_, ?_, ?_⟩
  · exact adj_flipPartner hsub k x
  · simp [flipPartner_self hsub]
  · intro j hj
    by_cases hjm : j.1 < m
    · have hj' : k < (⟨j.1, hjm⟩ : Fin m) := hj
      simp [hjm, flipPartner_of_lt hsub hj']
    · simp [Nat.not_lt.mp hjm]

/-- Nested `subcubeGraph` reduction along `subcubeEmbed`. -/
theorem subcubeGraph_subcubeEmbed {k m n : ℕ} (G : SimpleGraph (Fin n → Bool))
    (hkm : k ≤ m) (hmn : m ≤ n) (u : Fin n → Bool) (x : Fin m → Bool) :
    subcubeGraph (subcubeGraph G hmn u) hkm x =
      subcubeGraph G (hkm.trans hmn) (subcubeEmbed hmn u x) := by
  ext y z; simp only [subcubeGraph_adj, subcubeEmbed_subcubeEmbed]

/-- The quasirandomness event $E_{k, t}$ from Lemma `lem:whp` (`main.tex` lines 179–184). -/
def quasirandomEvent (n k t : ℕ) : Set (SimpleGraph (Fin n → Bool)) :=
  {G | ∃ (hk0 : 0 < k) (hkn : k ≤ n), ∀ u v : Fin n → Bool, maxDiffCoord u v = k →
    ∃ w : subcubeVerts (k - 1) u,
      (G.induce (subcubeVerts (k - 1) u)).edist
        ⟨u, self_mem_subcubeVerts (k - 1) u⟩ w ≤ (t : ℕ∞) ∧
      (maxDiffCoord (flipPartner G
          ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk0 Nat.zero_lt_one) hkn⟩ w.1) v : ℝ) ≤
        (k : ℝ) - ((t : ℝ) - 2) * Real.logb 2 k}

/-- Definitional expansion of `Papers.arxiv_2306_01728.quasirandomEvent`. -/
theorem quasirandomEvent_def (n k t : ℕ) :
    quasirandomEvent n k t =
      {G | ∃ (hk0 : 0 < k) (hkn : k ≤ n), ∀ u v : Fin n → Bool, maxDiffCoord u v = k →
        ∃ w : subcubeVerts (k - 1) u,
          (G.induce (subcubeVerts (k - 1) u)).edist
            ⟨u, self_mem_subcubeVerts (k - 1) u⟩ w ≤ (t : ℕ∞) ∧
          (maxDiffCoord (flipPartner G
              ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk0 Nat.zero_lt_one) hkn⟩ w.1) v : ℝ) ≤
            (k : ℝ) - ((t : ℝ) - 2) * Real.logb 2 k} := (rfl)

/-- Membership characterization of `Papers.arxiv_2306_01728.quasirandomEvent`. -/
@[simp, grind =] theorem mem_quasirandomEvent_iff {n k t : ℕ} {G : SimpleGraph (Fin n → Bool)} :
    G ∈ quasirandomEvent n k t ↔
      ∃ (hk0 : 0 < k) (hkn : k ≤ n), ∀ u v : Fin n → Bool, maxDiffCoord u v = k →
        ∃ w : subcubeVerts (k - 1) u,
          (G.induce (subcubeVerts (k - 1) u)).edist
            ⟨u, self_mem_subcubeVerts (k - 1) u⟩ w ≤ (t : ℕ∞) ∧
          (maxDiffCoord (flipPartner G
              ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk0 Nat.zero_lt_one) hkn⟩ w.1) v : ℝ) ≤
            (k : ℝ) - ((t : ℝ) - 2) * Real.logb 2 k := Iff.rfl

/-- Simplified membership characterization of `Papers.arxiv_2306_01728.quasirandomEvent` for
`1 ≤ k ≤ n`. -/
theorem mem_quasirandomEvent_iff_of_pos_le {n k t : ℕ} (hk0 : 0 < k) (hkn : k ≤ n)
    {G : SimpleGraph (Fin n → Bool)} :
    G ∈ quasirandomEvent n k t ↔
      ∀ u v : Fin n → Bool, maxDiffCoord u v = k →
        ∃ w : subcubeVerts (k - 1) u,
          (G.induce (subcubeVerts (k - 1) u)).edist
            ⟨u, self_mem_subcubeVerts (k - 1) u⟩ w ≤ (t : ℕ∞) ∧
          (maxDiffCoord (flipPartner G
              ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk0 Nat.zero_lt_one) hkn⟩ w.1) v : ℝ) ≤
            (k : ℝ) - ((t : ℝ) - 2) * Real.logb 2 k := by
  simp only [mem_quasirandomEvent_iff, hk0, hkn, exists_true_left]

/-- Metric-ball formulation of `Papers.arxiv_2306_01728.quasirandomEvent` via
`SimpleGraph.metricBall`. -/
theorem mem_quasirandomEvent_iff_metricBall {n k t : ℕ} (hk0 : 0 < k) (hkn : k ≤ n)
    {G : SimpleGraph (Fin n → Bool)} :
    G ∈ quasirandomEvent n k t ↔
      ∀ u v : Fin n → Bool, maxDiffCoord u v = k →
        ∃ w ∈ (G.induce (subcubeVerts (k - 1) u)).metricBall
            ⟨u, self_mem_subcubeVerts (k - 1) u⟩ t,
          (maxDiffCoord (flipPartner G
              ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk0 Nat.zero_lt_one) hkn⟩ w.1) v : ℝ) ≤
            (k : ℝ) - ((t : ℝ) - 2) * Real.logb 2 k := by
  simpa [mem_metricBall_iff] using mem_quasirandomEvent_iff_of_pos_le hk0 hkn (G := G)

end Subcubes

end Papers.arxiv_2306_01728

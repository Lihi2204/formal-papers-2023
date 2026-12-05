module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amal S. Alali, Shahbaz Ali, Muhammad Adnan,
   Delfim F. M. Torres, "On Sharp Bounds of Local Fractional Metric Dimension for Certain
   Symmetrical Algebraic Structure Graphs", arXiv:2311.03147 (v1),
   https://arxiv.org/abs/2311.03147, DOI: https://doi.org/10.3390/sym15101911. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03147.Basic
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Toeplitz Graph Families: Theorems 2, 5, and 6 (`arXiv:2311.03147v1`)

This module formalizes Section 3 Theorems 2 (`\label{mt:01}`), 5, and 6 of `arXiv:2311.03147v1`
(Alali–Ali–Adnan–Torres, *Symmetry* 15 (2023), Art. 1911) on `toeplitzGraph`:

1. **Theorem 2 (`T_w⟨1, w - 2⟩`)**: exact value `ldim_f = 1` for odd `w ≥ 3`
   (`theorem2_toeplitz_one_sub_two_odd`), exact closed-form distance formula
   (`toeplitzOneSubTwoDist`, `toeplitzOneSubTwo_dist_eq`), and sharp bounds
   `w / (w - 1) ≤ ldim_f ≤ w / (w - 2)` for even `w ≥ 4`
   (`theorem2_toeplitz_one_sub_two_even`, `theorem2_toeplitz_one_sub_two`).
2. **Theorem 5 (`T_{2p}⟨2, p⟩`)**: closed-form distance for odd `p ≥ 3` (`toeplitzTwoOddDist`,
   `toeplitzTwoOdd_dist_eq`), sharp bounds `2p / (2p - 1) ≤ ldim_f ≤ p / (p - 1)` for all odd
   `p ≥ 3` (`theorem5_toeplitz_two_odd`), and the prime specialization including `p = 2` where
   `T_4⟨2, 2⟩ ≅ K_2 ⊔ K_2` has `ldim_f = 2` (`theorem5_toeplitz_two_prime`).
3. **Theorem 6 (`T_{3p}⟨3, p⟩`)**: connectedness for `4 ≤ p` with `¬ 3 ∣ p`
   (`toeplitz_three_prime_connected`) and `ldim_f = 1` for odd `p ≥ 5` with `¬ 3 ∣ p` and all
   primes `p ≥ 5` (`theorem6_toeplitz_three_odd`, `theorem6_toeplitz_three_prime`).

## Main declarations

* `Papers.«arxiv-2311.03147».theorem2_toeplitz_one_sub_two_odd`
* `Papers.«arxiv-2311.03147».toeplitzOneSubTwoDist`
* `Papers.«arxiv-2311.03147».toeplitzOneSubTwo_dist_eq`
* `Papers.«arxiv-2311.03147».theorem2_toeplitz_one_sub_two_even`
* `Papers.«arxiv-2311.03147».theorem2_toeplitz_one_sub_two`
* `Papers.«arxiv-2311.03147».toeplitzTwoOddDist`
* `Papers.«arxiv-2311.03147».toeplitzTwoOdd_dist_eq`
* `Papers.«arxiv-2311.03147».theorem5_toeplitz_two_odd`
* `Papers.«arxiv-2311.03147».theorem5_toeplitz_two_prime`
* `Papers.«arxiv-2311.03147».toeplitz_three_prime_connected`
* `Papers.«arxiv-2311.03147».theorem6_toeplitz_three_odd`
* `Papers.«arxiv-2311.03147».theorem6_toeplitz_three_prime`
-/

@[expose] public section

namespace Papers.arxiv_2311_03147

/-! ### Shared geodesic and local-resolving helpers -/

section SharedHelpers

private lemma toeplitz_dist_eq_of_symm {w : ℕ} (hw : 0 < w) (S : Set ℕ)
    (d : Fin w → Fin w → ℕ)
    (h0 : ∀ u, d u u = 0)
    (h0_imp : ∀ u v, d u v = 0 → u = v)
    (hlip : ∀ u x v, (toeplitzGraph w S).Adj u x → d u v ≤ d x v + 1)
    (hrev : ∀ u v : Fin w, d ⟨w - 1 - u.val, by omega⟩ ⟨w - 1 - v.val, by omega⟩ = d u v)
    (hstep_lt : ∀ u v : Fin w, u.val < v.val →
      ∃ x : Fin w, (toeplitzGraph w S).Adj u x ∧ d x v + 1 ≤ d u v) :
    (toeplitzGraph w S).Connected ∧
      ∀ u v : Fin w, (toeplitzGraph w S).dist u v = d u v := by
  have hcert := dist_eq_of_geodesic (G := toeplitzGraph w S) d h0 h0_imp hlip fun u v hpos ↦ by
    have hne : u.val ≠ v.val := fun heq ↦ by
      have hu' : u = v := Fin.ext heq
      subst hu'
      exact absurd (h0 u) (Nat.ne_of_gt hpos)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hstep_lt u v hlt
    · have hu := u.isLt
      have hv := v.isLt
      let u' : Fin w := ⟨w - 1 - u.val, by omega⟩
      let v' : Fin w := ⟨w - 1 - v.val, by omega⟩
      obtain ⟨x', hx', hdx'⟩ := hstep_lt u' v' (by dsimp [u', v']; omega)
      have hx'lt := x'.isLt
      let x : Fin w := ⟨w - 1 - x'.val, by omega⟩
      obtain ⟨hne', hmem'⟩ := toeplitzGraph_adj.mp hx'
      have hne'' : w - 1 - u.val ≠ x'.val := Fin.val_ne_of_ne hne'
      have hdist : Nat.dist u.val x.val = Nat.dist u'.val x'.val := by
        unfold Nat.dist; dsimp [u', x]; omega
      have hx : (toeplitzGraph w S).Adj u x :=
        toeplitzGraph_adj.mpr ⟨Fin.ne_of_val_ne (by dsimp [x]; omega), hdist ▸ hmem'⟩
      have h1 : d x' v' = d x v := by
        rw [← hrev x v]; congr 1; exact Fin.ext (by dsimp [x]; omega)
      rw [h1, hrev u v] at hdx'
      exact ⟨x, hx, hdx'⟩
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  exact ⟨SimpleGraph.Connected.mk hcert.1, hcert.2⟩

private lemma localFracMetricDim_le_card_div_sub_two {w : ℕ} (hw : 3 ≤ w)
    {G : SimpleGraph (Fin w)} (hconn : G.Connected) (hadj : ∃ u v : Fin w, G.Adj u v)
    (d : Fin w → Fin w → ℕ) (hdist : ∀ u v : Fin w, G.dist u v = d u v)
    (hunres : ∀ u v : Fin w, u.val < v.val → G.Adj u v →
      ∃ x₁ x₂ : Fin w, ∀ x : Fin w, d x u = d x v → x = x₁ ∨ x = x₂) :
    G.localFracMetricDim ≤ (w : ℝ) / ((w - 2 : ℕ) : ℝ) := by
  classical
  have hcard_le : ∀ e : G.edgeSet, w - 2 ≤ G.localResolvingCard e.1 := by
    intro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp hs
      obtain ⟨x₁, x₂, hsub⟩ : ∃ x₁ x₂ : Fin w,
          ∀ x : Fin w, G.dist x u = G.dist x v → x = x₁ ∨ x = x₂ := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv.ne) with hlt | hgt
        · obtain ⟨x₁, x₂, hs⟩ := hunres u v hlt huv
          exact ⟨x₁, x₂, fun x hx ↦ hs x (by rwa [← hdist x u, ← hdist x v])⟩
        · obtain ⟨x₁, x₂, hs⟩ := hunres v u hgt huv.symm
          exact ⟨x₁, x₂, fun x hx ↦ hs x (by rwa [← hdist x v, ← hdist x u, eq_comm])⟩
      let unres : Finset (Fin w) := Finset.univ.filter fun x : Fin w ↦ G.dist x u = G.dist x v
      have hfin : G.localResolvingFinset s(u, v) = Finset.univ \ unres := by
        ext x
        simp only [SimpleGraph.mem_localResolvingFinset_iff,
          SimpleGraph.edgeLocalResolvingNeighborhood_mk,
          hconn.mem_localResolvingNeighborhood_iff_dist, Finset.mem_sdiff, Finset.mem_univ,
          true_and, Finset.mem_filter, unres]
      have hsub_fin : unres ⊆ ({x₁, x₂} : Finset (Fin w)) := fun x hx ↦ by
        simp only [unres, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simpa [Finset.mem_insert, Finset.mem_singleton] using hsub x hx
      have hunres_le : unres.card ≤ 2 := (Finset.card_le_card hsub_fin).trans Finset.card_le_two
      rw [SimpleGraph.localResolvingCard_def, hfin, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin]
      omega
  have hℓ : w - 2 ≤ G.minLocalResolvingCard := by
    obtain ⟨u, v, huv⟩ := hadj
    refine le_csInf ⟨_, ⟨⟨s(u, v), huv⟩, rfl⟩⟩ ?_
    rintro k ⟨e, rfl⟩
    exact hcard_le e
  have hbound := G.localFracMetricDim_le_card_div_minLocalResolvingCard hadj
  rw [Fintype.card_fin] at hbound
  have hden_pos : (0 : ℝ) < ((w - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < w - 2)
  have hden_le : ((w - 2 : ℕ) : ℝ) ≤ (G.minLocalResolvingCard : ℝ) := by exact_mod_cast hℓ
  exact hbound.trans (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le)

end SharedHelpers

/-! ### 1. Theorem 2 (`\label{mt:01}`): `T_w⟨1, w - 2⟩` -/

section TheoremTwo

/-- **Theorem 2, odd case** (`\label{mt:01}`): for every odd `w ≥ 3`,
`ldim_f(T_w⟨1, w - 2⟩) = 1`. -/
theorem theorem2_toeplitz_one_sub_two_odd {w : ℕ} (hw : 3 ≤ w) (hodd : Odd w) :
    (toeplitzGraph w ({1, w - 2} : Set ℕ)).localFracMetricDim = 1 := by
  let G := toeplitzGraph w ({1, w - 2} : Set ℕ)
  have hconn : G.Connected := toeplitzGraph_connected_of_one_mem (by omega) (by simp)
  have hbip : G.IsBipartite := by
    refine toeplitzGraph_isBipartite_of_forall_odd fun d hd ↦ ?_
    rcases hd with rfl | rfl
    · decide
    · obtain ⟨k, rfl⟩ := hodd
      omega
  have hcard : 2 ≤ Fintype.card (Fin w) := by simpa using (by omega : 2 ≤ w)
  exact (lemma1_bipartite_iff hconn hcard).mpr hbip

/-- Closed-form shortest-path distance certificate for `T_w⟨1, w - 2⟩` (`4 ≤ w`). -/
def toeplitzOneSubTwoDist (w : ℕ) (u v : Fin w) : ℕ :=
  let a := min u.val v.val
  let b := max u.val v.val
  min (b - a) (min (a + 1 + Nat.dist b (w - 2)) (Nat.dist a 1 + 1 + (w - 1 - b)))

/-- Definitional expansion of `toeplitzOneSubTwoDist`. -/
theorem toeplitzOneSubTwoDist_def (w : ℕ) (u v : Fin w) :
    toeplitzOneSubTwoDist w u v =
      let a := min u.val v.val
      let b := max u.val v.val
      min (b - a) (min (a + 1 + Nat.dist b (w - 2)) (Nat.dist a 1 + 1 + (w - 1 - b))) := rfl

private lemma toeplitzOneSubTwoDist_comm (w : ℕ) (u v : Fin w) :
    toeplitzOneSubTwoDist w u v = toeplitzOneSubTwoDist w v u := by
  simp [toeplitzOneSubTwoDist, min_comm, max_comm]

private lemma toeplitzOneSubTwoDist_of_le {w : ℕ} {u v : Fin w} (hle : u.val ≤ v.val) :
    toeplitzOneSubTwoDist w u v =
      min (v.val - u.val) (min (u.val + 1 + Nat.dist v.val (w - 2))
        (Nat.dist u.val 1 + 1 + (w - 1 - v.val))) := by
  simp [toeplitzOneSubTwoDist, min_eq_left hle, max_eq_right hle]

private lemma toeplitzOneSubTwoDist_rev {w : ℕ} (hw : 4 ≤ w) (u v : Fin w) :
    toeplitzOneSubTwoDist w ⟨w - 1 - u.val, by omega⟩ ⟨w - 1 - v.val, by omega⟩ =
      toeplitzOneSubTwoDist w u v := by
  wlog huv : u.val ≤ v.val generalizing u v
  · rw [toeplitzOneSubTwoDist_comm _ ⟨w - 1 - u.val, _⟩, toeplitzOneSubTwoDist_comm _ u v]
    exact this v u (Nat.le_of_not_ge huv)
  have hu := u.isLt
  have hv := v.isLt
  rw [toeplitzOneSubTwoDist_comm _ ⟨w - 1 - u.val, by omega⟩,
    toeplitzOneSubTwoDist_of_le (by dsimp; omega), toeplitzOneSubTwoDist_of_le huv]
  dsimp only
  have ht1 : w - 1 - u.val - (w - 1 - v.val) = v.val - u.val := by omega
  have ht2 : w - 1 - v.val + 1 + Nat.dist (w - 1 - u.val) (w - 2) =
      Nat.dist u.val 1 + 1 + (w - 1 - v.val) := by
    unfold Nat.dist; omega
  have ht3 : Nat.dist (w - 1 - v.val) 1 + 1 + (w - 1 - (w - 1 - u.val)) =
      u.val + 1 + Nat.dist v.val (w - 2) := by
    unfold Nat.dist; omega
  rw [ht1, ht2, ht3, min_comm (Nat.dist u.val 1 + 1 + (w - 1 - v.val))]

private lemma tOneSubTwo_lip_zero_sub_two {w : ℕ} (hw : 4 ≤ w) (u x v : Fin w)
    (hux : (u.val = 0 ∧ x.val = w - 2) ∨ (u.val = w - 2 ∧ x.val = 0)) :
    toeplitzOneSubTwoDist w u v ≤ toeplitzOneSubTwoDist w x v + 1 := by
  have hv := v.isLt
  rcases hux with ⟨hu0, hx2⟩ | ⟨hu2, hx0⟩ <;>
    rcases (by omega : v.val ≤ w - 2 ∨ v.val = w - 1) with hvw | hvw
  · rw [toeplitzOneSubTwoDist_of_le (by omega), toeplitzOneSubTwoDist_comm _ x v,
      toeplitzOneSubTwoDist_of_le (by omega), hu0, hx2]; unfold Nat.dist; omega
  · rw [toeplitzOneSubTwoDist_of_le (by omega), toeplitzOneSubTwoDist_of_le (by omega),
      hu0, hx2, hvw]; unfold Nat.dist; omega
  · rw [toeplitzOneSubTwoDist_comm _ u v, toeplitzOneSubTwoDist_of_le (by omega),
      toeplitzOneSubTwoDist_of_le (by omega), hu2, hx0]; unfold Nat.dist; omega
  · rw [toeplitzOneSubTwoDist_of_le (by omega), toeplitzOneSubTwoDist_of_le (by omega),
      hu2, hx0, hvw]; unfold Nat.dist; omega

private lemma toeplitzOneSubTwoDist_lip {w : ℕ} (hw : 4 ≤ w) (u x v : Fin w)
    (hux : (toeplitzGraph w ({1, w - 2} : Set ℕ)).Adj u x) :
    toeplitzOneSubTwoDist w u v ≤ toeplitzOneSubTwoDist w x v + 1 := by
  have hu := u.isLt; have hx := x.isLt; have hv := v.isLt
  obtain ⟨_, hmem⟩ := toeplitzGraph_adj.mp hux
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h1 | h2
  · unfold toeplitzOneSubTwoDist
    dsimp only
    have l1 : max u.val v.val - min u.val v.val ≤ max x.val v.val - min x.val v.val + 1 := by
      unfold Nat.dist at h1; omega
    have l2 : min u.val v.val + 1 + Nat.dist (max u.val v.val) (w - 2) ≤
        min x.val v.val + 1 + Nat.dist (max x.val v.val) (w - 2) + 1 := by
      unfold Nat.dist at h1 ⊢; omega
    have l3 : Nat.dist (min u.val v.val) 1 + 1 + (w - 1 - max u.val v.val) ≤
        Nat.dist (min x.val v.val) 1 + 1 + (w - 1 - max x.val v.val) + 1 := by
      unfold Nat.dist at h1 ⊢; omega
    omega
  · have hcases : (u.val = 0 ∧ x.val = w - 2) ∨ (u.val = w - 2 ∧ x.val = 0) ∨
        (u.val = 1 ∧ x.val = w - 1) ∨ (u.val = w - 1 ∧ x.val = 1) := by
      unfold Nat.dist at h2; omega
    rcases hcases with ⟨hu0, hx2⟩ | ⟨hu2, hx0⟩ | ⟨_, _⟩ | ⟨_, _⟩
    · exact tOneSubTwo_lip_zero_sub_two hw u x v (Or.inl ⟨hu0, hx2⟩)
    · exact tOneSubTwo_lip_zero_sub_two hw u x v (Or.inr ⟨hu2, hx0⟩)
    · rw [← toeplitzOneSubTwoDist_rev hw u v, ← toeplitzOneSubTwoDist_rev hw x v]
      exact tOneSubTwo_lip_zero_sub_two hw _ _ _ (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)
    · rw [← toeplitzOneSubTwoDist_rev hw u v, ← toeplitzOneSubTwoDist_rev hw x v]
      exact tOneSubTwo_lip_zero_sub_two hw _ _ _ (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)

private lemma toeplitzOneSubTwoDist_step_lt {w : ℕ} (hw : 4 ≤ w) (u v : Fin w)
    (huv : u.val < v.val) :
    ∃ x : Fin w, (toeplitzGraph w ({1, w - 2} : Set ℕ)).Adj u x ∧
      toeplitzOneSubTwoDist w x v + 1 ≤ toeplitzOneSubTwoDist w u v := by
  have hu := u.isLt; have hv := v.isLt
  let t1 := v.val - u.val
  let t2 := u.val + 1 + Nat.dist v.val (w - 2)
  let t3 := Nat.dist u.val 1 + 1 + (w - 1 - v.val)
  have hd_eq : toeplitzOneSubTwoDist w u v = min t1 (min t2 t3) :=
    toeplitzOneSubTwoDist_of_le huv.le
  rcases min_cases t1 (min t2 t3) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · refine ⟨⟨u.val + 1, by omega⟩,
      toeplitzGraph_adj_of_add (d := 1) (by omega) (by simp) rfl, ?_⟩
    have hle1 : toeplitzOneSubTwoDist w ⟨u.val + 1, by omega⟩ v ≤ v.val - (u.val + 1) := by
      rw [toeplitzOneSubTwoDist_of_le (by dsimp; omega)]; exact min_le_left _ _
    rw [hd_eq, hmin]; dsimp only [t1]; omega
  · rcases min_cases t2 t3 with ⟨hmin2, _⟩ | ⟨hmin2, _⟩
    · by_cases hu0 : u.val = 0
      · refine ⟨⟨w - 2, by omega⟩,
          toeplitzGraph_adj_of_add (d := w - 2) (by omega) (by simp) (by dsimp; omega), ?_⟩
        have hle1 : toeplitzOneSubTwoDist w ⟨w - 2, by omega⟩ v ≤ Nat.dist v.val (w - 2) := by
          rw [Nat.dist_comm]; unfold toeplitzOneSubTwoDist; dsimp only
          rw [← Nat.dist_eq_max_sub_min]; exact min_le_left _ _
        rw [hd_eq, hmin, hmin2]; dsimp only [t2]; rw [hu0]; omega
      · refine ⟨⟨u.val - 1, by omega⟩,
          toeplitzGraph_adj_of_sub (d := 1) (by omega) (by simp) (by dsimp; omega), ?_⟩
        have hle2 : toeplitzOneSubTwoDist w ⟨u.val - 1, by omega⟩ v ≤
            (u.val - 1) + 1 + Nat.dist v.val (w - 2) := by
          rw [toeplitzOneSubTwoDist_of_le (by dsimp; omega)]
          exact (min_le_right _ _).trans (min_le_left _ _)
        rw [hd_eq, hmin, hmin2]; dsimp only [t2]; omega
    · by_cases hu0 : u.val = 0
      · refine ⟨⟨1, by omega⟩,
          toeplitzGraph_adj_of_add (d := 1) (by omega) (by simp) (by dsimp; omega), ?_⟩
        have hle3 : toeplitzOneSubTwoDist w ⟨1, by omega⟩ v ≤
            Nat.dist 1 1 + 1 + (w - 1 - v.val) := by
          rw [toeplitzOneSubTwoDist_of_le (by dsimp; omega)]
          exact (min_le_right _ _).trans (min_le_right _ _)
        rw [hd_eq, hmin, hmin2]; dsimp only [t3]; rw [hu0]; unfold Nat.dist at hle3 ⊢; omega
      · by_cases hu1 : u.val = 1
        · refine ⟨⟨w - 1, by omega⟩,
            toeplitzGraph_adj_of_add (d := w - 2) (by omega) (by simp) (by dsimp; omega), ?_⟩
          have hle1 : toeplitzOneSubTwoDist w ⟨w - 1, by omega⟩ v ≤ (w - 1) - v.val := by
            rw [toeplitzOneSubTwoDist_comm, toeplitzOneSubTwoDist_of_le (by dsimp; omega)]
            exact min_le_left _ _
          rw [hd_eq, hmin, hmin2]; dsimp only [t3]; rw [hu1, Nat.dist_self]; omega
        · refine ⟨⟨u.val - 1, by omega⟩,
            toeplitzGraph_adj_of_sub (d := 1) (by omega) (by simp) (by dsimp; omega), ?_⟩
          have hle3 : toeplitzOneSubTwoDist w ⟨u.val - 1, by omega⟩ v ≤
              Nat.dist (u.val - 1) 1 + 1 + (w - 1 - v.val) := by
            rw [toeplitzOneSubTwoDist_of_le (by dsimp; omega)]
            exact (min_le_right _ _).trans (min_le_right _ _)
          rw [hd_eq, hmin, hmin2]; dsimp only [t3]; unfold Nat.dist at hle3 ⊢; omega

/-- Exact closed-form distance and connectedness for `T_w⟨1, w - 2⟩` (`4 ≤ w`). -/
theorem toeplitzOneSubTwo_dist_eq {w : ℕ} (hw : 4 ≤ w) :
    (toeplitzGraph w ({1, w - 2} : Set ℕ)).Connected ∧
      ∀ u v : Fin w, (toeplitzGraph w ({1, w - 2} : Set ℕ)).dist u v =
        toeplitzOneSubTwoDist w u v :=
  toeplitz_dist_eq_of_symm (by omega) ({1, w - 2} : Set ℕ) (toeplitzOneSubTwoDist w)
    (fun u ↦ by simp [toeplitzOneSubTwoDist])
    (fun u v h0 ↦ by
      unfold toeplitzOneSubTwoDist at h0; dsimp only at h0
      have hba : max u.val v.val - min u.val v.val = 0 := by omega
      exact Fin.ext (by omega))
    (toeplitzOneSubTwoDist_lip hw)
    (toeplitzOneSubTwoDist_rev hw)
    (toeplitzOneSubTwoDist_step_lt hw)

private lemma tOneSubTwo_unres_mid {m : ℕ} (hm : 2 ≤ m) (u v : Fin (2 * m))
    (huv : v.val = u.val + 1) (hum : u.val = m - 1) (x : Fin (2 * m))
    (hx : toeplitzOneSubTwoDist (2 * m) x u = toeplitzOneSubTwoDist (2 * m) x v) :
    x.val = 0 ∨ x.val = 2 * m - 1 := by
  have hxlt := x.isLt
  rcases (by omega : x.val ≤ u.val ∨ v.val ≤ x.val) with hxu | hvx
  · rw [toeplitzOneSubTwoDist_of_le hxu, toeplitzOneSubTwoDist_of_le (by omega),
      Nat.dist_eq_sub_of_le (by omega : u.val ≤ 2 * m - 2),
      Nat.dist_eq_sub_of_le (by omega : v.val ≤ 2 * m - 2)] at hx
    rcases (by omega : x.val = 0 ∨ 1 ≤ x.val) with hx0 | hx1
    · exact Or.inl hx0
    · rw [Nat.dist_eq_sub_of_le_right hx1] at hx; omega
  · rcases (by omega : x.val ≤ 2 * m - 2 ∨ x.val = 2 * m - 1) with hx2 | hx2
    · rw [toeplitzOneSubTwoDist_comm _ x u, toeplitzOneSubTwoDist_comm _ x v,
        toeplitzOneSubTwoDist_of_le (by omega), toeplitzOneSubTwoDist_of_le hvx,
        Nat.dist_eq_sub_of_le hx2,
        Nat.dist_eq_sub_of_le_right (by omega : 1 ≤ u.val),
        Nat.dist_eq_sub_of_le_right (by omega : 1 ≤ v.val)] at hx
      omega
    · exact Or.inr hx2

private lemma tOneSubTwo_unres_lt_mid {m : ℕ} (hm : 2 ≤ m) (u v : Fin (2 * m))
    (huv : v.val = u.val + 1) (hlt : u.val < m - 1) (x : Fin (2 * m))
    (hx : toeplitzOneSubTwoDist (2 * m) x u = toeplitzOneSubTwoDist (2 * m) x v) :
    x.val = m + u.val := by
  have hxlt := x.isLt
  rcases (by omega : x.val ≤ u.val ∨ v.val ≤ x.val) with hxu | hvx
  · exfalso
    have hle : toeplitzOneSubTwoDist (2 * m) x u ≤ u.val - x.val := by
      rw [toeplitzOneSubTwoDist_of_le hxu]; exact min_le_left _ _
    have hgt : u.val - x.val < toeplitzOneSubTwoDist (2 * m) x v := by
      rw [toeplitzOneSubTwoDist_of_le (by omega)]
      refine lt_min (by omega) (lt_min ?_ (by omega))
      rw [Nat.dist_eq_sub_of_le (by omega : v.val ≤ 2 * m - 2)]; omega
    omega
  · rcases (by omega : x.val ≤ 2 * m - 2 ∨ x.val = 2 * m - 1) with hx2 | hx2
    · rw [toeplitzOneSubTwoDist_comm _ x u, toeplitzOneSubTwoDist_comm _ x v,
        toeplitzOneSubTwoDist_of_le (by omega), toeplitzOneSubTwoDist_of_le hvx,
        Nat.dist_eq_sub_of_le hx2] at hx
      rcases (by omega : u.val = 0 ∨ 1 ≤ u.val) with hu0 | hu1
      · rw [hu0, huv, hu0, Nat.dist_zero_left, Nat.dist_self] at hx; omega
      · rw [Nat.dist_eq_sub_of_le_right hu1,
          Nat.dist_eq_sub_of_le_right (by omega : 1 ≤ v.val)] at hx; omega
    · rw [toeplitzOneSubTwoDist_comm _ x u, toeplitzOneSubTwoDist_comm _ x v,
        toeplitzOneSubTwoDist_of_le (by omega), toeplitzOneSubTwoDist_of_le hvx, hx2,
        Nat.dist_eq_sub_of_le_right (by omega : 2 * m - 2 ≤ 2 * m - 1)] at hx
      rcases (by omega : u.val = 0 ∨ 1 ≤ u.val) with hu0 | hu1
      · rw [hu0, huv, hu0, Nat.dist_zero_left, Nat.dist_self] at hx; omega
      · rw [Nat.dist_eq_sub_of_le_right hu1,
          Nat.dist_eq_sub_of_le_right (by omega : 1 ≤ v.val)] at hx; omega

private lemma tOneSubTwo_unres_zero_sub_two {m : ℕ} (hm : 2 ≤ m) (u v : Fin (2 * m))
    (hu0 : u.val = 0) (hv2 : v.val = 2 * m - 2) (x : Fin (2 * m))
    (hx : toeplitzOneSubTwoDist (2 * m) x u = toeplitzOneSubTwoDist (2 * m) x v) :
    x.val = m - 1 := by
  have hxlt := x.isLt
  rcases (by omega : x.val ≤ 2 * m - 2 ∨ x.val = 2 * m - 1) with hx2 | hx2
  · rw [toeplitzOneSubTwoDist_comm _ x u, toeplitzOneSubTwoDist_of_le (by omega),
      toeplitzOneSubTwoDist_of_le (by omega), hu0, hv2] at hx
    unfold Nat.dist at hx; omega
  · rw [toeplitzOneSubTwoDist_comm _ x u, toeplitzOneSubTwoDist_comm _ x v,
      toeplitzOneSubTwoDist_of_le (by omega), toeplitzOneSubTwoDist_of_le (by omega),
      hu0, hv2, hx2] at hx
    unfold Nat.dist at hx; omega

private lemma tOneSubTwo_unres_rev_eq {w : ℕ} (hw : 4 ≤ w) {x u v u' v' : Fin w}
    (hx : toeplitzOneSubTwoDist w x u = toeplitzOneSubTwoDist w x v)
    (hu' : u' = ⟨w - 1 - v.val, by omega⟩) (hv' : v' = ⟨w - 1 - u.val, by omega⟩) :
    toeplitzOneSubTwoDist w ⟨w - 1 - x.val, by omega⟩ u' =
      toeplitzOneSubTwoDist w ⟨w - 1 - x.val, by omega⟩ v' := by
  subst hu' hv'
  rw [toeplitzOneSubTwoDist_rev hw x v, toeplitzOneSubTwoDist_rev hw x u, hx]

private lemma tOneSubTwo_unres_lt {m : ℕ} (hm : 2 ≤ m) (u v : Fin (2 * m))
    (huv : u.val < v.val) (hadj : (toeplitzGraph (2 * m) ({1, 2 * m - 2} : Set ℕ)).Adj u v) :
    ∃ x₁ x₂ : Fin (2 * m), ∀ x : Fin (2 * m),
      toeplitzOneSubTwoDist (2 * m) x u = toeplitzOneSubTwoDist (2 * m) x v → x = x₁ ∨ x = x₂ := by
  have h4 : 4 ≤ 2 * m := by omega
  have hu := u.isLt; have hvlt := v.isLt
  obtain ⟨_, hmem⟩ := toeplitzGraph_adj.mp hadj
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h1 | h2
  · have hv : v.val = u.val + 1 := by unfold Nat.dist at h1; omega
    by_cases hum : u.val = m - 1
    · refine ⟨⟨0, by omega⟩, ⟨2 * m - 1, by omega⟩, fun x hx ↦ ?_⟩
      rcases tOneSubTwo_unres_mid hm u v hv hum x hx with h0 | htop
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext htop)
    · by_cases hlt : u.val < m - 1
      · refine ⟨⟨m + u.val, by omega⟩, ⟨m + u.val, by omega⟩, fun x hx ↦ ?_⟩
        exact Or.inl (Fin.ext (tOneSubTwo_unres_lt_mid hm u v hv hlt x hx))
      · let u' : Fin (2 * m) := ⟨2 * m - 2 - u.val, by omega⟩
        let v' : Fin (2 * m) := ⟨u'.val + 1, by dsimp [u']; omega⟩
        let x₀ : Fin (2 * m) := ⟨u.val + 1 - m, by omega⟩
        refine ⟨x₀, x₀, fun x hx ↦ Or.inl ?_⟩
        have hxlt := x.isLt
        have hx' := tOneSubTwo_unres_rev_eq h4 hx (u' := u') (v' := v')
          (Fin.ext (by dsimp [u']; omega)) (Fin.ext (by dsimp [u', v']; omega))
        have hsol := tOneSubTwo_unres_lt_mid hm u' v' (by dsimp [v']) (by dsimp [u']; omega) _ hx'
        exact Fin.ext (by dsimp [u', x₀] at hsol ⊢; omega)
  · have hcases : (u.val = 0 ∧ v.val = 2 * m - 2) ∨ (u.val = 1 ∧ v.val = 2 * m - 1) := by
      unfold Nat.dist at h2; omega
    rcases hcases with ⟨hu0, hv2⟩ | ⟨hu1, hv1⟩
    · refine ⟨⟨m - 1, by omega⟩, ⟨m - 1, by omega⟩, fun x hx ↦ ?_⟩
      exact Or.inl (Fin.ext (tOneSubTwo_unres_zero_sub_two hm u v hu0 hv2 x hx))
    · refine ⟨⟨m, by omega⟩, ⟨m, by omega⟩, fun x hx ↦ Or.inl ?_⟩
      have hxlt := x.isLt
      let u' : Fin (2 * m) := ⟨0, by omega⟩
      let v' : Fin (2 * m) := ⟨2 * m - 2, by omega⟩
      have hx' := tOneSubTwo_unres_rev_eq h4 hx (u' := u') (v' := v')
        (Fin.ext (by dsimp [u']; omega)) (Fin.ext (by dsimp [v']; omega))
      have hsol := tOneSubTwo_unres_zero_sub_two hm u' v' rfl rfl _ hx'
      exact Fin.ext (by dsimp at hsol ⊢; omega)

/-- **Theorem 2, even case** (`\label{mt:01}`): for every even `w ≥ 4`,
`w / (w - 1) ≤ ldim_f(T_w⟨1, w - 2⟩) ≤ w / (w - 2)`. -/
theorem theorem2_toeplitz_one_sub_two_even {w : ℕ} (hw : 4 ≤ w) (heven : Even w) :
    (w : ℝ) / ((w - 1 : ℕ) : ℝ) ≤
      (toeplitzGraph w ({1, w - 2} : Set ℕ)).localFracMetricDim ∧
    (toeplitzGraph w ({1, w - 2} : Set ℕ)).localFracMetricDim ≤
      (w : ℝ) / ((w - 2 : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 2 ≤ m := by omega
  have h2m : m + m = 2 * m := by omega
  rw [h2m] at hw ⊢
  let G := toeplitzGraph (2 * m) ({1, 2 * m - 2} : Set ℕ)
  obtain ⟨hconn, hdist⟩ := toeplitzOneSubTwo_dist_eq hw
  have hnobip : ¬ G.IsBipartite := by
    intro hbip
    let u : Fin (2 * m) := ⟨m - 1, by omega⟩
    let v : Fin (2 * m) := ⟨m, by omega⟩
    have huv : G.Adj u v :=
      toeplitzGraph_adj_of_add (d := 1) (by omega) (by simp) (by dsimp [u, v]; omega)
    have h0_mem : (⟨0, by omega⟩ : Fin (2 * m)) ∈ G.localResolvingNeighborhood u v := by
      rw [hbip.localResolvingNeighborhood_eq_univ hconn huv]; trivial
    rw [hconn.mem_localResolvingNeighborhood_iff_dist, hdist, hdist] at h0_mem
    apply h0_mem
    simp only [toeplitzOneSubTwoDist, Nat.dist, u, v]
    omega
  have hcard : 2 ≤ Fintype.card (Fin (2 * m)) := by simpa using (by omega : 2 ≤ 2 * m)
  have hlb : ((2 * m : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ) ≤ G.localFracMetricDim := by
    simpa using card_div_pred_le_localFracMetricDim_of_not_isBipartite hconn hcard hnobip
  have hadj : ∃ u v : Fin (2 * m), G.Adj u v :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, toeplitzGraph_adj_of_add (d := 1) (by omega) (by simp) rfl⟩
  have hub : G.localFracMetricDim ≤ ((2 * m : ℕ) : ℝ) / ((2 * m - 2 : ℕ) : ℝ) :=
    localFracMetricDim_le_card_div_sub_two (by omega) hconn hadj (toeplitzOneSubTwoDist (2 * m))
      hdist (fun u v hlt huv ↦ tOneSubTwo_unres_lt hm u v hlt huv)
  exact ⟨hlb, hub⟩

/-- **Theorem 2** (`\label{mt:01}`): combined odd and even characterization of
`ldim_f(T_w⟨1, w - 2⟩)` for `w ≥ 3`. -/
theorem theorem2_toeplitz_one_sub_two {w : ℕ} (hw : 3 ≤ w) :
    (Odd w → (toeplitzGraph w ({1, w - 2} : Set ℕ)).localFracMetricDim = 1) ∧
    (Even w → 4 ≤ w →
      (w : ℝ) / ((w - 1 : ℕ) : ℝ) ≤
        (toeplitzGraph w ({1, w - 2} : Set ℕ)).localFracMetricDim ∧
      (toeplitzGraph w ({1, w - 2} : Set ℕ)).localFracMetricDim ≤
        (w : ℝ) / ((w - 2 : ℕ) : ℝ)) :=
  ⟨fun hodd ↦ theorem2_toeplitz_one_sub_two_odd hw hodd,
   fun heven hw4 ↦ theorem2_toeplitz_one_sub_two_even hw4 heven⟩

end TheoremTwo

/-! ### 2. Theorem 5: `T_{2p}⟨2, p⟩` -/

section TheoremFive

private def toeplitzTwoOddDiff (p δ : ℕ) : ℕ :=
  if δ % 2 = 0 then min (δ / 2) (2 + (2 * p - δ) / 2)
  else 1 + Nat.dist δ p / 2

/-- Closed-form shortest-path distance certificate for `T_{2p}⟨2, p⟩` (`3 ≤ p`, `Odd p`). -/
def toeplitzTwoOddDist (p : ℕ) (u v : Fin (2 * p)) : ℕ :=
  let a := min u.val v.val
  let b := max u.val v.val
  if (b - a) % 2 = 0 then min ((b - a) / 2) (2 + (2 * p - (b - a)) / 2)
  else 1 + Nat.dist (b - a) p / 2

/-- Definitional expansion of `toeplitzTwoOddDist`. -/
theorem toeplitzTwoOddDist_def (p : ℕ) (u v : Fin (2 * p)) :
    toeplitzTwoOddDist p u v =
      let a := min u.val v.val
      let b := max u.val v.val
      if (b - a) % 2 = 0 then min ((b - a) / 2) (2 + (2 * p - (b - a)) / 2)
      else 1 + Nat.dist (b - a) p / 2 := rfl

private lemma toeplitzTwoOddDist_eq_diff (p : ℕ) (u v : Fin (2 * p)) :
    toeplitzTwoOddDist p u v = toeplitzTwoOddDiff p (Nat.dist u.val v.val) := by
  unfold toeplitzTwoOddDist toeplitzTwoOddDiff
  rw [Nat.dist_eq_max_sub_min]

private lemma toeplitzTwoOddDist_rev {p : ℕ} (u v : Fin (2 * p)) :
    toeplitzTwoOddDist p ⟨2 * p - 1 - u.val, by omega⟩ ⟨2 * p - 1 - v.val, by omega⟩ =
      toeplitzTwoOddDist p u v := by
  have hu := u.isLt
  have hv := v.isLt
  rw [toeplitzTwoOddDist_eq_diff, toeplitzTwoOddDist_eq_diff]
  have h : Nat.dist (2 * p - 1 - u.val) (2 * p - 1 - v.val) = Nat.dist u.val v.val := by
    unfold Nat.dist; omega
  rw [h]

private lemma toeplitzTwoOddDiff_lip_two {p δ₁ δ₂ : ℕ} (hp : 3 ≤ p)
    (h1 : δ₁ < 2 * p) (h2 : δ₂ < 2 * p)
    (hdiff : Nat.dist δ₁ δ₂ = 2 ∨ δ₁ + δ₂ = 2) :
    toeplitzTwoOddDiff p δ₁ ≤ toeplitzTwoOddDiff p δ₂ + 1 := by
  unfold toeplitzTwoOddDiff Nat.dist at *
  split_ifs with hp1 hp2 <;> omega

private lemma toeplitzTwoOddDiff_lip_p {p δ₁ δ₂ : ℕ} (hp : 3 ≤ p) (hodd : Odd p)
    (h1 : δ₁ < 2 * p) (h2 : δ₂ < 2 * p)
    (hrel : δ₁ + δ₂ = p ∨ δ₁ = δ₂ + p ∨ δ₂ = δ₁ + p) :
    toeplitzTwoOddDiff p δ₁ ≤ toeplitzTwoOddDiff p δ₂ + 1 := by
  obtain ⟨k, rfl⟩ := hodd
  unfold toeplitzTwoOddDiff Nat.dist
  split_ifs with hp1 hp2 <;> omega

private lemma toeplitzTwoOddDist_lip {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p) (u x v : Fin (2 * p))
    (hux : (toeplitzGraph (2 * p) ({2, p} : Set ℕ)).Adj u x) :
    toeplitzTwoOddDist p u v ≤ toeplitzTwoOddDist p x v + 1 := by
  have hu := u.isLt
  have hx := x.isLt
  have hv := v.isLt
  rw [toeplitzTwoOddDist_eq_diff, toeplitzTwoOddDist_eq_diff]
  obtain ⟨_, hmem⟩ := toeplitzGraph_adj.mp hux
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h2 | hp'
  · refine toeplitzTwoOddDiff_lip_two hp (by unfold Nat.dist; omega)
      (by unfold Nat.dist; omega) ?_
    unfold Nat.dist at h2 ⊢
    omega
  · refine toeplitzTwoOddDiff_lip_p hp hodd (by unfold Nat.dist; omega)
      (by unfold Nat.dist; omega) ?_
    unfold Nat.dist at hp' ⊢
    omega

private lemma toeplitzTwoOddDist_step_lt {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p)
    (u v : Fin (2 * p)) (huv : u.val < v.val) :
    ∃ x : Fin (2 * p), (toeplitzGraph (2 * p) ({2, p} : Set ℕ)).Adj u x ∧
      toeplitzTwoOddDist p x v + 1 ≤ toeplitzTwoOddDist p u v := by
  have hu := u.isLt
  have hv := v.isLt
  let δ := v.val - u.val
  have hδ : 0 < δ := by omega
  have hδ_lt : δ < 2 * p := by omega
  have hd_u : toeplitzTwoOddDist p u v = toeplitzTwoOddDiff p δ := by
    rw [toeplitzTwoOddDist_eq_diff]
    have h : Nat.dist u.val v.val = δ := by unfold Nat.dist; omega
    rw [h]
  obtain ⟨k, hk⟩ := hodd
  by_cases heven : δ % 2 = 0
  · by_cases hbranch : δ / 2 ≤ 2 + (2 * p - δ) / 2
    · refine ⟨⟨u.val + 2, by omega⟩,
        toeplitzGraph_adj_of_add (d := 2) (by omega) (by simp) rfl, ?_⟩
      rw [hd_u, toeplitzTwoOddDist_eq_diff]
      have h : Nat.dist (u.val + 2) v.val = δ - 2 := by unfold Nat.dist; omega
      rw [h]
      unfold toeplitzTwoOddDiff
      split_ifs <;> omega
    · refine ⟨⟨u.val + p, by omega⟩,
        toeplitzGraph_adj_of_add (d := p) (by omega) (by simp) rfl, ?_⟩
      rw [hd_u, toeplitzTwoOddDist_eq_diff]
      have h : Nat.dist (u.val + p) v.val = δ - p := by unfold Nat.dist; omega
      rw [h]
      unfold toeplitzTwoOddDiff Nat.dist
      split_ifs <;> omega
  · by_cases hu_lt_p : u.val + p < 2 * p
    · refine ⟨⟨u.val + p, hu_lt_p⟩,
        toeplitzGraph_adj_of_add (d := p) (by omega) (by simp) rfl, ?_⟩
      rw [hd_u, toeplitzTwoOddDist_eq_diff]
      have h : Nat.dist (u.val + p) v.val = Nat.dist δ p := by unfold Nat.dist; omega
      rw [h]
      unfold toeplitzTwoOddDiff Nat.dist
      split_ifs <;> omega
    · refine ⟨⟨u.val - 2, by omega⟩,
        toeplitzGraph_adj_of_sub (d := 2) (by omega) (by simp) (by dsimp; omega), ?_⟩
      rw [hd_u, toeplitzTwoOddDist_eq_diff]
      have h : Nat.dist (u.val - 2) v.val = δ + 2 := by unfold Nat.dist; omega
      rw [h]
      unfold toeplitzTwoOddDiff Nat.dist
      split_ifs <;> omega

/-- Exact closed-form distance and connectedness for `T_{2p}⟨2, p⟩` (`3 ≤ p`, `Odd p`). -/
theorem toeplitzTwoOdd_dist_eq {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p) :
    (toeplitzGraph (2 * p) ({2, p} : Set ℕ)).Connected ∧
      ∀ u v : Fin (2 * p),
        (toeplitzGraph (2 * p) ({2, p} : Set ℕ)).dist u v = toeplitzTwoOddDist p u v :=
  toeplitz_dist_eq_of_symm (by omega) ({2, p} : Set ℕ) (toeplitzTwoOddDist p)
    (fun u ↦ by simp [toeplitzTwoOddDist])
    (fun u v h0 ↦ by
      unfold toeplitzTwoOddDist at h0; dsimp only at h0
      split_ifs at h0 with hev
      · have hba : max u.val v.val - min u.val v.val = 0 := by omega
        exact Fin.ext (by omega)
      · omega)
    (toeplitzTwoOddDist_lip hp hodd)
    toeplitzTwoOddDist_rev
    (toeplitzTwoOddDist_step_lt hp hodd)

private lemma tTwoOdd_unres_lt {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p) (u v : Fin (2 * p))
    (huv : u.val < v.val) (hadj : (toeplitzGraph (2 * p) ({2, p} : Set ℕ)).Adj u v) :
    ∃ x₁ x₂ : Fin (2 * p), ∀ x : Fin (2 * p),
      toeplitzTwoOddDist p x u = toeplitzTwoOddDist p x v → x = x₁ ∨ x = x₂ := by
  have hu := u.isLt; have hvlt := v.isLt
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨_, hmem⟩ := toeplitzGraph_adj.mp hadj
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h2 | hp'
  · have hv : v.val = u.val + 2 := by unfold Nat.dist at h2; omega
    let x₁ : Fin (2 * p) := ⟨u.val + 1, by omega⟩
    let x₂ : Fin (2 * p) :=
      if h : u.val + p + 3 < 2 * p then ⟨u.val + p + 3, h⟩
      else if h' : p + 1 ≤ u.val then ⟨u.val - (p + 1), by omega⟩
      else x₁
    refine ⟨x₁, x₂, fun x hx ↦ ?_⟩
    have hxlt := x.isLt
    rw [toeplitzTwoOddDist_eq_diff, toeplitzTwoOddDist_eq_diff] at hx
    unfold toeplitzTwoOddDiff Nat.dist at hx
    have hsol : x.val = u.val + 1 ∨ x.val + (p + 1) = u.val ∨ x.val = u.val + p + 3 := by
      split_ifs at hx <;> omega
    rcases hsol with h | h | h
    · exact Or.inl (Fin.ext h)
    · right; dsimp only [x₂]; split_ifs <;> first | exact Fin.ext (by dsimp; omega) | omega
    · right; dsimp only [x₂]; split_ifs <;> first | exact Fin.ext h | omega
  · have hv : v.val = u.val + p := by unfold Nat.dist at hp'; omega
    let x₁ : Fin (2 * p) := if h : 0 < u.val then ⟨u.val - 1, by omega⟩ else ⟨0, by omega⟩
    let x₂ : Fin (2 * p) := if h : u.val + p + 1 < 2 * p then ⟨u.val + p + 1, h⟩ else ⟨0, by omega⟩
    refine ⟨x₁, x₂, fun x hx ↦ ?_⟩
    have hxlt := x.isLt
    rw [toeplitzTwoOddDist_eq_diff, toeplitzTwoOddDist_eq_diff] at hx
    unfold toeplitzTwoOddDiff Nat.dist at hx
    have hsol : x.val + 1 = u.val ∨ x.val = u.val + p + 1 := by split_ifs at hx <;> omega
    rcases hsol with h | h
    · left; dsimp only [x₁]; split_ifs <;> exact Fin.ext (by dsimp; omega)
    · right; dsimp only [x₂]; split_ifs <;> first | exact Fin.ext h | omega

/-- **Theorem 5, odd case**: for every odd `p ≥ 3`,
`2p / (2p - 1) ≤ ldim_f(T_{2p}⟨2, p⟩) ≤ p / (p - 1)`. -/
theorem theorem5_toeplitz_two_odd {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p) :
    (2 * (p : ℝ)) / (2 * (p : ℝ) - 1) ≤
      (toeplitzGraph (2 * p) ({2, p} : Set ℕ)).localFracMetricDim ∧
    (toeplitzGraph (2 * p) ({2, p} : Set ℕ)).localFracMetricDim ≤
      (p : ℝ) / ((p : ℝ) - 1) := by
  let G := toeplitzGraph (2 * p) ({2, p} : Set ℕ)
  obtain ⟨hconn, hdist⟩ := toeplitzTwoOdd_dist_eq hp hodd
  have hnobip : ¬ G.IsBipartite := by
    intro hbip
    let u : Fin (2 * p) := ⟨0, by omega⟩
    let v : Fin (2 * p) := ⟨2, by omega⟩
    have huv : G.Adj u v := toeplitzGraph_adj_of_add (d := 2) (by omega) (by simp) rfl
    have h1_mem : (⟨1, by omega⟩ : Fin (2 * p)) ∈ G.localResolvingNeighborhood u v := by
      rw [hbip.localResolvingNeighborhood_eq_univ hconn huv]; trivial
    rw [hconn.mem_localResolvingNeighborhood_iff_dist, hdist, hdist] at h1_mem
    apply h1_mem
    simp only [toeplitzTwoOddDist, u, v]
    norm_num
  have hcard : 2 ≤ Fintype.card (Fin (2 * p)) := by simpa using (by omega : 2 ≤ 2 * p)
  have hlb_nat := card_div_pred_le_localFracMetricDim_of_not_isBipartite hconn hcard hnobip
  rw [Fintype.card_fin] at hlb_nat
  have hlb_eq : ((2 * p : ℕ) : ℝ) / ((2 * p - 1 : ℕ) : ℝ) =
      (2 * (p : ℝ)) / (2 * (p : ℝ) - 1) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * p)]; push_cast; rfl
  have hlb : (2 * (p : ℝ)) / (2 * (p : ℝ) - 1) ≤ G.localFracMetricDim := hlb_eq ▸ hlb_nat
  have hadj : ∃ u v : Fin (2 * p), G.Adj u v :=
    ⟨⟨0, by omega⟩, ⟨2, by omega⟩, toeplitzGraph_adj_of_add (d := 2) (by omega) (by simp) rfl⟩
  have hub_nat : G.localFracMetricDim ≤ ((2 * p : ℕ) : ℝ) / ((2 * p - 2 : ℕ) : ℝ) :=
    localFracMetricDim_le_card_div_sub_two (by omega) hconn hadj (toeplitzTwoOddDist p)
      hdist (fun u v hlt huv ↦ tTwoOdd_unres_lt hp hodd u v hlt huv)
  have hub_eq : ((2 * p : ℕ) : ℝ) / ((2 * p - 2 : ℕ) : ℝ) = (p : ℝ) / ((p : ℝ) - 1) := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * p)]; push_cast
    have hp1 : (p : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    field_simp [hp1]
  exact ⟨hlb, hub_eq ▸ hub_nat⟩

private lemma t4_two_reach_parity {u v : Fin 4}
    (h : (toeplitzGraph 4 ({2} : Set ℕ)).Reachable u v) : u.val % 2 = v.val % 2 := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons a b c hab _ ih =>
    have hstep : a.val % 2 = b.val % 2 := by
      obtain ⟨_, hmem⟩ := toeplitzGraph_adj.mp hab
      simp only [Set.mem_singleton_iff] at hmem
      unfold Nat.dist at hmem; omega
    exact hstep.trans ih

private theorem t4_two_localFracMetricDim :
    (toeplitzGraph 4 ({2} : Set ℕ)).localFracMetricDim = 2 := by
  classical
  let G := toeplitzGraph 4 ({2} : Set ℕ)
  let ζ : Fin 4 → ℝ := fun _ ↦ (1 : ℝ) / 2
  have hζ : G.IsLocalResolvingFun ζ := by
    refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun e ↦ ?_⟩
    rw [Finset.sum_const, nsmul_eq_mul]
    have h2r : (2 : ℝ) ≤ ((G.localResolvingFinset e.1).card : ℝ) :=
      by exact_mod_cast SimpleGraph.two_le_localResolvingCard (G := G) (e := e)
    change (1 : ℝ) ≤ ((G.localResolvingFinset e.1).card : ℝ) * ((1 : ℝ) / 2)
    linarith
  have hub : G.localFracMetricDim ≤ 2 := by
    have hsum : ∑ v : Fin 4, ζ v = 2 := by simp [ζ]; norm_num
    exact hsum ▸ G.localFracMetricDim_le_of_isLocalResolvingFun hζ
  let y : G.edgeSet → ℝ := fun _ ↦ 1
  have hy : G.IsLocalResolvingDual y := by
    refine ⟨fun _ ↦ by norm_num, fun v ↦ ?_⟩
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard1 : (G.resolvingEdgeFinset v).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro e₁ he₁ e₂ he₂
      simp only [SimpleGraph.mem_resolvingEdgeFinset_iff] at he₁ he₂
      have hedge : ∀ e : G.edgeSet, (e.1 = s(0, 2) ∨ e.1 = s(1, 3)) := by
        intro ⟨s, hs⟩
        induction s using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := G.mem_edgeSet.mp hs
          exact (by decide : ∀ x y : Fin 4, G.Adj x y → (s(x, y) = s(0, 2) ∨ s(x, y) = s(1, 3)))
            a b hab
      have hparity : ∀ a b : Fin 4, a.val % 2 = b.val % 2 → v.val % 2 ≠ a.val % 2 →
          v ∉ G.localResolvingNeighborhood a b := fun a b hab hne hmem ↦ by
        rw [SimpleGraph.mem_localResolvingNeighborhood_iff] at hmem
        have hnr : ∀ z : Fin 4, z.val % 2 = a.val % 2 → ¬ G.Reachable v z := fun z hz hr ↦
          hne ((t4_two_reach_parity hr).trans hz)
        rw [SimpleGraph.edist_eq_top_of_not_reachable (hnr a rfl),
          SimpleGraph.edist_eq_top_of_not_reachable (hnr b hab.symm)] at hmem
        exact hmem rfl
      have hres_eq : ∀ e : G.edgeSet, v ∈ G.edgeLocalResolvingNeighborhood e.1 →
          e.1 = if v.val % 2 = 0 then s(0, 2) else s(1, 3) := by
        intro e hmem
        rcases hedge e with h02 | h13
        · split_ifs with hv0
          · exact h02
          · exfalso
            rw [h02, SimpleGraph.edgeLocalResolvingNeighborhood_mk] at hmem
            exact hparity 0 2 rfl hv0 hmem
        · split_ifs with hv0
          · exfalso
            rw [h13, SimpleGraph.edgeLocalResolvingNeighborhood_mk] at hmem
            exact hparity 1 3 rfl (by omega) hmem
          · exact h13
      exact Subtype.ext ((hres_eq e₁ he₁).trans (hres_eq e₂ he₂).symm)
    exact_mod_cast hcard1
  have hecard : Fintype.card G.edgeSet = 2 := by
    have heq : G.edgeFinset.card = Fintype.card G.edgeSet := by
      rw [← Set.toFinset_card G.edgeSet]; rfl
    exact heq.symm.trans (by decide : G.edgeFinset.card = 2)
  have hlb := G.le_localFracMetricDim_of_isLocalResolvingDual hy
  rw [Finset.sum_const, Finset.card_univ, hecard, nsmul_eq_mul, mul_one] at hlb
  exact le_antisymm hub hlb

/-- **Theorem 5, prime case**: for every prime `p`,
`2p / (2p - 1) ≤ ldim_f(T_{2p}⟨2, p⟩) ≤ p / (p - 1)` (with `T_4⟨2, 2⟩ = K_2 ⊔ K_2` attaining
`2` at `p = 2`). -/
theorem theorem5_toeplitz_two_prime {p : ℕ} (hp : p.Prime) :
    (2 * (p : ℝ)) / (2 * (p : ℝ) - 1) ≤
      (toeplitzGraph (2 * p) ({2, p} : Set ℕ)).localFracMetricDim ∧
    (toeplitzGraph (2 * p) ({2, p} : Set ℕ)).localFracMetricDim ≤
      (p : ℝ) / ((p : ℝ) - 1) := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · have hset : ({2, 2} : Set ℕ) = ({2} : Set ℕ) := by ext; simp
    have hdim : (toeplitzGraph (2 * 2) ({2, 2} : Set ℕ)).localFracMetricDim = 2 := by
      simpa [hset] using t4_two_localFracMetricDim
    rw [hdim]; norm_num
  · exact theorem5_toeplitz_two_odd (hp.odd_iff.mp hodd) hodd

end TheoremFive

/-! ### 3. Theorem 6: `T_{3p}⟨3, p⟩` -/

section TheoremSix

/-- Connectedness of `T_{3p}⟨3, p⟩` for `4 ≤ p` with `¬ 3 ∣ p`. -/
theorem toeplitz_three_prime_connected {p : ℕ} (hp : 4 ≤ p) (hndiv : ¬ 3 ∣ p) :
    (toeplitzGraph (3 * p) ({3, p} : Set ℕ)).Connected := by
  let G := toeplitzGraph (3 * p) ({3, p} : Set ℕ)
  have h3p : 0 < 3 * p := by omega
  have : Nonempty (Fin (3 * p)) := ⟨⟨0, h3p⟩⟩
  have hstep3 : ∀ r q : ℕ, (hr : r < 3 * p) → (hq : r + 3 * q < 3 * p) →
      G.Reachable ⟨r, hr⟩ ⟨r + 3 * q, hq⟩ := by
    intro r q
    induction q with
    | zero => intro hr _; exact SimpleGraph.Reachable.refl _
    | succ q ih =>
      intro hr hq
      have hq' : r + 3 * q < 3 * p := by omega
      have hadj : G.Adj ⟨r + 3 * q, hq'⟩ ⟨r + 3 * (q + 1), hq⟩ :=
        toeplitzGraph_adj_of_add (d := 3) (by omega) (by simp) (by dsimp; omega)
      exact (ih hr hq').trans hadj.reachable
  have hreach_mod : ∀ v : Fin (3 * p), G.Reachable ⟨v.val % 3, by omega⟩ v := fun v ↦ by
    have hdiv : v.val % 3 + 3 * (v.val / 3) = v.val := by omega
    have h1 := hstep3 (v.val % 3) (v.val / 3) (by omega) (by omega)
    have hv : (⟨v.val % 3 + 3 * (v.val / 3), by omega⟩ : Fin (3 * p)) = v := Fin.ext hdiv
    rwa [hv] at h1
  have hp_adj : G.Adj ⟨0, h3p⟩ ⟨p, by omega⟩ :=
    toeplitzGraph_adj_of_add (d := p) (by omega) (by simp) (by dsimp; omega)
  have h2p_adj : G.Adj ⟨p, by omega⟩ ⟨2 * p, by omega⟩ :=
    toeplitzGraph_adj_of_add (d := p) (by omega) (by simp) (by dsimp; omega)
  have h0_all : ∀ v : Fin (3 * p), G.Reachable ⟨0, h3p⟩ v := fun v ↦ by
    have hnz : p % 3 ≠ 0 := fun h0 ↦ hndiv (Nat.dvd_of_mod_eq_zero h0)
    have hmod : (p % 3 = 1 ∧ (2 * p) % 3 = 2) ∨ (p % 3 = 2 ∧ (2 * p) % 3 = 1) := by
      rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h
      · exact Or.inl ⟨h, by omega⟩
      · exact Or.inr ⟨h, by omega⟩
    have hcases : v.val % 3 = 0 ∨ v.val % 3 = p % 3 ∨ v.val % 3 = (2 * p) % 3 := by
      rcases hmod with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    refine SimpleGraph.Reachable.trans ?_ (hreach_mod v)
    rcases hcases with hm | hm | hm
    · rw [show (⟨v.val % 3, by omega⟩ : Fin (3 * p)) = ⟨0, h3p⟩ from Fin.ext hm]
    · rw [show (⟨v.val % 3, by omega⟩ : Fin (3 * p)) = ⟨p % 3, by omega⟩ from Fin.ext hm]
      exact hp_adj.reachable.trans (hreach_mod ⟨p, by omega⟩).symm
    · rw [show (⟨v.val % 3, by omega⟩ : Fin (3 * p)) = ⟨(2 * p) % 3, by omega⟩ from Fin.ext hm]
      exact (hp_adj.reachable.trans h2p_adj.reachable).trans (hreach_mod ⟨2 * p, by omega⟩).symm
  exact SimpleGraph.Connected.mk fun u v ↦ (h0_all u).symm.trans (h0_all v)

/-- **Theorem 6, odd case**: for every odd `p ≥ 5` with `¬ 3 ∣ p`,
`ldim_f(T_{3p}⟨3, p⟩) = 1`. -/
theorem theorem6_toeplitz_three_odd {p : ℕ} (hp5 : 5 ≤ p) (hodd : Odd p) (hndiv : ¬ 3 ∣ p) :
    (toeplitzGraph (3 * p) ({3, p} : Set ℕ)).localFracMetricDim = 1 := by
  let G := toeplitzGraph (3 * p) ({3, p} : Set ℕ)
  have hconn : G.Connected := toeplitz_three_prime_connected (by omega) hndiv
  have hbip : G.IsBipartite := by
    refine toeplitzGraph_isBipartite_of_forall_odd fun d hd ↦ ?_
    rcases hd with rfl | rfl
    · decide
    · obtain ⟨k, rfl⟩ := hodd; omega
  have hcard : 2 ≤ Fintype.card (Fin (3 * p)) := by simpa using (by omega : 2 ≤ 3 * p)
  exact (lemma1_bipartite_iff hconn hcard).mpr hbip

/-- **Theorem 6**: for every prime `p ≥ 5`, `ldim_f(T_{3p}⟨3, p⟩) = 1`. -/
theorem theorem6_toeplitz_three_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (toeplitzGraph (3 * p) ({3, p} : Set ℕ)).localFracMetricDim = 1 := by
  have hndiv : ¬ 3 ∣ p := fun h3 ↦ by
    rcases hp.eq_one_or_self_of_dvd 3 h3 with h | h <;> omega
  exact theorem6_toeplitz_three_odd hp5 (hp.odd_of_ne_two (by omega)) hndiv

end TheoremSix

end Papers.arxiv_2311_03147

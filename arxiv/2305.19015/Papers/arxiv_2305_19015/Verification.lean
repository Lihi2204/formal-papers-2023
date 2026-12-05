module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dani Dorfman, Haim Kaplan, Robert E.
   Tarjan, Uri Zwick, "Optimal energetic paths for electric cars", arXiv:2305.19015,
   https://arxiv.org/abs/2305.19015. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19015.Properties
import Mathlib.Tactic.Linarith

/-!
# Optimality Verification (Corollary 3.2) and Shared Predecessor-Tree Invariant

This file proves:

* **Corollary 3.2 (`\label{C-verify}`, `main.tex:353-356`)**: `energeticCost_eq_of_relax_le`,
  showing that a sound tentative cost map `d` with `d s ≤ 0` and `d v ≤ d u ⊕_B c(uv)` for
  every arc `uv ∈ A` equals `δ_B(s, v)` everywhere, together with the Case-1 counterexample
  `corollary_verify_counterexample_without_source_zero` showing that omitting `d s ≤ 0`
  makes the literal statement false.
* **Shared predecessor-tree invariant (`PredInv`)**: acyclicity preservation under strict
  relaxation (`PredInv.relax`) in graphs without traversable negative cycles (including
  graphs with zero-weight cycles) and conversion to a spanning out-arborescence of minimum
  energetic paths (`PredInv.toIsMinEnergeticTree`).
-/

public section

namespace Papers.arxiv_2305_19015

universe u

open WeightedDigraph

/-! ### Corollary 3.2 (`\label{C-verify}`, `main.tex:353-356`) and Case-1 counterexample -/

/-- **Corollary 3.2 (repaired with `d s ≤ 0`)** (`\label{C-verify}`, `main.tex:353-356`):
if `d s ≤ 0`, every finite `d v < ∞` equals the energetic cost of some `s`-`v` walk, and
`d v ≤ d u ⊕_B c(uv)` for every arc `uv ∈ A`, then `d v = δ_B(s, v)` for every `v ∈ V`. -/
theorem energeticCost_eq_of_relax_le {V : Type u} {G : WeightedDigraph V} {B : ℝ}
    (hB : 0 ≤ B) {s : V} {d : V → WithTop ℝ}
    (hsource : d s ≤ (0 : WithTop ℝ))
    (hsound : ∀ v : V, d v < ⊤ → ∃ p : G.Walk s v, pathEnergeticCost G B p = d v)
    (hrelax : ∀ u v : V, G.Adj u v → d v ≤ eAdd B (d u) (WithTop.some (G.cost u v)))
    (v : V) :
    d v = energeticCost G B s v := by
  refine le_antisymm ?_ ?_
  · refine le_energeticCost G B fun p ↦ ?_
    induction p using Walk.induction with
    | nil =>
      rw [pathEnergeticCost_nil]
      exact hsource
    | snoc p h ih =>
      rw [pathEnergeticCost_cons G hB p h]
      exact (hrelax _ _ h).trans (eAdd_mono ih le_rfl)
  · by_cases htop : d v = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨p, hp⟩ := hsound v (lt_top_iff_ne_top.mpr htop)
      exact (energeticCost_le G B p).trans_eq hp

/-- **Case-1 counterexample for Corollary 3.2 (`\label{C-verify}`, `main.tex:353-356`)**:
omitting `d s = 0` (or `d s ≤ 0`) makes the literal statement false even on a 3-vertex
loopless graph with non-negative arc costs, no negative cycles, `B = 3 > 0`, and all
values `d v` finite and achieved by `s`-`v` walks. -/
theorem corollary_verify_counterexample_without_source_zero :
    ∃ (G : WeightedDigraph (Fin 3)) (B : ℝ) (s : Fin 3) (d : Fin 3 → WithTop ℝ),
      0 < B ∧ HasNoNegativeCycles G ∧ (∀ u : Fin 3, ¬ G.Adj u u) ∧
      (∀ u v : Fin 3, G.Adj u v → 0 ≤ G.cost u v) ∧
      (∀ v : Fin 3, d v < ⊤ → ∃ p : G.Walk s v, pathEnergeticCost G B p = d v) ∧
      (∀ u v : Fin 3, G.Adj u v → d v ≤ eAdd B (d u) (WithTop.some (G.cost u v))) ∧
      (∀ v : Fin 3, d v ≠ energeticCost G B s v) := by
  let G : WeightedDigraph (Fin 3) :=
    { toDigraph := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2)⟩
      cost := fun u v ↦ if u = 1 ∧ v = 0 then 0 else 1 }
  let d : Fin 3 → WithTop ℝ := fun v ↦ if v = 0 then (1 : ℝ) else (2 : ℝ)
  have h01 : G.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h10 : G.Adj 1 0 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h02 : G.Adj 0 2 := Or.inr (Or.inr ⟨rfl, rfl⟩)
  have hnn : ∀ u v : Fin 3, G.Adj u v → 0 ≤ G.cost u v := by
    intro u v _
    simp only [G]
    split_ifs <;> norm_num
  have hc01 : G.cost 0 1 = 1 := by simp [G]
  have hc10 : G.cost 1 0 = 0 := by simp [G]
  have hc02 : G.cost 0 2 = 1 := by simp [G]
  refine ⟨G, 3, 0, d, by norm_num, ?_, ?_, hnn, ?_, ?_, ?_⟩
  · rw [hasNoNegativeCycles_iff]
    suffices ∀ {x y : Fin 3} (c : G.Walk x y), 0 ≤ G.walkWeight c from fun v c ↦ this c
    intro x y c
    induction c using Walk.induction with
    | nil => simp
    | snoc p h ih => rw [walkWeight_snoc]; linarith [hnn _ _ h]
  · intro u hu
    rcases hu with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h
  · intro v _
    fin_cases v
    · refine ⟨(Walk.single h01).snoc h10, ?_⟩
      rw [pathEnergeticCost_cons _ (by norm_num) _ h10,
        pathEnergeticCost_single _ (by norm_num) h01, hc01, hc10, eAdd_zero_coe,
        clamp_coe_of_mem_Icc (by norm_num) (by norm_num), eAdd_coe_coe, add_zero,
        clamp_coe_of_mem_Icc (by norm_num) (by norm_num)]
      rfl
    · refine ⟨((Walk.single h01).snoc h10).snoc h01, ?_⟩
      rw [pathEnergeticCost_cons _ (by norm_num) _ h01,
        pathEnergeticCost_cons _ (by norm_num) _ h10,
        pathEnergeticCost_single _ (by norm_num) h01, hc01, hc10, eAdd_zero_coe,
        clamp_coe_of_mem_Icc (by norm_num) (by norm_num), eAdd_coe_coe, add_zero,
        clamp_coe_of_mem_Icc (by norm_num) (by norm_num), eAdd_coe_coe]
      have h11 : (1 : ℝ) + 1 = 2 := by norm_num
      rw [h11, clamp_coe_of_mem_Icc (by norm_num) (by norm_num)]
      rfl
    · refine ⟨((Walk.single h01).snoc h10).snoc h02, ?_⟩
      rw [pathEnergeticCost_cons _ (by norm_num) _ h02,
        pathEnergeticCost_cons _ (by norm_num) _ h10,
        pathEnergeticCost_single _ (by norm_num) h01, hc01, hc10, hc02, eAdd_zero_coe,
        clamp_coe_of_mem_Icc (by norm_num) (by norm_num), eAdd_coe_coe, add_zero,
        clamp_coe_of_mem_Icc (by norm_num) (by norm_num), eAdd_coe_coe]
      have h11 : (1 : ℝ) + 1 = 2 := by norm_num
      rw [h11, clamp_coe_of_mem_Icc (by norm_num) (by norm_num)]
      rfl
  · intro u v huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [d, hc01, ↓reduceIte, Fin.isValue, one_ne_zero]
      rw [eAdd_coe_coe]
      have h11 : (1 : ℝ) + 1 = 2 := by norm_num
      rw [h11, clamp_coe_of_mem_Icc (by norm_num) (by norm_num)]
    · simp only [d, hc10, ↓reduceIte, Fin.isValue, one_ne_zero]
      rw [eAdd_coe_coe, add_zero, clamp_coe_of_mem_Icc (by norm_num) (by norm_num)]
      exact WithTop.coe_le_coe.mpr (by norm_num)
    · simp only [d, hc02, ↓reduceIte, Fin.isValue, show (2 : Fin 3) ≠ 0 by decide]
      rw [eAdd_coe_coe]
      have h11 : (1 : ℝ) + 1 = 2 := by norm_num
      rw [h11, clamp_coe_of_mem_Icc (by norm_num) (by norm_num)]
  · intro v
    fin_cases v
    · change d 0 ≠ energeticCost G 3 0 0
      rw [energeticCost_self]
      simp only [d, ↓reduceIte]
      intro h
      have := WithTop.coe_eq_coe.mp h
      norm_num at this
    · have hle1 : energeticCost G 3 0 1 ≤ (1 : ℝ) := by
        refine (energeticCost_le G 3 (Walk.single h01)).trans_eq ?_
        rw [pathEnergeticCost_single _ (by norm_num) h01, hc01, eAdd_zero_coe,
          clamp_coe_of_mem_Icc (by norm_num) (by norm_num)]
      have hd1 : d 1 = (2 : ℝ) := by simp [d]
      change d 1 ≠ energeticCost G 3 0 1
      rw [hd1]
      intro h
      rw [← h] at hle1
      have := WithTop.coe_le_coe.mp hle1
      norm_num at this
    · have hle1 : energeticCost G 3 0 2 ≤ (1 : ℝ) := by
        refine (energeticCost_le G 3 (Walk.single h02)).trans_eq ?_
        rw [pathEnergeticCost_single _ (by norm_num) h02, hc02, eAdd_zero_coe,
          clamp_coe_of_mem_Icc (by norm_num) (by norm_num)]
      have hd2 : d 2 = (2 : ℝ) := by simp [d]
      change d 2 ≠ energeticCost G 3 0 2
      rw [hd2]
      intro h
      rw [← h] at hle1
      have := WithTop.coe_le_coe.mp hle1
      norm_num at this

/-! ### Shared predecessor-tree invariant (`PredInv`) -/

/-- The predecessor-tree invariant maintained by both `e-BF` and `e-Dijkstra` throughout all
relaxation steps:
1. `d s = 0` and `π s = none`;
2. every vertex `v` has `0 ≤ d v`;
3. every `v ≠ s` with `d v < ∞` has `π v = some u` for some `u`, and every `v` with
   `d v = ∞` has `π v = none`;
4. whenever `π v = some u`, `uv ∈ A`, `d v < ∞`, and `d u ⊕_B c(uv) ≤ d v`;
5. the predecessor relation `u → v` (`π v = some u`) is acyclic. -/
structure PredInv {V : Type u} (G : WeightedDigraph V) (B : ℝ) (s : V)
    (d : V → WithTop ℝ) (π : V → Option V) : Prop where
  /-- Source distance is `0`. -/
  dist_source : d s = (0 : ℝ)
  /-- Source has no predecessor. -/
  pred_source : π s = none
  /-- All tentative costs are non-negative. -/
  dist_nonneg : ∀ v : V, (0 : WithTop ℝ) ≤ d v
  /-- Non-source vertices with finite tentative cost have a predecessor. -/
  has_pred_of_lt_top : ∀ v : V, v ≠ s → d v < ⊤ → (π v).isSome
  /-- Vertices with infinite tentative cost have no predecessor. -/
  pred_none_of_top : ∀ v : V, d v = ⊤ → π v = none
  /-- Every predecessor edge is an arc of `G` satisfying `d u ⊕_B c(uv) ≤ d v < ∞`. -/
  pred_spec : ∀ {u v : V}, π v = some u →
    G.Adj u v ∧ d v < ⊤ ∧ eAdd B (d u) (WithTop.some (G.cost u v)) ≤ d v
  /-- The predecessor pointers contain no directed cycles. -/
  acyclic : ∀ v : V, ¬ Relation.TransGen (fun a b ↦ π b = some a) v v

/-- The initial state `(d₀, π₀)` with `d₀(s) = 0`, `d₀(v) = ⊤` for `v ≠ s`, and
`π₀(v) = none` satisfies `PredInv`. -/
theorem predInv_init {V : Type u} [DecidableEq V] (G : WeightedDigraph V) (B : ℝ) (s : V) :
    PredInv G B s (Function.update (fun _ ↦ ⊤) s (0 : ℝ)) (fun _ ↦ none) where
  dist_source := by simp
  pred_source := rfl
  dist_nonneg v := by
    by_cases hv : v = s
    · subst hv; simp
    · simp [hv]
  has_pred_of_lt_top v hv hlt := by
    simp [hv] at hlt
  pred_none_of_top _ _ := rfl
  pred_spec h := by cases h
  acyclic v hc := by
    cases hc with
    | single h => cases h
    | tail _ h => cases h

/-- Helper: a path of predecessor pointers gives a walk whose energetic cost starting from
`d x` stays bounded by `d y` and whose additive weight satisfies `d x + weight ≤ d y`. -/
private theorem pred_transGen_walk {V : Type u} {G : WeightedDigraph V} {B : ℝ}
    {s : V} {d : V → WithTop ℝ} {π : V → Option V} (hinv : PredInv G B s d π)
    {x y : V} (hxy : Relation.TransGen (fun a b ↦ π b = some a) x y) :
    ∃ p : G.Walk x y,
      p.arcCosts.foldl (fun (acc : WithTop ℝ) (c : ℝ) ↦ eAdd B acc (WithTop.some c)) (d x) ≤ d y ∧
      d x + WithTop.some (G.walkWeight p) ≤ d y ∧ d x < ⊤ ∧ d y < ⊤ := by
  induction hxy with
  | @single b hxb =>
    obtain ⟨hadj, hdb, hle⟩ := hinv.pred_spec hxb
    have hdx : d x < ⊤ := by
      by_contra htop
      have hx : d x = ⊤ := top_unique (not_lt.mp htop)
      rw [hx, eAdd_top_left] at hle
      exact not_lt.mpr hle hdb
    refine ⟨Walk.single hadj, ?_, ?_, hdx, hdb⟩
    · rw [Walk.single_eq_snoc, Walk.arcCosts_snoc, Walk.arcCosts_nil, List.nil_append,
        List.foldl_cons, List.foldl_nil]
      exact hle
    · rw [walkWeight_single]
      exact (add_le_eAdd B (d x) (WithTop.some (G.cost x b))).trans hle
  | @tail b c _ hbc ih =>
    obtain ⟨p, hfold, hsum, hdx, _⟩ := ih
    obtain ⟨hadj, hdc, hle⟩ := hinv.pred_spec hbc
    refine ⟨p.snoc hadj, ?_, ?_, hdx, hdc⟩
    · rw [Walk.arcCosts_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact (eAdd_mono hfold le_rfl).trans hle
    · rw [walkWeight_snoc, WithTop.coe_add, ← add_assoc]
      exact (add_le_add hsum le_rfl).trans
        ((add_le_eAdd B (d b) (WithTop.some (G.cost b c))).trans hle)

/-- **Relaxation preserves `PredInv`**: in a graph with no traversable negative cycles,
strictly relaxing any arc `uv ∈ A` (setting `d(v) ← d(u) ⊕_B c(uv)` and `π(v) ← some u`)
preserves `PredInv` — in particular, `π` remains acyclic even in the presence of
zero-weight cycles. -/
theorem PredInv.relax {V : Type u} [DecidableEq V] {G : WeightedDigraph V} {B : ℝ}
    (hB : 0 ≤ B) (hneg : HasNoTraversableNegativeCycles G B) {s : V}
    {d : V → WithTop ℝ} {π : V → Option V} (hinv : PredInv G B s d π)
    {u v : V} (hadj : G.Adj u v)
    (hlt : eAdd B (d u) (WithTop.some (G.cost u v)) < d v) :
    PredInv G B s (Function.update d v (eAdd B (d u) (WithTop.some (G.cost u v))))
      (Function.update π v (some u)) := by
  have hvs : v ≠ s := by
    intro h
    subst h
    rw [hinv.dist_source] at hlt
    exact not_le.mpr hlt (zero_le_eAdd B _ _)
  have hlt_top : eAdd B (d u) (WithTop.some (G.cost u v)) < ⊤ := lt_of_lt_of_le hlt le_top
  have hdu_lt_top : d u < ⊤ := by
    by_contra htop
    have hu : d u = ⊤ := top_unique (not_lt.mp htop)
    rw [hu, eAdd_top_left] at hlt_top
    exact lt_irrefl _ hlt_top
  have huv : u ≠ v := by
    intro h
    subst h
    have htr : IsTraversable G B (Walk.single hadj) := by
      rw [← pathEnergeticCost_lt_top_iff, pathEnergeticCost_single G hB hadj]
      exact lt_of_le_of_lt (eAdd_mono (hinv.dist_nonneg u) le_rfl) hlt_top
    have hc_nn : 0 ≤ G.cost u u := by
      simpa only [walkWeight_single] using
        (hasNoTraversableNegativeCycles_iff.mp hneg) u (Walk.single hadj) htr
    have hge : d u ≤ eAdd B (d u) (WithTop.some (G.cost u u)) := by
      calc d u = d u + (0 : WithTop ℝ) := (add_zero _).symm
        _ ≤ d u + WithTop.some (G.cost u u) := add_le_add le_rfl (WithTop.coe_le_coe.mpr hc_nn)
        _ ≤ eAdd B (d u) (WithTop.some (G.cost u u)) := add_le_eAdd B _ _
    exact not_lt.mpr hge hlt
  have hd_le : ∀ w : V, Function.update d v (eAdd B (d u) (WithTop.some (G.cost u v))) w ≤ d w := by
    intro w
    by_cases hw : w = v
    · subst hw; simp [hlt.le]
    · simp [hw]
  refine
    { dist_source := by simp [hvs.symm, hinv.dist_source]
      pred_source := by simp [hvs.symm, hinv.pred_source]
      dist_nonneg := fun w ↦ by
        by_cases hw : w = v
        · subst hw; simp [zero_le_eAdd]
        · simp [hw, hinv.dist_nonneg w]
      has_pred_of_lt_top := fun w hws hwlt ↦ by
        by_cases hw : w = v
        · subst hw; simp
        · simp only [Function.update_of_ne hw] at hwlt ⊢
          exact hinv.has_pred_of_lt_top w hws hwlt
      pred_none_of_top := fun w hwtop ↦ by
        by_cases hw : w = v
        · subst hw
          simp only [Function.update_self] at hwtop
          exact absurd hwtop (ne_of_lt hlt_top)
        · simp only [Function.update_of_ne hw] at hwtop ⊢
          exact hinv.pred_none_of_top w hwtop
      pred_spec := fun {a b} hab ↦ by
        by_cases hb : b = v
        · subst hb
          simp only [Function.update_self, Option.some.injEq] at hab
          subst hab
          refine ⟨hadj, by simp [hlt_top], ?_⟩
          simp only [Function.update_self, Function.update_of_ne huv]
          exact le_rfl
        · simp only [Function.update_of_ne hb] at hab ⊢
          obtain ⟨h1, h2, h3⟩ := hinv.pred_spec hab
          exact ⟨h1, h2, (eAdd_mono (hd_le a) le_rfl).trans h3⟩
      acyclic := fun w hcyc ↦ ?_ }
  let R := fun a b ↦ π b = some a
  let R' := fun a b ↦ Function.update π v (some u) b = some a
  have hstep_R' : ∀ a b, R' a b → (b = v ∧ a = u) ∨ (b ≠ v ∧ R a b) := by
    intro a b hab
    by_cases hb : b = v
    · left
      subst hb
      simp only [R', Function.update_self, Option.some.injEq] at hab
      exact ⟨rfl, hab.symm⟩
    · right
      exact ⟨hb, by simpa only [R', Function.update_of_ne hb] using hab⟩
  have hdecomp : ∀ a b, Relation.TransGen R' a b →
      Relation.TransGen R a b ∨
        (Relation.ReflTransGen R a u ∧ Relation.ReflTransGen R v b) := by
    intro a b h
    induction h with
    | @single b hab =>
      rcases hstep_R' a b hab with ⟨rfl, rfl⟩ | ⟨_, hR⟩
      · exact Or.inr ⟨.refl, .refl⟩
      · exact Or.inl (.single hR)
    | @tail b c _ hbc ih =>
      rcases hstep_R' b c hbc with ⟨rfl, rfl⟩ | ⟨_, hR⟩
      · rcases ih with hR_au | ⟨h1, _⟩
        · exact Or.inr ⟨hR_au.to_reflTransGen, .refl⟩
        · exact Or.inr ⟨h1, .refl⟩
      · rcases ih with hR_ab | ⟨h1, h2⟩
        · exact Or.inl (.tail hR_ab hR)
        · exact Or.inr ⟨h1, .tail h2 hR⟩
  rcases hdecomp w w hcyc with hRww | ⟨hwu, hvw⟩
  · exact hinv.acyclic w hRww
  · have hvu_rt : Relation.ReflTransGen R v u := hvw.trans hwu
    have hvu : Relation.TransGen R v u := by
      cases Relation.reflTransGen_iff_eq_or_transGen.mp hvu_rt with
      | inl heq => exact absurd heq huv
      | inr ht => exact ht
    obtain ⟨p, hfold, hsum, hdv_lt, _⟩ := pred_transGen_walk hinv hvu
    have hC_tr : IsTraversable G B (p.snoc hadj) := by
      rw [← pathEnergeticCost_lt_top_iff, pathEnergeticCost_eq_foldl G hB, Walk.arcCosts_snoc,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      have h1 := foldl_eAdd_mono (B := B) (hinv.dist_nonneg v) p.arcCosts
      exact lt_of_le_of_lt (eAdd_mono (h1.trans hfold) le_rfl) (lt_of_lt_of_le hlt le_top)
    have hC_nn : 0 ≤ G.walkWeight (p.snoc hadj) :=
      (hasNoTraversableNegativeCycles_iff.mp hneg) v (p.snoc hadj) hC_tr
    rw [walkWeight_snoc] at hC_nn
    obtain ⟨rv, hrv⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hdv_lt)
    obtain ⟨ru, hru⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hdu_lt_top)
    rw [← hrv, ← hru] at hsum hlt
    have hsum' : rv + G.walkWeight p ≤ ru := by
      simpa only [← WithTop.coe_add, WithTop.coe_le_coe] using hsum
    have h1 : ((ru + G.cost u v : ℝ) : WithTop ℝ) < (rv : WithTop ℝ) := by
      calc ((ru + G.cost u v : ℝ) : WithTop ℝ)
          = (ru : WithTop ℝ) + (G.cost u v : WithTop ℝ) := WithTop.coe_add ru (G.cost u v)
        _ ≤ eAdd B (ru : WithTop ℝ) (G.cost u v : WithTop ℝ) := add_le_eAdd B _ _
        _ < (rv : WithTop ℝ) := hlt
    have hlt' : ru + G.cost u v < rv := WithTop.coe_lt_coe.mp h1
    linarith

/-- **Conversion from `PredInv` to `IsMinEnergeticTree`**: on a finite graph, once `d`
equals `δ_B(s, ·)` everywhere, any `π` satisfying `PredInv G B s d π` defines a spanning
out-arborescence of minimum energetic paths from `s` to all reachable vertices
(`main.tex:276, 392`). -/
theorem PredInv.toIsMinEnergeticTree {V : Type u} [Finite V] {G : WeightedDigraph V} {B : ℝ}
    (hB : 0 ≤ B) {s : V} {d : V → WithTop ℝ} {π : V → Option V}
    (hinv : PredInv G B s d π) (hopt : ∀ v : V, d v = energeticCost G B s v) :
    IsMinEnergeticTree G B s π := by
  classical
  let parent : V → V := fun v ↦ (π v).getD v
  have hbranch : (Digraph.branchingDigraph parent).IsBranching := by
    refine ⟨fun u₁ u₂ v h1 h2 ↦ h1.2.symm.trans h2.2, fun v hc ↦ hinv.acyclic v ?_⟩
    refine Relation.TransGen.mono (fun a b hab ↦ ?_) v v hc
    obtain ⟨hne, heq⟩ := hab
    cases hπ : π b with
    | none => simp [parent, hπ] at hne
    | some u =>
      simp only [parent, hπ, Option.getD_some] at heq
      rw [heq]
  have hfix : ∀ v : V, ∃ k : ℕ, parent (parent^[k] v) = parent^[k] v :=
    Digraph.isBranching_branchingDigraph_iff.mp hbranch
  have hparent_reach : ∀ v : V, energeticCost G B s v < ⊤ →
      energeticCost G B s (parent v) < ⊤ := by
    intro v hv
    cases hπ : π v with
    | none => simpa [parent, hπ] using hv
    | some u =>
      simp only [parent, hπ, Option.getD_some]
      obtain ⟨_, hdv, hle⟩ := hinv.pred_spec hπ
      rw [← hopt u]
      by_contra htop
      have hu : d u = ⊤ := top_unique (not_lt.mp htop)
      rw [hu, eAdd_top_left] at hle
      exact not_lt.mpr hle hdv
  have hiter_reach : ∀ (k : ℕ) (v : V), energeticCost G B s v < ⊤ →
      energeticCost G B s (parent^[k] v) < ⊤ := by
    intro k
    induction k with
    | zero => intro v hv; exact hv
    | succ k ih =>
      intro v hv
      rw [Function.iterate_succ_apply']
      exact hparent_reach _ (ih v hv)
  have hfix_eq_s : ∀ v : V, energeticCost G B s v < ⊤ → parent v = v → v = s := by
    intro v hv hfv
    by_contra hvs
    have hsome : (π v).isSome := hinv.has_pred_of_lt_top v hvs (by rwa [hopt v])
    obtain ⟨u, hπ⟩ := Option.isSome_iff_exists.mp hsome
    simp only [parent, hπ, Option.getD_some] at hfv
    subst hfv
    exact hinv.acyclic u (.single hπ)
  have hreach_s : ∀ v : V, energeticCost G B s v < ⊤ → ∃ k : ℕ, parent^[k] v = s := by
    intro v hv
    obtain ⟨k, hk⟩ := hfix v
    exact ⟨k, hfix_eq_s _ (hiter_reach k v hv) hk⟩
  have hwalk_of_iter : ∀ (k : ℕ) (v : V), energeticCost G B s v < ⊤ → parent^[k] v = s →
      ∃ p : G.Walk s v, Walk.UsesPred π p ∧ pathEnergeticCost G B p ≤ d v := by
    intro k
    induction k with
    | zero =>
      intro v _ hvs
      simp only [Function.iterate_zero, id_eq] at hvs
      subst hvs
      exact ⟨Walk.nil, Walk.usesPred_nil π v, by rw [pathEnergeticCost_nil, hinv.dist_source]⟩
    | succ k ih =>
      intro v hv hk
      by_cases hvs : v = s
      · subst hvs
        exact ⟨Walk.nil, Walk.usesPred_nil π v, by rw [pathEnergeticCost_nil, hinv.dist_source]⟩
      · obtain ⟨u, hπ⟩ := Option.isSome_iff_exists.mp
          (hinv.has_pred_of_lt_top v hvs (by rwa [hopt v]))
        have hpu : parent v = u := by simp [parent, hπ]
        have hu_reach : energeticCost G B s u < ⊤ := hpu ▸ hparent_reach v hv
        rw [Function.iterate_succ_apply, hpu] at hk
        obtain ⟨p, huses, hcost⟩ := ih u hu_reach hk
        obtain ⟨hadj, _, hle⟩ := hinv.pred_spec hπ
        refine ⟨p.snoc hadj, (Walk.usesPred_snoc π p hadj).mpr ⟨huses, hπ⟩, ?_⟩
        rw [pathEnergeticCost_cons G hB p hadj]
        exact (eAdd_mono hcost le_rfl).trans hle
  let R := {v : V // energeticCost G B s v < ⊤}
  let rParent : R → R := fun v ↦ ⟨parent v.1, hparent_reach v.1 v.2⟩
  have hrParent_iter : ∀ (k : ℕ) (v : R), (rParent^[k] v).1 = parent^[k] v.1 := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg parent (ih v)
  have hdigraph_eq :
      reachablePredDigraph G B s π =
        Digraph.outParentDigraph ⟨s, energeticCost_self_lt_top G B s⟩ rParent := by
    ext a b
    rw [reachablePredDigraph_adj, Digraph.outParentDigraph_adj]
    constructor
    · intro hπ
      have hbs : b ≠ ⟨s, energeticCost_self_lt_top G B s⟩ := by
        intro h
        have : b.1 = s := congrArg Subtype.val h
        rw [this, hinv.pred_source] at hπ
        cases hπ
      refine ⟨hbs, Subtype.ext ?_⟩
      simp [rParent, parent, hπ]
    · rintro ⟨hbs, heq⟩
      have hne : b.1 ≠ s := fun h ↦ hbs (Subtype.ext h)
      have hb_lt : d b.1 < ⊤ := by rw [hopt b.1]; exact b.2
      obtain ⟨u, hπ⟩ := Option.isSome_iff_exists.mp (hinv.has_pred_of_lt_top b.1 hne hb_lt)
      have hu : u = a.1 := by
        have hval := congrArg Subtype.val heq
        simpa only [rParent, parent, hπ, Option.getD_some] using hval
      rw [hπ, hu]
  refine
    { root_pred := hinv.pred_source
      pred_adj := fun h ↦ (hinv.pred_spec h).1
      unreachable_pred := fun v hv ↦ hinv.pred_none_of_top v
        (by rw [hopt v]; exact top_unique (not_lt.mp hv))
      isOutArborescence := by
        rw [hdigraph_eq, Digraph.isOutArborescence_outParentDigraph_iff]
        intro v
        obtain ⟨k, hk⟩ := hreach_s v.1 v.2
        exact ⟨k, Subtype.ext (by rw [hrParent_iter, hk])⟩
      exists_tree_min_path := fun v hv ↦ by
        obtain ⟨k, hk⟩ := hreach_s v hv
        obtain ⟨p, huses, hcost⟩ := hwalk_of_iter k v hv hk
        rw [hopt v] at hcost
        exact ⟨p, huses, le_antisymm hcost (energeticCost_le G B p)⟩ }

end Papers.arxiv_2305_19015

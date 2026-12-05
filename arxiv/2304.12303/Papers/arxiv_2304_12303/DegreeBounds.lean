module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason DiCicco, Henry Poskanzer, Daniel
   Reichman, "Inoculation strategies for bounded degree graphs", arXiv:2304.12303,
   https://arxiv.org/abs/2304.12303. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12303.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Price of Anarchy Bounds in Terms of Maximum Degree

Formalizes Section 2 (`section:degree`) of Mason DiCicco, Henry Poskanzer, and Daniel Reichman,
*Inoculation strategies for bounded degree graphs* (`arXiv:2304.12303`, `main.tex:247-282,
395-445`).

## Main definitions

* `Papers.arxiv_2304_12303.hubTreeGraph`: a connected `n`-vertex tree of exact maximum degree `Δ`
  constructed by attaching equally balanced paths to a chain of `k = ⌊√(n/Δ)⌋` hubs.

## Main results

* `inoculationPoA_le_of_maxDegree` / `inoculationPoA_le_sqrt_mul_maxDegree`: Theorem
  `th:poaDeltaUB` (`main.tex:251-265, 404-424`), proving `PoA(G) ≤ (√(n Δ + 1) + 1) / 2` for every
  connected `n`-node graph of maximum degree at most `Δ` and all `C, L > 0`, and hence
  `PoA(G) ≤ √(n Δ)` for all `n ≥ 2`.
* `exists_graph_inoculationPoA_ge_sqrt_mul_maxDegree`: Theorem `th:largerDeltaLB`
  (`main.tex:272-282, 427-436`), proving that for all `Δ ≥ 2`, `n ≥ 4 Δ - 2`, and `C ≥ L > 0`,
  there exists a connected `n`-vertex graph `G` with exact maximum degree `Δ` and
  `PoA(G) ≥ (L / (2 C + 7 L)) * √(n Δ)`.
* `not_connected_of_maxDegree_le_one` and `inoculationPoA_le_two_of_maxDegree_le_one`:
  sharpness/counterexample showing that `Δ ≥ 2` is necessary in Theorem `th:largerDeltaLB` (for
  `Δ = 1`, no connected graph exists for `n ≥ 3`, and even disconnected graphs of max degree `≤ 1`
  satisfy `PoA(G) ≤ 2` for all `n`).
-/

public section

namespace Papers.arxiv_2304_12303

open Finset Function SimpleGraph Cslib.GameTheory

section WalkBoundary

variable {V : Type*}

/-- From any walk starting at an insecure node and ending at an inoculated node, extract a
boundary edge `(x, y)` with `x` in the same attack-graph component as the start and `y`
inoculated. -/
private lemma exists_boundary_edge_of_walk {G : SimpleGraph V} {s : V → Bool}
    {u w : V} (p : G.Walk u w) (hu : s u = false) (hw : s w = true) :
    ∃ (x y : V) (hx : s x = false),
      s y = true ∧ G.Adj x y ∧ (attackGraph G s).Reachable ⟨u, hu⟩ ⟨x, hx⟩ := by
  induction p with
  | nil => rw [hu] at hw; exact Bool.noConfusion hw
  | @cons a b c hab q ih =>
    cases hsb : s b with
    | true => exact ⟨a, b, hu, hsb, hab, .rfl⟩
    | false =>
      obtain ⟨x, y, hx, hy, hxy, hreach⟩ := ih hsb hw
      have hstep : (attackGraph G s).Adj ⟨a, hu⟩ ⟨b, hsb⟩ :=
        (attackGraph_adj G s ⟨a, hu⟩ ⟨b, hsb⟩).mpr hab
      exact ⟨x, y, hx, hy, hxy, hstep.reachable.trans hreach⟩

end WalkBoundary

section UpperBound

variable {V : Type*} [Fintype V]

/-- In a connected graph of maximum degree at most `Δ`, inoculating a nonempty set `I_s` splits
the attack graph into at most `|I_s| * Δ` connected components (`main.tex:259, 412`). -/
theorem card_attackComponents_le_mul_maxDegree {G : SimpleGraph V} (hG : G.Connected)
    {Δ : ℕ} (hΔ : ∀ v : V, (G.neighborSet v).ncard ≤ Δ) (s : V → Bool)
    (hI : (inoculatedSet s).Nonempty) :
    (attackComponents G s).card ≤ (inoculatedSet s).card * Δ := by
  classical
  obtain ⟨w₀, hw₀⟩ := hI
  have hw₀' : s w₀ = true := mem_inoculatedSet.mp hw₀
  have hpick : ∀ K : (attackGraph G s).ConnectedComponent,
      ∃ e : V × V, e.1 ∈ inoculatedSet s ∧ G.Adj e.1 e.2 ∧
        ∃ h2 : s e.2 = false, (attackGraph G s).connectedComponentMk ⟨e.2, h2⟩ = K := by
    intro K
    obtain ⟨⟨u, hu⟩, hKu⟩ := K.exists_rep
    obtain ⟨p⟩ := hG u w₀
    obtain ⟨x, y, hx, hy, hxy, hreach⟩ := exists_boundary_edge_of_walk p hu hw₀'
    refine ⟨(y, x), mem_inoculatedSet.mpr hy, hxy.symm, hx, ?_⟩
    have hKu' : (attackGraph G s).connectedComponentMk ⟨u, hu⟩ = K := hKu
    rw [← hKu', SimpleGraph.ConnectedComponent.eq]
    exact hreach.symm
  let f : (attackGraph G s).ConnectedComponent → V × V := fun K ↦ (hpick K).choose
  let target : Finset (V × V) :=
    (inoculatedSet s).biUnion fun y ↦
      (G.neighborFinset y).map ⟨fun x ↦ (y, x), fun _ _ h ↦ by simpa using h⟩
  have hmaps : ∀ K ∈ attackComponents G s, f K ∈ target := by
    intro K _
    have hspec := (hpick K).choose_spec
    refine Finset.mem_biUnion.mpr ⟨(f K).1, hspec.1, ?_⟩
    refine Finset.mem_map.mpr ⟨(f K).2, ?_, rfl⟩
    exact (G.mem_neighborFinset _ _).mpr hspec.2.1
  have hinj : Set.InjOn f (attackComponents G s) := by
    intro K₁ _ K₂ _ hEq
    have h1 := (hpick K₁).choose_spec
    have h2 := (hpick K₂).choose_spec
    obtain ⟨hx1, hK1_eq⟩ := h1.2.2
    obtain ⟨hx2, hK2_eq⟩ := h2.2.2
    rw [← hK1_eq, ← hK2_eq]
    congr 1
    exact Subtype.ext (congrArg Prod.snd hEq)
  calc (attackComponents G s).card
      ≤ target.card := Finset.card_le_card_of_injOn f hmaps hinj
    _ ≤ ∑ y ∈ inoculatedSet s, ((G.neighborFinset y).map _).card := Finset.card_biUnion_le
    _ = ∑ y ∈ inoculatedSet s, (G.neighborFinset y).card := by simp
    _ ≤ ∑ _y ∈ inoculatedSet s, Δ := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        have hcoe : ((G.neighborFinset y : Finset V) : Set V) = G.neighborSet y := by
          ext x; simp
        rw [← Set.ncard_coe_finset, hcoe]
        exact hΔ y
    _ = (inoculatedSet s).card * Δ := by simp

/-- Pure-strategy social cost lower bound in terms of `n` and `Δ` (`main.tex:414-421`). -/
theorem socialCost_ge_of_maxDegree {G : SimpleGraph V} (hG : G.Connected)
    {Δ : ℕ} (hΔ : ∀ v : V, (G.neighborSet v).ncard ≤ Δ)
    {C L : ℝ} (hC : 0 < C) (hL : 0 < L) (s : V → Bool) :
    min C L * (2 * (Fintype.card V : ℝ) / (Real.sqrt ((Fintype.card V : ℝ) * Δ + 1) + 1)) ≤
      (inoculationGame G C L).socialCost s := by
  have : Nonempty V := hG.nonempty
  set n : ℕ := Fintype.card V with hn_def
  set γ : ℕ := (inoculatedSet s).card with hγ_def
  set ℓ : ℕ := (attackComponents G s).card with hℓ_def
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * Δ + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((n : ℝ) * Δ + 1) := Real.sqrt_le_sqrt (by
          have : (0 : ℝ) ≤ (n : ℝ) * (Δ : ℝ) := by positivity
          linarith)
  have hdenom_pos : 0 < Real.sqrt ((n : ℝ) * Δ + 1) + 1 := by linarith
  have hfactor_le_n :
      2 * (n : ℝ) / (Real.sqrt ((n : ℝ) * Δ + 1) + 1) ≤ (n : ℝ) := by
    rw [div_le_iff₀ hdenom_pos]
    nlinarith
  have hγ_le_n : γ ≤ n := Finset.card_le_univ _
  by_cases hγ0 : γ = 0
  · have hs0 : s = fun _ ↦ false := by
      funext v
      cases hsv : s v with
      | false => rfl
      | true =>
        have hmem : v ∈ inoculatedSet s := mem_inoculatedSet.mpr hsv
        have : 0 < γ := Finset.card_pos.mpr ⟨v, hmem⟩
        omega
    have hsc : (inoculationGame G C L).socialCost s = L * (n : ℝ) := by
      rw [hs0]; unfold CostGame.socialCost
      simp only [inoculationGame_cost, Bool.false_eq_true, ↓reduceIte,
        compSize_allFalse_of_connected hG]
      have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      simp [← hn_def, mul_div_cancel_right₀ L hn0, mul_comm]
    rw [hsc]
    calc min C L * (2 * (n : ℝ) / (Real.sqrt ((n : ℝ) * Δ + 1) + 1))
        ≤ min C L * (n : ℝ) := mul_le_mul_of_nonneg_left hfactor_le_n (le_min hC.le hL.le)
      _ ≤ L * (n : ℝ) := mul_le_mul_of_nonneg_right (min_le_right C L) hn_pos.le
  · by_cases hγn : γ = n
    · have hsc_ge : C * (n : ℝ) ≤ (inoculationGame G C L).socialCost s := by
        rw [socialCost_pure_eq, ← hγ_def, ← hn_def]
        have hsum_nn : 0 ≤ (L / (n : ℝ)) *
            ∑ K ∈ attackComponents G s, ((K.supp.ncard : ℝ) ^ 2) :=
          mul_nonneg (div_nonneg hL.le hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hγr : (γ : ℝ) = (n : ℝ) := by exact_mod_cast hγn
        rw [hγr]
        linarith
      calc min C L * (2 * (n : ℝ) / (Real.sqrt ((n : ℝ) * Δ + 1) + 1))
          ≤ min C L * (n : ℝ) := mul_le_mul_of_nonneg_left hfactor_le_n (le_min hC.le hL.le)
        _ ≤ C * (n : ℝ) := mul_le_mul_of_nonneg_right (min_le_left C L) hn_pos.le
        _ ≤ (inoculationGame G C L).socialCost s := hsc_ge
    · have hγ_pos : 0 < γ := Nat.pos_of_ne_zero hγ0
      have hγ_lt : γ < n := lt_of_le_of_ne hγ_le_n hγn
      have hI_ne : (inoculatedSet s).Nonempty := Finset.card_pos.mp hγ_pos
      have hℓ_le : ℓ ≤ γ * Δ := card_attackComponents_le_mul_maxDegree hG hΔ s hI_ne
      have hsum_nat : ∑ K ∈ attackComponents G s, K.supp.ncard = n - γ :=
        sum_attackComponents_ncard G s
      have hℓ_pos : 0 < ℓ := by
        by_contra h0
        have hℓ0 : ℓ = 0 := by omega
        have hemp : attackComponents G s = ∅ := Finset.card_eq_zero.mp hℓ0
        rw [hemp, Finset.sum_empty] at hsum_nat
        omega
      have hΔ_pos : 0 < Δ := by
        by_contra h0
        have hΔ0 : Δ = 0 := by omega
        rw [hΔ0, mul_zero] at hℓ_le
        omega
      have hγ_rpos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr hγ_pos
      have hℓ_rpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ_pos
      have hΔ_rpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ_pos
      have hsum_real : ∑ K ∈ attackComponents G s, (K.supp.ncard : ℝ) = (n : ℝ) - (γ : ℝ) := by
        rw [← Nat.cast_sum, hsum_nat, Nat.cast_sub hγ_le_n]
      have hcs : ((n : ℝ) - (γ : ℝ)) ^ 2 ≤
          (ℓ : ℝ) * ∑ K ∈ attackComponents G s, ((K.supp.ncard : ℝ) ^ 2) := by
        rw [← hsum_real, hℓ_def]
        exact sq_sum_le_card_mul_sum_sq
      have hsum_sq_ge :
          ((n : ℝ) - (γ : ℝ)) ^ 2 / ((γ : ℝ) * (Δ : ℝ)) ≤
            ∑ K ∈ attackComponents G s, ((K.supp.ncard : ℝ) ^ 2) := by
        have hℓ_rle : (ℓ : ℝ) ≤ (γ : ℝ) * (Δ : ℝ) := by exact_mod_cast hℓ_le
        calc ((n : ℝ) - (γ : ℝ)) ^ 2 / ((γ : ℝ) * (Δ : ℝ))
            ≤ ((n : ℝ) - (γ : ℝ)) ^ 2 / (ℓ : ℝ) :=
              div_le_div_of_nonneg_left (sq_nonneg _) hℓ_rpos hℓ_rle
          _ ≤ ∑ K ∈ attackComponents G s, ((K.supp.ncard : ℝ) ^ 2) :=
              (div_le_iff₀' hℓ_rpos).mpr hcs
      have hcost_ge :
          min C L * ((γ : ℝ) + ((n : ℝ) - (γ : ℝ)) ^ 2 / ((n : ℝ) * (γ : ℝ) * (Δ : ℝ))) ≤
            (inoculationGame G C L).socialCost s := by
        rw [socialCost_pure_eq, ← hγ_def, ← hn_def]
        have h1 : min C L * (γ : ℝ) ≤ C * (γ : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_left C L) hγ_rpos.le
        have h2 : min C L * (((n : ℝ) - (γ : ℝ)) ^ 2 / ((n : ℝ) * (γ : ℝ) * (Δ : ℝ))) ≤
            (L / (n : ℝ)) * ∑ K ∈ attackComponents G s, ((K.supp.ncard : ℝ) ^ 2) := by
          calc min C L * (((n : ℝ) - (γ : ℝ)) ^ 2 / ((n : ℝ) * (γ : ℝ) * (Δ : ℝ)))
              = (min C L / (n : ℝ)) * (((n : ℝ) - (γ : ℝ)) ^ 2 / ((γ : ℝ) * (Δ : ℝ))) := by
                ring
            _ ≤ (L / (n : ℝ)) * ∑ K ∈ attackComponents G s, ((K.supp.ncard : ℝ) ^ 2) := by
                gcongr
                exact min_le_right C L
        linarith
      have hamgm :
          2 * (n : ℝ) / (Real.sqrt ((n : ℝ) * Δ + 1) + 1) ≤
            (γ : ℝ) + ((n : ℝ) - (γ : ℝ)) ^ 2 / ((n : ℝ) * (γ : ℝ) * (Δ : ℝ)) := by
        have hconj :
            2 * (n : ℝ) / (Real.sqrt ((n : ℝ) * Δ + 1) + 1) =
              2 * (Real.sqrt ((n : ℝ) * Δ + 1) - 1) / (Δ : ℝ) := by
          have hsq : Real.sqrt ((n : ℝ) * Δ + 1) ^ 2 = (n : ℝ) * Δ + 1 :=
            Real.sq_sqrt (by positivity)
          rw [div_eq_div_iff hdenom_pos.ne' hΔ_rpos.ne']
          nlinarith
        rw [hconj]
        have hdiff_nn : 0 ≤
            (Real.sqrt ((γ : ℝ) * ((n : ℝ) * Δ + 1) / (n : ℝ)) -
              Real.sqrt ((n : ℝ) / (γ : ℝ))) ^ 2 := sq_nonneg _
        have hsq1 : Real.sqrt ((γ : ℝ) * ((n : ℝ) * Δ + 1) / (n : ℝ)) ^ 2 =
            (γ : ℝ) * ((n : ℝ) * Δ + 1) / (n : ℝ) := Real.sq_sqrt (by positivity)
        have hsq2 : Real.sqrt ((n : ℝ) / (γ : ℝ)) ^ 2 = (n : ℝ) / (γ : ℝ) :=
          Real.sq_sqrt (by positivity)
        have hprod :
            Real.sqrt ((γ : ℝ) * ((n : ℝ) * Δ + 1) / (n : ℝ)) *
              Real.sqrt ((n : ℝ) / (γ : ℝ)) = Real.sqrt ((n : ℝ) * Δ + 1) := by
          rw [← Real.sqrt_mul (by positivity)]
          congr 1
          field_simp
        have hkey :
            2 * Real.sqrt ((n : ℝ) * Δ + 1) ≤
              (γ : ℝ) * ((n : ℝ) * Δ + 1) / (n : ℝ) + (n : ℝ) / (γ : ℝ) := by
          nlinarith
        have hid :
            ((γ : ℝ) + ((n : ℝ) - (γ : ℝ)) ^ 2 / ((n : ℝ) * (γ : ℝ) * (Δ : ℝ))) * (Δ : ℝ) =
              (γ : ℝ) * ((n : ℝ) * Δ + 1) / (n : ℝ) + (n : ℝ) / (γ : ℝ) - 2 := by
          field_simp
          ring
        rw [div_le_iff₀ hΔ_rpos, hid]
        linarith
      exact (mul_le_mul_of_nonneg_left hamgm (le_min hC.le hL.le)).trans hcost_ge

/-- **Theorem `th:poaDeltaUB`** (`main.tex:251-265, 404-424`, exact constant form): for every
connected finite graph `G` on `n` vertices with maximum degree at most `Δ` and all `C, L > 0`,
`PoA(G) ≤ (√(n Δ + 1) + 1) / 2`. -/
theorem inoculationPoA_le_of_maxDegree [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    {Δ : ℕ} (hΔ : ∀ v : V, (G.neighborSet v).ncard ≤ Δ)
    {C L : ℝ} (hC : 0 < C) (hL : 0 < L) :
    inoculationPoA G C L ≤
      (Real.sqrt ((Fintype.card V : ℝ) * (Δ : ℝ) + 1) + 1) / 2 := by
  have : Nonempty V := hG.nonempty
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm_pos : 0 < min C L := lt_min hC hL
  have hdenom_pos : 0 < Real.sqrt ((n : ℝ) * Δ + 1) + 1 := by positivity
  have hopt_ge :
      min C L * (2 * (n : ℝ) / (Real.sqrt ((n : ℝ) * Δ + 1) + 1)) ≤
        optCost (inoculationGame G C L) :=
    le_optCost_of_forall_pure _ (socialCost_ge_of_maxDegree hG hΔ hC hL)
  have hlb_pos : 0 < min C L * (2 * (n : ℝ) / (Real.sqrt ((n : ℝ) * Δ + 1) + 1)) := by
    positivity
  calc inoculationPoA G C L
      ≤ min C L * (n : ℝ) / optCost (inoculationGame G C L) :=
        inoculationPoA_le_min_mul_card_div_optCost G hC hL
    _ ≤ min C L * (n : ℝ) /
          (min C L * (2 * (n : ℝ) / (Real.sqrt ((n : ℝ) * Δ + 1) + 1))) :=
        div_le_div_of_nonneg_left (by positivity) hlb_pos hopt_ge
    _ = (Real.sqrt ((n : ℝ) * Δ + 1) + 1) / 2 := by
        field_simp

/-- **Theorem `th:poaDeltaUB`** (`main.tex:251-254`, `√(n Δ)` form): for every connected finite
graph `G` on `n ≥ 2` vertices with maximum degree at most `Δ` and all `C, L > 0`,
`PoA(G) ≤ √(n Δ)`. -/
theorem inoculationPoA_le_sqrt_mul_maxDegree [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) {Δ : ℕ} (hΔ : ∀ v : V, (G.neighborSet v).ncard ≤ Δ)
    {C L : ℝ} (hC : 0 < C) (hL : 0 < L) :
    inoculationPoA G C L ≤ Real.sqrt ((Fintype.card V : ℝ) * (Δ : ℝ)) := by
  have hΔ_pos : 1 ≤ Δ := by
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, huv⟩ := hnt
    obtain ⟨p⟩ := hG u v
    cases p with
    | nil => exact (huv rfl).elim
    | @cons _ w _ huw _ =>
      have h1 : 1 ≤ (G.neighborSet u).ncard := by
        have hne : (G.neighborSet u).Nonempty := ⟨w, huw⟩
        exact (Set.ncard_pos (Set.toFinite _)).mpr hne
      exact h1.trans (hΔ u)
  have hx : (2 : ℝ) ≤ (Fintype.card V : ℝ) * (Δ : ℝ) := by
    have h1 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    have h2 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_pos
    nlinarith
  have hstep :
      (Real.sqrt ((Fintype.card V : ℝ) * (Δ : ℝ) + 1) + 1) / 2 ≤
        Real.sqrt ((Fintype.card V : ℝ) * (Δ : ℝ)) := by
    set x : ℝ := (Fintype.card V : ℝ) * (Δ : ℝ)
    have hsq1 : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
    have hsq2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
    have hsx_ge : (1 : ℝ) ≤ Real.sqrt x := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have h4 : 4 * Real.sqrt x ≤ 3 * x := by
      have h16 : (4 * Real.sqrt x) ^ 2 ≤ (3 * x) ^ 2 := by nlinarith
      nlinarith
    have hkey : Real.sqrt (x + 1) ≤ 2 * Real.sqrt x - 1 := by
      have h2nn : 0 ≤ 2 * Real.sqrt x - 1 := by linarith
      have hsq_le : Real.sqrt (x + 1) ^ 2 ≤ (2 * Real.sqrt x - 1) ^ 2 := by nlinarith
      nlinarith [Real.sqrt_nonneg (x + 1)]
    linarith
  exact (inoculationPoA_le_of_maxDegree hG hΔ hC hL).trans hstep

end UpperBound

section LowerBoundConstruction

/-- Hub assignment for leg `r < k * (Δ - 2) + 2` in `hubTreeGraph k Δ n`. -/
def hubTreeLegHub (k Δ r : ℕ) : ℕ :=
  if k ≤ 1 then 0
  else if r < Δ - 1 then 0
  else if r < Δ - 1 + (k - 2) * (Δ - 2) then 1 + (r - (Δ - 1)) / (Δ - 2)
  else k - 1

/-- Parent function on `ℕ` defining the hub-tree on `n` vertices with `k` hubs and maximum degree
`Δ` (for `Δ ≥ 3`, `k ≥ 1`). -/
def hubTreeParent (k Δ j : ℕ) : ℕ :=
  let M := k * (Δ - 2) + 2
  if j < k then j - 1
  else if j - k < M then hubTreeLegHub k Δ (j - k)
  else j - M

private lemma hubTreeLegHub_lt {k Δ r : ℕ} (hk : 1 ≤ k) :
    hubTreeLegHub k Δ r < k := by
  unfold hubTreeLegHub
  split_ifs with h1 h2 h3
  · omega
  · omega
  · have hdiv : (r - (Δ - 1)) / (Δ - 2) < k - 2 := by
      apply Nat.div_lt_of_lt_mul
      rw [Nat.mul_comm]
      omega
    omega
  · omega

private lemma hubTreeParent_lt {k Δ j : ℕ} (hk : 1 ≤ k) (hj : 0 < j) :
    hubTreeParent k Δ j < j := by
  unfold hubTreeParent
  dsimp only
  split_ifs with h1 h2
  · omega
  · exact lt_of_lt_of_le (hubTreeLegHub_lt hk) (by omega)
  · omega

/-- Connected `n`-vertex tree of maximum degree `Δ` formed by connecting `k` hubs in a path and
distributing the remaining `n - k` vertices evenly across `M = k * (Δ - 2) + 2` paths attached to
the hubs. -/
def hubTreeGraph (k Δ n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧
    ((0 < v.1 ∧ hubTreeParent k Δ v.1 = u.1) ∨ (0 < u.1 ∧ hubTreeParent k Δ u.1 = v.1))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma hubTreeGraph_connected {k Δ n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (hubTreeGraph k Δ n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hzero : ∀ m (hm : m < n), (hubTreeGraph k Δ n).Reachable ⟨m, hm⟩ ⟨0, hn⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      by_cases hm0 : m = 0
      · subst hm0; exact .rfl
      · have hpos : 0 < m := Nat.pos_of_ne_zero hm0
        have hlt : hubTreeParent k Δ m < m := hubTreeParent_lt hk hpos
        have hadj : (hubTreeGraph k Δ n).Adj ⟨m, hm⟩ ⟨hubTreeParent k Δ m, by omega⟩ :=
          ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega, Or.inr ⟨hpos, rfl⟩⟩
        exact hadj.reachable.trans (ih _ hlt (by omega))
  refine ⟨fun u v ↦ (hzero u.1 u.2).trans (hzero v.1 v.2).symm⟩

private lemma card_filter_hubTreeLegHub {k Δ h : ℕ} (hk : 1 ≤ k) (hΔ : 3 ≤ Δ) (hh : h < k) :
    ((Finset.range (k * (Δ - 2) + 2)).filter fun r ↦ hubTreeLegHub k Δ r = h).card =
      if k = 1 then Δ else if h = 0 ∨ h = k - 1 then Δ - 1 else Δ - 2 := by
  by_cases hk1 : k = 1
  · subst hk1
    have hh0 : h = 0 := by omega
    subst hh0
    have hall : (Finset.range (1 * (Δ - 2) + 2)).filter (fun r ↦ hubTreeLegHub 1 Δ r = 0) =
        Finset.range Δ := by
      ext r
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      simp only [hubTreeLegHub, le_refl, ↓reduceIte, and_true]
      omega
    rw [hall, Finset.card_range]
    simp
  · have hk2 : 2 ≤ k := by omega
    have hnk1 : ¬ k ≤ 1 := by omega
    simp only [hk1, ↓reduceIte]
    by_cases hh0 : h = 0
    · subst hh0
      have hset : (Finset.range (k * (Δ - 2) + 2)).filter (fun r ↦ hubTreeLegHub k Δ r = 0) =
          Finset.range (Δ - 1) := by
        ext r
        rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
        constructor
        · rintro ⟨_, hr⟩
          unfold hubTreeLegHub at hr
          simp only [hnk1, ↓reduceIte] at hr
          split_ifs at hr with hlt1 hlt2
          · exact hlt1
          · exact False.elim (by simp at hr)
          · omega
        · intro hr
          have hlt : r < k * (Δ - 2) + 2 := by
            have : 2 * (Δ - 2) ≤ k * (Δ - 2) := Nat.mul_le_mul_right _ hk2
            omega
          refine ⟨hlt, ?_⟩
          unfold hubTreeLegHub
          simp [hnk1, hr]
      rw [hset, Finset.card_range]
      simp
    · by_cases hhk : h = k - 1
      · subst hhk
        let a := Δ - 1 + (k - 2) * (Δ - 2)
        have ha_eq : k * (Δ - 2) + 2 - a = Δ - 1 := by
          have hmul : k * (Δ - 2) = (k - 2) * (Δ - 2) + 2 * (Δ - 2) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hk2]
          omega
        have hset : (Finset.range (k * (Δ - 2) + 2)).filter
            (fun r ↦ hubTreeLegHub k Δ r = k - 1) = Finset.Ico a (k * (Δ - 2) + 2) := by
          ext r
          rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          constructor
          · rintro ⟨hrM, heq⟩
            refine ⟨?_, hrM⟩
            unfold hubTreeLegHub at heq
            simp only [hnk1, ↓reduceIte] at heq
            split_ifs at heq with hlt1 hlt2
            · omega
            · have hdiv : (r - (Δ - 1)) / (Δ - 2) < k - 2 := by
                apply Nat.div_lt_of_lt_mul; rw [Nat.mul_comm]; omega
              omega
            · omega
          · rintro ⟨har, hrM⟩
            refine ⟨hrM, ?_⟩
            unfold hubTreeLegHub
            have h1 : ¬ r < Δ - 1 := by omega
            have h2 : ¬ r < Δ - 1 + (k - 2) * (Δ - 2) := by omega
            simp [hnk1, h1, h2]
        rw [hset, Nat.card_Ico, ha_eq]
        simp
      · have hhi : 1 ≤ h ∧ h < k - 1 := by omega
        let a := Δ - 1 + (h - 1) * (Δ - 2)
        let b := Δ - 1 + h * (Δ - 2)
        have hmul_b : h * (Δ - 2) = (h - 1) * (Δ - 2) + (Δ - 2) := by
          calc h * (Δ - 2) = ((h - 1) + 1) * (Δ - 2) := by rw [Nat.sub_add_cancel hhi.1]
            _ = (h - 1) * (Δ - 2) + (Δ - 2) := by rw [Nat.add_mul, one_mul]
        have hba : b - a = Δ - 2 := by omega
        have hb_le : b ≤ Δ - 1 + (k - 2) * (Δ - 2) := by
          have : h * (Δ - 2) ≤ (k - 2) * (Δ - 2) := Nat.mul_le_mul_right _ (by omega)
          omega
        have hM_ge : Δ - 1 + (k - 2) * (Δ - 2) ≤ k * (Δ - 2) + 2 := by
          have hmul : k * (Δ - 2) = (k - 2) * (Δ - 2) + 2 * (Δ - 2) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hk2]
          omega
        have hset : (Finset.range (k * (Δ - 2) + 2)).filter
            (fun r ↦ hubTreeLegHub k Δ r = h) = Finset.Ico a b := by
          ext r
          rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          constructor
          · rintro ⟨_, heq⟩
            unfold hubTreeLegHub at heq
            simp only [hnk1, ↓reduceIte] at heq
            split_ifs at heq with hlt1 hlt2
            · omega
            · have hq : (r - (Δ - 1)) / (Δ - 2) = h - 1 := by omega
              have hmod : (r - (Δ - 1)) % (Δ - 2) < Δ - 2 := Nat.mod_lt _ (by omega)
              have hdiv_eq := Nat.div_add_mod (r - (Δ - 1)) (Δ - 2)
              rw [hq] at hdiv_eq
              have hmul_c : (Δ - 2) * (h - 1) = (h - 1) * (Δ - 2) := Nat.mul_comm _ _
              omega
            · omega
          · rintro ⟨har, hrb⟩
            refine ⟨by omega, ?_⟩
            unfold hubTreeLegHub
            have h1 : ¬ r < Δ - 1 := by omega
            have h2 : r < Δ - 1 + (k - 2) * (Δ - 2) := by omega
            simp only [hnk1, h1, h2, ↓reduceIte]
            have hq : (r - (Δ - 1)) / (Δ - 2) = h - 1 := by
              have hmul_c : (Δ - 2) * (h - 1) = (h - 1) * (Δ - 2) := Nat.mul_comm _ _
              have hmul_d : (h - 1 + 1) * (Δ - 2) = h * (Δ - 2) := by
                rw [Nat.sub_add_cancel hhi.1]
              apply Nat.div_eq_of_lt_le
              · omega
              · omega
            omega
        rw [hset, Nat.card_Ico, hba]
        simp [hh0, hhk]

private lemma hubTreeGraph_degree_le {k Δ n : ℕ} (hk : 1 ≤ k) (hΔ : 3 ≤ Δ)
    (hkn : k + (k * (Δ - 2) + 2) ≤ n) (v : Fin n) :
    ((hubTreeGraph k Δ n).neighborSet v).ncard ≤ Δ := by
  classical
  set M := k * (Δ - 2) + 2 with hM_def
  change k + M ≤ n at hkn
  have hcoe : ((hubTreeGraph k Δ n).neighborSet v).ncard =
      ((hubTreeGraph k Δ n).neighborFinset v).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
  rw [hcoe]
  by_cases hv : v.1 < k
  · let pathNbrs : Finset (Fin n) :=
      Finset.univ.filter fun u : Fin n ↦ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∧ u.1 < k
    let legNbrs : Finset (Fin n) :=
      Finset.univ.filter fun u : Fin n ↦
        k ≤ u.1 ∧ u.1 - k < M ∧ hubTreeLegHub k Δ (u.1 - k) = v.1
    have hsub : (hubTreeGraph k Δ n).neighborFinset v ⊆ pathNbrs ∪ legNbrs := by
      intro u hu
      have hadj : (hubTreeGraph k Δ n).Adj v u := (mem_neighborFinset _ _ _).mp hu
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, pathNbrs, legNbrs]
      rcases hadj.2 with ⟨hu0, hpu⟩ | ⟨hv0, hpv⟩
      · unfold hubTreeParent at hpu
        dsimp only at hpu
        rw [← hM_def] at hpu
        split_ifs at hpu with h1 h2
        · left; exact ⟨Or.inr (by omega), h1⟩
        · right; exact ⟨by omega, h2, hpu⟩
        · omega
      · unfold hubTreeParent at hpv
        dsimp only at hpv
        simp only [hv, ↓reduceIte] at hpv
        left; exact ⟨Or.inl (by omega), by omega⟩
    have hleg_card : legNbrs.card =
        ((Finset.range M).filter fun r ↦ hubTreeLegHub k Δ r = v.1).card := by
      refine Finset.card_bij (fun u _ ↦ u.1 - k) ?_ ?_ ?_
      · intro u hu
        simp only [legNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu.2.1, hu.2.2⟩
      · intro u₁ hu₁ u₂ hu₂ hEq
        simp only [legNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
        exact Fin.ext (by omega)
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        exact ⟨⟨k + r, by omega⟩, by
          simp only [legNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by omega, by omega, by
            rw [Nat.add_sub_cancel_left]; exact hr.2⟩, by dsimp only; omega⟩
    have hpath_le : pathNbrs.card ≤
        if k = 1 then 0 else if v.1 = 0 ∨ v.1 = k - 1 then 1 else 2 := by
      by_cases hk1 : k = 1
      · simp only [hk1, ↓reduceIte]
        have hemp : pathNbrs = ∅ := by
          ext u; simp only [pathNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]; omega
        rw [hemp]; simp
      · simp only [hk1, ↓reduceIte]
        by_cases hv0 : v.1 = 0
        · simp only [hv0, true_or, ↓reduceIte]
          have hsub1 : pathNbrs ⊆ ({⟨1, by omega⟩} : Finset (Fin n)) := by
            intro u hu
            simp only [pathNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            simp only [Finset.mem_singleton]
            exact Fin.ext (by dsimp only; omega)
          exact (Finset.card_le_card hsub1).trans (by simp)
        · by_cases hvk : v.1 = k - 1
          · simp only [hvk, or_true, ↓reduceIte]
            have hsub1 : pathNbrs ⊆ ({⟨v.1 - 1, by omega⟩} : Finset (Fin n)) := by
              intro u hu
              simp only [pathNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu
              simp only [Finset.mem_singleton]
              exact Fin.ext (by dsimp only; omega)
            exact (Finset.card_le_card hsub1).trans (by simp)
          · simp only [hv0, hvk, or_self, ↓reduceIte]
            have hsub2 : pathNbrs ⊆
                ({⟨v.1 - 1, by omega⟩, ⟨v.1 + 1, by omega⟩} : Finset (Fin n)) := by
              intro u hu
              simp only [pathNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases hu.1 with h | h
              · left; exact Fin.ext (by dsimp only; omega)
              · right; exact Fin.ext (by dsimp only; omega)
            exact (Finset.card_le_card hsub2).trans Finset.card_le_two
    have hleg_eq := card_filter_hubTreeLegHub hk hΔ hv
    calc ((hubTreeGraph k Δ n).neighborFinset v).card
        ≤ (pathNbrs ∪ legNbrs).card := Finset.card_le_card hsub
      _ ≤ pathNbrs.card + legNbrs.card := Finset.card_union_le _ _
      _ ≤ Δ := by
          rw [hleg_card, hM_def, hleg_eq]
          split_ifs at hpath_le ⊢ <;> omega
  · have hvk : k ≤ v.1 := Nat.le_of_not_lt hv
    have hvpos : 0 < v.1 := by omega
    have hpar_lt : hubTreeParent k Δ v.1 < n := by
      have := hubTreeParent_lt (Δ := Δ) hk hvpos; omega
    let nbrs : Finset (Fin n) :=
      {⟨hubTreeParent k Δ v.1, hpar_lt⟩} ∪
        (if h : v.1 + M < n then {⟨v.1 + M, h⟩} else ∅)
    have hsub : (hubTreeGraph k Δ n).neighborFinset v ⊆ nbrs := by
      intro u hu
      have hadj : (hubTreeGraph k Δ n).Adj v u := (mem_neighborFinset _ _ _).mp hu
      simp only [nbrs, Finset.mem_union, Finset.mem_singleton]
      rcases hadj.2 with ⟨_, hpu⟩ | ⟨_, hpv⟩
      · right
        unfold hubTreeParent at hpu
        dsimp only at hpu
        rw [← hM_def] at hpu
        split_ifs at hpu with h1 h2
        · omega
        · have := hubTreeLegHub_lt (k := k) (Δ := Δ) (r := u.1 - k) hk; omega
        · have huv : u.1 = v.1 + M := by omega
          have hlt : v.1 + M < n := by omega
          simp only [hlt, ↓reduceDIte, Finset.mem_singleton]
          exact Fin.ext huv
      · left; exact Fin.ext hpv.symm
    calc ((hubTreeGraph k Δ n).neighborFinset v).card
        ≤ nbrs.card := Finset.card_le_card hsub
      _ ≤ 1 + (if h : v.1 + M < n then 1 else 0) := by
          refine (Finset.card_union_le _ _).trans ?_
          split_ifs <;> simp
      _ ≤ 2 := by split_ifs <;> omega
      _ ≤ Δ := by omega

private lemma hubTreeGraph_degree_zero_eq {k Δ n : ℕ} (hk : 1 ≤ k) (hΔ : 3 ≤ Δ)
    (hkn : k + (k * (Δ - 2) + 2) ≤ n) :
    ((hubTreeGraph k Δ n).neighborSet ⟨0, by omega⟩).ncard = Δ := by
  classical
  set M := k * (Δ - 2) + 2 with hM_def
  change k + M ≤ n at hkn
  have hcoe : ((hubTreeGraph k Δ n).neighborSet ⟨0, by omega⟩).ncard =
      ((hubTreeGraph k Δ n).neighborFinset ⟨0, by omega⟩).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
  rw [hcoe]
  by_cases hk1 : k = 1
  · subst hk1
    have hM_eq : M = Δ := by omega
    refine (Finset.card_bij (fun u _ ↦ u.1 - 1) ?_ ?_ ?_).trans (Finset.card_range Δ)
    · intro u hu
      have hadj : (hubTreeGraph 1 Δ n).Adj ⟨0, by omega⟩ u := (mem_neighborFinset _ _ _).mp hu
      rcases hadj.2 with ⟨hu0, hpu⟩ | ⟨hv0, _⟩
      · unfold hubTreeParent at hpu; dsimp only at hpu
        rw [← hM_def] at hpu
        split_ifs at hpu with h1 h2
        · omega
        · exact Finset.mem_range.mpr (by omega)
        · omega
      · dsimp only at hv0; omega
    · intro u₁ hu₁ u₂ hu₂ hEq
      have h1 : (hubTreeGraph 1 Δ n).Adj ⟨0, by omega⟩ u₁ := (mem_neighborFinset _ _ _).mp hu₁
      have h2 : (hubTreeGraph 1 Δ n).Adj ⟨0, by omega⟩ u₂ := (mem_neighborFinset _ _ _).mp hu₂
      have hu1 : 0 < u₁.1 := by
        rcases h1.2 with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · dsimp only at h; omega
      have hu2 : 0 < u₂.1 := by
        rcases h2.2 with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · dsimp only at h; omega
      exact Fin.ext (by omega)
    · intro r hr
      have hr' : r < Δ := Finset.mem_range.mp hr
      refine ⟨⟨1 + r, by omega⟩, (mem_neighborFinset _ _ _).mpr ?_, by dsimp only; omega⟩
      refine ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega,
        Or.inl ⟨by dsimp only; omega, ?_⟩⟩
      unfold hubTreeParent; dsimp only
      rw [← hM_def]
      have h1 : ¬ 1 + r < 1 := by omega
      have h2 : r < M := by omega
      simp [h1, h2, hubTreeLegHub]
  · have hk2 : 2 ≤ k := by omega
    have hM_ge : Δ - 1 ≤ M := by
      have : 2 * (Δ - 2) ≤ k * (Δ - 2) := Nat.mul_le_mul_right _ hk2
      omega
    refine (Finset.card_bij (fun u _ ↦ if u.1 = 1 then 0 else u.1 - k + 1) ?_ ?_ ?_).trans
      (Finset.card_range Δ)
    · intro u hu
      have hadj : (hubTreeGraph k Δ n).Adj ⟨0, by omega⟩ u := (mem_neighborFinset _ _ _).mp hu
      rcases hadj.2 with ⟨hu0, hpu⟩ | ⟨hv0, _⟩
      · unfold hubTreeParent at hpu; dsimp only at hpu
        rw [← hM_def] at hpu
        split_ifs at hpu with h1 h2
        · have hu1 : u.1 = 1 := by omega
          simp [hu1]; omega
        · unfold hubTreeLegHub at hpu
          have hnk1 : ¬ k ≤ 1 := by omega
          simp only [hnk1, ↓reduceIte] at hpu
          split_ifs at hpu with hr1 hr2
          · have hne1 : u.1 ≠ 1 := by omega
            simp only [hne1, ↓reduceIte, Finset.mem_range]
            omega
          · exact False.elim (by simp at hpu)
          · omega
        · omega
      · dsimp only at hv0; omega
    · intro u₁ hu₁ u₂ hu₂ hEq
      have h1 : (hubTreeGraph k Δ n).Adj ⟨0, by omega⟩ u₁ := (mem_neighborFinset _ _ _).mp hu₁
      have h2 : (hubTreeGraph k Δ n).Adj ⟨0, by omega⟩ u₂ := (mem_neighborFinset _ _ _).mp hu₂
      have hu_case : ∀ u : Fin n, (hubTreeGraph k Δ n).Adj ⟨0, by omega⟩ u →
          u.1 = 1 ∨ k ≤ u.1 := fun u hu ↦ by
        rcases hu.2 with ⟨_, hpu⟩ | ⟨hv0, _⟩
        · unfold hubTreeParent at hpu; dsimp only at hpu
          split_ifs at hpu with hlt _
          · left; omega
          · right; omega
          · right; omega
        · dsimp only at hv0; omega
      rcases hu_case u₁ h1 with h1a | h1b <;> rcases hu_case u₂ h2 with h2a | h2b
      · exact Fin.ext (by omega)
      · simp only [h1a, ↓reduceIte, show u₂.1 ≠ 1 by omega] at hEq; omega
      · simp only [h2a, ↓reduceIte, show u₁.1 ≠ 1 by omega] at hEq; omega
      · simp only [show u₁.1 ≠ 1 by omega, show u₂.1 ≠ 1 by omega, ↓reduceIte] at hEq
        exact Fin.ext (by omega)
    · intro r hr
      have hr' : r < Δ := Finset.mem_range.mp hr
      by_cases hr0 : r = 0
      · subst hr0
        refine ⟨⟨1, by omega⟩, (mem_neighborFinset _ _ _).mpr ?_, by simp⟩
        refine ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega,
          Or.inl ⟨by dsimp only; omega, ?_⟩⟩
        unfold hubTreeParent; dsimp only
        have h1 : (1 : ℕ) < k := by omega
        simp [h1]
      · refine ⟨⟨k + (r - 1), by omega⟩, (mem_neighborFinset _ _ _).mpr ?_, ?_⟩
        · refine ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega,
            Or.inl ⟨by dsimp only; omega, ?_⟩⟩
          unfold hubTreeParent; dsimp only
          rw [← hM_def]
          have h1 : ¬ k + (r - 1) < k := by omega
          have h2 : r - 1 < M := by omega
          simp only [h1, Nat.add_sub_cancel_left, h2, ↓reduceIte]
          unfold hubTreeLegHub
          have hnk1 : ¬ k ≤ 1 := by omega
          have hr1 : r - 1 < Δ - 1 := by omega
          simp [hnk1, hr1]
        · have hne1 : k + (r - 1) ≠ 1 := by omega
          dsimp only
          simp only [hne1, ↓reduceIte]
          omega

/-- In `hubTreeGraph k Δ n`, inoculating the `k` hubs `{0, ..., k - 1}` produces attack-graph
components of size at most `(n - k) / M + 1`. -/
private lemma hubTreeGraph_compSize_le {k Δ n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    let s : Fin n → Bool := fun v ↦ decide (v.1 < k)
    ∀ K ∈ attackComponents (hubTreeGraph k Δ n) s,
      K.supp.ncard ≤ (n - k) / (k * (Δ - 2) + 2) + 1 := by
  classical
  intro s K _
  set M := k * (Δ - 2) + 2 with hM_def
  have hM_pos : 0 < M := by omega
  obtain ⟨⟨u, hu⟩, hKu⟩ := K.exists_rep
  have hmod_adj : ∀ a b : {v : Fin n // s v = false},
      (attackGraph (hubTreeGraph k Δ n) s).Adj a b → (a.1.1 - k) % M = (b.1.1 - k) % M := by
    intro a b hab
    have hak : k ≤ a.1.1 := Nat.le_of_not_lt (by simpa [s] using a.2)
    have hbk : k ≤ b.1.1 := Nat.le_of_not_lt (by simpa [s] using b.2)
    rw [attackGraph_adj] at hab
    rcases hab.2 with ⟨_, hpb⟩ | ⟨_, hpa⟩
    · unfold hubTreeParent at hpb; dsimp only at hpb
      rw [← hM_def] at hpb
      have h1 : ¬ b.1.1 < k := by omega
      simp only [h1, ↓reduceIte] at hpb
      split_ifs at hpb with h2
      · have := hubTreeLegHub_lt (k := k) (Δ := Δ) (r := b.1.1 - k) hk; omega
      · have : b.1.1 - k = (a.1.1 - k) + M := by omega
        rw [this, Nat.add_mod_right]
    · unfold hubTreeParent at hpa; dsimp only at hpa
      rw [← hM_def] at hpa
      have h1 : ¬ a.1.1 < k := by omega
      simp only [h1, ↓reduceIte] at hpa
      split_ifs at hpa with h2
      · have := hubTreeLegHub_lt (k := k) (Δ := Δ) (r := a.1.1 - k) hk; omega
      · have : a.1.1 - k = (b.1.1 - k) + M := by omega
        rw [this, Nat.add_mod_right]
  have hmod_reach : ∀ {a b : {v : Fin n // s v = false}},
      (attackGraph (hubTreeGraph k Δ n) s).Reachable a b →
        (a.1.1 - k) % M = (b.1.1 - k) % M := by
    intro a b ⟨w⟩
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hmod_adj _ _ h).trans ih
  let S : Finset {v : Fin n // s v = false} := Finset.univ.filter fun v ↦ v ∈ K.supp
  have hcardK : K.supp.ncard = S.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [S]
  rw [hcardK]
  have hKu' : (attackGraph (hubTreeGraph k Δ n) s).connectedComponentMk ⟨u, hu⟩ = K := hKu
  rw [← Finset.card_range ((n - k) / M + 1)]
  refine Finset.card_le_card_of_injOn (fun v : {v : Fin n // s v = false} ↦ (v.1.1 - k) / M) ?_ ?_
  · intro v _
    dsimp only
    have hvk : k ≤ v.1.1 := Nat.le_of_not_lt (by simpa [s] using v.2)
    have hlt : v.1.1 - k < n - k := by omega
    have hle : (v.1.1 - k) / M ≤ (n - k) / M := Nat.div_le_div_right hlt.le
    exact Finset.mem_range.mpr (by omega)
  · intro v₁ hv₁ v₂ hv₂ hq
    dsimp only at hq
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    have hvk₁ : k ≤ v₁.1.1 := Nat.le_of_not_lt (by simpa [s] using v₁.2)
    have hvk₂ : k ≤ v₂.1.1 := Nat.le_of_not_lt (by simpa [s] using v₂.2)
    have hr₁ : (attackGraph (hubTreeGraph k Δ n) s).Reachable ⟨u, hu⟩ v₁ := by
      rw [← SimpleGraph.ConnectedComponent.eq, hKu']
      exact ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hv₁).symm
    have hr₂ : (attackGraph (hubTreeGraph k Δ n) s).Reachable ⟨u, hu⟩ v₂ := by
      rw [← SimpleGraph.ConnectedComponent.eq, hKu']
      exact ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hv₂).symm
    have hmod : (v₁.1.1 - k) % M = (v₂.1.1 - k) % M :=
      (hmod_reach hr₁).symm.trans (hmod_reach hr₂)
    have h1 := Nat.div_add_mod (v₁.1.1 - k) M
    have h2 := Nat.div_add_mod (v₂.1.1 - k) M
    have hmul : M * ((v₁.1.1 - k) / M) = M * ((v₂.1.1 - k) / M) := congrArg (M * ·) hq
    exact Subtype.ext (Fin.ext (by omega))

/-- **Theorem `th:largerDeltaLB`** (`main.tex:272-282, 427-436`): for all `Δ ≥ 2`, `n ≥ 4 Δ - 2`,
and `C ≥ L > 0`, there exists a connected `n`-vertex graph `G` of exact maximum degree `Δ` whose
Price of Anarchy satisfies `PoA(G) ≥ (L / (2 C + 7 L)) * √(n Δ)`. -/
theorem exists_graph_inoculationPoA_ge_sqrt_mul_maxDegree {Δ n : ℕ}
    (hΔ : 2 ≤ Δ) (hn : 4 * Δ - 2 ≤ n) {C L : ℝ} (hL : 0 < L) (hLC : L ≤ C) :
    ∃ G : SimpleGraph (Fin n),
      G.Connected ∧
      (∀ v : Fin n, (G.neighborSet v).ncard ≤ Δ) ∧
      (∃ v : Fin n, (G.neighborSet v).ncard = Δ) ∧
      (L / (2 * C + 7 * L)) * Real.sqrt ((n : ℝ) * (Δ : ℝ)) ≤ inoculationPoA G C L := by
  classical
  have hC : 0 < C := lt_of_lt_of_le hL hLC
  have hn_ge1 : 1 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn_ge1⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge1
  by_cases hΔ2 : Δ = 2
  · subst hΔ2
    refine ⟨SimpleGraph.pathGraph n, SimpleGraph.connected_pathGraph.mpr (by omega), ?_, ?_, ?_⟩
    · intro v
      have hcoe : ((SimpleGraph.pathGraph n).neighborSet v).ncard =
          ((SimpleGraph.pathGraph n).neighborFinset v).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
      rw [hcoe]
      let S : Finset (Fin n) :=
        (if h : 0 < v.1 then {⟨v.1 - 1, by omega⟩} else ∅) ∪
        (if h : v.1 + 1 < n then {⟨v.1 + 1, h⟩} else ∅)
      have hs : (SimpleGraph.pathGraph n).neighborFinset v ⊆ S := by
        intro u hu
        rw [mem_neighborFinset, SimpleGraph.pathGraph_adj] at hu
        simp only [S, Finset.mem_union]
        rcases hu with h | h
        · right
          have hvn : v.1 + 1 < n := by omega
          simp only [hvn, ↓reduceDIte, Finset.mem_singleton]
          exact Fin.ext (by dsimp only; omega)
        · left
          have hv0 : 0 < v.1 := by omega
          simp only [hv0, ↓reduceDIte, Finset.mem_singleton]
          exact Fin.ext (by dsimp only; omega)
      calc _ ≤ S.card := Finset.card_le_card hs
        _ ≤ (if h : 0 < v.1 then 1 else 0) + (if h : v.1 + 1 < n then 1 else 0) := by
            refine (Finset.card_union_le _ _).trans ?_
            split_ifs <;> simp
        _ ≤ 2 := by split_ifs <;> omega
    · refine ⟨⟨1, by omega⟩, ?_⟩
      have hcoe : ((SimpleGraph.pathGraph n).neighborSet ⟨1, by omega⟩).ncard =
          ((SimpleGraph.pathGraph n).neighborFinset ⟨1, by omega⟩).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
      rw [hcoe]
      have hset : (SimpleGraph.pathGraph n).neighborFinset ⟨1, by omega⟩ =
          {⟨0, by omega⟩, ⟨2, by omega⟩} := by
        ext u
        simp only [mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hset, Finset.card_pair]
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    · set B := Nat.sqrt n + 1
      have hB_pos : 0 < B := by omega
      let s : Fin n → Bool := fun v ↦ decide ((v.1 + 1) % B = 0)
      have hI_card : (inoculatedSet s).card ≤ n / B := by
        rw [← Finset.card_range (n / B)]
        refine Finset.card_le_card_of_injOn (fun v : Fin n ↦ (v.1 + 1) / B - 1) ?_ ?_
        · intro v hv
          dsimp only
          have hmod : (v.1 + 1) % B = 0 := by simpa [s] using mem_inoculatedSet.mp hv
          have h1 : B ≤ v.1 + 1 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod)
          have hq_pos : 1 ≤ (v.1 + 1) / B := Nat.div_pos h1 hB_pos
          have hq_le : (v.1 + 1) / B ≤ n / B := Nat.div_le_div_right (by omega)
          exact Finset.mem_range.mpr (by omega)
        · intro u hu v hv hEq
          dsimp only at hEq
          have hmu : (u.1 + 1) % B = 0 := by simpa [s] using mem_inoculatedSet.mp hu
          have hmv : (v.1 + 1) % B = 0 := by simpa [s] using mem_inoculatedSet.mp hv
          have h1u : B ≤ u.1 + 1 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmu)
          have h1v : B ≤ v.1 + 1 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmv)
          have hqu : 1 ≤ (u.1 + 1) / B := Nat.div_pos h1u hB_pos
          have hqv : 1 ≤ (v.1 + 1) / B := Nat.div_pos h1v hB_pos
          have hq : (u.1 + 1) / B = (v.1 + 1) / B := by omega
          have hdu := Nat.div_add_mod (u.1 + 1) B
          have hdv := Nat.div_add_mod (v.1 + 1) B
          have hmul : B * ((u.1 + 1) / B) = B * ((v.1 + 1) / B) := congrArg (B * ·) hq
          exact Fin.ext (by omega)
      have hcomp_le : ∀ K ∈ attackComponents (SimpleGraph.pathGraph n) s, K.supp.ncard ≤ B := by
        intro K _
        obtain ⟨⟨u, hu⟩, hKu⟩ := K.exists_rep
        have hKu' : (attackGraph (SimpleGraph.pathGraph n) s).connectedComponentMk ⟨u, hu⟩ = K :=
          hKu
        have hq_adj : ∀ a b : {v : Fin n // s v = false},
            (attackGraph (SimpleGraph.pathGraph n) s).Adj a b →
              (a.1.1 + 1) / B = (b.1.1 + 1) / B := by
          intro a b hab
          have hma : (a.1.1 + 1) % B ≠ 0 := by simpa [s] using a.2
          have hmb : (b.1.1 + 1) % B ≠ 0 := by simpa [s] using b.2
          rw [attackGraph_adj, SimpleGraph.pathGraph_adj] at hab
          have hda := Nat.div_add_mod (a.1.1 + 1) B
          have hdb := Nat.div_add_mod (b.1.1 + 1) B
          have hma_lt := Nat.mod_lt (a.1.1 + 1) hB_pos
          have hmb_lt := Nat.mod_lt (b.1.1 + 1) hB_pos
          rcases hab with h | h <;>
          · by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : B * ((a.1.1 + 1) / B + 1) ≤ B * ((b.1.1 + 1) / B) :=
                Nat.mul_le_mul_left B hlt
              rw [Nat.mul_add, mul_one] at this; omega
            · have : B * ((b.1.1 + 1) / B + 1) ≤ B * ((a.1.1 + 1) / B) :=
                Nat.mul_le_mul_left B hgt
              rw [Nat.mul_add, mul_one] at this; omega
        have hq_reach : ∀ {a b : {v : Fin n // s v = false}},
            (attackGraph (SimpleGraph.pathGraph n) s).Reachable a b →
              (a.1.1 + 1) / B = (b.1.1 + 1) / B := by
          intro a b ⟨w⟩
          induction w with
          | nil => rfl
          | cons h _ ih => exact (hq_adj _ _ h).trans ih
        let S : Finset {v : Fin n // s v = false} := Finset.univ.filter fun v ↦ v ∈ K.supp
        have hcardK : K.supp.ncard = S.card := by
          rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [S]
        rw [hcardK, ← Finset.card_range B]
        refine Finset.card_le_card_of_injOn (fun v : {v : Fin n // s v = false} ↦ (v.1.1 + 1) % B)
          ?_ ?_
        · intro v _
          exact Finset.mem_range.mpr (Nat.mod_lt _ hB_pos)
        · intro v₁ hv₁ v₂ hv₂ hmod
          dsimp only at hmod
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
          have hr₁ : (attackGraph (SimpleGraph.pathGraph n) s).Reachable ⟨u, hu⟩ v₁ := by
            rw [← SimpleGraph.ConnectedComponent.eq, hKu']
            exact ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hv₁).symm
          have hr₂ : (attackGraph (SimpleGraph.pathGraph n) s).Reachable ⟨u, hu⟩ v₂ := by
            rw [← SimpleGraph.ConnectedComponent.eq, hKu']
            exact ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hv₂).symm
          have hq : (v₁.1.1 + 1) / B = (v₂.1.1 + 1) / B :=
            (hq_reach hr₁).symm.trans (hq_reach hr₂)
          have h1 := Nat.div_add_mod (v₁.1.1 + 1) B
          have h2 := Nat.div_add_mod (v₂.1.1 + 1) B
          have hmul : B * ((v₁.1.1 + 1) / B) = B * ((v₂.1.1 + 1) / B) := congrArg (B * ·) hq
          exact Subtype.ext (Fin.ext (by omega))
      have hsqrt_lt_B : Real.sqrt (n : ℝ) < (B : ℝ) := by
        have h1 : n < B * B := Nat.lt_succ_sqrt n
        have h2 : (n : ℝ) < (B : ℝ) ^ 2 := by rw [sq]; exact_mod_cast h1
        rw [Real.sqrt_lt' (by positivity)]
        exact h2
      have hB_le_two_sqrt : (B : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
        have h1 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
        have h2 : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by positivity) (by positivity), sq]
          exact_mod_cast h1
        have h3 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn_ge1)
        have hB_cast : (B : ℝ) = (Nat.sqrt n : ℝ) + 1 := by exact_mod_cast rfl
        linarith
      have hI_real : ((inoculatedSet s).card : ℝ) ≤ Real.sqrt (n : ℝ) := by
        have h1 : ((inoculatedSet s).card : ℝ) ≤ (n / B : ℕ) := by exact_mod_cast hI_card
        have h2 : ((n / B : ℕ) : ℝ) * (B : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self n B
        have h3 : (n : ℝ) / (B : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
            Real.mul_self_sqrt (by positivity)
          nlinarith [Real.sqrt_nonneg (n : ℝ)]
        have h4 : ((n / B : ℕ) : ℝ) ≤ (n : ℝ) / (B : ℝ) :=
          (le_div_iff₀ (by positivity)).mpr h2
        linarith
      have hcost_le :
          (inoculationGame (SimpleGraph.pathGraph n) C L).socialCost s ≤
            (C + 2 * L) * Real.sqrt (n : ℝ) := by
        rw [socialCost_pure_eq, Fintype.card_fin]
        have hsum_sq :
            ∑ K ∈ attackComponents (SimpleGraph.pathGraph n) s, ((K.supp.ncard : ℝ) ^ 2) ≤
              (n : ℝ) * (B : ℝ) := by
          calc ∑ K ∈ attackComponents (SimpleGraph.pathGraph n) s, ((K.supp.ncard : ℝ) ^ 2)
              ≤ ∑ K ∈ attackComponents (SimpleGraph.pathGraph n) s,
                  (K.supp.ncard : ℝ) * (B : ℝ) := by
                refine Finset.sum_le_sum fun K hK ↦ ?_
                rw [sq]
                exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcomp_le K hK) (by positivity)
            _ = (∑ K ∈ attackComponents (SimpleGraph.pathGraph n) s, (K.supp.ncard : ℝ)) *
                  (B : ℝ) := (Finset.sum_mul ..).symm
            _ ≤ (n : ℝ) * (B : ℝ) := by
                have hsum := sum_attackComponents_ncard (SimpleGraph.pathGraph n) s
                have hle : (∑ K ∈ attackComponents (SimpleGraph.pathGraph n) s,
                    (K.supp.ncard : ℝ)) ≤ (n : ℝ) := by
                  rw [← Nat.cast_sum, hsum, Fintype.card_fin]
                  exact_mod_cast Nat.sub_le n _
                exact mul_le_mul_of_nonneg_right hle (by positivity)
        have hterm2 :
            (L / (n : ℝ)) *
              ∑ K ∈ attackComponents (SimpleGraph.pathGraph n) s, ((K.supp.ncard : ℝ) ^ 2) ≤
                L * (B : ℝ) := by
          calc _ ≤ (L / (n : ℝ)) * ((n : ℝ) * (B : ℝ)) :=
                mul_le_mul_of_nonneg_left hsum_sq (div_nonneg hL.le hn_pos.le)
            _ = L * (B : ℝ) := by field_simp
        nlinarith
      have hpoa_ge := inoculationPoA_ge_of_connected_of_pure
        (SimpleGraph.connected_pathGraph.mpr (by omega)) hC hL hLC s
      rw [Fintype.card_fin] at hpoa_ge
      have hcost_pos : 0 < (inoculationGame (SimpleGraph.pathGraph n) C L).socialCost s :=
        lt_of_lt_of_le (optCost_inoculationGame_pos _ hC hL) (optCost_le_socialCost _ s)
      have hsqrt2 : Real.sqrt ((n : ℝ) * (2 : ℕ)) = Real.sqrt (n : ℝ) * Real.sqrt 2 := by
        rw [Nat.cast_ofNat, Real.sqrt_mul (by positivity)]
      have hs2_le : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hratio :
          (L / (2 * C + 7 * L)) * Real.sqrt ((n : ℝ) * (2 : ℕ)) ≤
            L * (n : ℝ) / ((C + 2 * L) * Real.sqrt (n : ℝ)) := by
        rw [hsqrt2]
        have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        have hsn_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
          Real.mul_self_sqrt hn_pos.le
        rw [le_div_iff₀ (by positivity)]
        have haux : Real.sqrt 2 * (C + 2 * L) ≤ 2 * C + 7 * L := by
          have : 2 * (C + 2 * L) ≤ 2 * C + 7 * L := by linarith
          nlinarith
        calc (L / (2 * C + 7 * L)) * (Real.sqrt (n : ℝ) * Real.sqrt 2) *
              ((C + 2 * L) * Real.sqrt (n : ℝ))
            = L * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
                (Real.sqrt 2 * (C + 2 * L) / (2 * C + 7 * L)) := by ring
          _ ≤ L * (n : ℝ) * 1 := by
              rw [hsn_sq]
              gcongr
              exact (div_le_one (by positivity)).mpr haux
          _ = L * (n : ℝ) := mul_one _
      exact hratio.trans ((div_le_div_of_nonneg_left (by positivity) hcost_pos hcost_le).trans
        hpoa_ge)
  · have hΔ3 : 3 ≤ Δ := by omega
    set k := Nat.sqrt (n / Δ)
    have hdiv_pos : 1 ≤ n / Δ := Nat.div_pos (by omega) (by omega)
    have hk_pos : 1 ≤ k := by
      have : 1 ≤ Nat.sqrt 1 := by decide
      exact this.trans (Nat.sqrt_le_sqrt hdiv_pos)
    set M := k * (Δ - 2) + 2 with hM_def
    have hkn_M : k + M ≤ n := by
      by_cases hk1 : k = 1
      · rw [hM_def, hk1, one_mul]; omega
      · have hk2 : 2 ≤ k := by omega
        have hk2_le : k * k ≤ n / Δ := Nat.sqrt_le (n / Δ)
        have hkkΔ : k * k * Δ ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp hk2_le
        have h2kΔ : 2 * k * Δ ≤ k * k * Δ :=
          Nat.mul_le_mul_right Δ (Nat.mul_le_mul_right k hk2)
        have h2kΔ_eq : 2 * k * Δ = k * Δ + k * Δ := by ring
        have hkΔ_eq : k * (Δ - 2) + 2 * k = k * Δ := by
          calc k * (Δ - 2) + 2 * k = k * (Δ - 2) + k * 2 := by rw [Nat.mul_comm 2 k]
            _ = k * (Δ - 2 + 2) := (Nat.mul_add ..).symm
            _ = k * Δ := by rw [Nat.sub_add_cancel (by omega)]
        have hkΔ_ge : 2 ≤ k * Δ := by nlinarith
        omega
    refine ⟨hubTreeGraph k Δ n, hubTreeGraph_connected hk_pos hn_ge1,
      hubTreeGraph_degree_le hk_pos hΔ3 hkn_M,
      ⟨⟨0, hn_ge1⟩, hubTreeGraph_degree_zero_eq hk_pos hΔ3 hkn_M⟩, ?_⟩
    let s : Fin n → Bool := fun v ↦ decide (v.1 < k)
    have hI_card : (inoculatedSet s).card = k := by
      have hbij : (inoculatedSet s).card = (Finset.range k).card := by
        refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
        · intro v hv
          exact Finset.mem_range.mpr (by simpa [s] using mem_inoculatedSet.mp hv)
        · intro _ _ _ _ h; exact Fin.ext h
        · intro j hj
          have hjk : j < k := Finset.mem_range.mp hj
          exact ⟨⟨j, by omega⟩, mem_inoculatedSet.mpr (by simp [s, hjk]), rfl⟩
      rw [hbij, Finset.card_range]
    have hΔ_rpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_div_ge1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) / (Δ : ℝ)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((one_le_div hΔ_rpos).mpr (by exact_mod_cast (by omega : Δ ≤ n)))
    have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt ((n : ℝ) / (Δ : ℝ)) := by
      rw [Real.le_sqrt (by positivity) (by positivity), sq]
      have h1 : k * k ≤ n / Δ := Nat.sqrt_le (n / Δ)
      have h2 : k * k * Δ ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp h1
      rw [le_div_iff₀ hΔ_rpos]
      exact_mod_cast h2
    have hsqrt_le_2k : Real.sqrt ((n : ℝ) / (Δ : ℝ)) ≤ 2 * (k : ℝ) := by
      have h1 : n / Δ < (k + 1) * (k + 1) := Nat.lt_succ_sqrt (n / Δ)
      have h2 : n < (k + 1) * (k + 1) * Δ := by
        have hdm := Nat.div_add_mod n Δ
        have hlt := Nat.mod_lt n (by omega : 0 < Δ)
        have hmul : (n / Δ + 1) * Δ ≤ (k + 1) * (k + 1) * Δ := Nat.mul_le_mul_right Δ h1
        rw [Nat.add_mul, one_mul, Nat.mul_comm (n / Δ) Δ] at hmul
        omega
      have h3 : (n : ℝ) / (Δ : ℝ) ≤ (2 * (k : ℝ)) ^ 2 := by
        rw [div_le_iff₀ hΔ_rpos]
        have hk1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
          linarith
        have h2r : (n : ℝ) < ((k : ℝ) + 1) * ((k : ℝ) + 1) * (Δ : ℝ) := by exact_mod_cast h2
        have : ((k : ℝ) + 1) * ((k : ℝ) + 1) ≤ (2 * (k : ℝ)) ^ 2 := by nlinarith
        nlinarith
      calc Real.sqrt ((n : ℝ) / (Δ : ℝ))
          ≤ Real.sqrt ((2 * (k : ℝ)) ^ 2) := Real.sqrt_le_sqrt h3
        _ = 2 * (k : ℝ) := Real.sqrt_sq (by positivity)
    have hM_ge : (1 / 6 : ℝ) * Real.sqrt ((n : ℝ) * (Δ : ℝ)) ≤ (M : ℝ) := by
      have h3M : k * Δ ≤ 3 * M := by
        have h3d : Δ ≤ 3 * (Δ - 2) := by omega
        have hmul : k * Δ ≤ 3 * (k * (Δ - 2)) := by
          calc k * Δ ≤ k * (3 * (Δ - 2)) := Nat.mul_le_mul_left k h3d
            _ = 3 * (k * (Δ - 2)) := by ring
        omega
      have h3Mr : (k : ℝ) * (Δ : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast h3M
      have hprod : Real.sqrt ((n : ℝ) * (Δ : ℝ)) = Real.sqrt ((n : ℝ) / (Δ : ℝ)) * (Δ : ℝ) := by
        have hsΔ : Real.sqrt (Δ : ℝ) * Real.sqrt (Δ : ℝ) = (Δ : ℝ) :=
          Real.mul_self_sqrt hΔ_rpos.le
        have hsΔ_pos : 0 < Real.sqrt (Δ : ℝ) := Real.sqrt_pos.mpr hΔ_rpos
        rw [Real.sqrt_mul hn_pos.le, Real.sqrt_div hn_pos.le]
        rw [div_mul_eq_mul_div, eq_div_iff hsΔ_pos.ne']
        rw [mul_assoc, hsΔ]
      rw [hprod]
      nlinarith
    have hcomp_bound : ∀ K ∈ attackComponents (hubTreeGraph k Δ n) s,
        (K.supp.ncard : ℝ) ≤ 7 * Real.sqrt ((n : ℝ) / (Δ : ℝ)) := by
      intro K hK
      have hnat := hubTreeGraph_compSize_le (Δ := Δ) hk_pos (by omega) K hK
      have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv_le : (((n - k) / M : ℕ) : ℝ) ≤ (n : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hM_rpos]
        have h1 : (n - k) / M * M ≤ n - k := Nat.div_mul_le_self (n - k) M
        have h2 : n - k ≤ n := Nat.sub_le n k
        exact_mod_cast h1.trans h2
      have hnM_le : (n : ℝ) / (M : ℝ) ≤ 6 * Real.sqrt ((n : ℝ) / (Δ : ℝ)) := by
        rw [div_le_iff₀ hM_rpos]
        have hprod : Real.sqrt ((n : ℝ) / (Δ : ℝ)) * Real.sqrt ((n : ℝ) * (Δ : ℝ)) = (n : ℝ) := by
          rw [← Real.sqrt_mul (by positivity)]
          have : (n : ℝ) / (Δ : ℝ) * ((n : ℝ) * (Δ : ℝ)) = (n : ℝ) ^ 2 := by field_simp
          rw [this, Real.sqrt_sq hn_pos.le]
        nlinarith [Real.sqrt_nonneg ((n : ℝ) / (Δ : ℝ))]
      have hcast : (K.supp.ncard : ℝ) ≤ (((n - k) / M : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
      linarith
    have hcost_le :
        (inoculationGame (hubTreeGraph k Δ n) C L).socialCost s ≤
          (2 * C + 7 * L) * Real.sqrt ((n : ℝ) / (Δ : ℝ)) := by
      rw [socialCost_pure_eq, Fintype.card_fin, hI_card]
      have hsum_sq :
          ∑ K ∈ attackComponents (hubTreeGraph k Δ n) s, ((K.supp.ncard : ℝ) ^ 2) ≤
            (n : ℝ) * (7 * Real.sqrt ((n : ℝ) / (Δ : ℝ))) := by
        calc ∑ K ∈ attackComponents (hubTreeGraph k Δ n) s, ((K.supp.ncard : ℝ) ^ 2)
            ≤ ∑ K ∈ attackComponents (hubTreeGraph k Δ n) s,
                (K.supp.ncard : ℝ) * (7 * Real.sqrt ((n : ℝ) / (Δ : ℝ))) := by
              refine Finset.sum_le_sum fun K hK ↦ ?_
              rw [sq]
              exact mul_le_mul_of_nonneg_left (hcomp_bound K hK) (by positivity)
          _ = (∑ K ∈ attackComponents (hubTreeGraph k Δ n) s, (K.supp.ncard : ℝ)) *
                (7 * Real.sqrt ((n : ℝ) / (Δ : ℝ))) := (Finset.sum_mul ..).symm
          _ ≤ (n : ℝ) * (7 * Real.sqrt ((n : ℝ) / (Δ : ℝ))) := by
              have hsum := sum_attackComponents_ncard (hubTreeGraph k Δ n) s
              have hle : (∑ K ∈ attackComponents (hubTreeGraph k Δ n) s,
                  (K.supp.ncard : ℝ)) ≤ (n : ℝ) := by
                rw [← Nat.cast_sum, hsum, Fintype.card_fin]
                exact_mod_cast Nat.sub_le n _
              exact mul_le_mul_of_nonneg_right hle (by positivity)
      have hterm2 :
          (L / (n : ℝ)) *
            ∑ K ∈ attackComponents (hubTreeGraph k Δ n) s, ((K.supp.ncard : ℝ) ^ 2) ≤
              7 * L * Real.sqrt ((n : ℝ) / (Δ : ℝ)) := by
        calc _ ≤ (L / (n : ℝ)) * ((n : ℝ) * (7 * Real.sqrt ((n : ℝ) / (Δ : ℝ)))) :=
              mul_le_mul_of_nonneg_left hsum_sq (div_nonneg hL.le hn_pos.le)
          _ = 7 * L * Real.sqrt ((n : ℝ) / (Δ : ℝ)) := by field_simp
      nlinarith
    have hpoa_ge := inoculationPoA_ge_of_connected_of_pure
      (hubTreeGraph_connected (Δ := Δ) hk_pos hn_ge1) hC hL hLC s
    rw [Fintype.card_fin] at hpoa_ge
    have hcost_pos : 0 < (inoculationGame (hubTreeGraph k Δ n) C L).socialCost s :=
      lt_of_lt_of_le (optCost_inoculationGame_pos _ hC hL) (optCost_le_socialCost _ s)
    have hratio :
        (L / (2 * C + 7 * L)) * Real.sqrt ((n : ℝ) * (Δ : ℝ)) =
          L * (n : ℝ) / ((2 * C + 7 * L) * Real.sqrt ((n : ℝ) / (Δ : ℝ))) := by
      have hprod : Real.sqrt ((n : ℝ) / (Δ : ℝ)) * Real.sqrt ((n : ℝ) * (Δ : ℝ)) = (n : ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]
        have : (n : ℝ) / (Δ : ℝ) * ((n : ℝ) * (Δ : ℝ)) = (n : ℝ) ^ 2 := by field_simp
        rw [this, Real.sqrt_sq hn_pos.le]
      have hsn_pos : 0 < Real.sqrt ((n : ℝ) / (Δ : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      rw [eq_div_iff (by positivity)]
      calc (L / (2 * C + 7 * L)) * Real.sqrt ((n : ℝ) * (Δ : ℝ)) *
            ((2 * C + 7 * L) * Real.sqrt ((n : ℝ) / (Δ : ℝ)))
          = L * (Real.sqrt ((n : ℝ) / (Δ : ℝ)) * Real.sqrt ((n : ℝ) * (Δ : ℝ))) *
              ((2 * C + 7 * L) / (2 * C + 7 * L)) := by ring
        _ = L * (n : ℝ) := by rw [hprod, div_self (by positivity), mul_one]
    rw [hratio]
    exact (div_le_div_of_nonneg_left (by positivity) hcost_pos hcost_le).trans hpoa_ge

end LowerBoundConstruction

section DeltaOneCounterexample

variable {V : Type*} [Fintype V]

/-- Sharpness / counterexample for Theorem `th:largerDeltaLB` at `Δ = 1`: no connected graph on
`n ≥ 3` vertices can have maximum degree at most `1`. -/
theorem not_connected_of_maxDegree_le_one {G : SimpleGraph V}
    (hn : 3 ≤ Fintype.card V) (hΔ : ∀ v : V, (G.neighborSet v).ncard ≤ 1) :
    ¬ G.Connected := by
  classical
  intro hconn
  have h1lt : 1 < Fintype.card V := by omega
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff_nontrivial.mp h1lt
  have h3 : ∃ w : V, w ≠ u ∧ w ≠ v := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset V) ⊆ {u, v} := by
      intro x _
      by_cases hxu : x = u
      · simp [hxu]
      · simp [hall x hxu]
    have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨w, hwu, hwv⟩ := h3
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil => exact huv rfl
  | @cons _ b _ hub _ =>
    have hdeg_b : ∀ x : V, G.Adj b x → x = u := by
      intro x hbx
      have h1 : ({u, x} : Set V) ⊆ G.neighborSet b := by
        rintro z (rfl | rfl)
        · exact hub.symm
        · exact hbx
      have hle1 : ({u, x} : Set V).ncard ≤ 1 :=
        (Set.ncard_le_ncard h1 (Set.toFinite _)).trans (hΔ b)
      by_contra hne
      rw [Set.ncard_pair (Ne.symm hne)] at hle1
      omega
    have hdeg_u : ∀ x : V, G.Adj u x → x = b := by
      intro x hux
      have h1 : ({b, x} : Set V) ⊆ G.neighborSet u := by
        rintro z (rfl | rfl)
        · exact hub
        · exact hux
      have hle1 : ({b, x} : Set V).ncard ≤ 1 :=
        (Set.ncard_le_ncard h1 (Set.toFinite _)).trans (hΔ u)
      by_contra hne
      rw [Set.ncard_pair (Ne.symm hne)] at hle1
      omega
    have hwalk_ub : ∀ {a₁ a₂ : V} (r : G.Walk a₁ a₂),
        (a₁ = u ∨ a₁ = b) → a₂ = u ∨ a₂ = b := by
      intro a₁ a₂ r
      induction r with
      | nil => exact id
      | @cons x y _ hxy _ ih =>
        intro hx
        apply ih
        rcases hx with rfl | rfl
        · exact Or.inr (hdeg_u y hxy)
        · exact Or.inl (hdeg_b y hxy)
    have hreach_ub : ∀ {z : V}, G.Reachable u z → z = u ∨ z = b := fun ⟨r⟩ ↦ hwalk_ub r (Or.inl rfl)
    have hvb : v = b := (hreach_ub (hconn u v)).resolve_left huv.symm
    rcases hreach_ub (hconn u w) with rfl | rfl
    · exact hwu rfl
    · exact hwv hvb.symm

/-- Even allowing disconnected graphs, every graph of maximum degree at most `1` with `C ≥ L > 0`
satisfies `PoA(G) ≤ 2` (independent of `n`), confirming that `Δ ≥ 2` is necessary for
`PoA(G) = Ω(√(n Δ))` in Theorem `th:largerDeltaLB`. -/
theorem inoculationPoA_le_two_of_maxDegree_le_one [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    (hΔ : ∀ v : V, (G.neighborSet v).ncard ≤ 1)
    {C L : ℝ} (hL : 0 < L) (hLC : L ≤ C) :
    inoculationPoA G C L ≤ 2 := by
  classical
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcomp_le_two : ∀ (s : V → Bool) (i : V), compSize G s i ≤ 2 := by
    intro s i
    cases hi : s i with
    | true => rw [compSize_of_true G hi]; omega
    | false =>
      by_cases hnb : (G.neighborSet i).Nonempty
      · obtain ⟨b, hib⟩ := hnb
        have hdeg_i : ∀ x : V, G.Adj i x → x = b := by
          intro x hix
          by_contra hne
          have h1 : ({b, x} : Set V) ⊆ G.neighborSet i := by
            rintro z (rfl | rfl) <;> assumption
          have hle1 := (Set.ncard_le_ncard h1 (Set.toFinite _)).trans (hΔ i)
          rw [Set.ncard_pair (Ne.symm hne)] at hle1; omega
        have hdeg_b : ∀ x : V, G.Adj b x → x = i := by
          intro x hbx
          by_contra hne
          have h1 : ({i, x} : Set V) ⊆ G.neighborSet b := by
            rintro z (rfl | rfl)
            · exact hib.symm
            · exact hbx
          have hle1 := (Set.ncard_le_ncard h1 (Set.toFinite _)).trans (hΔ b)
          rw [Set.ncard_pair (Ne.symm hne)] at hle1; omega
        have hreach_ib : ∀ {a₁ a₂ : {v : V // s v = false}}
            (w : (attackGraph G s).Walk a₁ a₂),
            (a₁.1 = i ∨ a₁.1 = b) → a₂.1 = i ∨ a₂.1 = b := by
          intro a₁ a₂ w
          induction w with
          | nil => exact id
          | @cons x y _ hxy _ ih =>
            intro hx
            apply ih
            rcases hx with hxi | hxb
            · rw [attackGraph_adj, hxi] at hxy; exact Or.inr (hdeg_i y.1 hxy)
            · rw [attackGraph_adj, hxb] at hxy; exact Or.inl (hdeg_b y.1 hxy)
        refine (compSize_le_card_of_subset G hi (S := {i, b}) ?_).trans Finset.card_le_two
        intro v ⟨w⟩
        rcases hreach_ib w (Or.inl rfl) with h1 | h2
        · simp [h1]
        · simp [h2]
      · refine (compSize_le_card_of_subset G hi (S := {i}) ?_).trans (by simp)
        intro v ⟨w⟩
        cases w with
        | nil => simp
        | @cons _ b _ hib _ =>
          rw [attackGraph_adj] at hib
          exact (hnb ⟨b.1, hib⟩).elim
  have hworst : worstNashCost (inoculationGame G C L) ≤ 2 * L := by
    refine worstNashCost_le_of_forall_isMixedNash _ fun p hp ↦ ?_
    rw [expectedSocialCost_eq_sum]
    have hexp_le : ∀ i : V, expectedCompSize G p i ≤ 2 := fun i ↦ by
      rw [expectedCompSize_eq_sum]
      calc ∑ s : V → Bool, productWeight p s * (compSize G (Function.update s i false) i : ℝ)
          ≤ ∑ s : V → Bool, productWeight p s * 2 := by
            refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_
              (productWeight_nonneg (fun j b ↦ (hp.1 j).nonneg b) s)
            exact_mod_cast hcomp_le_two (Function.update s i false) i
        _ = (∑ s : V → Bool, productWeight p s) * 2 := (Finset.sum_mul ..).symm
        _ = 2 := by rw [sum_productWeight (fun j ↦ (hp.1 j).sum_eq_one), one_mul]
    calc ∑ i : V, (inoculationGame G C L).expectedCost p i
        ≤ ∑ _i : V, (L * 2 / (Fintype.card V : ℝ)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc (inoculationGame G C L).expectedCost p i
              ≤ (inoculationGame G C L).deviationCost p i false := hp.2 i false
            _ = L * expectedCompSize G p i / (Fintype.card V : ℝ) :=
                deviationCost_inoculationGame_false G C L p i
            _ ≤ L * 2 / (Fintype.card V : ℝ) := by gcongr; exact hexp_le i
      _ = 2 * L := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
  have hopt_ge : L ≤ optCost (inoculationGame G C L) := by
    refine le_optCost_of_forall_pure _ fun s ↦ ?_
    unfold CostGame.socialCost
    calc L = ∑ _i : V, L / (Fintype.card V : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
      _ ≤ ∑ i : V, (inoculationGame G C L).cost i s := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [inoculationGame_cost]
          split_ifs with hsi
          · calc L / (Fintype.card V : ℝ)
                ≤ L / 1 := div_le_div_of_nonneg_left hL.le zero_lt_one
                  (by exact_mod_cast Fintype.card_pos)
              _ = L := div_one L
              _ ≤ C := hLC
          · have hsf : s i = false := Bool.eq_false_iff.mpr hsi
            have h1 : (1 : ℝ) ≤ (compSize G s i : ℝ) := by
              exact_mod_cast one_le_compSize G hsf
            rw [div_le_div_iff_of_pos_right hn_pos]
            nlinarith
  rw [inoculationPoA_eq_div]
  calc worstNashCost (inoculationGame G C L) / optCost (inoculationGame G C L)
      ≤ (2 * L) / L := div_le_div₀ (by positivity) hworst hL hopt_ge
    _ = 2 := by field_simp

end DeltaOneCounterexample

end Papers.arxiv_2304_12303

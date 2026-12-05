module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Robust Domination in
   Random Graphs", arXiv:2301.05386, https://arxiv.org/abs/2301.05386. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05386.DenseSampling

import PaperLib.Probability.Concentration.MultiplicativeChernoff

/-!
# Upper Deviation Bounds for Robust Domination in Constant-Density and Very Dense Regimes

This module formalizes parts (b) and (c) of Lemma 2 of Ghurumuruhan Ganesan,
*Robust Domination in Random Graphs* (`arXiv:2301.05386`), establishing upper deviation bounds for
the robust domination number `γ(G \ H)` under `G(Fin n, p)` when `H` has maximum degree
`Δ ≤ r₀ * n - 1`:

1. **Constant-order edge density (`lemma2b_upper_deviation_uniform` and
   `lemma2b_upper_deviation`, Eq. `(2.10)` / )**: uniformly for
   `p ∈ [p_lo, p_hi] ⊂ (0, 1)` with `r₀ < p_lo * (1 - ε)` (and for fixed `p ∈ (0, 1)`),
   `γ(G \ H) ≤ (1 + ε) * uFun n p (p * (1 - ε) - r₀)` holds with probability at least
   `1 - exp (-ε² * n * p / 8)` for all sufficiently large `n`.
2. **Very dense regime `p → 1` (`lemma2c_upper_deviation`, Eq. `(2.11)` /
   )**: when `q₁ := max (1 - p) (Δ / n) ≤ 2 ^ (-2 / ε - 2)` and `p < 1`,
   `γ(G \ H) ≤ (1 + ε) * uFun n p (1 - q₁) + 1` holds with probability at least `1 - C / n^(ε / 2)`
   for all sufficiently large `n`.

## Main declarations

- `Papers.arxiv_2301_05386.lemma2b_upper_deviation_uniform`: uniform-in-`p` version of Lemma 2(b)
  on `[p_lo, p_hi] ⊂ (0, 1)`.
- `Papers.arxiv_2301_05386.lemma2b_upper_deviation`: constant-`p` version of Lemma 2(b).
- `Papers.arxiv_2301_05386.lemma2c_upper_deviation`: repaired Lemma 2(c) with the `+ 1` integer
  rounding term.
- `Papers.arxiv_2301_05386.lemma2c_upper_deviation_counterexample`: counterexample showing that
  the `+ 1` rounding term in Lemma 2(c) is necessary when `q₁ < (n * p) ^ (-(1 + ε))`.

## Source correspondence

- `rob_dom_rev2.tex`:
  - Section 2, Lemma 2:
    - Part (b), Eq.: `lemma2b_upper_deviation_uniform`,
      `lemma2b_upper_deviation`.
    - Part (c), Eq.: `lemma2c_upper_deviation`,
      `lemma2c_upper_deviation_counterexample`.

## Formalization Notes

- **Lemma 2(c) (, Eq. )**: In the proof of Lemma 2(c),
  the tuple length `t = (1 + ε / 2) * log (n * p) / |log (2 * q₁)|` is treated as a positive
  integer and bounded above without rounding up (`⌈t⌉ ≤ t + 1`). When `q₁` is sufficiently small
  (for example `H = ⊥` and `1 - p < n ^ (-(1 + ε))`), `(1 + ε) * uFun n p (1 - q₁) < 1`, whereas
  `γ(G \ H) ≥ 1` on any nonempty vertex set, so the unrounded event has probability `0`. Including
  the `+ 1` ceiling term (`γ(G \ H) ≤ (1 + ε) * uFun n p (1 - q₁) + 1`) yields the sharp valid
  bound (`lemma2c_upper_deviation`), and `lemma2c_upper_deviation_counterexample` exhibits the
  failure of the unrounded statement.
-/

@[expose] public section

namespace Papers.arxiv_2301_05386

open Filter MeasureTheory Measure ProbabilityTheory Real Set SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Lemma 2(b): Constant-order edge density regime (`p ∈ [p_lo, p_hi] ⊂ (0, 1)`) -/

section Lemma2b

private lemma exists_dominating_tuple_of_minDegree {n t : ℕ}
    (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {p : unitInterval} {ε r₀ θ₁ : ℝ}
    (hn1 : 1 ≤ n) (h1θ₁_pos : 0 < 1 - θ₁)
    (hθ₁_le : θ₁ ≤ (p : ℝ) * (1 - ε) - r₀)
    (hdeg : ∀ v : Fin n, (n : ℝ) * (p : ℝ) * (1 - ε) ≤ (G.degree v : ℝ))
    (hΔ : (H.maxDegree : ℝ) ≤ r₀ * (n : ℝ) - 1)
    (hlt_one : (n : ℝ) * (1 - θ₁) ^ t < 1) :
    ((G \ H).dominationNumber : ℝ) ≤ (t : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let F := G \ H
  let B (j : ℕ) (x : Fin t → Fin n) : Finset (Fin n) :=
    (Finset.univ.filter fun i : Fin t ↦ i.1 < j).biUnion fun i ↦ F.closedNeighborFinset (x i)
  let U (j : ℕ) (x : Fin t → Fin n) : Finset (Fin n) := Finset.univ \ B j x
  have hrec : ∀ j : ℕ, j < t →
      ∑ x : Fin t → Fin n, ((U (j + 1) x).card : ℝ) ≤
        (1 - θ₁) * ∑ x : Fin t → Fin n, ((U j x).card : ℝ) := by
    intro j hj
    let i₀ : Fin t := ⟨j, hj⟩
    let eSplit := Equiv.piSplitAt i₀ (fun _ : Fin t ↦ Fin n)
    have hU_step : ∀ (v : Fin n) (x_rest : ∀ i : {i : Fin t // i ≠ i₀}, Fin n),
        U (j + 1) (eSplit.symm (v, x_rest)) =
          U j (eSplit.symm (v, x_rest)) \ F.closedNeighborFinset v := by
      intro v x_rest
      have hB_step : B (j + 1) (eSplit.symm (v, x_rest)) =
          B j (eSplit.symm (v, x_rest)) ∪ F.closedNeighborFinset v := by
        ext w
        simp only [B, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union]
        refine ⟨?_, ?_⟩
        · rintro ⟨i, hi, hw⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · exact Or.inl ⟨i, hlt, hw⟩
          · have hi₀ : i = i₀ := Fin.ext heq
            subst hi₀
            have hval : eSplit.symm (v, x_rest) i₀ = v := by dsimp only [eSplit]; simp
            rw [hval] at hw
            exact Or.inr hw
        · rintro (⟨i, hi, hw⟩ | hw)
          · exact ⟨i, Nat.lt_succ_of_lt hi, hw⟩
          · refine ⟨i₀, Nat.lt_succ_self j, ?_⟩
            have hval : eSplit.symm (v, x_rest) i₀ = v := by dsimp only [eSplit]; simp
            rwa [hval]
      ext w
      simp only [U, hB_step, Finset.mem_sdiff, Finset.mem_union, not_or]
      tauto
    have hU_indep : ∀ (v₁ v₂ : Fin n) (x_rest : ∀ i : {i : Fin t // i ≠ i₀}, Fin n),
        U j (eSplit.symm (v₁, x_rest)) = U j (eSplit.symm (v₂, x_rest)) := by
      intro v₁ v₂ x_rest
      ext w
      simp only [U, B, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine not_congr (exists_congr fun i ↦ and_congr_right fun hi ↦ ?_)
      have hne : i ≠ i₀ := fun h ↦ by subst h; exact Nat.lt_irrefl _ hi
      dsimp only [eSplit]
      simp [Equiv.piSplitAt_symm_apply, hne]
    let v₀ : Fin n := ⟨0, hn1⟩
    have hinner : ∀ x_rest : ∀ i : {i : Fin t // i ≠ i₀}, Fin n,
        ∑ v : Fin n, ((U (j + 1) (eSplit.symm (v, x_rest))).card : ℝ) ≤
          (n : ℝ) * (1 - θ₁) * ((U j (eSplit.symm (v₀, x_rest))).card : ℝ) := by
      intro x_rest
      let S : Finset (Fin n) := U j (eSplit.symm (v₀, x_rest))
      have hS_eq : ∀ v : Fin n,
          ((U (j + 1) (eSplit.symm (v, x_rest))).card : ℝ) =
            (S.card : ℝ) - ((S ∩ F.closedNeighborFinset v).card : ℝ) := fun v ↦ by
        rw [hU_step v x_rest, hU_indep v v₀ x_rest]
        change ((S \ F.closedNeighborFinset v).card : ℝ) = _
        have hcast :
            (((S \ F.closedNeighborFinset v).card +
              (S ∩ F.closedNeighborFinset v).card : ℕ) : ℝ) = (S.card : ℝ) := by
          exact_mod_cast Finset.card_sdiff_add_card_inter S (F.closedNeighborFinset v)
        push_cast at hcast; linarith
      simp_rw [hS_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hdouble :
          ∑ v : Fin n, ((S ∩ F.closedNeighborFinset v).card : ℝ) =
            ∑ y ∈ S, ((F.closedNeighborFinset y).card : ℝ) := by
        have hnat :
            ∑ v : Fin n, (S ∩ F.closedNeighborFinset v).card =
              ∑ y ∈ S, (F.closedNeighborFinset y).card := by
          have h1 : ∀ v : Fin n, (S ∩ F.closedNeighborFinset v).card =
              ∑ y ∈ S, if y ∈ F.closedNeighborFinset v then 1 else 0 := fun v ↦ by
            rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
          have h2 : ∀ y : Fin n, (F.closedNeighborFinset y).card =
              ∑ v : Fin n, if v ∈ F.closedNeighborFinset y then 1 else 0 := fun y ↦ by
            simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
          simp_rw [h1, h2]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hsym : ∀ v : Fin n,
              (if v ∈ F.closedNeighborFinset y then 1 else 0) =
                (if y ∈ F.closedNeighborFinset v then 1 else 0) := fun v ↦ by
            by_cases h : v ∈ F.closedNeighborFinset y
            · have h' : y ∈ F.closedNeighborFinset v := by
                rcases (F.mem_closedNeighborFinset _ _).mp h with rfl | hadj
                · exact (F.mem_closedNeighborFinset _ _).mpr (Or.inl rfl)
                · exact (F.mem_closedNeighborFinset _ _).mpr (Or.inr hadj.symm)
              simp [h, h']
            · have h' : y ∉ F.closedNeighborFinset v := fun hm ↦ h <| by
                rcases (F.mem_closedNeighborFinset _ _).mp hm with rfl | hadj
                · exact (F.mem_closedNeighborFinset _ _).mpr (Or.inl rfl)
                · exact (F.mem_closedNeighborFinset _ _).mpr (Or.inr hadj.symm)
              simp [h, h']
          simp_rw [hsym]
        exact_mod_cast hnat
      rw [hdouble]
      have hnb_sum : (S.card : ℝ) * (θ₁ * (n : ℝ)) ≤
          ∑ y ∈ S, ((F.closedNeighborFinset y).card : ℝ) := by
        calc (S.card : ℝ) * (θ₁ * (n : ℝ)) = ∑ _y ∈ S, (θ₁ * (n : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ y ∈ S, (((p : ℝ) * (1 - ε) - r₀) * (n : ℝ)) :=
              Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right hθ₁_le hn_pos.le
          _ ≤ ∑ y ∈ S, ((F.closedNeighborFinset y).card : ℝ) :=
              Finset.sum_le_sum fun y _ ↦ card_closedNeighborFinset_sdiff_ge G H hdeg hΔ y
      linarith
    have hsum_old : ∀ x_rest : ∀ i : {i : Fin t // i ≠ i₀}, Fin n,
        ∑ v : Fin n, ((U j (eSplit.symm (v, x_rest))).card : ℝ) =
          (n : ℝ) * ((U j (eSplit.symm (v₀, x_rest))).card : ℝ) := fun x_rest ↦ by
      simp_rw [fun v ↦ hU_indep v v₀ x_rest]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Fintype.sum_equiv eSplit.symm _ (fun p ↦ ((U (j + 1) p).card : ℝ)) (fun _ ↦ rfl),
      ← Fintype.sum_equiv eSplit.symm _ (fun p ↦ ((U j p).card : ℝ)) (fun _ ↦ rfl),
      Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun x_rest _ ↦ ?_
    rw [hsum_old x_rest]
    calc ∑ v : Fin n, ((U (j + 1) (eSplit.symm (v, x_rest))).card : ℝ)
        ≤ (n : ℝ) * (1 - θ₁) * ((U j (eSplit.symm (v₀, x_rest))).card : ℝ) := hinner x_rest
      _ = (1 - θ₁) * ((n : ℝ) * ((U j (eSplit.symm (v₀, x_rest))).card : ℝ)) := by ring
  have hind : ∀ j : ℕ, j ≤ t →
      ∑ x : Fin t → Fin n, ((U j x).card : ℝ) ≤
        ((n ^ t : ℕ) : ℝ) * ((n : ℝ) * (1 - θ₁) ^ j) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hU0 : ∀ x : Fin t → Fin n, (U 0 x).card = n := fun x ↦ by simp [U, B]
      simp_rw [hU0]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, pow_zero, mul_one, le_rfl]
    | succ j ih =>
      intro hj
      calc ∑ x : Fin t → Fin n, ((U (j + 1) x).card : ℝ)
          ≤ (1 - θ₁) * ∑ x : Fin t → Fin n, ((U j x).card : ℝ) := hrec j (by omega)
        _ ≤ (1 - θ₁) * (((n ^ t : ℕ) : ℝ) * ((n : ℝ) * (1 - θ₁) ^ j)) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) h1θ₁_pos.le
        _ = ((n ^ t : ℕ) : ℝ) * ((n : ℝ) * (1 - θ₁) ^ (j + 1)) := by rw [pow_succ]; ring
  have hsum_t := hind t le_rfl
  have hex_x : ∃ x : Fin t → Fin n, (U t x).card = 0 := by
    by_contra hnot; push Not at hnot
    have hge1 : ∀ x : Fin t → Fin n, (1 : ℝ) ≤ ((U t x).card : ℝ) := fun x ↦ by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hnot x)
    have hsum_ge : ((n ^ t : ℕ) : ℝ) ≤ ∑ x : Fin t → Fin n, ((U t x).card : ℝ) := by
      calc ((n ^ t : ℕ) : ℝ) = ∑ _x : Fin t → Fin n, (1 : ℝ) := by simp [Nat.cast_pow]
        _ ≤ ∑ x : Fin t → Fin n, ((U t x).card : ℝ) := Finset.sum_le_sum fun x _ ↦ hge1 x
    have hpow_pos : (0 : ℝ) < ((n ^ t : ℕ) : ℝ) := by positivity
    have hmul_lt : ((n ^ t : ℕ) : ℝ) * ((n : ℝ) * (1 - θ₁) ^ t) < ((n ^ t : ℕ) : ℝ) * 1 :=
      mul_lt_mul_of_pos_left hlt_one hpow_pos
    linarith
  obtain ⟨x, hx0⟩ := hex_x
  let D : Finset (Fin n) := Finset.univ.image x
  have hD_dom : F.IsDominatingSet (D : Set (Fin n)) := by
    rw [F.isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ,
      F.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
    have hBt : B t x = Finset.univ := by
      have hdiff : Finset.univ \ B t x = ∅ := Finset.card_eq_zero.mp hx0
      exact Finset.eq_univ_iff_forall.mpr fun v ↦ by
        by_contra hv
        have : v ∈ Finset.univ \ B t x := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
        rw [hdiff] at this; exact Finset.notMem_empty v this
    refine Finset.Subset.antisymm (Finset.subset_univ _) ?_
    rw [← hBt]
    intro w hw
    obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp hw
    exact Finset.mem_biUnion.mpr ⟨x i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hwi⟩
  exact_mod_cast (F.dominationNumber_le_of_isDominatingSet hD_dom).trans
    ((Finset.card_image_le).trans_eq (by simp))

/-- **Uniform-in-`p` Lemma 2(b) of Ganesan (`arXiv:2301.05386`, Eq. `dom_bound_up4`)**: upper
deviation bound for `γ(G \ H)` holding uniformly for `p ∈ [p_lo, p_hi] ⊂ (0, 1)` when
`r₀ < p_lo * (1 - ε)`. -/
theorem lemma2b_upper_deviation_uniform {r₀ ε p_lo p_hi : ℝ}
    (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) (hε : 0 < ε)
    (hp_lo : 0 < p_lo) (hp_lohi : p_lo ≤ p_hi) (hp_hi : p_hi < 1)
    (hr₀_lt : r₀ < p_lo * (1 - ε)) :
    ∃ N₀ : ℕ, ∀ (n : ℕ) (p : unitInterval) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      N₀ ≤ n → p_lo ≤ (p : ℝ) → (p : ℝ) ≤ p_hi →
      (H.maxDegree : ℝ) ≤ r₀ * (n : ℝ) - 1 →
      1 - Real.exp (-ε ^ 2 * (n : ℝ) * (p : ℝ) / 8) ≤
        (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
          ((G \ H).dominationNumber : ℝ) ≤
            (1 + ε) * uFun n p ((p : ℝ) * (1 - ε) - r₀)} := by
  classical
  have h1ε_pos : 0 < 1 - ε := by
    by_contra hle; push Not at hle
    have : p_lo * (1 - ε) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp_lo.le hle
    linarith
  let θ₀ : ℝ := p_lo * (1 - ε) - r₀
  have hθ₀_pos : 0 < θ₀ := sub_pos.mpr hr₀_lt
  obtain ⟨N_log, hN_log⟩ := exists_nat_log_le_mul (c := (3 / 40) * ε ^ 2 * p_lo) (by positivity)
  obtain ⟨N_rpow, hN_rpow⟩ := exists_nat_const_le_rpow
    (a := (1 / p_lo) ^ (1 + 2 / ε)) (c := 1) (by positivity) (by norm_num)
  let B_u : ℝ := (1 / p_lo) * Real.exp ((2 / ε) * |Real.log (1 - p_hi)|)
  let N_all : ℕ := max 8 (max N_log (max N_rpow (max (⌈16 / ε⌉₊ + 2) (⌈B_u⌉₊ + 1))))
  refine ⟨N_all, fun n p H _ hn hplo hphi hΔ ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (by omega : 1 ≤ N_all) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hp_pos : 0 < (p : ℝ) := hp_lo.trans_le hplo
  have hnp_pos : 0 < (n : ℝ) * (p : ℝ) := mul_pos hn_pos hp_pos
  let θ₁ : ℝ := (p : ℝ) * (1 - ε) - r₀
  have hθ₁_pos : 0 < θ₁ := hθ₀_pos.trans_le (by dsimp only [θ₀, θ₁]; nlinarith)
  have hθ₁_le_phi : θ₁ ≤ p_hi := by dsimp only [θ₁]; nlinarith
  have hθ₁_lt1 : θ₁ < 1 := hθ₁_le_phi.trans_lt hp_hi
  have h1θ₁_pos : 0 < 1 - θ₁ := sub_pos.mpr hθ₁_lt1
  have h1θ₁_lt1 : 1 - θ₁ < 1 := by linarith
  let E_deg : Set (SimpleGraph (Fin n)) :=
    {G : SimpleGraph (Fin n) | ∀ v : Fin n, (n : ℝ) * (p : ℝ) * (1 - ε) ≤ (G.degree v : ℝ)}
  have hEdeg_compl : (G(Fin n, p)).real E_degᶜ ≤ Real.exp (-ε ^ 2 * (n : ℝ) * (p : ℝ) / 8) := by
    have hsub : E_degᶜ ⊆ ⋃ v ∈ (Finset.univ : Finset (Fin n)),
        {G : SimpleGraph (Fin n) |
          (G.degree v : ℝ) ≤ (1 - (15 / 16) * ε) * ((p : ℝ) * ((n - 1 : ℕ) : ℝ))} := by
      intro G hG
      simp only [E_deg, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hG
      obtain ⟨v, hv⟩ := hG
      refine Set.mem_biUnion (Finset.mem_univ v) ?_
      simp only [Set.mem_ofPred_eq]
      have hceil : 16 / ε ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈16 / ε⌉₊ ≤ n by omega))
      rw [Nat.cast_sub hn1, Nat.cast_one]
      have h1 : (1 - ε) * (n : ℝ) ≤ (1 - (15 / 16) * ε) * ((n : ℝ) - 1) := by
        have h16 := (div_le_iff₀ hε).mp hceil
        linarith
      nlinarith [hv]
    have hv_bound : ∀ v : Fin n,
        (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
          (G.degree v : ℝ) ≤ (1 - (15 / 16) * ε) * ((p : ℝ) * ((n - 1 : ℕ) : ℝ))} ≤
          Real.exp (-ε ^ 2 * (n : ℝ) * (p : ℝ) / 5) := by
      intro v
      have hch := ProbabilityTheory.measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial
        (SimpleGraph.hasLaw_degree_binomialRandom (V := Fin n) v p)
        (δ := (15 / 16) * ε) (by positivity)
      rw [Fintype.card_fin] at hch
      refine hch.trans (Real.exp_le_exp.mpr ?_)
      have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by omega : 5 ≤ N_all) hn)
      rw [Nat.cast_sub hn1, Nat.cast_one]
      have h1 : (4 / 5 : ℝ) * (n : ℝ) ≤ (n : ℝ) - 1 := by linarith
      have h2 : (1 / 5 : ℝ) * ε ^ 2 * (n : ℝ) ≤ (((15 / 16) * ε) ^ 2 / 2) * ((n : ℝ) - 1) := by
        nlinarith [sq_nonneg ε]
      nlinarith
    have hunion :
        (G(Fin n, p)).real E_degᶜ ≤ (n : ℝ) * Real.exp (-ε ^ 2 * (n : ℝ) * (p : ℝ) / 5) := by
      calc (G(Fin n, p)).real E_degᶜ
          ≤ (G(Fin n, p)).real (⋃ v ∈ (Finset.univ : Finset (Fin n)),
              {G : SimpleGraph (Fin n) |
                (G.degree v : ℝ) ≤ (1 - (15 / 16) * ε) * ((p : ℝ) * ((n - 1 : ℕ) : ℝ))}) :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ ∑ v : Fin n, (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
              (G.degree v : ℝ) ≤ (1 - (15 / 16) * ε) * ((p : ℝ) * ((n - 1 : ℕ) : ℝ))} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _v : Fin n, Real.exp (-ε ^ 2 * (n : ℝ) * (p : ℝ) / 5) :=
            Finset.sum_le_sum fun v _ ↦ hv_bound v
        _ = (n : ℝ) * Real.exp (-ε ^ 2 * (n : ℝ) * (p : ℝ) / 5) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlog_n : Real.log (n : ℝ) ≤ (3 / 40) * ε ^ 2 * (n : ℝ) * (p : ℝ) := by
      have h1 := hN_log n (le_trans (by omega : N_log ≤ N_all) hn)
      have h2 : (3 / 40) * ε ^ 2 * (n : ℝ) * p_lo ≤ (3 / 40) * ε ^ 2 * (n : ℝ) * (p : ℝ) :=
        mul_le_mul_of_nonneg_left hplo (by positivity)
      linarith
    calc (G(Fin n, p)).real E_degᶜ
        ≤ (n : ℝ) * Real.exp (-ε ^ 2 * (n : ℝ) * (p : ℝ) / 5) := hunion
      _ = Real.exp (Real.log (n : ℝ) + (-ε ^ 2 * (n : ℝ) * (p : ℝ) / 5)) := by
          rw [Real.exp_add, Real.exp_log hn_pos]
      _ ≤ Real.exp (-ε ^ 2 * (n : ℝ) * (p : ℝ) / 8) :=
          Real.exp_le_exp.mpr (by linarith)
  have hnp_ge_1 : 1 ≤ (n : ℝ) * (p : ℝ) := by
    have h1 : (1 / p_lo) ^ (1 + 2 / ε) ≤ (n : ℝ) := by
      have h := hN_rpow n (le_trans (by omega : N_rpow ≤ N_all) hn)
      rwa [Real.rpow_one] at h
    have h1_le_inv : 1 ≤ 1 / p_lo := by rw [le_div_iff₀ hp_lo]; linarith
    have hpow_le : (1 / p_lo) ^ (1 : ℝ) ≤ (1 / p_lo) ^ (1 + 2 / ε) :=
      Real.rpow_le_rpow_of_exponent_le h1_le_inv (by linarith [show 0 < 2 / ε by positivity])
    rw [Real.rpow_one] at hpow_le
    have h3 : p_lo⁻¹ ≤ (n : ℝ) := by simpa [one_div] using hpow_le.trans h1
    have h4 : 1 ≤ (n : ℝ) * p_lo := (inv_le_iff_one_le_mul₀ hp_lo).mp h3
    exact h4.trans (mul_le_mul_of_nonneg_left hplo hn_pos.le)
  have hu_ge_2div : 2 / ε ≤ uFun n p θ₁ := by
    rw [uFun_def]
    have h1 : (1 / p_lo) * Real.exp ((2 / ε) * |Real.log (1 - p_hi)|) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈B_u⌉₊ ≤ n by omega))
    have h2 : Real.exp ((2 / ε) * |Real.log (1 - p_hi)|) ≤ (n : ℝ) * (p : ℝ) := by
      have : Real.exp ((2 / ε) * |Real.log (1 - p_hi)|) ≤ (n : ℝ) * p_lo := by
        rw [one_div, inv_mul_eq_div, div_le_iff₀ hp_lo] at h1; exact h1
      exact this.trans (mul_le_mul_of_nonneg_left hplo hn_pos.le)
    have hlog_np : (2 / ε) * |Real.log (1 - p_hi)| ≤ Real.log ((n : ℝ) * (p : ℝ)) := by
      rw [← Real.log_exp ((2 / ε) * |Real.log (1 - p_hi)|)]
      exact Real.log_le_log (Real.exp_pos _) h2
    have habs_le : |Real.log (1 - θ₁)| ≤ |Real.log (1 - p_hi)| := by
      rw [abs_of_neg (Real.log_neg h1θ₁_pos (by linarith)),
        abs_of_neg (Real.log_neg (sub_pos.mpr hp_hi) (by linarith))]
      linarith [Real.log_le_log (sub_pos.mpr hp_hi) (by linarith : 1 - p_hi ≤ 1 - θ₁)]
    have habs_pos : 0 < |Real.log (1 - θ₁)| := abs_pos.mpr (Real.log_neg h1θ₁_pos (by linarith)).ne
    have hphi_ne : |Real.log (1 - p_hi)| ≠ 0 :=
      (abs_pos.mpr (Real.log_neg (sub_pos.mpr hp_hi) (by linarith)).ne).ne'
    calc 2 / ε = ((2 / ε) * |Real.log (1 - p_hi)|) / |Real.log (1 - p_hi)| := by
          field_simp [hphi_ne]
      _ ≤ Real.log ((n : ℝ) * (p : ℝ)) / |Real.log (1 - p_hi)| :=
          div_le_div_of_nonneg_right hlog_np (abs_nonneg _)
      _ ≤ Real.log ((n : ℝ) * (p : ℝ)) / |Real.log (1 - θ₁)| :=
          div_le_div_of_nonneg_left (Real.log_nonneg hnp_ge_1) habs_pos habs_le
  have hu_pos : 0 < uFun n p θ₁ := lt_of_lt_of_le (by positivity) hu_ge_2div
  let t : ℕ := ⌊(1 + ε / 2) * uFun n p θ₁⌋₊ + 1
  have ht_gt : (1 + ε / 2) * uFun n p θ₁ < (t : ℝ) := by
    dsimp only [t]; push_cast; exact Nat.lt_floor_add_one _
  have ht_le_budget : (t : ℝ) ≤ (1 + ε) * uFun n p ((p : ℝ) * (1 - ε) - r₀) := by
    have hfl : (⌊(1 + ε / 2) * uFun n p θ₁⌋₊ : ℝ) ≤ (1 + ε / 2) * uFun n p θ₁ :=
      Nat.floor_le (by positivity)
    have h1 : 1 ≤ (ε / 2) * uFun n p θ₁ := by
      have := mul_le_mul_of_nonneg_left hu_ge_2div (by positivity : 0 ≤ ε / 2)
      have halg : (ε / 2) * (2 / ε) = 1 := by field_simp [hε.ne']
      linarith
    dsimp only [t]; push_cast
    change (⌊(1 + ε / 2) * uFun n p θ₁⌋₊ : ℝ) + 1 ≤ (1 + ε) * uFun n p θ₁
    linarith
  have hlt_one : (n : ℝ) * (1 - θ₁) ^ t < 1 := by
    have hpow_lt : (1 - θ₁) ^ t < ((n : ℝ) * (p : ℝ)) ^ (-(1 + ε / 2)) := by
      calc (1 - θ₁) ^ t = (1 - θ₁) ^ (t : ℝ) := (Real.rpow_natCast _ _).symm
        _ < (1 - θ₁) ^ ((1 + ε / 2) * uFun n p θ₁) :=
            Real.rpow_lt_rpow_of_exponent_gt h1θ₁_pos h1θ₁_lt1 ht_gt
        _ = ((n : ℝ) * (p : ℝ)) ^ (-(1 + ε / 2)) :=
            one_sub_rpow_mul_uFun (by positivity) hnp_ge_1 hθ₁_pos hθ₁_lt1
    have hnp_rpow_ge : (n : ℝ) ≤ ((n : ℝ) * (p : ℝ)) ^ (1 + ε / 2) := by
      have h1 : (1 / p_lo) ^ (1 + 2 / ε) ≤ (n : ℝ) := by
        have h := hN_rpow n (le_trans (by omega : N_rpow ≤ N_all) hn)
        rwa [Real.rpow_one] at h
      have h2 : (1 / (p : ℝ)) ^ (1 + 2 / ε) ≤ (n : ℝ) :=
        (Real.rpow_le_rpow (by positivity)
          (one_div_le_one_div_of_le hp_lo hplo) (by positivity)).trans h1
      have h3 : 1 ≤ (n : ℝ) * (p : ℝ) ^ (1 + 2 / ε) := by
        rw [one_div, Real.inv_rpow hp_pos.le] at h2
        exact (inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hp_pos _)).mp h2
      have h4 : (1 : ℝ) ≤ ((n : ℝ) * (p : ℝ) ^ (1 + 2 / ε)) ^ (ε / 2) :=
        Real.one_le_rpow h3 (by positivity)
      rw [Real.mul_rpow hn_pos.le (Real.rpow_nonneg hp_pos.le _),
        ← Real.rpow_mul hp_pos.le] at h4
      have hexp_eq : (1 + 2 / ε) * (ε / 2) = 1 + ε / 2 := by field_simp [hε.ne']; ring
      rw [hexp_eq] at h4
      rw [Real.mul_rpow hn_pos.le hp_pos.le, Real.rpow_add hn_pos, Real.rpow_one]
      calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) * ((n : ℝ) ^ (ε / 2) * (p : ℝ) ^ (1 + ε / 2)) :=
            mul_le_mul_of_nonneg_left h4 hn_pos.le
        _ = (n : ℝ) * (n : ℝ) ^ (ε / 2) * (p : ℝ) ^ (1 + ε / 2) := by ring
    calc (n : ℝ) * (1 - θ₁) ^ t < (n : ℝ) * ((n : ℝ) * (p : ℝ)) ^ (-(1 + ε / 2)) :=
          mul_lt_mul_of_pos_left hpow_lt hn_pos
      _ = (n : ℝ) / ((n : ℝ) * (p : ℝ)) ^ (1 + ε / 2) := by
          rw [Real.rpow_neg hnp_pos.le, ← div_eq_mul_inv]
      _ ≤ 1 := (div_le_one (by positivity)).mpr hnp_rpow_ge
  have hEdeg_sub : E_deg ⊆
      {G : SimpleGraph (Fin n) |
        ((G \ H).dominationNumber : ℝ) ≤ (1 + ε) * uFun n p ((p : ℝ) * (1 - ε) - r₀)} := by
    intro G hG
    simp only [E_deg, Set.mem_ofPred_eq] at hG ⊢
    exact (exists_dominating_tuple_of_minDegree G H hn1 h1θ₁_pos le_rfl hG hΔ hlt_one).trans
      ht_le_budget
  have hgood_ge : 1 - Real.exp (-ε ^ 2 * (n : ℝ) * (p : ℝ) / 8) ≤ (G(Fin n, p)).real E_deg := by
    have hcompl := hEdeg_compl
    rw [measureReal_compl (Set.toFinite _).measurableSet, probReal_univ] at hcompl
    linarith
  exact hgood_ge.trans (measureReal_mono hEdeg_sub (measure_ne_top _ _))

/-- **Lemma 2(b) of Ganesan (`arXiv:2301.05386`, Eq. `dom_bound_up4`)**: upper deviation bound for
`γ(G \ H)` at fixed edge probability `p ∈ (0, 1)` with `r₀ < p * (1 - ε)`. -/
theorem lemma2b_upper_deviation {r₀ ε : ℝ} (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) (hε : 0 < ε)
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hr₀_lt : r₀ < (p : ℝ) * (1 - ε)) :
    ∃ N₀ : ℕ, ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      N₀ ≤ n → (H.maxDegree : ℝ) ≤ r₀ * (n : ℝ) - 1 →
      1 - Real.exp (-ε ^ 2 * (n : ℝ) * (p : ℝ) / 8) ≤
        (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
          ((G \ H).dominationNumber : ℝ) ≤
            (1 + ε) * uFun n p ((p : ℝ) * (1 - ε) - r₀)} := by
  obtain ⟨N₀, hN₀⟩ := lemma2b_upper_deviation_uniform hr₀0 hr₀1 hε hp0 le_rfl hp1 hr₀_lt
  exact ⟨N₀, fun n H _ hn hΔ ↦ hN₀ n p H hn le_rfl le_rfl hΔ⟩

end Lemma2b

/-! ### 2. Lemma 2(c): Very dense regime (`p → 1`) and counterexample to unrounded bound -/

section Lemma2c

/-- **Repaired Lemma 2(c) of Ganesan (`arXiv:2301.05386`, Eq. `dom_bound_case3`)**: upper deviation
bound for `γ(G \ H)` in the very dense regime `q₁ := max (1 - p) (Δ / n) ≤ 2 ^ (-2 / ε - 2)`
with `p < 1`, including the `+ 1` ceiling term required when `q₁ < (n * p) ^ (-(1 + ε))`. -/
theorem lemma2c_upper_deviation {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧
      ∀ (n : ℕ) (p : unitInterval) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        N₀ ≤ n → (p : ℝ) < 1 →
        max (1 - (p : ℝ)) ((H.maxDegree : ℝ) / (n : ℝ)) ≤ (2 : ℝ) ^ (-2 / ε - 2) →
        1 - C / (n : ℝ) ^ (ε / 2) ≤
          (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
            ((G \ H).dominationNumber : ℝ) ≤
              (1 + ε) * uFun n p (1 - max (1 - (p : ℝ)) ((H.maxDegree : ℝ) / (n : ℝ))) + 1} := by
  let C : ℝ := 4 / (3 / 4 : ℝ) ^ (1 + ε / 2) + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨N_logsq, hN_logsq⟩ := exists_nat_log_sq_le_mul
    (c := (1 / 2) / ((1 + ε / 2) / Real.log 2 + 1) ^ 2) (by positivity)
  refine ⟨C, max 8 N_logsq, hC_pos, fun n p H _ hn hp1 hq₁_le ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (by omega : 1 ≤ max 8 N_logsq) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let q₁ : ℝ := max (1 - (p : ℝ)) ((H.maxDegree : ℝ) / (n : ℝ))
  have hq₁_pos : 0 < q₁ := lt_of_lt_of_le (sub_pos.mpr hp1) (le_max_left _ _)
  have hq₁_lt_quarter : q₁ < 1 / 4 := by
    have hpow_lt : (2 : ℝ) ^ (-2 / ε - 2) < (2 : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by have : -2 / ε = -(2 / ε) := neg_div _ _; linarith [show 0 < 2 / ε by positivity])
    have hqtr : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by norm_num
    linarith
  have hp_gt : 3 / 4 < (p : ℝ) := by linarith [show 1 - (p : ℝ) ≤ q₁ from le_max_left _ _]
  have hp_pos : 0 < (p : ℝ) := by linarith
  have hnp_ge : 6 ≤ (n : ℝ) * (p : ℝ) := by
    have hn8 : (8 : ℝ) ≤ (n : ℝ) :=
      by exact_mod_cast (le_trans (by omega : 8 ≤ max 8 N_logsq) hn)
    nlinarith
  have hnp_pos : 0 < (n : ℝ) * (p : ℝ) := by linarith
  have h2q₁_pos : 0 < 2 * q₁ := by positivity
  have habs_2q₁ : |Real.log (2 * q₁)| = -Real.log (2 * q₁) :=
    abs_of_neg (Real.log_neg h2q₁_pos (by linarith))
  have habs_2q₁_ge : Real.log 2 ≤ |Real.log (2 * q₁)| := by
    rw [habs_2q₁]
    have h1 : Real.log (2 * q₁) ≤ Real.log (2⁻¹) := Real.log_le_log h2q₁_pos (by linarith)
    rw [Real.log_inv] at h1; linarith
  have habs_2q₁_pos : 0 < |Real.log (2 * q₁)| :=
    lt_of_lt_of_le (Real.log_pos (by norm_num)) habs_2q₁_ge
  let t : ℕ := ⌈(1 + ε / 2) * Real.log ((n : ℝ) * (p : ℝ)) / |Real.log (2 * q₁)|⌉₊
  have ht_ge : (1 + ε / 2) * Real.log ((n : ℝ) * (p : ℝ)) / |Real.log (2 * q₁)| ≤ (t : ℝ) :=
    Nat.le_ceil _
  have hlog_np_nn : 0 ≤ Real.log ((n : ℝ) * (p : ℝ)) := Real.log_nonneg (by linarith)
  have ht_lt :
      (t : ℝ) < (1 + ε / 2) * Real.log ((n : ℝ) * (p : ℝ)) / |Real.log (2 * q₁)| + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by positivity) hlog_np_nn) habs_2q₁_pos.le)
  have ht_le_budget : (t : ℝ) ≤ (1 + ε) * uFun n p (1 - q₁) + 1 := by
    have hlog_q₁ : Real.log (1 / q₁) ≥ (2 / ε + 2) * Real.log 2 := by
      have hinv : (2 : ℝ) ^ (2 / ε + 2) ≤ 1 / q₁ := by
        rw [le_div_iff₀ hq₁_pos]
        have h1 := mul_le_mul_of_nonneg_left hq₁_le
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 / ε + 2))
        rw [← Real.rpow_add (by norm_num)] at h1
        have hexp0 : (2 / ε + 2) + (-2 / ε - 2) = 0 := by ring
        rw [hexp0, Real.rpow_zero] at h1
        linarith
      have h := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hinv
      rwa [Real.log_rpow (by norm_num)] at h
    have habs_q₁ : |Real.log (1 - (1 - q₁))| = Real.log (1 / q₁) := by
      rw [sub_sub_cancel, abs_of_neg (Real.log_neg hq₁_pos (by linarith)), one_div, Real.log_inv]
    have habs_2q₁_eq : |Real.log (2 * q₁)| = Real.log (1 / q₁) - Real.log 2 := by
      rw [habs_2q₁, one_div, Real.log_inv, Real.log_mul two_ne_zero hq₁_pos.ne']; ring
    have hlog_q₁_pos : 0 < Real.log (1 / q₁) := by
      linarith [habs_2q₁_eq, habs_2q₁_pos, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    have hratio : (1 + ε / 2) / |Real.log (2 * q₁)| ≤ (1 + ε) / |Real.log (1 - (1 - q₁))| := by
      rw [habs_q₁, habs_2q₁_eq,
        div_le_div_iff₀ (by linarith [habs_2q₁_eq, habs_2q₁_pos]) hlog_q₁_pos]
      have h1 : (1 + ε) * Real.log 2 ≤ (ε / 2) * Real.log (1 / q₁) := by
        have h2 := mul_le_mul_of_nonneg_left hlog_q₁ (by positivity : 0 ≤ ε / 2)
        have halg : (ε / 2) * ((2 / ε + 2) * Real.log 2) = (1 + ε) * Real.log 2 := by
          field_simp [hε.ne']
        linarith
      nlinarith
    calc (t : ℝ)
        ≤ (1 + ε / 2) * Real.log ((n : ℝ) * (p : ℝ)) / |Real.log (2 * q₁)| + 1 := ht_lt.le
      _ = ((1 + ε / 2) / |Real.log (2 * q₁)|) * Real.log ((n : ℝ) * (p : ℝ)) + 1 := by ring
      _ ≤ ((1 + ε) / |Real.log (1 - (1 - q₁))|) * Real.log ((n : ℝ) * (p : ℝ)) + 1 := by gcongr
      _ = (1 + ε) * uFun n p (1 - q₁) + 1 := by rw [uFun_def]; ring
  have ht_sq_le : (t : ℝ) ^ 2 ≤ (1 / 2) * (n : ℝ) := by
    have hlog_np_le : Real.log ((n : ℝ) * (p : ℝ)) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hnp_pos (by nlinarith [unitInterval.le_one p])
    have ht_le_c : (t : ℝ) ≤ ((1 + ε / 2) / Real.log 2 + 1) * Real.log (n : ℝ) := by
      have hlog1 : 1 ≤ Real.log (n : ℝ) := by
        have hn8 : (8 : ℝ) ≤ (n : ℝ) :=
          by exact_mod_cast (le_trans (by omega : 8 ≤ max 8 N_logsq) hn)
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) (exp_one_le_four.trans (by linarith))
      have hmul_eq : ((1 + ε / 2) / Real.log 2 + 1) * Real.log (n : ℝ) =
          (1 + ε / 2) * Real.log (n : ℝ) / Real.log 2 + Real.log (n : ℝ) := by ring
      calc (t : ℝ)
          ≤ (1 + ε / 2) * Real.log ((n : ℝ) * (p : ℝ)) / |Real.log (2 * q₁)| + 1 := ht_lt.le
        _ ≤ (1 + ε / 2) * Real.log (n : ℝ) / Real.log 2 + 1 := by gcongr
        _ ≤ ((1 + ε / 2) / Real.log 2 + 1) * Real.log (n : ℝ) := by linarith
    have hlogsq := hN_logsq n (le_trans (by omega : N_logsq ≤ max 8 N_logsq) hn)
    have hne : ((1 + ε / 2) / Real.log 2 + 1) ^ 2 ≠ 0 := by positivity
    calc (t : ℝ) ^ 2 ≤ (((1 + ε / 2) / Real.log 2 + 1) * Real.log (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le_c 2
      _ = ((1 + ε / 2) / Real.log 2 + 1) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by ring
      _ ≤ ((1 + ε / 2) / Real.log 2 + 1) ^ 2 *
            (((1 / 2) / ((1 + ε / 2) / Real.log 2 + 1) ^ 2) * (n : ℝ)) := by gcongr
      _ = (1 / 2) * (n : ℝ) := by field_simp [hne]
  let f (v : Fin n) (u : Fin n) : ℝ :=
    if u ∈ H.neighborFinset v then 1 else if u = v then 0 else 1 - (p : ℝ)
  let B : ℝ := ((n : ℝ) * (p : ℝ)) ^ (-(1 + ε / 2))
  have hf_avg : ∀ v : Fin n, ((∑ u : Fin n, f v u) / (n : ℝ)) ^ t ≤ B := by
    intro v
    have hpt : ∀ u : Fin n, f v u ≤
        (if u ∈ H.neighborFinset v then (1 : ℝ) else 0) + (1 - (p : ℝ)) := fun u ↦ by
      dsimp only [f]; split_ifs <;> linarith [unitInterval.le_one p]
    have hsum_nb : ∑ u : Fin n, (if u ∈ H.neighborFinset v then (1 : ℝ) else 0) =
        ((H.neighborFinset v).card : ℝ) := by
      simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hsum_f : ∑ u : Fin n, f v u ≤ (n : ℝ) * (2 * q₁) := by
      calc ∑ u : Fin n, f v u
          ≤ ∑ u : Fin n, ((if u ∈ H.neighborFinset v then (1 : ℝ) else 0) + (1 - (p : ℝ))) :=
            Finset.sum_le_sum fun u _ ↦ hpt u
        _ = ((H.neighborFinset v).card : ℝ) + (n : ℝ) * (1 - (p : ℝ)) := by
            rw [Finset.sum_add_distrib, hsum_nb, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (H.maxDegree : ℝ) + (n : ℝ) * (1 - (p : ℝ)) := by
            gcongr
            rw [H.card_neighborFinset_eq_degree]
            exact Nat.cast_le.mpr (H.degree_le_maxDegree v)
        _ = (n : ℝ) * ((H.maxDegree : ℝ) / (n : ℝ) + (1 - (p : ℝ))) := by field_simp [hn_pos.ne']
        _ ≤ (n : ℝ) * (2 * q₁) := by
            have h1 : (H.maxDegree : ℝ) / (n : ℝ) ≤ q₁ := le_max_right _ _
            have h2 : 1 - (p : ℝ) ≤ q₁ := le_max_left _ _
            nlinarith
    have hbase_le : (∑ u : Fin n, f v u) / (n : ℝ) ≤ 2 * q₁ := by
      rw [div_le_iff₀ hn_pos]; linarith
    have hbase_nn : 0 ≤ (∑ u : Fin n, f v u) / (n : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun u _ ↦ by
        dsimp only [f]; split_ifs <;> linarith [unitInterval.le_one p]) hn_pos.le
    have h2q₁_pow : (2 * q₁) ^ t ≤ B := by
      dsimp only [B]
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos h2q₁_pos, Real.rpow_def_of_pos hnp_pos]
      refine Real.exp_le_exp.mpr ?_
      rw [habs_2q₁] at ht_ge
      have hneg_pos : 0 < -Real.log (2 * q₁) := by linarith [habs_2q₁, habs_2q₁_pos]
      have h1 : (1 + ε / 2) * Real.log ((n : ℝ) * (p : ℝ)) ≤ (t : ℝ) * (-Real.log (2 * q₁)) :=
        (div_le_iff₀ hneg_pos).mp ht_ge
      linarith
    exact (pow_le_pow_left₀ hbase_nn hbase_le t).trans h2q₁_pow
  obtain ⟨x, hx_inj0, hxZ⟩ := exists_injective_tuple_prod_le hn1 ht_sq_le f
    (fun _ _ ↦ by dsimp only [f]; split_ifs <;> linarith [unitInterval.le_one p])
    (by positivity) hf_avg
  have hBZ_le : 4 * (n : ℝ) * B ≤ C / (n : ℝ) ^ (ε / 2) := by
    dsimp only [B, C]
    rw [Real.rpow_neg hnp_pos.le, Real.mul_rpow hn_pos.le hp_pos.le, Real.rpow_add hn_pos,
      Real.rpow_one]
    have hp_rpow : (3 / 4 : ℝ) ^ (1 + ε / 2) ≤ (p : ℝ) ^ (1 + ε / 2) :=
      Real.rpow_le_rpow (by norm_num) hp_gt.le (by positivity)
    have hdiv_le : 4 / (p : ℝ) ^ (1 + ε / 2) ≤ 4 / (3 / 4 : ℝ) ^ (1 + ε / 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hp_rpow
    calc 4 * (n : ℝ) * ((n : ℝ) * (n : ℝ) ^ (ε / 2) * (p : ℝ) ^ (1 + ε / 2))⁻¹
        = (4 / (p : ℝ) ^ (1 + ε / 2)) / (n : ℝ) ^ (ε / 2) := by
            field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hp_pos (1 + ε / 2)).ne']
      _ ≤ (4 / (3 / 4 : ℝ) ^ (1 + ε / 2) + 1) / (n : ℝ) ^ (ε / 2) := by
            gcongr; linarith
  have hf_le : ∀ v ∉ Finset.univ.image x, ∀ i : Fin t,
      (if x i ∉ H.closedNeighborFinset v then 1 - (p : ℝ) else 1) ≤ f v (x i) := by
    intro v hvD i
    have hne_v : x i ≠ v := fun h ↦ hvD (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
    by_cases hmem : x i ∈ H.closedNeighborFinset v
    · rw [ite_eq_right (not_not.mpr hmem)]
      rcases (H.mem_closedNeighborFinset v (x i)).mp hmem with rfl | hadj
      · exact absurd rfl hne_v
      · dsimp only [f]; rw [ite_eq_left ((H.mem_neighborFinset v (x i)).mpr hadj)]
    · rw [ite_eq_left hmem]
      have hnot_nb : x i ∉ H.neighborFinset v := fun hm ↦ hmem <| by
        rw [H.mem_closedNeighborFinset]
        exact Or.inr ((H.mem_neighborFinset v (x i)).mp hm)
      dsimp only [f]; rw [ite_eq_right hnot_nb, ite_eq_right hne_v]
  have hmain := binomialRandom_real_dominationNumber_le_of_tuple_sum p H hx_inj0
    (fun _ _ ↦ by dsimp only [f]; split_ifs <;> linarith [unitInterval.le_one p])
    hf_le hxZ ht_le_budget
  linarith

/-- **Counterexample to the unrounded bound in Lemma 2(c) (`arXiv:2301.05386`, Eq.
`dom_bound_case3`)**: for every `ε > 0`, `C > 0`, and `N₀ : ℕ`, there exist `n ≥ N₀`,
`p : unitInterval` with `(p : ℝ) < 1`, and `H : SimpleGraph (Fin n)` (`H = ⊥`) satisfying
`q₁ := max (1 - p) (Δ / n) ≤ 2 ^ (-2 / ε - 2)` such that `(1 + ε) * uFun n p (1 - q₁) < 1`,
forcing the unrounded event `{G | ((G \ H).dominationNumber : ℝ) ≤ (1 + ε) * uFun n p (1 - q₁)}`
to be empty while `1 - C / n ^ (ε / 2) > 0`. -/
theorem lemma2c_upper_deviation_counterexample {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) (N₀ : ℕ) :
    ∃ (n : ℕ) (p : unitInterval) (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      N₀ ≤ n ∧ (p : ℝ) < 1 ∧
      max (1 - (p : ℝ)) ((H.maxDegree : ℝ) / (n : ℝ)) ≤ (2 : ℝ) ^ (-2 / ε - 2) ∧
      (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
        ((G \ H).dominationNumber : ℝ) ≤
          (1 + ε) * uFun n p (1 - max (1 - (p : ℝ)) ((H.maxDegree : ℝ) / (n : ℝ)))} <
        1 - C / (n : ℝ) ^ (ε / 2) := by
  obtain ⟨N₁, hN₁⟩ :=
    exists_nat_const_le_rpow (a := 2 * C) (c := ε / 2) (by positivity) (by positivity)
  let n : ℕ := max 2 (max N₀ N₁)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let δ : ℝ := min ((2 : ℝ) ^ (-2 / ε - 2)) (Real.exp (-((1 + ε) * Real.log (n : ℝ) + 1)))
  have hδ_pos : 0 < δ := lt_min (Real.rpow_pos_of_pos (by norm_num) _) (Real.exp_pos _)
  have hδ_lt_half : δ < 1 / 2 := by
    have h1 : δ ≤ (2 : ℝ) ^ (-2 / ε - 2) := min_le_left _ _
    have h2 : (2 : ℝ) ^ (-2 / ε - 2) < (2 : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by have : -2 / ε = -(2 / ε) := neg_div _ _; linarith [show 0 < 2 / ε by positivity])
    have h3 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by norm_num
    linarith
  let p : unitInterval := ⟨1 - δ, by linarith, by linarith⟩
  have hbot_deg : ((⊥ : SimpleGraph (Fin n)).maxDegree : ℝ) = 0 := by simp
  have hmax : max (1 - (p : ℝ)) (((⊥ : SimpleGraph (Fin n)).maxDegree : ℝ) / (n : ℝ)) = δ := by
    have h1 : 1 - (p : ℝ) = δ := by dsimp only [p]; ring
    rw [h1, hbot_deg, zero_div, max_eq_left hδ_pos.le]
  refine ⟨n, p, ⊥, inferInstance,
    (le_max_left _ _).trans (le_max_right _ _), by dsimp only [p]; linarith, ?_, ?_⟩
  · rw [hmax]; exact min_le_left _ _
  · have hu_lt : (1 + ε) * uFun n p (1 - δ) < 1 := by
      rw [uFun_def, sub_sub_cancel]
      have hlog_np_le : Real.log ((n : ℝ) * (p : ℝ)) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (mul_pos hn_pos (by dsimp only [p]; linarith))
          (by dsimp only [p]; nlinarith)
      have habs_δ : (1 + ε) * Real.log (n : ℝ) + 1 ≤ |Real.log δ| := by
        rw [abs_of_neg (Real.log_neg hδ_pos (by linarith))]
        have h1 : Real.log δ ≤ -((1 + ε) * Real.log (n : ℝ) + 1) := by
          rw [← Real.log_exp (-((1 + ε) * Real.log (n : ℝ) + 1))]
          exact Real.log_le_log hδ_pos (min_le_right _ _)
        linarith
      have habs_pos : 0 < |Real.log δ| := by
        linarith [show (0 : ℝ) < (1 + ε) * Real.log (n : ℝ) + 1 by positivity]
      rw [mul_div_assoc', div_lt_one habs_pos]
      nlinarith
    have hempty : {G : SimpleGraph (Fin n) |
        ((G \ (⊥ : SimpleGraph (Fin n))).dominationNumber : ℝ) ≤
          (1 + ε) * uFun n p (1 - δ)} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have h1 : (1 : ℝ) ≤ ((G \ (⊥ : SimpleGraph (Fin n))).dominationNumber : ℝ) := by
        exact_mod_cast (G \ (⊥ : SimpleGraph (Fin n))).one_le_dominationNumber_of_nonempty
      linarith
    have h2C : 2 * C ≤ (n : ℝ) ^ (ε / 2) := hN₁ n ((le_max_right _ _).trans (le_max_right _ _))
    have hrpow_pos : 0 < (n : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hn_pos _
    have hdiv : C / (n : ℝ) ^ (ε / 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hrpow_pos (by norm_num)]; linarith
    have hev_eq : {G : SimpleGraph (Fin n) |
        ((G \ (⊥ : SimpleGraph (Fin n))).dominationNumber : ℝ) ≤
          (1 + ε) * uFun n p (1 - max (1 - (p : ℝ))
            (((⊥ : SimpleGraph (Fin n)).maxDegree : ℝ) / (n : ℝ)))} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have h0 : ((⊥ : SimpleGraph (Fin n)).maxDegree : ℝ) = 0 := by simp
      have hm : max (1 - (p : ℝ)) (((⊥ : SimpleGraph (Fin n)).maxDegree : ℝ) / (n : ℝ)) = δ := by
        have h1 : 1 - (p : ℝ) = δ := by dsimp only [p]; ring
        rw [h1, h0, zero_div, max_eq_left hδ_pos.le]
      rw [hm]
      have hnot := Set.ext_iff.mp hempty G
      simpa using hnot
    rw [hev_eq, measureReal_empty]
    linarith

end Lemma2c

end Papers.arxiv_2301_05386

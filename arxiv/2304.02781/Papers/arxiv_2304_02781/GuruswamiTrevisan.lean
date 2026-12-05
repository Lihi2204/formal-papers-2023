module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, "Inapproximability
   of sufficient reasons for decision trees", arXiv:2304.02781,
   https://arxiv.org/abs/2304.02781. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02781.Defs
public import Papers.arxiv_2304_02781.GuruswamiTrevisanBounds
public import Papers.arxiv_2304_02781.GuruswamiTrevisanReduction
import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.PCP.Approximation.MaxThreeSAT
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Guruswami–Trevisan Inapproximability of 1-in-E`k`HS (`arXiv:2304.02781`, Section 4)

Completeness, soundness, and NP-hardness for the Guruswami–Trevisan (2005, Lemma 13) theorem
cited in `main.tex:184-187`:

* `guruswami_trevisan_one_in_ekhs_npHard`: for every `δ > 0` with `e⁻¹ + δ < 1`, there exists
  `k ≥ 2` such that `GapOneInEKHS k (e⁻¹ + δ)` is NP-hard.
* `exists_one_in_ekhs_half_npHard`: there exists `k ≥ 2` such that `GapOneInEKHS k (1 / 2)` is
  NP-hard (`main.tex:187`).

## Main definitions

* `InjTuple`, `liftIdx`, `psOfIdx`, `smoothClauseOf`.

## Main results

* `satisfiable_smoothToOneInEKHS`, `satFrac_smoothToOneInEKHS_le`.
* `two_le_incDeg`, `guruswami_trevisan_one_in_ekhs_npHard`, `exists_one_in_ekhs_half_npHard`.
-/

public section

namespace Papers.arxiv_2304_02781

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded
open Turing.MultiTapeTM

/-- **Completeness of `smoothToOneInEKHS`**: if `G` is satisfiable, loopless, and `D'`-regular,
then `smoothToOneInEKHS r s m G` is satisfiable as a 1-in-E`k`HS instance. -/
theorem satisfiable_smoothToOneInEKHS {G : Graph Bool} {D' r s m : ℕ}
    (hloop : G.IsLoopless) (hreg : ∀ v < G.vertices, (incEdges G v).length = D')
    (hsat : (G.toGraph colorEval).Satisfiable) :
    SatisfiableOneIn (smoothToOneInEKHS r s m G) := by
  classical
  obtain ⟨ℓ, r_lab, hcomp⟩ := smooth_completeness hsat (r := r) (s := s)
  let α : ℕ → Bool := fun x =>
    decide (∃ u : SmoothLeft G r, x = varCode G.edges.length (fun i => (u i).val) (ℓ u))
  refine ⟨α, fun c hc => ?_⟩
  have hnd : c.Nodup := (isExactKHS_smoothToOneInEKHS hloop c hc).2
  obtain ⟨S, _, v_S, hv_S, u_bar, hu_bar, e, he, χ, _, rfl⟩ :=
    mem_smoothToOneInEKHS_iff.1 hc
  obtain ⟨φV, hφV⟩ := listPow_range_equiv s G.vertices
  obtain ⟨φU, hφU⟩ := listPow_range_equiv (r - s) G.edges.length
  let vS' := φV.symm ⟨v_S, hv_S⟩
  let uB' := φU.symm ⟨u_bar, hu_bar⟩
  let v : SmoothRight G r s := (S, vS', uB')
  have hvS_eq : v_S = List.ofFn fun j => (v.2.1 j).val := by
    have h1 := hφV vS'
    have h2 : (φV vS').1 = v_S := congrArg Subtype.val (φV.apply_symm_apply ⟨v_S, hv_S⟩)
    exact h2.symm.trans h1
  have huB_eq : u_bar = List.ofFn fun j => (v.2.2 j).val := by
    have h1 := hφU uB'
    have h2 : (φU uB').1 = u_bar := congrArg Subtype.val (φU.apply_symm_apply ⟨u_bar, hu_bar⟩)
    exact h2.symm.trans h1
  obtain ⟨φP, hφP⟩ := incEdgeTuplesFrom_equiv hreg v
  obtain ⟨he_len, _, he_mem⟩ := mem_listDistinctPow_iff.1 he
  let ι : Fin m → Fin s → Fin D' := fun j =>
    φP.symm ⟨e.getD j.val [], by
      have hj : j.val < e.length := by omega
      rw [list_getD_eq _ _ hj, ← hvS_eq]
      exact he_mem _ (List.getElem_mem hj)⟩
  have hps_eq : ∀ j : Fin m, e.getD j.val [] = psOfIdx hreg v (ι j) := fun j => by
    have h1 := hφP (ι j)
    have h2 : (φP (ι j)).1 = e.getD j.val [] :=
      congrArg Subtype.val (φP.apply_symm_apply _)
    exact h2.symm.trans h1
  let jStar : Fin m := χ (r_lab v)
  let uStar : SmoothLeft G r := smoothSrc G v (liftIdx hreg v (ι jStar))
  let xStar : ℕ := varCode G.edges.length (fun i => (uStar i).val) (ℓ uStar)
  have hmem_star : xStar ∈ smoothClause G S u_bar e χ := by
    rw [mem_smoothClause_iff]
    refine ⟨jStar, ℓ uStar, ?_, ?_⟩
    · rw [hps_eq jStar, show S = v.1 from rfl, projOfList_psOfIdx, hcomp]
    · rw [hps_eq jStar, huB_eq, show S = v.1 from rfl, uOfList_psOfIdx]
  have hα_star : α xStar = true := by
    simp only [α, decide_eq_true_eq]; exact ⟨uStar, rfl⟩
  have huniq : ∀ x ∈ smoothClause G S u_bar e χ, α x = true → x = xStar := by
    intro x hx hαx
    obtain ⟨j, a, hχj, rfl⟩ := (mem_smoothClause_iff G S u_bar e χ x).1 hx
    simp only [α, decide_eq_true_eq] at hαx
    obtain ⟨u', hu'⟩ := hαx
    rw [hps_eq j, huB_eq, show S = v.1 from rfl, uOfList_psOfIdx] at hu'
    obtain ⟨hu_eq, ha_eq⟩ := varCode_injective
      (fun i => by have := (smoothSrc G v (liftIdx hreg v (ι j)) i).isLt; omega)
      (fun i => by have := (u' i).isLt; omega) hu'
    have hu_fin : smoothSrc G v (liftIdx hreg v (ι j)) = u' :=
      funext fun i => Fin.ext (congrFun hu_eq i)
    have hj_eq : j = jStar := by
      rw [← hχj, hps_eq j, show S = v.1 from rfl, projOfList_psOfIdx, ha_eq, ← hu_fin, hcomp]
    subst hj_eq
    simp only [xStar, hps_eq jStar, huB_eq, show S = v.1 from rfl, uOfList_psOfIdx, uStar,
      ha_eq, ← hu_fin]
  have hfilt : (smoothClause G S u_bar e χ).filter α = [xStar] := by
    have hnd_f : ((smoothClause G S u_bar e χ).filter α).Nodup := hnd.filter _
    have hsub : ((smoothClause G S u_bar e χ).filter α).toFinset = {xStar} := by
      ext x
      simp only [List.mem_toFinset, List.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hαx⟩ => huniq x hx hαx, fun h => h ▸ ⟨hmem_star, hα_star⟩⟩
    have hcard1 : ((smoothClause G S u_bar e χ).filter α).length = 1 := by
      rw [← List.toFinset_card_of_nodup hnd_f, hsub, Finset.card_singleton]
    rcases hf : (smoothClause G S u_bar e χ).filter α with _ | ⟨y, ys⟩
    · simp [hf] at hcard1
    · rcases ys with _ | ⟨_, _⟩
      · have hy : y ∈ (smoothClause G S u_bar e χ).filter α := by rw [hf]; simp
        rw [List.mem_filter] at hy
        rw [huniq y hy.1 hy.2]
      · simp [hf] at hcard1
  rw [evalOneInClause_eq_true_iff, List.countP_eq_length_filter, hfilt, List.length_singleton]

/-- **1-coordinate marginal symmetry** on `InjTuple D' s m`. -/
private theorem injTuple_marginal_one {D' s m : ℕ} (j : Fin m)
    (Q : (Fin s → Fin D') → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun e : InjTuple D' s m => Q (e.1 j)).card * D' ^ s =
      Fintype.card (InjTuple D' s m) * (Finset.univ.filter Q).card := by
  let cnt (x : Fin s → Fin D') : ℕ :=
    (Finset.univ.filter fun e : InjTuple D' s m => e.1 j = x).card
  have hconst : ∀ x y : Fin s → Fin D', cnt x = cnt y := by
    intro x y
    let σ := Equiv.swap x y
    refine Finset.card_bij (fun e _ => ⟨σ ∘ e.1, σ.injective.comp e.2⟩)
      (fun e he => ?_) (fun e₁ _ e₂ _ h => ?_) (fun e he => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      simp [σ, he]
    · apply Subtype.ext; funext i
      exact σ.injective (congrFun (congrArg Subtype.val h) i)
    · refine ⟨⟨σ.symm ∘ e.1, σ.symm.injective.comp e.2⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        simp [σ, he]
      · apply Subtype.ext; funext i; simp [σ]
  rcases isEmpty_or_nonempty (Fin s → Fin D') with hE | hne
  · have h0 : D' ^ s = 0 := by
      rw [← Fintype.card_fin D', ← Fintype.card_fin s, ← Fintype.card_fun]
      exact Fintype.card_eq_zero
    have hI : IsEmpty (InjTuple D' s m) := ⟨fun e => hE.false (e.1 j)⟩
    simp [h0, Fintype.card_eq_zero]
  · obtain ⟨x₀⟩ := hne
    have htot : Fintype.card (InjTuple D' s m) = D' ^ s * cnt x₀ := by
      have h1 : Fintype.card (InjTuple D' s m) = ∑ x : Fin s → Fin D', cnt x := by
        simp only [cnt, Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        simp
      rw [h1, Finset.sum_congr rfl (fun x _ => hconst x x₀), Finset.sum_const, smul_eq_mul]
      simp [Fintype.card_fin]
    have hQ : (Finset.univ.filter fun e : InjTuple D' s m => Q (e.1 j)).card =
        (Finset.univ.filter Q).card * cnt x₀ := by
      have h1 : (Finset.univ.filter fun e : InjTuple D' s m => Q (e.1 j)).card =
          ∑ x ∈ Finset.univ.filter Q, cnt x := by
        simp only [cnt, Finset.card_eq_sum_ones]
        rw [Finset.sum_filter]
        trans ∑ e : InjTuple D' s m, ∑ x ∈ Finset.univ.filter Q, if e.1 j = x then 1 else 0
        · refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hq : Q (e.1 j)
          · rw [ite_eq_left hq, Finset.sum_eq_single (e.1 j)]
            · simp
            · intro x _ hx; simp [hx.symm]
            · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩) h
          · rw [ite_eq_right hq]
            symm
            refine Finset.sum_eq_zero fun x hx => ?_
            have hne' : e.1 j ≠ x := fun h => hq (h ▸ (Finset.mem_filter.1 hx).2)
            simp [hne']
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => (Finset.sum_filter _ _).symm
      rw [h1, Finset.sum_congr rfl (fun x _ => hconst x x₀), Finset.sum_const, smul_eq_mul]
    rw [htot, hQ]; ring

/-- **2-coordinate marginal symmetry** on `InjTuple D' s m` for `j₁ ≠ j₂`. -/
private theorem injTuple_marginal_two {D' s m : ℕ} {j₁ j₂ : Fin m} (hj : j₁ ≠ j₂)
    (Q : (Fin s → Fin D') → (Fin s → Fin D') → Prop) [∀ x y, Decidable (Q x y)] :
    (Finset.univ.filter fun e : InjTuple D' s m => Q (e.1 j₁) (e.1 j₂)).card *
        (D' ^ s * (D' ^ s - 1)) =
      Fintype.card (InjTuple D' s m) *
        (Finset.univ.filter fun p : (Fin s → Fin D') × (Fin s → Fin D') =>
          p.1 ≠ p.2 ∧ Q p.1 p.2).card := by
  let cnt (x₁ x₂ : Fin s → Fin D') : ℕ :=
    (Finset.univ.filter fun e : InjTuple D' s m => e.1 j₁ = x₁ ∧ e.1 j₂ = x₂).card
  have hconst : ∀ (x₁ x₂ y₁ y₂ : Fin s → Fin D'), x₁ ≠ x₂ → y₁ ≠ y₂ → cnt x₁ x₂ = cnt y₁ y₂ := by
    intro x₁ x₂ y₁ y₂ hx hy
    let σ₁ := Equiv.swap x₁ y₁
    let σ := σ₁.trans (Equiv.swap (σ₁ x₂) y₂)
    have hσ1 : σ x₁ = y₁ := by
      dsimp only [σ, Equiv.trans_apply]
      have h1 : σ₁ x₁ = y₁ := Equiv.swap_apply_left x₁ y₁
      rw [h1]
      have hne1 : y₁ ≠ σ₁ x₂ := by
        rw [← h1]; exact fun h => hx (σ₁.injective h)
      exact Equiv.swap_apply_of_ne_of_ne hne1 hy
    have hσ2 : σ x₂ = y₂ := by
      dsimp only [σ, Equiv.trans_apply]
      exact Equiv.swap_apply_left _ _
    refine Finset.card_bij (fun e _ => ⟨σ ∘ e.1, σ.injective.comp e.2⟩)
      (fun e he => ?_) (fun e₁ _ e₂ _ h => ?_) (fun e he => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨by simp [he.1, hσ1], by simp [he.2, hσ2]⟩
    · apply Subtype.ext; funext i
      exact σ.injective (congrFun (congrArg Subtype.val h) i)
    · refine ⟨⟨σ.symm ∘ e.1, σ.symm.injective.comp e.2⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact ⟨by simp [he.1, ← hσ1], by simp [he.2, ← hσ2]⟩
      · apply Subtype.ext; funext i; simp
  let distPairs := Finset.univ.filter fun p : (Fin s → Fin D') × (Fin s → Fin D') => p.1 ≠ p.2
  have hcard_dist : distPairs.card = D' ^ s * (D' ^ s - 1) := by
    have h1 : distPairs.card = ∑ x : Fin s → Fin D',
        ((Finset.univ : Finset (Fin s → Fin D')).erase x).card := by
      simp only [distPairs, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y; simp [Finset.mem_erase, ne_comm]
    rw [h1]
    simp [Finset.card_erase_of_mem, Fintype.card_fin]
  rcases distPairs.eq_empty_or_nonempty with hemp | ⟨⟨x₀, y₀⟩, hxy₀⟩
  · have h0 : D' ^ s * (D' ^ s - 1) = 0 := by rw [← hcard_dist, hemp]; simp
    have hE : IsEmpty (InjTuple D' s m) := ⟨fun e => by
      have hm1 : (e.1 j₁, e.1 j₂) ∈ distPairs :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hj (e.2 h)⟩
      rw [hemp] at hm1
      exact Finset.notMem_empty _ hm1⟩
    simp [h0, Fintype.card_eq_zero]
  · have hxy_ne : x₀ ≠ y₀ := (Finset.mem_filter.1 hxy₀).2
    have htot : Fintype.card (InjTuple D' s m) = distPairs.card * cnt x₀ y₀ := by
      have h1 : Fintype.card (InjTuple D' s m) = ∑ p ∈ distPairs, cnt p.1 p.2 := by
        rw [← Finset.card_univ, Finset.card_eq_sum_ones]
        simp only [cnt, Finset.card_eq_sum_ones]
        trans ∑ e : InjTuple D' s m,
            ∑ p ∈ distPairs, if e.1 j₁ = p.1 ∧ e.1 j₂ = p.2 then 1 else 0
        · refine Finset.sum_congr rfl fun e _ => ?_
          have hne : e.1 j₁ ≠ e.1 j₂ := fun h => hj (e.2 h)
          rw [Finset.sum_eq_single (e.1 j₁, e.1 j₂)]
          · simp
          · intro p _ hpne
            split_ifs with h2
            · exfalso; exact hpne (Prod.ext h2.1.symm h2.2.symm)
            · rfl
          · intro h
            exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ (e.1 j₁, e.1 j₂), hne⟩) h
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => (Finset.sum_filter _ _).symm
      rw [h1, Finset.sum_congr rfl (fun p hp =>
        hconst p.1 p.2 x₀ y₀ (Finset.mem_filter.1 hp).2 hxy_ne), Finset.sum_const, smul_eq_mul]
    have hQ : (Finset.univ.filter fun e : InjTuple D' s m => Q (e.1 j₁) (e.1 j₂)).card =
        (Finset.univ.filter fun p : (Fin s → Fin D') × (Fin s → Fin D') =>
          p.1 ≠ p.2 ∧ Q p.1 p.2).card * cnt x₀ y₀ := by
      let S_Q := Finset.univ.filter fun p : (Fin s → Fin D') × (Fin s → Fin D') =>
        p.1 ≠ p.2 ∧ Q p.1 p.2
      have h1 : (Finset.univ.filter fun e : InjTuple D' s m => Q (e.1 j₁) (e.1 j₂)).card =
          ∑ p ∈ S_Q, cnt p.1 p.2 := by
        simp only [cnt, Finset.card_eq_sum_ones]
        rw [Finset.sum_filter]
        trans ∑ e : InjTuple D' s m,
            ∑ p ∈ S_Q, if e.1 j₁ = p.1 ∧ e.1 j₂ = p.2 then 1 else 0
        · refine Finset.sum_congr rfl fun e _ => ?_
          have hne : e.1 j₁ ≠ e.1 j₂ := fun h => hj (e.2 h)
          by_cases hq : Q (e.1 j₁) (e.1 j₂)
          · rw [ite_eq_left hq, Finset.sum_eq_single (e.1 j₁, e.1 j₂)]
            · simp
            · intro p _ hpne
              split_ifs with h2
              · exfalso; exact hpne (Prod.ext h2.1.symm h2.2.symm)
              · rfl
            · intro h
              exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne, hq⟩) h
          · rw [ite_eq_right hq]
            symm
            refine Finset.sum_eq_zero fun p hp => ?_
            have hpQ := (Finset.mem_filter.1 hp).2.2
            split_ifs with h2
            · exfalso; exact hq (h2.1 ▸ h2.2 ▸ hpQ)
            · rfl
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => (Finset.sum_filter _ _).symm
      rw [h1, Finset.sum_congr rfl (fun p hp =>
        hconst p.1 p.2 x₀ y₀ (Finset.mem_filter.1 hp).2.1 hxy_ne), Finset.sum_const, smul_eq_mul]
    rw [htot, hQ, hcard_dist]; ring

/-- Helper for soundness: bound the pair-collision event `Bad2` using 2-coordinate marginal
symmetry and `smooth_soundness`. -/
private theorem smooth_bad2_bound {G : Graph Bool} {D' r s m T : ℕ}
    (hE : G.edges ≠ []) (hloop : G.IsLoopless) (hwf : G.WellFormed)
    (hreg : ∀ v < G.vertices, (incEdges G v).length = D')
    (hDpos : 2 ≤ D' ^ s)
    (hVI_pos : (0 : ℝ) <
      ((Fintype.card (SmoothRight G r s) * Fintype.card (InjTuple D' s m) : ℕ) : ℝ))
    {ε : ℝ} (hε : ε ≤ ((twoToOneIncidence G).toGraph projectionEval).unsatVal)
    (ℓ : Fin T → SmoothLeft G r → (Fin r → Fin 6)) :
    ((Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
        ∃ (j₁ j₂ : Fin m), j₁ ≠ j₂ ∧ ∃ (i₁ i₂ : Fin T),
          smoothProj G q.1 (liftIdx hreg q.1 (q.2.1 j₁))
            (ℓ i₁ (smoothSrc G q.1 (liftIdx hreg q.1 (q.2.1 j₁)))) =
          smoothProj G q.1 (liftIdx hreg q.1 (q.2.1 j₂))
            (ℓ i₂ (smoothSrc G q.1 (liftIdx hreg q.1 (q.2.1 j₂))))).card : ℝ) /
      ((Fintype.card (SmoothRight G r s) * Fintype.card (InjTuple D' s m) : ℕ) : ℝ) ≤
      2 * (m : ℝ) ^ 2 * (T : ℝ) ^ 2 *
        (1 - ε ^ 3 / 6000) ^ ((s : ℝ) / Real.logb 2 18) := by
  classical
  let Bad2 (v : SmoothRight G r s) (e : InjTuple D' s m) : Prop :=
    ∃ (j₁ j₂ : Fin m), j₁ ≠ j₂ ∧ ∃ (i₁ i₂ : Fin T),
      smoothProj G v (liftIdx hreg v (e.1 j₁))
        (ℓ i₁ (smoothSrc G v (liftIdx hreg v (e.1 j₁)))) =
      smoothProj G v (liftIdx hreg v (e.1 j₂))
        (ℓ i₂ (smoothSrc G v (liftIdx hreg v (e.1 j₂))))
  let PairEq (i₁ i₂ : Fin T) (v : SmoothRight G r s) (ι₁ ι₂ : Fin s → Fin D') : Prop :=
    smoothProj G v (liftIdx hreg v ι₁) (ℓ i₁ (smoothSrc G v (liftIdx hreg v ι₁))) =
    smoothProj G v (liftIdx hreg v ι₂) (ℓ i₂ (smoothSrc G v (liftIdx hreg v ι₂)))
  have hpair_bound : ∀ (j₁ j₂ : Fin m) (_ : j₁ ≠ j₂) (i₁ i₂ : Fin T),
      ((Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
        PairEq i₁ i₂ q.1 (q.2.1 j₁) (q.2.1 j₂)).card : ℝ) /
      ((Fintype.card (SmoothRight G r s) * Fintype.card (InjTuple D' s m) : ℕ) : ℝ) ≤
      2 * (1 - ε ^ 3 / 6000) ^ ((s : ℝ) / Real.logb 2 18) := by
    intro j₁ j₂ hj i₁ i₂
    let f₁ (v : SmoothRight G r s) (ι : Fin s → Fin D') : SmoothGamma r s :=
      smoothProj G v (liftIdx hreg v ι) (ℓ i₁ (smoothSrc G v (liftIdx hreg v ι)))
    let f₂ (v : SmoothRight G r s) (ι : Fin s → Fin D') : SmoothGamma r s :=
      smoothProj G v (liftIdx hreg v ι) (ℓ i₂ (smoothSrc G v (liftIdx hreg v ι)))
    let r_lab : SmoothRight G r s → SmoothGamma r s := fun v =>
      (Finset.exists_max_image Finset.univ
        (fun b : SmoothGamma r s =>
          (Finset.univ.filter fun ι : Fin s → Fin D' => f₁ v ι = b).card)
        Finset.univ_nonempty).choose
    have hr_max : ∀ (v : SmoothRight G r s) (b : SmoothGamma r s),
        (Finset.univ.filter fun ι : Fin s → Fin D' => f₁ v ι = b).card ≤
        (Finset.univ.filter fun ι : Fin s → Fin D' => f₁ v ι = r_lab v).card := fun v b =>
      (Finset.exists_max_image Finset.univ
        (fun b : SmoothGamma r s =>
          (Finset.univ.filter fun ι : Fin s → Fin D' => f₁ v ι = b).card)
        Finset.univ_nonempty).choose_spec.2 b (Finset.mem_univ b)
    have hper_v : ∀ v : SmoothRight G r s,
        (Finset.univ.filter fun p : (Fin s → Fin D') × (Fin s → Fin D') =>
          f₁ v p.1 = f₂ v p.2).card ≤
        D' ^ s * (Finset.univ.filter fun ι : Fin s → Fin D' => f₁ v ι = r_lab v).card := by
      intro v
      have h1 : (Finset.univ.filter fun p : (Fin s → Fin D') × (Fin s → Fin D') =>
            f₁ v p.1 = f₂ v p.2).card =
          ∑ ι₂ : Fin s → Fin D',
            (Finset.univ.filter fun ι₁ : Fin s → Fin D' => f₁ v ι₁ = f₂ v ι₂).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
      rw [h1]
      refine (Finset.sum_le_sum fun ι₂ _ => hr_max v (f₂ v ι₂)).trans_eq ?_
      simp [Fintype.card_fin]
    have hmarg : (Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
          PairEq i₁ i₂ q.1 (q.2.1 j₁) (q.2.1 j₂)).card * (D' ^ s * (D' ^ s - 1)) ≤
        Fintype.card (InjTuple D' s m) * D' ^ s *
          (Finset.univ.filter fun q : SmoothRight G r s × (Fin s → Fin D') =>
            f₁ q.1 q.2 = r_lab q.1).card := by
      have h1 : (Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
            PairEq i₁ i₂ q.1 (q.2.1 j₁) (q.2.1 j₂)).card =
          ∑ v : SmoothRight G r s,
            (Finset.univ.filter fun e : InjTuple D' s m =>
              PairEq i₁ i₂ v (e.1 j₁) (e.1 j₂)).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      have h2 : (Finset.univ.filter fun q : SmoothRight G r s × (Fin s → Fin D') =>
            f₁ q.1 q.2 = r_lab q.1).card =
          ∑ v : SmoothRight G r s,
            (Finset.univ.filter fun ι : Fin s → Fin D' => f₁ v ι = r_lab v).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      rw [h1, h2, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [injTuple_marginal_two hj (PairEq i₁ i₂ v)]
      have hsub : (Finset.univ.filter fun p : (Fin s → Fin D') × (Fin s → Fin D') =>
            p.1 ≠ p.2 ∧ PairEq i₁ i₂ v p.1 p.2).card ≤
          (Finset.univ.filter fun p : (Fin s → Fin D') × (Fin s → Fin D') =>
            f₁ v p.1 = f₂ v p.2).card :=
        Finset.card_le_card fun p hp =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2.2⟩
      calc Fintype.card (InjTuple D' s m) *
            (Finset.univ.filter fun p : (Fin s → Fin D') × (Fin s → Fin D') =>
              p.1 ≠ p.2 ∧ PairEq i₁ i₂ v p.1 p.2).card
          ≤ Fintype.card (InjTuple D' s m) *
              (D' ^ s * (Finset.univ.filter fun ι : Fin s → Fin D' => f₁ v ι = r_lab v).card) :=
            Nat.mul_le_mul_left _ (hsub.trans (hper_v v))
        _ = Fintype.card (InjTuple D' s m) * D' ^ s *
              (Finset.univ.filter fun ι : Fin s → Fin D' => f₁ v ι = r_lab v).card := by ring
    have hsnd := smooth_soundness hE hloop hwf hreg hε (ℓ i₁) r_lab
    have hmargR : ((Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
          PairEq i₁ i₂ q.1 (q.2.1 j₁) (q.2.1 j₂)).card : ℝ) *
        ((D' ^ s : ℝ) * ((D' ^ s : ℝ) - 1)) ≤
        (Fintype.card (InjTuple D' s m) : ℝ) * (D' ^ s : ℝ) *
          ((Finset.univ.filter fun q : SmoothRight G r s × (Fin s → Fin D') =>
            f₁ q.1 q.2 = r_lab q.1).card : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).2 hmarg
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ D' ^ s), Nat.cast_pow, Nat.cast_one] at this
      exact this
    have hD2 : (D' ^ s : ℝ) ≤ 2 * ((D' ^ s : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (D' ^ s : ℝ) := by exact_mod_cast hDpos
      linarith
    have hDsub_pos : (0 : ℝ) < (D' ^ s : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (D' ^ s : ℝ) := by exact_mod_cast hDpos
      linarith
    have hD_pos_R : (0 : ℝ) < (D' ^ s : ℝ) := by
      have : (2 : ℝ) ≤ (D' ^ s : ℝ) := by exact_mod_cast hDpos
      linarith
    have hratio : ((Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
          PairEq i₁ i₂ q.1 (q.2.1 j₁) (q.2.1 j₂)).card : ℝ) /
        ((Fintype.card (SmoothRight G r s) * Fintype.card (InjTuple D' s m) : ℕ) : ℝ) ≤
        2 * (((Finset.univ.filter fun q : SmoothRight G r s × (Fin s → Fin D') =>
          f₁ q.1 q.2 = r_lab q.1).card : ℝ) /
          ((Fintype.card (SmoothRight G r s) * D' ^ s : ℕ) : ℝ)) := by
      have hstep1 : ((Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
            PairEq i₁ i₂ q.1 (q.2.1 j₁) (q.2.1 j₂)).card : ℝ) /
          ((Fintype.card (SmoothRight G r s) * Fintype.card (InjTuple D' s m) : ℕ) : ℝ) ≤
          ((D' ^ s : ℝ) / ((D' ^ s : ℝ) - 1)) *
            (((Finset.univ.filter fun q : SmoothRight G r s × (Fin s → Fin D') =>
              f₁ q.1 q.2 = r_lab q.1).card : ℝ) /
              ((Fintype.card (SmoothRight G r s) * D' ^ s : ℕ) : ℝ)) := by
        rw [div_le_iff₀ hVI_pos]
        have hrew : ((D' ^ s : ℝ) / ((D' ^ s : ℝ) - 1)) *
              (((Finset.univ.filter fun q : SmoothRight G r s × (Fin s → Fin D') =>
                f₁ q.1 q.2 = r_lab q.1).card : ℝ) /
                ((Fintype.card (SmoothRight G r s) * D' ^ s : ℕ) : ℝ)) *
              ((Fintype.card (SmoothRight G r s) * Fintype.card (InjTuple D' s m) : ℕ) : ℝ) =
            ((Fintype.card (InjTuple D' s m) : ℝ) * (D' ^ s : ℝ) *
              ((Finset.univ.filter fun q : SmoothRight G r s × (Fin s → Fin D') =>
                f₁ q.1 q.2 = r_lab q.1).card : ℝ)) /
              ((D' ^ s : ℝ) * ((D' ^ s : ℝ) - 1)) := by
          have hVne : (Fintype.card (SmoothRight G r s) : ℝ) ≠ 0 := by
            have : (0 : ℝ) < (Fintype.card (SmoothRight G r s) : ℝ) *
                (Fintype.card (InjTuple D' s m) : ℝ) := by simpa using hVI_pos
            exact (mul_pos_iff.1 this |>.elim (fun h => h.1.ne') (fun h => h.1.ne))
          have hDne : (D' ^ s : ℝ) ≠ 0 := hD_pos_R.ne'
          have hDsub_ne : (D' ^ s : ℝ) - 1 ≠ 0 := hDsub_pos.ne'
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
          have halg : ∀ (a b c d x : ℝ), b ≠ 0 → c ≠ 0 → d ≠ 0 →
              (c / d) * (a / (b * c)) * (b * x) = (x * c * a) / (c * d) :=
            fun a b c d x hb hc hd => by field_simp
          exact halg _ _ _ _ _ hVne hDne hDsub_ne
        rw [hrew, le_div_iff₀ (mul_pos hD_pos_R hDsub_pos)]
        exact hmargR
      refine hstep1.trans ?_
      have hfrac : (D' ^ s : ℝ) / ((D' ^ s : ℝ) - 1) ≤ 2 := (div_le_iff₀ hDsub_pos).2 hD2
      exact mul_le_mul_of_nonneg_right hfrac (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    exact hratio.trans (mul_le_mul_of_nonneg_left hsnd (by norm_num))
  have hunion2 : (Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
        Bad2 q.1 q.2).card ≤
      ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ i₁ : Fin T, ∑ i₂ : Fin T,
        if j₁ ≠ j₂ then
          (Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
            PairEq i₁ i₂ q.1 (q.2.1 j₁) (q.2.1 j₂)).card
        else 0 := by
    have hsub : (Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
          Bad2 q.1 q.2) ⊆
        Finset.univ.biUnion fun j₁ : Fin m => Finset.univ.biUnion fun j₂ : Fin m =>
          Finset.univ.biUnion fun i₁ : Fin T => Finset.univ.biUnion fun i₂ : Fin T =>
            if j₁ ≠ j₂ then
              Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
                PairEq i₁ i₂ q.1 (q.2.1 j₁) (q.2.1 j₂)
            else ∅ := by
      intro q hq
      obtain ⟨j₁, j₂, hj, i₁, i₂, hEq⟩ := (Finset.mem_filter.1 hq).2
      refine Finset.mem_biUnion.2 ⟨j₁, Finset.mem_univ _,
        Finset.mem_biUnion.2 ⟨j₂, Finset.mem_univ _,
          Finset.mem_biUnion.2 ⟨i₁, Finset.mem_univ _,
            Finset.mem_biUnion.2 ⟨i₂, Finset.mem_univ _, ?_⟩⟩⟩⟩
      rw [ite_eq_left hj]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hEq⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum fun j₁ _ => Finset.card_biUnion_le.trans ?_
    refine Finset.sum_le_sum fun j₂ _ => Finset.card_biUnion_le.trans ?_
    refine Finset.sum_le_sum fun i₁ _ => Finset.card_biUnion_le.trans ?_
    refine Finset.sum_le_sum fun i₂ _ => ?_
    split_ifs <;> simp
  have hR2 : ((Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
        Bad2 q.1 q.2).card : ℝ) /
      ((Fintype.card (SmoothRight G r s) * Fintype.card (InjTuple D' s m) : ℕ) : ℝ) ≤
      ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ i₁ : Fin T, ∑ i₂ : Fin T,
        if j₁ ≠ j₂ then
          ((Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
            PairEq i₁ i₂ q.1 (q.2.1 j₁) (q.2.1 j₂)).card : ℝ) /
          ((Fintype.card (SmoothRight G r s) * Fintype.card (InjTuple D' s m) : ℕ) : ℝ)
        else 0 := by
    have hcast : ((Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
        Bad2 q.1 q.2).card : ℝ) ≤
      ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ i₁ : Fin T, ∑ i₂ : Fin T,
        if j₁ ≠ j₂ then
          ((Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
            PairEq i₁ i₂ q.1 (q.2.1 j₁) (q.2.1 j₂)).card : ℝ)
        else 0 := by
      refine ((Nat.cast_le (α := ℝ)).2 hunion2).trans_eq ?_
      simp only [Nat.cast_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      split_ifs <;> simp
    have hdiv := div_le_div_of_nonneg_right hcast hVI_pos.le
    refine hdiv.trans_eq ?_
    simp only [Finset.sum_div]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    split_ifs <;> simp
  refine hR2.trans ?_
  have hterm2 : ∀ (j₁ j₂ : Fin m) (i₁ i₂ : Fin T),
      (if j₁ ≠ j₂ then
        ((Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
          PairEq i₁ i₂ q.1 (q.2.1 j₁) (q.2.1 j₂)).card : ℝ) /
        ((Fintype.card (SmoothRight G r s) * Fintype.card (InjTuple D' s m) : ℕ) : ℝ)
      else 0) ≤ 2 * (1 - ε ^ 3 / 6000) ^ ((s : ℝ) / Real.logb 2 18) := by
    intro j₁ j₂ i₁ i₂
    split_ifs with hj
    · exact hpair_bound j₁ j₂ hj i₁ i₂
    · have hbase : 0 ≤ 1 - ε ^ 3 / 6000 := by
        have hle1 : ε ≤ 1 := hε.trans (ConstraintGraph.unsatVal_le_one _)
        have : ε ^ 3 ≤ 1 := by
          rcases le_or_gt 0 ε with h | h
          · exact pow_le_one₀ h hle1
          · exact (Odd.pow_nonpos (by decide) h.le).trans zero_le_one
        linarith
      have := Real.rpow_nonneg hbase ((s : ℝ) / Real.logb 2 18)
      linarith
  refine (Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ =>
    Finset.sum_le_sum fun i₁ _ => Finset.sum_le_sum fun i₂ _ =>
      hterm2 j₁ j₂ i₁ i₂).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- **Soundness of `smoothToOneInEKHS`**: for any loopless, well-formed, `D'`-regular `G` with
`G.edges ≠ []`, `m ≥ 2`, `R ≥ 1`, `1 ≤ s ≤ r`, `m ≤ D' ^ s`, and
`ε ≤ ((twoToOneIncidence G).toGraph projectionEval).unsatVal`, every assignment satisfies at most a
fraction `e⁻¹ + 1 / (m - 1) + (1 + e * R) * e^(-R) + m * T² * (s / r) + 2 * m² * T² * η` of
clauses, where `T = R * m` and `η = (1 - ε³ / 6000) ^ (s / log₂ 18)`. -/
theorem satFrac_smoothToOneInEKHS_le {G : Graph Bool} {D' r s m R : ℕ}
    (hm : 2 ≤ m) (hR : 1 ≤ R) (hs : 1 ≤ s) (hsr : s ≤ r)
    (hE : G.edges ≠ []) (hloop : G.IsLoopless) (hwf : G.WellFormed)
    (hreg : ∀ v < G.vertices, (incEdges G v).length = D')
    (hmD : m ≤ D' ^ s)
    {ε : ℝ} (hε : ε ≤ ((twoToOneIncidence G).toGraph projectionEval).unsatVal)
    (α : ℕ → Bool) :
    satFracOneIn (smoothToOneInEKHS r s m G) α ≤
      Real.exp (-1) + 1 / ((m : ℝ) - 1) +
        (1 + Real.exp 1 * (R : ℝ)) * Real.exp (-(R : ℝ)) +
        (m : ℝ) * ((R * m : ℕ) : ℝ) ^ 2 * ((s : ℝ) / (r : ℝ)) +
        2 * (m : ℝ) ^ 2 * ((R * m : ℕ) : ℝ) ^ 2 *
          (1 - ε ^ 3 / 6000) ^ ((s : ℝ) / Real.logb 2 18) := by
  classical
  let T := R * m
  have hTpos : 0 < T := by positivity
  have hDpos : 2 ≤ D' ^ s := by omega
  have hD'pos : 0 < D' := by
    by_contra h0; push Not at h0
    have : D' = 0 := by omega
    rw [this, zero_pow (by omega : s ≠ 0)] at hDpos; omega
  have hMpos : 0 < G.edges.length := List.length_pos_of_ne_nil hE
  have hVpos : 0 < G.vertices := by
    have := (hwf _ (List.get_mem G.edges ⟨0, hMpos⟩)).1; omega
  have hVcard_pos : 0 < Fintype.card (SmoothRight G r s) := by
    obtain ⟨S₀, _, hS₀⟩ := Finset.exists_subset_card_eq
      (by simpa using hsr : s ≤ (Finset.univ : Finset (Fin r)).card)
    exact Fintype.card_pos_iff.2 ⟨(⟨S₀, hS₀⟩, fun _ => ⟨0, hVpos⟩, fun _ => ⟨0, hMpos⟩)⟩
  have hIcard_pos : 0 < Fintype.card (InjTuple D' s m) := by
    let eFin := Fintype.equivFin (Fin s → Fin D')
    have hcard : Fintype.card (Fin s → Fin D') = D' ^ s := by
      simp [Fintype.card_fin]
    let f : Fin m → (Fin s → Fin D') := fun j => eFin.symm ⟨j.val, by omega⟩
    have hfinj : Function.Injective f := fun j₁ j₂ h =>
      Fin.ext (by simpa [f] using congrArg Fin.val (eFin.symm.injective h))
    exact Fintype.card_pos_iff.2 ⟨⟨f, hfinj⟩⟩
  have hVI_pos : (0 : ℝ) <
      ((Fintype.card (SmoothRight G r s) * Fintype.card (InjTuple D' s m) : ℕ) : ℝ) := by
    positivity
  let L (u : SmoothLeft G r) : Finset (Fin r → Fin 6) :=
    Finset.univ.filter fun a => α (varCode G.edges.length (fun i => (u i).val) a) = true
  let S_u (u : SmoothLeft G r) : Finset (Fin r → Fin 6) :=
    (Finset.exists_subset_card_eq (Nat.min_le_left (L u).card T)).choose
  have hS_sub : ∀ u, S_u u ⊆ L u := fun u =>
    (Finset.exists_subset_card_eq (Nat.min_le_left (L u).card T)).choose_spec.1
  have hS_card : ∀ u, (S_u u).card = min (L u).card T := fun u =>
    (Finset.exists_subset_card_eq (Nat.min_le_left (L u).card T)).choose_spec.2
  have hS_eq_L : ∀ u, (L u).card < T → S_u u = L u := fun u hlt =>
    Finset.eq_of_subset_of_card_le (hS_sub u) (by rw [hS_card u, Nat.min_eq_left hlt.le])
  let ℓ : Fin T → SmoothLeft G r → (Fin r → Fin 6) := fun i u =>
    if h : 0 < (S_u u).card then
      ((S_u u).equivFin.symm ⟨i.val % (S_u u).card, Nat.mod_lt _ h⟩).1
    else fun _ => 0
  have hℓ_cover : ∀ u, ∀ a ∈ S_u u, ∃ i : Fin T, ℓ i u = a := by
    intro u a ha
    have hpos : 0 < (S_u u).card := Finset.card_pos.2 ⟨a, ha⟩
    let k := (S_u u).equivFin ⟨a, ha⟩
    have hklt : k.val < T := lt_of_lt_of_le k.isLt (by rw [hS_card u]; exact Nat.min_le_right _ _)
    refine ⟨⟨k.val, hklt⟩, ?_⟩
    simp only [ℓ, hpos, ↓reduceDIte, Nat.mod_eq_of_lt k.isLt, Fin.eta, k, Equiv.symm_apply_apply]
  let P (v : SmoothRight G r s) (e : InjTuple D' s m) : ℝ :=
    ((Finset.univ.filter fun χ : SmoothGamma r s → Fin m =>
      evalOneInClause α (smoothClauseOf hreg v e χ) = true).card : ℝ) /
      ((m : ℝ) ^ Fintype.card (SmoothGamma r s))
  have hsat_eq : satFracOneIn (smoothToOneInEKHS r s m G) α =
      (∑ v : SmoothRight G r s, ∑ e : InjTuple D' s m, P v e) /
        ((Fintype.card (SmoothRight G r s) * Fintype.card (InjTuple D' s m) : ℕ) : ℝ) := by
    obtain ⟨hcnt, hlen⟩ := countSatOneIn_and_length_smoothToOneInEKHS hreg α
    have hne : smoothToOneInEKHS r s m G ≠ [] :=
      smoothToOneInEKHS_ne_nil (by omega) hsr hVpos hE hreg hmD
    have hlenR : ((smoothToOneInEKHS r s m G).length : ℝ) =
        ((Fintype.card (SmoothRight G r s) * Fintype.card (InjTuple D' s m) : ℕ) : ℝ) *
          ((m : ℝ) ^ Fintype.card (SmoothGamma r s)) := by
      rw [hlen, Nat.cast_mul (_ * _) _, Nat.cast_pow]
    have hm_ne : ((m : ℝ) ^ Fintype.card (SmoothGamma r s)) ≠ 0 := by positivity
    rw [satFracOneIn_eq_iff hne, hlenR, hcnt]
    simp only [P, ← Finset.sum_div]
    rw [div_div, mul_comm ((m : ℝ) ^ _), div_mul_cancel₀ _ (mul_ne_zero hVI_pos.ne' hm_ne)]
    push_cast
    rfl
  have hcount_clause : ∀ (v : SmoothRight G r s) (e : InjTuple D' s m)
      (χ : SmoothGamma r s → Fin m),
      (smoothClauseOf hreg v e χ).countP α =
        ∑ j : Fin m,
          ∑ b ∈ (L (smoothSrc G v (liftIdx hreg v (e.1 j)))).image
            (smoothProj G v (liftIdx hreg v (e.1 j))),
            if χ b = j then
              ((L (smoothSrc G v (liftIdx hreg v (e.1 j)))).filter fun a =>
                smoothProj G v (liftIdx hreg v (e.1 j)) a = b).card
            else 0 := by
    intro v e χ
    rw [countP_smoothClauseOf]
    refine Finset.sum_congr rfl fun j _ => ?_
    set u_j := smoothSrc G v (liftIdx hreg v (e.1 j))
    set π_j := smoothProj G v (liftIdx hreg v (e.1 j))
    have hfilt_eq : (Finset.univ.filter fun a : Fin r → Fin 6 =>
          α (varCode G.edges.length (fun i => (u_j i).val) a) = true ∧ χ (π_j a) = j) =
        (L u_j).filter fun a => χ (π_j a) = j := by
      ext a; simp [L]
    rw [hfilt_eq]
    have hbiU : ((L u_j).filter fun a => χ (π_j a) = j) =
        (((L u_j).image π_j).filter fun b => χ b = j).biUnion fun b =>
          (L u_j).filter fun a => π_j a = b := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · intro ⟨ha, hχa⟩; exact ⟨π_j a, ⟨⟨a, ha, rfl⟩, hχa⟩, ha, rfl⟩
      · rintro ⟨b, ⟨_, hχb⟩, ha, rfl⟩; exact ⟨ha, hχb⟩
    rw [hbiU, Finset.card_biUnion]
    · rw [Finset.sum_filter]
    · intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro a h1 h2
      exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
  let Bad1 (v : SmoothRight G r s) (e : InjTuple D' s m) : Prop :=
    ∃ (j : Fin m) (a a' : Fin r → Fin 6),
      a ∈ S_u (smoothSrc G v (liftIdx hreg v (e.1 j))) ∧
      a' ∈ S_u (smoothSrc G v (liftIdx hreg v (e.1 j))) ∧
      a ≠ a' ∧
      smoothProj G v (liftIdx hreg v (e.1 j)) a =
        smoothProj G v (liftIdx hreg v (e.1 j)) a'
  let Bad2 (v : SmoothRight G r s) (e : InjTuple D' s m) : Prop :=
    ∃ (j₁ j₂ : Fin m), j₁ ≠ j₂ ∧ ∃ (i₁ i₂ : Fin T),
      smoothProj G v (liftIdx hreg v (e.1 j₁))
        (ℓ i₁ (smoothSrc G v (liftIdx hreg v (e.1 j₁)))) =
      smoothProj G v (liftIdx hreg v (e.1 j₂))
        (ℓ i₂ (smoothSrc G v (liftIdx hreg v (e.1 j₂))))
  have hP_le_one : ∀ v e, P v e ≤ 1 := fun v e => by
    unfold P
    rw [div_le_one (by positivity)]
    have hle : (Finset.univ.filter fun χ : SmoothGamma r s → Fin m =>
        evalOneInClause α (smoothClauseOf hreg v e χ) = true).card ≤
        Fintype.card (SmoothGamma r s → Fin m) := Finset.card_le_univ _
    simpa [Fintype.card_fun, Fintype.card_fin] using (Nat.cast_le (α := ℝ)).2 hle
  have hP_pt : ∀ v e, P v e ≤
      (Real.exp (-1) + 1 / ((m : ℝ) - 1)) +
      (1 + Real.exp 1 * (R : ℝ)) * Real.exp (-(R : ℝ)) +
      (if Bad1 v e then (1 : ℝ) else 0) + (if Bad2 v e then (1 : ℝ) else 0) := by
    intro v e
    have hnn_disj : 0 ≤ Real.exp (-1) + 1 / ((m : ℝ) - 1) := by
      have : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      positivity
    have hnn_heavy : 0 ≤ (1 + Real.exp 1 * (R : ℝ)) * Real.exp (-(R : ℝ)) := by positivity
    have hnn_b1 : 0 ≤ (if Bad1 v e then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have hnn_b2 : 0 ≤ (if Bad2 v e then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    by_cases hb1 : Bad1 v e
    · simp only [hb1, ↓reduceIte]; linarith [hP_le_one v e]
    · by_cases hheavy : ∃ jStar : Fin m,
          T ≤ (L (smoothSrc G v (liftIdx hreg v (e.1 jStar)))).card
      · obtain ⟨jStar, hjStar⟩ := hheavy
        set uS := smoothSrc G v (liftIdx hreg v (e.1 jStar))
        set πS := smoothProj G v (liftIdx hreg v (e.1 jStar))
        have hScard : (S_u uS).card = R * m := by
          rw [hS_card uS, Nat.min_eq_right hjStar]
        have hπ_inj : Set.InjOn πS (S_u uS) := fun a ha a' ha' h => by
          by_contra hne
          exact hb1 ⟨jStar, a, a', ha, ha', hne, h⟩
        have hUsub : (S_u uS).image πS ⊆ (L uS).image πS := Finset.image_subset_image (hS_sub uS)
        have hUcard : ((S_u uS).image πS).card = R * m := by
          rw [Finset.card_image_of_injOn hπ_inj, hScard]
        have hbound := heavy_clause_prob_bound hm hR
          (fun j => (L (smoothSrc G v (liftIdx hreg v (e.1 j)))).image
            (smoothProj G v (liftIdx hreg v (e.1 j))))
          (fun j b => ((L (smoothSrc G v (liftIdx hreg v (e.1 j)))).filter fun a =>
            smoothProj G v (liftIdx hreg v (e.1 j)) a = b).card)
          (fun j b hb => by
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
            exact Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, rfl⟩⟩)
          jStar ((S_u uS).image πS) hUsub hUcard
        have hPeq : P v e = ((Finset.univ.filter fun χ : SmoothGamma r s → Fin m =>
            (∑ j : Fin m, ∑ b ∈ (L (smoothSrc G v (liftIdx hreg v (e.1 j)))).image
              (smoothProj G v (liftIdx hreg v (e.1 j))),
              if χ b = j then ((L (smoothSrc G v (liftIdx hreg v (e.1 j)))).filter fun a =>
                smoothProj G v (liftIdx hreg v (e.1 j)) a = b).card else 0) = 1).card : ℝ) /
            ((m : ℝ) ^ Fintype.card (SmoothGamma r s)) := by
          unfold P
          refine congrArg (fun k : ℕ => (k : ℝ) / _) (congrArg Finset.card ?_)
          ext χ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, evalOneInClause_eq_true_iff,
            hcount_clause v e χ]
        rw [hPeq]
        linarith
      · push Not at hheavy
        by_cases hb2 : Bad2 v e
        · simp only [hb2, ↓reduceIte]; linarith [hP_le_one v e]
        · have hdisj : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
              Disjoint
                ((L (smoothSrc G v (liftIdx hreg v (e.1 j₁)))).image
                  (smoothProj G v (liftIdx hreg v (e.1 j₁))))
                ((L (smoothSrc G v (liftIdx hreg v (e.1 j₂)))).image
                  (smoothProj G v (liftIdx hreg v (e.1 j₂)))) := by
            intro j₁ j₂ hne
            rw [Finset.disjoint_left]
            intro b hb1' hb2'
            obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.1 hb1'
            obtain ⟨a₂, ha₂, hEq⟩ := Finset.mem_image.1 hb2'
            rw [← hS_eq_L _ (hheavy j₁)] at ha₁
            rw [← hS_eq_L _ (hheavy j₂)] at ha₂
            obtain ⟨i₁, hi₁⟩ := hℓ_cover _ a₁ ha₁
            obtain ⟨i₂, hi₂⟩ := hℓ_cover _ a₂ ha₂
            exact hb2 ⟨j₁, j₂, hne, i₁, i₂, by rw [hi₁, hi₂, hEq]⟩
          have hbound := disjoint_clause_prob_bound hm
            (fun j => (L (smoothSrc G v (liftIdx hreg v (e.1 j)))).image
              (smoothProj G v (liftIdx hreg v (e.1 j))))
            (fun j b => ((L (smoothSrc G v (liftIdx hreg v (e.1 j)))).filter fun a =>
              smoothProj G v (liftIdx hreg v (e.1 j)) a = b).card)
            hdisj
            (fun j b hb => by
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
              exact Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, rfl⟩⟩)
          have hPeq : P v e = ((Finset.univ.filter fun χ : SmoothGamma r s → Fin m =>
              (∑ j : Fin m, ∑ b ∈ (L (smoothSrc G v (liftIdx hreg v (e.1 j)))).image
                (smoothProj G v (liftIdx hreg v (e.1 j))),
                if χ b = j then ((L (smoothSrc G v (liftIdx hreg v (e.1 j)))).filter fun a =>
                  smoothProj G v (liftIdx hreg v (e.1 j)) a = b).card else 0) = 1).card : ℝ) /
              ((m : ℝ) ^ Fintype.card (SmoothGamma r s)) := by
            unfold P
            refine congrArg (fun k : ℕ => (k : ℝ) / _) (congrArg Finset.card ?_)
            ext χ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, evalOneInClause_eq_true_iff,
              hcount_clause v e χ]
          rw [hPeq]
          linarith
  -- Bound `Pr[Bad1] ≤ m * T² * (s / r)`
  have hBad1 : ((Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
        Bad1 q.1 q.2).card : ℝ) /
      ((Fintype.card (SmoothRight G r s) * Fintype.card (InjTuple D' s m) : ℕ) : ℝ) ≤
      (m : ℝ) * (T : ℝ) ^ 2 * ((s : ℝ) / (r : ℝ)) := by
    let Coll (v : SmoothRight G r s) (ι : Fin s → Fin D') : Prop :=
      ∃ (a a' : Fin r → Fin 6), a ∈ S_u (smoothSrc G v (liftIdx hreg v ι)) ∧
        a' ∈ S_u (smoothSrc G v (liftIdx hreg v ι)) ∧ a ≠ a' ∧
        smoothProj G v (liftIdx hreg v ι) a = smoothProj G v (liftIdx hreg v ι) a'
    have hunion : (Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
          Bad1 q.1 q.2).card ≤
        ∑ j : Fin m, ∑ v : SmoothRight G r s,
          (Finset.univ.filter fun e : InjTuple D' s m => Coll v (e.1 j)).card := by
      have h1 : (Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
            Bad1 q.1 q.2).card =
          ∑ v : SmoothRight G r s,
            (Finset.univ.filter fun e : InjTuple D' s m => Bad1 v e).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_le_sum fun v _ => ?_
      have hsub : (Finset.univ.filter fun e : InjTuple D' s m => Bad1 v e) ⊆
          Finset.univ.biUnion fun j : Fin m =>
            Finset.univ.filter fun e : InjTuple D' s m => Coll v (e.1 j) := by
        intro e he
        obtain ⟨j, a, a', ha, ha', hne, hEq⟩ := (Finset.mem_filter.1 he).2
        exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, a, a', ha, ha', hne, hEq⟩⟩
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hcoll_eq : (∑ v : SmoothRight G r s,
          (Finset.univ.filter fun ι : Fin s → Fin D' => Coll v ι).card : ℕ) =
        (Finset.univ.filter fun q : SmoothRight G r s × (Fin s → Fin D') => Coll q.1 q.2).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    have hsmooth_tot : ((Finset.univ.filter fun q : SmoothRight G r s × (Fin s → Fin D') =>
          Coll q.1 q.2).card : ℝ) /
        ((Fintype.card (SmoothRight G r s) * D' ^ s : ℕ) : ℝ) ≤
        (T : ℝ) ^ 2 * ((s : ℝ) / (r : ℝ)) := by
      have hbij : (Finset.univ.filter fun q : SmoothRight G r s × (Fin s → Fin D') =>
            Coll q.1 q.2).card =
          ∑ u : SmoothLeft G r,
            (Finset.univ.filter fun p : SubsetChoice r s × (Fin s → Bool) =>
              let q := (smoothEdgeEquiv hreg hwf).symm (u, p)
              Coll q.1 q.2).card := by
        have h1 : (Finset.univ.filter fun q : SmoothRight G r s × (Fin s → Fin D') =>
              Coll q.1 q.2).card =
            (Finset.univ.filter fun x : SmoothLeft G r × (SubsetChoice r s × (Fin s → Bool)) =>
              let q := (smoothEdgeEquiv hreg hwf).symm x
              Coll q.1 q.2).card := by
          refine Finset.card_bij (fun q _ => smoothEdgeEquiv hreg hwf q)
            (fun q hq => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Equiv.symm_apply_apply] at hq ⊢; exact hq)
            (fun _ _ _ _ h => (smoothEdgeEquiv hreg hwf).injective h)
            (fun x hx => ⟨(smoothEdgeEquiv hreg hwf).symm x, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx,
              by simp⟩)
        rw [h1]
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      have hcard_eq : Fintype.card (SmoothRight G r s) * D' ^ s =
          Fintype.card (SmoothLeft G r) * (Fintype.card (SubsetChoice r s) * 2 ^ s) := by
        have := Fintype.card_congr (smoothEdgeEquiv (r := r) (s := s) hreg hwf)
        simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using this
      have hper_u : ∀ u : SmoothLeft G r,
          ((Finset.univ.filter fun p : SubsetChoice r s × (Fin s → Bool) =>
              let q := (smoothEdgeEquiv hreg hwf).symm (u, p)
              Coll q.1 q.2).card : ℝ) ≤
          ((Fintype.card (SubsetChoice r s) * 2 ^ s : ℕ) : ℝ) *
            ((T : ℝ) ^ 2 * ((s : ℝ) / (r : ℝ))) := by
        intro u
        have hsrc_u : ∀ p : SubsetChoice r s × (Fin s → Bool),
            let q := (smoothEdgeEquiv hreg hwf).symm (u, p)
            smoothSrc G q.1 (liftIdx hreg q.1 q.2) = u := fun p =>
          congrArg Prod.fst ((smoothEdgeEquiv hreg hwf).apply_symm_apply (u, p))
        have hsub_u : (Finset.univ.filter fun p : SubsetChoice r s × (Fin s → Bool) =>
              let q := (smoothEdgeEquiv hreg hwf).symm (u, p)
              Coll q.1 q.2).card ≤
            ∑ a ∈ S_u u, ∑ a' ∈ S_u u,
              if a ≠ a' then
                (Finset.univ.filter fun p : SubsetChoice r s × (Fin s → Bool) =>
                  let q := (smoothEdgeEquiv hreg hwf).symm (u, p)
                  smoothProj G q.1 (liftIdx hreg q.1 q.2) a =
                    smoothProj G q.1 (liftIdx hreg q.1 q.2) a').card
              else 0 := by
          have hsub' : (Finset.univ.filter fun p : SubsetChoice r s × (Fin s → Bool) =>
                let q := (smoothEdgeEquiv hreg hwf).symm (u, p)
                Coll q.1 q.2) ⊆
              (S_u u).biUnion fun a => (S_u u).biUnion fun a' =>
                if a ≠ a' then
                  Finset.univ.filter fun p : SubsetChoice r s × (Fin s → Bool) =>
                    let q := (smoothEdgeEquiv hreg hwf).symm (u, p)
                    smoothProj G q.1 (liftIdx hreg q.1 q.2) a =
                      smoothProj G q.1 (liftIdx hreg q.1 q.2) a'
                else ∅ := by
            intro p hp
            have hc := (Finset.mem_filter.1 hp).2
            dsimp only [Coll] at hc
            rw [hsrc_u p] at hc
            obtain ⟨a, a', ha, ha', hne, hEq⟩ := hc
            exact Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_biUnion.2 ⟨a', ha', by
              rw [ite_eq_left hne]
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hEq⟩⟩⟩
          refine (Finset.card_le_card hsub').trans (Finset.card_biUnion_le.trans ?_)
          refine Finset.sum_le_sum fun a _ => Finset.card_biUnion_le.trans ?_
          refine Finset.sum_le_sum fun a' _ => ?_
          split_ifs <;> simp
        have hden_pos : (0 : ℝ) < ((Fintype.card (SubsetChoice r s) * 2 ^ s : ℕ) : ℝ) := by
          have hch : 0 < Fintype.card (SubsetChoice r s) := by
            obtain ⟨S₀, _, hS₀⟩ := Finset.exists_subset_card_eq
              (by simpa using hsr : s ≤ (Finset.univ : Finset (Fin r)).card)
            exact Fintype.card_pos_iff.2 ⟨⟨S₀, hS₀⟩⟩
          positivity
        have hterm : ∀ a ∈ S_u u, ∀ a' ∈ S_u u,
            (if a ≠ a' then
              ((Finset.univ.filter fun p : SubsetChoice r s × (Fin s → Bool) =>
                let q := (smoothEdgeEquiv hreg hwf).symm (u, p)
                smoothProj G q.1 (liftIdx hreg q.1 q.2) a =
                  smoothProj G q.1 (liftIdx hreg q.1 q.2) a').card : ℝ) else 0) ≤
            ((Fintype.card (SubsetChoice r s) * 2 ^ s : ℕ) : ℝ) * ((s : ℝ) / (r : ℝ)) := by
          intro a _ a' _
          split_ifs with hne
          · exact ((div_le_iff₀ hden_pos).1
              (smooth_smoothness (by omega) hs hsr hreg hwf u hne)).trans_eq (mul_comm _ _)
          · positivity
        have hsum_le : ((Finset.univ.filter fun p : SubsetChoice r s × (Fin s → Bool) =>
              let q := (smoothEdgeEquiv hreg hwf).symm (u, p)
              Coll q.1 q.2).card : ℝ) ≤
            ((S_u u).card : ℝ) ^ 2 *
              (((Fintype.card (SubsetChoice r s) * 2 ^ s : ℕ) : ℝ) * ((s : ℝ) / (r : ℝ))) := by
          have hR1 : ((Finset.univ.filter fun p : SubsetChoice r s × (Fin s → Bool) =>
              let q := (smoothEdgeEquiv hreg hwf).symm (u, p)
              Coll q.1 q.2).card : ℝ) ≤
            ∑ a ∈ S_u u, ∑ a' ∈ S_u u,
              if a ≠ a' then
                ((Finset.univ.filter fun p : SubsetChoice r s × (Fin s → Bool) =>
                  let q := (smoothEdgeEquiv hreg hwf).symm (u, p)
                  smoothProj G q.1 (liftIdx hreg q.1 q.2) a =
                    smoothProj G q.1 (liftIdx hreg q.1 q.2) a').card : ℝ)
              else 0 := by
            have := (Nat.cast_le (α := ℝ)).2 hsub_u
            simpa [Nat.cast_sum, apply_ite] using this
          refine hR1.trans ?_
          have h2 := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun a' ha' =>
            hterm a ha a' ha'
          refine h2.trans_eq ?_
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
        refine hsum_le.trans ?_
        have hST : ((S_u u).card : ℝ) ≤ (T : ℝ) := by
          exact_mod_cast (hS_card u ▸ Nat.min_le_right (L u).card T)
        have hmul : ((S_u u).card : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := by nlinarith
        have hfac_nn : 0 ≤ ((Fintype.card (SubsetChoice r s) * 2 ^ s : ℕ) : ℝ) *
            ((s : ℝ) / (r : ℝ)) := by positivity
        calc ((S_u u).card : ℝ) ^ 2 *
              (((Fintype.card (SubsetChoice r s) * 2 ^ s : ℕ) : ℝ) * ((s : ℝ) / (r : ℝ)))
            ≤ (T : ℝ) ^ 2 *
              (((Fintype.card (SubsetChoice r s) * 2 ^ s : ℕ) : ℝ) * ((s : ℝ) / (r : ℝ))) :=
              mul_le_mul_of_nonneg_right hmul hfac_nn
          _ = ((Fintype.card (SubsetChoice r s) * 2 ^ s : ℕ) : ℝ) *
              ((T : ℝ) ^ 2 * ((s : ℝ) / (r : ℝ))) := by ring
      have hden_tot : (0 : ℝ) < ((Fintype.card (SmoothRight G r s) * D' ^ s : ℕ) : ℝ) := by
        positivity
      rw [div_le_iff₀ hden_tot, hbij, hcard_eq, Nat.cast_sum]
      calc (∑ u : SmoothLeft G r, ((Finset.univ.filter fun p : SubsetChoice r s × (Fin s → Bool) =>
              let q := (smoothEdgeEquiv hreg hwf).symm (u, p)
              Coll q.1 q.2).card : ℝ))
          ≤ ∑ _u : SmoothLeft G r,
              ((Fintype.card (SubsetChoice r s) * 2 ^ s : ℕ) : ℝ) *
                ((T : ℝ) ^ 2 * ((s : ℝ) / (r : ℝ))) :=
            Finset.sum_le_sum fun u _ => hper_u u
        _ = (T : ℝ) ^ 2 * ((s : ℝ) / (r : ℝ)) *
              ((Fintype.card (SmoothLeft G r) *
                (Fintype.card (SubsetChoice r s) * 2 ^ s) : ℕ) : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            push_cast; ring
    have hD_pos_R : (0 : ℝ) < (D' ^ s : ℝ) := by
      have : (2 : ℝ) ≤ (D' ^ s : ℝ) := by exact_mod_cast hDpos
      linarith
    have hmul_eq : ((∑ j : Fin m, ∑ v : SmoothRight G r s,
          (Finset.univ.filter fun e : InjTuple D' s m => Coll v (e.1 j)).card : ℕ) : ℝ) *
        (D' ^ s : ℝ) =
        (m : ℝ) * (Fintype.card (InjTuple D' s m) : ℝ) *
          ((Finset.univ.filter fun q : SmoothRight G r s × (Fin s → Fin D') =>
            Coll q.1 q.2).card : ℝ) := by
      rw [← hcoll_eq]
      have hnat : (∑ j : Fin m, ∑ v : SmoothRight G r s,
            (Finset.univ.filter fun e : InjTuple D' s m => Coll v (e.1 j)).card) * D' ^ s =
          m * Fintype.card (InjTuple D' s m) *
            ∑ v : SmoothRight G r s,
              (Finset.univ.filter fun ι : Fin s → Fin D' => Coll v ι).card := by
        rw [Finset.sum_mul]
        have hstep : ∀ j : Fin m,
            (∑ v : SmoothRight G r s,
              (Finset.univ.filter fun e : InjTuple D' s m => Coll v (e.1 j)).card) * D' ^ s =
            Fintype.card (InjTuple D' s m) *
              ∑ v : SmoothRight G r s,
                (Finset.univ.filter fun ι : Fin s → Fin D' => Coll v ι).card := by
          intro j
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => injTuple_marginal_one j (Coll v)
        simp_rw [hstep, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_assoc]
      exact_mod_cast hnat
    have hnum_le : ((Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
          Bad1 q.1 q.2).card : ℝ) ≤
        ((∑ j : Fin m, ∑ v : SmoothRight G r s,
          (Finset.univ.filter fun e : InjTuple D' s m => Coll v (e.1 j)).card : ℕ) : ℝ) := by
      exact_mod_cast hunion
    have hcalc : ((∑ j : Fin m, ∑ v : SmoothRight G r s,
          (Finset.univ.filter fun e : InjTuple D' s m => Coll v (e.1 j)).card : ℕ) : ℝ) /
        ((Fintype.card (SmoothRight G r s) * Fintype.card (InjTuple D' s m) : ℕ) : ℝ) =
        (m : ℝ) * (((Finset.univ.filter fun q : SmoothRight G r s × (Fin s → Fin D') =>
          Coll q.1 q.2).card : ℝ) / ((Fintype.card (SmoothRight G r s) * D' ^ s : ℕ) : ℝ)) := by
      have h1 : (D' ^ s : ℝ) ≠ 0 := hD_pos_R.ne'
      have h2 : (Fintype.card (SmoothRight G r s) : ℝ) ≠ 0 := by positivity
      have h3 : (Fintype.card (InjTuple D' s m) : ℝ) ≠ 0 := by positivity
      push_cast
      rw [div_eq_iff (by positivity)]
      have hrew : (m : ℝ) * (((Finset.univ.filter fun q : SmoothRight G r s × (Fin s → Fin D') =>
          Coll q.1 q.2).card : ℝ) / ((Fintype.card (SmoothRight G r s) : ℝ) * (D' ^ s : ℝ))) *
          ((Fintype.card (SmoothRight G r s) : ℝ) * (Fintype.card (InjTuple D' s m) : ℝ)) =
          ((m : ℝ) * (Fintype.card (InjTuple D' s m) : ℝ) *
            ((Finset.univ.filter fun q : SmoothRight G r s × (Fin s → Fin D') =>
              Coll q.1 q.2).card : ℝ)) / (D' ^ s : ℝ) := by field_simp
      rw [hrew, ← hmul_eq, mul_div_cancel_right₀ _ h1]
      push_cast; rfl
    calc ((Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
            Bad1 q.1 q.2).card : ℝ) /
          ((Fintype.card (SmoothRight G r s) * Fintype.card (InjTuple D' s m) : ℕ) : ℝ)
        ≤ ((∑ j : Fin m, ∑ v : SmoothRight G r s,
            (Finset.univ.filter fun e : InjTuple D' s m => Coll v (e.1 j)).card : ℕ) : ℝ) /
          ((Fintype.card (SmoothRight G r s) * Fintype.card (InjTuple D' s m) : ℕ) : ℝ) := by
          gcongr
      _ = (m : ℝ) * (((Finset.univ.filter fun q : SmoothRight G r s × (Fin s → Fin D') =>
            Coll q.1 q.2).card : ℝ) / ((Fintype.card (SmoothRight G r s) * D' ^ s : ℕ) : ℝ)) :=
          hcalc
      _ ≤ (m : ℝ) * ((T : ℝ) ^ 2 * ((s : ℝ) / (r : ℝ))) :=
          mul_le_mul_of_nonneg_left hsmooth_tot (by positivity)
      _ = (m : ℝ) * (T : ℝ) ^ 2 * ((s : ℝ) / (r : ℝ)) := by ring
  -- Bound `Pr[Bad2] ≤ 2 * m² * T² * η`
  have hBad2 : ((Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
        Bad2 q.1 q.2).card : ℝ) /
      ((Fintype.card (SmoothRight G r s) * Fintype.card (InjTuple D' s m) : ℕ) : ℝ) ≤
      2 * (m : ℝ) ^ 2 * (T : ℝ) ^ 2 *
        (1 - ε ^ 3 / 6000) ^ ((s : ℝ) / Real.logb 2 18) :=
    smooth_bad2_bound hE hloop hwf hreg hDpos hVI_pos hε ℓ
  rw [hsat_eq]
  have hsum_le : (∑ v : SmoothRight G r s, ∑ e : InjTuple D' s m, P v e) ≤
      ∑ v : SmoothRight G r s, ∑ e : InjTuple D' s m,
        ((Real.exp (-1) + 1 / ((m : ℝ) - 1)) +
        (1 + Real.exp 1 * (R : ℝ)) * Real.exp (-(R : ℝ)) +
        (if Bad1 v e then (1 : ℝ) else 0) + (if Bad2 v e then (1 : ℝ) else 0)) :=
    Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun e _ => hP_pt v e
  have hsum_split : (∑ v : SmoothRight G r s, ∑ e : InjTuple D' s m,
        ((Real.exp (-1) + 1 / ((m : ℝ) - 1)) +
        (1 + Real.exp 1 * (R : ℝ)) * Real.exp (-(R : ℝ)) +
        (if Bad1 v e then (1 : ℝ) else 0) + (if Bad2 v e then (1 : ℝ) else 0))) =
      ((Fintype.card (SmoothRight G r s) * Fintype.card (InjTuple D' s m) : ℕ) : ℝ) *
        ((Real.exp (-1) + 1 / ((m : ℝ) - 1)) +
        (1 + Real.exp 1 * (R : ℝ)) * Real.exp (-(R : ℝ))) +
      ((Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
        Bad1 q.1 q.2).card : ℝ) +
      ((Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
        Bad2 q.1 q.2).card : ℝ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hb1 : (∑ v : SmoothRight G r s, ∑ e : InjTuple D' s m, if Bad1 v e then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
          Bad1 q.1 q.2).card : ℝ) := by
      symm
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum,
        Fintype.sum_prod_type (f := fun q : SmoothRight G r s × InjTuple D' s m =>
          ((if Bad1 q.1 q.2 then 1 else 0 : ℕ) : ℝ))]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      split_ifs <;> simp
    have hb2 : (∑ v : SmoothRight G r s, ∑ e : InjTuple D' s m, if Bad2 v e then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
          Bad2 q.1 q.2).card : ℝ) := by
      symm
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum,
        Fintype.sum_prod_type (f := fun q : SmoothRight G r s × InjTuple D' s m =>
          ((if Bad2 q.1 q.2 then 1 else 0 : ℕ) : ℝ))]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      split_ifs <;> simp
    rw [hb1, hb2]
    push_cast
    ring
  calc (∑ v : SmoothRight G r s, ∑ e : InjTuple D' s m, P v e) /
        ((Fintype.card (SmoothRight G r s) * Fintype.card (InjTuple D' s m) : ℕ) : ℝ)
      ≤ (((Fintype.card (SmoothRight G r s) * Fintype.card (InjTuple D' s m) : ℕ) : ℝ) *
          ((Real.exp (-1) + 1 / ((m : ℝ) - 1)) +
          (1 + Real.exp 1 * (R : ℝ)) * Real.exp (-(R : ℝ))) +
        ((Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
          Bad1 q.1 q.2).card : ℝ) +
        ((Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
          Bad2 q.1 q.2).card : ℝ)) /
        ((Fintype.card (SmoothRight G r s) * Fintype.card (InjTuple D' s m) : ℕ) : ℝ) := by
        rw [← hsum_split]
        exact div_le_div_of_nonneg_right hsum_le hVI_pos.le
    _ = (Real.exp (-1) + 1 / ((m : ℝ) - 1)) +
        (1 + Real.exp 1 * (R : ℝ)) * Real.exp (-(R : ℝ)) +
        ((Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
          Bad1 q.1 q.2).card : ℝ) /
          ((Fintype.card (SmoothRight G r s) * Fintype.card (InjTuple D' s m) : ℕ) : ℝ) +
        ((Finset.univ.filter fun q : SmoothRight G r s × InjTuple D' s m =>
          Bad2 q.1 q.2).card : ℝ) /
          ((Fintype.card (SmoothRight G r s) * Fintype.card (InjTuple D' s m) : ℕ) : ℝ) := by
        rw [add_div, add_div, mul_div_cancel_left₀ _ hVI_pos.ne']
    _ ≤ _ := by linarith

/-- `2 ≤ incDeg`. -/
theorem two_le_incDeg : 2 ≤ incDeg := by
  rw [incDeg_def, regDeg_def]
  omega

/-- **Theorem (Guruswami–Trevisan 2005, Lemma 13; `main.tex:184-185`)**:
For every `δ > 0` with `e⁻¹ + δ < 1`, there exists `k ≥ 2` such that `GapOneInEKHS k (e⁻¹ + δ)`
is NP-hard. -/
theorem guruswami_trevisan_one_in_ekhs_npHard {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : Real.exp (-1) + δ < 1) :
    ∃ k : ℕ, 2 ≤ k ∧ PromiseProblem.NPHard encOneInEKHS (GapOneInEKHS k (Real.exp (-1) + δ)) := by
  let m : ℕ := Nat.ceil (4 / δ) + 2
  have hm2 : 2 ≤ m := by omega
  have hm_bound : 1 / ((m : ℝ) - 1) ≤ δ / 4 := by
    have h1 : 4 / δ ≤ (Nat.ceil (4 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (m : ℝ) - 1 = (Nat.ceil (4 / δ) : ℝ) + 1 := by simp [m]; ring
    rw [h2, div_le_iff₀ (by positivity)]
    have h3 : 4 / δ ≤ (Nat.ceil (4 / δ) : ℝ) + 1 := by linarith
    have h4 := (div_le_iff₀ hδ).1 h3
    linarith
  obtain ⟨R, hR1, hR_bound⟩ := exists_heavy_exp_le (by positivity : 0 < δ / 4)
  let T : ℕ := R * m
  have hTpos : 0 < T := by positivity
  let ε : ℝ := min (1 / 2) (regularCSPGap * (1 / (3 * 2 ^ 77)) / 4)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by have := regularCSPGap_pos; positivity)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_gap : ε ≤ regularCSPGap * (1 / (3 * 2 ^ 77)) / 4 := min_le_right _ _
  let base : ℝ := 1 - ε ^ 3 / 6000
  have hbase_pos : 0 < base := by
    have hpow : ε ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hε_pos.le hε_le_half 3
    have h8 : ε ^ 3 ≤ 1 / 8 := by norm_num at hpow; exact hpow
    dsimp [base]; linarith
  have hbase_lt1 : base < 1 := by
    have : 0 < ε ^ 3 := by positivity
    dsimp [base]; linarith
  have hlog_pos : 0 < Real.logb 2 18 := Real.logb_pos (by norm_num) (by norm_num)
  let q : ℝ := base ^ ((1 : ℝ) / Real.logb 2 18)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hbase_pos _
  have hq_lt1 : q < 1 := Real.rpow_lt_one hbase_pos.le hbase_lt1 (by positivity)
  have htarget_pos : 0 < (δ / 4) / (2 * (m : ℝ) ^ 2 * (T : ℝ) ^ 2) := by positivity
  obtain ⟨s₀, hs₀⟩ := exists_pow_lt_of_lt_one htarget_pos hq_lt1
  let s : ℕ := max s₀ m
  have hsm : m ≤ s := le_max_right _ _
  have hs1 : 1 ≤ s := by omega
  have hs_bound : 2 * (m : ℝ) ^ 2 * (T : ℝ) ^ 2 *
      base ^ ((s : ℝ) / Real.logb 2 18) ≤ δ / 4 := by
    have hpow_le : q ^ s ≤ q ^ s₀ := pow_le_pow_of_le_one hq_pos.le hq_lt1.le (le_max_left _ _)
    have hq_pow : q ^ s = base ^ ((s : ℝ) / Real.logb 2 18) := by
      dsimp [q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
      congr 1; ring
    rw [← hq_pow]
    have hle : q ^ s ≤ (δ / 4) / (2 * (m : ℝ) ^ 2 * (T : ℝ) ^ 2) := hpow_le.trans hs₀.le
    have h2 : 2 * (m : ℝ) ^ 2 * (T : ℝ) ^ 2 * q ^ s ≤
        2 * (m : ℝ) ^ 2 * (T : ℝ) ^ 2 * ((δ / 4) / (2 * (m : ℝ) ^ 2 * (T : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    refine h2.trans_eq ?_
    have hne : 2 * (m : ℝ) ^ 2 * (T : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp
  let r : ℕ := max s (Nat.ceil (4 * (m : ℝ) * (T : ℝ) ^ 2 * (s : ℝ) / δ) + 1)
  have hsr : s ≤ r := le_max_left _ _
  have hr_bound : (m : ℝ) * (T : ℝ) ^ 2 * ((s : ℝ) / (r : ℝ)) ≤ δ / 4 := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by
      have : 1 ≤ r := le_trans hs1 hsr
      positivity
    have hceil : 4 * (m : ℝ) * (T : ℝ) ^ 2 * (s : ℝ) / δ ≤ (r : ℝ) := by
      have h1 : 4 * (m : ℝ) * (T : ℝ) ^ 2 * (s : ℝ) / δ ≤
          (Nat.ceil (4 * (m : ℝ) * (T : ℝ) ^ 2 * (s : ℝ) / δ) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (4 * (m : ℝ) * (T : ℝ) ^ 2 * (s : ℝ) / δ) : ℝ) + 1 ≤ (r : ℝ) := by
        have hnat : Nat.ceil (4 * (m : ℝ) * (T : ℝ) ^ 2 * (s : ℝ) / δ) + 1 ≤ r := le_max_right s _
        exact_mod_cast hnat
      linarith
    have h1 := (div_le_iff₀ hδ).1 hceil
    have h2 : (m : ℝ) * (T : ℝ) ^ 2 * (s : ℝ) ≤ (δ / 4) * (r : ℝ) := by linarith
    have h3 : (m : ℝ) * (T : ℝ) ^ 2 * ((s : ℝ) / (r : ℝ)) =
        ((m : ℝ) * (T : ℝ) ^ 2 * (s : ℝ)) / (r : ℝ) := by ring
    rw [h3, div_le_iff₀ hr_pos]
    exact h2
  have hmD : m ≤ incDeg ^ s := by
    have h2m : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
    have h2s : 2 ^ m ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hsm
    have hDs : 2 ^ s ≤ incDeg ^ s := Nat.pow_le_pow_left two_le_incDeg s
    omega
  refine ⟨6 ^ r, ?_, ?_⟩
  · have h1 : 1 ≤ r := le_trans hs1 hsr
    have : 6 ^ 1 ≤ 6 ^ r := Nat.pow_le_pow_right (by norm_num) h1
    omega
  · let f : CNF ℕ → OneInEKHS := fun φ =>
      smoothToOneInEKHS r s m (regularCSP (padToExactThreeSAT φ))
    have hf_poly : ComputableInPolyTime f encCNF encOneInEKHS := by
      dsimp only [f]
      exact (isPolyTime_smoothToOneInEKHS r s m).comp
        (isPolyTime_regularCSP.comp isPolyTime_padToExactThreeSAT)
    have hred : PromiseProblem.PolyTimeReducible encCNF encOneInEKHS
        (GapThreeSAT (1 - 1 / (3 * 2 ^ 77))) (GapOneInEKHS (6 ^ r) (Real.exp (-1) + δ)) := by
      refine ⟨f, hf_poly, fun φ hφ => ?_, fun φ hφ => ?_⟩
      · rw [yes_GapThreeSAT] at hφ
        have hpad3 : ∀ c ∈ padToExactThreeSAT φ, c.length = 3 :=
          fun c hc => length_mem_padToExactThreeSAT φ hc
        have hpad_sat : (padToExactThreeSAT φ).Satisfiable :=
          satisfiable_padToExactThreeSAT hφ.1 hφ.2
        have hreg_sat := satisfiable_regularCSP hpad3 hpad_sat
        exact mem_yes_GapOneInEKHS_of_satisfiable
          (isExactKHS_smoothToOneInEKHS (isLoopless_regularCSP _))
          (satisfiable_smoothToOneInEKHS (isLoopless_regularCSP _)
            (fun _ hv => length_incEdges_regularCSP _ hv) hreg_sat)
      · obtain ⟨h3, hunsat⟩ := (mem_no_GapThreeSAT
          (by norm_num : (1 - 1 / (3 * 2 ^ 77) : ℝ) < 1)).1 hφ
        have hpad3 : ∀ c ∈ padToExactThreeSAT φ, c.length = 3 :=
          fun c hc => length_mem_padToExactThreeSAT φ hc
        have hpad_unsat : 1 / (3 * 2 ^ 77) / 2 ≤ (padToExactThreeSAT φ).unsatVal := by
          have := half_unsatVal_le_padToExactThreeSAT h3
          linarith
        have hpad_ne : padToExactThreeSAT φ ≠ [] := by
          intro hemp
          have hzero : CNF.unsatVal ([] : CNF ℕ) = 0 :=
            (CNF.unsatVal_eq_zero_iff ([] : CNF ℕ)).2 ⟨fun _ => false, by simp [CNF.eval]⟩
          rw [hemp, hzero] at hpad_unsat
          norm_num at hpad_unsat
        set G := regularCSP (padToExactThreeSAT φ)
        have hreg_unsat : regularCSPGap * (1 / (3 * 2 ^ 77) / 2) ≤
            (G.toGraph colorEval).unsatVal :=
          (mul_le_mul_of_nonneg_left hpad_unsat regularCSPGap_pos.le).trans
            (unsatVal_regularCSP_ge hpad3)
        have hinc_unsat : ε ≤
            ((twoToOneIncidence G).toGraph projectionEval).unsatVal := by
          have h1 := half_unsatVal_le_twoToOneIncidence G
          have h2 : regularCSPGap * (1 / (3 * 2 ^ 77)) / 4 =
              (regularCSPGap * (1 / (3 * 2 ^ 77) / 2)) / 2 := by ring
          linarith
        refine mem_no_GapOneInEKHS_of_forall hδ1
          (isExactKHS_smoothToOneInEKHS (isLoopless_regularCSP _))
          (smoothToOneInEKHS_ne_nil (by omega) hsr
            (vertices_regularCSP_pos _) (edges_regularCSP_ne_nil _)
            (fun _ hv => length_incEdges_regularCSP _ hv) hmD)
          fun α => ?_
        have hbound := satFrac_smoothToOneInEKHS_le hm2 hR1 hs1 hsr
          (edges_regularCSP_ne_nil _) (isLoopless_regularCSP _)
          (wellFormed_regularCSP _) (fun _ hv => length_incEdges_regularCSP _ hv)
          hmD hinc_unsat α
        linarith
    exact fun _ enc A hA => (GapThreeSAT_npHard enc A hA).trans hred

/-- **Corollary (`main.tex:187`)**: There exists `k ≥ 2` such that `GapOneInEKHS k (1 / 2)` is
NP-hard. -/
theorem exists_one_in_ekhs_half_npHard :
    ∃ k : ℕ, 2 ≤ k ∧ PromiseProblem.NPHard encOneInEKHS (GapOneInEKHS k (1 / 2)) := by
  have hexp : Real.exp (-1) < 1 / 2 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  obtain ⟨k, hk, hnp⟩ := guruswami_trevisan_one_in_ekhs_npHard
    (δ := 1 / 2 - Real.exp (-1)) (by linarith) (by linarith)
  refine ⟨k, hk, ?_⟩
  simpa [add_sub_cancel] using hnp

end Papers.arxiv_2304_02781

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bene Watts, Natalie Parham,
   "Unconditional Quantum Advantage for Sampling with Shallow Circuits", arXiv:2301.00995,
   https://arxiv.org/abs/2301.00995, DOI: https://doi.org/10.22331/q-2026-08-12-2188. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00995.UnlimitedInput
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix B (Part 2): High-variance lower bound and Theorem B.1

This module finishes Appendix B (`apx:unlimited-input`) of `arXiv:2301.00995`, proving the
high-variance packing + Chernoff + `lem_MMP_of_sum` lower bound `tvd_ge_of_high_var_explicit`,
Theorem B.1 (`thm_mm_lb_bounded_fanout`), and its `majmod_p ⊕ parity` counterpart
`thm_mm_parity_lb_bounded_fanout`.
-/

namespace Papers.arxiv_2301_00995

public section

open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)

/-- Explicit high-variance TVD lower bound for any `d`-bilocal function `f` against
`targetDist h` where `h z = xor (mmMod p (hammingWeight z)) (if useParity then parity z else false)`
(works simultaneously for `majmod p` when `useParity = false` and `majmodParity p` when
`useParity = true`). -/
theorem tvd_ge_of_high_var_explicit {ℓ n d p : ℕ}
    (f : (Fin ℓ → Bool) → Fin (n + 1) → Bool)
    (useParity : Bool)
    (hf : IsBilocallyBounded d f) (hd : 1 ≤ d)
    (hp : Nat.Prime p) (hodd : p % 2 = 1) (hdp : d < p)
    {s : ℕ} (_hs_pos : 4 ≤ s)
    (hvar : ((s : ℝ) * (d : ℝ) ^ 4 + (d : ℝ)) * (d : ℝ) ^ 2 / 4 <
      boolVar (fun u => (hammingWeight (Fin.init (f u)) : ℝ)))
    (hmu_ge : 4 ≤ (s : ℝ) * ((2 : ℝ) ^ (d ^ 2))⁻¹) :
    let μ : ℝ := (s : ℝ) * ((2 : ℝ) ^ (d ^ 2))⁻¹
    (1 - Real.exp (-μ / 8)) *
      ((1 / 2 : ℝ) - (1 + 2 * (d : ℝ)) / (p : ℝ) -
        Real.sqrt p * Real.exp (-(((Nat.ceil (μ / 2) / 2 - 1 : ℕ) : ℝ)) / (p : ℝ) ^ 2)) ≤
      tvd ((uniformOfFintype (Fin ℓ → Bool)).map f)
        (targetDist (fun x => xor (mmMod p (hammingWeight x))
          (if useParity then parity x else false))) := by
  classical
  let H : (Fin ℓ → Bool) → ℕ := fun u => hammingWeight (Fin.init (f u))
  let hTarget : (Fin n → Bool) → Bool := fun x =>
    xor (mmMod p (hammingWeight x)) (if useParity then parity x else false)
  -- Step 1: Lower bound |A| via Efron-Stein
  let A : Finset (Fin ℓ) := Finset.univ.filter fun i =>
    i ∉ depInputs f (Fin.last n) ∧ 0 < influence H i
  have hA_card : s * d ^ 4 < A.card := by
    have hes := efron_stein_bool (fun u => (H u : ℝ))
    have hterm_le : ∀ i : Fin ℓ,
        ((2 : ℝ) ^ ℓ)⁻¹ * ∑ u : Fin ℓ → Bool,
          ((H u : ℝ) - (H (Function.update u i (!u i)) : ℝ)) ^ 2 ≤
          (d : ℝ) ^ 2 * influence H i := by
      intro i
      simp only [influence_eq]
      rw [← mul_assoc, mul_comm ((d : ℝ) ^ 2), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hcard_eq : (d : ℝ) ^ 2 *
          ((Finset.univ.filter fun u : Fin ℓ → Bool =>
            H u ≠ H (Function.update u i (!u i))).card : ℝ) =
          ∑ u : Fin ℓ → Bool,
            if H u ≠ H (Function.update u i (!u i)) then (d : ℝ) ^ 2 else 0 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_comm]
      suffices hle : ∑ u : Fin ℓ → Bool,
            ((H u : ℝ) - (H (Function.update u i (!u i)) : ℝ)) ^ 2 ≤
          ∑ u : Fin ℓ → Bool,
            if H u ≠ H (Function.update u i (!u i)) then (d : ℝ) ^ 2 else 0 by
        exact hle.trans_eq (by convert hcard_eq.symm)
      refine Finset.sum_le_sum fun u _ => ?_
      split_ifs with hne
      · -- |H u - H (update u i (!u i))| ≤ |(depOutputsX f i)| ≤ d
        have habs : |(H u : ℝ) - (H (Function.update u i (!u i)) : ℝ)| ≤ (d : ℝ) := by
          have hdiff : (H u : ℝ) - (H (Function.update u i (!u i)) : ℝ) =
              ∑ j ∈ depOutputsX f i,
                (((f u j.castSucc).toNat : ℝ) -
                  ((f (Function.update u i (!u i)) j.castSucc).toNat : ℝ)) := by
            simp only [H, hammingWeight_eq, Fin.init, Nat.cast_sum, ← Finset.sum_sub_distrib]
            rw [← Finset.sum_add_sum_compl (depOutputsX f i)]
            have hz : ∑ j ∈ (depOutputsX f i)ᶜ,
                (((f u j.castSucc).toNat : ℝ) -
                  ((f (Function.update u i (!u i)) j.castSucc).toNat : ℝ)) = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              have hnot : i ∉ depInputs f j.castSucc := fun hm =>
                Finset.mem_compl.mp hj ((mem_depOutputsX_iff f i j).mpr hm)
              have heq : f u j.castSucc = f (Function.update u i (!u i)) j.castSucc :=
                eq_of_agree_depInputs f j.castSucc fun k hk => by
                  have hne_ki : k ≠ i := fun h => hnot (h ▸ hk)
                  exact (Function.update_of_ne hne_ki (!u i) u).symm
              simp [heq]
            rw [hz, add_zero]
          rw [hdiff]
          calc |∑ j ∈ depOutputsX f i, (((f u j.castSucc).toNat : ℝ) -
                  ((f (Function.update u i (!u i)) j.castSucc).toNat : ℝ))|
              ≤ ∑ j ∈ depOutputsX f i, |(((f u j.castSucc).toNat : ℝ) -
                  ((f (Function.update u i (!u i)) j.castSucc).toNat : ℝ))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ depOutputsX f i, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
                cases f u j.castSucc <;> cases f (Function.update u i (!u i)) j.castSucc <;>
                  norm_num
            _ = ((depOutputsX f i).card : ℝ) := by simp
            _ ≤ (d : ℝ) := by
                have hc : (depOutputsX f i).card ≤ d :=
                  (Finset.card_le_card_of_injOn Fin.castSucc
                    (fun j hj => (mem_depOutputs_iff f _ _).mpr ((mem_depOutputsX_iff f _ j).mp hj))
                    (fun _ _ _ _ h => Fin.castSucc_inj.mp h)).trans (hf.2 i)
                exact_mod_cast hc
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        simpa [sq_abs] using hsq
      · have heq : H u = H (Function.update u i (!u i)) := not_ne_iff.mp hne
        simp [heq]
    have hsum_inf : ∑ i : Fin ℓ, influence H i ≤ (A.card : ℝ) + (d : ℝ) := by
      have hsplit : ∑ i : Fin ℓ, influence H i =
          ∑ i ∈ depInputs f (Fin.last n), influence H i +
          ∑ i ∈ (depInputs f (Fin.last n))ᶜ, influence H i :=
        (Finset.sum_add_sum_compl _ _).symm
      rw [hsplit]
      have h1 : ∑ i ∈ depInputs f (Fin.last n), influence H i ≤ (d : ℝ) := by
        calc ∑ i ∈ depInputs f (Fin.last n), influence H i
            ≤ ∑ _i ∈ depInputs f (Fin.last n), (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => influence_le_one H i
          _ = ((depInputs f (Fin.last n)).card : ℝ) := by simp
          _ ≤ (d : ℝ) := by exact_mod_cast hf.1 (Fin.last n)
      have h2 : ∑ i ∈ (depInputs f (Fin.last n))ᶜ, influence H i ≤ (A.card : ℝ) := by
        calc ∑ i ∈ (depInputs f (Fin.last n))ᶜ, influence H i
            = ∑ i ∈ A, influence H i := by
              refine (Finset.sum_subset
                (fun i hi => Finset.mem_compl.mpr (Finset.mem_filter.mp hi).2.1)
                fun i hi hni => ?_).symm
              have hnotpos : ¬ (0 < influence H i) := fun hp =>
                hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mp hi, hp⟩)
              linarith [influence_nonneg H i]
          _ ≤ ∑ _i ∈ A, (1 : ℝ) := Finset.sum_le_sum fun i _ => influence_le_one H i
          _ = (A.card : ℝ) := by simp
      linarith
    have hvar_le : boolVar (fun u => (H u : ℝ)) ≤ ((A.card : ℝ) + (d : ℝ)) * (d : ℝ) ^ 2 / 4 := by
      calc boolVar (fun u => (H u : ℝ))
          ≤ (1 / 4 : ℝ) * ∑ i : Fin ℓ, ((d : ℝ) ^ 2 * influence H i) :=
            hes.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm_le i)
              (by norm_num))
        _ = (d : ℝ) ^ 2 / 4 * ∑ i : Fin ℓ, influence H i := by rw [← Finset.mul_sum]; ring
        _ ≤ (d : ℝ) ^ 2 / 4 * ((A.card : ℝ) + (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_inf (by positivity)
        _ = ((A.card : ℝ) + (d : ℝ)) * (d : ℝ) ^ 2 / 4 := by ring
    have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 / 4 := by positivity
    have hltR : (s : ℝ) * (d : ℝ) ^ 4 < (A.card : ℝ) := by
      have : ((s : ℝ) * (d : ℝ) ^ 4 + (d : ℝ)) * ((d : ℝ) ^ 2 / 4) <
          ((A.card : ℝ) + (d : ℝ)) * ((d : ℝ) ^ 2 / 4) := by linarith
      linarith [lt_of_mul_lt_mul_right this hd2_pos.le]
    exact_mod_cast (show ((s * d ^ 4 : ℕ) : ℝ) < (A.card : ℝ) by push_cast; exact hltR)
  -- Step 2: Greedy packing gives W ⊆ A with |W| ≥ s and pairwise disjoint inputNbhd2
  obtain ⟨W₀, hW₀A, hW₀disj, hW₀card⟩ := greedy_pack_inputNbhd2 f hf hd A
  have hs_le_W₀ : s ≤ W₀.card := by
    have h1 : s * d ^ 4 < d ^ 4 * W₀.card := lt_of_lt_of_le hA_card hW₀card
    have hd4_pos : 0 < d ^ 4 := by positivity
    have h2 : d ^ 4 * s < d ^ 4 * W₀.card := by linarith
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left h2)
  -- Trim W₀ to a subset W of exact size s
  obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq hs_le_W₀
  have hWA : W ⊆ A := hWsub.trans hW₀A
  have hWdisj : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → Disjoint (inputNbhd2 f i) (inputNbhd2 f j) :=
    fun i hi j hj hij => hW₀disj i (hWsub hi) j (hWsub hj) hij
  -- Outputs of distinct i ≠ j ∈ W are disjoint too
  have hWout_disj : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → Disjoint (depOutputsX f i) (depOutputsX f j) := by
    intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro o hoi hoj
    have hi_in_j : i ∈ inputNbhd2 f j :=
      Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨o, hoj, (mem_depOutputsX_iff f i o).mp hoi⟩)
    exact Finset.disjoint_left.mp (hWdisj i hi j hj hij) (mem_inputNbhd2_self f i) hi_in_j
  -- Enumerate W via eW : Fin s ≃ {i // i ∈ W}
  let eW : Fin s ≃ {i : Fin ℓ // i ∈ W} := (Fintype.equivFinOfCardEq (by simp [hWcard])).symm
  -- Split input coordinates into x (in W) and y (outside W)
  let splitW := Equiv.piEquivPiSubtypeProd (fun k : Fin ℓ => k ∈ W) (fun _ => Bool)
  let eqInput : (Fin ℓ → Bool) ≃ (Fin s → Bool) × ({k : Fin ℓ // k ∉ W} → Bool) :=
    splitW.trans (Equiv.prodCongr (Equiv.arrowCongr eW (Equiv.refl Bool)).symm (Equiv.refl _))
  -- For each r : Fin s, its local y-neighborhood YNbhd r = inputNbhd2 f (eW r) \ {eW r} ⊆ Wᶜ
  let YNbhd (r : Fin s) : Finset {k : Fin ℓ // k ∉ W} :=
    Finset.univ.filter fun k => k.1 ∈ inputNbhd2 f (eW r).1
  have hYNbhd_disj : Pairwise fun r₁ r₂ : Fin s => Disjoint (YNbhd r₁) (YNbhd r₂) := by
    intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := (Finset.mem_filter.mp hk1).2
    have h2 := (Finset.mem_filter.mp hk2).2
    have hne' : (eW r₁).1 ≠ (eW r₂).1 := fun h => hne (eW.injective (Subtype.ext h))
    exact Finset.disjoint_left.mp (hWdisj _ (eW r₁).2 _ (eW r₂).2 hne') h1 h2
  -- For each r : Fin s and y, the block weight of depOutputsX f (eW r) depends ONLY on x r and
  -- y|_{YNbhd r}
  let blkWt (r : Fin s) (b : Bool) (y : {k : Fin ℓ // k ∉ W} → Bool) : ℕ :=
    ∑ j ∈ depOutputsX f (eW r).1, (f (eqInput.symm (fun _ => b, y)) j.castSucc).toNat
  have heval_blk : ∀ (r : Fin s) (x : Fin s → Bool) (y : {k : Fin ℓ // k ∉ W} → Bool)
      (j : Fin n), j ∈ depOutputsX f (eW r).1 →
      f (eqInput.symm (x, y)) j.castSucc = f (eqInput.symm (fun _ => x r, y)) j.castSucc := by
    intro r x y j hj
    refine eq_of_agree_depInputs f j.castSucc fun k hk => ?_
    by_cases hkW : k ∈ W
    · have hk_eq : k = (eW r).1 := by
        by_contra hne
        have hk_in_r : k ∈ inputNbhd2 f (eW r).1 :=
          Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, hj, hk⟩)
        exact Finset.disjoint_left.mp (hWdisj k hkW (eW r).1 (eW r).2 hne)
          (mem_inputNbhd2_self f k) hk_in_r
      subst hk_eq
      simp [eqInput, splitW, Equiv.piEquivPiSubtypeProd, (eW r).2]
    · simp [eqInput, splitW, Equiv.piEquivPiSubtypeProd, hkW]
  have hblk_dep_YNbhd : ∀ (r : Fin s) (b : Bool) (y₁ y₂ : {k : Fin ℓ // k ∉ W} → Bool),
      (∀ k ∈ YNbhd r, y₁ k = y₂ k) → blkWt r b y₁ = blkWt r b y₂ := by
    intro r b y₁ y₂ hagree
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 1
    refine eq_of_agree_depInputs f j.castSucc fun k hk => ?_
    by_cases hkW : k ∈ W
    · simp [eqInput, splitW, Equiv.piEquivPiSubtypeProd, hkW]
    · have hkY : (⟨k, hkW⟩ : {k : Fin ℓ // k ∉ W}) ∈ YNbhd r :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, hj, hk⟩)⟩
      simp [eqInput, splitW, Equiv.piEquivPiSubtypeProd, hkW, hagree _ hkY]
  have heval_outside : ∀ (x₁ x₂ : Fin s → Bool) (y : {k : Fin ℓ // k ∉ W} → Bool)
      (j : Fin n), (∀ r : Fin s, j ∉ depOutputsX f (eW r).1) →
      f (eqInput.symm (x₁, y)) j.castSucc = f (eqInput.symm (x₂, y)) j.castSucc := by
    intro x₁ x₂ y j hj
    refine eq_of_agree_depInputs f j.castSucc fun k hk => ?_
    by_cases hkW : k ∈ W
    · exfalso
      let r := eW.symm ⟨k, hkW⟩
      have hkr : (eW r).1 = k := congrArg Subtype.val (eW.apply_symm_apply ⟨k, hkW⟩)
      exact hj r (by rw [hkr, mem_depOutputsX_iff]; exact hk)
    · simp [eqInput, splitW, Equiv.piEquivPiSubtypeProd, hkW]
  have heval_last : ∀ (x₁ x₂ : Fin s → Bool) (y : {k : Fin ℓ // k ∉ W} → Bool),
      f (eqInput.symm (x₁, y)) (Fin.last n) = f (eqInput.symm (x₂, y)) (Fin.last n) := by
    intro x₁ x₂ y
    refine eq_of_agree_depInputs f (Fin.last n) fun k hk => ?_
    by_cases hkW : k ∈ W
    · exfalso; exact (Finset.mem_filter.mp (hWA hkW)).2.1 hk
    · simp [eqInput, splitW, Equiv.piEquivPiSubtypeProd, hkW]
  -- Active indicator: score r y = 1 iff blkWt r false y ≠ blkWt r true y
  let isActive (r : Fin s) (y : {k : Fin ℓ // k ∉ W} → Bool) : Prop :=
    blkWt r false y ≠ blkWt r true y
  -- Crucial: Pr_y[isActive r y] = influence H (eW r).1 ≥ 2^(-(d^2))
  have hactive_prob : ∀ r : Fin s,
      ((2 : ℝ) ^ (d ^ 2))⁻¹ ≤
        ((uniformOfFintype ({k : Fin ℓ // k ∉ W} → Bool)).toOuterMeasure
          {y | isActive r y}).toReal := by
    intro r
    have hinf_ge : ((2 : ℝ) ^ (d ^ 2))⁻¹ ≤ influence H (eW r).1 :=
      influence_hw_ge_of_pos f hf hd (eW r).1 (Finset.mem_filter.mp (hWA (eW r).2)).2.2
    refine hinf_ge.trans_eq ?_
    -- Show influence H (eW r).1 = Pr_y[isActive r y]
    simp only [influence_eq]
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hcard_W : Fintype.card ({k : Fin ℓ // k ∉ W} → Bool) = 2 ^ (ℓ - s) := by
      have hc : Fintype.card {k : Fin ℓ // k ∉ W} = ℓ - s := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hWcard]
      simp [Fintype.card_bool, hc]
    have hs_le_ℓ : s ≤ ℓ := hWcard ▸ (Finset.card_le_univ W).trans_eq (Fintype.card_fin ℓ)
    have hiff_xy : ∀ (x : Fin s → Bool) (y : {k : Fin ℓ // k ∉ W} → Bool),
        H (eqInput.symm (x, y)) ≠
          H (Function.update (eqInput.symm (x, y)) (eW r).1 (!(eqInput.symm (x, y) (eW r).1))) ↔
        isActive r y := by
      intro x y
      let u := eqInput.symm (x, y)
      let u' := Function.update u (eW r).1 (!u (eW r).1)
      have hu'_eq : u' = eqInput.symm (Function.update x r (!x r), y) := by
        funext k
        by_cases hk : k = (eW r).1
        · subst hk
          have h1 : eqInput.symm (x, y) (eW r).1 = x r := by
            simp [eqInput, splitW, Equiv.piEquivPiSubtypeProd, (eW r).2]
          have h2 : eqInput.symm (Function.update x r (!x r), y) (eW r).1 = !x r := by
            simp [eqInput, splitW, Equiv.piEquivPiSubtypeProd, (eW r).2]
          simp [u', u, h1, h2]
        · rw [show u' k = u k from Function.update_of_ne hk _ _]
          by_cases hkW : k ∈ W
          · have hrne : eW.symm ⟨k, hkW⟩ ≠ r := fun h => hk (by
              have := congrArg (fun a => (eW a).1) h; simpa using this)
            simp [u, eqInput, splitW, Equiv.piEquivPiSubtypeProd, hkW, Function.update_of_ne hrne]
          · simp [u, eqInput, splitW, Equiv.piEquivPiSubtypeProd, hkW]
      have hHdiff : (H u : ℤ) - (H u' : ℤ) =
          (blkWt r (x r) y : ℤ) - (blkWt r (!x r) y : ℤ) := by
        rw [hu'_eq]
        simp only [H, hammingWeight_eq, Fin.init, Nat.cast_sum, ← Finset.sum_sub_distrib, blkWt]
        rw [← Finset.sum_add_sum_compl (depOutputsX f (eW r).1)]
        have hzero : ∑ j ∈ (depOutputsX f (eW r).1)ᶜ,
            (((f (eqInput.symm (x, y)) j.castSucc).toNat : ℤ) -
             ((f (eqInput.symm (Function.update x r (!x r), y)) j.castSucc).toNat : ℤ)) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hnot : (eW r).1 ∉ depInputs f j.castSucc := fun hm =>
            Finset.mem_compl.mp hj ((mem_depOutputsX_iff f _ j).mpr hm)
          have heq : f (eqInput.symm (x, y)) j.castSucc =
              f (eqInput.symm (Function.update x r (!x r), y)) j.castSucc := by
            rw [← hu'_eq]
            exact eq_of_agree_depInputs f j.castSucc fun k hk => by
              have hne : k ≠ (eW r).1 := fun h => hnot (h ▸ hk)
              exact (Function.update_of_ne hne (!u (eW r).1) u).symm
          simp [heq]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [heval_blk r x y j hj, heval_blk r (Function.update x r (!x r)) y j hj]
        simp
      have hne_iff : (H u ≠ H u') ↔ (H u : ℤ) - (H u' : ℤ) ≠ 0 := by omega
      change H u ≠ H u' ↔ isActive r y
      rw [hne_iff, hHdiff]
      simp only [isActive]
      cases hxr : x r <;> simp only [Bool.not_false, Bool.not_true] <;> omega
    have hcnt : (Finset.univ.filter fun u : Fin ℓ → Bool =>
          H u ≠ H (Function.update u (eW r).1 (!u (eW r).1))).card =
        2 ^ s * (Finset.univ.filter fun y : {k : Fin ℓ // k ∉ W} → Bool => isActive r y).card := by
      have h1 : (Finset.univ.filter fun u : Fin ℓ → Bool =>
            H u ≠ H (Function.update u (eW r).1 (!u (eW r).1))).card =
          ((Finset.univ : Finset (Fin s → Bool)) ×ˢ
            (Finset.univ.filter fun y : {k : Fin ℓ // k ∉ W} → Bool => isActive r y)).card := by
        refine Finset.card_bij (fun u _ => eqInput u) ?_ (fun _ _ _ _ h => eqInput.injective h) ?_
        · intro u hu
          simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
          have hne := (Finset.mem_filter.mp hu).2
          rw [← eqInput.symm_apply_apply u] at hne
          exact (hiff_xy (eqInput u).1 (eqInput u).2).mp hne
        · intro p hp
          refine ⟨eqInput.symm p, ?_, eqInput.apply_symm_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hiff_xy p.1 p.2).mpr (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
      rw [h1, Finset.card_product, Finset.card_univ]
      simp [Fintype.card_bool]
    have hcard_norm : ((2 : ℝ) ^ ℓ)⁻¹ * ((Finset.univ.filter fun u : Fin ℓ → Bool =>
          H u ≠ H (Function.update u (eW r).1 (!u (eW r).1))).card : ℝ) =
        ((2 : ℝ) ^ ℓ)⁻¹ * ((2 : ℝ) ^ s *
          ((Finset.univ.filter fun y : {k : Fin ℓ // k ∉ W} → Bool => isActive r y).card : ℝ)) := by
      congr 1; exact_mod_cast hcnt
    have hsum_y : (∑ y : {k : Fin ℓ // k ∉ W} → Bool,
          @ite ℝ (y ∈ {y | isActive r y}) (Classical.propDecidable _)
            (uniformOfFintype ({k : Fin ℓ // k ∉ W} → Bool) y).toReal 0) =
        ((2 : ℝ) ^ (ℓ - s))⁻¹ *
          ((Finset.univ.filter fun y : {k : Fin ℓ // k ∉ W} → Bool => isActive r y).card : ℝ) := by
      have hfilt : (Finset.univ.filter fun y : {k : Fin ℓ // k ∉ W} → Bool => isActive r y).card =
          ∑ y : {k : Fin ℓ // k ∉ W} → Bool,
            @ite ℕ (y ∈ {y | isActive r y}) (Classical.propDecidable _) 1 0 := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun y _ => by
          by_cases hy : isActive r y <;> simp [Set.mem_ofPred_eq, hy]
      rw [hfilt, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [uniformOfFintype_apply, hcard_W, ENNReal.toReal_inv, Nat.cast_pow, Nat.cast_ofNat,
        ENNReal.toReal_pow, ENNReal.toReal_ofNat]
      by_cases hy : y ∈ {y : {k : Fin ℓ // k ∉ W} → Bool | isActive r y} <;> simp [hy]
    have hmid : ((2 : ℝ) ^ ℓ)⁻¹ * ((2 : ℝ) ^ s *
          ((Finset.univ.filter fun y : {k : Fin ℓ // k ∉ W} → Bool => isActive r y).card : ℝ)) =
        ((2 : ℝ) ^ (ℓ - s))⁻¹ *
          ((Finset.univ.filter fun y : {k : Fin ℓ // k ∉ W} → Bool => isActive r y).card : ℝ) := by
      rw [← mul_assoc]
      congr 1
      have hpow : (2 : ℝ) ^ ℓ = (2 : ℝ) ^ s * (2 : ℝ) ^ (ℓ - s) := by
        rw [← pow_add, Nat.add_sub_of_le hs_le_ℓ]
      rw [hpow, mul_inv]
      field_simp [show (2 : ℝ) ^ s ≠ 0 by positivity, show (2 : ℝ) ^ (ℓ - s) ≠ 0 by positivity]
    have hfull := (hcard_norm.trans hmid).trans hsum_y.symm
    convert hfull
  -- Step 3: Chernoff bound over y using pairwise disjoint YNbhd r
  set μ : ℝ := (s : ℝ) * ((2 : ℝ) ^ (d ^ 2))⁻¹
  let GoodY : Finset ({k : Fin ℓ // k ∉ W} → Bool) :=
    Finset.univ.filter fun y =>
      Nat.ceil (μ / 2) ≤ (Finset.univ.filter fun r : Fin s => isActive r y).card
  have hGoodY_prob : 1 - Real.exp (-μ / 8) ≤
      ((uniformOfFintype ({k : Fin ℓ // k ∉ W} → Bool)).toOuterMeasure (GoodY : Set _)).toReal := by
    let Blk (r : Fin s) := {k : {k : Fin ℓ // k ∉ W} // k ∈ YNbhd r} → Bool
    let UnionY : Finset {k : Fin ℓ // k ∉ W} := Finset.univ.biUnion YNbhd
    let projY (y : {k : Fin ℓ // k ∉ W} → Bool) : ∀ r : Fin s, Blk r := fun r k => y k.1
    let splitY : ({k : Fin ℓ // k ∉ W} → Bool) ≃
        (∀ r : Fin s, Blk r) × ({k : {k : Fin ℓ // k ∉ W} // k ∉ UnionY} → Bool) :=
      { toFun := fun y => (projY y, fun k => y k.1)
        invFun := fun p k =>
          if hk : k ∈ UnionY then
            let r := Classical.choose (Finset.mem_biUnion.mp hk)
            p.1 r ⟨k, (Classical.choose_spec (Finset.mem_biUnion.mp hk)).2⟩
          else p.2 ⟨k, hk⟩
        left_inv := fun y => by
          funext k; by_cases hk : k ∈ UnionY <;> simp [hk, projY]
        right_inv := fun p => by
          ext r k
          · have hkU : k.1 ∈ UnionY := Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, k.2⟩
            simp only [projY, dite_eq_left hkU]
            have hr_eq : Classical.choose (Finset.mem_biUnion.mp hkU) = r := by
              by_contra hne
              exact Finset.disjoint_left.mp (hYNbhd_disj hne)
                (Classical.choose_spec (Finset.mem_biUnion.mp hkU)).2 k.2
            have hval : ∀ (r₁ r₂ : Fin s) (h₁ : k.1 ∈ YNbhd r₁) (h₂ : k.1 ∈ YNbhd r₂),
                r₁ = r₂ → p.1 r₁ ⟨k.1, h₁⟩ = p.1 r₂ ⟨k.1, h₂⟩ := by
              rintro r₁ _ h₁ h₂ rfl; rfl
            exact hval _ _ _ _ hr_eq
          · simp [r.2] }
    let πY : PMF (∀ r : Fin s, Blk r) := Cslib.Probability.PMF.pi fun r => uniformOfFintype (Blk r)
    have hproj_eq : (uniformOfFintype ({k : Fin ℓ // k ∉ W} → Bool)).map projY = πY := by
      ext z
      rw [PMF.map_apply, tsum_fintype, ← Equiv.sum_comp splitY.symm, Fintype.sum_prod_type]
      have hsp : ∀ a b, projY (splitY.symm (a, b)) = a := fun a b =>
        congrArg Prod.fst (splitY.apply_symm_apply (a, b))
      simp_rw [hsp]
      rw [Finset.sum_eq_single z]
      · simp only [↓reduceIte, uniformOfFintype_apply, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, πY, Cslib.Probability.PMF.pi_apply]
        have hcard : Fintype.card ({k : Fin ℓ // k ∉ W} → Bool) =
            (∏ r : Fin s, Fintype.card (Blk r)) *
              Fintype.card ({k : {k : Fin ℓ // k ∉ W} // k ∉ UnionY} → Bool) := by
          rw [← Fintype.card_pi, ← Fintype.card_prod]
          exact Fintype.card_congr splitY
        have hne1 : ((∏ r : Fin s, Fintype.card (Blk r) : ℕ) : ENNReal) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => Fintype.card_ne_zero)
        have hne2 : (Fintype.card ({k : {k : Fin ℓ // k ∉ W} // k ∉ UnionY} →
          Bool) : ENNReal) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        rw [hcard, Nat.cast_mul, ENNReal.mul_inv (Or.inl hne1) (Or.inl (ENNReal.natCast_ne_top _)),
          ← mul_assoc, mul_comm (Fintype.card ({k : {k : Fin ℓ // k ∉ W} // k ∉ UnionY} → Bool) :
            ENNReal), mul_assoc, ENNReal.mul_inv_cancel hne2 (ENNReal.natCast_ne_top _), mul_one,
          Nat.cast_prod,
            ENNReal.prod_inv_distrib (fun _ _ _ _ _ => Or.inr (ENNReal.natCast_ne_top _))]
      · intro a _ haz; simp [haz.symm]
      · intro hc; exact absurd (Finset.mem_univ z) hc
    let extBlk (r : Fin s) (v : Blk r) : {k : Fin ℓ // k ∉ W} → Bool :=
      fun k => if hk : k ∈ YNbhd r then v ⟨k, hk⟩ else false
    let score (r : Fin s) (v : Blk r) : ℝ := if isActive r (extBlk r v) then 1 else 0
    have hscore_eq : ∀ (r : Fin s) (y : {k : Fin ℓ // k ∉ W} → Bool),
        isActive r (extBlk r (projY y r)) ↔ isActive r y := by
      intro r y
      have h1 := hblk_dep_YNbhd r false (extBlk r (projY y r)) y
        (fun k hk => by simp [extBlk, projY, hk])
      have h2 := hblk_dep_YNbhd r true (extBlk r (projY y r)) y
        (fun k hk => by simp [extBlk, projY, hk])
      simp only [isActive, h1, h2]
    have hmean : μ ≤ ∑ r : Fin s, ∑ v : Blk r, (uniformOfFintype (Blk r) v).toReal * score r v := by
      have hper : ∀ r : Fin s, ((2 : ℝ) ^ (d ^ 2))⁻¹ ≤
          ∑ v : Blk r, (uniformOfFintype (Blk r) v).toReal * score r v := by
        intro r
        have hprob_eq : ∑ v : Blk r, (uniformOfFintype (Blk r) v).toReal * score r v =
            ((uniformOfFintype ({k : Fin ℓ // k ∉ W} → Bool)).toOuterMeasure
              {y | isActive r y}).toReal := by
          have hm : (uniformOfFintype ({k : Fin ℓ // k ∉ W} → Bool)).map (fun y => projY y r) =
              uniformOfFintype (Blk r) := by
            have hcomp : (fun y => projY y r) = (fun z : ∀ r' : Fin s, Blk r' => z r) ∘ projY := rfl
            rw [hcomp, ← PMF.map_comp, hproj_eq]
            ext v
            rw [PMF.map_apply, tsum_fintype]
            let eqR := Equiv.piSplitAt r Blk
            rw [← Equiv.sum_comp eqR.symm, Fintype.sum_prod_type]
            have hsp : ∀ a b, eqR.symm (a, b) r = a := fun a b => by simp [eqR]
            simp_rw [hsp]
            rw [Finset.sum_eq_single v]
            · simp only [↓reduceIte, πY, Cslib.Probability.PMF.pi_apply]
              have hprod_eq : ∀ b : ∀ j : {j : Fin s // j ≠ r}, Blk j.1,
                  ∏ i : Fin s, (uniformOfFintype (Blk i) (eqR.symm (v, b) i)) =
                    (uniformOfFintype (Blk r) v) *
                    ∏ j : {j : Fin s // j ≠ r}, (uniformOfFintype (Blk j.1) (b j)) := by
                intro b
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
                congr 1
                · simp [eqR]
                · refine Finset.prod_bij (fun i hi => (⟨i, (Finset.mem_erase.mp hi).1⟩ :
                      {j : Fin s // j ≠ r})) (fun _ _ => Finset.mem_univ _)
                    (fun _ _ _ _ h => congrArg Subtype.val h)
                    (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩)
                    fun i hi => by
                      have hne : i ≠ r := (Finset.mem_erase.mp hi).1
                      simp [eqR, Equiv.piSplitAt, hne]
              simp_rw [hprod_eq, ← Finset.mul_sum]
              have hsum1 : ∑ b : ∀ j : {j : Fin s // j ≠ r}, Blk j.1,
                  ∏ j : {j : Fin s // j ≠ r}, (uniformOfFintype (Blk j.1) (b j)) = 1 := by
                rw [← Fintype.prod_sum]
                refine Finset.prod_eq_one fun j _ => ?_
                exact (uniformOfFintype (Blk j.1)).tsum_coe ▸ (tsum_fintype _).symm
              rw [hsum1, mul_one]
            · intro a _ hav; simp [hav.symm]
            · intro hc; exact absurd (Finset.mem_univ v) hc
          rw [← hm, sum_map_mul_toReal, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [score, Set.mem_ofPred_eq, hscore_eq r y]
          by_cases hy : isActive r y <;> simp [hy]
        rw [hprob_eq]
        exact hactive_prob r
      calc μ = ∑ _r : Fin s, ((2 : ℝ) ^ (d ^ 2))⁻¹ := by simp [μ]
        _ ≤ _ := Finset.sum_le_sum fun r _ => hper r
    have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul
      (fun r => uniformOfFintype (Blk r)) score
      (fun r v _ => by unfold score; split_ifs <;> simp) hmean (by norm_num : (0 : ℝ) ≤ 1 / 2)
    -- Pr[y ∉ GoodY] ≤ Pr[∑ score ≤ (1 - 1/2) * μ] ≤ exp(-μ / 8)
    have hbad_le : ((uniformOfFintype ({k : Fin ℓ // k ∉ W} → Bool)).toOuterMeasure
        {y | y ∉ GoodY}).toReal ≤ Real.exp (-μ / 8) := by
      have hsub : {y : {k : Fin ℓ // k ∉ W} → Bool | y ∉ GoodY} ⊆
          projY ⁻¹' {z | ∑ r : Fin s, score r (z r) ≤ (1 - 1 / 2) * μ} := by
        intro y hy
        simp only [Set.mem_ofPred_eq, GoodY, Finset.mem_filter, Finset.mem_univ, true_and,
          not_le] at hy
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        have hsum_eq : ∑ r : Fin s, score r (projY y r) =
            ((Finset.univ.filter fun r : Fin s => isActive r y).card : ℝ) := by
          simp only [score, hscore_eq, Finset.sum_boole]
        rw [hsum_eq]
        have hlt : ((Finset.univ.filter fun r : Fin s => isActive r y).card : ℝ) < μ / 2 := by
          by_contra hge
          push Not at hge
          have hceil : Nat.ceil (μ / 2) ≤ (Finset.univ.filter fun r : Fin s => isActive r y).card :=
            Nat.ceil_le.mpr hge
          omega
        linarith
      have hmono : ((uniformOfFintype ({k : Fin ℓ // k ∉ W} → Bool)).toOuterMeasure
            {y | y ∉ GoodY}).toReal ≤
          ((uniformOfFintype ({k : Fin ℓ // k ∉ W} → Bool)).toOuterMeasure
            (projY ⁻¹' {z | ∑ r : Fin s, score r (z r) ≤ (1 - 1 / 2) * μ})).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
          Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases hy : y ∈ {y : {k : Fin ℓ // k ∉ W} → Bool | y ∉ GoodY}
        · have hym := hsub hy
          simp only [hy, hym, ↓reduceIte, le_refl]
        · simp only [hy, ↓reduceIte]; split_ifs <;> positivity
      rw [← PMF.toOuterMeasure_map_apply, hproj_eq] at hmono
      exact hmono.trans (hch.trans_eq (by congr 1; ring))
    have hcomp_sum : ((uniformOfFintype ({k : Fin ℓ // k ∉ W} → Bool)).toOuterMeasure
          (GoodY : Set _)).toReal +
        ((uniformOfFintype ({k : Fin ℓ // k ∉ W} → Bool)).toOuterMeasure
          {y | y ∉ GoodY}).toReal = 1 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
      have htot := Cslib.Probability.PMF.sum_toReal (uniformOfFintype ({k : Fin ℓ // k ∉ W} → Bool))
      rw [← htot]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ GoodY <;> simp [Set.mem_ofPred_eq, hy]
    linarith
  -- Step 4: Conditioned on y ∈ GoodY, Pr_x[f(x, y) is wrong] ≥ 1/2 - (1 + 2d)/p - √p exp(...)
  let testTS : Finset (Fin (n + 1) → Bool) :=
    Finset.univ.filter fun z => z (Fin.last n) ≠ hTarget (Fin.init z)
  have hcond_good : ∀ y ∈ GoodY,
      (1 / 2 : ℝ) - (1 + 2 * (d : ℝ)) / (p : ℝ) -
        Real.sqrt p * Real.exp (-(((Nat.ceil (μ / 2) / 2 - 1 : ℕ) : ℝ)) / (p : ℝ) ^ 2) ≤
      ((uniformOfFintype (Fin s → Bool)).toOuterMeasure
        {x | f (eqInput.symm (x, y)) ∈ testTS}).toReal := by
    intro y hy
    let J : Finset (Fin s) := Finset.univ.filter fun r => isActive r y
    have hJ_card : Nat.ceil (μ / 2) ≤ J.card := (Finset.mem_filter.mp hy).2
    have hJ_ge2 : 2 ≤ J.card := by
      have h2 : (2 : ℝ) ≤ (Nat.ceil (μ / 2) : ℝ) := by linarith [Nat.le_ceil (μ / 2)]
      have h2' : 2 ≤ Nat.ceil (μ / 2) := by exact_mod_cast h2
      omega
    let splitJ := Equiv.piEquivPiSubtypeProd (fun r : Fin s => r ∈ J) (fun _ => Bool)
    -- Average over xOut : Jᶜ → Bool
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Equiv.sum_comp splitJ.symm,
      Fintype.sum_prod_type_right]
    have havgJ : ∀ xOut : {r : Fin s // r ∉ J} → Bool,
        (1 / 2 : ℝ) - (1 + 2 * (d : ℝ)) / (p : ℝ) -
          Real.sqrt p * Real.exp (-(((Nat.ceil (μ / 2) / 2 - 1 : ℕ) : ℝ)) / (p : ℝ) ^ 2) ≤
        ((uniformOfFintype ({r : Fin s // r ∈ J} → Bool)).toOuterMeasure
          {xIn | f (eqInput.symm (splitJ.symm (xIn, xOut), y)) ∈ testTS}).toReal := by
      intro xOut
      let eJ : Fin J.card ≃ {r : Fin s // r ∈ J} := (Fintype.equivFinOfCardEq (by simp)).symm
      -- Orient each r ∈ J so that minBit r achieves the smaller block weight
      let minBit (r : Fin s) : Bool := decide (blkWt r true y < blkWt r false y)
      let orient (r : Fin s) (b : Bool) : Bool := xor b (minBit r)
      let aVec : Fin J.card → ℤ := fun i =>
        let r := (eJ i).1
        (blkWt r (!minBit r) y : ℤ) - (blkWt r (minBit r) y : ℤ)
      let uVec : Fin J.card → ℤ := if useParity then aVec else fun _ => 0
      let UnionOut : Finset (Fin n) := Finset.univ.biUnion fun r : Fin s => depOutputsX f (eW r).1
      let baseW : ℤ :=
        (∑ j ∈ UnionOutᶜ, (f (eqInput.symm (fun _ => false, y)) j.castSucc).toNat : ℤ) +
        (∑ r : {r : Fin s // r ∉ J}, (blkWt r.1 (xOut r) y : ℤ)) +
        (∑ i : Fin J.card, (blkWt (eJ i).1 (minBit (eJ i).1) y : ℤ))
      let uBase : ℤ := if useParity then baseW else 0
      let lastBit : Bool := f (eqInput.symm (fun _ => false, y)) (Fin.last n)
      let reidx : (Fin J.card → Bool) ≃ ({r : Fin s // r ∈ J} → Bool) :=
        { toFun := fun v r => orient r.1 (v (eJ.symm r))
          invFun := fun xIn i => orient (eJ i).1 (xIn (eJ i))
          left_inv := fun v => by funext i; simp [orient]
          right_inv := fun xIn => by funext r; simp [orient] }
      have hhw : ∀ v : Fin J.card → Bool,
          (hammingWeight (Fin.init (f (eqInput.symm (splitJ.symm (reidx v, xOut), y)))) : ℤ) =
            baseW + ∑ i : Fin J.card, aVec i * ((v i).toNat : ℤ) := by
        intro v
        let xFull := splitJ.symm (reidx v, xOut)
        simp only [hammingWeight_eq]
        simp only [Fin.init, Nat.cast_sum]
        rw [← Finset.sum_compl_add_sum UnionOut]
        have hout : ∑ j ∈ UnionOutᶜ, ((f (eqInput.symm (xFull, y)) j.castSucc).toNat : ℤ) =
            ∑ j ∈ UnionOutᶜ, ((f (eqInput.symm (fun _ => false, y)) j.castSucc).toNat : ℤ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hnot : ∀ r : Fin s, j ∉ depOutputsX f (eW r).1 := fun r hr =>
            Finset.mem_compl.mp hj (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hr⟩)
          rw [heval_outside xFull (fun _ => false) y j hnot]
        have hin : ∑ j ∈ UnionOut, ((f (eqInput.symm (xFull, y)) j.castSucc).toNat : ℤ) =
            ∑ r : Fin s, (blkWt r (xFull r) y : ℤ) := by
          rw [Finset.sum_biUnion (fun r₁ _ r₂ _ hne =>
            hWout_disj _ (eW r₁).2 _ (eW r₂).2 (fun h => hne (eW.injective (Subtype.ext h))))]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [blkWt, Nat.cast_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [heval_blk r xFull y j hj]
        rw [hout, hin, ← Finset.sum_add_sum_compl J]
        have hnotJ : ∑ r ∈ Jᶜ, (blkWt r (xFull r) y : ℤ) =
            ∑ r : {r : Fin s // r ∉ J}, (blkWt r.1 (xOut r) y : ℤ) := by
          rw [← Finset.sum_attach Jᶜ]
          refine Finset.sum_nbij (fun r => (⟨r.1, Finset.mem_compl.mp r.2⟩ :
              {r : Fin s // r ∉ J})) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
            (fun ⟨r, hr⟩ _ => ⟨⟨r, Finset.mem_compl.mpr hr⟩, Finset.mem_univ _, rfl⟩)
            fun r _ => by simp [xFull, splitJ, Equiv.piEquivPiSubtypeProd, Finset.mem_compl.mp r.2]
        have hinJ : ∑ r ∈ J, (blkWt r (xFull r) y : ℤ) =
            ∑ i : Fin J.card, (blkWt (eJ i).1 (minBit (eJ i).1) y : ℤ) +
            ∑ i : Fin J.card, aVec i * ((v i).toNat : ℤ) := by
          rw [← Finset.sum_coe_sort J, ← Equiv.sum_comp eJ, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hxF : xFull (eJ i).1 = orient (eJ i).1 (v i) := by
            simp [xFull, splitJ, Equiv.piEquivPiSubtypeProd, (eJ i).2, reidx]
          rw [hxF]
          cases hv : v i <;> simp [orient, aVec]
        rw [hnotJ, hinJ]
        simp only [baseW]; ring
      have ha_pos : ∀ i : Fin J.card, 0 < aVec i := by
        intro i
        have hact : blkWt (eJ i).1 false y ≠ blkWt (eJ i).1 true y :=
          (Finset.mem_filter.mp (eJ i).2).2
        simp only [aVec, minBit]
        by_cases hlt : blkWt (eJ i).1 true y < blkWt (eJ i).1 false y
        · simp only [hlt, decide_true, Bool.not_true]; omega
        · simp only [hlt, decide_false, Bool.not_false]; omega
      have ha_le : ∀ i : Fin J.card, aVec i ≤ (d : ℤ) := by
        intro i
        have hbd : ∀ b : Bool, blkWt (eJ i).1 b y ≤ d := fun b => by
          calc blkWt (eJ i).1 b y
              ≤ ∑ _j ∈ depOutputsX f (eW (eJ i).1).1, 1 :=
                Finset.sum_le_sum fun j _ => by cases f _ j.castSucc <;> decide
            _ = (depOutputsX f (eW (eJ i).1).1).card := by simp
            _ ≤ d := (Finset.card_le_card_of_injOn Fin.castSucc
                  (fun j hj => (mem_depOutputs_iff f _ _).mpr ((mem_depOutputsX_iff f _ j).mp hj))
                  (fun _ _ _ _ h => Fin.castSucc_inj.mp h)).trans (hf.2 _)
        have h1 := hbd (!minBit (eJ i).1)
        simp only [aVec]; omega
      have hmmp := lem_MMP_of_sum hp hodd hJ_ge2 baseW aVec d ha_pos ha_le hdp uBase uVec (!lastBit)
      have hmono : (1 / 2 : ℝ) - (1 + 2 * (d : ℝ)) / (p : ℝ) -
            Real.sqrt p * Real.exp (-(((Nat.ceil (μ / 2) / 2 - 1 : ℕ) : ℝ)) / (p : ℝ) ^ 2) ≤
          (1 / 2 : ℝ) - (1 + 2 * (d : ℝ)) / (p : ℝ) -
            Real.sqrt p * Real.exp (-(((J.card / 2 - 1 : ℕ) : ℝ)) / (p : ℝ) ^ 2) := by
        have hexp : Real.exp (-(((J.card / 2 - 1 : ℕ) : ℝ)) / (p : ℝ) ^ 2) ≤
            Real.exp (-(((Nat.ceil (μ / 2) / 2 - 1 : ℕ) : ℝ)) / (p : ℝ) ^ 2) := by
          apply Real.exp_le_exp.mpr
          have hle : (((Nat.ceil (μ / 2) / 2 - 1 : ℕ) : ℝ)) ≤ ((J.card / 2 - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show Nat.ceil (μ / 2) / 2 - 1 ≤ J.card / 2 - 1 by omega)
          have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by have := hp.pos; positivity
          rw [div_le_div_iff_of_pos_right hp2]; linarith
        have := mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg p)
        linarith
      refine (hmono.trans hmmp).trans_eq ?_
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Equiv.sum_comp reidx]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hprob : (uniformOfFintype (Fin J.card → Bool) v).toReal =
          (uniformOfFintype ({r : Fin s // r ∈ J} → Bool) (reidx v)).toReal := by
        simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        congr 2; exact Fintype.card_congr reidx
      rw [hprob]
      have hiff : xor (mmMod p (baseW + ∑ i : Fin J.card, aVec i * ((v i).toNat : ℤ)))
            (intParity (uBase + ∑ i : Fin J.card, uVec i * ((v i).toNat : ℤ))) = !lastBit ↔
          f (eqInput.symm (splitJ.symm (reidx v, xOut), y)) ∈ testTS := by
        have hlast : f (eqInput.symm (splitJ.symm (reidx v, xOut), y)) (Fin.last n) = lastBit :=
          heval_last _ _ y
        have hpar : intParity (uBase + ∑ i : Fin J.card, uVec i * ((v i).toNat : ℤ)) =
            if useParity then parity (Fin.init (f (eqInput.symm (splitJ.symm (reidx v, xOut), y))))
            else false := by
          cases useParity
          · simp [uBase, uVec, intParity_eq]
          · simp only [uBase, uVec, ↓reduceIte, ← hhw v]
            rfl
        rw [hpar, ← hhw v]
        simp only [testTS, hTarget, Finset.mem_filter, Finset.mem_univ, true_and, hlast]
        cases mmMod p (hammingWeight (Fin.init (f (eqInput.symm (splitJ.symm (reidx v, xOut),
          y))))) <;>
          cases (if useParity then parity (Fin.init (f (eqInput.symm (splitJ.symm (reidx v, xOut),
            y)))) else false) <;>
          cases lastBit <;> decide
      simp [Set.mem_ofPred_eq, hiff]
    -- Complete average over xOut
    have hsplit_sum : ∑ xOut : {r : Fin s // r ∉ J} → Bool,
        ∑ xIn : {r : Fin s // r ∈ J} → Bool,
          @ite ℝ (splitJ.symm (xIn, xOut) ∈ {x | f (eqInput.symm (x, y)) ∈ testTS})
            (Classical.propDecidable _)
            ((uniformOfFintype (Fin s → Bool)) (splitJ.symm (xIn, xOut))).toReal 0 =
        ∑ xOut : {r : Fin s // r ∉ J} → Bool,
          ((uniformOfFintype ({r : Fin s // r ∉ J} → Bool) xOut).toReal *
            ((uniformOfFintype ({r : Fin s // r ∈ J} → Bool)).toOuterMeasure
              {xIn | f (eqInput.symm (splitJ.symm (xIn, xOut), y)) ∈ testTS}).toReal) := by
      refine Finset.sum_congr rfl fun xOut _ => ?_
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun xIn _ => ?_
      have hcard_eq : Fintype.card (Fin s → Bool) =
          Fintype.card ({r : Fin s // r ∈ J} → Bool) *
            Fintype.card ({r : Fin s // r ∉ J} → Bool) := by
        rw [← Fintype.card_prod]; exact Fintype.card_congr splitJ
      have hprob : (uniformOfFintype (Fin s → Bool) (splitJ.symm (xIn, xOut))).toReal =
          (uniformOfFintype ({r : Fin s // r ∉ J} → Bool) xOut).toReal *
            (uniformOfFintype ({r : Fin s // r ∈ J} → Bool) xIn).toReal := by
        simp only [uniformOfFintype_apply, ENNReal.toReal_inv, hcard_eq, Nat.cast_mul,
          ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_inv]; ring
      rw [hprob]
      by_cases hm : f (eqInput.symm (splitJ.symm (xIn, xOut), y)) ∈ testTS <;>
        simp [Set.mem_ofPred_eq, hm]
    rw [hsplit_sum]
    set B : ℝ := (1 / 2 : ℝ) - (1 + 2 * (d : ℝ)) / (p : ℝ) -
        Real.sqrt p * Real.exp (-(((Nat.ceil (μ / 2) / 2 - 1 : ℕ) : ℝ)) / (p : ℝ) ^ 2)
    calc B = ∑ xOut : {r : Fin s // r ∉ J} → Bool,
            (uniformOfFintype ({r : Fin s // r ∉ J} → Bool) xOut).toReal * B := by
          rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun xOut _ =>
          mul_le_mul_of_nonneg_left (havgJ xOut) ENNReal.toReal_nonneg
  -- Step 5: Combine Pr[y ∈ GoodY] and conditional error into TVD via testTS (where Pr[target ∈
  -- testTS] = 0!)
  set B : ℝ := (1 / 2 : ℝ) - (1 + 2 * (d : ℝ)) / (p : ℝ) -
      Real.sqrt p * Real.exp (-(((Nat.ceil (μ / 2) / 2 - 1 : ℕ) : ℝ)) / (p : ℝ) ^ 2)
  have hpTS : (1 - Real.exp (-μ / 8)) * B ≤
      (((uniformOfFintype (Fin ℓ → Bool)).map f).toOuterMeasure (testTS : Set _)).toReal := by
    by_cases hB0 : 0 ≤ B
    · rw [PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        ← Equiv.sum_comp eqInput.symm, Fintype.sum_prod_type_right]
      have havg : ∑ y : {k : Fin ℓ // k ∉ W} → Bool, ∑ x : Fin s → Bool,
            @ite ℝ (eqInput.symm (x, y) ∈ f ⁻¹' (testTS : Set _)) (Classical.propDecidable _)
              ((uniformOfFintype (Fin ℓ → Bool)) (eqInput.symm (x, y))).toReal 0 =
          ∑ y : {k : Fin ℓ // k ∉ W} → Bool,
            (uniformOfFintype ({k : Fin ℓ // k ∉ W} → Bool) y).toReal *
              ((uniformOfFintype (Fin s → Bool)).toOuterMeasure
                {x | f (eqInput.symm (x, y)) ∈ testTS}).toReal := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hcard_eq : Fintype.card (Fin ℓ → Bool) =
            Fintype.card (Fin s → Bool) * Fintype.card ({k : Fin ℓ // k ∉ W} → Bool) := by
          rw [← Fintype.card_prod]; exact Fintype.card_congr eqInput
        have hprob : (uniformOfFintype (Fin ℓ → Bool) (eqInput.symm (x, y))).toReal =
            (uniformOfFintype ({k : Fin ℓ // k ∉ W} → Bool) y).toReal *
              (uniformOfFintype (Fin s → Bool) x).toReal := by
          simp only [uniformOfFintype_apply, ENNReal.toReal_inv, hcard_eq, Nat.cast_mul,
            ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_inv]; ring
        rw [hprob]
        by_cases hm : f (eqInput.symm (x, y)) ∈ testTS <;> simp [Set.mem_preimage,
          Set.mem_ofPred_eq, hm]
      rw [havg]
      have hgood_sum : ((uniformOfFintype ({k : Fin ℓ // k ∉ W} → Bool)).toOuterMeasure
            (GoodY : Set _)).toReal * B ≤
          ∑ y : {k : Fin ℓ // k ∉ W} → Bool,
            (uniformOfFintype ({k : Fin ℓ // k ∉ W} → Bool) y).toReal *
              ((uniformOfFintype (Fin s → Bool)).toOuterMeasure
                {x | f (eqInput.symm (x, y)) ∈ testTS}).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_mul]
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases hy : y ∈ GoodY
        · simp only [Finset.mem_coe, hy, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (hcond_good y hy) ENNReal.toReal_nonneg
        · simp only [Finset.mem_coe, hy, ↓reduceIte, zero_mul]
          exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      exact (mul_le_mul_of_nonneg_right hGoodY_prob hB0).trans hgood_sum
    · have h1 : 0 ≤ 1 - Real.exp (-μ / 8) := by
        have : Real.exp (-μ / 8) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hmu_ge])
        linarith only [this]
      have hneg : (1 - Real.exp (-μ / 8)) * B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 (by linarith)
      exact hneg.trans ENNReal.toReal_nonneg
  have hqTS : ((targetDist hTarget).toOuterMeasure (testTS : Set _)).toReal = 0 := by
    rw [targetDist_eq, PMF.toOuterMeasure_map_apply,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hnot : Fin.snoc x (hTarget x) ∉ testTS := by
      simp [testTS, Fin.snoc_last, Fin.init_snoc]
    simp [Set.mem_preimage, hnot]
  have htvd := abs_toOuterMeasure_sub_le_tvd
    ((uniformOfFintype (Fin ℓ → Bool)).map f) (targetDist hTarget) (testTS : Set _)
  rw [hqTS, sub_zero] at htvd
  exact hpTS.trans ((le_abs_self _).trans htvd)

/-! ### Asymptotic Theorem B.1 (`thm:mm-lb-bounded-fanout`) and parity variant -/

private theorem eventually_rpow_ge_unlim {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, B ≤ (n : ℝ) ^ a := by
  have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ a) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  exact ht.eventually (Filter.eventually_ge_atTop B)

/-- Unified asymptotic Theorem B.1 for both `majmod p` (`useParity = false`) and
`majmodParity p` (`useParity = true`), with unlimited input length `ℓ : ℕ`. -/
theorem thm_bounded_fanout_aux {c c₁ c₂ : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 3)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (useParity : Bool) :
    ∃ ε > 0, ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : ℕ, Nat.Prime p →
      c₁ * (n : ℝ) ^ c ≤ (p : ℝ) → (p : ℝ) ≤ c₂ * (n : ℝ) ^ c →
      ∀ ℓ d : ℕ, (d : ℝ) ^ 2 ≤ ε * Real.log (n : ℝ) →
      ∀ f : (Fin ℓ → Bool) → Fin (n + 1) → Bool, IsBilocallyBounded d f →
        (1 / 2 : ℝ) - C / Real.log (n : ℝ) ≤
          tvd ((uniformOfFintype (Fin ℓ → Bool)).map f)
            (targetDist (fun x => xor (mmMod p (hammingWeight x))
              (if useParity then parity x else false))) := by
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  set gap : ℝ := 1 - 3 * c
  have hgap : 0 < gap := by simp only [gap]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ε : ℝ := gap / (8 * Real.log 2)
  have hε : 0 < ε := by positivity
  have hεlog2 : ε * Real.log 2 = gap / 8 := by simp only [ε]; field_simp [ne_of_gt hlog2]
  let k : ℕ := Nat.ceil (2 / c)
  have hk_ge : (2 : ℝ) ≤ (k : ℝ) * c := by
    have h := Nat.le_ceil (2 / c)
    have hmul := mul_le_mul_of_nonneg_right h hc0.le
    rwa [div_mul_cancel₀ 2 (ne_of_gt hc0)] at hmul
  set Kexp : ℝ := Real.sqrt c₂ * (Nat.factorial k : ℝ) * (8 * c₂ ^ 2) ^ k
  set C : ℝ := 4 + (1 + 2 * ε) / (c₁ * (c / 2) ^ 2) + Kexp
  have hC : 0 < C := by positivity
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (max 16 (Nat.ceil (Real.exp (1 / ε)) + 1) ≤ n) ∧
      (3 ≤ c₁ * (n : ℝ) ^ c) ∧
      (ε / (c / 2) < c₁ * (n : ℝ) ^ (c / 2)) ∧
      (16 ≤ (n : ℝ) ^ (3 * c)) ∧
      (1 / (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ)) ∧
      (16 * (ε / (gap / 16)) ^ 3 / (gap / 16) ^ 3 ≤ (n : ℝ) ^ (gap / 4)) ∧
      (2 ≤ (n : ℝ) ^ (1 - 7 * gap / 8)) ∧
      (16 ≤ (n : ℝ) ^ (gap / 8)) ∧
      (8 / (3 * c / 2) ≤ (n : ℝ) ^ (3 * c / 2)) ∧
      (256 * (1 / (gap / 24)) ^ 3 * (ε / (gap / 24)) ^ 3 ≤ (n : ℝ) ^ (gap / 4)) := by
    filter_upwards
      [Filter.eventually_ge_atTop (max 16 (Nat.ceil (Real.exp (1 / ε)) + 1)),
       eventually_rpow_ge_unlim hc0 (3 / c₁),
       eventually_rpow_ge_unlim (by positivity : 0 < c / 2) (ε / (c / 2) / c₁ + 1),
       eventually_rpow_ge_unlim (by positivity : 0 < 3 * c) 16,
       eventually_rpow_ge_unlim (by norm_num : (0 : ℝ) < 1 / 4) (1 / (1 / 4 : ℝ)),
       eventually_rpow_ge_unlim (by positivity : 0 < gap / 4)
         (16 * (ε / (gap / 16)) ^ 3 / (gap / 16) ^ 3),
       eventually_rpow_ge_unlim (by simp only [gap]; linarith : 0 < 1 - 7 * gap / 8) 2,
       eventually_rpow_ge_unlim (by positivity : 0 < gap / 8) 16,
       eventually_rpow_ge_unlim (by positivity : 0 < 3 * c / 2) (8 / (3 * c / 2)),
       eventually_rpow_ge_unlim (by positivity : 0 < gap / 4)
         (256 * (1 / (gap / 24)) ^ 3 * (ε / (gap / 24)) ^ 3)]
      with n h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    refine ⟨h1, ?_, ?_, h4, h5, h6, h7, h8, h9, h10⟩
    · have := mul_le_mul_of_nonneg_left h2 hc₁.le
      rwa [mul_div_cancel₀ 3 (ne_of_gt hc₁)] at this
    · have := mul_le_mul_of_nonneg_left h3 hc₁.le
      have heq : c₁ * (ε / (c / 2) / c₁ + 1) = ε / (c / 2) + c₁ := by field_simp [ne_of_gt hc₁]
      linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨ε, hε, C, hC, N₀, fun n hn p hp hpc1 hpc2 ℓ d hd f hf => ?_⟩
  obtain ⟨hn_big, hp3, hdp_ev, hn3c, hlog_sq_ev, _, hs_big, hgap8_ev, hexp_ev, hvar_ev⟩ := hN₀ n hn
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn_big
  have hnpos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have h2 : Real.exp 1 ≤ (n : ℝ) := by
      have hlt := Real.exp_one_lt_d9
      have hn16R : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      linarith only [hlt, hn16R]
    exact (Real.le_log_iff_exp_le hnpos).mpr h2
  have hεlog_ge1 : 1 ≤ ε * Real.log (n : ℝ) := by
    have hceil : Real.exp (1 / ε) ≤ (n : ℝ) := by
      have h1 : Nat.ceil (Real.exp (1 / ε)) ≤ n :=
        le_trans (by omega) (le_trans (le_max_right _ _) hn_big)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hlog_ge : 1 / ε ≤ Real.log (n : ℝ) := (Real.le_log_iff_exp_le hnpos).mpr hceil
    have hmul := mul_le_mul_of_nonneg_left hlog_ge hε.le
    rwa [mul_one_div_cancel (ne_of_gt hε)] at hmul
  -- Bump d to d' = max d 1
  let d' : ℕ := max d 1
  have hd'_ge1 : 1 ≤ d' := le_max_right d 1
  have hf' : IsBilocallyBounded d' f :=
    ⟨fun j => (hf.1 j).trans (le_max_left d 1), fun i => (hf.2 i).trans (le_max_left d 1)⟩
  have hd'_sq : (d' : ℝ) ^ 2 ≤ ε * Real.log (n : ℝ) := by
    rcases le_or_gt d 1 with hd1 | hd1
    · rw [show d' = 1 from max_eq_right hd1, Nat.cast_one, one_pow]; exact hεlog_ge1
    · rw [show d' = d from max_eq_left (by omega)]; exact hd
  -- Dichotomy on Var(|f(U)_X|) vs threshold V₀ = n / (64 * (log n)^3)
  set V₀ : ℝ := (n : ℝ) / (64 * Real.log (n : ℝ) ^ 3)
  by_cases hlow : boolVar (fun u => (hammingWeight (Fin.init (f u)) : ℝ)) ≤ V₀
  · -- Case 1: Low variance => Chebyshev + central binomial gives TVD ≥ 1 - 4 / log n
    set R : ℝ := Real.sqrt (n : ℝ) / (8 * Real.log (n : ℝ))
    have hR_pos : 0 < R := by positivity
    have hcheb := tvd_ge_of_low_var f (fun x => xor (mmMod p (hammingWeight x))
      (if useParity then parity x else false)) hR_pos
    have hR_sq : R ^ 2 = (n : ℝ) / (64 * Real.log (n : ℝ) ^ 2) := by
      simp only [R, div_pow, Real.sq_sqrt hnpos.le]; ring
    have hvar_div : boolVar (fun u => (hammingWeight (Fin.init (f u)) : ℝ)) / R ^ 2 ≤
        1 / Real.log (n : ℝ) := by
      calc boolVar (fun u => (hammingWeight (Fin.init (f u)) : ℝ)) / R ^ 2
          ≤ V₀ / R ^ 2 := div_le_div_of_nonneg_right hlow (by positivity)
        _ = 1 / Real.log (n : ℝ) := by
            rw [hR_sq]; simp only [V₀]; field_simp [ne_of_gt hnpos, ne_of_gt hlog_pos]
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
    have hlog_le_sqrt : Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have h1 := real_log_le_rpow_div hnpos (by norm_num : (0 : ℝ) < 1 / 4)
      have hsplit : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hnpos]; norm_num
      have hpos : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hnpos.le _
      rw [hsplit]
      calc Real.log (n : ℝ) ≤ (1 / (1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) := by
            linarith only [h1, show (n : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) =
              (1 / (1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) by ring]
        _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hlog_sq_ev hpos
    have hbin_bd : (2 * R + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ 2 / Real.log (n : ℝ) := by
      have h1 : (2 * R + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
          (2 * R + 1) / Real.sqrt (n : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hnpos) hsqrt_le
      have h2 : (2 * R + 1) / Real.sqrt (n : ℝ) =
          1 / (4 * Real.log (n : ℝ)) + 1 / Real.sqrt (n : ℝ) := by
        simp only [R]; field_simp [ne_of_gt (Real.sqrt_pos.mpr hnpos), ne_of_gt hlog_pos]; ring
      have h3 : 1 / Real.sqrt (n : ℝ) ≤ 1 / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hlog_pos hlog_le_sqrt
      have h4 : 1 / (4 * Real.log (n : ℝ)) ≤ 1 / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hlog_pos (by linarith only [hlog_pos])
      have hsum2 : (2 : ℝ) / Real.log (n : ℝ) = 1 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) := by
        ring
      linarith only [h1, h2, h3, h4, hsum2]
    have hC_ge4 : 4 / Real.log (n : ℝ) ≤ C / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right (by simp only [C]; linarith only [show 0 ≤
        (1 + 2 * ε) / (c₁ * (c / 2) ^ 2) by positivity, show 0 ≤ Kexp by positivity]) hlog_pos.le
    have hsum3 : 1 / Real.log (n : ℝ) + 2 / Real.log (n : ℝ) ≤ 4 / Real.log (n : ℝ) := by
      have hinv : 0 ≤ (Real.log (n : ℝ))⁻¹ := inv_nonneg.mpr hlog_pos.le
      have h1 : 1 / Real.log (n : ℝ) + 2 / Real.log (n : ℝ) = 3 * (Real.log (n : ℝ))⁻¹ := by ring
      have h2 : 4 / Real.log (n : ℝ) = 4 * (Real.log (n : ℝ))⁻¹ := by ring
      linarith only [h1, h2, hinv]
    linarith only [hcheb, hvar_div, hbin_bd, hC_ge4, hsum3]
  · -- Case 2: High variance (> V₀) ⇒ Efron-Stein + greedy packing + Chernoff + lem_MMP_of_sum
    push Not at hlow
    have hp_ge3 : 3 ≤ p := by
      have : (3 : ℝ) ≤ (p : ℝ) := hp3.trans hpc1
      exact_mod_cast this
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h'
      · omega
      · exact h'
    have hdp : d' < p := by
      have hd'_le_sq : (d' : ℝ) ≤ (d' : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'_ge1
        nlinarith only [h1]
      have hlog_bd := real_log_le_rpow_div hnpos (by positivity : 0 < c / 2)
      have h1 : (d' : ℝ) ≤ (ε / (c / 2)) * (n : ℝ) ^ (c / 2) := by
        calc (d' : ℝ) ≤ (d' : ℝ) ^ 2 := hd'_le_sq
          _ ≤ ε * Real.log (n : ℝ) := hd'_sq
          _ ≤ ε * ((n : ℝ) ^ (c / 2) / (c / 2)) := by gcongr
          _ = (ε / (c / 2)) * (n : ℝ) ^ (c / 2) := by ring
      have h2 : (ε / (c / 2)) * (n : ℝ) ^ (c / 2) < c₁ * (n : ℝ) ^ c := by
        have hsplit : (n : ℝ) ^ c = (n : ℝ) ^ (c / 2) * (n : ℝ) ^ (c / 2) := by
          rw [← Real.rpow_add hnpos]; congr 1; ring
        rw [hsplit, ← mul_assoc]
        exact mul_lt_mul_of_pos_right hdp_ev (Real.rpow_pos_of_pos hnpos _)
      exact_mod_cast (show (d' : ℝ) < (p : ℝ) by linarith only [h1, h2, hpc1])
    -- Choose s = Nat.floor (4 * n^(1 - 3*gap/4))
    let s : ℕ := Nat.floor (4 * (n : ℝ) ^ (1 - 3 * gap / 4))
    have hs_ge : 2 * (n : ℝ) ^ (1 - 3 * gap / 4) ≤ (s : ℝ) := by
      have h1 := Nat.sub_one_lt_floor (4 * (n : ℝ) ^ (1 - 3 * gap / 4))
      have h2 : (n : ℝ) ^ (1 - 7 * gap / 8) ≤ (n : ℝ) ^ (1 - 3 * gap / 4) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hgap])
      linarith only [h1, h2, hs_big]
    have hs_le : (s : ℝ) ≤ 4 * (n : ℝ) ^ (1 - 3 * gap / 4) := Nat.floor_le (by positivity)
    have hs_ge4 : 4 ≤ s := by
      have h2 : (n : ℝ) ^ (1 - 7 * gap / 8) ≤ (n : ℝ) ^ (1 - 3 * gap / 4) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hgap])
      have hR : (4 : ℝ) ≤ (s : ℝ) := by linarith only [hs_ge, h2, hs_big]
      exact_mod_cast hR
    -- Verify variance threshold: ((s * d'^4 + d') * d'^2) / 4 < V₀ < boolVar
    have hvar_lt : ((s : ℝ) * (d' : ℝ) ^ 4 + (d' : ℝ)) * (d' : ℝ) ^ 2 / 4 <
        boolVar (fun u => (hammingWeight (Fin.init (f u)) : ℝ)) := by
      refine lt_of_le_of_lt ?_ hlow
      have hd'_le_s : (d' : ℝ) ≤ (s : ℝ) * (d' : ℝ) ^ 4 := by
        have h1 : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'_ge1
        have h2 : (d' : ℝ) ≤ (d' : ℝ) ^ 4 := by
          calc (d' : ℝ) = (d' : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (d' : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by omega)
        have h3 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
        calc (d' : ℝ) ≤ (d' : ℝ) ^ 4 := h2
          _ = 1 * (d' : ℝ) ^ 4 := (one_mul _).symm
          _ ≤ (s : ℝ) * (d' : ℝ) ^ 4 := mul_le_mul_of_nonneg_right h3 (by positivity)
      have hlog_bd := real_log_le_rpow_div hnpos (by positivity : 0 < gap / 24)
      have hlog3 : Real.log (n : ℝ) ^ 3 ≤ (1 / (gap / 24)) ^ 3 * (n : ℝ) ^ (gap / 8) := by
        calc Real.log (n : ℝ) ^ 3
            ≤ ((n : ℝ) ^ (gap / 24) / (gap / 24)) ^ 3 := pow_le_pow_left₀ hlog_pos.le hlog_bd 3
          _ = (1 / (gap / 24)) ^ 3 * (n : ℝ) ^ (gap / 8) := by
              rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (gap / 24)) 3, ← Real.rpow_mul hnpos.le,
                show gap / 24 * ((3 : ℕ) : ℝ) = gap / 8 by push_cast; ring,
                one_div, inv_pow, div_eq_mul_inv, mul_comm]
      have hd6 : (d' : ℝ) ^ 6 ≤ (ε / (gap / 24)) ^ 3 * (n : ℝ) ^ (gap / 8) := by
        have h1 : (d' : ℝ) ^ 2 ≤ (ε / (gap / 24)) * (n : ℝ) ^ (gap / 24) := by
          calc (d' : ℝ) ^ 2 ≤ ε * Real.log (n : ℝ) := hd'_sq
            _ ≤ ε * ((n : ℝ) ^ (gap / 24) / (gap / 24)) := by gcongr
            _ = (ε / (gap / 24)) * (n : ℝ) ^ (gap / 24) := by ring
        have h2 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (d' : ℝ) ^ 2) h1 3
        rw [mul_pow, ← pow_mul, ← Real.rpow_natCast ((n : ℝ) ^ (gap / 24)) 3,
          ← Real.rpow_mul hnpos.le] at h2
        have hexp : gap / 24 * ((3 : ℕ) : ℝ) = gap / 8 := by push_cast; ring
        rw [hexp] at h2
        exact h2
      have hprod_bd : 256 * Real.log (n : ℝ) ^ 3 * (d' : ℝ) ^ 6 ≤ (n : ℝ) ^ (gap / 2) := by
        have h1 : Real.log (n : ℝ) ^ 3 * (d' : ℝ) ^ 6 ≤
            ((1 / (gap / 24)) ^ 3 * (ε / (gap / 24)) ^ 3) * (n : ℝ) ^ (gap / 4) := by
          have hmul := mul_le_mul hlog3 hd6 (by positivity) (by positivity)
          have hsp : (n : ℝ) ^ (gap / 8) * (n : ℝ) ^ (gap / 8) = (n : ℝ) ^ (gap / 4) := by
            rw [← Real.rpow_add hnpos]; congr 1; ring
          calc Real.log (n : ℝ) ^ 3 * (d' : ℝ) ^ 6
              ≤ ((1 / (gap / 24)) ^ 3 * (n : ℝ) ^ (gap / 8)) *
                  ((ε / (gap / 24)) ^ 3 * (n : ℝ) ^ (gap / 8)) := hmul
            _ = ((1 / (gap / 24)) ^ 3 * (ε / (gap / 24)) ^ 3) *
                  ((n : ℝ) ^ (gap / 8) * (n : ℝ) ^ (gap / 8)) := by ring
            _ = ((1 / (gap / 24)) ^ 3 * (ε / (gap / 24)) ^ 3) * (n : ℝ) ^ (gap / 4) := by rw [hsp]
        have hsp2 : (n : ℝ) ^ (gap / 2) = (n : ℝ) ^ (gap / 4) * (n : ℝ) ^ (gap / 4) := by
          rw [← Real.rpow_add hnpos]; congr 1; ring
        rw [hsp2]
        calc 256 * Real.log (n : ℝ) ^ 3 * (d' : ℝ) ^ 6
            = 256 * (Real.log (n : ℝ) ^ 3 * (d' : ℝ) ^ 6) := by ring
          _ ≤ 256 * (((1 / (gap / 24)) ^ 3 * (ε / (gap / 24)) ^ 3) * (n : ℝ) ^ (gap / 4)) := by
              gcongr
          _ = (256 * (1 / (gap / 24)) ^ 3 * (ε / (gap / 24)) ^ 3) * (n : ℝ) ^ (gap / 4) := by ring
          _ ≤ (n : ℝ) ^ (gap / 4) * (n : ℝ) ^ (gap / 4) :=
              mul_le_mul_of_nonneg_right hvar_ev (Real.rpow_nonneg hnpos.le _)
      simp only [V₀]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 64 * Real.log (n : ℝ) ^ 3)]
      have hstep1 : ((s : ℝ) * (d' : ℝ) ^ 4 + (d' : ℝ)) * (d' : ℝ) ^ 2 / 4 *
          (64 * Real.log (n : ℝ) ^ 3) ≤
          (4 * (n : ℝ) ^ (1 - 3 * gap / 4)) * (256 * Real.log (n : ℝ) ^ 3 * (d' : ℝ) ^ 6) / 8 := by
        have h0 : ((s : ℝ) * (d' : ℝ) ^ 4 + (d' : ℝ)) * (d' : ℝ) ^ 2 ≤
            2 * (s : ℝ) * (d' : ℝ) ^ 6 := by
          have hsum : (s : ℝ) * (d' : ℝ) ^ 4 + (d' : ℝ) ≤ 2 * ((s : ℝ) * (d' : ℝ) ^ 4) := by
            linarith only [hd'_le_s]
          have hmul := mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ (d' : ℝ) ^ 2)
          have heq : 2 * ((s : ℝ) * (d' : ℝ) ^ 4) * (d' : ℝ) ^ 2 =
              2 * (s : ℝ) * (d' : ℝ) ^ 6 := by ring
          linarith only [hmul, heq]
        have h1 : 2 * (s : ℝ) * (d' : ℝ) ^ 6 ≤
            2 * (4 * (n : ℝ) ^ (1 - 3 * gap / 4)) * (d' : ℝ) ^ 6 := by
          have hmul := mul_le_mul_of_nonneg_right hs_le (by positivity : (0 : ℝ) ≤ (d' : ℝ) ^ 6)
          linarith only [hmul]
        have hcomb : ((s : ℝ) * (d' : ℝ) ^ 4 + (d' : ℝ)) * (d' : ℝ) ^ 2 ≤
            8 * (n : ℝ) ^ (1 - 3 * gap / 4) * (d' : ℝ) ^ 6 := by linarith only [h0, h1]
        have hmul := mul_le_mul_of_nonneg_right hcomb
          (by positivity : (0 : ℝ) ≤ 16 * Real.log (n : ℝ) ^ 3)
        have heq1 : ((s : ℝ) * (d' : ℝ) ^ 4 + (d' : ℝ)) * (d' : ℝ) ^ 2 / 4 *
            (64 * Real.log (n : ℝ) ^ 3) =
            ((s : ℝ) * (d' : ℝ) ^ 4 + (d' : ℝ)) * (d' : ℝ) ^ 2 * (16 * Real.log (n : ℝ) ^ 3) := by
          ring
        have heq2 : (8 * (n : ℝ) ^ (1 - 3 * gap / 4) * (d' : ℝ) ^ 6) *
            (16 * Real.log (n : ℝ) ^ 3) =
            (4 * (n : ℝ) ^ (1 - 3 * gap / 4)) *
              (256 * Real.log (n : ℝ) ^ 3 * (d' : ℝ) ^ 6) / 8 := by ring
        linarith only [hmul, heq1, heq2]
      have hstep2 : (4 * (n : ℝ) ^ (1 -
        3 * gap / 4)) * (256 * Real.log (n : ℝ) ^ 3 * (d' : ℝ) ^ 6) / 8 ≤
          (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hprod_bd
          (by positivity : (0 : ℝ) ≤ (4 * (n : ℝ) ^ (1 - 3 * gap / 4)) / 8)
        have hsp : (n : ℝ) ^ (1 - 3 * gap / 4) * (n : ℝ) ^ (gap / 2) =
            (n : ℝ) ^ (1 - gap / 4) := by rw [← Real.rpow_add hnpos]; congr 1; ring
        have hle_n : (n : ℝ) ^ (1 - gap / 4) ≤ (n : ℝ) := by
          conv_rhs => rw [← Real.rpow_one (n : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hgap])
        have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (1 - gap / 4) := Real.rpow_nonneg hnpos.le _
        have heq1 : (4 * (n : ℝ) ^ (1 - 3 * gap / 4)) *
            (256 * Real.log (n : ℝ) ^ 3 * (d' : ℝ) ^ 6) / 8 =
            (4 * (n : ℝ) ^ (1 - 3 * gap / 4)) / 8 *
              (256 * Real.log (n : ℝ) ^ 3 * (d' : ℝ) ^ 6) := by ring
        have heq2 : (4 * (n : ℝ) ^ (1 - 3 * gap / 4)) / 8 * (n : ℝ) ^ (gap / 2) =
            (1 / 2 : ℝ) * (n : ℝ) ^ (1 - gap / 4) := by rw [← hsp]; ring
        linarith only [hmul, hle_n, hnn, heq1, heq2]
      linarith only [hstep1, hstep2]
    -- Lower bound μ = s * 2^(-(d'^2)) ≥ 2 * n^(1 - 7*gap/8) ≥ 2 * n^(3*c)
    have h2pow_ge : (n : ℝ) ^ (-(gap / 8)) ≤ ((2 : ℝ) ^ (d' ^ 2))⁻¹ := by
      rw [← Real.rpow_natCast (2 : ℝ) (d' ^ 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg,
        Real.rpow_def_of_pos hnpos]
      apply Real.exp_le_exp.mpr
      have h1 : ((d' ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ (gap / 8) * Real.log (n : ℝ) := by
        push_cast
        calc (d' : ℝ) ^ 2 * Real.log 2
            ≤ (ε * Real.log (n : ℝ)) * Real.log 2 := by gcongr
          _ = (ε * Real.log 2) * Real.log (n : ℝ) := by ring
          _ = (gap / 8) * Real.log (n : ℝ) := by rw [hεlog2]
      linarith only [h1,
        show Real.log (n : ℝ) * -(gap / 8) = -((gap / 8) * Real.log (n : ℝ)) by ring,
        show -(Real.log 2 * ((d' ^ 2 : ℕ) : ℝ)) = -(((d' ^ 2 : ℕ) : ℝ) * Real.log 2) by ring]
    set μ : ℝ := (s : ℝ) * ((2 : ℝ) ^ (d' ^ 2))⁻¹
    have hmu_rpow : 2 * (n : ℝ) ^ (1 - 7 * gap / 8) ≤ μ := by
      have hsp : (n : ℝ) ^ (1 - 7 * gap / 8) =
        (n : ℝ) ^ (1 - 3 * gap / 4) * (n : ℝ) ^ (-(gap / 8)) := by
        rw [← Real.rpow_add hnpos]; congr 1; ring
      rw [hsp, ← mul_assoc]
      exact mul_le_mul hs_ge h2pow_ge (Real.rpow_nonneg hnpos.le _) (by positivity)
    have hmu_ge4 : 4 ≤ μ := by linarith only [hmu_rpow, hs_big]
    have hmu_3c : 2 * (n : ℝ) ^ (3 * c) ≤ μ := by
      have hle : (n : ℝ) ^ (3 * c) ≤ (n : ℝ) ^ (1 - 7 * gap / 8) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by simp only [gap]; linarith only [hc1])
      linarith only [hmu_rpow, hle]
    -- Apply explicit high-variance lower bound!
    have hexpl := tvd_ge_of_high_var_explicit f useParity hf' hd'_ge1 hp hodd hdp hs_ge4
      hvar_lt hmu_ge4
    dsimp only at hexpl
    -- Bound the 3 error terms cleanly
    -- 1. exp(-μ / 8) ≤ 1 / log n
    have herr_ch : Real.exp (-μ / 8) ≤ 1 / Real.log (n : ℝ) := by
      have harg : (1 / 4 : ℝ) * (n : ℝ) ^ (3 * c) ≤ μ / 8 := by linarith only [hmu_3c]
      have h1 : Real.exp (-μ / 8) ≤ Real.exp (-((1 / 4 : ℝ) * (n : ℝ) ^ (3 * c))) := by
        apply Real.exp_le_exp.mpr; linarith only [harg]
      refine h1.trans ((real_exp_neg_le_inv (by positivity)).trans ?_)
      rw [div_le_div_iff₀ (by positivity) hlog_pos, one_mul, one_mul]
      have hlog_bd := real_log_le_rpow_div hnpos (by positivity : 0 < 3 * c / 2)
      have hsp : (n : ℝ) ^ (3 * c) = (n : ℝ) ^ (3 * c / 2) * (n : ℝ) ^ (3 * c / 2) := by
        rw [← Real.rpow_add hnpos]; congr 1; ring
      have hpos : 0 < (n : ℝ) ^ (3 * c / 2) := Real.rpow_pos_of_pos hnpos _
      rw [hsp]
      have hstep := mul_le_mul_of_nonneg_left hexp_ev hpos.le
      calc Real.log (n : ℝ) ≤ (n : ℝ) ^ (3 * c / 2) / (3 * c / 2) := hlog_bd
        _ = (1 / 8 : ℝ) * ((n : ℝ) ^ (3 * c / 2) * (8 / (3 * c / 2))) := by ring
        _ ≤ (1 / 8 : ℝ) * ((n : ℝ) ^ (3 * c / 2) * (n : ℝ) ^ (3 * c / 2)) := by
            linarith only [hstep]
        _ ≤ (1 / 4 : ℝ) * ((n : ℝ) ^ (3 * c / 2) * (n : ℝ) ^ (3 * c / 2)) := by
            have hnn : 0 ≤ (n : ℝ) ^ (3 * c / 2) * (n : ℝ) ^ (3 * c / 2) := by positivity
            linarith only [hnn]
    -- 2. (1 + 2 d') / p ≤ ((1 + 2 ε) / (c₁ * (c/2)²)) / log n
    have herr1 : (1 + 2 * (d' : ℝ)) / (p : ℝ) ≤
        ((1 + 2 * ε) / (c₁ * (c / 2) ^ 2)) / Real.log (n : ℝ) := by
      have hd'_le_sq : (d' : ℝ) ≤ (d' : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'_ge1
        nlinarith only [h1]
      have hlog_sq : Real.log (n : ℝ) ^ 2 ≤ (n : ℝ) ^ c / (c / 2) ^ 2 := by
        have h1 := real_log_le_rpow_div hnpos (by positivity : 0 < c / 2)
        have h2 := pow_le_pow_left₀ hlog_pos.le h1 2
        rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (c / 2)) 2, ← Real.rpow_mul hnpos.le] at h2
        have hexp : c / 2 * ((2 : ℕ) : ℝ) = c := by push_cast; ring
        rw [hexp] at h2; exact h2
      have hnum : 1 + 2 * (d' : ℝ) ≤ (1 + 2 * ε) * Real.log (n : ℝ) := by
        linarith only [hlog_ge1, hd'_le_sq, hd'_sq]
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      rw [div_le_div_iff₀ hp_pos hlog_pos]
      have hmul1 : (1 + 2 * (d' : ℝ)) * Real.log (n : ℝ) ≤ (1 + 2 * ε) * Real.log (n : ℝ) ^ 2 := by
        have h := mul_le_mul_of_nonneg_right hnum hlog_pos.le
        linarith only [h, show (1 + 2 * ε) * Real.log (n : ℝ) * Real.log (n : ℝ) =
          (1 + 2 * ε) * Real.log (n : ℝ) ^ 2 by ring]
      have hmul2 : (1 + 2 * ε) * Real.log (n : ℝ) ^ 2 ≤
          (1 + 2 * ε) * ((n : ℝ) ^ c / (c / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hlog_sq (by positivity)
      have hrhs : (1 + 2 * ε) * ((n : ℝ) ^ c / (c / 2) ^ 2) =
          ((1 + 2 * ε) / (c₁ * (c / 2) ^ 2)) * (c₁ * (n : ℝ) ^ c) := by
        field_simp [ne_of_gt hc₁, ne_of_gt hc0]
      have hmul3 := mul_le_mul_of_nonneg_left hpc1
        (by positivity : 0 ≤ (1 + 2 * ε) / (c₁ * (c / 2) ^ 2))
      linarith only [hmul1, hmul2, hrhs, hmul3]
    -- 3. √p * exp(-(ceil(μ/2)/2 - 1) / p²) ≤ Kexp / log n
    have herr2 : Real.sqrt p * Real.exp (-(((Nat.ceil (μ / 2) / 2 - 1 : ℕ) : ℝ)) / (p : ℝ) ^ 2) ≤
        Kexp / Real.log (n : ℝ) := by
      have hceil_ge : (n : ℝ) ^ (3 * c) ≤ (Nat.ceil (μ / 2) : ℝ) :=
        (by linarith only [hmu_3c] : (n : ℝ) ^ (3 * c) ≤ μ / 2).trans (Nat.le_ceil _)
      have hsub_ge : (n : ℝ) ^ (3 * c) / 8 ≤ ((Nat.ceil (μ / 2) / 2 - 1 : ℕ) : ℝ) := by
        have hdiv : (Nat.ceil (μ / 2) : ℝ) - 1 ≤ 2 * ((Nat.ceil (μ / 2) / 2 : ℕ) : ℝ) := by
          have h := Nat.div_add_mod (Nat.ceil (μ / 2)) 2
          have hmod : Nat.ceil (μ / 2) % 2 ≤ 1 := by omega
          have hR : 2 * ((Nat.ceil (μ / 2) / 2 : ℕ) : ℝ) + ((Nat.ceil (μ / 2) % 2 : ℕ) : ℝ) =
              (Nat.ceil (μ / 2) : ℝ) := by exact_mod_cast h
          have hmodR : ((Nat.ceil (μ / 2) % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hmod
          linarith only [hR, hmodR]
        have h1le : 1 ≤ Nat.ceil (μ / 2) / 2 := by
          have h2R : (2 : ℝ) ≤ (Nat.ceil (μ / 2) : ℝ) := by
            linarith only [hmu_ge4, Nat.le_ceil (μ / 2)]
          have h2N : 2 ≤ Nat.ceil (μ / 2) := by exact_mod_cast h2R
          omega
        rw [Nat.cast_sub h1le, Nat.cast_one]
        linarith only [hceil_ge, hdiv, hn3c]
      set y : ℝ := (n : ℝ) ^ c / (8 * c₂ ^ 2)
      have hy_pos : 0 < y := by positivity
      have hexp_arg : y ≤ ((Nat.ceil (μ / 2) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2 := by
        have hp2 : (p : ℝ) ^ 2 ≤ c₂ ^ 2 * (n : ℝ) ^ (2 * c) := by
          have h1 := pow_le_pow_left₀ (Nat.cast_nonneg p) hpc2 2
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ c) 2, ← Real.rpow_mul hnpos.le] at h1
          have hexp : c * ((2 : ℕ) : ℝ) = 2 * c := by push_cast; ring
          rw [hexp] at h1; exact h1
        have hsp : (n : ℝ) ^ (3 * c) = (n : ℝ) ^ c * (n : ℝ) ^ (2 * c) := by
          rw [← Real.rpow_add hnpos]; congr 1; ring
        have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by have := hp.pos; positivity
        rw [le_div_iff₀ hp2_pos]
        calc y * (p : ℝ) ^ 2
            ≤ y * (c₂ ^ 2 * (n : ℝ) ^ (2 * c)) := mul_le_mul_of_nonneg_left hp2 hy_pos.le
          _ = (n : ℝ) ^ (3 * c) / 8 := by simp only [y, hsp]; field_simp [ne_of_gt hc₂_pos]
          _ ≤ _ := hsub_ge
      have hexp_bd : Real.exp (-(((Nat.ceil (μ / 2) / 2 - 1 : ℕ) : ℝ)) / (p : ℝ) ^ 2) ≤
          (Nat.factorial k : ℝ) * (8 * c₂ ^ 2) ^ k / (n : ℝ) ^ 2 := by
        have h1 : Real.exp (-(((Nat.ceil (μ / 2) / 2 - 1 : ℕ) : ℝ)) / (p : ℝ) ^ 2) ≤
            Real.exp (-y) := by
          apply Real.exp_le_exp.mpr; rw [neg_div]; linarith only [hexp_arg]
        refine h1.trans ((real_exp_neg_le_factorial_div_pow hy_pos k).trans ?_)
        have hyk : y ^ k = (n : ℝ) ^ ((k : ℝ) * c) / (8 * c₂ ^ 2) ^ k := by
          simp only [y, div_pow, ← Real.rpow_natCast ((n : ℝ) ^ c) k, ← Real.rpow_mul hnpos.le]
          ring_nf
        rw [hyk, div_div_eq_mul_div]
        have hn2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ ((k : ℝ) * c) := by
          rw [← Real.rpow_natCast (n : ℝ) 2]
          exact Real.rpow_le_rpow_of_exponent_le hn1 (by exact_mod_cast hk_ge)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hn2
      have hsqrt_le : Real.sqrt p ≤ Real.sqrt c₂ * (n : ℝ) := by
        have hp_le_n2 : (p : ℝ) ≤ c₂ * (n : ℝ) ^ 2 := by
          have hna : (n : ℝ) ^ c ≤ (n : ℝ) ^ 2 := by
            rw [← Real.rpow_natCast (n : ℝ) 2]
            exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num; linarith only [hc1])
          exact hpc2.trans (mul_le_mul_of_nonneg_left hna hc₂_pos.le)
        calc Real.sqrt p ≤ Real.sqrt (c₂ * (n : ℝ) ^ 2) := Real.sqrt_le_sqrt hp_le_n2
          _ = Real.sqrt c₂ * Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_mul hc₂_pos.le _
          _ = Real.sqrt c₂ * (n : ℝ) := by rw [Real.sqrt_sq hnpos.le]
      have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
        (Real.log_le_sub_one_of_pos hnpos).trans (by linarith only)
      calc Real.sqrt p * Real.exp (-(((Nat.ceil (μ / 2) / 2 - 1 : ℕ) : ℝ)) / (p : ℝ) ^ 2)
          ≤ (Real.sqrt c₂ * (n : ℝ)) *
              ((Nat.factorial k : ℝ) * (8 * c₂ ^ 2) ^ k / (n : ℝ) ^ 2) :=
            mul_le_mul hsqrt_le hexp_bd (Real.exp_pos _).le (by positivity)
        _ = Kexp / (n : ℝ) := by simp only [Kexp]; field_simp [ne_of_gt hnpos]
        _ ≤ Kexp / Real.log (n : ℝ) := div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le_n
    -- Combine: (1 - e_ch) * (1/2 - e_1 - e_2) ≥ 1/2 - e_ch - e_1 - e_2 ≥ 1/2 - C / log n
    set E₁ : ℝ := (1 + 2 * (d' : ℝ)) / (p : ℝ) +
        Real.sqrt p * Real.exp (-(((Nat.ceil (μ / 2) / 2 - 1 : ℕ) : ℝ)) / (p : ℝ) ^ 2)
    have hE₁_nn : 0 ≤ E₁ := by positivity
    have hech_nn : 0 ≤ Real.exp (-μ / 8) := (Real.exp_pos _).le
    have hech_le1 : Real.exp (-μ / 8) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hmu_ge4])
    have hprod_ge : 1 / 2 - Real.exp (-μ / 8) - E₁ ≤ (1 - Real.exp (-μ / 8)) * (1 / 2 - E₁) := by
      nlinarith only [hE₁_nn, hech_nn, hech_le1]
    have hCsplit : C / Real.log (n : ℝ) =
        4 / Real.log (n : ℝ) + ((1 + 2 * ε) / (c₁ * (c / 2) ^ 2)) / Real.log (n : ℝ) +
          Kexp / Real.log (n : ℝ) := by simp only [C]; ring
    have h1_le4 : 1 / Real.log (n : ℝ) ≤ 4 / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hlog_pos.le
    have hE₁_eq : (1 / 2 : ℝ) - (1 + 2 * (d' : ℝ)) / (p : ℝ) -
        Real.sqrt p * Real.exp (-(((Nat.ceil (μ / 2) / 2 - 1 : ℕ) : ℝ)) / (p : ℝ) ^ 2) =
        1 / 2 - E₁ := by simp only [E₁]; ring
    rw [hE₁_eq] at hexpl
    have hE₁_bd : E₁ ≤ ((1 + 2 * ε) / (c₁ * (c / 2) ^ 2)) / Real.log (n : ℝ) +
        Kexp / Real.log (n : ℝ) := by
      simp only [E₁]; linarith only [herr1, herr2]
    linarith only [hexpl, hprod_ge, herr_ch, hE₁_bd, hCsplit, h1_le4]

/-- Theorem B.1 (`thm:mm-lb-bounded-fanout`): for any `c ∈ (0, 1/3)` and prime `p = Θ(n^c)`,
every `d`-bilocal function `f : {0, 1}^ℓ → {0, 1}^{n + 1}` (with arbitrary unlimited input
length `ℓ : ℕ`) and `d ≤ (ε log n)^{1/2}` has TVD at least `1/2 - O(1 / log n)` from
`(X, majmod_p(X))`. -/
theorem thm_mm_lb_bounded_fanout {c c₁ c₂ : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 3)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ ε > 0, ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : ℕ, Nat.Prime p →
      c₁ * (n : ℝ) ^ c ≤ (p : ℝ) → (p : ℝ) ≤ c₂ * (n : ℝ) ^ c →
      ∀ ℓ d : ℕ, (d : ℝ) ^ 2 ≤ ε * Real.log (n : ℝ) →
      ∀ f : (Fin ℓ → Bool) → Fin (n + 1) → Bool, IsBilocallyBounded d f →
        (1 / 2 : ℝ) - C / Real.log (n : ℝ) ≤
          tvd ((uniformOfFintype (Fin ℓ → Bool)).map f) (targetDist (majmod p)) := by
  obtain ⟨ε, hε, C, hC, N₀, hmain⟩ := thm_bounded_fanout_aux hc0 hc1 hc₁ hc₂ false
  refine ⟨ε, hε, C, hC, N₀, fun n hn p hp h1 h2 ℓ d hd f hf => ?_⟩
  have hfun : (fun x : Fin n → Bool => xor (mmMod p (hammingWeight x))
      (if false then parity x else false)) = majmod p := by
    funext x; simp [majmod_eq]
  rw [← hfun]
  exact hmain n hn p hp h1 h2 ℓ d hd f hf

/-- Parity variant of Theorem B.1: the same `1/2 - O(1 / log n)` TVD lower bound holds against
`(X, majmod_p(X) ⊕ parity(X))` for every `d`-bilocal function with unlimited input length `ℓ`. -/
theorem thm_mm_parity_lb_bounded_fanout {c c₁ c₂ : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 3)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ ε > 0, ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : ℕ, Nat.Prime p →
      c₁ * (n : ℝ) ^ c ≤ (p : ℝ) → (p : ℝ) ≤ c₂ * (n : ℝ) ^ c →
      ∀ ℓ d : ℕ, (d : ℝ) ^ 2 ≤ ε * Real.log (n : ℝ) →
      ∀ f : (Fin ℓ → Bool) → Fin (n + 1) → Bool, IsBilocallyBounded d f →
        (1 / 2 : ℝ) - C / Real.log (n : ℝ) ≤
          tvd ((uniformOfFintype (Fin ℓ → Bool)).map f) (targetDist (majmodParity p)) := by
  obtain ⟨ε, hε, C, hC, N₀, hmain⟩ := thm_bounded_fanout_aux hc0 hc1 hc₁ hc₂ true
  refine ⟨ε, hε, C, hC, N₀, fun n hn p hp h1 h2 ℓ d hd f hf => ?_⟩
  have hfun : (fun x : Fin n → Bool => xor (mmMod p (hammingWeight x))
      (if true then parity x else false)) = majmodParity p := by
    funext x; simp [majmodParity_eq, majmod_eq]
  rw [← hfun]
  exact hmain n hn p hp h1 h2 ℓ d hd f hf

end

end Papers.arxiv_2301_00995

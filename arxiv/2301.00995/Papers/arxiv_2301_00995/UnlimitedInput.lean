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

public import Papers.arxiv_2301_00995.ClassicalGHZ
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
# Appendix B: Lower bounds for unlimited-input, bounded-fan-out classical circuits

This module formalizes Appendix B (`apx:unlimited-input`) of `arXiv:2301.00995`:
* `influence`: Boolean/real-valued coordinate influence `Inf_i(g) = Pr_u[g(u) ≠ g(u^i)]`.
* `claim_subset_hw_unfixed` (Claim B.2): if any subset `S` of `|S| ≥ 3` output bits has constant
  Hamming weight, then `TVD(f(U), (X, h(X))) ≥ 5/8` for every Boolean function `h` (proved via
  Pascal's inequality `choose k c / 2^k ≤ 3/8` for all `k ≥ 3`).
* `counterexample_claim_high_inf_set`: compiling counterexample showing that prohibiting constant
  3-element output sums alone does not force positive influence on the total Hamming weight `|z|`.
* `efron_stein_bool`: elementary Efron-Stein variance inequality for functions on `{0, 1}^ℓ`.
* `thm_mm_lb_bounded_fanout` (Theorem B.1) and `thm_mm_parity_lb_bounded_fanout`: unconditional
  `1/2 - O(1 / log n)` TVD lower bounds against `(X, majmod_p(X))` and
  `(X, majmod_p(X) ⊕ parity(X))` for any `d`-bilocal function (`IsBilocallyBounded d f`) with
  unlimited input length `ℓ` and `d ≤ (ε log n)^{1/2}`, proved via an unconditional
  Chebyshev / Efron-Stein variance dichotomy + independent high-influence packing + Chernoff +
  `lem_MMP_of_sum_explicit`.
-/

namespace Papers.arxiv_2301_00995

public section

open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open scoped Cslib.Probability.PMF

/-! ### Coordinate influence and 2-neighborhoods -/

/-- Influence of input coordinate `i : Fin ℓ` on a function `g : (Fin ℓ → Bool) → α`:
`Inf_i(g) = Pr_{u ~ Unif({0,1}^ℓ)}[g(u) ≠ g(u^i)]`. -/
@[expose] noncomputable def influence {ℓ : ℕ} {α : Type*} (g : (Fin ℓ → Bool) → α)
    (i : Fin ℓ) : ℝ :=
  ((2 : ℝ) ^ ℓ)⁻¹ *
    ((@Finset.filter _ (fun u : Fin ℓ → Bool => g u ≠ g (Function.update u i (!u i)))
      (Classical.decPred _) Finset.univ).card : ℝ)

theorem influence_eq {ℓ : ℕ} {α : Type*} (g : (Fin ℓ → Bool) → α) (i : Fin ℓ)
    [DecidablePred fun u : Fin ℓ → Bool => g u ≠ g (Function.update u i (!u i))] :
    influence g i =
      ((2 : ℝ) ^ ℓ)⁻¹ *
        ((Finset.univ.filter fun u : Fin ℓ → Bool =>
          g u ≠ g (Function.update u i (!u i))).card : ℝ) := by
  unfold influence
  congr 3
  ext u
  simp

theorem influence_nonneg {ℓ : ℕ} {α : Type*} (g : (Fin ℓ → Bool) → α) (i : Fin ℓ) :
    0 ≤ influence g i := by
  unfold influence; positivity

theorem influence_le_one {ℓ : ℕ} {α : Type*} (g : (Fin ℓ → Bool) → α) (i : Fin ℓ) :
    influence g i ≤ 1 := by
  classical
  rw [influence_eq]
  have hle : ((Finset.univ.filter fun u : Fin ℓ → Bool =>
      g u ≠ g (Function.update u i (!u i))).card : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    have h1 : (Finset.univ.filter fun u : Fin ℓ → Bool =>
        g u ≠ g (Function.update u i (!u i))).card ≤ (Finset.univ : Finset (Fin ℓ → Bool)).card :=
      Finset.card_le_univ _
    have h2 : (Finset.univ : Finset (Fin ℓ → Bool)).card = 2 ^ ℓ := by
      simp [Fintype.card_bool]
    exact_mod_cast h1.trans_eq h2
  calc ((2 : ℝ) ^ ℓ)⁻¹ * _ ≤ ((2 : ℝ) ^ ℓ)⁻¹ * (2 : ℝ) ^ ℓ :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)

/-- Distance-2 input neighborhood `N^2(i)` of an input coordinate `i : Fin ℓ` through the first
`n` output coordinates: all inputs sharing a first-`n` output neighbor with `i`, plus `i`. -/
@[expose] noncomputable def inputNbhd2 {ℓ n : ℕ} (f : (Fin ℓ → Bool) → Fin (n + 1) → Bool)
    (i : Fin ℓ) : Finset (Fin ℓ) :=
  insert i ((depOutputsX f i).biUnion fun j => depInputs f j.castSucc)

theorem mem_inputNbhd2_self {ℓ n : ℕ} (f : (Fin ℓ → Bool) → Fin (n + 1) → Bool) (i : Fin ℓ) :
    i ∈ inputNbhd2 f i := Finset.mem_insert_self i _

theorem card_inputNbhd2_le {ℓ n d : ℕ} {f : (Fin ℓ → Bool) → Fin (n + 1) → Bool}
    (hf : IsBilocallyBounded d f) (hd : 1 ≤ d) (i : Fin ℓ) :
    (inputNbhd2 f i).card ≤ d ^ 2 := by
  by_cases hne : (depOutputsX f i).Nonempty
  · obtain ⟨j₀, hj₀⟩ := hne
    have hi_in : i ∈ (depOutputsX f i).biUnion fun j => depInputs f j.castSucc :=
      Finset.mem_biUnion.mpr ⟨j₀, hj₀, (mem_depOutputsX_iff f i j₀).mp hj₀⟩
    have heq : inputNbhd2 f i = (depOutputsX f i).biUnion fun j => depInputs f j.castSucc :=
      Finset.insert_eq_of_mem hi_in
    rw [heq]
    calc ((depOutputsX f i).biUnion fun j => depInputs f j.castSucc).card
        ≤ ∑ j ∈ depOutputsX f i, (depInputs f j.castSucc).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ depOutputsX f i, d := Finset.sum_le_sum fun j _ => hf.1 j.castSucc
      _ = (depOutputsX f i).card * d := by simp
      _ ≤ d * d := by
          have hc : (depOutputsX f i).card ≤ d := by
            have hle : (depOutputsX f i).card ≤ (depOutputs f i).card := by
              refine Finset.card_le_card_of_injOn Fin.castSucc ?_ ?_
              · intro j hj
                rw [Finset.mem_coe, mem_depOutputs_iff]
                exact (mem_depOutputsX_iff f i j).mp hj
              · intro a _ b _ h; exact Fin.castSucc_inj.mp h
            exact hle.trans (hf.2 i)
          exact Nat.mul_le_mul_right d hc
      _ = d ^ 2 := (sq d).symm
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hcard : (inputNbhd2 f i).card = 1 := by
      simp [inputNbhd2, hne]
    rw [hcard]
    nlinarith

/-! ### Central binomial bounds and Claim B.2 (`claim:subset-hw-unfixed`) -/

/-- For all `k ≥ 3` and every `c : ℕ`, `8 * Nat.choose k c ≤ 3 * 2 ^ k`. -/
theorem eight_mul_choose_le_three_mul_two_pow {k : ℕ} (hk : 3 ≤ k) (c : ℕ) :
    8 * Nat.choose k c ≤ 3 * 2 ^ k := by
  induction k, hk using Nat.le_induction generalizing c with
  | base =>
    match c with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | c + 4 => simp [Nat.choose_eq_zero_of_lt (by omega : 3 < c + 4)]
  | succ k hk ih =>
    cases c with
    | zero =>
      simp only [Nat.choose_zero_right, mul_one]
      have : 8 ≤ 2 ^ (k + 1) := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    | succ c =>
      rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, mul_add, pow_succ]
      have h1 := ih c
      have h2 := ih (c + 1)
      omega

/-- Elementary bound `(n + 1) * (Nat.choose n k)^2 ≤ 4^n` for ALL `n, k : ℕ`. -/
theorem succ_mul_choose_sq_le_four_pow (n k : ℕ) :
    (n + 1) * (Nat.choose n k) ^ 2 ≤ 4 ^ n := by
  have hmid : ∀ m : ℕ, (2 * m + 1) * (Nat.choose (2 * m) m) ^ 2 ≤ 4 ^ (2 * m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hrel : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) =
          (4 * m + 2) * Nat.choose (2 * m) m := by
        have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
          rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
          congr 1; omega
        rw [show 2 * (m + 1) = 2 * m + 2 by omega]
        have hstep1 : (m + 1) * Nat.choose (2 * m + 2) (m + 1) =
            (2 * m + 2) * Nat.choose (2 * m + 1) m := by
          have h := Nat.add_one_mul_choose_eq (2 * m + 1) m
          linarith
        have hstep2 : (m + 1) * Nat.choose (2 * m + 1) (m + 1) =
            (2 * m + 1) * Nat.choose (2 * m) m := by
          have h := Nat.add_one_mul_choose_eq (2 * m) m
          linarith
        rw [hsym] at hstep2
        have hcomb : (m + 1) * ((m + 1) * Nat.choose (2 * m + 2) (m + 1)) =
            (m + 1) * ((4 * m + 2) * Nat.choose (2 * m) m) := by
          calc (m + 1) * ((m + 1) * Nat.choose (2 * m + 2) (m + 1))
              = (m + 1) * ((2 * m + 2) * Nat.choose (2 * m + 1) m) := by rw [hstep1]
            _ = (2 * m + 2) * ((m + 1) * Nat.choose (2 * m + 1) m) := by ring
            _ = (2 * m + 2) * ((2 * m + 1) * Nat.choose (2 * m) m) := by rw [hstep2]
            _ = (m + 1) * ((4 * m + 2) * Nat.choose (2 * m) m) := by ring
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) hcomb
      have hsq : (m + 1) ^ 2 * ((2 * (m + 1) + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2) ≤
          (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) := by
        have hlhs : (m + 1) ^ 2 * ((2 * (m + 1) + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2) =
            (2 * m + 3) * ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 := by ring
        rw [hlhs, hrel, mul_pow]
        have hpoly : (2 * m + 3) * (4 * m + 2) ^ 2 ≤ 16 * (m + 1) ^ 2 * (2 * m + 1) := by
          nlinarith
        calc (2 * m + 3) * ((4 * m + 2) ^ 2 * (Nat.choose (2 * m) m) ^ 2)
            = ((2 * m + 3) * (4 * m + 2) ^ 2) * (Nat.choose (2 * m) m) ^ 2 := by ring
          _ ≤ (16 * (m + 1) ^ 2 * (2 * m + 1)) * (Nat.choose (2 * m) m) ^ 2 :=
              Nat.mul_le_mul_right _ hpoly
          _ = 16 * (m + 1) ^ 2 * ((2 * m + 1) * (Nat.choose (2 * m) m) ^ 2) := by ring
          _ ≤ 16 * (m + 1) ^ 2 * 4 ^ (2 * m) := Nat.mul_le_mul_left _ ih
          _ = (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) := by
              rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
      exact Nat.le_of_mul_le_mul_left hsq (by positivity)
  have hle_mid : Nat.choose n k ≤ Nat.choose n (n / 2) := Nat.choose_le_middle k n
  have hsq_le : (Nat.choose n k) ^ 2 ≤ (Nat.choose n (n / 2)) ^ 2 := Nat.pow_le_pow_left hle_mid 2
  refine (Nat.mul_le_mul_left (n + 1) hsq_le).trans ?_
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simpa [Nat.mul_div_right m (by norm_num : 0 < 2)] using hmid m
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    have h2d : 2 * Nat.choose (2 * m + 1) m = Nat.choose (2 * (m + 1)) (m + 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ]
      have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
        rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
        congr 1; omega
      rw [hsym]; omega
    have h4 : 4 * ((2 * m + 1 + 1) * (Nat.choose (2 * m + 1) m) ^ 2) ≤ 4 * 4 ^ (2 * m + 1) := by
      have hlhs : 4 * ((2 * m + 1 + 1) * (Nat.choose (2 * m + 1) m) ^ 2) =
          (2 * m + 2) * (2 * Nat.choose (2 * m + 1) m) ^ 2 := by ring
      rw [hlhs, h2d]
      calc (2 * m + 2) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2
          ≤ (2 * (m + 1) + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 :=
            Nat.mul_le_mul_right _ (by omega)
        _ ≤ 4 ^ (2 * (m + 1)) := hmid (m + 1)
        _ = 4 * 4 ^ (2 * m + 1) := by
            rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left h4 (by norm_num)

/-- Real-valued central binomial bound: `C(n, k) / 2^n ≤ 1 / √(n + 1)` for all `n, k : ℕ`. -/
theorem choose_div_two_pow_le_inv_sqrt (n k : ℕ) :
    (Nat.choose n k : ℝ) / (2 : ℝ) ^ n ≤ 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
  have hsq : ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
    have h := succ_mul_choose_sq_le_four_pow n k
    have hR : (((n + 1) * (Nat.choose n k) ^ 2 : ℕ) : ℝ) ≤ ((4 ^ n : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at hR ⊢
    have h4 : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4] at hR
    linarith
  have hsqrt_pos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_div_iff₀ h2pos hsqrt_pos, one_mul]
  have hsq2 : ((Nat.choose n k : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
    linarith
  exact le_of_sq_le_sq hsq2 h2pos.le

/-- Claim B.2 (`claim:subset-hw-unfixed`): if there exists a subset `S ⊆ Fin n` of size
`|S| ≥ 3` whose output Hamming weight `∑_{j ∈ S} f(u)_j` is constant across all inputs `u`,
then `TVD(f(U), (X, h(X))) ≥ 5 / 8` for every Boolean function `h : {0, 1}^n → {0, 1}`. -/
theorem claim_subset_hw_unfixed {ℓ n : ℕ} (f : (Fin ℓ → Bool) → Fin (n + 1) → Bool)
    (h : (Fin n → Bool) → Bool) (S : Finset (Fin n)) (hS : 3 ≤ S.card) (c : ℕ)
    (hconst : ∀ u : Fin ℓ → Bool, ∑ j ∈ S, (f u j.castSucc).toNat = c) :
    (5 / 8 : ℝ) ≤ tvd ((uniformOfFintype (Fin ℓ → Bool)).map f) (targetDist h) := by
  classical
  let T : Finset (Fin (n + 1) → Bool) :=
    Finset.univ.filter fun z => ∑ j ∈ S, (z j.castSucc).toNat = c
  -- Pr[f(U) ∈ T] = 1
  have hpT : ∑ z ∈ T, ((uniformOfFintype (Fin ℓ → Bool)).map f z).toReal = 1 := by
    rw [← Cslib.Probability.PMF.sum_toReal ((uniformOfFintype (Fin ℓ → Bool)).map f)]
    refine Finset.sum_subset (Finset.subset_univ T) fun z _ hz => ?_
    have hz' : z ∉ ((uniformOfFintype (Fin ℓ → Bool)).map f).support := by
      intro hmem
      rw [PMF.mem_support_map_iff] at hmem
      obtain ⟨u, _, rfl⟩ := hmem
      exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconst u⟩)
    rw [(PMF.apply_eq_zero_iff _ z).mpr hz', ENNReal.toReal_zero]
  -- Pr[targetDist h ∈ T] = C(|S|, c) / 2^|S| ≤ 3/8
  let TX : Finset (Fin n → Bool) := Finset.univ.filter fun x => ∑ j ∈ S, (x j).toNat = c
  have hTX_card : TX.card = 2 ^ (n - S.card) * Nat.choose S.card c := by
    let eqS := Equiv.piEquivPiSubtypeProd (fun j : Fin n => j ∈ S) (fun _ => Bool)
    let TXin : Finset ({j : Fin n // j ∈ S} → Bool) :=
      Finset.univ.filter fun xS => ∑ j : {j : Fin n // j ∈ S}, (xS j).toNat = c
    have hbij : TX.card =
        (TXin ×ˢ (Finset.univ : Finset ({j : Fin n // j ∉ S} → Bool))).card := by
      refine Finset.card_bij (fun x _ => eqS x) ?_ (fun _ _ _ _ heq => eqS.injective heq) ?_
      · intro x hx
        simp only [Finset.mem_product, Finset.mem_univ, and_true, TXin, Finset.mem_filter, true_and]
        have hsum : ∑ j : {j : Fin n // j ∈ S}, ((eqS x).1 j).toNat =
            ∑ j ∈ S, (x j).toNat := by
          rw [← Finset.sum_attach S]; rfl
        rw [hsum]
        exact (Finset.mem_filter.mp hx).2
      · intro p hp
        refine ⟨eqS.symm p, ?_, eqS.apply_symm_apply p⟩
        simp only [TX, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsum : ∑ j ∈ S, (eqS.symm p j).toNat =
            ∑ j : {j : Fin n // j ∈ S}, (p.1 j).toNat := by
          rw [← Finset.sum_attach S]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [eqS, Equiv.piEquivPiSubtypeProd, j.2]
        rw [hsum]
        exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    rw [hbij, Finset.card_product, Finset.card_univ]
    have hcomp : Fintype.card ({j : Fin n // j ∉ S} → Bool) = 2 ^ (n - S.card) := by
      have hc : Fintype.card {j : Fin n // j ∉ S} = n - S.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      simp [Fintype.card_bool, hc]
    have hin : TXin.card = Nat.choose S.card c := by
      let eSub : ({j : Fin n // j ∈ S} → Bool) ≃ Finset {j : Fin n // j ∈ S} :=
        { toFun := fun v => Finset.univ.filter fun j => v j = true
          invFun := fun A j => decide (j ∈ A)
          left_inv := fun v => by funext j; cases hv : v j <;> simp [hv]
          right_inv := fun A => by ext j; simp }
      have hcard_eq : TXin.card = (Finset.powersetCard c
          (Finset.univ : Finset {j : Fin n // j ∈ S})).card := by
        refine Finset.card_bij (fun v _ => eSub v) ?_ (fun _ _ _ _ heq => eSub.injective heq) ?_
        · intro v hv
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          have hc : (eSub v).card = ∑ j : {j : Fin n // j ∈ S}, (v j).toNat := by
            simp only [eSub, Equiv.coe_fn_mk, Finset.card_filter]
            refine Finset.sum_congr rfl fun j _ => by cases v j <;> simp
          rw [hc]
          exact (Finset.mem_filter.mp hv).2
        · intro A hA
          refine ⟨eSub.symm A, ?_, eSub.apply_symm_apply A⟩
          simp only [TXin, Finset.mem_filter, Finset.mem_univ, true_and]
          have hc : ∑ j : {j : Fin n // j ∈ S}, (eSub.symm A j).toNat = A.card := by
            simp only [eSub, Equiv.coe_fn_symm_mk]
            have h1 : ∑ j : {j : Fin n // j ∈ S}, (decide (j ∈ A)).toNat =
                (Finset.univ.filter fun j => j ∈ A).card := by
              rw [Finset.card_filter]
              refine Finset.sum_congr rfl fun j _ => by by_cases hj : j ∈ A <;> simp [hj]
            have h2 : (Finset.univ.filter fun j : {j : Fin n // j ∈ S} => j ∈ A) = A := by
              ext j; simp
            rw [h1, h2]
          rw [hc]
          exact (Finset.mem_powersetCard.mp hA).2
      rw [hcard_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]
    rw [hcomp, hin, mul_comm]
  have hqT : ∑ z ∈ T, (targetDist h z).toReal ≤ 3 / 8 := by
    have hsum : ∑ z ∈ T, (targetDist h z).toReal = (TX.card : ℝ) / (2 : ℝ) ^ n := by
      have hT_eq : T = Finset.univ.filter (· ∈ T) := by ext z; simp
      rw [hT_eq, Finset.sum_filter]
      let eSnoc : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun z => (Fin.init z, z (Fin.last n))
          left_inv := fun ⟨x, b⟩ => Prod.ext (by simp) (by simp)
          right_inv := fun z => Fin.snoc_init_self z }
      rw [← Equiv.sum_comp eSnoc, Fintype.sum_prod_type]
      have hinner : ∀ x : Fin n → Bool,
          ∑ b : Bool, (if Fin.snoc x b ∈ T then (targetDist h (Fin.snoc x b)).toReal else 0) =
            if x ∈ TX then ((2 : ℝ) ^ n)⁻¹ else 0 := by
        intro x
        by_cases hx : x ∈ TX
        · simp only [hx, ↓reduceIte]
          rw [Finset.sum_eq_single (h x)]
          · simp only [T, TX, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.snoc_castSucc] at hx ⊢
            simp [hx, targetDist_apply, Fin.snoc_last, Fin.init_snoc, inv_pow]
          · intro b _ hb
            simp [targetDist_apply, Fin.snoc_last, Fin.init_snoc, hb]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        · simp only [hx, ↓reduceIte]
          refine Finset.sum_eq_zero fun b _ => ?_
          simp only [T, TX, Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_castSucc] at hx ⊢
          simp [hx]
      simp_rw [eSnoc, Equiv.coe_fn_mk, hinner, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [hsum, hTX_card]
    have hSle : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
    have h8 := eight_mul_choose_le_three_mul_two_pow hS c
    have h8R : 8 * (Nat.choose S.card c : ℝ) ≤ 3 * (2 : ℝ) ^ S.card := by exact_mod_cast h8
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - S.card) * (2 : ℝ) ^ S.card := by
      rw [← pow_add, Nat.sub_add_cancel hSle]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n), hpow]
    push_cast
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (n - S.card) := by positivity
    have hmul := mul_le_mul_of_nonneg_left h8R hpos
    linarith
  have hle := abs_prob_sub_le_tvd ((uniformOfFintype (Fin ℓ → Bool)).map f) (targetDist h) T
  have hge : (5 / 8 : ℝ) ≤ ∑ z ∈ T, ((uniformOfFintype (Fin ℓ → Bool)).map f z).toReal -
      ∑ z ∈ T, (targetDist h z).toReal := by linarith
  exact hge.trans ((le_abs_self _).trans hle)

/-! ### Compiling witness: why prohibiting constant 3-sums alone does not force `Inf_i(|z|) > 0` -/

/-- The 4-input, 9-output (`n = 8`, `b = false`) bilocal gadget
`z_{2j} = u_j ∧ ¬u_{(j+1) % 4}`, `z_{2j+1} = u_j ∨ ¬u_{(j+1) % 4}`:
* `IsBilocallyBounded 4 gadgetFn`,
* NO 3-element subset of `Fin 8` has constant sum,
* yet the total Hamming weight `|z| = 4` is constant, so EVERY input `i` has `influence |z| i = 0`.
This exhibits the exact gap in the paper's `claim:high_inf_set` step ("`Inf_i(|f|_F) > 0` implies
`Inf_i(|f|) > 0`") and motivates our unconditional Efron-Stein proof below. -/
@[expose] def counterexampleGadget : (Fin 4 → Bool) → Fin 9 → Bool := fun u idx =>
  if h : idx.1 < 8 then
    let j : Fin 4 := ⟨idx.1 / 2, by omega⟩
    let jNext : Fin 4 := ⟨(idx.1 / 2 + 1) % 4, Nat.mod_lt _ (by omega)⟩
    if idx.1 % 2 = 0 then u j && !u jNext else u j || !u jNext
  else false

/-- Compiling witness showing that `counterexampleGadget` is `4`-bilocal, has no constant 3-sum,
yet has constant total Hamming weight `4` (hence `influence = 0` for every input coordinate). -/
theorem counterexample_claim_high_inf_set :
    IsBilocallyBounded 4 counterexampleGadget ∧
    (∀ S : Finset (Fin 8), S.card = 3 →
      ∃ u₁ u₂ : Fin 4 → Bool,
        ∑ j ∈ S, (counterexampleGadget u₁ j.castSucc).toNat ≠
          ∑ j ∈ S, (counterexampleGadget u₂ j.castSucc).toNat) ∧
    (∀ u : Fin 4 → Bool, hammingWeight (Fin.init (counterexampleGadget u)) = 4) ∧
    (∀ i : Fin 4, influence (fun u => hammingWeight (Fin.init (counterexampleGadget u))) i =
      0) := by
  have hhw : ∀ u : Fin 4 → Bool, hammingWeight (Fin.init (counterexampleGadget u)) = 4 := by
    decide
  refine ⟨⟨?_, ?_⟩, ?_, hhw, ?_⟩
  · intro j
    exact (Finset.card_le_univ (depInputs counterexampleGadget j)).trans_eq (Fintype.card_fin 4)
  · intro i
    let nbrs : Finset (Fin 9) :=
      {⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩,
       ⟨2 * ((i.1 + 3) % 4), by omega⟩, ⟨2 * ((i.1 + 3) % 4) + 1, by omega⟩}
    have hsub : depOutputs counterexampleGadget i ⊆ nbrs := by
      intro o ho
      rw [mem_depOutputs_iff, mem_depInputs_iff] at ho
      obtain ⟨u, hu⟩ := ho
      by_contra hnot
      apply hu
      unfold counterexampleGadget
      by_cases h8 : o.1 < 8
      · simp only [h8, ↓reduceDIte]
        have h1 : (⟨o.1 / 2, by omega⟩ : Fin 4) ≠ i := by
          intro heq
          have hv : o.1 / 2 = i.1 := congrArg Fin.val heq
          apply hnot
          have hmod : o.1 % 2 = 0 ∨ o.1 % 2 = 1 := by omega
          rcases hmod with h0 | h1
          · have ho_eq : o = ⟨2 * i.1, by omega⟩ := Fin.ext (by dsimp only; omega)
            simp [nbrs, ho_eq]
          · have ho_eq : o = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            simp [nbrs, ho_eq]
        have h2 : (⟨(o.1 / 2 + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) ≠ i := by
          intro heq
          have hv : (o.1 / 2 + 1) % 4 = i.1 := congrArg Fin.val heq
          have hdiv : o.1 / 2 = (i.1 + 3) % 4 := by omega
          apply hnot
          have hmod : o.1 % 2 = 0 ∨ o.1 % 2 = 1 := by omega
          rcases hmod with h0 | h1
          · have ho_eq : o = ⟨2 * ((i.1 + 3) % 4), by omega⟩ := Fin.ext (by dsimp only; omega)
            simp [nbrs, ho_eq]
          · have ho_eq : o = ⟨2 * ((i.1 + 3) % 4) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            simp [nbrs, ho_eq]
        rw [Function.update_of_ne h1, Function.update_of_ne h2]
      · simp [h8]
    calc (depOutputs counterexampleGadget i).card ≤ nbrs.card := Finset.card_le_card hsub
      _ ≤ 4 := by
          have hc1 := Finset.card_insert_le (⟨2 * i.1, by omega⟩ : Fin 9)
            {⟨2 * i.1 + 1, by omega⟩, ⟨2 * ((i.1 + 3) % 4), by omega⟩,
             ⟨2 * ((i.1 + 3) % 4) + 1, by omega⟩}
          have hc2 := Finset.card_insert_le (⟨2 * i.1 + 1, by omega⟩ : Fin 9)
            {⟨2 * ((i.1 + 3) % 4), by omega⟩, ⟨2 * ((i.1 + 3) % 4) + 1, by omega⟩}
          have hc3 := Finset.card_insert_le (⟨2 * ((i.1 + 3) % 4), by omega⟩ : Fin 9)
            {⟨2 * ((i.1 + 3) % 4) + 1, by omega⟩}
          have hc4 : ({⟨2 * ((i.1 + 3) % 4) + 1, by omega⟩} : Finset (Fin 9)).card = 1 := by simp
          dsimp only [nbrs]
          omega
  · intro S hS
    have hex : ∃ a b c : Fin 8, a < b ∧ b < c ∧ S = {a, b, c} := by
      have hlen : (S.sort (· ≤ ·)).length = 3 := by rw [Finset.length_sort]; exact hS
      rcases hsort : S.sort (· ≤ ·) with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩
      · simp [hsort] at hlen
      · simp [hsort] at hlen
      · simp [hsort] at hlen
      · have hp : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
        have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
        rw [hsort] at hp hnd
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, List.nodup_cons, not_or] at hp hnd
        refine ⟨x, y, z, lt_of_le_of_ne hp.1.1 hnd.1.1, lt_of_le_of_ne hp.2.1 hnd.2.1, ?_⟩
        ext w
        rw [← Finset.mem_sort (· ≤ ·), hsort]
        simp
      · simp [hsort] at hlen
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := hex
    have hdec : ∀ (a b c : Fin 8), a < b → b < c →
        ∃ u : Fin 4 → Bool,
          (counterexampleGadget (fun _ => false) a.castSucc).toNat +
          (counterexampleGadget (fun _ => false) b.castSucc).toNat +
          (counterexampleGadget (fun _ => false) c.castSucc).toNat ≠
          (counterexampleGadget u a.castSucc).toNat +
          (counterexampleGadget u b.castSucc).toNat +
          (counterexampleGadget u c.castSucc).toNat := by
      decide
    obtain ⟨u, hu⟩ := hdec a b c hab hbc
    refine ⟨fun _ => false, u, ?_⟩
    have hab' : a ≠ b := ne_of_lt hab
    have hac' : a ≠ c := ne_of_lt (lt_trans hab hbc)
    have hbc' : b ≠ c := ne_of_lt hbc
    simp only [Finset.sum_insert (by simp [hab', hac'] : a ∉ ({b, c} : Finset (Fin 8))),
      Finset.sum_insert (by simp [hbc'] : b ∉ ({c} : Finset (Fin 8))),
      Finset.sum_singleton]
    omega
  · intro i
    unfold influence
    have hempty : (Finset.univ.filter fun u : Fin 4 → Bool =>
        hammingWeight (Fin.init (counterexampleGadget u)) ≠
        hammingWeight (Fin.init (counterexampleGadget (Function.update u i (!u i))))) = ∅ := by
      ext u; simp [hhw]
    simp [hempty]

/-! ### Elementary Efron-Stein inequality on `{0, 1}^ℓ` -/

/-- Mean of a real-valued function on `{0, 1}^ℓ` under the uniform distribution. -/
@[expose] noncomputable def boolMean {ℓ : ℕ} (H : (Fin ℓ → Bool) → ℝ) : ℝ :=
  ((2 : ℝ) ^ ℓ)⁻¹ * ∑ u : Fin ℓ → Bool, H u

/-- Variance of a real-valued function on `{0, 1}^ℓ` under the uniform distribution. -/
@[expose] noncomputable def boolVar {ℓ : ℕ} (H : (Fin ℓ → Bool) → ℝ) : ℝ :=
  ((2 : ℝ) ^ ℓ)⁻¹ * ∑ u : Fin ℓ → Bool, (H u - boolMean H) ^ 2

/-- Efron-Stein inequality on the Boolean hypercube `{0, 1}^ℓ`:
`Var(H) ≤ (1 / 4) * ∑_{i : Fin ℓ} E_u[(H(u) - H(u^i))^2]`. -/
theorem efron_stein_bool : ∀ {ℓ : ℕ} (H : (Fin ℓ → Bool) → ℝ),
    boolVar H ≤ (1 / 4 : ℝ) * ∑ i : Fin ℓ,
      ((2 : ℝ) ^ ℓ)⁻¹ * ∑ u : Fin ℓ → Bool, (H u - H (Function.update u i (!u i))) ^ 2
  | 0, H => by
    unfold boolVar boolMean
    have huniq : ∀ u : Fin 0 → Bool, u = Fin.elim0 := fun u => funext fun i => i.elim0
    simp [Finset.univ_unique, huniq]
  | ℓ + 1, H => by
    let g : (Fin ℓ → Bool) → ℝ := fun v => (H (Fin.cons false v) + H (Fin.cons true v)) / 2
    let δ : (Fin ℓ → Bool) → ℝ := fun v => (H (Fin.cons true v) - H (Fin.cons false v)) / 2
    let eCons : Bool × (Fin ℓ → Bool) ≃ (Fin (ℓ + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun u => (u 0, Fin.tail u)
        left_inv := fun ⟨b, v⟩ => Prod.ext rfl (by funext i; rfl)
        right_inv := fun u => Fin.cons_self_tail u }
    have hmean_eq : boolMean H = boolMean g := by
      unfold boolMean
      rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type_right]
      have hinner : ∀ v : Fin ℓ → Bool,
          ∑ b : Bool, H (Fin.cons b v) = 2 * g v := fun v => by
        rw [Fintype.sum_bool]; simp only [g]; ring
      simp_rw [eCons, Equiv.coe_fn_mk, hinner, ← Finset.mul_sum, pow_succ, mul_inv]
      ring
    have hvar_split : boolVar H = boolVar g + ((2 : ℝ) ^ ℓ)⁻¹ * ∑ v : Fin ℓ → Bool, (δ v) ^ 2 := by
      unfold boolVar
      rw [hmean_eq, ← Equiv.sum_comp eCons, Fintype.sum_prod_type_right]
      have hinner : ∀ v : Fin ℓ → Bool,
          ∑ b : Bool, (H (Fin.cons b v) - boolMean g) ^ 2 =
            2 * ((g v - boolMean g) ^ 2 + (δ v) ^ 2) := fun v => by
        rw [Fintype.sum_bool]; simp only [g, δ]; ring
      simp_rw [eCons, Equiv.coe_fn_mk, hinner, ← Finset.mul_sum, Finset.sum_add_distrib,
        pow_succ, mul_inv]
      ring
    -- Term i = 0 matches E[δ^2]
    have hterm0 : (1 / 4 : ℝ) * (((2 : ℝ) ^ (ℓ + 1))⁻¹ *
        ∑ u : Fin (ℓ + 1) → Bool, (H u - H (Function.update u 0 (!u 0))) ^ 2) =
        ((2 : ℝ) ^ ℓ)⁻¹ * ∑ v : Fin ℓ → Bool, (δ v) ^ 2 := by
      rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type_right]
      have hinner : ∀ v : Fin ℓ → Bool,
          ∑ b : Bool, (H (Fin.cons (α := fun _ => Bool) b v) -
            H (Function.update (Fin.cons (α := fun _ => Bool) b v) 0
              (!(Fin.cons (α := fun _ => Bool) b v 0)))) ^ 2 =
            8 * (δ v) ^ 2 := fun v => by
        rw [Fintype.sum_bool]
        have huF : Function.update (Fin.cons (α := fun _ => Bool) false v) 0 true =
            Fin.cons (α := fun _ => Bool) true v := by
          funext j; refine Fin.cases (by simp) (fun k => by simp) j
        have huT : Function.update (Fin.cons (α := fun _ => Bool) true v) 0 false =
            Fin.cons (α := fun _ => Bool) false v := by
          funext j; refine Fin.cases (by simp) (fun k => by simp) j
        simp only [Fin.cons_zero, Bool.not_false, Bool.not_true, huF, huT, δ]
        ring
      simp_rw [eCons, Equiv.coe_fn_mk, hinner, ← Finset.mul_sum, pow_succ, mul_inv]
      ring
    -- Term i.succ dominates (g v - g (update v i (!v i)))^2
    have hterm_succ : ∀ i : Fin ℓ,
        ((2 : ℝ) ^ ℓ)⁻¹ * ∑ v : Fin ℓ → Bool, (g v - g (Function.update v i (!v i))) ^ 2 ≤
        ((2 : ℝ) ^ (ℓ + 1))⁻¹ *
          ∑ u : Fin (ℓ + 1) → Bool, (H u - H (Function.update u i.succ (!u i.succ))) ^ 2 := by
      intro i
      rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type_right]
      have hpt : ∀ v : Fin ℓ → Bool,
          2 * (g v - g (Function.update v i (!v i))) ^ 2 ≤
            ∑ b : Bool, (H (Fin.cons (α := fun _ => Bool) b v) -
              H (Function.update (Fin.cons (α := fun _ => Bool) b v) i.succ
                (!(Fin.cons (α := fun _ => Bool) b v i.succ)))) ^ 2 := by
        intro v
        rw [Fintype.sum_bool]
        have hu : ∀ b : Bool,
            Function.update (Fin.cons (α := fun _ => Bool) b v) i.succ (!v i) =
              Fin.cons (α := fun _ => Bool) b (Function.update v i (!v i)) := fun b => by
          funext j
          refine Fin.cases
            (by simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]) (fun k => ?_) j
          by_cases hk : k = i
          · subst hk; simp
          · simp [hk, Fin.succ_inj]
        simp only [Fin.cons_succ, hu, g]
        nlinarith [sq_nonneg ((H (Fin.cons false v) -
          H (Fin.cons false (Function.update v i (!v i)))) -
          (H (Fin.cons true v) - H (Fin.cons true (Function.update v i (!v i)))))]
      calc ((2 : ℝ) ^ ℓ)⁻¹ * ∑ v : Fin ℓ → Bool, (g v - g (Function.update v i (!v i))) ^ 2
          = ((2 : ℝ) ^ (ℓ + 1))⁻¹ *
              ∑ v : Fin ℓ → Bool, 2 * (g v - g (Function.update v i (!v i))) ^ 2 := by
            rw [← Finset.mul_sum, pow_succ, mul_inv]; ring
        _ ≤ ((2 : ℝ) ^ (ℓ + 1))⁻¹ * ∑ v : Fin ℓ → Bool, ∑ b : Bool,
              (H (Fin.cons (α := fun _ => Bool) b v) -
                H (Function.update (Fin.cons (α := fun _ => Bool) b v) i.succ
                  (!(Fin.cons (α := fun _ => Bool) b v i.succ)))) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => hpt v) (by positivity)
    have hih := efron_stein_bool g
    rw [hvar_split, Fin.sum_univ_succ, mul_add, hterm0]
    have hsum_le : ∑ i : Fin ℓ, ((2 : ℝ) ^ ℓ)⁻¹ *
          ∑ v : Fin ℓ → Bool, (g v - g (Function.update v i (!v i))) ^ 2 ≤
        ∑ i : Fin ℓ, ((2 : ℝ) ^ (ℓ + 1))⁻¹ *
          ∑ u : Fin (ℓ + 1) → Bool, (H u - H (Function.update u i.succ (!u i.succ))) ^ 2 :=
      Finset.sum_le_sum fun i _ => hterm_succ i
    linarith

/-! ### Case 1: Low-variance Chebyshev bound against `(X, h(X))` -/

/-- If `Var(|f(U)_X|) ≤ V`, then for any radius `R > 0`,
`TVD(f(U), (X, h(X))) ≥ 1 - V / R^2 - (2 R + 1) / √(n + 1)`. -/
theorem tvd_ge_of_low_var {ℓ n : ℕ} (f : (Fin ℓ → Bool) → Fin (n + 1) → Bool)
    (h : (Fin n → Bool) → Bool) {R : ℝ} (hR : 0 < R) :
    1 - boolVar (fun u => (hammingWeight (Fin.init (f u)) : ℝ)) / R ^ 2 -
        (2 * R + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
      tvd ((uniformOfFintype (Fin ℓ → Bool)).map f) (targetDist h) := by
  classical
  let H : (Fin ℓ → Bool) → ℝ := fun u => (hammingWeight (Fin.init (f u)) : ℝ)
  set μ : ℝ := boolMean H
  let T : Finset (Fin (n + 1) → Bool) :=
    Finset.univ.filter fun z => |(hammingWeight (Fin.init z) : ℝ) - μ| ≤ R
  -- Chebyshev lower bound: Pr[f(U) ∈ T] ≥ 1 - Var(H) / R²
  have hpT : 1 - boolVar H / R ^ 2 ≤
      ∑ z ∈ T, ((uniformOfFintype (Fin ℓ → Bool)).map f z).toReal := by
    have hmap : ∑ z ∈ T, ((uniformOfFintype (Fin ℓ → Bool)).map f z).toReal =
        ((2 : ℝ) ^ ℓ)⁻¹ * ((Finset.univ.filter fun u : Fin ℓ → Bool => f u ∈ T).card : ℝ) := by
      have h1 : ∑ z ∈ T, ((uniformOfFintype (Fin ℓ → Bool)).map f z).toReal =
          ∑ z : Fin (n + 1) → Bool,
            ((uniformOfFintype (Fin ℓ →
              Bool)).map f z).toReal * (if z ∈ T then (1 : ℝ) else 0) := by
        have hT_eq : T = Finset.univ.filter (· ∈ T) := by ext z; simp
        conv_lhs => rw [hT_eq, Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      rw [h1, sum_map_mul_toReal]
      simp only [uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        ENNReal.toReal_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
        mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hmap]
    let Bad : Finset (Fin ℓ → Bool) := Finset.univ.filter fun u => f u ∉ T
    have hcompl : (Finset.univ.filter fun u : Fin ℓ → Bool => f u ∈ T).card + Bad.card = 2 ^ ℓ := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin ℓ → Bool))) (p := fun u => f u ∈ T)
      simpa [Bad, Fintype.card_bool] using h1
    have hcomplR : (((Finset.univ.filter fun u : Fin ℓ → Bool => f u ∈ T).card : ℝ)) =
        (2 : ℝ) ^ ℓ - (Bad.card : ℝ) := by
      have hR : (((Finset.univ.filter fun u : Fin ℓ → Bool => f u ∈ T).card : ℝ)) +
          (Bad.card : ℝ) = (2 : ℝ) ^ ℓ := by exact_mod_cast hcompl
      linarith
    rw [hcomplR, mul_sub, inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ ℓ ≠ 0)]
    have hmarkov : ((2 : ℝ) ^ ℓ)⁻¹ * (Bad.card : ℝ) ≤ boolVar H / R ^ 2 := by
      rw [le_div_iff₀ (by positivity : 0 < R ^ 2)]
      have hsum_le : (Bad.card : ℝ) * R ^ 2 ≤ ∑ u : Fin ℓ → Bool, (H u - μ) ^ 2 := by
        calc (Bad.card : ℝ) * R ^ 2
            = ∑ _u ∈ Bad, R ^ 2 := by simp
          _ ≤ ∑ u ∈ Bad, (H u - μ) ^ 2 := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hgt : R < |H u - μ| := by
                have := (Finset.mem_filter.mp hu).2
                simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
                exact this
              have hsq := pow_le_pow_left₀ hR.le hgt.le 2
              simpa [sq_abs] using hsq
          _ ≤ ∑ u : Fin ℓ → Bool, (H u - μ) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun u => sq_nonneg _
      unfold boolVar
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    linarith
  -- Upper bound Pr[targetDist h ∈ T] ≤ (2 R + 1) / √(n + 1)
  have hqT : ∑ z ∈ T, (targetDist h z).toReal ≤ (2 * R + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    let TX : Finset (Fin n → Bool) :=
      Finset.univ.filter fun x => |(hammingWeight x : ℝ) - μ| ≤ R
    have hsum : ∑ z ∈ T, (targetDist h z).toReal = (TX.card : ℝ) / (2 : ℝ) ^ n := by
      have hT_eq : T = Finset.univ.filter (· ∈ T) := by ext z; simp
      rw [hT_eq, Finset.sum_filter]
      let eSnoc : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun z => (Fin.init z, z (Fin.last n))
          left_inv := fun ⟨x, b⟩ => Prod.ext (by simp) (by simp)
          right_inv := fun z => Fin.snoc_init_self z }
      rw [← Equiv.sum_comp eSnoc, Fintype.sum_prod_type]
      have hinner : ∀ x : Fin n → Bool,
          ∑ b : Bool, (if Fin.snoc x b ∈ T then (targetDist h (Fin.snoc x b)).toReal else 0) =
            if x ∈ TX then ((2 : ℝ) ^ n)⁻¹ else 0 := by
        intro x
        by_cases hx : x ∈ TX
        · simp only [hx, ↓reduceIte]
          rw [Finset.sum_eq_single (h x)]
          · simp only [T, TX, Finset.mem_filter, Finset.mem_univ, true_and, Fin.init_snoc] at hx ⊢
            simp [hx, targetDist_apply, Fin.snoc_last, inv_pow]
          · intro b _ hb; simp [targetDist_apply, Fin.snoc_last, Fin.init_snoc, hb]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        · simp only [hx, ↓reduceIte]
          refine Finset.sum_eq_zero fun b _ => ?_
          simp only [T, TX, Finset.mem_filter, Finset.mem_univ, true_and, Fin.init_snoc] at hx ⊢
          simp [hx]
      simp_rw [eSnoc, Equiv.coe_fn_mk, hinner, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [hsum]
    -- Partition TX by Hamming weight k ∈ KSet
    let KSet : Finset ℕ := (Finset.range (n + 1)).filter fun k => |(k : ℝ) - μ| ≤ R
    have hK_card : (KSet.card : ℝ) ≤ 2 * R + 1 := by
      by_cases hne : KSet.Nonempty
      · let kMin := KSet.min' hne
        let kMax := KSet.max' hne
        have hsub : KSet ⊆ Finset.Icc kMin kMax := fun k hk =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le KSet k hk, Finset.le_max' KSet k hk⟩
        have hmin_le : kMin ≤ kMax := Finset.min'_le KSet kMax (Finset.max'_mem KSet hne)
        have hle_Icc : KSet.card ≤ kMax - kMin + 1 := by
          have := Finset.card_le_card hsub
          rw [Nat.card_Icc] at this
          omega
        have h1 : |(kMin : ℝ) - μ| ≤ R := (Finset.mem_filter.mp (Finset.min'_mem KSet hne)).2
        have h2 : |(kMax : ℝ) - μ| ≤ R := (Finset.mem_filter.mp (Finset.max'_mem KSet hne)).2
        have hdiff : ((kMax - kMin : ℕ) : ℝ) ≤ 2 * R := by
          rw [Nat.cast_sub hmin_le]
          linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
        have hcR : (KSet.card : ℝ) ≤ ((kMax - kMin : ℕ) : ℝ) + 1 := by exact_mod_cast hle_Icc
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp only [hne, Finset.card_empty, Nat.cast_zero]; linarith
    have hTX_le : TX.card ≤ ∑ k ∈ KSet, Nat.choose n k := by
      have hsub : TX ⊆ KSet.biUnion fun k =>
          Finset.univ.filter fun x : Fin n → Bool => hammingWeight x = k := by
        intro x hx
        refine Finset.mem_biUnion.mpr ⟨hammingWeight x, ?_,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, (Finset.mem_filter.mp hx).2⟩
        have hle : hammingWeight x ≤ n := by
          calc hammingWeight x ≤ ∑ _i : Fin n, 1 :=
                Finset.sum_le_sum fun i _ => by cases x i <;> decide
            _ = n := by simp
        omega
      have hlayer : ∀ k : ℕ, (Finset.univ.filter fun x : Fin n → Bool => hammingWeight x = k).card =
          Nat.choose n k := by
        intro k
        let eSub : (Fin n → Bool) ≃ Finset (Fin n) :=
          { toFun := fun v => Finset.univ.filter fun j => v j = true
            invFun := fun A j => decide (j ∈ A)
            left_inv := fun v => by funext j; cases hv : v j <;> simp [hv]
            right_inv := fun A => by ext j; simp }
        have heq : (Finset.univ.filter fun x : Fin n → Bool => hammingWeight x = k).card =
            (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
          refine Finset.card_bij (fun x _ => eSub x) ?_ (fun _ _ _ _ h => eSub.injective h) ?_
          · intro x hx
            rw [Finset.mem_powersetCard]
            refine ⟨Finset.subset_univ _, ?_⟩
            have hc : (eSub x).card = hammingWeight x := by
              simp only [eSub, Equiv.coe_fn_mk, Finset.card_filter, hammingWeight_eq]
              refine Finset.sum_congr rfl fun j _ => by cases x j <;> simp
            rw [hc]; exact (Finset.mem_filter.mp hx).2
          · intro A hA
            refine ⟨eSub.symm A, ?_, eSub.apply_symm_apply A⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hc : hammingWeight (eSub.symm A) = A.card := by
              simp only [hammingWeight_eq]
              simp only [eSub, Equiv.coe_fn_symm_mk]
              have h1 : ∑ j : Fin n, (decide (j ∈ A)).toNat =
                  (Finset.univ.filter fun j => j ∈ A).card := by
                rw [Finset.card_filter]
                refine Finset.sum_congr rfl fun j _ => by by_cases hj : j ∈ A <;> simp [hj]
              have h2 : (Finset.univ.filter fun j : Fin n => j ∈ A) = A := by ext j; simp
              rw [h1, h2]
            rw [hc]; exact (Finset.mem_powersetCard.mp hA).2
        rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      calc TX.card ≤ (KSet.biUnion fun k =>
              Finset.univ.filter fun x : Fin n → Bool => hammingWeight x = k).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ k ∈ KSet, (Finset.univ.filter fun x : Fin n → Bool => hammingWeight x = k).card :=
            Finset.card_biUnion_le
        _ = ∑ k ∈ KSet, Nat.choose n k := Finset.sum_congr rfl fun k _ => hlayer k
    calc (TX.card : ℝ) / (2 : ℝ) ^ n
        ≤ (∑ k ∈ KSet, (Nat.choose n k : ℝ)) / (2 : ℝ) ^ n := by
          exact div_le_div_of_nonneg_right (by exact_mod_cast hTX_le) (by positivity)
      _ = ∑ k ∈ KSet, (Nat.choose n k : ℝ) / (2 : ℝ) ^ n := Finset.sum_div _ _ _
      _ ≤ ∑ _k ∈ KSet, (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun k _ => choose_div_two_pow_le_inv_sqrt n k
      _ = (KSet.card : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ (2 * R + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hK_card (Real.sqrt_nonneg _)
  have hle := abs_prob_sub_le_tvd ((uniformOfFintype (Fin ℓ → Bool)).map f) (targetDist h) T
  have hge : 1 - boolVar H / R ^ 2 - (2 * R + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
      ∑ z ∈ T, ((uniformOfFintype (Fin ℓ → Bool)).map f z).toReal -
      ∑ z ∈ T, (targetDist h z).toReal := by linarith
  exact hge.trans ((le_abs_self _).trans hle)

/-! ### Case 2: High-variance independent high-influence packing + Chernoff +
  `lem_MMP_of_sum_explicit` -/

/-- If `f` is `d`-bilocal (`d ≥ 1`) and `i : Fin ℓ` has positive influence on `|f(u)_X|`, then
`influence |f_X| i ≥ 2^{-(d^2)}`. -/
theorem influence_hw_ge_of_pos {ℓ n d : ℕ} (f : (Fin ℓ → Bool) → Fin (n + 1) → Bool)
    (hf : IsBilocallyBounded d f) (hd : 1 ≤ d) (i : Fin ℓ)
    (hpos : 0 < influence (fun u => hammingWeight (Fin.init (f u))) i) :
    ((2 : ℝ) ^ (d ^ 2))⁻¹ ≤ influence (fun u => hammingWeight (Fin.init (f u))) i := by
  classical
  let H : (Fin ℓ → Bool) → ℕ := fun u => hammingWeight (Fin.init (f u))
  let S : Finset (Fin ℓ) := inputNbhd2 f i
  have hS_card : S.card ≤ d ^ 2 := card_inputNbhd2_le hf hd i
  -- Whether H u ≠ H (update u i (!u i)) depends only on coordinates in S
  have hdep_S : ∀ u₁ u₂ : Fin ℓ → Bool, (∀ k ∈ S, u₁ k = u₂ k) →
      (H u₁ ≠ H (Function.update u₁ i (!u₁ i)) ↔ H u₂ ≠ H (Function.update u₂ i (!u₂ i))) := by
    intro u₁ u₂ hagree
    have hdiff_eq : ∀ u : Fin ℓ → Bool,
        (H u : ℤ) - (H (Function.update u i (!u i)) : ℤ) =
          ∑ j ∈ depOutputsX f i,
            (((f u j.castSucc).toNat : ℤ) -
              ((f (Function.update u i (!u i)) j.castSucc).toNat : ℤ)) := by
      intro u
      simp only [H, hammingWeight_eq, Fin.init, Nat.cast_sum, ← Finset.sum_sub_distrib]
      rw [← Finset.sum_add_sum_compl (depOutputsX f i)]
      have hzero : ∑ j ∈ (depOutputsX f i)ᶜ,
          (((f u j.castSucc).toNat : ℤ) -
            ((f (Function.update u i (!u i)) j.castSucc).toNat : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hnot : i ∉ depInputs f j.castSucc := by
          intro hm; exact Finset.mem_compl.mp hj ((mem_depOutputsX_iff f i j).mpr hm)
        have heq : f u j.castSucc = f (Function.update u i (!u i)) j.castSucc :=
          eq_of_agree_depInputs f j.castSucc fun k hk => by
            have hki : k ≠ i := fun h => hnot (h ▸ hk)
            rw [Function.update_of_ne hki]
        simp [heq]
      rw [hzero, add_zero]
    have h12 : (H u₁ : ℤ) - (H (Function.update u₁ i (!u₁ i)) : ℤ) =
        (H u₂ : ℤ) - (H (Function.update u₂ i (!u₂ i)) : ℤ) := by
      rw [hdiff_eq u₁, hdiff_eq u₂]
      refine Finset.sum_congr rfl fun j hj => ?_
      have heq1 : f u₁ j.castSucc = f u₂ j.castSucc :=
        eq_of_agree_depInputs f j.castSucc fun k hk =>
          hagree k (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, hj, hk⟩))
      have heq2 : f (Function.update u₁ i (!u₁ i)) j.castSucc =
          f (Function.update u₂ i (!u₂ i)) j.castSucc :=
        eq_of_agree_depInputs f j.castSucc fun k hk => by
          by_cases hki : k = i
          · subst hki; simp [hagree k (mem_inputNbhd2_self f k)]
          · simp [Function.update_of_ne hki,
              hagree k (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, hj, hk⟩))]
      rw [heq1, heq2]
    constructor <;> intro hne heq <;> apply hne <;> omega
  -- Extract one witness u₀ where H u₀ ≠ H (update u₀ i (!u₀ i))
  have hex : ∃ u₀ : Fin ℓ → Bool, H u₀ ≠ H (Function.update u₀ i (!u₀ i)) := by
    by_contra hall
    push Not at hall
    have hempty : (Finset.univ.filter fun u : Fin ℓ → Bool =>
        H u ≠ H (Function.update u i (!u i))) = ∅ := by
      ext u; simp [hall u]
    have h0 : influence H i = 0 := by unfold influence; simp [hempty]
    linarith
  obtain ⟨u₀, hu₀⟩ := hex
  -- Every u agreeing with u₀ on S is in the filter set, giving ≥ 2^(ℓ - |S|) witnesses
  let Good : Finset (Fin ℓ → Bool) := Finset.univ.filter fun u => ∀ k ∈ S, u k = u₀ k
  have hGood_sub : Good ⊆ Finset.univ.filter fun u => H u ≠ H (Function.update u i (!u i)) := by
    intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (hdep_S u u₀ (Finset.mem_filter.mp hu).2).mpr hu₀
  have hGood_card : Good.card = 2 ^ (ℓ - S.card) := by
    let eqS := Equiv.piEquivPiSubtypeProd (fun k : Fin ℓ => k ∈ S) (fun _ => Bool)
    have hbij : Good.card = Fintype.card ({k : Fin ℓ // k ∉ S} → Bool) := by
      refine Finset.card_bij (fun u _ => (eqS u).2) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro u₁ hu₁ u₂ hu₂ heq
        funext k
        by_cases hk : k ∈ S
        · rw [(Finset.mem_filter.mp hu₁).2 k hk, (Finset.mem_filter.mp hu₂).2 k hk]
        · exact congrFun heq ⟨k, hk⟩
      · intro v _
        refine ⟨eqS.symm (fun k => u₀ k.1, v), ?_, by simp [eqS]⟩
        simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
        intro k hk
        simp [eqS, Equiv.piEquivPiSubtypeProd, hk]
    rw [hbij]
    have hc : Fintype.card {k : Fin ℓ // k ∉ S} = ℓ - S.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    simp [Fintype.card_bool, hc]
  have hSle : S.card ≤ ℓ := (Finset.card_le_univ S).trans_eq (Fintype.card_fin ℓ)
  have hcard_ge : 2 ^ (ℓ - S.card) ≤
      (Finset.univ.filter fun u : Fin ℓ → Bool => H u ≠ H (Function.update u i (!u i))).card :=
    hGood_card ▸ Finset.card_le_card hGood_sub
  change ((2 : ℝ) ^ (d ^ 2))⁻¹ ≤ influence H i
  unfold influence
  have hpow : (2 : ℝ) ^ (ℓ - S.card) = (2 : ℝ) ^ ℓ * ((2 : ℝ) ^ S.card)⁻¹ := by
    have h1 : (2 : ℝ) ^ (ℓ - S.card) * (2 : ℝ) ^ S.card = (2 : ℝ) ^ ℓ := by
      rw [← pow_add, Nat.sub_add_cancel hSle]
    have hpos : (2 : ℝ) ^ S.card ≠ 0 := by positivity
    field_simp [hpos]; linarith
  calc ((2 : ℝ) ^ (d ^ 2))⁻¹
      ≤ ((2 : ℝ) ^ S.card)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hS_card)
    _ = ((2 : ℝ) ^ ℓ)⁻¹ * (2 : ℝ) ^ (ℓ - S.card) := by
        rw [hpow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    _ ≤ ((2 : ℝ) ^ ℓ)⁻¹ *
          ((Finset.univ.filter fun u : Fin ℓ → Bool =>
            H u ≠ H (Function.update u i (!u i))).card : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_ge) (by positivity)
    _ = _ := by
        congr 3; ext u; simp [H]

/-- Greedy packing of high-influence inputs with pairwise disjoint `inputNbhd2` avoiding
`depInputs f (Fin.last n)`: given any `A ⊆ Fin ℓ`, extracts `W ⊆ A` with pairwise disjoint
`inputNbhd2 f` and `|A| ≤ d ^ 4 * |W|`. -/
theorem greedy_pack_inputNbhd2 {ℓ n d : ℕ} (f : (Fin ℓ → Bool) → Fin (n + 1) → Bool)
    (hf : IsBilocallyBounded d f) (hd : 1 ≤ d) (A : Finset (Fin ℓ)) :
    ∃ W : Finset (Fin ℓ), W ⊆ A ∧
      (∀ i ∈ W, ∀ j ∈ W, i ≠ j → Disjoint (inputNbhd2 f i) (inputNbhd2 f j)) ∧
      A.card ≤ d ^ 4 * W.card := by
  classical
  -- Conflict relation: i and j conflict iff inputNbhd2 f i ∩ inputNbhd2 f j is nonempty
  let conflict (i : Fin ℓ) : Finset (Fin ℓ) :=
    Finset.univ.filter fun j => ¬ Disjoint (inputNbhd2 f i) (inputNbhd2 f j)
  have hconflict_card : ∀ i : Fin ℓ, (conflict i).card ≤ d ^ 4 := by
    intro i
    -- Each j ∈ conflict i lies in inputNbhd2 f k for some k ∈ inputNbhd2 f i
    have hsub : conflict i ⊆ (inputNbhd2 f i).biUnion fun k => inputNbhd2 f k := by
      intro j hj
      have hnd := (Finset.mem_filter.mp hj).2
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨k, hki, hkj⟩ := hnd
      refine Finset.mem_biUnion.mpr ⟨k, hki, ?_⟩
      -- inputNbhd2 is symmetric: k ∈ inputNbhd2 f j → j ∈ inputNbhd2 f k
      rcases Finset.mem_insert.mp hkj with rfl | hkj'
      · exact mem_inputNbhd2_self f k
      · obtain ⟨o, hoj, hko⟩ := Finset.mem_biUnion.mp hkj'
        refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨o, ?_, ?_⟩)
        · exact (mem_depOutputsX_iff f k o).mpr hko
        · exact (mem_depOutputsX_iff f j o).mp hoj
    calc (conflict i).card
        ≤ ((inputNbhd2 f i).biUnion fun k => inputNbhd2 f k).card := Finset.card_le_card hsub
      _ ≤ ∑ k ∈ inputNbhd2 f i, (inputNbhd2 f k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ inputNbhd2 f i, d ^ 2 := Finset.sum_le_sum fun k _ => card_inputNbhd2_le hf hd k
      _ = (inputNbhd2 f i).card * d ^ 2 := by simp
      _ ≤ d ^ 2 * d ^ 2 := Nat.mul_le_mul_right _ (card_inputNbhd2_le hf hd i)
      _ = d ^ 4 := by ring
  -- Strong induction on A.card
  suffices h : ∀ m : ℕ, ∀ B : Finset (Fin ℓ), B.card ≤ m →
      ∃ W : Finset (Fin ℓ), W ⊆ B ∧
        (∀ i ∈ W, ∀ j ∈ W, i ≠ j → Disjoint (inputNbhd2 f i) (inputNbhd2 f j)) ∧
        B.card ≤ d ^ 4 * W.card from h A.card A le_rfl
  intro m
  induction m with
  | zero =>
    intro B hB
    have hB0 : B = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hB)
    exact ⟨∅, by simp [hB0], by simp, by simp [hB0]⟩
  | succ m ih =>
    intro B hB
    by_cases hne : B.Nonempty
    · obtain ⟨i, hiB⟩ := hne
      let B' := B \ conflict i
      have hi_conf : i ∈ conflict i := by
        simp only [conflict, Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_disjoint_iff]
        exact ⟨i, mem_inputNbhd2_self f i, mem_inputNbhd2_self f i⟩
      have hB'_lt : B'.card < B.card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩)
        intro heq
        have hiB' : i ∈ B' := heq.symm ▸ hiB
        exact (Finset.mem_sdiff.mp hiB').2 hi_conf
      obtain ⟨W', hW'B', hW'disj, hW'card⟩ := ih B' (by omega)
      have hi_notW' : i ∉ W' := fun h => (Finset.mem_sdiff.mp (hW'B' h)).2 hi_conf
      refine ⟨insert i W', Finset.insert_subset_iff.mpr ⟨hiB, hW'B'.trans Finset.sdiff_subset⟩,
        ?_, ?_⟩
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with hai | ha' <;>
          rcases Finset.mem_insert.mp hb with hbi | hb'
        · exact absurd (hai.trans hbi.symm) hab
        · subst hai
          have hb_not : b ∉ conflict a := (Finset.mem_sdiff.mp (hW'B' hb')).2
          simpa [conflict] using hb_not
        · subst hbi
          have ha_not : a ∉ conflict b := (Finset.mem_sdiff.mp (hW'B' ha')).2
          exact (by simpa [conflict] using ha_not : Disjoint (inputNbhd2 f b) (inputNbhd2 f a)).symm
        · exact hW'disj a ha' b hb' hab
      · rw [Finset.card_insert_of_notMem hi_notW', mul_add, mul_one]
        have hsplit : B.card ≤ B'.card + (conflict i).card := by
          have hcov : B ⊆ B' ∪ conflict i := fun x hx => by
            by_cases hxc : x ∈ conflict i
            · exact Finset.mem_union_right _ hxc
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxc⟩)
          exact (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        have hc := hconflict_card i
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨∅, by simp [hne], by simp, by simp [hne]⟩

end

end Papers.arxiv_2301_00995

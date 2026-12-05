module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rotem Oshman and Tal Roth, "The Communication
   Complexity of Set Intersection Under Product Distributions", lipics-icalp-2023-95, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.95. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2023_95.LowerBoundsBranchB
public import Papers.lipics_icalp_2023_95.BasicProtocol
public import Papers.lipics_icalp_2023_95.EntropyProtocol
public import Papers.lipics_icalp_2023_95.SmallOverlap
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 5 Main Lower Bound (Theorem 3) and Joint Non-Vacuity Witnesses

Completes the lower-bound proof of **Theorem 3** in Section 5 of Oshman and Roth (ICALP 2023,
DOI `10.4230/LIPIcs.ICALP.2023.95`) in the weak output model (`WeakBlackboardProtocol`), and
provides concrete non-degenerate joint non-vacuity witnesses for the headline theorems.

* `theorem3_lower_bound`: **Theorem 3** (`paper.md:51–55`) — for every `n, k ∈ ℕ` with
  `2 ≤ k ≤ log₂ n` and every `s ∈ [1, n / 2]`, `hardDist n k p` with `p = (s / n)^(1/k)` has
  `E[|S|] = s`, `s ≤ H(S) ≤ (s + 1) log₂ n`, and every deterministic weak-output blackboard protocol
  with error probability `≤ 1 / 10` has expected communication cost `Ω(n^(1 - 1/k) s^(1/k) / k^2)`.
-/

public section

namespace Papers.lipics_icalp_2023_95

open Cslib.Probability Cslib.Probability.PMF
open scoped unitInterval

private def leafOutput {k : ℕ} {X : Fin k → Type*} {Z : Type*} :
    (P : BlackboardProtocol X Z) → Fin P.leafCount → Z
  | .output z, _ => z
  | .speak p send l r, τ =>
      if h : τ.val < l.leafCount then leafOutput l ⟨τ.val, h⟩
      else leafOutput r ⟨τ.val - l.leafCount, by
        have hlt := Nat.lt_of_lt_of_eq τ.isLt (BlackboardProtocol.leafCount_speak p send l r)
        omega⟩

private theorem leafOutput_leaf {k : ℕ} {X : Fin k → Type*} {Z : Type*}
    (P : BlackboardProtocol X Z) (x : ∀ ℓ, X ℓ) :
    leafOutput P (P.leaf x) = P.run x := by
  induction P with
  | output z => rfl
  | speak p send l r ihl ihr =>
    by_cases hb : send (x p) = true
    · have hnot : ¬ (l.leafCount + (r.leaf x).val < l.leafCount) := by omega
      rw [BlackboardProtocol.leaf_speak_true _ _ _ _ _ hb, BlackboardProtocol.run_speak]
      simp only [leafOutput, hb, Bool.cond_true, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
      exact ihr
    · have hb' : send (x p) = false := Bool.eq_false_iff.mpr hb
      rw [BlackboardProtocol.leaf_speak_false _ _ _ _ _ hb', BlackboardProtocol.run_speak]
      simp only [leafOutput, hb', Bool.cond_false, (l.leaf x).isLt, ↓reduceDIte]
      exact ihl

private theorem map_conditionalSnd_eq {Ω α β : Type*} [Finite Ω]
    (ν : PMF Ω) (f : Ω → α) (g : Ω → β) {a : α} (ha : a ∈ (ν.map f).support) :
    (conditionalSnd (ν.map fun ω ↦ (f ω, ω)) a).map g =
      conditionalSnd (ν.map fun ω ↦ (f ω, g ω)) a := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have hfst : (ν.map fun ω ↦ (f ω, g ω)).map Prod.fst = ν.map f := by
    simp [PMF.map_comp, Function.comp_def]
  have ha_ne : (ν.map f) a ≠ 0 := (PMF.mem_support_iff _ _).mp ha
  have ha' : a ∈ ((ν.map fun ω ↦ (f ω, g ω)).map Prod.fst).support := by rwa [hfst]
  ext b
  rw [PMF.map_apply, conditionalSnd_apply _ _ ha', hfst]
  simp_rw [conditionalSnd_map_prodMk_apply ν f ha_ne]
  rw [PMF.map_apply (f := fun ω ↦ (f ω, g ω)), tsum_fintype, tsum_fintype]
  simp_rw [div_eq_mul_inv]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h1 : b = g ω <;> by_cases h2 : a = f ω
  · simp [h1, h2]
  · simp [h1, h2, Ne.symm h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-! ### Theorem 3: Main Communication Complexity Lower Bound in the Weak Output Model -/

/-- **Theorem 3** (`paper.md:51–55`): For every `n, k ∈ ℕ` with `2 ≤ k ≤ log₂ n` and every
`s ∈ [1, n / 2]`, there exists a product distribution `μ` over `({0,1}^n)^k` (`hardDist n k p`
with `p = (s / n)^(1/k)`) such that:
1. `E_μ[|S|] = s`,
2. `s ≤ H(S) ≤ (s + 1) * log₂ n`, and
3. Every deterministic shared-blackboard protocol in the weak output model with error probability
   at most `1 / 10` under `μ` has expected communication cost at least
   `c * n^(1 - 1/k) * s^(1/k) / k^2`, where `c > 0` is an absolute universal constant. -/
theorem theorem3_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n k : ℕ), 2 ≤ k → (k : ℝ) ≤ Real.logb 2 n →
        ∀ s : ℝ, 1 ≤ s → s ≤ (n : ℝ) / 2 →
          ∃ μ : ProductDist n k,
            expectedIntersectionSize μ.toPMF = s ∧
            s ≤ intersectionEntropy μ.toPMF ∧
            intersectionEntropy μ.toPMF ≤ (s + 1) * Real.logb 2 n ∧
            ∀ P : WeakBlackboardProtocol n k,
              P.errorProb μ.toPMF ≤ 1 / 10 →
              c * (n : ℝ) ^ (1 - 1 / (k : ℝ)) * s ^ (1 / (k : ℝ)) / (k : ℝ) ^ 2 ≤
                P.expectedCost μ.toPMF := by
  refine ⟨1 / 40000000000, by norm_num, ?_⟩
  intro n k hk hk_log s hs1 hs2
  have hk_pos_nat : 0 < k := by omega
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk_pos_nat
  have hn_pos : (0 : ℝ) < n := by linarith
  have hs_pos : 0 < s := by linarith
  have hsn_pos : 0 < s / (n : ℝ) := div_pos hs_pos hn_pos
  have hsn_le_half : s / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn_pos two_pos]; linarith
  -- Construct `p = (s / n)^(1/k) ∈ (0, 1)` and `μ = hardDist n k p`.
  let p_val : ℝ := (s / (n : ℝ)) ^ (1 / (k : ℝ))
  have hp_pos : 0 < p_val := Real.rpow_pos_of_pos hsn_pos _
  have hp_le1 : p_val ≤ 1 := Real.rpow_le_one hsn_pos.le (by linarith) (by positivity)
  let p : I := ⟨p_val, hp_pos.le, hp_le1⟩
  have hpk : (p : ℝ) ^ k = s / (n : ℝ) := by
    change p_val ^ k = s / (n : ℝ)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hsn_pos.le, one_div_mul_cancel hk_pos.ne',
      Real.rpow_one]
  have hp_lt1 : (p : ℝ) < 1 := by
    by_contra hge
    push Not at hge
    have hp_eq : (p : ℝ) = 1 := le_antisymm hp_le1 hge
    rw [hp_eq, one_pow] at hpk
    linarith
  have hnp_eq : (n : ℝ) ^ (1 - 1 / (k : ℝ)) * s ^ (1 / (k : ℝ)) = (n : ℝ) * (p : ℝ) := by
    change (n : ℝ) ^ (1 - 1 / (k : ℝ)) * s ^ (1 / (k : ℝ)) =
      (n : ℝ) * (s / (n : ℝ)) ^ (1 / (k : ℝ))
    rw [Real.div_rpow hs_pos.le hn_pos.le, Real.rpow_sub hn_pos, Real.rpow_one]
    ring
  let μ : ProductDist n k := hardDist n k p
  have hE_size : expectedIntersectionSize μ.toPMF = s := by
    rw [hardDist_expectedIntersectionSize, hpk, mul_div_cancel₀ s hn_pos.ne']
  have hH_bounds := hardDist_intersectionEntropy_bounds hk hk_log hs1 hs2 hpk
  refine ⟨μ, hE_size, hH_bounds.1, hH_bounds.2, ?_⟩
  intro P herr
  classical
  -- Step 1: `I(X; P.leaf) ≤ H(P.leaf) ≤ P.expectedCost μ.toPMF`.
  have hI_le_cost :
      mutualInfo (μ.toPMF.map fun X ↦ (X, P.leaf X)) ≤ P.expectedCost μ.toPMF := by
    have h1 : mutualInfo (μ.toPMF.map fun X ↦ (X, P.leaf X)) ≤
        entropy ((μ.toPMF.map fun X ↦ (X, P.leaf X)).map Prod.snd) :=
      mutualInfo_le_entropy_map_snd _
    have hsnd : (μ.toPMF.map fun X ↦ (X, P.leaf X)).map Prod.snd = μ.toPMF.map P.leaf := by
      simp [PMF.map_comp, Function.comp_def]
    rw [hsnd] at h1
    exact h1.trans (P.entropy_leaf_le_expectedCost μ.toPMF)
  -- Step 2: Block partition `m = ⌈n / s⌉`, `B = ⌊n / m⌋`, and averaging over `Fin B`.
  let m : ℕ := Nat.ceil ((n : ℝ) / s)
  have hm_ge2 : 2 ≤ m := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) / s := by rw [le_div_iff₀ hs_pos]; linarith
    exact Nat.le_ceil _ |> fun h ↦ by exact_mod_cast h2.trans h
  have hm_le_n : m ≤ n := by
    refine Nat.ceil_le.mpr ?_
    rw [div_le_iff₀ hs_pos]
    exact le_mul_of_one_le_right hn_pos.le hs1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmpk1 : 1 ≤ (m : ℝ) * (p : ℝ) ^ k := by
    rw [hpk]
    have hceil : (n : ℝ) / s ≤ (m : ℝ) := Nat.le_ceil _
    have h1 := mul_le_mul_of_nonneg_right hceil hsn_pos.le
    have hEq : (n : ℝ) / s * (s / (n : ℝ)) = 1 := by field_simp [hs_pos.ne', hn_pos.ne']
    linarith
  have hmpk2 : (m : ℝ) * (p : ℝ) ^ k < 3 / 2 := by
    rw [hpk]
    have hceil_lt : (m : ℝ) < (n : ℝ) / s + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hn_pos.le hs_pos.le)
    have h1 := mul_lt_mul_of_pos_right hceil_lt hsn_pos
    have hEq : ((n : ℝ) / s + 1) * (s / (n : ℝ)) = 1 + s / (n : ℝ) := by
      field_simp [hs_pos.ne', hn_pos.ne']
    linarith
  let B : ℕ := n / m
  have hB_pos_nat : 0 < B := Nat.div_pos hm_le_n (by omega)
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB_pos_nat
  have hBm : B * m ≤ n := Nat.div_mul_le_self n m
  have hB_ge : s / 3 ≤ (B : ℝ) := by
    by_cases hs3 : s ≤ 3
    · have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos_nat
      linarith
    · push Not at hs3
      have hns_ge2 : (2 : ℝ) ≤ (n : ℝ) / s := by rw [le_div_iff₀ hs_pos]; linarith
      have hm_lt : (m : ℝ) < (3 / 2 : ℝ) * ((n : ℝ) / s) := by
        have hceil_lt := Nat.ceil_lt_add_one (div_nonneg hn_pos.le hs_pos.le)
        linarith
      have hdiv_lt : (n : ℝ) < ((B : ℝ) + 1) * (m : ℝ) := by
        have hnat : n < (B + 1) * m := by
          have := Nat.lt_div_mul_add (a := n) (show 0 < m by omega)
          simpa [B, Nat.add_mul, one_mul] using this
        exact_mod_cast hnat
      have hnm_gt : (2 / 3 : ℝ) * s < (n : ℝ) / (m : ℝ) := by
        rw [lt_div_iff₀ hm_pos]
        have h1 := mul_lt_mul_of_pos_left hm_lt (show (0 : ℝ) < 2 / 3 * s by positivity)
        have hEq : 2 / 3 * s * (3 / 2 * ((n : ℝ) / s)) = (n : ℝ) := by field_simp [hs_pos.ne']
        linarith
      have hB1_gt : (n : ℝ) / (m : ℝ) < (B : ℝ) + 1 := (div_lt_iff₀ hm_pos).mpr hdiv_lt
      linarith
  -- Find a block `bStar : Fin B` with `I(X_{M_{bStar}}; P.leaf) ≤ P.expectedCost μ.toPMF / B`.
  have hsum_mi :
      ∑ b : Fin B,
          mutualInfo (μ.toPMF.map fun X ↦ (projCoords (blockIdx m B hBm b) X, P.leaf X)) ≤
        P.expectedCost μ.toPMF :=
    (sum_mutualInfo_blockProj_le p hBm P.leaf).trans hI_le_cost
  have hex_b : ∃ bStar : Fin B,
      mutualInfo (μ.toPMF.map fun X ↦ (projCoords (blockIdx m B hBm bStar) X, P.leaf X)) ≤
        P.expectedCost μ.toPMF / (B : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hgt :
        (B : ℝ) * (P.expectedCost μ.toPMF / (B : ℝ)) <
          ∑ b : Fin B,
            mutualInfo (μ.toPMF.map fun X ↦ (projCoords (blockIdx m B hBm b) X, P.leaf X)) := by
      have h1 := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin B)))
        ⟨⟨0, hB_pos_nat⟩, Finset.mem_univ _⟩ (fun b _ ↦ hnone b)
      simpa using h1
    rw [mul_div_cancel₀ _ hB_pos.ne'] at hgt
    linarith
  obtain ⟨bStar, hbStar_mi⟩ := hex_b
  -- Set up the coordinate decomposition `ePlayer : (Fin n → Bool) ≃ (Fin m → Bool) × R` for
  -- `bStar`.
  let f : Fin m → Fin n := blockIdx m B hBm bStar
  have hf_inj : Function.Injective f := blockIdx_injective m B hBm bStar
  let R := {t : Fin n // t ∉ Finset.univ.image f} → Bool
  let ePlayer : (Fin n → Bool) ≃ (Fin m → Bool) × R :=
    { toFun := fun x ↦ (fun i ↦ x (f i), fun t ↦ x t.1)
      invFun := fun ⟨y, r⟩ t ↦
        if h : ∃ i : Fin m, f i = t then y h.choose
        else r ⟨t, fun hmem ↦ by
          rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
          exact h ⟨i, hi⟩⟩
      left_inv := fun x ↦ funext fun t ↦ by
        by_cases h : ∃ i : Fin m, f i = t
        · simp only [h, ↓reduceDIte]; exact congrArg x h.choose_spec
        · simp only [h, ↓reduceDIte]
      right_inv := fun ⟨y, r⟩ ↦ Prod.ext
        (funext fun i ↦ by
          have h : ∃ i', f i' = f i := ⟨i, rfl⟩
          simp only [h, ↓reduceDIte]
          exact congrArg y (hf_inj h.choose_spec))
        (funext fun t ↦ by
          have h : ¬ ∃ i, f i = t.1 := fun ⟨i, hi⟩ ↦
            t.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
          simp only [h, ↓reduceDIte]) }
  let eInput : Input n k ≃ (Fin k → (Fin m → Bool) × R) :=
    { toFun := fun X ℓ ↦ ePlayer (X ℓ)
      invFun := fun Z ℓ ↦ ePlayer.symm (Z ℓ)
      left_inv := fun X ↦ funext fun ℓ ↦ ePlayer.left_inv (X ℓ)
      right_inv := fun Z ↦ funext fun ℓ ↦ ePlayer.right_inv (Z ℓ) }
  let μ_m : Fin k → PMF (Fin m → Bool) := fun _ ↦ pi (fun _ : Fin m ↦ coin p)
  have hY_prior : μ.toPMF.map (projCoords f) = pi μ_m := by
    rw [hardDist_map_projCoords p f hf_inj, ProductDist.toPMF_eq_pi]
    congr 1; funext ℓ; exact hardDist_apply m k p ℓ
  -- For every leaf `τ`, define its weak-output block strategy `(decider τ, g τ)`.
  let decider (τ : Fin P.leafCount) (i : Fin m) : Fin k :=
    ((leafOutput P τ).covers (f i)).choose
  let g (τ : Fin P.leafCount) (i : Fin m) (z : (Fin m → Bool) × R) : Bool :=
    (leafOutput P τ).outputVal (decider τ i) (ePlayer.symm z) (f i)
  -- Check that `P.CorrectEvent` implies `weakBlockEvent (decider τ) (g τ)` on fiber `P.leaf X = τ`.
  have hcorr_imp_block : ∀ (τ : Fin P.leafCount) (X : Input n k),
      P.leaf X = τ → X ∈ P.CorrectEvent → eInput X ∈ weakBlockEvent (decider τ) (g τ) := by
    intro τ X hleaf hcorr i
    have hrun : P.run X = leafOutput P τ := by rw [← leafOutput_leaf P X, hleaf]
    have hmem : f i ∈ (leafOutput P τ).sets (decider τ i) :=
      ((leafOutput P τ).covers (f i)).choose_spec
    have hspec : (leafOutput P τ).Correct X := hrun ▸ hcorr
    have hout := hspec (decider τ i) (f i) hmem
    simp only [g, eInput, Equiv.coe_fn_mk, ePlayer.symm_apply_apply]
    rw [hout]
    simp only [intersectionBit_eq_decide, ePlayer]
    rfl
  -- Decompose total correctness probability over leaves `τ : Fin P.leafCount`.
  let leafDist : PMF (Fin P.leafCount) := μ.toPMF.map P.leaf
  let postFull (τ : Fin P.leafCount) : PMF (Input n k) :=
    conditionalSnd (μ.toPMF.map fun X ↦ (P.leaf X, X)) τ
  let postY (τ : Fin P.leafCount) : PMF (Input m k) :=
    conditionalSnd (μ.toPMF.map fun X ↦ (P.leaf X, projCoords f X)) τ
  have hleaf_prod : ∀ τ ∈ leafDist.support,
      ∃ Q : Fin k → PMF ((Fin m → Bool) × R),
        (postFull τ).map eInput = pi Q ∧
        (pi fun ℓ ↦ (Q ℓ).map Prod.fst) = postY τ := by
    intro τ hτ
    obtain ⟨Q0, hQ0⟩ := conditionalSnd_leaf_pi_eq_pi P μ τ hτ
    let Q : Fin k → PMF ((Fin m → Bool) × R) := fun ℓ ↦ (Q0 ℓ).map ePlayer
    refine ⟨Q, ?_, ?_⟩
    · change (conditionalSnd (μ.toPMF.map fun X ↦ (P.leaf X, X)) τ).map eInput = pi Q
      rw [ProductDist.toPMF_eq_pi, hQ0]
      exact (pi_map Q0 (fun _ ↦ ePlayer)).symm
    · have h1 : (pi fun ℓ ↦ (Q ℓ).map Prod.fst) = (pi Q0).map (projCoords f) := by
        have hcomp : ∀ ℓ, (Q ℓ).map Prod.fst = (Q0 ℓ).map (fun x i ↦ x (f i)) := fun ℓ ↦ by
          simp [Q, PMF.map_comp, Function.comp_def, ePlayer]
        simp_rw [hcomp]
        exact pi_map Q0 (fun _ x i ↦ x (f i))
      rw [h1, ← hQ0]
      exact map_conditionalSnd_eq (pi μ) P.leaf (projCoords f) hτ
  have hcorr_ge : (9 / 10 : ℝ) ≤ (μ.toPMF.toOuterMeasure P.CorrectEvent).toReal := by
    rw [WeakBlackboardProtocol.errorProb_eq] at herr
    have hsplit :
        (μ.toPMF.toOuterMeasure P.CorrectEvent).toReal +
            (μ.toPMF.toOuterMeasure (P.CorrectEvent)ᶜ).toReal = 1 := by
      rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib,
        ← sum_toReal μ.toPMF]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      by_cases hX : X ∈ P.CorrectEvent <;> simp [hX]
    linarith
  have hleaf_avg_corr :
      (9 / 10 : ℝ) ≤
        ∑ τ : Fin P.leafCount,
          (leafDist τ).toReal *
            (((postFull τ).map eInput).toOuterMeasure
              (weakBlockEvent (decider τ) (g τ))).toReal := by
    have hstep :
        (μ.toPMF.toOuterMeasure P.CorrectEvent).toReal ≤
          ∑ τ : Fin P.leafCount,
            (leafDist τ).toReal *
              (((postFull τ).map eInput).toOuterMeasure
                (weakBlockEvent (decider τ) (g τ))).toReal := by
      rw [toOuterMeasure_apply_toReal]
      have hterm : ∀ τ : Fin P.leafCount,
          (leafDist τ).toReal *
              (((postFull τ).map eInput).toOuterMeasure
                (weakBlockEvent (decider τ) (g τ))).toReal =
            ∑ X : Input n k,
              if P.leaf X = τ ∧ eInput X ∈ weakBlockEvent (decider τ) (g τ) then
                (μ.toPMF X).toReal
              else 0 := by
        intro τ
        by_cases hτ : τ ∈ leafDist.support
        · have hτ_ne : leafDist τ ≠ 0 := (PMF.mem_support_iff _ _).mp hτ
          have hτ_pos : 0 < (leafDist τ).toReal :=
            ENNReal.toReal_pos hτ_ne (PMF.apply_ne_top _ _)
          have hmap_meas :
              (((postFull τ).map eInput).toOuterMeasure
                  (weakBlockEvent (decider τ) (g τ))).toReal =
                ∑ X : Input n k,
                  if eInput X ∈ weakBlockEvent (decider τ) (g τ) then
                    (postFull τ X).toReal
                  else 0 := by
            rw [toOuterMeasure_map_apply_toReal, toOuterMeasure_apply_toReal]
            exact Finset.sum_congr rfl fun X _ ↦ by
              by_cases h : eInput X ∈ weakBlockEvent (decider τ) (g τ)
              · have hm : X ∈ eInput ⁻¹' weakBlockEvent (decider τ) (g τ) := h; simp [h, hm]
              · have hm : X ∉ eInput ⁻¹' weakBlockEvent (decider τ) (g τ) := h; simp [h, hm]
          rw [hmap_meas, Finset.mul_sum]
          refine Finset.sum_congr rfl fun X _ ↦ ?_
          have hcond : (postFull τ X).toReal =
              (if P.leaf X = τ then (μ.toPMF X).toReal else 0) / (leafDist τ).toReal := by
            simp only [postFull, conditionalSnd_map_prodMk_apply μ.toPMF P.leaf hτ_ne X,
              ENNReal.toReal_div]
            by_cases hl : P.leaf X = τ <;> simp [hl, leafDist]
          by_cases hev : eInput X ∈ weakBlockEvent (decider τ) (g τ)
          · by_cases hl : P.leaf X = τ
            · simp only [hev, hl, and_self, ↓reduceIte, hcond]
              rw [mul_div_cancel₀ _ hτ_pos.ne']
            · simp [hev, hl, hcond]
          · simp [hev]
        · have hτ0 : leafDist τ = 0 := (PMF.apply_eq_zero_iff _ _).mpr hτ
          simp only [hτ0, ENNReal.toReal_zero, zero_mul]
          symm
          refine Finset.sum_eq_zero fun X _ ↦ ?_
          by_cases hl : P.leaf X = τ
          · have hμ0 : μ.toPMF X = 0 := by
              by_contra hne
              have hm : τ ∈ leafDist.support := by
                rw [PMF.support_map]
                exact ⟨X, (PMF.mem_support_iff _ _).mpr hne, hl⟩
              exact hτ hm
            simp [hl, hμ0]
          · simp [hl]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun X _ ↦ ?_
      rw [Finset.sum_eq_single (P.leaf X)]
      · by_cases hX : X ∈ P.CorrectEvent
        · have hb := hcorr_imp_block (P.leaf X) X rfl hX
          simp [hX, hb]
        · rw [ite_eq_right hX]
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      · intro τ _ hτ; simp [Ne.symm hτ]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hcorr_ge.trans hstep
  -- Fact 8: `I(Y; P.leaf) = (∑ τ, leafDist τ * klDivNats (postY τ) (pi μ_m)) / ln 2`.
  have hfact8 :
      mutualInfo (μ.toPMF.map fun X ↦ (projCoords f X, P.leaf X)) * Real.log 2 =
        ∑ τ : Fin P.leafCount, (leafDist τ).toReal * klDivNats (postY τ) (pi μ_m) := by
    have hf8 := fact8_mutualInfo_eq_expect_klDivBits μ.toPMF (projCoords f) P.leaf
    rw [hf8, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [hY_prior, klDivBits_eq_div_log_two, mul_assoc,
      div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
  -- Step 4: Two-branch split on `m * p / k^2` vs `T_0 = 4 * ln 2 / 10^(-7)`.
  let c1 : ℝ := 1 / 10000000
  let T0 : ℝ := 4 * Real.log 2 / c1
  have hcoin_supp : ∀ b : Bool, b ∈ (coin p).support := fun b ↦ by
    rw [PMF.mem_support_iff]
    intro hz
    have htr : (coin p b).toReal = 0 := by simp [hz]
    rw [coin_apply_toReal] at htr
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at htr <;> linarith
  have hpi_supp_all : ∀ P' : PMF (Input m k), P'.support ⊆ (pi μ_m).support := fun P' y _ ↦ by
    rw [mem_support_pi_iff]
    intro ℓ
    rw [mem_support_pi_iff]
    intro i; exact hcoin_supp (y ℓ i)
  by_cases hbranch : (m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2 < T0
  · -- Branch A: `m * p / k^2 < T0`. Couple each leaf `pi Q` with prior-`Y` product `Ptilde`.
    have hleaf_tv : ∀ τ ∈ leafDist.support,
        (((postFull τ).map eInput).toOuterMeasure (weakBlockEvent (decider τ) (g τ))).toReal ≤
          86 / 100 + dist (postY τ) (pi μ_m) := by
      intro τ hτ
      obtain ⟨Q, hQ_eq, hQ_Y⟩ := hleaf_prod τ hτ
      rw [hQ_eq]
      let kernel (ℓ : Fin k) (yℓ : Fin m → Bool) : PMF ((Fin m → Bool) × R) :=
        (conditionalSnd (Q ℓ) yℓ).map (yℓ, ·)
      let Ptilde_fac (ℓ : Fin k) : PMF ((Fin m → Bool) × R) :=
        (μ_m ℓ).bind (kernel ℓ)
      have hQ_bind :
          pi Q = (postY τ).bind (fun Y ↦ pi fun ℓ ↦ kernel ℓ (Y ℓ)) := by
        rw [← hQ_Y, ← pi_bind]
        congr 1; funext ℓ
        exact (bind_conditionalSnd (Q ℓ)).symm
      have hPtilde_bind :
          pi Ptilde_fac = (pi μ_m).bind (fun Y ↦ pi fun ℓ ↦ kernel ℓ (Y ℓ)) :=
        pi_bind μ_m kernel
      have hdist_le : dist (pi Q) (pi Ptilde_fac) ≤ dist (postY τ) (pi μ_m) := by
        rw [hQ_bind, hPtilde_bind]
        exact dist_bind_le (postY τ) (pi μ_m) (fun Y ↦ pi fun ℓ ↦ kernel ℓ (Y ℓ))
      have hPtilde_marg : ∀ ℓ : Fin k, (Ptilde_fac ℓ).map Prod.fst =
        pi (fun _ : Fin m ↦ coin p) := by
        intro ℓ
        simp only [Ptilde_fac, kernel, PMF.map_bind, PMF.map_comp, Function.comp_def]
        have hconst : ∀ yℓ : Fin m → Bool,
            (conditionalSnd (Q ℓ) yℓ).map (fun _ ↦ yℓ) = PMF.pure yℓ := by
          intro yℓ
          ext y'
          rw [PMF.map_apply, PMF.pure_apply]
          by_cases hy : y' = yℓ
          · subst hy; simpa using (conditionalSnd (Q ℓ) y').tsum_coe
          · simp [hy]
        simp_rw [hconst, PMF.bind_pure]
        rfl
      have hzero_ub := zeroComm_weak_prob_le (by omega : 1 ≤ m) hk (by rw [hpk]; exact hsn_le_half)
        hmpk1 Ptilde_fac hPtilde_marg (decider τ) (g τ)
      have hdiff := toOuterMeasure_sub_le_dist (pi Q) (pi Ptilde_fac)
        (weakBlockEvent (decider τ) (g τ))
      linarith
    have havg_dist :
        (4 / 100 : ℝ) ≤ ∑ τ : Fin P.leafCount, (leafDist τ).toReal * dist (postY τ) (pi μ_m) := by
      have h1 :
          ∑ τ : Fin P.leafCount,
              (leafDist τ).toReal *
                (((postFull τ).map eInput).toOuterMeasure
                  (weakBlockEvent (decider τ) (g τ))).toReal ≤
            ∑ τ : Fin P.leafCount,
              (leafDist τ).toReal * (86 / 100 + dist (postY τ) (pi μ_m)) := by
        refine Finset.sum_le_sum fun τ _ ↦ ?_
        by_cases hτ : τ ∈ leafDist.support
        · exact mul_le_mul_of_nonneg_left (hleaf_tv τ hτ) ENNReal.toReal_nonneg
        · have hz : leafDist τ = 0 := (PMF.apply_eq_zero_iff _ _).mpr hτ
          simp [hz]
      have h2 :
          ∑ τ : Fin P.leafCount, (leafDist τ).toReal * (86 / 100 + dist (postY τ) (pi μ_m)) =
            86 / 100 + ∑ τ : Fin P.leafCount, (leafDist τ).toReal * dist (postY τ) (pi μ_m) := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal leafDist, one_mul]
      linarith [hleaf_avg_corr, h1, h2]
    -- Cauchy-Schwarz: `(∑ w d)^2 ≤ ∑ w d^2` (via `0 ≤ ∑ w (d - E[d])^2`).
    let muD : ℝ := ∑ τ : Fin P.leafCount, (leafDist τ).toReal * dist (postY τ) (pi μ_m)
    have hcs : muD ^ 2 ≤
      ∑ τ : Fin P.leafCount, (leafDist τ).toReal * dist (postY τ) (pi μ_m) ^ 2 := by
      have hvar : 0 ≤ ∑ τ : Fin P.leafCount,
          (leafDist τ).toReal * (dist (postY τ) (pi μ_m) - muD) ^ 2 :=
        Finset.sum_nonneg fun τ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
      have hexp :
          (∑ τ : Fin P.leafCount,
              (leafDist τ).toReal * (dist (postY τ) (pi μ_m) - muD) ^ 2) =
            (∑ τ : Fin P.leafCount, (leafDist τ).toReal * dist (postY τ) (pi μ_m) ^ 2) -
              muD ^ 2 := by
        have hstep : ∀ τ : Fin P.leafCount,
            (leafDist τ).toReal * (dist (postY τ) (pi μ_m) - muD) ^ 2 =
              (leafDist τ).toReal * dist (postY τ) (pi μ_m) ^ 2 -
                2 * muD * ((leafDist τ).toReal * dist (postY τ) (pi μ_m)) +
                (leafDist τ).toReal * muD ^ 2 := fun _ ↦ by ring
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          sum_toReal leafDist, one_mul]
        change _ - 2 * muD * muD + muD ^ 2 = _
        ring
      linarith
    -- Pinsker + Fact 8: `2 * muD^2 ≤ I(Y; P.leaf) * ln 2`.
    have hpinsk_sum :
        2 * muD ^ 2 ≤ mutualInfo (μ.toPMF.map fun X ↦ (projCoords f X, P.leaf X)) * Real.log 2 := by
      rw [hfact8]
      calc
        2 * muD ^ 2
            ≤ 2 * ∑ τ : Fin P.leafCount, (leafDist τ).toReal * dist (postY τ) (pi μ_m) ^ 2 := by
              linarith
        _ = ∑ τ : Fin P.leafCount, (leafDist τ).toReal * (2 * dist (postY τ) (pi μ_m) ^ 2) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ τ : Fin P.leafCount, (leafDist τ).toReal * klDivNats (postY τ) (pi μ_m) :=
              Finset.sum_le_sum fun τ _ ↦
                mul_le_mul_of_nonneg_left
                  (by rw [klDivNats_eq]
                      exact two_mul_dist_sq_le_sum_mul_log_div (hpi_supp_all (postY τ)))
                  ENNReal.toReal_nonneg
    have hI_ge : (3 / 1000 : ℝ) ≤ mutualInfo (μ.toPMF.map fun X ↦ (projCoords f X, P.leaf X)) := by
      have hlog2_lt1 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      have hmu_sq : (16 / 10000 : ℝ) ≤ muD ^ 2 := by nlinarith [havg_dist]
      have hI_nn : 0 ≤ mutualInfo (μ.toPMF.map fun X ↦ (projCoords f X, P.leaf X)) :=
        mutualInfo_nonneg _
      have hmul_le :
          mutualInfo (μ.toPMF.map fun X ↦ (projCoords f X, P.leaf X)) * Real.log 2 ≤
            mutualInfo (μ.toPMF.map fun X ↦ (projCoords f X, P.leaf X)) * 1 :=
        mul_le_mul_of_nonneg_left hlog2_lt1.le hI_nn
      linarith
    have hcost_ge_s : s / 1000 ≤ P.expectedCost μ.toPMF := by
      have h1 : (B : ℝ) * (3 / 1000 : ℝ) ≤ P.expectedCost μ.toPMF := by
        have h := mul_le_mul_of_nonneg_left (hI_ge.trans hbStar_mi) hB_pos.le
        rwa [mul_div_cancel₀ _ hB_pos.ne'] at h
      linarith [hB_ge]
    -- Compare `n * p / k^2 ≤ s * (m * p / k^2) < s * T0 < s * (4 * 10^7)`.
    have hT0_lt : T0 < 40000000 := by
      have hlog2_lt1 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      simp only [T0, c1]
      linarith
    have hn_le_sm : (n : ℝ) ≤ s * (m : ℝ) := by
      have hceil : (n : ℝ) / s ≤ (m : ℝ) := Nat.le_ceil _
      exact (div_le_iff₀ hs_pos).mp hceil |> fun h ↦ by linarith
    have hnpk2_lt : (n : ℝ) * (p : ℝ) / (k : ℝ) ^ 2 ≤ s * 40000000 := by
      calc
        (n : ℝ) * (p : ℝ) / (k : ℝ) ^ 2
            ≤ (s * (m : ℝ)) * (p : ℝ) / (k : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn_le_sm hp_pos.le)
                (by positivity)
        _ = s * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2) := by ring
        _ ≤ s * T0 := mul_le_mul_of_nonneg_left hbranch.le hs_pos.le
        _ ≤ s * 40000000 := mul_le_mul_of_nonneg_left hT0_lt.le hs_pos.le
    rw [mul_assoc (1 / 40000000000 : ℝ), hnp_eq]
    have hfinal :
        (1 / 40000000000 : ℝ) * ((n : ℝ) * (p : ℝ)) / (k : ℝ) ^ 2 =
          (1 / 40000000000 : ℝ) * ((n : ℝ) * (p : ℝ) / (k : ℝ) ^ 2) := by ring
    rw [hfinal]
    linarith
  · -- Branch B: `T0 ≤ m * p / k^2`. Prove `I(Y; P.leaf) ≥ (c1 / 20) * (m * p / k^2)`.
    push Not at hbranch
    have hI_ge :
        (c1 / 20) * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2) ≤
          mutualInfo (μ.toPMF.map fun X ↦ (projCoords f X, P.leaf X)) := by
      by_contra hlt
      push Not at hlt
      -- Markov on leaf error `e(τ) := 1 - Pr_τ[blockEvent]` and leaf KL `D(τ)`.
      let eLeaf (τ : Fin P.leafCount) : ℝ :=
        1 - (((postFull τ).map eInput).toOuterMeasure (weakBlockEvent (decider τ) (g τ))).toReal
      let dLeaf (τ : Fin P.leafCount) : ℝ := klDivNats (postY τ) (pi μ_m)
      have he_nn : ∀ τ, 0 ≤ eLeaf τ := fun τ ↦ by
        simp only [eLeaf, sub_nonneg]
        rw [toOuterMeasure_apply_toReal, ← sum_toReal ((postFull τ).map eInput)]
        refine Finset.sum_le_sum fun _ _ ↦ ?_
        split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      have hd_nn : ∀ τ, 0 ≤ dLeaf τ := fun τ ↦ klDivNats_nonneg (hpi_supp_all (postY τ))
      have havg_e : ∑ τ : Fin P.leafCount, (leafDist τ).toReal * eLeaf τ ≤ 1 / 10 := by
        have hEq :
            (∑ τ : Fin P.leafCount, (leafDist τ).toReal * eLeaf τ) =
              1 - ∑ τ : Fin P.leafCount,
                (leafDist τ).toReal *
                  (((postFull τ).map eInput).toOuterMeasure
                    (weakBlockEvent (decider τ) (g τ))).toReal := by
          simp only [eLeaf, mul_sub, mul_one]
          rw [Finset.sum_sub_distrib, sum_toReal leafDist]
        linarith [hleaf_avg_corr]
      have havg_d :
          ∑ τ : Fin P.leafCount, (leafDist τ).toReal * dLeaf τ <
            (c1 / 20) * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2) := by
        rw [← hfact8]
        have hlog2_lt1 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
        have hI_nn : 0 ≤ mutualInfo (μ.toPMF.map fun X ↦ (projCoords f X, P.leaf X)) :=
          mutualInfo_nonneg _
        have hmul :
            mutualInfo (μ.toPMF.map fun X ↦ (projCoords f X, P.leaf X)) * Real.log 2 ≤
              mutualInfo (μ.toPMF.map fun X ↦ (projCoords f X, P.leaf X)) * 1 :=
          mul_le_mul_of_nonneg_left hlog2_lt1.le hI_nn
        linarith
      -- Existence of a good leaf `τStar ∈ leafDist.support` with `eLeaf τStar ≤ 14/100`
      -- and `dLeaf τStar < (c1 / 5) * (m * p / k^2)`.
      have hex_good : ∃ τStar ∈ leafDist.support,
          eLeaf τStar ≤ 14 / 100 ∧
          dLeaf τStar < (c1 / 5) * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2) := by
        by_contra hnone
        push Not at hnone
        let S_e : Finset (Fin P.leafCount) :=
          Finset.univ.filter fun τ ↦ (14 / 100 : ℝ) < eLeaf τ
        let S_d : Finset (Fin P.leafCount) :=
          Finset.univ.filter fun τ ↦ (c1 / 5) * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2) ≤ dLeaf τ
        have hmass_e : (∑ τ ∈ S_e, (leafDist τ).toReal) * (14 / 100 : ℝ) ≤ 1 / 10 := by
          calc
            (∑ τ ∈ S_e, (leafDist τ).toReal) * (14 / 100 : ℝ)
                = ∑ τ ∈ S_e, (leafDist τ).toReal * (14 / 100 : ℝ) := Finset.sum_mul _ _ _
            _ ≤ ∑ τ ∈ S_e, (leafDist τ).toReal * eLeaf τ :=
                  Finset.sum_le_sum fun τ hτ ↦
                    mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hτ).2.le ENNReal.toReal_nonneg
            _ ≤ ∑ τ : Fin P.leafCount, (leafDist τ).toReal * eLeaf τ :=
                  Finset.sum_le_univ_sum_of_nonneg fun τ ↦
                    mul_nonneg ENNReal.toReal_nonneg (he_nn τ)
            _ ≤ 1 / 10 := havg_e
        have hmass_d :
            (∑ τ ∈ S_d, (leafDist τ).toReal) *
                ((c1 / 5) * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2)) ≤
              ∑ τ : Fin P.leafCount, (leafDist τ).toReal * dLeaf τ := by
          calc
            _ = ∑ τ ∈ S_d,
                  (leafDist τ).toReal * ((c1 / 5) * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2)) :=
                  Finset.sum_mul _ _ _
            _ ≤ ∑ τ ∈ S_d, (leafDist τ).toReal * dLeaf τ :=
                  Finset.sum_le_sum fun τ hτ ↦
                    mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hτ).2 ENNReal.toReal_nonneg
            _ ≤ ∑ τ : Fin P.leafCount, (leafDist τ).toReal * dLeaf τ :=
                  Finset.sum_le_univ_sum_of_nonneg fun τ ↦
                    mul_nonneg ENNReal.toReal_nonneg (hd_nn τ)
        have hpos_rhs : 0 < (c1 / 5) * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2) := by positivity
        have hmd_lt : (∑ τ ∈ S_d, (leafDist τ).toReal) < 1 / 4 := by
          have h1 := lt_of_le_of_lt hmass_d havg_d
          have hEq : (c1 / 20) * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2) =
              (1 / 4 : ℝ) * ((c1 / 5) * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2)) := by ring
          rw [hEq] at h1
          exact lt_of_mul_lt_mul_right h1 hpos_rhs.le
        have hme_le : (∑ τ ∈ S_e, (leafDist τ).toReal) ≤ 5 / 7 := by linarith
        have hcov_all :
            (1 : ℝ) ≤ (∑ τ ∈ S_e, (leafDist τ).toReal) + ∑ τ ∈ S_d, (leafDist τ).toReal := by
          rw [← sum_toReal leafDist, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun τ _ ↦ ?_
          by_cases hτ : τ ∈ leafDist.support
          · by_cases he : (14 / 100 : ℝ) < eLeaf τ
            · rw [ite_eq_left he]
              split_ifs <;> linarith [ENNReal.toReal_nonneg (a := leafDist τ)]
            · have hd : (c1 / 5) * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2) ≤ dLeaf τ :=
                hnone τ hτ (le_of_not_gt he)
              rw [ite_eq_right he, ite_eq_left hd, zero_add]
          · have hz : leafDist τ = 0 := (PMF.apply_eq_zero_iff _ _).mpr hτ
            simp [hz]
        linarith
      obtain ⟨τStar, hτ_supp, he_le, hd_lt⟩ := hex_good
      obtain ⟨Q, hQ_eq, hQ_Y⟩ := hleaf_prod τStar hτ_supp
      have hkl_Q :
          klDivNats (pi fun ℓ ↦ (Q ℓ).map Prod.fst)
              (pi fun _ : Fin k ↦ pi fun _ : Fin m ↦ coin p) <
            ((1 / 10000000 : ℝ) / 5) * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2) := by
        simpa only [hQ_Y] using hd_lt
      have hlt_86 := branchB_leaf_prob_lt hk hp_pos hmpk1 hmpk2 hbranch Q hkl_Q
        (decider τStar) (g τStar)
      have hge_86 : (86 / 100 : ℝ) ≤ ((pi Q).toOuterMeasure
          (weakBlockEvent (decider τStar) (g τStar))).toReal := by
        rw [← hQ_eq]
        simp only [eLeaf] at he_le
        linarith
      linarith
    -- Multiply `I(Y; P.leaf) ≥ (c1 / 20) * (m * p / k^2)` by `B ≥ s / 3` and use `s * m ≥ n`.
    have hn_le_sm : (n : ℝ) ≤ s * (m : ℝ) := by
      have hceil : (n : ℝ) / s ≤ (m : ℝ) := Nat.le_ceil _
      exact (div_le_iff₀ hs_pos).mp hceil |> fun h ↦ by linarith
    have hcost_ge :
        (c1 / 60) * ((n : ℝ) * (p : ℝ) / (k : ℝ) ^ 2) ≤ P.expectedCost μ.toPMF := by
      have h1 : (B : ℝ) * ((c1 / 20) * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2)) ≤
          P.expectedCost μ.toPMF := by
        have h := mul_le_mul_of_nonneg_left (hI_ge.trans hbStar_mi) hB_pos.le
        rwa [mul_div_cancel₀ _ hB_pos.ne'] at h
      have h2 :
          (s / 3) * ((c1 / 20) * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2)) ≤
            (B : ℝ) * ((c1 / 20) * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hB_ge (by positivity)
      have h3 :
          (c1 / 60) * ((n : ℝ) * (p : ℝ) / (k : ℝ) ^ 2) ≤
            (s / 3) * ((c1 / 20) * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2)) := by
        have hEq :
            (s / 3) * ((c1 / 20) * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2)) =
              (c1 / 60) * ((s * (m : ℝ)) * (p : ℝ) / (k : ℝ) ^ 2) := by ring
        rw [hEq]
        refine mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn_le_sm hp_pos.le)
            (by positivity)) (by positivity)
      linarith
    rw [mul_assoc (1 / 40000000000 : ℝ), hnp_eq]
    have hpos_t : 0 ≤ (n : ℝ) * (p : ℝ) / (k : ℝ) ^ 2 := by positivity
    have hc_le : (1 / 40000000000 : ℝ) ≤ c1 / 60 := by norm_num [c1]
    have hmul := mul_le_mul_of_nonneg_right hc_le hpos_t
    have hEq :
        (1 / 40000000000 : ℝ) * ((n : ℝ) * (p : ℝ)) / (k : ℝ) ^ 2 =
          (1 / 40000000000 : ℝ) * ((n : ℝ) * (p : ℝ) / (k : ℝ) ^ 2) := by ring
    rw [hEq]
    linarith

/-! ### Non-degenerate joint non-vacuity witnesses for headline theorems -/

/-- Joint non-vacuity witness for **Theorem 1** (`theorem1_learning_intersection`) on the
non-degenerate domain `n = 4`, `k = 2`, `δ = 1 / 4`, and i.i.d. uniform product distribution
`hardDist 4 2 (1/2)`. -/
example :
    let m := approxSampleCount (1 / 4) ((4 : ℝ) ^ (-(1 / (2 : ℝ)))) ((1 / 4 : ℝ) / (4 * 2))
    let learner := fun samples : Fin m → Input 4 2 ↦
      baseProtocol (n := 4) (k := 2) (by decide) (empiricalMarginals samples)
    (∀ samples, (learner samples).IsZeroError intersection ∧ (learner samples).HasRoundBound 2) ∧
      ((iid (hardDist 4 2 ⟨1 / 2, by norm_num, by norm_num⟩).toPMF m).toOuterMeasure
        {samples | (learner samples).expectedCost
            (hardDist 4 2 ⟨1 / 2, by norm_num, by norm_num⟩).toPMF ≤
          40 * (2 : ℝ) * (4 : ℝ) ^ (1 - 1 / (2 : ℝ)) *
            (expectedIntersectionSize
              (hardDist 4 2 ⟨1 / 2, by norm_num, by norm_num⟩).toPMF + 1) ^ (1 / (2 : ℝ)) *
            Real.logb 2 (4 : ℝ)}).toReal ≥ 1 - 1 / 4 := by
  have h := theorem1_learning_intersection (n := 4) (k := 2) (by decide) (by decide)
    (δ := 1 / 4) (by norm_num) (hardDist 4 2 ⟨1 / 2, by norm_num, by norm_num⟩)
  exact ⟨h.1, h.2.2⟩

/-- Joint non-vacuity witness for **Theorem 2** (`theorem2_entropy_protocol`) on the non-degenerate
domain `n = 4`, `k = 2`, and `hardDist 4 2 (1/2)`. -/
example :
    let μ := hardDist 4 2 ⟨1 / 2, by norm_num, by norm_num⟩
    (entropyProtocol (by decide) μ).IsZeroError intersection ∧
      (entropyProtocol (by decide) μ).expectedCost μ.toPMF ≤
        35 * (2 : ℝ) ^ 2 * (4 : ℝ) ^ (1 - 1 / (2 : ℝ)) *
          (intersectionEntropy μ.toPMF + 1) ^ (1 / (2 : ℝ)) * Real.logb 2 (4 : ℝ) +
          3 * (2 : ℝ) := by
  have h := theorem2_entropy_protocol (n := 4) (k := 2) (by decide) (by decide)
    (hardDist 4 2 ⟨1 / 2, by norm_num, by norm_num⟩)
  exact ⟨h.1, h.2.2⟩

/-- Joint non-vacuity witness for **Theorem 3** (`theorem3_lower_bound`) on `n = 4`, `k = 2`,
`s = 1`, where `2 ≤ k ≤ log₂ 4 = 2` and `1 ≤ s ≤ 4 / 2`. -/
example :
    ∃ (c : ℝ) (μ : ProductDist 4 2),
      0 < c ∧
      expectedIntersectionSize μ.toPMF = 1 ∧
      1 ≤ intersectionEntropy μ.toPMF ∧
      intersectionEntropy μ.toPMF ≤ 2 * Real.logb 2 4 ∧
      ∀ P : WeakBlackboardProtocol 4 2,
        P.errorProb μ.toPMF ≤ 1 / 10 →
        c * (4 : ℝ) ^ (1 - 1 / (2 : ℝ)) * (1 : ℝ) ^ (1 / (2 : ℝ)) / (2 : ℝ) ^ 2 ≤
          P.expectedCost μ.toPMF := by
  obtain ⟨c, hc, hmain⟩ := theorem3_lower_bound
  have hlog : (2 : ℝ) ≤ Real.logb 2 (4 : ℕ) := by
    have h4 : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  obtain ⟨μ, hE, hH1, hH2, hlb⟩ := hmain 4 2 le_rfl hlog 1 le_rfl (by norm_num)
  exact ⟨c, μ, hc, hE, hH1, by norm_num at hH2; exact hH2, hlb⟩

/-- Joint non-vacuity witness for **repaired Proposition 18** (`proposition18_repaired`) on
`n = 10001`, `k = 2`, `α = 1 / 2`, `ε = 1 / 10`, and `hardDist 10001 2 (1 / 1000)`. -/
example :
    let μ := hardDist 10001 2 ⟨1 / 1000, by norm_num, by norm_num⟩
    ∃ P : CoordinatorProtocol (fun _ : Fin 2 ↦ Fin 10001 → Bool) (Fin 10001 → Bool),
      P.HasRoundBound 2 ∧
      ∀ i : Fin 10001,
        (μ.toPMF.toOuterMeasure {X | P.eval X i ≠ intersection X i}).toReal ≤ 1 / 10 := by
  have hn_large : (1 / (1 / 10 : ℝ)) ^ (2 / (1 / 2 : ℝ)) < (10001 : ℕ) := by
    have h4 : (2 : ℝ) / (1 / 2 : ℝ) = (4 : ℕ) := by norm_num
    rw [h4, Real.rpow_natCast]
    norm_num
  let μ := hardDist 10001 2 ⟨1 / 1000, by norm_num, by norm_num⟩
  have hs : expectedIntersectionSize μ.toPMF ≤ ((10001 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
    have h1 : expectedIntersectionSize μ.toPMF ≤ 1 := by
      rw [hardDist_expectedIntersectionSize]
      change ((10001 : ℕ) : ℝ) * (1 / 1000 : ℝ) ^ 2 ≤ 1
      norm_num
    exact h1.trans (Real.one_le_rpow (by norm_num) (by norm_num))
  obtain ⟨P, hrounds, herr, _⟩ := proposition18_repaired (by omega) le_rfl
    (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by norm_num) (show (1 / 10 : ℝ) ∈ Set.Ioo 0 1 by norm_num)
    hn_large μ hs
  exact ⟨P, hrounds, herr⟩

end Papers.lipics_icalp_2023_95

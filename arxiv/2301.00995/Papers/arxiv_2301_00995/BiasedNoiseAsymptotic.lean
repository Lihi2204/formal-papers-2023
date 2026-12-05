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

public import Papers.arxiv_2301_00995.BiasedNoiseBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix C (Part 3): Asymptotic classical lower bound with biased noise (Theorem C.2)

This module completes Appendix C (`apx:biased_noise`) of `arXiv:2301.00995` by proving Theorem C.2
(`thm_lower_bound_biased_noise`) unconditionally under standard Lean axioms, combining the high-bias
bound `lem_high_bias_bound` (`BiasedNoise.lean`) with the explicit typical-set lower bound
`thm_biased_noise_explicit` (`BiasedNoiseBound.lean`).
-/

namespace Papers.arxiv_2301_00995

public section

open Finset

private theorem log_two_gt_two_thirds : (2 / 3 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-! ### Asymptotic Theorem C.2 (`thm:lower_bound_biased_noise`) -/

private theorem eventually_rpow_ge_bn {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, B ≤ (n : ℝ) ^ a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
    (Filter.eventually_ge_atTop B)

private theorem isLocalFunction_mono_bn {ℓ m d₁ d₂ : ℕ} {f : (Fin ℓ → Bool) → Fin m → Bool}
    (hf : IsLocalFunction d₁ f) (hd : d₁ ≤ d₂) : IsLocalFunction d₂ f :=
  fun j => (hf j).trans hd

/-- Padding a function `f : {0, 1}^ℓ → {0, 1}^M` with dummy unused inputs preserves both
`IsLocalFunction d` and the pushforward distribution under `iidBernoulliPMF`. -/
private theorem pad_iidBernoulli_map {ℓ ℓ' M d : ℕ} (hℓ : ℓ ≤ ℓ')
    (f : (Fin ℓ → Bool) → Fin M → Bool) (hloc : IsLocalFunction d f)
    {b : ℝ} (hb : |b| ≤ 1 / 2) :
    ∃ f' : (Fin ℓ' → Bool) → Fin M → Bool,
      IsLocalFunction d f' ∧
      (iidBernoulliPMF ℓ' b hb).map f' = (iidBernoulliPMF ℓ b hb).map f := by
  let proj : (Fin ℓ' → Bool) → (Fin ℓ → Bool) := fun u i => u ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩
  refine ⟨fun u => f (proj u), ?_, ?_⟩
  · intro o
    have hsub : depInputs (fun u => f (proj u)) o ⊆
        (depInputs f o).image (fun i : Fin ℓ => (⟨i.1, lt_of_lt_of_le i.2 hℓ⟩ : Fin ℓ')) := by
      intro k hk
      rw [mem_depInputs_iff] at hk
      obtain ⟨u, hu⟩ := hk
      by_cases hkℓ : k.1 < ℓ
      · refine Finset.mem_image.mpr ⟨⟨k.1, hkℓ⟩, ?_, Fin.ext rfl⟩
        rw [mem_depInputs_iff]
        refine ⟨proj u, ?_⟩
        intro heq
        apply hu
        have hupd : proj (Function.update u k (!u k)) =
            Function.update (proj u) ⟨k.1, hkℓ⟩ (!(proj u ⟨k.1, hkℓ⟩)) := by
          funext i
          by_cases hi : i = ⟨k.1, hkℓ⟩
          · subst hi; simp [proj]
          · have hne : (⟨i.1, lt_of_lt_of_le i.2 hℓ⟩ : Fin ℓ') ≠ k := by
              intro h; have hv := congrArg (Fin.val : Fin ℓ' → ℕ) h; exact hi (Fin.ext hv)
            simp [proj, Function.update_of_ne hne, Function.update_of_ne hi]
        rw [hupd]; exact heq
      · exfalso
        apply hu
        have heq : proj (Function.update u k (!u k)) = proj u := by
          funext i
          have hne : (⟨i.1, lt_of_lt_of_le i.2 hℓ⟩ : Fin ℓ') ≠ k := by
            intro h; have hv := congrArg (Fin.val : Fin ℓ' → ℕ) h
            dsimp only at hv; have := i.2; omega
          simp [proj, Function.update_of_ne hne]
        rw [heq]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hloc o))
  · rw [show (fun u => f (proj u)) = f ∘ proj from rfl, ← PMF.map_comp]
    congr 1
    -- Show (iidBernoulliPMF ℓ' b hb).map proj = iidBernoulliPMF ℓ b hb
    ext x
    rw [PMF.map_apply]
    let eSplit : (Fin ℓ' → Bool) ≃ (Fin ℓ → Bool) × (Fin (ℓ' - ℓ) → Bool) :=
      { toFun := fun u => (proj u, fun j => u ⟨ℓ + j.1, by omega⟩)
        invFun := fun p k => if h : k.1 < ℓ then p.1 ⟨k.1, h⟩ else p.2 ⟨k.1 - ℓ, by omega⟩
        left_inv := fun u => by
          funext k; by_cases h : k.1 < ℓ
          · simp [proj, h]
          · simp [h, show ℓ + (k.1 - ℓ) = k.1 by omega]
        right_inv := fun ⟨x₁, x₂⟩ => Prod.ext
          (by funext i; simp [proj, i.2])
          (by funext j; simp [show ¬ ℓ + j.1 < ℓ by omega]) }
    rw [tsum_fintype, ← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
    have honly : ∀ y : Fin ℓ → Bool,
        ∑ z : Fin (ℓ' - ℓ) → Bool,
          (if x = proj (eSplit.symm (y, z)) then iidBernoulliPMF ℓ' b hb (eSplit.symm (y,
            z)) else 0) =
          if y = x then iidBernoulliPMF ℓ b hb x else 0 := by
      intro y
      have hproj : ∀ z, proj (eSplit.symm (y, z)) = y := fun z => by
        funext i; simp [eSplit, proj, i.2]
      simp_rw [hproj]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte]
        have hfac : ∀ z : Fin (ℓ' - ℓ) → Bool,
            iidBernoulliPMF ℓ' b hb (eSplit.symm (y, z)) =
              iidBernoulliPMF ℓ b hb y * iidBernoulliPMF (ℓ' - ℓ) b hb z := by
          intro z
          simp only [iidBernoulliPMF_apply]
          let S : Finset (Fin ℓ') := Finset.univ.filter fun k => k.1 < ℓ
          rw [← Finset.prod_mul_prod_compl S]
          congr 1
          · refine Finset.prod_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin ℓ → ℕ) h))
              (fun i _ => ⟨⟨i.1, lt_of_lt_of_le i.2 hℓ⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
              (fun k hk => by simp [eSplit, (Finset.mem_filter.mp hk).2])
          · refine Finset.prod_bij
              (fun k hk => ⟨k.1 - ℓ, by
                have hnot : ¬ k.1 < ℓ := by simpa [S] using hk
                omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a ha b hb h => by
                have ha' : ¬ a.1 < ℓ := by simpa [S] using ha
                have hb' : ¬ b.1 < ℓ := by simpa [S] using hb
                have hv := congrArg (Fin.val : Fin (ℓ' - ℓ) → ℕ) h
                exact Fin.ext (by dsimp only at hv; omega))
              (fun j _ => ⟨⟨ℓ + j.1, by omega⟩, by simp [S], Fin.ext (by simp)⟩)
              (fun k hk => by
                have hnot : ¬ k.1 < ℓ := by simpa [S] using hk
                simp [eSplit, hnot])
        simp_rw [hfac, ← Finset.mul_sum]
        have hsum1 : ∑ z : Fin (ℓ' - ℓ) → Bool, iidBernoulliPMF (ℓ' - ℓ) b hb z = 1 := by
          have h := PMF.tsum_coe (iidBernoulliPMF (ℓ' - ℓ) b hb)
          rwa [tsum_fintype] at h
        rw [hsum1, mul_one]
      · have hne : ¬ x = y := fun h => hyx h.symm
        simp [hyx, hne]
    refine (Finset.sum_congr rfl fun y _ => by convert honly y).trans ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem eventually_mul_log_le_rpow {e : ℝ} (he : 0 < e) (B : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, B * Real.log (N : ℝ) ≤ (N : ℝ) ^ e := by
  have h1 := ((isLittleO_log_rpow_atTop he).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (max B 1)⁻¹))
  filter_upwards [h1, eventually_rpow_ge_bn he 1, Filter.eventually_ge_atTop 2] with N hN hNp hN2
  have hNp0 : 0 < (N : ℝ) ^ e := by linarith
  have hlt : Real.log (N : ℝ) / (N : ℝ) ^ e < (max B 1)⁻¹ := hN
  have hdiv : Real.log (N : ℝ) < (N : ℝ) ^ e / max B 1 := by
    rwa [div_lt_iff₀ hNp0, mul_comm, ← div_eq_mul_inv] at hlt
  have hB_pos : 0 < max B 1 := by positivity
  have hmul : max B 1 * Real.log (N : ℝ) < (N : ℝ) ^ e := by
    rwa [lt_div_iff₀ hB_pos, mul_comm] at hdiv
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  nlinarith only [hmul, hlog_nn, le_max_left B 1]

private theorem eventually_biased_thresholds_1 {δ α c₁ β ε : ℝ}
    (hα0 : 0 < α) (hc₁ : 0 < c₁) (hβ_lt1 : β < 1) (hβ_gt_δ : δ < β)
    (hβ_gt_34 : (3 / 4 : ℝ) < β) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      6 ≤ (N : ℝ) ∧
      3 / c₁ ≤ (N : ℝ) ^ α ∧
      (96 * ε * Real.log (N : ℝ) + 96) / c₁ < (N : ℝ) ^ α ∧
      8 * Real.sqrt (ε * Real.log (N : ℝ)) + 8 ≤ (N : ℝ) ∧
      16 ≤ (N : ℝ) ^ β ∧
      Real.log (N : ℝ) ≤ (N : ℝ) ∧
      Real.log (N : ℝ) ≤ (N : ℝ) ^ ((1 - β) / 8) ∧
      4000 * (ε + 1) ^ 2 * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ ((1 - β) / 2) ∧
      100 * (N : ℝ) ^ ((1 - β) / 4) ≤ (N : ℝ) ^ ((1 - β) / 2) ∧
      (N : ℝ) ^ δ + 4 * Real.log (N : ℝ) + 1 ≤
        (N : ℝ) ^ β / (64 * max (ε * Real.log (N : ℝ)) 1) ∧
      32 * max (ε * Real.log (N : ℝ)) 1 * Real.log (N : ℝ) + 4 ≤ (N : ℝ) ^ β / 4 := by
  set gap : ℝ := 1 - β
  have hgap : 0 < gap := by simp only [gap]; linarith
  have ha1 := eventually_rpow_ge_bn hα0 (3 / c₁)
  have ha2 := eventually_mul_log_le_rpow (show 0 < α / 2 by positivity) (192 * (ε + 1) / c₁)
  have ha3 := eventually_rpow_ge_bn (show 0 < α / 2 by positivity) 2
  have hb1 := eventually_rpow_ge_bn (show 0 < β by linarith) 16
  have hl1 := eventually_mul_log_le_rpow zero_lt_one 1
  have hl2 := eventually_mul_log_le_rpow (show 0 < gap / 8 by positivity) 1
  have hl3 := eventually_mul_log_le_rpow (show 0 < gap / 4 by positivity)
    (Real.sqrt (4000 * (ε + 1) ^ 2) + 1)
  have hl4 := eventually_rpow_ge_bn (show 0 < gap / 4 by positivity) 100
  have hl5 := eventually_mul_log_le_rpow (show 0 < (β - δ) / 2 by linarith) (128 * (ε + 1))
  have hl6 := eventually_rpow_ge_bn (show 0 < (β - δ) / 2 by linarith) 2
  have hl7 := eventually_mul_log_le_rpow (show 0 < β / 3 by linarith) (128 * (ε + 1) + 4)
  have hl8 := eventually_rpow_ge_bn (show 0 < β / 3 by linarith) 4
  have hl9 := eventually_mul_log_le_rpow (show 0 < (1 : ℝ) / 2 by norm_num) (16 * (ε + 1))
  filter_upwards [Filter.eventually_ge_atTop 10, ha1, ha2, ha3, hb1, hl1, hl2, hl3, hl4,
    hl5, hl6, hl7, hl8, hl9] with N hN10 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have hNR : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have : Real.exp 1 ≤ (N : ℝ) := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by linarith)).mpr this
  have hmax_le : max (ε * Real.log (N : ℝ)) 1 ≤ (ε + 1) * Real.log (N : ℝ) :=
    max_le (by nlinarith only [hε, hlog_ge1]) (by nlinarith only [hε, hlog_ge1])
  refine ⟨by linarith, h1, ?_, ?_, h4, by simpa using h5, by simpa using h6, ?_, ?_, ?_, ?_⟩
  · have hpow : (N : ℝ) ^ (α / 2) * (N : ℝ) ^ (α / 2) = (N : ℝ) ^ α := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    have hsum : (96 * ε * Real.log (N : ℝ) + 96) / c₁ ≤
        (192 * (ε + 1) / c₁) * Real.log (N : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc₁]; nlinarith only [hε, hlog_ge1]
    have hpos2 : 0 < (192 * (ε + 1) / c₁) * Real.log (N : ℝ) := by positivity
    nlinarith only [hsum, h2, h3, hpow, hpos2]
  · have hsq : Real.sqrt (ε * Real.log (N : ℝ)) ≤ (ε + 1) * Real.log (N : ℝ) := by
      have hle : ε * Real.log (N : ℝ) ≤ ((ε + 1) * Real.log (N : ℝ)) ^ 2 := by
        nlinarith only [hε, hlog_ge1]
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
    have hpow : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have hN12 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by norm_num)
    nlinarith only [hsq, h13, hpow, hN12, hε, hlog_ge1]
  · have hpow : (N : ℝ) ^ (gap / 4) * (N : ℝ) ^ (gap / 4) = (N : ℝ) ^ (gap / 2) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    have hB : Real.sqrt (4000 * (ε + 1) ^ 2) * Real.log (N : ℝ) ≤ (N : ℝ) ^ (gap / 4) := by
      nlinarith only [h7, hlog_ge1]
    have hsq := pow_le_pow_left₀ (by positivity) hB 2
    rw [mul_pow, Real.sq_sqrt (by positivity), sq ((N : ℝ) ^ (gap / 4))] at hsq
    linarith only [hsq, hpow]
  · have hpow : (N : ℝ) ^ (gap / 4) * (N : ℝ) ^ (gap / 4) = (N : ℝ) ^ (gap / 2) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    have hnn : 0 ≤ (N : ℝ) ^ (gap / 4) := by positivity
    nlinarith only [h8, hpow, hnn]
  · have hdiv_pos : 0 < 64 * max (ε * Real.log (N : ℝ)) 1 := by positivity
    rw [le_div_iff₀ hdiv_pos]
    have hpow_d : (N : ℝ) ^ δ * (N : ℝ) ^ ((β - δ) / 2) * (N : ℝ) ^ ((β - δ) / 2) =
        (N : ℝ) ^ β := by
      rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; congr 1; ring
    have hpow_b : (N : ℝ) ^ (β / 3) * (N : ℝ) ^ (β / 3) * (N : ℝ) ^ (β / 3) = (N : ℝ) ^ β := by
      rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; congr 1; ring
    have hterm1 : (N : ℝ) ^ δ * (64 * max (ε * Real.log (N : ℝ)) 1) ≤ (N : ℝ) ^ β / 2 := by
      have hA : 64 * max (ε * Real.log (N : ℝ)) 1 ≤ (N : ℝ) ^ ((β - δ) / 2) := by
        nlinarith only [hmax_le, h9, hε, hlog_ge1]
      have hNδ_nn : 0 ≤ (N : ℝ) ^ δ := by positivity
      have h1' : (N : ℝ) ^ δ * (64 * max (ε * Real.log (N : ℝ)) 1) ≤
          (N : ℝ) ^ δ * (N : ℝ) ^ ((β - δ) / 2) := mul_le_mul_of_nonneg_left hA hNδ_nn
      have h2' : 2 * ((N : ℝ) ^ δ * (N : ℝ) ^ ((β - δ) / 2)) ≤ (N : ℝ) ^ β := by
        rw [← hpow_d]
        have hnn : 0 ≤ (N : ℝ) ^ δ * (N : ℝ) ^ ((β - δ) / 2) := by positivity
        nlinarith only [h10, hnn]
      linarith only [h1', h2']
    have hterm2 : (4 * Real.log (N : ℝ) + 1) * (64 * max (ε * Real.log (N : ℝ)) 1) ≤
        (N : ℝ) ^ β / 2 := by
      have hA : 64 * max (ε * Real.log (N : ℝ)) 1 ≤ (N : ℝ) ^ (β / 3) := by
        nlinarith only [hmax_le, h11, hε, hlog_ge1]
      have hB : 4 * Real.log (N : ℝ) + 1 ≤ (N : ℝ) ^ (β / 3) := by
        nlinarith only [h11, hε, hlog_ge1]
      have h1' : (4 * Real.log (N : ℝ) + 1) * (64 * max (ε * Real.log (N : ℝ)) 1) ≤
          (N : ℝ) ^ (β / 3) * (N : ℝ) ^ (β / 3) :=
        mul_le_mul hB hA (by positivity) (by positivity)
      have hY : 0 ≤ (N : ℝ) ^ (β / 3) * (N : ℝ) ^ (β / 3) := by positivity
      have h2' : 4 * ((N : ℝ) ^ (β / 3) * (N : ℝ) ^ (β / 3)) ≤ (N : ℝ) ^ β := by
        rw [← hpow_b]
        nlinarith only [h12, hY]
      linarith only [h1', h2', hY]
    nlinarith only [hterm1, hterm2]
  · have hpow_b : (N : ℝ) ^ (β / 3) * (N : ℝ) ^ (β / 3) * (N : ℝ) ^ (β / 3) = (N : ℝ) ^ β := by
      rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; congr 1; ring
    have hA : 32 * max (ε * Real.log (N : ℝ)) 1 ≤ (N : ℝ) ^ (β / 3) := by
      nlinarith only [hmax_le, h11, hε, hlog_ge1]
    have hB : Real.log (N : ℝ) + 1 ≤ (N : ℝ) ^ (β / 3) := by
      nlinarith only [h11, hε, hlog_ge1]
    have h1' : (32 * max (ε * Real.log (N : ℝ)) 1) * (Real.log (N : ℝ) + 1) ≤
        (N : ℝ) ^ (β / 3) * (N : ℝ) ^ (β / 3) :=
      mul_le_mul hA hB (by positivity) (by positivity)
    have h2' : 4 * ((N : ℝ) ^ (β / 3) * (N : ℝ) ^ (β / 3)) ≤ (N : ℝ) ^ β := by
      rw [← hpow_b]
      have hnn : 0 ≤ (N : ℝ) ^ (β / 3) * (N : ℝ) ^ (β / 3) := by positivity
      nlinarith only [h12, hnn]
    have hM_ge1 : (1 : ℝ) ≤ max (ε * Real.log (N : ℝ)) 1 := le_max_right _ _
    nlinarith only [h1', h2', hM_ge1]

private theorem eventually_biased_thresholds_2 {δ α c₁ c₂ β ε : ℝ}
    (hδ : δ < 1) (hα0 : 0 < α) (hc₁ : 0 < c₁) (hc₂_pos : 0 < c₂)
    (hβ_lt1 : β < 1) (hβ_gt_3α : 3 * α < β) (hβ_gt_34 : (3 / 4 : ℝ) < β) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      8 * Real.log (Real.log (N : ℝ)) ≤ (N : ℝ) ^ β ∧
      (1 + 2 * (32 * max (ε * Real.log (N : ℝ)) 1 * Real.log (N : ℝ) + 1) *
        (96 * max (ε * Real.log (N : ℝ)) 1)) / (c₁ * (N : ℝ) ^ α) ≤ 1 / Real.log (N : ℝ) ∧
      Real.log (Real.sqrt (c₂ * (N : ℝ) ^ α) * Real.log (N : ℝ)) ≤
        (N : ℝ) ^ β / (16 * max (ε * Real.log (N : ℝ)) 1 * (c₂ * (N : ℝ) ^ α) ^ 2) ∧
      72 * (4 * max (ε * Real.log (N : ℝ)) 1 * (N : ℝ) + (N : ℝ) ^ δ + (N : ℝ)) /
        ((N : ℝ) ^ β / (16 * max (ε * Real.log (N : ℝ)) 1)) ^ 2 ≤ 1 / Real.log (N : ℝ) ∧
      72 * (2 * (N : ℝ) ^ β) /
        ((N : ℝ) ^ β / (8 * max (ε * Real.log (N : ℝ)) 1)) ^ 2 ≤ 1 / Real.log (N : ℝ) := by
  have hlog_b := eventually_mul_log_le_rpow (show 0 < β by linarith) 8
  have hα_4 := eventually_mul_log_le_rpow (show 0 < α / 4 by positivity)
    (20000 * (ε + 1) ^ 2 / c₁ + 10)
  have hα_4g := eventually_rpow_ge_bn (show 0 < α / 4 by positivity) 10
  have hexp_e : 0 < β - 2 * α := by linarith
  have he1 := eventually_mul_log_le_rpow (show 0 < (β - 2 * α) / 3 by positivity)
    (32 * (ε + 1) * (c₂ ^ 2 + 1) * (Real.log (c₂ + 1) + 4))
  have he2 := eventually_rpow_ge_bn (show 0 < (β - 2 * α) / 3 by positivity) 4
  have h2β : 0 < 2 * β - 1 := by linarith
  have hc1 := eventually_mul_log_le_rpow (show 0 < (2 * β - 1) / 5 by positivity)
    (200000 * (ε + 1) ^ 3 + 100)
  have hc2 := eventually_rpow_ge_bn (show 0 < (2 * β - 1) / 5 by positivity) 10
  have hd1 := eventually_mul_log_le_rpow (show 0 < β / 4 by linarith)
    (20000 * (ε + 1) ^ 2 + 10)
  have hd2 := eventually_rpow_ge_bn (show 0 < β / 4 by linarith) 10
  filter_upwards [Filter.eventually_ge_atTop 10, hlog_b, hα_4, hα_4g, he1, he2,
    hc1, hc2, hd1, hd2] with N hN10 hb1 ha1 ha2 hE1 hE2 hC1 hC2 hD1 hD2
  have hNR : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith only [hNR]
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith only [hNR]
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have : Real.exp 1 ≤ (N : ℝ) := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le hNpos).mpr this
  have hM_le : max (ε * Real.log (N : ℝ)) 1 ≤ (ε + 1) * Real.log (N : ℝ) :=
    max_le (by nlinarith only [hε, hlog_ge1]) (by nlinarith only [hε, hlog_ge1])
  have hM_ge1 : (1 : ℝ) ≤ max (ε * Real.log (N : ℝ)) 1 := le_max_right _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hll : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (N : ℝ))]
    linarith only [hll, hb1]
  · rw [div_le_div_iff₀ (by positivity) (by linarith)]
    have hnum : (1 + 2 * (32 * max (ε * Real.log (N : ℝ)) 1 * Real.log (N : ℝ) + 1) *
        (96 * max (ε * Real.log (N : ℝ)) 1)) * Real.log (N : ℝ) ≤
        20000 * (ε + 1) ^ 2 * (Real.log (N : ℝ)) ^ 4 := by
      have hlog_sq : 1 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith only [hlog_ge1]
      have h1' : (32 * max (ε * Real.log (N : ℝ)) 1 * Real.log (N : ℝ) + 1) *
          (96 * max (ε * Real.log (N : ℝ)) 1) ≤
          (33 * (ε + 1) * (Real.log (N : ℝ)) ^ 2) * (96 * (ε + 1) * Real.log (N : ℝ)) := by
        refine mul_le_mul (by nlinarith only [hM_le, hlog_ge1, hlog_sq, hε])
          (by nlinarith only [hM_le]) (by positivity) (by positivity)
      have h2' : 1 ≤ (ε + 1) ^ 2 * (Real.log (N : ℝ)) ^ 3 := by
        have hε2 : 1 ≤ (ε + 1) ^ 2 := by nlinarith only [hε]
        have hl3 : 1 ≤ (Real.log (N : ℝ)) ^ 3 := by nlinarith only [hlog_ge1, hlog_sq]
        nlinarith only [hε2, hl3]
      nlinarith only [h1', h2', hlog_ge1]
    have hpow4 : ((N : ℝ) ^ (α / 4)) ^ 4 = (N : ℝ) ^ α := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; ring
    have hcoef_pos : 0 < 20000 * (ε + 1) ^ 2 / c₁ := by positivity
    have hN4_le : Real.log (N : ℝ) ≤ (N : ℝ) ^ (α / 4) := by
      nlinarith only [ha1, hcoef_pos, hlog_ge1]
    have hpow_ge : (20000 * (ε + 1) ^ 2 / c₁) * (Real.log (N : ℝ)) ^ 4 ≤ (N : ℝ) ^ α := by
      have hA : (20000 * (ε + 1) ^ 2 / c₁) * Real.log (N : ℝ) ≤ (N : ℝ) ^ (α / 4) := by
        nlinarith only [ha1, hlog_ge1]
      have hB : (Real.log (N : ℝ)) ^ 3 ≤ ((N : ℝ) ^ (α / 4)) ^ 3 :=
        pow_le_pow_left₀ (by linarith) hN4_le 3
      calc (20000 * (ε + 1) ^ 2 / c₁) * (Real.log (N : ℝ)) ^ 4
          = ((20000 * (ε + 1) ^ 2 / c₁) * Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 3 := by ring
        _ ≤ (N : ℝ) ^ (α / 4) * ((N : ℝ) ^ (α / 4)) ^ 3 :=
            mul_le_mul hA hB (by positivity) (by positivity)
        _ = ((N : ℝ) ^ (α / 4)) ^ 4 := by ring
        _ = (N : ℝ) ^ α := hpow4
    have hmul := mul_le_mul_of_nonneg_left hpow_ge hc₁.le
    rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hc₁)] at hmul
    linarith only [hnum, hmul]
  · -- Exponent bound for √p * exp(...)
    have hden_pos : 0 < 16 * max (ε * Real.log (N : ℝ)) 1 * (c₂ * (N : ℝ) ^ α) ^ 2 := by
      positivity
    rw [le_div_iff₀ hden_pos]
    have hlog_lhs : Real.log (Real.sqrt (c₂ * (N : ℝ) ^ α) * Real.log (N : ℝ)) ≤
        (Real.log (c₂ + 1) + 4) * Real.log (N : ℝ) := by
      have hsqrt_pos : 0 < Real.sqrt (c₂ * (N : ℝ) ^ α) := Real.sqrt_pos.mpr (by positivity)
      rw [Real.log_mul (ne_of_gt hsqrt_pos) (by linarith), Real.log_sqrt (by positivity),
        Real.log_mul (ne_of_gt hc₂_pos) (by positivity), Real.log_rpow hNpos]
      have hll : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (N : ℝ))]
      have hlc : Real.log c₂ ≤ Real.log (c₂ + 1) :=
        Real.log_le_log hc₂_pos (by linarith)
      have hlc_nn : 0 ≤ Real.log (c₂ + 1) := Real.log_nonneg (by linarith)
      have hα_lt1 : α < 1 := by linarith only [hβ_lt1, hβ_gt_3α, hα0]
      nlinarith only [hll, hlc, hlc_nn, hlog_ge1, hα0, hα_lt1]
    have hpow_sq : (c₂ * (N : ℝ) ^ α) ^ 2 = c₂ ^ 2 * (N : ℝ) ^ (2 * α) := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ α), ← Real.rpow_mul hNpos.le]
      congr 2; ring
    rw [hpow_sq]
    have hprod_le : Real.log (Real.sqrt (c₂ * (N : ℝ) ^ α) * Real.log (N : ℝ)) *
        (16 * max (ε * Real.log (N : ℝ)) 1 * (c₂ ^ 2 * (N : ℝ) ^ (2 * α))) ≤
        (32 * (ε + 1) * (c₂ ^ 2 + 1) * (Real.log (c₂ + 1) + 4) * Real.log (N : ℝ)) *
          Real.log (N : ℝ) * (N : ℝ) ^ (2 * α) := by
      have hlc_nn : 0 ≤ Real.log (c₂ + 1) := Real.log_nonneg (by linarith)
      have h1' : Real.log (Real.sqrt (c₂ * (N : ℝ) ^ α) * Real.log (N : ℝ)) *
          (16 * max (ε * Real.log (N : ℝ)) 1) ≤
          ((Real.log (c₂ + 1) + 4) * Real.log (N : ℝ)) * (16 * (ε + 1) * Real.log (N : ℝ)) := by
        have hA := le_total (0 : ℝ) (Real.log (Real.sqrt (c₂ * (N : ℝ) ^ α) * Real.log (N : ℝ)))
        rcases hA with hnn | hnp
        · exact mul_le_mul hlog_lhs (by nlinarith only [hM_le]) (by positivity) (by positivity)
        · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hnp (by positivity)) (by positivity)
      have h2' : c₂ ^ 2 ≤ c₂ ^ 2 + 1 := by linarith
      calc _ = (Real.log (Real.sqrt (c₂ * (N : ℝ) ^ α) * Real.log (N : ℝ)) *
              (16 * max (ε * Real.log (N : ℝ)) 1)) * (c₂ ^ 2 * (N : ℝ) ^ (2 * α)) := by ring
        _ ≤ (((Real.log (c₂ + 1) + 4) * Real.log (N : ℝ)) * (16 * (ε + 1) * Real.log (N : ℝ))) *
              ((c₂ ^ 2 + 1) * (N : ℝ) ^ (2 * α)) := by
            have hnn1 : 0 ≤ c₂ ^ 2 * (N : ℝ) ^ (2 * α) := by positivity
            have hnn2 : 0 ≤ ((Real.log (c₂ + 1) + 4) * Real.log (N : ℝ)) *
                (16 * (ε + 1) * Real.log (N : ℝ)) := by positivity
            calc _ ≤ (((Real.log (c₂ + 1) + 4) * Real.log (N : ℝ)) *
                    (16 * (ε + 1) * Real.log (N : ℝ))) * (c₂ ^ 2 * (N : ℝ) ^ (2 * α)) :=
                  mul_le_mul_of_nonneg_right h1' hnn1
              _ ≤ _ := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right h2' (by positivity)) hnn2
        _ ≤ _ := by
            have hnn : 0 ≤ (ε + 1) * (c₂ ^ 2 + 1) * (Real.log (c₂ + 1) + 4) *
                (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (2 * α) := by positivity
            nlinarith only [hnn]
    have hpow_3 : (N : ℝ) ^ ((β - 2 * α) / 3) * (N : ℝ) ^ ((β - 2 * α) / 3) *
        (N : ℝ) ^ ((β - 2 * α) / 3) * (N : ℝ) ^ (2 * α) = (N : ℝ) ^ β := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 1; ring
    have hlog_le_e : Real.log (N : ℝ) ≤ (N : ℝ) ^ ((β - 2 * α) / 3) := by
      have hlc_nn : 0 ≤ Real.log (c₂ + 1) := Real.log_nonneg (by linarith)
      have hc2_nn : 0 ≤ c₂ ^ 2 := by positivity
      have h12 : (1 : ℝ) ≤ (ε + 1) * (c₂ ^ 2 + 1) :=
        by nlinarith only [hε, hc2_nn]
      have hbig : 1 ≤ 32 * (ε + 1) * (c₂ ^ 2 + 1) * (Real.log (c₂ + 1) + 4) := by
        nlinarith only [h12, hlc_nn]
      nlinarith only [hE1, hbig, hlog_ge1]
    have h1_le_e : (1 : ℝ) ≤ (N : ℝ) ^ ((β - 2 * α) / 3) := by linarith only [hE2]
    calc _ ≤ (32 * (ε + 1) * (c₂ ^ 2 + 1) * (Real.log (c₂ + 1) + 4) * Real.log (N : ℝ)) *
            Real.log (N : ℝ) * (N : ℝ) ^ (2 * α) := hprod_le
      _ ≤ (N : ℝ) ^ ((β - 2 * α) / 3) * (N : ℝ) ^ ((β - 2 * α) / 3) * (N : ℝ) ^ (2 * α) := by
          have hA := mul_le_mul hE1 hlog_le_e (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hA (by positivity)
      _ ≤ (N : ℝ) ^ ((β - 2 * α) / 3) * (N : ℝ) ^ ((β - 2 * α) / 3) *
            (N : ℝ) ^ ((β - 2 * α) / 3) * (N : ℝ) ^ (2 * α) := by
          have hnn : 0 ≤ (N : ℝ) ^ ((β - 2 * α) / 3) * (N : ℝ) ^ ((β - 2 * α) / 3) *
              (N : ℝ) ^ (2 * α) := by positivity
          nlinarith only [h1_le_e, hnn]
      _ = (N : ℝ) ^ β := hpow_3
  · -- First Chebyshev term: 72 * ℓ / (N^β / (16 M))² ≤ 1 / log N
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    have hδ_le1 : (N : ℝ) ^ δ ≤ (N : ℝ) := by
      calc (N : ℝ) ^ δ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hδ.le
        _ = (N : ℝ) := Real.rpow_one _
    have hM_sq : (max (ε * Real.log (N : ℝ)) 1) ^ 2 ≤ ((ε + 1) * Real.log (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hM_le 2
    have h2β_eq : ((N : ℝ) ^ β) ^ 2 = (N : ℝ) ^ (2 * β - 1) * (N : ℝ) := by
      calc ((N : ℝ) ^ β) ^ 2
          = (N : ℝ) ^ (β * (2 : ℕ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
        _ = (N : ℝ) ^ ((2 * β - 1) + 1) := by congr 1; push_cast; ring
        _ = (N : ℝ) ^ (2 * β - 1) * (N : ℝ) := by rw [Real.rpow_add hNpos, Real.rpow_one]
    have hpow5 : ((N : ℝ) ^ ((2 * β - 1) / 5)) ^ 5 = (N : ℝ) ^ (2 * β - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; ring
    have hε3_pos : 0 < (ε + 1) ^ 3 := by positivity
    have hlog_le_c : Real.log (N : ℝ) ≤ (N : ℝ) ^ ((2 * β - 1) / 5) := by
      nlinarith only [hC1, hε3_pos, hlog_ge1]
    have hbig : 72 * (4 * max (ε * Real.log (N : ℝ)) 1 * (N : ℝ) + (N : ℝ) ^ δ + (N : ℝ)) *
        Real.log (N : ℝ) * (16 * max (ε * Real.log (N : ℝ)) 1) ^ 2 ≤
        200000 * (ε + 1) ^ 3 * (Real.log (N : ℝ)) ^ 4 * (N : ℝ) := by
      have hM_ge1' : (1 : ℝ) ≤ (ε + 1) * Real.log (N : ℝ) := by nlinarith only [hε, hlog_ge1]
      have h1' : 4 * max (ε * Real.log (N : ℝ)) 1 * (N : ℝ) + (N : ℝ) ^ δ + (N : ℝ) ≤
          6 * (ε + 1) * Real.log (N : ℝ) * (N : ℝ) := by
        nlinarith only [hM_le, hδ_le1, hNR, hM_ge1']
      have h2' : (16 * max (ε * Real.log (N : ℝ)) 1) ^ 2 ≤
          256 * (ε + 1) ^ 2 * (Real.log (N : ℝ)) ^ 2 := by
        rw [mul_pow]; nlinarith only [hM_sq]
      calc _ ≤ 72 * (6 * (ε + 1) * Real.log (N : ℝ) * (N : ℝ)) * Real.log (N : ℝ) *
              (256 * (ε + 1) ^ 2 * (Real.log (N : ℝ)) ^ 2) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' (by norm_num))
                (by positivity))
              h2' (by positivity) (by positivity)
        _ = 110592 * (ε + 1) ^ 3 * (Real.log (N : ℝ)) ^ 4 * (N : ℝ) := by ring
        _ ≤ 200000 * (ε + 1) ^ 3 * (Real.log (N : ℝ)) ^ 4 * (N : ℝ) := by
            have hnn : 0 ≤ (ε + 1) ^ 3 * (Real.log (N : ℝ)) ^ 4 * (N : ℝ) := by positivity
            nlinarith only [hnn]
    have hpoly_le : 200000 * (ε + 1) ^ 3 * (Real.log (N : ℝ)) ^ 4 ≤ (N : ℝ) ^ (2 * β - 1) := by
      have hA : 200000 * (ε + 1) ^ 3 * Real.log (N : ℝ) ≤ (N : ℝ) ^ ((2 * β - 1) / 5) := by
        nlinarith only [hC1, hlog_ge1]
      have hB : (Real.log (N : ℝ)) ^ 3 ≤ ((N : ℝ) ^ ((2 * β - 1) / 5)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hlog_le_c 3
      have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ ((2 * β - 1) / 5) := by linarith only [hC2]
      calc 200000 * (ε + 1) ^ 3 * (Real.log (N : ℝ)) ^ 4
          = (200000 * (ε + 1) ^ 3 * Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 3 := by ring
        _ ≤ (N : ℝ) ^ ((2 * β - 1) / 5) * ((N : ℝ) ^ ((2 * β - 1) / 5)) ^ 3 :=
            mul_le_mul hA hB (by positivity) (by positivity)
        _ ≤ (N : ℝ) ^ ((2 * β - 1) / 5) * ((N : ℝ) ^ ((2 * β - 1) / 5)) ^ 3 *
              (N : ℝ) ^ ((2 * β - 1) / 5) := by
            have hnn : 0 ≤ (N : ℝ) ^ ((2 * β - 1) / 5) * ((N : ℝ) ^ ((2 * β - 1) / 5)) ^ 3 := by
              positivity
            nlinarith only [h1_le, hnn]
        _ = ((N : ℝ) ^ ((2 * β - 1) / 5)) ^ 5 := by ring
        _ = (N : ℝ) ^ (2 * β - 1) := hpow5
    rw [div_pow, one_mul,
      le_div_iff₀ (by positivity : (0 : ℝ) < (16 * max (ε * Real.log (N : ℝ)) 1) ^ 2)]
    rw [h2β_eq]
    exact hbig.trans (mul_le_mul_of_nonneg_right hpoly_le hNpos.le)
  · -- Second Chebyshev term: 72 * (2 N^β) / (N^β / (8 M))² ≤ 1 / log N
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    rw [div_pow, one_mul,
      le_div_iff₀ (by positivity : (0 : ℝ) < (8 * max (ε * Real.log (N : ℝ)) 1) ^ 2)]
    have hM_sq : (8 * max (ε * Real.log (N : ℝ)) 1) ^ 2 ≤
        64 * (ε + 1) ^ 2 * (Real.log (N : ℝ)) ^ 2 := by
      rw [mul_pow]
      have hsq := pow_le_pow_left₀ (by positivity) hM_le 2
      nlinarith only [hsq]
    have hpow4 : ((N : ℝ) ^ (β / 4)) ^ 4 = (N : ℝ) ^ β := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; ring
    have hε2_pos : 0 < (ε + 1) ^ 2 := by positivity
    have hlog_le_d : Real.log (N : ℝ) ≤ (N : ℝ) ^ (β / 4) := by
      nlinarith only [hD1, hε2_pos, hlog_ge1]
    have hpoly : 9216 * (ε + 1) ^ 2 * (Real.log (N : ℝ)) ^ 3 ≤ (N : ℝ) ^ β := by
      have hA : 9216 * (ε + 1) ^ 2 * Real.log (N : ℝ) ≤ (N : ℝ) ^ (β / 4) := by
        nlinarith only [hD1, hε2_pos, hlog_ge1]
      have hB : (Real.log (N : ℝ)) ^ 2 ≤ ((N : ℝ) ^ (β / 4)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlog_le_d 2
      have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ (β / 4) := by linarith only [hD2]
      calc 9216 * (ε + 1) ^ 2 * (Real.log (N : ℝ)) ^ 3
          = (9216 * (ε + 1) ^ 2 * Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2 := by ring
        _ ≤ (N : ℝ) ^ (β / 4) * ((N : ℝ) ^ (β / 4)) ^ 2 :=
            mul_le_mul hA hB (by positivity) (by positivity)
        _ ≤ (N : ℝ) ^ (β / 4) * ((N : ℝ) ^ (β / 4)) ^ 2 * (N : ℝ) ^ (β / 4) := by
            have hnn : 0 ≤ (N : ℝ) ^ (β / 4) * ((N : ℝ) ^ (β / 4)) ^ 2 := by positivity
            nlinarith only [h1_le, hnn]
        _ = ((N : ℝ) ^ (β / 4)) ^ 4 := by ring
        _ = (N : ℝ) ^ β := hpow4
    have h1' : 72 * (2 * (N : ℝ) ^ β) * Real.log (N : ℝ) *
        (8 * max (ε * Real.log (N : ℝ)) 1) ^ 2 ≤
        9216 * (ε + 1) ^ 2 * (Real.log (N : ℝ)) ^ 3 * (N : ℝ) ^ β := by
      calc _ ≤ 72 * (2 * (N : ℝ) ^ β) * Real.log (N : ℝ) *
              (64 * (ε + 1) ^ 2 * (Real.log (N : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hM_sq (by positivity)
        _ = 9216 * (ε + 1) ^ 2 * (Real.log (N : ℝ)) ^ 3 * (N : ℝ) ^ β := by ring
    have h2' : 9216 * (ε + 1) ^ 2 * (Real.log (N : ℝ)) ^ 3 * (N : ℝ) ^ β ≤
        ((N : ℝ) ^ β) ^ 2 := by
      rw [sq ((N : ℝ) ^ β)]; exact mul_le_mul_of_nonneg_right hpoly (by positivity)
    linarith only [h1', h2']

private theorem biased_hs_pow {m d : ℕ} {β ε : ℝ}
    (hβ_lt1 : β < 1) (h96ε : 96 * ε * Real.log 2 = (1 - β) / 8)
    (hNR : (10 : ℝ) ≤ ((2 * m : ℕ) : ℝ)) (hlogN_ge1 : (1 : ℝ) ≤ Real.log ((2 * m : ℕ) : ℝ))
    (h16β : 16 ≤ ((2 * m : ℕ) : ℝ) ^ β)
    (h4000 : 4000 * (ε + 1) ^ 2 * (Real.log ((2 * m : ℕ) : ℝ)) ^ 2 ≤
      ((2 * m : ℕ) : ℝ) ^ ((1 - β) / 2))
    (h100g : 100 * ((2 * m : ℕ) : ℝ) ^ ((1 - β) / 4) ≤ ((2 * m : ℕ) : ℝ) ^ ((1 - β) / 2))
    (hd1 : 1 ≤ d) (hd_bound : (d : ℝ) ^ 2 ≤ ε * Real.log ((2 * m : ℕ) : ℝ)) :
    8 * ((2 * m : ℕ) : ℝ) ^ β ≤
      ((m / (194 * d ^ 3) : ℕ) : ℝ) * ((2 : ℝ) ^ (96 * d ^ 2))⁻¹ := by
  let N : ℕ := 2 * m
  set gap : ℝ := 1 - β
  have hgap : 0 < gap := by simp only [gap]; linarith only [hβ_lt1]
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith only [hNR]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith only [hNR]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2pow : (2 : ℝ) ^ (96 * d ^ 2) ≤ (N : ℝ) ^ (gap / 8) := by
    have h1 : (2 : ℝ) ^ (96 * d ^ 2) = Real.exp ((96 * (d : ℝ) ^ 2) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    have h2 : (96 * (d : ℝ) ^ 2) * Real.log 2 ≤ (gap / 8) * Real.log (N : ℝ) := by
      rw [← h96ε]; nlinarith only [hd_bound, hlog2_pos]
    rw [h1, Real.rpow_def_of_pos hNpos, mul_comm (Real.log (N : ℝ))]
    exact Real.exp_le_exp.mpr h2
  have hd3 : (d : ℝ) ^ 3 ≤ ((ε + 1) * Real.log (N : ℝ)) ^ 2 := by
    have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hd2R : (d : ℝ) ^ 2 ≤ (ε + 1) * Real.log (N : ℝ) := by nlinarith only [hd_bound, hlogN_ge1]
    have h1 : (d : ℝ) ^ 3 ≤ ((d : ℝ) ^ 2) ^ 2 := by nlinarith only [hd1R]
    exact h1.trans (pow_le_pow_left₀ (by positivity) hd2R 2)
  have hdiv_ge : (N : ℝ) / (388 * (d : ℝ) ^ 3) - 1 ≤ ((m / (194 * d ^ 3) : ℕ) : ℝ) := by
    have hnat := Nat.lt_mul_div_succ m (by positivity : 0 < 194 * d ^ 3)
    have hR : (m : ℝ) < (194 * (d : ℝ) ^ 3) * (((m / (194 * d ^ 3) : ℕ) : ℝ) + 1) := by
      exact_mod_cast hnat
    have hN_eq : (N : ℝ) = 2 * (m : ℝ) := by simp only [N]; push_cast; ring
    rw [hN_eq, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith only [hR]
  have hmul_den : 20 * (388 * (d : ℝ) ^ 3) ≤ 4000 * (ε + 1) ^ 2 * (Real.log (N : ℝ)) ^ 2 +
      4000 * (ε + 1) ^ 2 * (Real.log (N : ℝ)) ^ 2 := by
    have hp := mul_pow (ε + 1) (Real.log (N : ℝ)) 2
    nlinarith only [hd3, hp]
  have hden_le : 16 * (388 * (d : ℝ) ^ 3) * (2 : ℝ) ^ (96 * d ^ 2) ≤ (N : ℝ) ^ gap := by
    have h1 : 16 * (388 * (d : ℝ) ^ 3) ≤ 2 * (N : ℝ) ^ (gap / 2) := by
      have hd3_nn : 0 ≤ (d : ℝ) ^ 3 := by positivity
      linarith only [hmul_den, h4000, hd3_nn]
    have h2 : (2 : ℝ) ^ (96 * d ^ 2) ≤ (N : ℝ) ^ (gap / 8) := h2pow
    have h3 : 2 * (N : ℝ) ^ (gap / 2) * (N : ℝ) ^ (gap / 8) ≤ (N : ℝ) ^ gap := by
      have hpow1 : (N : ℝ) ^ (gap / 2) * (N : ℝ) ^ (gap / 4) * (N : ℝ) ^ (gap / 4) =
          (N : ℝ) ^ gap := by
        rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
      have hge1 : (2 : ℝ) ≤ (N : ℝ) ^ (gap / 4) := by
        have hg4_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (gap / 4) := Real.one_le_rpow hN1 (by positivity)
        have hpow2 : (N : ℝ) ^ (gap / 4) * (N : ℝ) ^ (gap / 4) = (N : ℝ) ^ (gap / 2) := by
          rw [← Real.rpow_add hNpos]; congr 1; ring
        nlinarith only [h100g, hg4_ge1, hpow2]
      have hg8_le_g4 : (N : ℝ) ^ (gap / 8) ≤ (N : ℝ) ^ (gap / 4) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hgap])
      have hnn : 0 ≤ (N : ℝ) ^ (gap / 2) := by positivity
      calc 2 * (N : ℝ) ^ (gap / 2) * (N : ℝ) ^ (gap / 8)
          ≤ (N : ℝ) ^ (gap / 4) * (N : ℝ) ^ (gap / 2) * (N : ℝ) ^ (gap / 4) := by
            have hA : 2 * (N : ℝ) ^ (gap / 2) ≤ (N : ℝ) ^ (gap / 4) * (N : ℝ) ^ (gap / 2) :=
              mul_le_mul_of_nonneg_right hge1 hnn
            exact mul_le_mul hA hg8_le_g4 (by positivity) (by positivity)
        _ = (N : ℝ) ^ (gap / 2) * (N : ℝ) ^ (gap / 4) * (N : ℝ) ^ (gap / 4) := by ring
        _ = (N : ℝ) ^ gap := hpow1
    exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans h3
  have hN_split : (N : ℝ) = (N : ℝ) ^ β * (N : ℝ) ^ gap := by
    rw [← Real.rpow_add hNpos]; simp only [gap, add_sub_cancel, Real.rpow_one]
  have hratio : 16 * (N : ℝ) ^ β * (2 : ℝ) ^ (96 * d ^ 2) ≤ (N : ℝ) / (388 * (d : ℝ) ^ 3) := by
    rw [le_div_iff₀ (by positivity)]
    calc 16 * (N : ℝ) ^ β * (2 : ℝ) ^ (96 * d ^ 2) * (388 * (d : ℝ) ^ 3)
        = (N : ℝ) ^ β * (16 * (388 * (d : ℝ) ^ 3) * (2 : ℝ) ^ (96 * d ^ 2)) := by ring
      _ ≤ (N : ℝ) ^ β * (N : ℝ) ^ gap := mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = (N : ℝ) := hN_split.symm
  have h1_le : (1 : ℝ) ≤ 8 * (N : ℝ) ^ β * (2 : ℝ) ^ (96 * d ^ 2) := by
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (96 * d ^ 2) := one_le_pow₀ (by norm_num)
    nlinarith only [h16β, h2ge1]
  have hmul_ge : 8 * (N : ℝ) ^ β * (2 : ℝ) ^ (96 * d ^ 2) ≤ ((m / (194 * d ^ 3) : ℕ) : ℝ) := by
    linarith only [hdiv_ge, hratio, h1_le]
  rwa [← div_eq_mul_inv, le_div_iff₀ (by positivity)]

/-- Theorem C.2 (`thm:lower_bound_biased_noise`): Unconditional classical hardness against
`pmmajmod_p` with biased i.i.d. Bernoulli input bits of ANY bias `|b| < 1/2`.
For all `δ < 1`, `α ∈ (max(0, δ/3), 1/3)`, and `0 < c₁ ≤ c₂`, there exist `ε > 0`, `C > 0`,
and `N₀ : ℕ` such that for all even `N = 2 m ≥ N₀`, every prime `p ∈ [c₁ N^α, c₂ N^α]`,
every bias `b` with `|b| < 1/2`, every `ℓ ≤ (bernoulliEntropy b)⁻¹ * N + N^δ`, and every
`d`-local function `f : {0, 1}^ℓ → {0, 1}^{N + 1}` with `d² ≤ ε * log N`,
`TVD(f(B_b^{⊗ ℓ}), (X, pmmajmod_p(X))) ≥ 1/2 - C / log N`. -/
theorem thm_lower_bound_biased_noise {δ α c₁ c₂ : ℝ}
    (hδ : δ < 1) (hα0 : 0 < α) (hδα : δ / 3 < α) (hα1 : α < 1 / 3)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ ε > 0, ∃ C > 0, ∃ N₀ : ℕ, ∀ (m : ℕ), N₀ ≤ 2 * m →
      ∀ p : ℕ, Nat.Prime p →
        c₁ * ((2 * m : ℕ) : ℝ) ^ α ≤ (p : ℝ) →
        (p : ℝ) ≤ c₂ * ((2 * m : ℕ) : ℝ) ^ α →
      ∀ (b : ℝ) (hb : |b| < 1 / 2),
      ∀ ℓ : ℕ, (ℓ : ℝ) ≤ (bernoulliEntropy b)⁻¹ * ((2 * m : ℕ) : ℝ) + ((2 * m : ℕ) : ℝ) ^ δ →
      ∀ d : ℕ, (d : ℝ) ^ 2 ≤ ε * Real.log ((2 * m : ℕ) : ℝ) →
      ∀ f : (Fin ℓ → Bool) → Fin (2 * m + 1) → Bool, IsLocalFunction d f →
        (1 / 2 : ℝ) - C / Real.log ((2 * m : ℕ) : ℝ) ≤
          tvd ((iidBernoulliPMF ℓ b hb.le).map f) (targetDist (pmmajmod p)) := by
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set β : ℝ := (1 + max (max (3 * α) δ) (3 / 4)) / 2
  have hβ_lt1 : β < 1 := by
    simp only [β]
    have : max (max (3 * α) δ) (3 / 4) < 1 :=
      max_lt (max_lt (by linarith) hδ) (by norm_num)
    linarith
  have hβ_gt_3α : 3 * α < β := by
    simp only [β]
    have h1 : 3 * α ≤ max (max (3 * α) δ) (3 / 4) := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : max (max (3 * α) δ) (3 / 4) < 1 := max_lt (max_lt (by linarith) hδ) (by norm_num)
    linarith
  have hβ_gt_δ : δ < β := by
    simp only [β]
    have h1 : δ ≤ max (max (3 * α) δ) (3 / 4) := le_trans (le_max_right _ _) (le_max_left _ _)
    have h2 : max (max (3 * α) δ) (3 / 4) < 1 := max_lt (max_lt (by linarith) hδ) (by norm_num)
    linarith
  have hβ_gt_34 : (3 / 4 : ℝ) < β := by
    simp only [β]
    have h1 : (3 / 4 : ℝ) ≤ max (max (3 * α) δ) (3 / 4) := le_max_right _ _
    have h2 : max (max (3 * α) δ) (3 / 4) < 1 := max_lt (max_lt (by linarith) hδ) (by norm_num)
    linarith
  set gap : ℝ := 1 - β
  have hgap : 0 < gap := by simp only [gap]; linarith
  set ε : ℝ := gap / (768 * Real.log 2)
  have hε : 0 < ε := by positivity
  have h96ε : 96 * ε * Real.log 2 = gap / 8 := by
    simp only [ε]; field_simp [ne_of_gt hlog2_pos]; ring
  have hev1 := eventually_biased_thresholds_1 hα0 hc₁ hβ_lt1 hβ_gt_δ hβ_gt_34 hε
  have hev2 := eventually_biased_thresholds_2 hδ hα0 hc₁ hc₂_pos hβ_lt1 hβ_gt_3α hβ_gt_34 hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
  refine ⟨ε, hε, 7, by norm_num, max N₀ 10, ?_⟩
  intro m hmN₀ p hp hp_lo hp_hi b hb ℓ hℓ d hd_bound f hloc
  let N : ℕ := 2 * m
  have hN_ge : N₀ ≤ N := le_trans (le_max_left _ _) hmN₀
  have hN10 : 10 ≤ N := le_trans (le_max_right _ _) hmN₀
  have hNR : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have : Real.exp 1 ≤ (N : ℝ) := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by linarith)).mpr this
  obtain ⟨⟨_, h3c1, h96c1, h8sq, h16β, hlogN_leN, hlogN_g8, h4000, h100g, hδβ_cond, h32β⟩,
    ⟨h8ll, herr_p, herr_exp, herr_c1, herr_c2⟩⟩ := hN₀ N hN_ge
  clear hev1 hev2 hN₀
  -- Handle d = 0 (constant function f) directly: TVD(δ_{z₀}, targetDist) ≥ 1 - 2^{-N} ≥ 1/2
  by_cases hd0 : d = 0
  · subst hd0
    let z₀ : Fin (2 * m + 1) → Bool := f (fun _ => false)
    have hf_const : ∀ u : Fin ℓ → Bool, f u = z₀ := by
      intro u; funext o
      exact eq_of_agree_depInputs f o fun k hk => by
        have h0 : (depInputs f o).card = 0 := Nat.eq_zero_of_le_zero (hloc o)
        exact absurd hk (by rw [Finset.card_eq_zero.mp h0]; simp)
    have hmap_pure : ((iidBernoulliPMF ℓ b hb.le).map f z₀).toReal = 1 := by
      rw [PMF.map_apply, tsum_fintype]
      have htot : ∑ u : Fin ℓ → Bool, iidBernoulliPMF ℓ b hb.le u = 1 := by
        have h := PMF.tsum_coe (iidBernoulliPMF ℓ b hb.le)
        rwa [tsum_fintype] at h
      refine (congrArg ENNReal.toReal ?_).trans ENNReal.toReal_one
      exact (Finset.sum_congr rfl fun u _ => by simp [hf_const u]).trans htot
    have hq_z₀ : (targetDist (pmmajmod p) z₀).toReal ≤ 1 / 2 := by
      rw [targetDist_apply]
      split_ifs
      · calc (2 : ℝ)⁻¹ ^ (2 * m) ≤ (2 : ℝ)⁻¹ ^ 1 :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          _ = 1 / 2 := by norm_num
      · norm_num
    have htvd := abs_prob_sub_le_tvd ((iidBernoulliPMF ℓ b hb.le).map f)
      (targetDist (pmmajmod p)) {z₀}
    simp only [Finset.sum_singleton, hmap_pure] at htvd
    have hge : (1 / 2 : ℝ) ≤ 1 - (targetDist (pmmajmod p) z₀).toReal := by linarith only [hq_z₀]
    have hpos : (0 : ℝ) ≤ 7 / Real.log (N : ℝ) := by positivity
    linarith only [hge, (le_abs_self _).trans htvd, hpos]
  have hd1 : 1 ≤ d := by omega
  have hd_sq_M : (d : ℝ) ^ 2 ≤ max (ε * Real.log (N : ℝ)) 1 :=
    hd_bound.trans (le_max_left _ _)
  -- Split on high-bias vs low-bias regime!
  by_cases hbias : 1 - 4 * b ^ 2 ≤ (2 * (d : ℝ)) ^ (-Real.log 4)
  · -- HIGH BIAS REGIME: apply Lemma C.3 (`lem_high_bias_bound`)!
    have hbias' : (1 / 4 : ℝ) * (1 - ((2 * (d : ℝ))⁻¹) ^ Real.log 4) ≤ b ^ 2 := by
      have heq : ((2 * (d : ℝ))⁻¹) ^ Real.log 4 = (2 * (d : ℝ)) ^ (-Real.log 4) := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      rw [heq]; linarith only [hbias]
    have hlem := lem_high_bias_bound (by omega : 1 ≤ N) hd1 f hloc hb.le hbias' (pmmajmod p)
    have hinvN : 1 / (N : ℝ) ≤ 7 / Real.log (N : ℝ) := by
      rw [div_le_div_iff₀ (by linarith only [hNR]) (by linarith only [hlogN_ge1])]
      linarith only [hlogN_leN, hNR]
    linarith only [hlem, hinvN]
  · -- LOW BIAS REGIME: 1 - 4 b² > (2 d)^{-log 4} ≥ 1 / (4 d²)
    push Not at hbias
    have h1m_ge : (4 * (d : ℝ) ^ 2)⁻¹ < 1 - 4 * b ^ 2 := by
      have hlog4_lt2 : Real.log 4 < 2 := by
        have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
        linarith [Real.log_two_lt_d9]
      have h2d_ge1 : (1 : ℝ) ≤ 2 * (d : ℝ) := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        linarith
      have hpow : (2 * (d : ℝ)) ^ (-(2 : ℝ)) ≤ (2 * (d : ℝ)) ^ (-Real.log 4) :=
        Real.rpow_le_rpow_of_exponent_le h2d_ge1 (by linarith)
      have hpow_eq : (2 * (d : ℝ)) ^ (-(2 : ℝ)) = (4 * (d : ℝ) ^ 2)⁻¹ := by
        rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]; ring
      linarith only [hbias, hpow, hpow_eq]
    have hM_pos : 0 < max (ε * Real.log (N : ℝ)) 1 := by positivity
    have h1m_ge_M : (4 * max (ε * Real.log (N : ℝ)) 1)⁻¹ < 1 - 4 * b ^ 2 := by
      refine lt_of_le_of_lt ?_ h1m_ge
      exact inv_anti₀ (by positivity) (by linarith only [hd_sq_M])
    have hHb_ge : (4 * max (ε * Real.log (N : ℝ)) 1)⁻¹ ≤ bernoulliEntropy b :=
      h1m_ge_M.le.trans (claim_bernoulli_entropy_bounds hb.le).1
    have hHb_pos : 0 < bernoulliEntropy b := bernoulliEntropy_pos hb
    have hk_le : (bernoulliEntropy b)⁻¹ ≤ 4 * max (ε * Real.log (N : ℝ)) 1 := by
      have := inv_anti₀ (by positivity) hHb_ge
      rwa [inv_inv] at this
    -- Pad f to ℓ' = max ℓ N ≥ 2m
    set ℓ' : ℕ := max ℓ N
    have hℓ_le_ℓ' : ℓ ≤ ℓ' := le_max_left ℓ N
    have hN_le_ℓ' : 2 * m ≤ ℓ' := le_max_right ℓ N
    obtain ⟨f', hloc_f', hf'_dist⟩ := pad_iidBernoulli_map hℓ_le_ℓ' f hloc hb.le
    rw [← hf'_dist]
    have hℓ'_bound : (ℓ' : ℝ) ≤
        4 * max (ε * Real.log (N : ℝ)) 1 * (N : ℝ) + (N : ℝ) ^ δ + (N : ℝ) := by
      by_cases hle : ℓ ≤ N
      · have : ℓ' = N := max_eq_right hle
        rw [this]
        have hnn : 0 ≤ 4 * max (ε * Real.log (N : ℝ)) 1 * (N : ℝ) + (N : ℝ) ^ δ := by positivity
        linarith only [hnn]
      · have : ℓ' = ℓ := max_eq_left (by omega)
        rw [this]
        have hmul : (bernoulliEntropy b)⁻¹ * (N : ℝ) ≤ 4 * max (ε * Real.log (N : ℝ)) 1 * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hk_le (by linarith only [hNR])
        linarith only [hℓ, hmul, hNR]
    have hℓ'_H : (ℓ' : ℝ) * bernoulliEntropy b ≤ (N : ℝ) + (N : ℝ) ^ δ := by
      by_cases hle : ℓ ≤ N
      · have : ℓ' = N := max_eq_right hle
        rw [this]
        have hHb1 : bernoulliEntropy b ≤ 1 := bernoulliEntropy_le_one b
        have hmul : (N : ℝ) * bernoulliEntropy b ≤ (N : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hHb1 (by linarith only [hNR])
        have hNδ : 0 ≤ (N : ℝ) ^ δ := by positivity
        linarith only [hmul, hNδ]
      · have : ℓ' = ℓ := max_eq_left (by omega)
        rw [this]
        have hHb1 : bernoulliEntropy b ≤ 1 := bernoulliEntropy_le_one b
        calc (ℓ : ℝ) * bernoulliEntropy b
            ≤ ((bernoulliEntropy b)⁻¹ * (N : ℝ) + (N : ℝ) ^ δ) * bernoulliEntropy b :=
              mul_le_mul_of_nonneg_right hℓ hHb_pos.le
          _ = (N : ℝ) + (N : ℝ) ^ δ * bernoulliEntropy b := by
              rw [add_mul, mul_comm (bernoulliEntropy b)⁻¹, mul_assoc,
                inv_mul_cancel₀ (ne_of_gt hHb_pos), mul_one]
          _ ≤ (N : ℝ) + (N : ℝ) ^ δ := by
              have hNδ : 0 ≤ (N : ℝ) ^ δ := by positivity
              nlinarith only [hHb1, hNδ]
    -- Check parameter conditions for thm_biased_noise_explicit
    have hp_gt2 : 2 < p := by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left h3c1 hc₁.le
        rw [mul_div_cancel₀ _ (ne_of_gt hc₁)] at hmul
        linarith only [hmul, hp_lo]
      exact_mod_cast (by linarith only [hp3] : (2 : ℝ) < (p : ℝ))
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · omega
      · exact h
    have h96 : 96 * d ^ 2 < p := by
      have h1 : (96 * d ^ 2 : ℝ) < (p : ℝ) := by
        have h2 : 96 * (d : ℝ) ^ 2 ≤ 96 * ε * Real.log (N : ℝ) + 96 := by linarith only [hd_bound]
        have h3 := mul_lt_mul_of_pos_left h96c1 hc₁
        rw [mul_div_cancel₀ _ (ne_of_gt hc₁)] at h3
        linarith only [h2, h3, hp_lo]
      exact_mod_cast h1
    have h4dm : 4 * d ≤ m := by
      have hd_le : (d : ℝ) ≤ Real.sqrt (ε * Real.log (N : ℝ)) := by
        have := Real.sqrt_le_sqrt hd_bound
        rwa [Real.sqrt_sq (by positivity)] at this
      have : (8 * d : ℝ) ≤ (N : ℝ) := by linarith
      have : 8 * d ≤ 2 * m := by exact_mod_cast this
      omega
    -- Set N_F = ⌊2 N^β⌋, N_M = ⌊3 N^β⌋, mParam = ⌈2 log N / (1 - 4 b²)⌉, t = 2 log N / log 2
    set N_F : ℕ := Nat.floor (2 * (N : ℝ) ^ β)
    set N_M : ℕ := Nat.floor (3 * (N : ℝ) ^ β)
    set mParam : ℕ := Nat.ceil (2 * Real.log (N : ℝ) / (1 - 4 * b ^ 2))
    set t : ℝ := 2 * Real.log (N : ℝ) / Real.log 2
    have hNF_lo : 2 * (N : ℝ) ^ β - 1 ≤ (N_F : ℝ) := (Nat.sub_one_lt_floor _).le
    have hNF_hi : (N_F : ℝ) ≤ 2 * (N : ℝ) ^ β := Nat.floor_le (by positivity)
    have hNM_lo : 3 * (N : ℝ) ^ β - 1 ≤ (N_M : ℝ) := (Nat.sub_one_lt_floor _).le
    have hNM_hi : (N_M : ℝ) ≤ 3 * (N : ℝ) ^ β := Nat.floor_le (by positivity)
    have hNF_ge : (N : ℝ) ^ β ≤ (N_F : ℝ) := by linarith only [hNF_lo, h16β]
    have hNF_pos : 1 ≤ N_F := by
      have : (1 : ℝ) ≤ (N_F : ℝ) := by linarith only [hNF_ge, h16β]
      exact_mod_cast this
    have hNF_lt_NM : N_F < N_M := by
      have : (N_F : ℝ) < (N_M : ℝ) := by linarith only [hNF_hi, hNM_lo, h16β]
      exact_mod_cast this
    have h1m_pos : 0 < 1 - 4 * b ^ 2 := lt_trans (by positivity) h1m_ge
    have hmParam_hi : (mParam : ℝ) ≤
        8 * max (ε * Real.log (N : ℝ)) 1 * Real.log (N : ℝ) + 1 := by
      have h1 : (mParam : ℝ) < 2 * Real.log (N : ℝ) / (1 - 4 * b ^ 2) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : 2 * Real.log (N : ℝ) / (1 - 4 * b ^ 2) ≤
          2 * Real.log (N : ℝ) / (4 * max (ε * Real.log (N : ℝ)) 1)⁻¹ :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h1m_ge_M.le
      rw [div_inv_eq_mul] at h2
      linarith only [h1, h2]
    have hmParam_le : mParam ≤ (N_M - N_F) / 2 := by
      have hdiff : (N : ℝ) ^ β - 1 ≤ ((N_M - N_F : ℕ) : ℝ) := by
        rw [Nat.cast_sub hNF_lt_NM.le]; linarith only [hNM_lo, hNF_hi]
      have hM_nn : 0 ≤ max (ε * Real.log (N : ℝ)) 1 * Real.log (N : ℝ) := by positivity
      have hmp : (mParam : ℝ) ≤ (N : ℝ) ^ β / 4 - 1 := by linarith only [hmParam_hi, h32β, hM_nn]
      have h1 : 2 * (mParam : ℝ) + 1 ≤ ((N_M - N_F : ℕ) : ℝ) := by linarith only [hdiff, hmp, h16β]
      have h2 : 2 * mParam + 1 ≤ N_M - N_F := by exact_mod_cast h1
      omega
    have hs_pow : 8 * (N : ℝ) ^ β ≤
        ((m / (194 * d ^ 3) : ℕ) : ℝ) * ((2 : ℝ) ^ (96 * d ^ 2))⁻¹ :=
      biased_hs_pow hβ_lt1 h96ε hNR hlogN_ge1 h16β h4000 h100g hd1 hd_bound
    have hNM_cond : (N_M : ℝ) ≤ (1 / 2 : ℝ) *
        (((m / (194 * d ^ 3) : ℕ) : ℝ) * ((2 : ℝ) ^ (96 * d ^ 2))⁻¹) := by
      linarith only [hNM_hi, hs_pow, h16β]
    have ht_cond : (ℓ' : ℝ) * bernoulliEntropy b + t ≤
        (2 * m : ℝ) + (N_F : ℝ) * bernoulliEntropy b / 4 := by
      have ht_le : t ≤ 4 * Real.log (N : ℝ) := by
        simp only [t]
        rw [div_le_iff₀ hlog2_pos]
        nlinarith only [log_two_gt_two_thirds, hlogN_ge1]
      have hNF_H : (N : ℝ) ^ β / (16 * max (ε * Real.log (N : ℝ)) 1) ≤
          (N_F : ℝ) * bernoulliEntropy b / 4 := by
        have h1 : (N : ℝ) ^ β * (4 * max (ε * Real.log (N : ℝ)) 1)⁻¹ ≤
            (N_F : ℝ) * bernoulliEntropy b :=
          mul_le_mul hNF_ge hHb_ge (by positivity) (by positivity)
        have h2 : (N : ℝ) ^ β / (16 * max (ε * Real.log (N : ℝ)) 1) =
            ((N : ℝ) ^ β * (4 * max (ε * Real.log (N : ℝ)) 1)⁻¹) / 4 := by ring
        rw [h2]; linarith only [h1]
      have hN_cast : (N : ℝ) = (2 * m : ℝ) := by simp only [N]; push_cast; ring
      have hM_ge : (N : ℝ) ^ β / (64 * max (ε * Real.log (N : ℝ)) 1) ≤
          (N : ℝ) ^ β / (16 * max (ε * Real.log (N : ℝ)) 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hNβ_nn : 0 ≤ (N : ℝ) ^ β := by positivity
        nlinarith only [hNβ_nn, hM_pos]
      linarith only [hℓ'_H, ht_le, hδβ_cond, hM_ge, hNF_H, hN_cast]
    -- Apply explicit lower bound!
    have hexpl := thm_biased_noise_explicit f' hloc_f' hd1 h4dm hN_le_ℓ' hp hodd h96
      hNF_pos hNF_lt_NM hmParam_le hb hNM_cond ht_cond
    -- Bound each of the 7 error terms by 1 / log N!
    have he1 : (1 / 2 : ℝ) * (2 * |b|) ^ mParam ≤ 1 / Real.log (N : ℝ) := by
      have h2b_le : 2 * |b| ≤ Real.exp (-(1 - 4 * b ^ 2) / 2) := by
        have hsq : (2 * |b|) ^ 2 = 4 * b ^ 2 := by rw [mul_pow, sq_abs]; ring
        have hexp_sq : (Real.exp (-(1 - 4 * b ^ 2) / 2)) ^ 2 = Real.exp (-(1 - 4 * b ^ 2)) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have hle_exp : 4 * b ^ 2 ≤ Real.exp (-(1 - 4 * b ^ 2)) := by
          have := Real.add_one_le_exp (-(1 - 4 * b ^ 2)); linarith
        have hsq2 : (2 * |b|) ^ 2 ≤ (Real.exp (-(1 - 4 * b ^ 2) / 2)) ^ 2 := by
          rw [hsq, hexp_sq]; exact hle_exp
        exact le_of_sq_le_sq hsq2 (Real.exp_pos _).le
      have hpow : (2 * |b|) ^ mParam ≤ Real.exp (-((mParam : ℝ) * (1 - 4 * b ^ 2) / 2)) := by
        calc (2 * |b|) ^ mParam
            ≤ (Real.exp (-(1 - 4 * b ^ 2) / 2)) ^ mParam :=
              pow_le_pow_left₀ (by positivity) h2b_le mParam
          _ = Real.exp (-((mParam : ℝ) * (1 - 4 * b ^ 2) / 2)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
      have hmp_ge : Real.log (N : ℝ) ≤ (mParam : ℝ) * (1 - 4 * b ^ 2) / 2 := by
        have h1 : 2 * Real.log (N : ℝ) / (1 - 4 * b ^ 2) ≤ (mParam : ℝ) := Nat.le_ceil _
        have h2 := (div_le_iff₀ h1m_pos).mp h1
        linarith only [h2]
      have hexp_le : Real.exp (-((mParam : ℝ) * (1 - 4 * b ^ 2) / 2)) ≤ 1 / (N : ℝ) := by
        rw [one_div, ← Real.exp_log (by linarith only [hNR] : (0 : ℝ) < (N : ℝ)),
          ← Real.exp_neg]
        exact Real.exp_le_exp.mpr (by linarith only [hmp_ge])
      have hinvN : 1 / (N : ℝ) ≤ 1 / Real.log (N : ℝ) :=
        one_div_le_one_div_of_le (by linarith only [hlogN_ge1]) hlogN_leN
      have hnn : 0 ≤ (2 * |b|) ^ mParam := by positivity
      linarith only [hpow, hexp_le, hinvN, hnn]
    have he2 : (1 + 2 * (mParam : ℝ) * (96 * d ^ 2 : ℝ)) / (p : ℝ) ≤ 1 / Real.log (N : ℝ) := by
      have hnum : 1 + 2 * (mParam : ℝ) * (96 * (d : ℝ) ^ 2) ≤
          1 + 2 * (32 * max (ε * Real.log (N : ℝ)) 1 * Real.log (N : ℝ) + 1) *
            (96 * max (ε * Real.log (N : ℝ)) 1) := by
        have hM_nn : 0 ≤ max (ε * Real.log (N : ℝ)) 1 * Real.log (N : ℝ) := by positivity
        have h1 : (mParam : ℝ) ≤ 32 * max (ε * Real.log (N : ℝ)) 1 * Real.log (N : ℝ) + 1 := by
          linarith only [hmParam_hi, hM_nn]
        have h2 : 96 * (d : ℝ) ^ 2 ≤ 96 * max (ε * Real.log (N : ℝ)) 1 := by
          linarith only [hd_sq_M]
        have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
        linarith only [h3]
      calc (1 + 2 * (mParam : ℝ) * (96 * d ^ 2 : ℝ)) / (p : ℝ)
          ≤ (1 + 2 * (32 * max (ε * Real.log (N : ℝ)) 1 * Real.log (N : ℝ) + 1) *
              (96 * max (ε * Real.log (N : ℝ)) 1)) / (c₁ * (N : ℝ) ^ α) :=
            div_le_div₀ (by positivity) hnum (by positivity) hp_lo
        _ ≤ 1 / Real.log (N : ℝ) := herr_p
    have he3 : Real.sqrt p * Real.exp (-(((N_M - N_F) / 2 - mParam : ℕ) : ℝ) *
        (1 - 4 * |b| ^ 2) / (p : ℝ) ^ 2) ≤ 1 / Real.log (N : ℝ) := by
      have hdiff_ge : (N : ℝ) ^ β / 4 ≤ (((N_M - N_F) / 2 - mParam : ℕ) : ℝ) := by
        have h1 : (N_M - N_F : ℕ) ≤ 2 * ((N_M - N_F) / 2) + 1 := by omega
        have h1R : ((N_M - N_F : ℕ) : ℝ) ≤ 2 * (((N_M - N_F) / 2 : ℕ) : ℝ) + 1 := by
          exact_mod_cast h1
        have hsub : ((N_M - N_F : ℕ) : ℝ) = (N_M : ℝ) - (N_F : ℝ) := Nat.cast_sub hNF_lt_NM.le
        rw [Nat.cast_sub hmParam_le]
        have hM_nn : 0 ≤ max (ε * Real.log (N : ℝ)) 1 * Real.log (N : ℝ) := by positivity
        have hmp : (mParam : ℝ) ≤ (N : ℝ) ^ β / 4 - 1 := by linarith only [hmParam_hi, h32β, hM_nn]
        linarith only [h1R, hsub, hNM_lo, hNF_hi, hmp]
      have harg_ge : (N : ℝ) ^ β / (16 * max (ε * Real.log (N : ℝ)) 1 * (c₂ * (N : ℝ) ^ α) ^ 2) ≤
          (((N_M - N_F) / 2 - mParam : ℕ) : ℝ) * (1 - 4 * |b| ^ 2) / (p : ℝ) ^ 2 := by
        have hsq_b : |b| ^ 2 = b ^ 2 := sq_abs b
        rw [hsq_b]
        have hnum : (N : ℝ) ^ β / 4 * (4 * max (ε * Real.log (N : ℝ)) 1)⁻¹ ≤
            (((N_M - N_F) / 2 - mParam : ℕ) : ℝ) * (1 - 4 * b ^ 2) :=
          mul_le_mul hdiff_ge h1m_ge_M.le (by positivity) (by positivity)
        have hden : (p : ℝ) ^ 2 ≤ (c₂ * (N : ℝ) ^ α) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hp_hi 2
        have hp_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
        calc (N : ℝ) ^ β / (16 * max (ε * Real.log (N : ℝ)) 1 * (c₂ * (N : ℝ) ^ α) ^ 2)
            = ((N : ℝ) ^ β / 4 * (4 * max (ε * Real.log (N : ℝ)) 1)⁻¹) /
                (c₂ * (N : ℝ) ^ α) ^ 2 := by ring
          _ ≤ (((N_M - N_F) / 2 - mParam : ℕ) : ℝ) * (1 - 4 * b ^ 2) / (p : ℝ) ^ 2 :=
              div_le_div₀ (by positivity) hnum hp_pos hden
      have hsqrt_le : Real.sqrt (p : ℝ) ≤ Real.sqrt (c₂ * (N : ℝ) ^ α) := Real.sqrt_le_sqrt hp_hi
      have hlog_le : Real.log (Real.sqrt (c₂ * (N : ℝ) ^ α) * Real.log (N : ℝ)) ≤
          (((N_M - N_F) / 2 - mParam : ℕ) : ℝ) * (1 - 4 * |b| ^ 2) / (p : ℝ) ^ 2 :=
        herr_exp.trans harg_ge
      have hneg_le : -(((N_M - N_F) / 2 - mParam : ℕ) : ℝ) * (1 - 4 * |b| ^ 2) / (p : ℝ) ^ 2 ≤
          -Real.log (Real.sqrt (c₂ * (N : ℝ) ^ α) * Real.log (N : ℝ)) := by
        rw [neg_mul, neg_div]; linarith only [hlog_le]
      have hexp_bound : Real.exp (-(((N_M - N_F) / 2 - mParam : ℕ) : ℝ) *
          (1 - 4 * |b| ^ 2) / (p : ℝ) ^ 2) ≤
          (Real.sqrt (c₂ * (N : ℝ) ^ α) * Real.log (N : ℝ))⁻¹ := by
        rw [← Real.exp_log (by positivity : 0 < Real.sqrt (c₂ * (N : ℝ) ^ α) * Real.log (N : ℝ)),
          ← Real.exp_neg]
        exact Real.exp_le_exp.mpr hneg_le
      calc Real.sqrt (p : ℝ) * Real.exp (-(((N_M - N_F) / 2 - mParam : ℕ) : ℝ) *
              (1 - 4 * |b| ^ 2) / (p : ℝ) ^ 2)
          ≤ Real.sqrt (c₂ * (N : ℝ) ^ α) *
              (Real.sqrt (c₂ * (N : ℝ) ^ α) * Real.log (N : ℝ))⁻¹ :=
            mul_le_mul hsqrt_le hexp_bound (Real.exp_pos _).le (Real.sqrt_nonneg _)
        _ = 1 / Real.log (N : ℝ) := by
            have hsp : Real.sqrt (c₂ * (N : ℝ) ^ α) ≠ 0 :=
              ne_of_gt (Real.sqrt_pos.mpr (by positivity))
            field_simp [hsp]
    have he4 : Real.exp (-(((m / (194 * d ^ 3) : ℕ) : ℝ) *
        ((2 : ℝ) ^ (96 * d ^ 2))⁻¹) / 8) ≤ 1 / Real.log (N : ℝ) := by
      have h1 : Real.log (Real.log (N : ℝ)) ≤
          ((m / (194 * d ^ 3) : ℕ) : ℝ) * ((2 : ℝ) ^ (96 * d ^ 2))⁻¹ / 8 := by
        linarith only [h8ll, hs_pow, h16β]
      rw [one_div, ← Real.exp_log (by linarith only [hlogN_ge1] : (0 : ℝ) < Real.log (N : ℝ)),
        ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith only [h1])
    have he5 : (2 : ℝ) ^ (-t) ≤ 1 / Real.log (N : ℝ) := by
      have h2t : (2 : ℝ) ^ (-t) = ((N : ℝ) ^ 2)⁻¹ := by
        simp only [t]
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have harg : Real.log 2 * -(2 * Real.log (N : ℝ) / Real.log 2) =
            -(Real.log ((N : ℝ) ^ (2 : ℕ))) := by
          rw [Real.log_pow]; field_simp [ne_of_gt hlog2_pos]; ring
        rw [harg, Real.exp_neg, Real.exp_log (by positivity)]
      rw [h2t, one_div]
      refine inv_anti₀ (by linarith only [hlogN_ge1]) ?_
      nlinarith only [hlogN_leN, hNR]
    have he6 : 72 * (ℓ' : ℝ) / ((N_F : ℝ) * bernoulliEntropy b / 4) ^ 2 ≤
        1 / Real.log (N : ℝ) := by
      have hden_ge : (N : ℝ) ^ β / (16 * max (ε * Real.log (N : ℝ)) 1) ≤
          (N_F : ℝ) * bernoulliEntropy b / 4 := by
        have h1 : (N : ℝ) ^ β * (4 * max (ε * Real.log (N : ℝ)) 1)⁻¹ ≤
            (N_F : ℝ) * bernoulliEntropy b :=
          mul_le_mul hNF_ge hHb_ge (by positivity) (by positivity)
        have h2 : (N : ℝ) ^ β / (16 * max (ε * Real.log (N : ℝ)) 1) =
            ((N : ℝ) ^ β * (4 * max (ε * Real.log (N : ℝ)) 1)⁻¹) / 4 := by ring
        rw [h2]; linarith only [h1]
      have hden_sq : ((N : ℝ) ^ β / (16 * max (ε * Real.log (N : ℝ)) 1)) ^ 2 ≤
          ((N_F : ℝ) * bernoulliEntropy b / 4) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hden_ge 2
      calc 72 * (ℓ' : ℝ) / ((N_F : ℝ) * bernoulliEntropy b / 4) ^ 2
          ≤ 72 * (4 * max (ε * Real.log (N : ℝ)) 1 * (N : ℝ) + (N : ℝ) ^ δ + (N : ℝ)) /
              ((N : ℝ) ^ β / (16 * max (ε * Real.log (N : ℝ)) 1)) ^ 2 :=
            div_le_div₀ (by positivity) (by linarith only [hℓ'_bound]) (by positivity) hden_sq
        _ ≤ 1 / Real.log (N : ℝ) := herr_c1
    have he7 : 72 * (N_F : ℝ) / ((N_F : ℝ) * bernoulliEntropy b / 2) ^ 2 ≤
        1 / Real.log (N : ℝ) := by
      have hden_ge : (N : ℝ) ^ β / (8 * max (ε * Real.log (N : ℝ)) 1) ≤
          (N_F : ℝ) * bernoulliEntropy b / 2 := by
        have h1 : (N : ℝ) ^ β * (4 * max (ε * Real.log (N : ℝ)) 1)⁻¹ ≤
            (N_F : ℝ) * bernoulliEntropy b :=
          mul_le_mul hNF_ge hHb_ge (by positivity) (by positivity)
        have h2 : (N : ℝ) ^ β / (8 * max (ε * Real.log (N : ℝ)) 1) =
            ((N : ℝ) ^ β * (4 * max (ε * Real.log (N : ℝ)) 1)⁻¹) / 2 := by ring
        rw [h2]; linarith only [h1]
      have hden_sq : ((N : ℝ) ^ β / (8 * max (ε * Real.log (N : ℝ)) 1)) ^ 2 ≤
          ((N_F : ℝ) * bernoulliEntropy b / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hden_ge 2
      calc 72 * (N_F : ℝ) / ((N_F : ℝ) * bernoulliEntropy b / 2) ^ 2
          ≤ 72 * (2 * (N : ℝ) ^ β) /
              ((N : ℝ) ^ β / (8 * max (ε * Real.log (N : ℝ)) 1)) ^ 2 :=
            div_le_div₀ (by positivity) (by linarith only [hNF_hi]) (by positivity) hden_sq
        _ ≤ 1 / Real.log (N : ℝ) := herr_c2
    have hsum7 : (7 : ℝ) / Real.log (N : ℝ) =
        1 / Real.log (N : ℝ) + 1 / Real.log (N : ℝ) + 1 / Real.log (N : ℝ) +
        1 / Real.log (N : ℝ) + 1 / Real.log (N : ℝ) + 1 / Real.log (N : ℝ) +
        1 / Real.log (N : ℝ) := by ring
    linarith only [hexpl, he1, he2, he3, he4, he5, he6, he7, hsum7]

end

end Papers.arxiv_2301_00995

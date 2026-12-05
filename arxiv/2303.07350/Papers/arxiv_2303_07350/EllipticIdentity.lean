module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Belousov, S. Derkachov, S. Kharchev, S.
   Khoroshkin, "Hypergeometric identities related to Ruijsenaars systems", arXiv:2303.07350,
   https://arxiv.org/abs/2303.07350, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.033.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/-
Copyright (c) 2026 The Formal Papers contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2303_07350.EllipticMixed

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Monoid

/-!
# Elliptic Hypergeometric Identity

This module proves the elliptic hypergeometric identity `\label{A6}` (`main.tex:510-521`,
Section 3 Comment 2) of N. Belousov, S. Derkachov, S. Kharchev, and S. Khoroshkin,
*Hypergeometric identities related to Ruijsenaars systems* (`arXiv:2303.07350`).

## Main declarations

- `Papers.arxiv_2303_07350.EllDenNeZero`: minimal denominator non-vanishing condition for
  `ellSumU` and `ellSumV`.
- `Papers.arxiv_2303_07350.ellDiffW_eq_zero`,
  `Papers.arxiv_2303_07350.ellipticHypergeometricIdentity`: the elliptic hypergeometric
  identity `\label{A6}` under `EllDenNeZero`.
- `Papers.arxiv_2303_07350.exists_ellDenNeZero`: explicit parameter witness for every `(n, K)`.

## Source correspondence

Source file: `main.tex`, Section 3 Comment 2 (`\label{A6}`, lines 505–534).
-/

@[expose] public section

open scoped Finset Topology
open Complex Filter

namespace Papers.arxiv_2303_07350

/-! ### Minimal denominator non-vanishing condition -/

/-- Minimal denominator non-vanishing condition on `(p, q, t, u, v)` ensuring that `‖p‖ < 1`,
`p ≠ 0`, and no elliptic `q`-Pochhammer denominator in `ellSumU` or `ellSumV`
vanishes. -/
@[ext]
structure EllDenNeZero {n : ℕ} (K : ℕ) (p q t : ℂ) (u v : Fin n → ℂ) : Prop where
  /-- Elliptic nome satisfies `‖p‖ < 1`. -/
  hp : ‖p‖ < 1
  /-- Elliptic nome is nonzero. -/
  hp0 : p ≠ 0
  /-- Base parameter `q` is nonzero. -/
  hq0 : q ≠ 0
  /-- Coupling parameter `t` is nonzero. -/
  ht0 : t ≠ 0
  /-- Spectral parameters `u i` are nonzero. -/
  hu0 : ∀ i, u i ≠ 0
  /-- Spectral parameters `v a` are nonzero. -/
  hv0 : ∀ a, v a ≠ 0
  /-- `(q; p, q)_r ≠ 0` for `1 ≤ r ≤ K`. -/
  hq : ∀ r : ℕ, 1 ≤ r → r ≤ K → ∀ m : ℤ, q ^ r ≠ p ^ m
  /-- No same-group `u` diagonal collisions modulo `p ^ ℤ` within `(-K, K)`. -/
  huu : ∀ i j, i ≠ j → ∀ s : ℤ, -(K : ℤ) < s → s < (K : ℤ) →
    ∀ m : ℤ, q ^ s * (u i / u j) ≠ p ^ m
  /-- No same-group `v` diagonal collisions modulo `p ^ ℤ` within `(-K, K)`. -/
  hvv : ∀ a b, a ≠ b → ∀ s : ℤ, -(K : ℤ) < s → s < (K : ℤ) →
    ∀ m : ℤ, q ^ s * (v a / v b) ≠ p ^ m
  /-- No mixed `u / v` collisions modulo `p ^ ℤ` for `0 ≤ r < K`. -/
  huv : ∀ j a, ∀ r : ℕ, r < K → ∀ m : ℤ, q ^ r * (u j / v a) ≠ p ^ m

/-! ### Quasi-periodic vanishing and strong induction + density proof of `\label{A6}` -/

section EllipticProof

private structure EllGeneric {n : ℕ} (p q t : ℂ) (u v : Fin n → ℂ) : Prop where
  hp : ‖p‖ < 1
  hp0 : p ≠ 0
  hq0 : q ≠ 0
  ht0 : t ≠ 0
  hu0 : ∀ i, u i ≠ 0
  hv0 : ∀ a, v a ≠ 0
  hq_pow : ∀ s : ℤ, s ≠ 0 → ∀ m : ℤ, q ^ s ≠ p ^ m
  ht_pow : ∀ s : ℤ, s ≠ 0 → ∀ m : ℤ, t ^ s ≠ p ^ m
  huu : ∀ i j, i ≠ j → ∀ s m : ℤ, q ^ s * (u i / u j) ≠ p ^ m
  hvv : ∀ a b, a ≠ b → ∀ s m : ℤ, q ^ s * (v a / v b) ≠ p ^ m
  huv : ∀ j a, ∀ s m : ℤ, q ^ s * (u j / v a) ≠ p ^ m

private theorem ellDenNeZero_shifted {n K r : ℕ} {p q t : ℂ} {u v : Fin n → ℂ} {i₀ : Fin n}
    (hp : ‖p‖ < 1) (hp0 : p ≠ 0) (hq0 : q ≠ 0) (ht0 : t ≠ 0)
    (hq_pow : ∀ s : ℤ, s ≠ 0 → ∀ m : ℤ, q ^ s ≠ p ^ m)
    (hu0 : ∀ i, u i ≠ 0) (hv0 : ∀ b ≠ i₀, v b ≠ 0)
    (huu : ∀ i j, i ≠ j → ∀ s m : ℤ, q ^ s * (u i / u j) ≠ p ^ m)
    (hvv : ∀ a ≠ i₀, ∀ b ≠ i₀, a ≠ b → ∀ s m : ℤ, q ^ s * (v a / v b) ≠ p ^ m)
    (huv : ∀ j, ∀ b ≠ i₀, ∀ s m : ℤ, q ^ s * (u j / v b) ≠ p ^ m)
    (_hr1 : 1 ≤ r) :
    EllDenNeZero (K - r) p q t
      (Function.update u i₀ (q ^ r * u i₀)) (Function.update v i₀ (q⁻¹ * u i₀)) where
  hp := hp
  hp0 := hp0
  hq0 := hq0
  ht0 := ht0
  hu0 i := by
    by_cases hi : i = i₀
    · simp only [hi, Function.update_self]; exact mul_ne_zero (pow_ne_zero r hq0) (hu0 i₀)
    · simp only [Function.update_of_ne hi]; exact hu0 i
  hv0 a := by
    by_cases ha : a = i₀
    · simp only [ha, Function.update_self]; exact mul_ne_zero (inv_ne_zero hq0) (hu0 i₀)
    · simp only [Function.update_of_ne ha]; exact hv0 a ha
  hq s hs1 _ m := by
    rw [← zpow_natCast]; exact hq_pow (s : ℤ) (by omega) m
  huu i j hij s _ _ m := by
    by_cases hi : i = i₀
    · have hj : j ≠ i₀ := fun h ↦ hij (hi.trans h.symm)
      simp only [hi, Function.update_self, Function.update_of_ne hj]
      rw [show q ^ s * (q ^ r * u i₀ / u j) = q ^ (s + (r : ℤ)) * (u i₀ / u j) by
        rw [zpow_add₀ hq0, zpow_natCast]; ring]
      exact huu i₀ j hj.symm (s + (r : ℤ)) m
    · by_cases hj : j = i₀
      · simp only [hj, Function.update_self, Function.update_of_ne hi]
        rw [show q ^ s * (u i / (q ^ r * u i₀)) = q ^ (s - (r : ℤ)) * (u i / u i₀) by
          rw [zpow_sub₀ hq0, zpow_natCast]; field_simp [hq0, pow_ne_zero r hq0, hu0 i₀]]
        exact huu i i₀ hi (s - (r : ℤ)) m
      · simp only [Function.update_of_ne hi, Function.update_of_ne hj]
        exact huu i j hij s m
  hvv a b hab s _ _ m := by
    by_cases ha : a = i₀
    · have hb : b ≠ i₀ := fun h ↦ hab (ha.trans h.symm)
      simp only [ha, Function.update_self, Function.update_of_ne hb]
      rw [show q ^ s * (q⁻¹ * u i₀ / v b) = q ^ (s - 1) * (u i₀ / v b) by
        rw [zpow_sub_one₀ hq0]; ring]
      exact huv i₀ b hb (s - 1) m
    · by_cases hb : b = i₀
      · simp only [hb, Function.update_self, Function.update_of_ne ha]
        intro heq
        have h1 : q ^ (-1 - s) * (u i₀ / v a) = p ^ (-m) := by
          have h2 : q ^ s * (v a / (q⁻¹ * u i₀)) = (q ^ (-1 - s) * (u i₀ / v a))⁻¹ := by
            rw [show -1 - s = -(s + 1) by ring, zpow_neg, zpow_add_one₀ hq0]
            field_simp [hq0, zpow_ne_zero s hq0, hu0 i₀, hv0 a ha]
          rw [h2, inv_eq_iff_eq_inv, ← zpow_neg] at heq; exact heq
        exact huv i₀ a ha (-1 - s) (-m) h1
      · simp only [Function.update_of_ne ha, Function.update_of_ne hb]
        exact hvv a ha b hb hab s m
  huv j a s _ m := by
    by_cases hj : j = i₀ <;> by_cases ha : a = i₀
    · simp only [hj, ha, Function.update_self]
      rw [show q ^ s * (q ^ r * u i₀ / (q⁻¹ * u i₀)) = q ^ ((s + r + 1 : ℕ) : ℤ) by
        rw [zpow_natCast, pow_succ, pow_add]; field_simp [hq0, hu0 i₀]]
      exact hq_pow ((s + r + 1 : ℕ) : ℤ) (by omega) m
    · simp only [hj, Function.update_self, Function.update_of_ne ha]
      rw [show q ^ s * (q ^ r * u i₀ / v a) = q ^ ((s + r : ℕ) : ℤ) * (u i₀ / v a) by
        rw [zpow_natCast, pow_add]; ring]
      exact huv i₀ a ha ((s + r : ℕ) : ℤ) m
    · simp only [ha, Function.update_self, Function.update_of_ne hj]
      rw [show q ^ s * (u j / (q⁻¹ * u i₀)) = q ^ ((s + 1 : ℕ) : ℤ) * (u j / u i₀) by
        rw [zpow_natCast, pow_succ]; field_simp [hq0, hu0 i₀]]
      exact huu j i₀ hj ((s + 1 : ℕ) : ℤ) m
    · simp only [Function.update_of_ne hj, Function.update_of_ne ha]
      rw [← zpow_natCast]
      exact huv j a ha (s : ℤ) m

private theorem analyticAt_ellSumU_update_v {p q t : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0)
    {n K : ℕ} {u v : Fin n → ℂ} {i₀ : Fin n} (hu : ∀ i, u i ≠ 0) (_hv : ∀ b ≠ i₀, v b ≠ 0)
    {z : ℂ} (hz : z ≠ 0)
    (hz_u : ∀ j, ∀ r < K, ∀ m : ℤ, q ^ r * (u j / z) ≠ p ^ m) :
    AnalyticAt ℂ (fun w ↦ ellSumU p q t n K u (Function.update v i₀ w)) z := by
  simp_rw [ellSumU_def]
  refine Finset.analyticAt_fun_sum _ fun k hk ↦ ?_
  have hk_le : ∀ j, k j ≤ K := fun j ↦
    (mem_weakCompositions.mp hk) ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)
  simp_rw [ellTermU_def]
  refine (analyticAt_const.fun_mul analyticAt_const).fun_mul
    (Finset.analyticAt_fun_prod _ fun a _ ↦ Finset.analyticAt_fun_prod _ fun j _ ↦ ?_)
  by_cases ha : a = i₀
  · rw [ha]; simp_rw [Function.update_self]
    have hg : AnalyticAt ℂ (fun w : ℂ ↦ u j / w) z := analyticAt_const.fun_div analyticAt_id hz
    have hg0 : u j / z ≠ 0 := div_ne_zero (hu j) hz
    have hnum : AnalyticAt ℂ (fun w : ℂ ↦ ellipticQPochhammer (t * (u j / w)) p q (k j)) z := by
      by_cases ht0 : t = 0
      · simp only [ht0, zero_mul]; exact analyticAt_const
      · exact AnalyticAt.fun_comp (g := fun y ↦ ellipticQPochhammer y p q (k j))
          (analyticAt_ellipticQPochhammer hp hq (mul_ne_zero ht0 hg0) _)
          (analyticAt_const.fun_mul hg)
    have hden_ne : ellipticQPochhammer (u j / z) p q (k j) ≠ 0 :=
      ellipticQPochhammer_ne_zero hp fun r hr m ↦ hz_u j r (lt_of_lt_of_le hr (hk_le j)) m
    exact hnum.fun_div ((analyticAt_ellipticQPochhammer hp hq hg0 (k j)).fun_comp hg) hden_ne
  · simp_rw [Function.update_of_ne ha]; exact analyticAt_const

private theorem analyticAt_ellDiffW_update_v_away {p q t : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0)
    {n K : ℕ} {u v : Fin n → ℂ} {i₀ : Fin n} (hu : ∀ i, u i ≠ 0) (hv : ∀ b ≠ i₀, v b ≠ 0)
    {z : ℂ} (hz : z ≠ 0)
    (hz_v : ∀ b ≠ i₀, ∀ s m : ℤ, z ≠ p ^ m * q ^ s * v b)
    (hz_u : ∀ j, ∀ r < K, ∀ m : ℤ, z ≠ p ^ m * (q ^ r * u j)) :
    AnalyticAt ℂ (fun w ↦ ellDiffW p q t n K u (Function.update v i₀ w)) z := by
  have hu_nz : ∀ j, ∀ r < K, ∀ m : ℤ, q ^ r * (u j / z) ≠ p ^ m := fun j r hrK m heq ↦ by
    refine hz_u j r hrK (-m) ?_
    have h2 : p ^ m * z = q ^ r * u j := by
      calc p ^ m * z = (q ^ r * (u j / z)) * z := by rw [heq]
        _ = q ^ r * u j := by rw [mul_assoc, div_mul_cancel₀ _ hz]
    have hpz : p ^ m ≠ 0 := fun h0 ↦ mul_ne_zero (pow_ne_zero r hq) (hu j)
      (by rw [← h2, h0, zero_mul])
    have h1 : z = (p ^ m)⁻¹ * (q ^ r * u j) := by rw [← h2, inv_mul_cancel_left₀ hpz]
    rwa [← zpow_neg] at h1
  have hU := analyticAt_ellSumU_update_v (t := t) hp hq hu hv hz hu_nz
  have hV : AnalyticAt ℂ (fun w ↦ ellSumV p q t n K u (Function.update v i₀ w)) z := by
    simp_rw [ellSumV_def]
    refine Finset.analyticAt_fun_sum _ fun k hk ↦ ?_
    have hk_le : ∀ a, k a ≤ K := fun a ↦
      (mem_weakCompositions.mp hk) ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ a)
    let u_inv : Fin n → ℂ := fun a ↦ (v a)⁻¹
    let v_inv : Fin n → ℂ := fun i ↦ (u i)⁻¹
    have hana := ellTermU_analyticAt_of_ne (p := p) (q := q) (t := t) (u := u_inv)
      (v := v_inv) (i₁ := i₀) hp hq (fun b hb ↦ inv_ne_zero (hv b hb))
      (fun i ↦ inv_ne_zero (hu i)) (k := k) (z := z⁻¹) (inv_ne_zero hz)
      (fun b hb ↦ ellipticQPochhammer_ne_zero hp fun s _ m ↦ by
        intro heq
        refine hz_v b hb ((s : ℤ) - (k b : ℤ)) (-m) ?_
        have h1 : q ^ s * (q ^ (-(k b : ℤ)) * (z⁻¹ / u_inv b)) =
            (q ^ ((s : ℤ) - (k b : ℤ)) * v b) / z := by
          dsimp only [u_inv]; rw [zpow_sub₀ hq, zpow_neg, zpow_natCast, zpow_natCast]
          field_simp [hq, pow_ne_zero (k b) hq, hz, hv b hb]
        rw [h1, div_eq_iff hz] at heq
        have hpz : p ^ m ≠ 0 := fun h0 ↦ mul_ne_zero (zpow_ne_zero _ hq) (hv b hb)
          (by rw [heq, h0, zero_mul])
        have h2 : z = (p ^ m)⁻¹ * (q ^ ((s : ℤ) - (k b : ℤ)) * v b) := by
          rw [heq, inv_mul_cancel_left₀ hpz]
        rw [← zpow_neg] at h2; linear_combination h2)
      (fun b hb ↦ ellipticQPochhammer_ne_zero hp fun s _ m ↦ by
        intro heq
        refine hz_v b hb ((k i₀ : ℤ) - (s : ℤ)) m ?_
        have h1 : q ^ s * (q ^ (-(k i₀ : ℤ)) * (u_inv b / z⁻¹)) =
            z / (q ^ ((k i₀ : ℤ) - (s : ℤ)) * v b) := by
          dsimp only [u_inv]; rw [zpow_sub₀ hq, zpow_neg, zpow_natCast, zpow_natCast]
          field_simp [hq, pow_ne_zero s hq, pow_ne_zero (k i₀) hq, hz, hv b hb]
        rw [h1, div_eq_iff (mul_ne_zero (zpow_ne_zero _ hq) (hv b hb))] at heq
        linear_combination heq)
      (fun j ↦ ellipticQPochhammer_ne_zero hp fun r hr m ↦ by
        have hrew : q ^ r * (z⁻¹ / v_inv j) = q ^ r * (u j / z) := by
          dsimp only [v_inv]; rw [div_inv_eq_mul, mul_comm z⁻¹, ← div_eq_mul_inv]
        rw [hrew]; exact hu_nz j r (lt_of_lt_of_le hr (hk_le i₀)) m)
    have hcomp := hana.fun_comp (analyticAt_id.inv hz)
    have hfun : (fun w : ℂ ↦ ellTermU p q t (Function.update u_inv i₀ w⁻¹) v_inv k) =
        fun w ↦ ellTermV p q t u (Function.update v i₀ w) k := by
      ext w; rw [← ellTermU_inv_swap]
      have hupd : (fun a ↦ (Function.update v i₀ w a)⁻¹) = Function.update u_inv i₀ w⁻¹ := by
        ext a; by_cases ha : a = i₀ <;> simp [u_inv, ha]
      rw [hupd]
    rwa [hfun] at hcomp
  simp_rw [ellDiffW_def]
  exact hU.fun_sub hV

private theorem ellDiffW_eq_zero_generic {n K : ℕ}
    (hih : ∀ K' < K, ∀ {p' q' t' : ℂ} {u' v' : Fin n → ℂ},
      EllDenNeZero K' p' q' t' u' v' → ellDiffW p' q' t' n K' u' v' = 0)
    {p q t : ℂ} {u v : Fin n → ℂ} (hgen : EllGeneric p q t u v) :
    ellDiffW p q t n K u v = 0 := by
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · exact ellDiffW_zero_right p q t n u v
  · rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hKpos.ne'
      exact ellDiffW_zero_left_succ p q t K' u v
    · classical
      let i₀ : Fin n := ⟨0, hnpos⟩
      let D : ℂ → ℂ := fun z ↦ ellDiffW p q t n K u (Function.update v i₀ z)
      have hv0' : ∀ b ≠ i₀, v b ≠ 0 := fun b _ ↦ hgen.hv0 b
      have hvv' : ∀ a ≠ i₀, ∀ b ≠ i₀, a ≠ b → ∀ s m : ℤ, q ^ s * (v a / v b) ≠ p ^ m :=
        fun a _ b _ hab s m ↦ hgen.hvv a b hab s m
      have huv' : ∀ j, ∀ b ≠ i₀, ∀ s m : ℤ, q ^ s * (u j / v b) ≠ p ^ m :=
        fun j b _ s m ↦ hgen.huv j b s m
      have h_ext : ∀ z₀ : ℂ, z₀ ≠ 0 →
          ∃ G : ℂ → ℂ, AnalyticAt ℂ G z₀ ∧ ∀ᶠ z in 𝓝[≠] z₀, D z = G z := by
        intro z₀ hz₀
        by_cases hdiag : ∃ b, b ≠ i₀ ∧ ∃ s m : ℤ, z₀ = p ^ m * q ^ s * v b
        · obtain ⟨b, hbi, s, m, rfl⟩ := hdiag
          have hU_an : AnalyticAt ℂ (fun z ↦ ellSumU p q t n K u (Function.update v i₀ z))
              (p ^ m * q ^ s * v b) :=
            analyticAt_ellSumU_update_v hgen.hp hgen.hq0 hgen.hu0 hv0' hz₀ fun j r _ m' heq ↦ by
              have hrew : q ^ r * (u j / (p ^ m * q ^ s * v b)) =
                  p ^ (-m) * (q ^ ((r : ℤ) - s) * (u j / v b)) := by
                rw [zpow_neg, zpow_sub₀ hgen.hq0, zpow_natCast]
                field_simp [zpow_ne_zero m hgen.hp0, zpow_ne_zero s hgen.hq0, hgen.hv0 b]
              rw [hrew] at heq
              have h1 : q ^ ((r : ℤ) - s) * (u j / v b) = p ^ (m + m') := by
                calc q ^ ((r : ℤ) - s) * (u j / v b)
                    = p ^ m * (p ^ (-m) * (q ^ ((r : ℤ) - s) * (u j / v b))) := by
                        rw [← mul_assoc, ← zpow_add₀ hgen.hp0, add_neg_cancel, zpow_zero, one_mul]
                  _ = p ^ m * p ^ m' := by rw [heq]
                  _ = p ^ (m + m') := (zpow_add₀ hgen.hp0 m m').symm
              exact hgen.huv j b ((r : ℤ) - s) (m + m') h1
          obtain ⟨GV, hGV_an, hGV_eq⟩ := ellSumV_analyticAt_extension_diag hgen.hp hgen.hp0
            hgen.hq0 hgen.ht0 hgen.hq_pow hbi.symm hgen.hu0 hv0' hvv'
            (fun b' hb' i s' m' ↦ hgen.huv i b' s' m') m s (K := K)
          refine ⟨fun z ↦ ellSumU p q t n K u (Function.update v i₀ z) - GV z,
            hU_an.fun_sub hGV_an, ?_⟩
          filter_upwards [hGV_eq] with z hzV
          dsimp only [D]; rw [ellDiffW_def, hzV]
        · by_cases hmix : ∃ j, ∃ r : ℕ, r < K ∧ ∃ m : ℤ, z₀ = p ^ m * (q ^ r * u j)
          · obtain ⟨j, r, hrK, m, rfl⟩ := hmix
            let σ := Equiv.swap i₀ j
            have hperm : ∀ z : ℂ, D z =
                ellDiffW p q t n K (u ∘ σ) (Function.update v i₀ z) := fun z ↦
              (ellDiffW_comp_perm p q t n K σ (Equiv.refl _) u (Function.update v i₀ z)).symm
            have hr_eq : p ^ m * (q ^ r * u j) = p ^ m * (q ^ ((r + 1) - 1) * (u ∘ σ) i₀) := by
              simp [σ, Equiv.swap_apply_left]
            have hu_σ0 : ∀ k, (u ∘ σ) k ≠ 0 := fun k ↦ hgen.hu0 (σ k)
            have huu_σ : ∀ k l, k ≠ l → ∀ s m' : ℤ, q ^ s * ((u ∘ σ) k / (u ∘ σ) l) ≠ p ^ m' :=
              fun k l hkl s m' ↦ hgen.huu (σ k) (σ l) (σ.injective.ne hkl) s m'
            have huv_σ : ∀ k, ∀ b ≠ i₀, ∀ s m' : ℤ, q ^ s * ((u ∘ σ) k / v b) ≠ p ^ m' :=
              fun k b hb s m' ↦ huv' (σ k) b hb s m'
            have hsub : ellDiffW p q t n (K - (r + 1))
                (Function.update (u ∘ σ) i₀ (q ^ (r + 1) * (u ∘ σ) i₀))
                (Function.update v i₀ (q⁻¹ * (u ∘ σ) i₀)) = 0 :=
              hih (K - (r + 1)) (by omega)
                (ellDenNeZero_shifted hgen.hp hgen.hp0 hgen.hq0 hgen.ht0 hgen.hq_pow
                  hu_σ0 hv0' huu_σ hvv' huv_σ (by omega))
            obtain ⟨G, hG_an, hG_eq⟩ := ellDiffW_analyticAt_extension_mixed hgen.hp hgen.hp0
              hgen.hq0 hgen.ht0 hgen.hq_pow hu_σ0 hv0' huu_σ hvv' huv_σ m (r := r + 1)
              (by omega) (by omega) hsub
            rw [hr_eq]
            refine ⟨G, hG_an, ?_⟩
            filter_upwards [hG_eq] with z hz
            rw [hperm z, hz]
          · push Not at hdiag hmix
            exact ⟨D, analyticAt_ellDiffW_update_v_away hgen.hp hgen.hq0 hgen.hu0 hv0' hz₀
              hdiag hmix, Filter.Eventually.of_forall fun _ ↦ rfl⟩
      let F : ℂ → ℂ := fun z ↦ if hz : z ≠ 0 then (h_ext z hz).choose z else 0
      have hF_eq : ∀ {z₀ : ℂ} (hz₀ : z₀ ≠ 0), F =ᶠ[𝓝 z₀] (h_ext z₀ hz₀).choose := by
        intro z₀ hz₀
        have hG_an := (h_ext z₀ hz₀).choose_spec.1
        have hG_eq := (h_ext z₀ hz₀).choose_spec.2
        rw [Filter.EventuallyEq, (nhds_basis_opens z₀).eventually_iff]
        obtain ⟨U, ⟨hz₀U, hU_open⟩, hU_sub⟩ :=
          (nhds_basis_opens z₀).eventually_iff.mp (((eventually_nhdsWithin_iff.mp hG_eq).and
            hG_an.eventually_continuousAt).and (isOpen_compl_singleton.mem_nhds hz₀))
        refine ⟨U, ⟨hz₀U, hU_open⟩, fun z hzU ↦ ?_⟩
        have hz0 : z ≠ 0 := (hU_sub hzU).2
        by_cases hzz₀ : z = z₀
        · subst hzz₀; simp [F, hz₀]
        · have hGz_an := (h_ext z hz0).choose_spec.1
          have hGz_eq := (h_ext z hz0).choose_spec.2
          have hagree : (h_ext z₀ hz₀).choose =ᶠ[𝓝[≠] z] (h_ext z hz0).choose := by
            filter_upwards [hGz_eq,
              nhdsWithin_le_nhds ((hU_open.inter isOpen_compl_singleton).mem_nhds ⟨hzU, hzz₀⟩)]
              with w hw1 hw2
            exact ((hU_sub hw2.1).1.1 hw2.2).symm.trans hw1
          have hval := tendsto_nhds_unique
            (hGz_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            (((hU_sub hzU).1.2.tendsto.mono_left nhdsWithin_le_nhds).congr' hagree)
          simpa [F, hz0] using hval
      have hF_diff : DifferentiableOn ℂ F {0}ᶜ := fun z₀ hz₀ ↦
        (((h_ext z₀ hz₀).choose_spec.1.differentiableAt).congr_of_eventuallyEq
          (hF_eq hz₀)).differentiableWithinAt
      have hF_punc : ∀ {z₀ : ℂ}, z₀ ≠ 0 → F =ᶠ[𝓝[≠] z₀] D := fun {z₀} hz₀ ↦ by
        filter_upwards [nhdsWithin_le_nhds (hF_eq hz₀), (h_ext z₀ hz₀).choose_spec.2] with w hw1 hw2
        exact hw1.trans hw2.symm
      have hF_qp : ∀ z ≠ 0, F (p * z) = t ^ (K : ℤ) * F z := fun z₀ hz₀ ↦ by
        have hpz₀ : p * z₀ ≠ 0 := mul_ne_zero hgen.hp0 hz₀
        have hcF_pz : ContinuousAt F (p * z₀) :=
          (hF_diff.analyticAt (isOpen_compl_singleton.mem_nhds hpz₀)).continuousAt
        have hcF_z : ContinuousAt F z₀ :=
          (hF_diff.analyticAt (isOpen_compl_singleton.mem_nhds hz₀)).continuousAt
        have htend_mul : Tendsto (fun w : ℂ ↦ p * w) (𝓝[≠] z₀) (𝓝[≠] (p * z₀)) :=
          tendsto_nhdsWithin_iff.mpr
            ⟨(continuousAt_const.mul continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds,
              eventually_nhdsWithin_of_forall fun w hw heq ↦ hw (mul_left_cancel₀ hgen.hp0 heq)⟩
        have hlim1 : Tendsto (fun w ↦ F (p * w)) (𝓝[≠] z₀) (𝓝 (F (p * z₀))) :=
          (hcF_pz.tendsto.mono_left nhdsWithin_le_nhds).comp htend_mul
        have hlim2 : Tendsto (fun w ↦ t ^ (K : ℤ) * F w) (𝓝[≠] z₀) (𝓝 (t ^ (K : ℤ) * F z₀)) :=
          tendsto_const_nhds.mul (hcF_z.tendsto.mono_left nhdsWithin_le_nhds)
        have heq_ev : (fun w ↦ F (p * w)) =ᶠ[𝓝[≠] z₀] fun w ↦ t ^ (K : ℤ) * F w := by
          filter_upwards [htend_mul.eventually (hF_punc hpz₀), hF_punc hz₀,
            nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hz₀)] with w hw_pz hw_z hw0
          have hw_pz' : F (p * w) = D (p * w) := hw_pz
          rw [hw_pz', hw_z]
          simpa using ellDiffW_zpow_p_v hgen.hp hgen.hp0 hgen.hq0 hgen.ht0 hgen.hu0 hv0' hw0 1
            (K := K)
        exact tendsto_nhds_unique hlim1 (hlim2.congr' heq_ev.symm)
      have hF_zero := elliptic_vanish_of_quasiperiodic hgen.hp0 hgen.hp
        (hgen.ht_pow (K : ℤ) (by omega)) hF_diff hF_qp
      have hv_an : AnalyticAt ℂ D (v i₀) :=
        analyticAt_ellDiffW_update_v_away hgen.hp hgen.hq0 hgen.hu0 hv0' (hgen.hv0 i₀)
          (fun b hbi s m heq ↦ hgen.hvv i₀ b hbi.symm (-s) m (by
            rw [heq, mul_div_cancel_right₀ _ (hgen.hv0 b), mul_left_comm (q ^ (-s)),
              ← zpow_add₀ hgen.hq0, neg_add_cancel, zpow_zero, mul_one]))
          (fun j r _ m heq ↦ hgen.huv j i₀ (r : ℤ) (-m) (by
            have hpz : p ^ m ≠ 0 := zpow_ne_zero m hgen.hp0
            have hqr : q ^ r ≠ 0 := pow_ne_zero r hgen.hq0
            rw [heq, zpow_natCast, zpow_neg]
            field_simp [hpz, hqr, hgen.hu0 j]))
      have hDv_eq_Fv : D (v i₀) = F (v i₀) := by
        have hcF : ContinuousAt F (v i₀) :=
          (hF_diff.analyticAt (isOpen_compl_singleton.mem_nhds (hgen.hv0 i₀))).continuousAt
        exact tendsto_nhds_unique (hv_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          ((hcF.tendsto.mono_left nhdsWithin_le_nhds).congr' (hF_punc (hgen.hv0 i₀)))
      have hDv_self : D (v i₀) = ellDiffW p q t n K u v := by simp [D]
      rw [← hDv_self, hDv_eq_Fv, hF_zero (v i₀) (hgen.hv0 i₀)]

/-! ### Countable-complement density from `EllGeneric` to `EllDenNeZero` -/

private theorem countable_zpow_eq_ell (c : ℂ) :
    Set.Countable {q : ℂ | ∃ m : ℤ, m ≠ 0 ∧ q ^ m = c} := by
  have hpow_fin : ∀ {k : ℕ}, 1 ≤ k → ∀ d : ℂ, {q : ℂ | q ^ k = d}.Finite := fun {k} hk d ↦
    (Polynomial.X ^ k - Polynomial.C d : Polynomial ℂ).roots.toFinset.finite_toSet.subset
      fun q hq ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots
          (Polynomial.X_pow_sub_C_ne_zero hk d)]
        simp [Set.mem_ofPred_eq.mp hq]
  have hsub : {q : ℂ | ∃ m : ℤ, m ≠ 0 ∧ q ^ m = c} ⊆
      ⋃ m : ℤ, ⋃ (_ : m ≠ 0), {q : ℂ | q ^ m = c} :=
    fun q ⟨m, hm, hqm⟩ ↦ Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm, hqm⟩⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun m ↦ Set.countable_iUnion fun hm ↦ ?_)
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · obtain ⟨k, hk1, hkm⟩ : ∃ k : ℕ, 1 ≤ k ∧ m = -(k : ℤ) :=
      ⟨m.natAbs, Int.natAbs_pos.mpr hm, by omega⟩
    refine ((hpow_fin hk1 c⁻¹).subset fun q hq ↦ ?_).countable
    simp only [Set.mem_ofPred_eq, hkm, zpow_neg, zpow_natCast] at hq
    exact inv_eq_iff_eq_inv.mp hq
  · obtain ⟨k, hk1, hkm⟩ : ∃ k : ℕ, 1 ≤ k ∧ m = (k : ℤ) :=
      ⟨m.natAbs, Int.natAbs_pos.mpr hm, by omega⟩
    refine ((hpow_fin hk1 c).subset fun q hq ↦ ?_).countable
    simpa only [Set.mem_ofPred_eq, hkm, zpow_natCast] using hq

private abbrev EllParam (n : ℕ) := ℂ × ℂ × (Fin n → ℂ) × (Fin n → ℂ)

private theorem continuousAt_qTheta_comp {α : Type*} [TopologicalSpace α] {p : ℂ} (hp : ‖p‖ < 1)
    {g : α → ℂ} {x₀ : α} (hg : ContinuousAt g x₀) (hg0 : g x₀ ≠ 0) :
    ContinuousAt (fun x ↦ TauCeti.qTheta p (g x)) x₀ :=
  (((TauCeti.differentiableOn_qTheta hp).analyticAt
    (isOpen_compl_singleton.mem_nhds hg0)).continuousAt).comp hg

private theorem isOpen_ellDenNeZero_prod {n K : ℕ} {p : ℂ} (hp : ‖p‖ < 1) (hp0 : p ≠ 0) :
    IsOpen {x : EllParam n | EllDenNeZero K p x.1 x.2.1 x.2.2.1 x.2.2.2} := by
  rw [isOpen_iff_mem_nhds]
  intro x₀ hden
  have hc_q : ContinuousAt (fun x : EllParam n ↦ x.1) x₀ := continuous_fst.continuousAt
  have hc_t : ContinuousAt (fun x : EllParam n ↦ x.2.1) x₀ :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hc_u : ∀ i : Fin n, ContinuousAt (fun x : EllParam n ↦ x.2.2.1 i) x₀ := fun i ↦
    ((continuous_apply i).comp
      (continuous_fst.comp (continuous_snd.comp continuous_snd))).continuousAt
  have hc_v : ∀ a : Fin n, ContinuousAt (fun x : EllParam n ↦ x.2.2.2 a) x₀ := fun a ↦
    ((continuous_apply a).comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousAt
  have hev1 : ∀ᶠ x in 𝓝 x₀, x.1 ≠ 0 := hc_q.tendsto.eventually_ne hden.hq0
  have hev2 : ∀ᶠ x in 𝓝 x₀, x.2.1 ≠ 0 := hc_t.tendsto.eventually_ne hden.ht0
  have hev3 : ∀ᶠ x in 𝓝 x₀, ∀ i, x.2.2.1 i ≠ 0 :=
    Filter.eventually_all.mpr fun i ↦ (hc_u i).tendsto.eventually_ne (hden.hu0 i)
  have hev4 : ∀ᶠ x in 𝓝 x₀, ∀ a, x.2.2.2 a ≠ 0 :=
    Filter.eventually_all.mpr fun a ↦ (hc_v a).tendsto.eventually_ne (hden.hv0 a)
  have hev5 : ∀ᶠ x in 𝓝 x₀, ∀ r ∈ Finset.Icc 1 K, TauCeti.qTheta p (x.1 ^ r) ≠ 0 :=
    Filter.eventually_all_finset (Finset.Icc 1 K) |>.mpr fun r hr ↦
      (continuousAt_qTheta_comp hp ((continuous_pow r).continuousAt.comp hc_q)
        (pow_ne_zero r hden.hq0)).tendsto.eventually_ne
        (TauCeti.qTheta_ne_zero hp (hden.hq r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2))
  have hev6 : ∀ᶠ x in 𝓝 x₀, ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
      ∀ s ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
        TauCeti.qTheta p (x.1 ^ s * (x.2.2.1 i / x.2.2.1 j)) ≠ 0 :=
    Filter.eventually_all.mpr fun i ↦
      Filter.eventually_all_finset (Finset.univ.erase i) |>.mpr fun j hj ↦
        Filter.eventually_all_finset (Finset.Ioo (-(K : ℤ)) (K : ℤ)) |>.mpr fun s hs ↦
          (continuousAt_qTheta_comp hp
            ((hc_q.zpow₀ s (Or.inl hden.hq0)).mul ((hc_u i).div (hc_u j) (hden.hu0 j)))
            (mul_ne_zero (zpow_ne_zero s hden.hq0) (div_ne_zero (hden.hu0 i) (hden.hu0 j)))
            ).tendsto.eventually_ne
            (TauCeti.qTheta_ne_zero hp (hden.huu i j (Finset.ne_of_mem_erase hj).symm s
              (Finset.mem_Ioo.mp hs).1 (Finset.mem_Ioo.mp hs).2))
  have hev7 : ∀ᶠ x in 𝓝 x₀, ∀ a : Fin n, ∀ b ∈ Finset.univ.erase a,
      ∀ s ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
        TauCeti.qTheta p (x.1 ^ s * (x.2.2.2 a / x.2.2.2 b)) ≠ 0 :=
    Filter.eventually_all.mpr fun a ↦
      Filter.eventually_all_finset (Finset.univ.erase a) |>.mpr fun b hb ↦
        Filter.eventually_all_finset (Finset.Ioo (-(K : ℤ)) (K : ℤ)) |>.mpr fun s hs ↦
          (continuousAt_qTheta_comp hp
            ((hc_q.zpow₀ s (Or.inl hden.hq0)).mul ((hc_v a).div (hc_v b) (hden.hv0 b)))
            (mul_ne_zero (zpow_ne_zero s hden.hq0) (div_ne_zero (hden.hv0 a) (hden.hv0 b)))
            ).tendsto.eventually_ne
            (TauCeti.qTheta_ne_zero hp (hden.hvv a b (Finset.ne_of_mem_erase hb).symm s
              (Finset.mem_Ioo.mp hs).1 (Finset.mem_Ioo.mp hs).2))
  have hev8 : ∀ᶠ x in 𝓝 x₀, ∀ j a : Fin n, ∀ r ∈ Finset.range K,
      TauCeti.qTheta p (x.1 ^ r * (x.2.2.1 j / x.2.2.2 a)) ≠ 0 :=
    Filter.eventually_all.mpr fun j ↦ Filter.eventually_all.mpr fun a ↦
      Filter.eventually_all_finset (Finset.range K) |>.mpr fun r hr ↦
        (continuousAt_qTheta_comp hp
          ((((continuous_pow r).continuousAt.comp hc_q)).mul
            ((hc_u j).div (hc_v a) (hden.hv0 a)))
          (mul_ne_zero (pow_ne_zero r hden.hq0) (div_ne_zero (hden.hu0 j) (hden.hv0 a)))
          ).tendsto.eventually_ne
          (TauCeti.qTheta_ne_zero hp (hden.huv j a r (Finset.mem_range.mp hr)))
  filter_upwards [hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8] with x
    hq0 ht0 hu0 hv0 hq huu hvv huv
  exact
    { hp := hp, hp0 := hp0, hq0 := hq0, ht0 := ht0, hu0 := hu0, hv0 := hv0
      hq := fun r hr1 hrK m heq ↦
        hq r (Finset.mem_Icc.mpr ⟨hr1, hrK⟩) ((qTheta_eq_zero_iff hp hp0 _).mpr ⟨m, heq⟩)
      huu := fun i j hij s hlo hhi m heq ↦
        huu i j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) s
          (Finset.mem_Ioo.mpr ⟨hlo, hhi⟩) ((qTheta_eq_zero_iff hp hp0 _).mpr ⟨m, heq⟩)
      hvv := fun a b hab s hlo hhi m heq ↦
        hvv a b (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩) s
          (Finset.mem_Ioo.mpr ⟨hlo, hhi⟩) ((qTheta_eq_zero_iff hp hp0 _).mpr ⟨m, heq⟩)
      huv := fun j a r hr m heq ↦
        huv j a r (Finset.mem_range.mpr hr) ((qTheta_eq_zero_iff hp hp0 _).mpr ⟨m, heq⟩) }

private theorem continuousAt_ellDiffW_prod {n K : ℕ} {p : ℂ} {x₀ : EllParam n}
    (hden : EllDenNeZero K p x₀.1 x₀.2.1 x₀.2.2.1 x₀.2.2.2) :
    ContinuousAt (fun x : EllParam n ↦ ellDiffW p x.1 x.2.1 n K x.2.2.1 x₀.2.2.2) x₀ ∧
      ContinuousAt (fun x : EllParam n ↦ ellDiffW p x.1 x.2.1 n K x.2.2.1 x.2.2.2) x₀ := by
  have hc_mul : ∀ {f g : EllParam n → ℂ},
      ContinuousAt f x₀ → ContinuousAt g x₀ → ContinuousAt (fun x ↦ f x * g x) x₀ :=
    fun hf hg ↦ hf.mul hg
  have hc_div : ∀ {f g : EllParam n → ℂ},
      ContinuousAt f x₀ → ContinuousAt g x₀ → g x₀ ≠ 0 →
      ContinuousAt (fun x ↦ f x / g x) x₀ :=
    fun hf hg hg0 ↦ hf.div hg hg0
  have hc_sub : ∀ {f g : EllParam n → ℂ},
      ContinuousAt f x₀ → ContinuousAt g x₀ → ContinuousAt (fun x ↦ f x - g x) x₀ :=
    fun hf hg ↦ hf.sub hg
  have hc_prod : ∀ {ι : Type} (s : Finset ι) {f : ι → EllParam n → ℂ},
      (∀ i ∈ s, ContinuousAt (f i) x₀) → ContinuousAt (fun x ↦ ∏ i ∈ s, f i x) x₀ := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact hc_mul (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hc_sum : ∀ {ι : Type} (s : Finset ι) {f : ι → EllParam n → ℂ},
      (∀ i ∈ s, ContinuousAt (f i) x₀) → ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hq_c : ContinuousAt (fun x : EllParam n ↦ x.1) x₀ := continuous_fst.continuousAt
  have ht_c : ContinuousAt (fun x : EllParam n ↦ x.2.1) x₀ :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hu_c : ∀ i : Fin n, ContinuousAt (fun x : EllParam n ↦ x.2.2.1 i) x₀ := fun i ↦
    ((continuous_apply i).comp
      (continuous_fst.comp (continuous_snd.comp continuous_snd))).continuousAt
  have hv_c : ∀ a : Fin n, ContinuousAt (fun x : EllParam n ↦ x.2.2.2 a) x₀ := fun a ↦
    ((continuous_apply a).comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousAt
  have hep : ∀ {g : EllParam n → ℂ} (m : ℕ), ContinuousAt g x₀ → g x₀ ≠ 0 →
      ContinuousAt (fun x ↦ ellipticQPochhammer (g x) p x.1 m) x₀ := fun {g} m hg hg0 ↦ by
    simp_rw [ellipticQPochhammer_def]
    exact hc_prod (Finset.range m) fun r _ ↦
      continuousAt_qTheta_comp hden.hp
        (hc_mul ((continuous_pow r).continuousAt.comp hq_c) hg)
        (mul_ne_zero (pow_ne_zero r hden.hq0) hg0)
  have hk_le : ∀ k ∈ weakCompositions n K, ∀ i : Fin n, k i ≤ K := fun k hk i ↦
    (mem_weakCompositions.mp hk) ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  have hk_pair_le : ∀ k ∈ weakCompositions n K, ∀ i j : Fin n, i ≠ j → k i + k j ≤ K :=
    fun k hk i j hij ↦ by
      rw [mem_weakCompositions] at hk
      rw [← hk, ← Finset.add_sum_erase Finset.univ k (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) k
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      omega
  have hqq_ne : ∀ {m : ℕ}, m ≤ K → ellipticQPochhammer x₀.1 p x₀.1 m ≠ 0 := fun {m} hm ↦
    ellipticQPochhammer_ne_zero hden.hp fun r hr m' ↦ by
      rw [← pow_succ]
      exact hden.hq (r + 1) (by omega) (by omega) m'
  have huu_ne : ∀ (i j : Fin n) {k : Fin n → ℕ}, i ≠ j → k i + k j ≤ K →
      ellipticQPochhammer (x₀.1 ^ (-(k j : ℤ)) * (x₀.2.2.1 i / x₀.2.2.1 j)) p x₀.1 (k i) ≠ 0 :=
    fun i j {k} hij hsum ↦ ellipticQPochhammer_ne_zero hden.hp fun r hr m' ↦ by
      rw [← zpow_natCast x₀.1 r, ← mul_assoc, ← zpow_add₀ hden.hq0]
      exact hden.huu i j hij ((r : ℤ) + -(k j : ℤ)) (by omega) (by omega) m'
  have hvv_ne : ∀ (a b : Fin n) {k : Fin n → ℕ}, a ≠ b → k a + k b ≤ K →
      ellipticQPochhammer (x₀.1 ^ (-(k a : ℤ)) * (x₀.2.2.2 a / x₀.2.2.2 b)) p x₀.1 (k b) ≠ 0 :=
    fun a b {k} hab hsum ↦ ellipticQPochhammer_ne_zero hden.hp fun r hr m' ↦ by
      rw [← zpow_natCast x₀.1 r, ← mul_assoc, ← zpow_add₀ hden.hq0]
      exact hden.hvv a b hab ((r : ℤ) + -(k a : ℤ)) (by omega) (by omega) m'
  have huv_ne : ∀ (j a : Fin n) {m : ℕ}, m ≤ K →
      ellipticQPochhammer (x₀.2.2.1 j / x₀.2.2.2 a) p x₀.1 m ≠ 0 :=
    fun j a {m} hm ↦ ellipticQPochhammer_ne_zero hden.hp fun r hr m' ↦
      hden.huv j a r (lt_of_lt_of_le hr hm) m'
  have hmain : ContinuousAt
      (fun x : EllParam n ↦ ellDiffW p x.1 x.2.1 n K x.2.2.1 x.2.2.2) x₀ := by
    have hU : ContinuousAt (fun x : EllParam n ↦ ellSumU p x.1 x.2.1 n K x.2.2.1 x.2.2.2) x₀ := by
      simp_rw [ellSumU_def, ellTermU_def]
      refine hc_sum (weakCompositions n K) fun k hk ↦ ?_
      have h1 := hc_prod (Finset.univ : Finset (Fin n)) fun i _ ↦
        hc_div (hep (k i) (hc_mul hq_c ht_c) (mul_ne_zero hden.hq0 hden.ht0))
          (hep (k i) hq_c hden.hq0) (hqq_ne (hk_le k hk i))
      have h2 := hc_prod (Finset.univ : Finset (Fin n)) fun i _ ↦
        hc_prod (Finset.univ.erase i) fun j hj ↦ by
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        have harg := hc_mul (hq_c.zpow₀ (-(k j : ℤ)) (Or.inl hden.hq0))
          (hc_div (hu_c i) (hu_c j) (hden.hu0 j))
        have harg0 := mul_ne_zero (zpow_ne_zero (-(k j : ℤ)) hden.hq0)
          (div_ne_zero (hden.hu0 i) (hden.hu0 j))
        have harg_t : ContinuousAt (fun x : EllParam n ↦
            x.2.1⁻¹ * x.1 ^ (-(k j : ℤ)) * (x.2.2.1 i / x.2.2.1 j)) x₀ := by
          have heq : (fun x : EllParam n ↦
              x.2.1⁻¹ * x.1 ^ (-(k j : ℤ)) * (x.2.2.1 i / x.2.2.1 j)) =
              fun x ↦ x.2.1⁻¹ * (x.1 ^ (-(k j : ℤ)) * (x.2.2.1 i / x.2.2.1 j)) := by ext x; ring
          rw [heq]; exact hc_mul (ht_c.inv₀ hden.ht0) harg
        exact hc_div
          (hep (k i) harg_t (mul_ne_zero
            (mul_ne_zero (inv_ne_zero hden.ht0) (zpow_ne_zero _ hden.hq0))
            (div_ne_zero (hden.hu0 i) (hden.hu0 j))))
          (hep (k i) harg harg0) (huu_ne i j hij (hk_pair_le k hk i j hij))
      have h3 := hc_prod (Finset.univ : Finset (Fin n)) fun a _ ↦
        hc_prod (Finset.univ : Finset (Fin n)) fun j _ ↦ by
        have harg := hc_div (hu_c j) (hv_c a) (hden.hv0 a)
        have harg0 := div_ne_zero (hden.hu0 j) (hden.hv0 a)
        exact hc_div (hep (k j) (hc_mul ht_c harg) (mul_ne_zero hden.ht0 harg0))
          (hep (k j) harg harg0) (huv_ne j a (hk_le k hk j))
      exact hc_mul (hc_mul h1 h2) h3
    have hV : ContinuousAt (fun x : EllParam n ↦ ellSumV p x.1 x.2.1 n K x.2.2.1 x.2.2.2) x₀ := by
      simp_rw [ellSumV_def, ellTermV_def]
      refine hc_sum (weakCompositions n K) fun k hk ↦ ?_
      have h1 := hc_prod (Finset.univ : Finset (Fin n)) fun a _ ↦
        hc_div (hep (k a) (hc_mul hq_c ht_c) (mul_ne_zero hden.hq0 hden.ht0))
          (hep (k a) hq_c hden.hq0) (hqq_ne (hk_le k hk a))
      have h2 := hc_prod (Finset.univ : Finset (Fin n)) fun a _ ↦
        hc_prod (Finset.univ.erase a) fun b hb ↦ by
        have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
        have harg := hc_mul (hq_c.zpow₀ (-(k a : ℤ)) (Or.inl hden.hq0))
          (hc_div (hv_c a) (hv_c b) (hden.hv0 b))
        have harg0 := mul_ne_zero (zpow_ne_zero (-(k a : ℤ)) hden.hq0)
          (div_ne_zero (hden.hv0 a) (hden.hv0 b))
        have harg_t : ContinuousAt (fun x : EllParam n ↦
            x.2.1⁻¹ * x.1 ^ (-(k a : ℤ)) * (x.2.2.2 a / x.2.2.2 b)) x₀ := by
          have heq : (fun x : EllParam n ↦
              x.2.1⁻¹ * x.1 ^ (-(k a : ℤ)) * (x.2.2.2 a / x.2.2.2 b)) =
              fun x ↦ x.2.1⁻¹ * (x.1 ^ (-(k a : ℤ)) * (x.2.2.2 a / x.2.2.2 b)) := by ext x; ring
          rw [heq]; exact hc_mul (ht_c.inv₀ hden.ht0) harg
        exact hc_div
          (hep (k b) harg_t (mul_ne_zero
            (mul_ne_zero (inv_ne_zero hden.ht0) (zpow_ne_zero _ hden.hq0))
            (div_ne_zero (hden.hv0 a) (hden.hv0 b))))
          (hep (k b) harg harg0) (hvv_ne a b hab (hk_pair_le k hk a b hab))
      have h3 := hc_prod (Finset.univ : Finset (Fin n)) fun a _ ↦
        hc_prod (Finset.univ : Finset (Fin n)) fun j _ ↦ by
        have harg := hc_div (hu_c j) (hv_c a) (hden.hv0 a)
        have harg0 := div_ne_zero (hden.hu0 j) (hden.hv0 a)
        exact hc_div (hep (k a) (hc_mul ht_c harg) (mul_ne_zero hden.ht0 harg0))
          (hep (k a) harg harg0) (huv_ne j a (hk_le k hk a))
      exact hc_mul (hc_mul h1 h2) h3
    simp_rw [ellDiffW_def]
    exact hc_sub hU hV
  have hproj : ContinuousAt
      (fun x : EllParam n ↦ (x.1, x.2.1, x.2.2.1, x₀.2.2.2) : EllParam n → EllParam n) x₀ :=
    hq_c.prodMk (ht_c.prodMk
      (((continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt).prodMk
        continuousAt_const))
  exact ⟨show ContinuousAt
      ((fun x : EllParam n ↦ ellDiffW p x.1 x.2.1 n K x.2.2.1 x.2.2.2) ∘
        fun x : EllParam n ↦ (x.1, x.2.1, x.2.2.1, x₀.2.2.2)) x₀ from hmain.comp hproj, hmain⟩

private theorem ellDiffW_eq_zero_of_dense {n K : ℕ} {p : ℂ}
    {f : ℂ → EllParam n} (hf : Continuous f) {z₀ : ℂ}
    (hden₀ : EllDenNeZero K p (f z₀).1 (f z₀).2.1 (f z₀).2.2.1 (f z₀).2.2.2)
    {B : Set ℂ} (hB : B.Countable)
    (hgen : ∀ z ∉ B, EllDenNeZero K p (f z).1 (f z).2.1 (f z).2.2.1 (f z).2.2.2 →
      ellDiffW p (f z).1 (f z).2.1 n K (f z).2.2.1 (f z).2.2.2 = 0) :
    ellDiffW p (f z₀).1 (f z₀).2.1 n K (f z₀).2.2.1 (f z₀).2.2.2 = 0 := by
  let U : Set ℂ := f ⁻¹' {x | EllDenNeZero K p x.1 x.2.1 x.2.2.1 x.2.2.2}
  have hU_open : IsOpen U := (isOpen_ellDenNeZero_prod hden₀.hp hden₀.hp0).preimage hf
  let g : ℂ → ℂ := fun z ↦ ellDiffW p (f z).1 (f z).2.1 n K (f z).2.2.1 (f z).2.2.2
  have hcont : ContinuousAt g z₀ := (continuousAt_ellDiffW_prod hden₀).2.comp hf.continuousAt
  refine by_contra fun hne ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (Filter.inter_mem (hcont.tendsto.eventually_ne hne) (hU_open.mem_nhds hden₀))
  let ψ : ℝ → ℂ := fun r ↦ z₀ + (((ε / 2) / (1 + Real.exp r) : ℝ) : ℂ)
  have hψ_inj : Function.Injective ψ := fun r₁ r₂ heq ↦ by
    have h1 : (ε / 2) / (1 + Real.exp r₁) = (ε / 2) / (1 + Real.exp r₂) :=
      Complex.ofReal_injective (add_left_cancel heq)
    have hd1 : 0 < 1 + Real.exp r₁ := by linarith [Real.exp_pos r₁]
    have hd2 : 0 < 1 + Real.exp r₂ := by linarith [Real.exp_pos r₂]
    have h2 : (ε / 2) * (1 + Real.exp r₂) = (ε / 2) * (1 + Real.exp r₁) := by
      rwa [div_eq_div_iff hd1.ne' hd2.ne'] at h1
    have h3 : 1 + Real.exp r₂ = 1 + Real.exp r₁ := mul_left_cancel₀ (by positivity) h2
    exact Real.exp_injective (by linarith)
  have hψ_mem : ∀ r : ℝ, ψ r ∈ B := fun r ↦ by
    have hd : 1 < 1 + Real.exp r := by linarith [Real.exp_pos r]
    have hpos : 0 < (ε / 2) / (1 + Real.exp r) := by positivity
    have hlt : (ε / 2) / (1 + Real.exp r) < ε := by
      have : (ε / 2) / (1 + Real.exp r) < (ε / 2) / 1 :=
        div_lt_div_of_pos_left (by positivity) zero_lt_one hd
      linarith
    have hdist : dist (ψ r) z₀ < ε := by
      rw [show dist (ψ r) z₀ = ‖(((ε / 2) / (1 + Real.exp r) : ℝ) : ℂ)‖ by
          simp [ψ, dist_eq_norm],
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      exact hlt
    obtain ⟨hgnz, hzU⟩ := hball hdist
    exact by_contra fun hnotB ↦ hgnz (hgen (ψ r) hnotB hzU)
  exact Cardinal.not_countable_real ((hB.preimage hψ_inj).mono fun r _ ↦ hψ_mem r)

private theorem ellDiffW_density_v {n K : ℕ}
    (hih : ∀ K' < K, ∀ {p' q' t' : ℂ} {u' v' : Fin n → ℂ},
      EllDenNeZero K' p' q' t' u' v' → ellDiffW p' q' t' n K' u' v' = 0)
    {p q t : ℂ} {u v : Fin n → ℂ}
    (hq_pow : ∀ s : ℤ, s ≠ 0 → ∀ m : ℤ, q ^ s ≠ p ^ m)
    (ht_pow : ∀ s : ℤ, s ≠ 0 → ∀ m : ℤ, t ^ s ≠ p ^ m)
    (huu : ∀ i j, i ≠ j → ∀ s m : ℤ, q ^ s * (u i / u j) ≠ p ^ m)
    (hden : EllDenNeZero K p q t u v) :
    ellDiffW p q t n K u v = 0 := by
  suffices hpart : ∀ (S : Finset (Fin n)) {v' : Fin n → ℂ},
      EllDenNeZero K p q t u v' →
      (∀ a ∉ S, ∀ b, a ≠ b → ∀ s m : ℤ, q ^ s * (v' a / v' b) ≠ p ^ m) →
      (∀ j, ∀ a ∉ S, ∀ s m : ℤ, q ^ s * (u j / v' a) ≠ p ^ m) →
      ellDiffW p q t n K u v' = 0 by
    exact hpart Finset.univ hden (fun a ha _ _ _ _ ↦ absurd (Finset.mem_univ a) ha)
      (fun _ a ha _ _ ↦ absurd (Finset.mem_univ a) ha)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro v' hden' hvv' huv'
    exact ellDiffW_eq_zero_generic hih
      { hp := hden'.hp, hp0 := hden'.hp0, hq0 := hden'.hq0, ht0 := hden'.ht0,
        hu0 := hden'.hu0, hv0 := hden'.hv0, hq_pow := hq_pow, ht_pow := ht_pow, huu := huu,
        hvv := fun a b hab s m ↦ hvv' a (Finset.notMem_empty a) b hab s m,
        huv := fun j a s m ↦ huv' j a (Finset.notMem_empty a) s m }
  | insert a₀ S ha₀ ih =>
    intro v' hden' hvv' huv'
    let B : Set ℂ := {0} ∪
      (⋃ (b : Fin n) (_ : b ≠ a₀) (s : ℤ) (m : ℤ), {p ^ m * q ^ (-s) * v' b}) ∪
      (⋃ (j : Fin n) (s : ℤ) (m : ℤ), {p ^ (-m) * q ^ s * u j})
    have hB : B.Countable :=
      ((Set.countable_singleton 0).union
        (Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
          Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
            Set.countable_singleton _)).union
        (Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
          Set.countable_iUnion fun _ ↦ Set.countable_singleton _)
    have hf : Continuous (fun z : ℂ ↦ (q, t, u, Function.update v' a₀ z)) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
        (continuous_pi fun a ↦ by
          by_cases ha : a = a₀
          · subst ha; simp only [Function.update_self]; exact continuous_id
          · simp only [Function.update_of_ne ha]; exact continuous_const)))
    have hden₀ : EllDenNeZero K p q t u (Function.update v' a₀ (v' a₀)) := by
      simpa only [Function.update_eq_self] using hden'
    have hres := ellDiffW_eq_zero_of_dense hf (z₀ := v' a₀) hden₀ hB ?_
    · simpa only [Function.update_eq_self] using hres
    · intro z hzB hdenz
      simp only [B, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, not_or, not_exists] at hzB
      rcases hzB with ⟨⟨hz0, hz_vv⟩, hz_uv⟩
      refine ih hdenz (fun a ha b hab s m ↦ ?_) (fun j a ha s m ↦ ?_)
      · by_cases ha0 : a = a₀
        · subst ha0
          have hb0 : b ≠ a := hab.symm
          simp only [Function.update_self, Function.update_of_ne hb0]
          intro heq
          refine hz_vv b hb0 s m ?_
          have h1 : z = q ^ (-s) * (p ^ m * v' b) := by
            have h2 : q ^ s * z = p ^ m * v' b := by
              simpa [mul_div_assoc] using (div_eq_iff (hden'.hv0 b)).mp
                (show (q ^ s * z) / v' b = p ^ m by simpa [mul_div_assoc] using heq)
            rw [← h2, ← mul_assoc, ← zpow_add₀ hden'.hq0, neg_add_cancel, zpow_zero, one_mul]
          linear_combination h1
        · have ha_ins : a ∉ insert a₀ S := by simp [ha0, ha]
          simp only [Function.update_of_ne ha0]
          by_cases hb0 : b = a₀
          · subst hb0; simp only [Function.update_self]
            intro heq
            refine hz_vv a ha0 (-s) (-m) ?_
            have h1 : p ^ m * z = q ^ s * v' a := by
              simpa [mul_div_assoc] using ((div_eq_iff hz0).mp
                (show (q ^ s * v' a) / z = p ^ m by simpa [mul_div_assoc] using heq)).symm
            have h2 : z = p ^ (-m) * (q ^ s * v' a) := by
              rw [← h1, ← mul_assoc, ← zpow_add₀ hden'.hp0, neg_add_cancel, zpow_zero, one_mul]
            rw [neg_neg]; linear_combination h2
          · simp only [Function.update_of_ne hb0]
            exact hvv' a ha_ins b hab s m
      · by_cases ha0 : a = a₀
        · subst ha0; simp only [Function.update_self]
          intro heq
          refine hz_uv j s m ?_
          have h1 : p ^ m * z = q ^ s * u j := by
            simpa [mul_div_assoc] using ((div_eq_iff hz0).mp
              (show (q ^ s * u j) / z = p ^ m by simpa [mul_div_assoc] using heq)).symm
          have h2 : z = p ^ (-m) * (q ^ s * u j) := by
            rw [← h1, ← mul_assoc, ← zpow_add₀ hden'.hp0, neg_add_cancel, zpow_zero, one_mul]
          linear_combination h2
        · simp only [Function.update_of_ne ha0]
          exact huv' j a (by simp [ha0, ha]) s m

private theorem ellDiffW_density_u {n K : ℕ}
    (hih : ∀ K' < K, ∀ {p' q' t' : ℂ} {u' v' : Fin n → ℂ},
      EllDenNeZero K' p' q' t' u' v' → ellDiffW p' q' t' n K' u' v' = 0)
    {p q t : ℂ} {u v : Fin n → ℂ}
    (hq_pow : ∀ s : ℤ, s ≠ 0 → ∀ m : ℤ, q ^ s ≠ p ^ m)
    (ht_pow : ∀ s : ℤ, s ≠ 0 → ∀ m : ℤ, t ^ s ≠ p ^ m)
    (hden : EllDenNeZero K p q t u v) :
    ellDiffW p q t n K u v = 0 := by
  suffices hpart : ∀ (S : Finset (Fin n)) {u' : Fin n → ℂ},
      EllDenNeZero K p q t u' v →
      (∀ i ∉ S, ∀ j, i ≠ j → ∀ s m : ℤ, q ^ s * (u' i / u' j) ≠ p ^ m) →
      ellDiffW p q t n K u' v = 0 by
    exact hpart Finset.univ hden (fun i hi _ _ _ _ ↦ absurd (Finset.mem_univ i) hi)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro u' hden' huu'
    exact ellDiffW_density_v hih hq_pow ht_pow
      (fun i j hij s m ↦ huu' i (Finset.notMem_empty i) j hij s m) hden'
  | insert i₀ S hi₀ ih =>
    intro u' hden' huu'
    let B : Set ℂ := {0} ∪
      (⋃ (j : Fin n) (_ : j ≠ i₀) (s : ℤ) (m : ℤ), {p ^ m * q ^ (-s) * u' j})
    have hB : B.Countable :=
      (Set.countable_singleton 0).union
        (Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
          Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦ Set.countable_singleton _)
    have hf : Continuous (fun z : ℂ ↦ (q, t, Function.update u' i₀ z, v)) :=
      continuous_const.prodMk (continuous_const.prodMk
        ((continuous_pi fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; simp only [Function.update_self]; exact continuous_id
          · simp only [Function.update_of_ne hi]; exact continuous_const).prodMk continuous_const))
    have hden₀ : EllDenNeZero K p q t (Function.update u' i₀ (u' i₀)) v := by
      simpa only [Function.update_eq_self] using hden'
    have hres := ellDiffW_eq_zero_of_dense hf (z₀ := u' i₀) hden₀ hB ?_
    · simpa only [Function.update_eq_self] using hres
    · intro z hzB hdenz
      simp only [B, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, not_or, not_exists] at hzB
      rcases hzB with ⟨hz0, hz_uu⟩
      refine ih hdenz (fun i hi j hij s m ↦ ?_)
      by_cases hi0 : i = i₀
      · subst hi0
        have hj0 : j ≠ i := hij.symm
        simp only [Function.update_self, Function.update_of_ne hj0]
        intro heq
        refine hz_uu j hj0 s m ?_
        have h1 : q ^ s * z = p ^ m * u' j := by
          simpa [mul_div_assoc] using (div_eq_iff (hden'.hu0 j)).mp
            (show (q ^ s * z) / u' j = p ^ m by simpa [mul_div_assoc] using heq)
        have h2 : z = q ^ (-s) * (p ^ m * u' j) := by
          rw [← h1, ← mul_assoc, ← zpow_add₀ hden'.hq0, neg_add_cancel, zpow_zero, one_mul]
        linear_combination h2
      · have hi_ins : i ∉ insert i₀ S := by simp [hi0, hi]
        simp only [Function.update_of_ne hi0]
        by_cases hj0 : j = i₀
        · subst hj0; simp only [Function.update_self]
          intro heq
          refine hz_uu i hi0 (-s) (-m) ?_
          have h1 : p ^ m * z = q ^ s * u' i := by
            simpa [mul_div_assoc] using ((div_eq_iff hz0).mp
              (show (q ^ s * u' i) / z = p ^ m by simpa [mul_div_assoc] using heq)).symm
          have h2 : z = p ^ (-m) * (q ^ s * u' i) := by
            rw [← h1, ← mul_assoc, ← zpow_add₀ hden'.hp0, neg_add_cancel, zpow_zero, one_mul]
          rw [neg_neg]; linear_combination h2
        · simp only [Function.update_of_ne hj0]
          exact huu' i hi_ins j hij s m

/-- Vanishing of `ellDiffW` under `EllDenNeZero` (`\label{A6}`, `main.tex:510-521`). -/
theorem ellDiffW_eq_zero {n K : ℕ} {p q t : ℂ} {u v : Fin n → ℂ}
    (hden : EllDenNeZero K p q t u v) :
    ellDiffW p q t n K u v = 0 := by
  induction K using Nat.strong_induction_on generalizing p q t u v with
  | ind K ih =>
    have hstep_t : ∀ {q' t' : ℂ} {u' v' : Fin n → ℂ},
        (∀ s : ℤ, s ≠ 0 → ∀ m : ℤ, q' ^ s ≠ p ^ m) →
        EllDenNeZero K p q' t' u' v' →
        ellDiffW p q' t' n K u' v' = 0 := by
      intro q' t' u' v' hq_pow hden'
      let Bt : Set ℂ := {0} ∪ ⋃ (m : ℤ), {z : ℂ | ∃ s : ℤ, s ≠ 0 ∧ z ^ s = p ^ m}
      have hBt : Bt.Countable :=
        (Set.countable_singleton 0).union
          (Set.countable_iUnion fun m ↦ countable_zpow_eq_ell (p ^ m))
      have hft : Continuous (fun z : ℂ ↦ (q', z, u', v')) :=
        continuous_const.prodMk (continuous_id.prodMk
          (continuous_const.prodMk continuous_const))
      exact ellDiffW_eq_zero_of_dense hft (z₀ := t') hden' hBt fun z hzBt hdenz ↦ by
        simp only [Bt, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
          not_or, not_exists, not_and] at hzBt
        exact ellDiffW_density_u (fun K' hlt {_ _ _ _ _} hd ↦ ih K' hlt hd)
          hq_pow (fun s hs m heq ↦ hzBt.2 m s hs heq) hdenz
    let Bq : Set ℂ := {0} ∪ ⋃ (m : ℤ), {z : ℂ | ∃ s : ℤ, s ≠ 0 ∧ z ^ s = p ^ m}
    have hBq : Bq.Countable :=
      (Set.countable_singleton 0).union
        (Set.countable_iUnion fun m ↦ countable_zpow_eq_ell (p ^ m))
    have hfq : Continuous (fun z : ℂ ↦ (z, t, u, v)) :=
      continuous_id.prodMk (continuous_const.prodMk
        (continuous_const.prodMk continuous_const))
    exact ellDiffW_eq_zero_of_dense hfq (z₀ := q) hden hBq fun z hzBq hdenz ↦ by
      simp only [Bq, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
        not_or, not_exists, not_and] at hzBq
      exact hstep_t (fun s hs m heq ↦ hzBq.2 m s hs heq) hdenz

/-- **Elliptic hypergeometric identity (`\label{A6}`, `main.tex:510-521`)**: for every `(n, K)` and
every `(p, q, t, u, v)` satisfying `EllDenNeZero K p q t u v`, `ellSumU` equals `ellSumV`. -/
theorem ellipticHypergeometricIdentity {n K : ℕ} {p q t : ℂ} {u v : Fin n → ℂ}
    (hden : EllDenNeZero K p q t u v) :
    ellSumU p q t n K u v = ellSumV p q t n K u v :=
  sub_eq_zero.mp (ellDiffW_eq_zero hden)

/-! ### Explicit parameter existence for `EllDenNeZero` -/

private theorem two_zpow_ne_inv_three_zpow {a : ℤ} (ha : a ≠ 0) (m : ℤ) :
    (2 : ℂ) ^ a ≠ (1 / 3 : ℂ) ^ m := by
  have aux : ∀ {k : ℕ}, 1 ≤ k → ∀ l : ℤ, (2 : ℂ) ^ k ≠ (1 / 3 : ℂ) ^ l := by
    intro k hk l heq
    rcases le_or_gt 0 l with hl | hl
    · lift l to ℕ using hl
      have hr : (2 : ℝ) ^ k = (1 / 3 : ℝ) ^ l := by
        have hc : (((2 : ℝ) ^ k : ℝ) : ℂ) = (((1 / 3 : ℝ) ^ l : ℝ) : ℂ) := by simpa using heq
        exact Complex.ofReal_injective hc
      have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
        calc (2 : ℝ) = 2 ^ 1 * 1 := by ring
          _ ≤ 2 ^ 1 * 2 ^ k' :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) (by norm_num)
          _ = 2 ^ (1 + k') := (pow_add 2 1 k').symm
      have hle1 : (1 / 3 : ℝ) ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    · obtain ⟨d, rfl⟩ : ∃ d : ℕ, l = -(d : ℤ) := ⟨(-l).toNat, by omega⟩
      have h3 : (1 / 3 : ℂ) ^ (-(d : ℤ)) = (3 : ℂ) ^ d := by
        rw [one_div, inv_zpow, ← zpow_neg, neg_neg, zpow_natCast]
      rw [h3] at heq
      have hnat : 2 ^ k = 3 ^ d := by
        have hc : ((2 ^ k : ℕ) : ℂ) = ((3 ^ d : ℕ) : ℂ) := by simpa using heq
        exact Nat.cast_injective hc
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
      have hm2 : (2 ^ (1 + k')) % 2 = 0 := by rw [pow_add]; simp
      have hm3 : (3 ^ d) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
      omega
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · obtain ⟨k, hk1, rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ a = -(k : ℤ) :=
      ⟨a.natAbs, Int.natAbs_pos.mpr ha, by omega⟩
    intro heq
    have hinv : (2 : ℂ) ^ k = (1 / 3 : ℂ) ^ (-m) := by
      have h1 := congrArg Inv.inv heq
      simpa [zpow_neg, zpow_natCast] using h1
    exact aux hk1 (-m) hinv
  · obtain ⟨k, hk1, rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ a = (k : ℤ) :=
      ⟨a.natAbs, Int.natAbs_pos.mpr ha, by omega⟩
    simpa [zpow_natCast] using aux hk1 m

/-- Explicit parameter tuple `(p, q, t, u, v)` satisfying `EllDenNeZero K p q t u v` for every
`n, K : ℕ`. -/
theorem exists_ellDenNeZero (n K : ℕ) :
    ∃ (p q t : ℂ) (u v : Fin n → ℂ), EllDenNeZero K p q t u v := by
  refine ⟨1 / 3, 2, 5,
    fun i ↦ (2 : ℂ) ^ ((K + 1) * (i.1 + 1)),
    fun a ↦ (2 : ℂ) ^ ((K + 1) * (n + a.1 + 2)), ?_⟩
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  refine
    { hp := by norm_num
      hp0 := by norm_num
      hq0 := h2ne
      ht0 := by norm_num
      hu0 := fun _ ↦ pow_ne_zero _ h2ne
      hv0 := fun _ ↦ pow_ne_zero _ h2ne
      hq := fun r hr1 _ m ↦ by
        rw [← zpow_natCast]
        exact two_zpow_ne_inv_three_zpow (by omega) m
      huu := fun i j hij s hlo hhi m ↦ by
        have hij_v : (i.1 : ℤ) ≠ (j.1 : ℤ) := fun h ↦ hij (Fin.ext (Nat.cast_injective h))
        have hrew : (2 : ℂ) ^ s * ((2 : ℂ) ^ ((K + 1) * (i.1 + 1)) /
            (2 : ℂ) ^ ((K + 1) * (j.1 + 1))) =
            (2 : ℂ) ^ (s + ((K + 1 : ℕ) : ℤ) * ((i.1 : ℤ) - (j.1 : ℤ))) := by
          rw [← zpow_natCast (2 : ℂ) ((K + 1) * (i.1 + 1)),
            ← zpow_natCast (2 : ℂ) ((K + 1) * (j.1 + 1)), ← zpow_sub₀ h2ne, ← zpow_add₀ h2ne]
          congr 1; push_cast; ring
        rw [hrew]
        refine two_zpow_ne_inv_three_zpow ?_ m
        rcases lt_or_gt_of_ne hij_v with hlt | hgt
        · have hle : ((i.1 : ℤ) - (j.1 : ℤ)) ≤ -1 := by omega
          have hmul : ((K + 1 : ℕ) : ℤ) * ((i.1 : ℤ) - (j.1 : ℤ)) ≤ -((K + 1 : ℕ) : ℤ) := by
            nlinarith
          omega
        · have hge : 1 ≤ (i.1 : ℤ) - (j.1 : ℤ) := by omega
          have hmul : ((K + 1 : ℕ) : ℤ) ≤ ((K + 1 : ℕ) : ℤ) * ((i.1 : ℤ) - (j.1 : ℤ)) := by
            nlinarith
          omega
      hvv := fun a b hab s hlo hhi m ↦ by
        have hab_v : (a.1 : ℤ) ≠ (b.1 : ℤ) := fun h ↦ hab (Fin.ext (Nat.cast_injective h))
        have hrew : (2 : ℂ) ^ s * ((2 : ℂ) ^ ((K + 1) * (n + a.1 + 2)) /
            (2 : ℂ) ^ ((K + 1) * (n + b.1 + 2))) =
            (2 : ℂ) ^ (s + ((K + 1 : ℕ) : ℤ) * ((a.1 : ℤ) - (b.1 : ℤ))) := by
          rw [← zpow_natCast (2 : ℂ) ((K + 1) * (n + a.1 + 2)),
            ← zpow_natCast (2 : ℂ) ((K + 1) * (n + b.1 + 2)), ← zpow_sub₀ h2ne, ← zpow_add₀ h2ne]
          congr 1; push_cast; ring
        rw [hrew]
        refine two_zpow_ne_inv_three_zpow ?_ m
        rcases lt_or_gt_of_ne hab_v with hlt | hgt
        · have hle : ((a.1 : ℤ) - (b.1 : ℤ)) ≤ -1 := by omega
          have hmul : ((K + 1 : ℕ) : ℤ) * ((a.1 : ℤ) - (b.1 : ℤ)) ≤ -((K + 1 : ℕ) : ℤ) := by
            nlinarith
          omega
        · have hge : 1 ≤ (a.1 : ℤ) - (b.1 : ℤ) := by omega
          have hmul : ((K + 1 : ℕ) : ℤ) ≤ ((K + 1 : ℕ) : ℤ) * ((a.1 : ℤ) - (b.1 : ℤ)) := by
            nlinarith
          omega
      huv := fun j a r hrK m ↦ by
        have hj_lt : j.1 < n := j.2
        have hrew : (2 : ℂ) ^ r * ((2 : ℂ) ^ ((K + 1) * (j.1 + 1)) /
            (2 : ℂ) ^ ((K + 1) * (n + a.1 + 2))) =
            (2 : ℂ) ^ ((r : ℤ) + ((K + 1 : ℕ) : ℤ) * ((j.1 + 1 : ℤ) - (n + a.1 + 2 : ℤ))) := by
          rw [← zpow_natCast (2 : ℂ) r, ← zpow_natCast (2 : ℂ) ((K + 1) * (j.1 + 1)),
            ← zpow_natCast (2 : ℂ) ((K + 1) * (n + a.1 + 2)), ← zpow_sub₀ h2ne, ← zpow_add₀ h2ne]
          congr 1; push_cast; ring
        rw [hrew]
        refine two_zpow_ne_inv_three_zpow ?_ m
        have hle : (j.1 + 1 : ℤ) - (n + a.1 + 2 : ℤ) ≤ -2 := by omega
        have hmul : ((K + 1 : ℕ) : ℤ) * ((j.1 + 1 : ℤ) - (n + a.1 + 2 : ℤ)) ≤
            -2 * ((K + 1 : ℕ) : ℤ) := by nlinarith
        omega }

end EllipticProof

end Papers.arxiv_2303_07350

end

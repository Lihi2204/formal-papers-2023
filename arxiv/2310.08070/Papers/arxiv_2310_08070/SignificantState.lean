module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Lyu, Avishay Tal, Hongxun Wu, Junzhao
   Yang, "Tight Time-Space Lower Bounds for Constant-Pass Learning", arXiv:2310.08070,
   https://arxiv.org/abs/2310.08070. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08070.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Significant-State Probability Bounds (`arXiv:2310.08070`, Appendix A)

This module formalizes Appendix A (`significant-analysis.tex`) of Lyu–Tal–Wu–Yang
(`arXiv:2310.08070`): upper-bounding the probability of reaching any significant state in a
truncated one-pass subprogram with high-probability edges, counters `ch`/`cb`, and union
significant-value stopping sets.

## Main definitions

- `biasDelta`: integer bias increment `⌊-log₂(p)⌋₊` used for high-probability edges.
- `TruncatedPass`: abstract layer-by-layer truncated one-pass program with high-probability edge
  sets, counters `ch`/`cb`, and union significant-value stopping sets.
- `TruncatedPass.progressZ`, `TruncatedPass.progressZEdge`: `L_k`-inner-product progress
  potentials `Z_i` and `Z'_i` (`significant-analysis.tex:221, 248`).

## Main results

- `claim_v1_sig_value_stop`: tail mass of `SigV^{(all)}(v)` (`significant-analysis.tex`, Claim 6).
- `TruncatedPass.edge_evolution_condDistX`, `TruncatedPass.edgeNormFactor_ge`: posterior update
  and normalization lower bound `c_e` along a surviving edge (`significant-analysis.tex`, Claim 7).
- `TruncatedPass.lemma_Pe_bound`, `TruncatedPass.coro_sig_state_ell2_bound`: `ℓ₂`-norm bounds for
  edge and vertex posteriors (`significant-analysis.tex`, Lemma 10 and Corollary 3).
- `TruncatedPass.claim_v1_to_e_slow_grow`, `TruncatedPass.lemma_Zi_grow`: single-step growth of
  the progress function `Z_i` (`significant-analysis.tex`, Claim 8 and Lemma 11).
- `TruncatedPass.lemma_sig_state_core`, `TruncatedPass.lemma_sig_state_multi_pass`: upper bound on
  reaching any significant state (`significant-analysis.tex`, Lemma 9).
-/

public section

namespace Papers.arxiv_2310_08070

/-! ### Elementary analytic bounds -/

private theorem rpow_add_le_add_rpow {a b k : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hk : 1 ≤ k) :
    a ^ k + b ≤ (a + b) ^ k := by
  have ha0 : 0 < a := by linarith
  have hk0 : 0 < k := by linarith
  set t : ℝ := b / a
  have ht : 0 ≤ t := div_nonneg hb (le_of_lt ha0)
  have hamgm : (1 + k * t) ^ (1 / k) * (1 : ℝ) ^ (1 - 1 / k) ≤
      (1 / k) * (1 + k * t) + (1 - 1 / k) * 1 :=
    Real.geom_mean_le_arith_mean2_weighted (by positivity)
      (sub_nonneg.mpr ((div_le_one hk0).mpr hk)) (by positivity) zero_le_one (by ring)
  rw [Real.one_rpow, mul_one] at hamgm
  have hrhs : (1 / k) * (1 + k * t) + (1 - 1 / k) * 1 = 1 + t := by field_simp [ne_of_gt hk0]; ring
  rw [hrhs] at hamgm
  have hbern : 1 + k * t ≤ (1 + t) ^ k := by
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hamgm (le_of_lt hk0)
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hk0), Real.rpow_one] at hp
  have hak : 0 ≤ a ^ k := Real.rpow_nonneg (le_of_lt ha0) k
  have hmul : a ^ k * (1 + k * t) ≤ (a + b) ^ k := by
    calc a ^ k * (1 + k * t)
        ≤ a ^ k * (1 + t) ^ k := mul_le_mul_of_nonneg_left hbern hak
      _ = (a * (1 + t)) ^ k := (Real.mul_rpow (le_of_lt ha0) (by linarith)).symm
      _ = (a + b) ^ k := by congr 1; simp only [t]; field_simp [ne_of_gt ha0]
  have ha1 : a ≤ a ^ k := by
    calc a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
      _ ≤ a ^ k := Real.rpow_le_rpow_of_exponent_le ha hk
  have hkb : b ≤ a ^ k * (k * t) := by
    have h1 : a ^ k * (k * t) = (a ^ k / a) * (k * b) := by simp only [t]; ring
    rw [h1]
    have h2 : 1 ≤ a ^ k / a := (one_le_div ha0).mpr ha1
    have h3 : b ≤ k * b := by nlinarith
    nlinarith
  linarith

/-! ### Abstract Truncated One-Pass Program (`significant-analysis.tex`, Section A.1) -/

/-- Abstract interface for a length-`T` truncated one-pass program (`significant-analysis.tex`),
capturing the single-pass (`j = 1`), two-pass (`j = 2`), and multi-pass (`j ≥ 1`) pass-`j`
subprograms uniformly. -/
structure TruncatedPass (T : ℕ) (V A X : Type*) [Fintype V] [Fintype A] [Fintype X]
    (M : A → X → ℤˣ) (k_ext r_ext ell_s ell_sigv ell_high ell_bias : ℝ) where
  /-- Starting vertex `v₀` at layer `0`. -/
  start : V
  /-- Deterministic underlying transition from layer `i` to `i + 1`. -/
  step : Fin T → V → A → ℤˣ → V
  /-- High-probability edge counter `ch(v)` at layer `i`. -/
  ch : Fin (T + 1) → V → ℕ
  /-- Bias counter `cb(v)` at layer `i`. -/
  cb : Fin (T + 1) → V → ℕ
  /-- Number of distributions contributing to `SigV^{(all)}` (`j ≥ 1`). -/
  j : ℕ
  /-- `j ≥ 1`. -/
  hj : 1 ≤ j
  /-- Truncated reachability event `v₀ → v` at layer `i`. -/
  reach : Fin (T + 1) → V → X × (Fin T → A) → Prop
  /-- Significant-value stopping set `SigV^{(all)}(u)` at layer `i < T`. -/
  sigValAll : Fin T → V → X → Prop
  /-- High-probability edge set `High(u)` at layer `i < T`. -/
  high : Fin T → V → A → Prop
  /-- Vertex-and-edge admissibility predicate (does not stop at `u` or on edge `(a, b)`). -/
  canTraverse : Fin T → V → A → ℤˣ → Prop
  /-- Edge-traversal event `v₀ → e` for edge `(u, (a, b))` at layer `i`. -/
  edgeReach : Fin T → V → A → ℤˣ → X × (Fin T → A) → Prop
  /-- Layer-`0` reachability is concentrated on `start`. -/
  reach_zero : ∀ v p, reach 0 v p ↔ v = start
  /-- Initial counters at `start` are `0`. -/
  ch_zero : ch 0 start = 0
  cb_zero : cb 0 start = 0
  /-- Vertices at layer `i` are reached disjointly. -/
  reach_disjoint : ∀ i u₁ u₂ p, reach i u₁ p → reach i u₂ p → u₁ = u₂
  /-- Layer-`i` reachability depends only on `x` and `a_0, ..., a_{i-1}`. -/
  reach_prefix : ∀ (i : Fin T) u x a₁ a₂,
    (∀ t : Fin T, t.val < i.val → a₁ t = a₂ t) →
    (reach i.castSucc u (x, a₁) ↔ reach i.castSucc u (x, a₂))
  /-- Exact characterization of edge traversal. -/
  edgeReach_iff : ∀ i u a b p,
    edgeReach i u a b p ↔
      reach i.castSucc u p ∧ ¬ sigValAll i u p.1 ∧ p.2 i = a ∧ M a p.1 = b ∧ canTraverse i u a b
  /-- Exact recursive characterization of layer `i + 1` reachability. -/
  reach_succ : ∀ (i : Fin T) v p,
    reach i.succ v p ↔ ∃ u a b, edgeReach i u a b p ∧ step i u a b = v
  /-- Any traversable vertex is non-significant. -/
  not_sig_of_canTraverse : ∀ i u a b, canTraverse i u a b →
    0 < unifProb (reach i.castSucc u) →
    l2Norm (condDistX (reach i.castSucc u)) ≤ (2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹
  /-- Exact upper bound on `condDistX` outside `SigV^{(all)}(u)`. -/
  not_sigValAll_le : ∀ i u a b, canTraverse i u a b →
    ∀ x, ¬ sigValAll i u x →
      condDistX (reach i.castSucc u) x ≤ (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹
  /-- Tail mass bound for `SigV^{(all)}(u)` (from `claim_v1_sig_value_stop`). -/
  sigValAll_tail : ∀ i u a b, canTraverse i u a b →
    0 < unifProb (reach i.castSucc u) →
    massOf (sigValAll i u) (condDistX (reach i.castSucc u)) ≤
      (j : ℝ) * (2 : ℝ) ^ (2 * ell_s - ell_sigv)
  /-- High-probability set cardinality bound (`|High(u)| ≤ 2^(-k_ext / 2) · |A|`). -/
  high_card : ∀ i u, unifProb (high i u) ≤ (2 : ℝ) ^ (-(k_ext / 2))
  /-- Non-high traversable edges are unbiased within `2^(-r_ext)`. -/
  nonHigh_unbiased : ∀ i u a b, canTraverse i u a b → ¬ high i u a →
    0 < unifProb (reach i.castSucc u) →
    (1 / 2 : ℝ) - (2 : ℝ) ^ (-r_ext) ≤
      massOf (fun x => M a x = b) (condDistX (reach i.castSucc u))
  /-- Counters remain unchanged along non-high edges. -/
  nonHigh_counters : ∀ i u a b, canTraverse i u a b → ¬ high i u a →
    ch i.succ (step i u a b) = ch i.castSucc u ∧ cb i.succ (step i u a b) = cb i.castSucc u
  /-- Counter updates and probability lower bound along high-probability edges. -/
  high_counters : ∀ i u a b, canTraverse i u a b → high i u a →
    0 < unifProb (reach i.castSucc u) →
    ch i.succ (step i u a b) = ch i.castSucc u + 1 ∧
      cb i.castSucc u ≤ cb i.succ (step i u a b) ∧
      ((cb i.succ (step i u a b) : ℝ) - (cb i.castSucc u : ℝ) ≤ ell_bias) ∧
      (2 : ℝ) ^ (-((cb i.succ (step i u a b) : ℝ) - (cb i.castSucc u : ℝ)) - 1) ≤
        massOf (fun x => M a x = b) (condDistX (reach i.castSucc u))
  /-- Counter bounds on every reachable vertex (`ch ≤ ℓ_high`, `cb ≤ ℓ_bias`). -/
  ch_le : ∀ i v, 0 < unifProb (reach i v) → (ch i v : ℝ) ≤ ell_high
  cb_le : ∀ i v, 0 < unifProb (reach i v) → (cb i v : ℝ) ≤ ell_bias

namespace TruncatedPass

section Basic

variable {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
  {M : A → X → ℤˣ} {k_ext r_ext ell_s ell_sigv ell_high ell_bias : ℝ}

/-- Normalization factor `c_e = Pr_{x' ~ ℙ_{x | u}}[x' ∉ SigV^{(all)}(u) ∧ M(a, x') = b]`. -/
noncomputable def edgeNormFactor
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    (i : Fin T) (u : V) (a : A) (b : ℤˣ) : ℝ :=
  massOf (fun x => ¬ B.sigValAll i u x ∧ M a x = b) (condDistX (B.reach i.castSucc u))

theorem unifProb_edgeReach_eq_zero_of_not_canTraverse
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    (i : Fin T) (u : V) (a : A) (b : ℤˣ) (hnot : ¬ B.canTraverse i u a b) :
    unifProb (B.edgeReach i u a b) = 0 := by
  rw [unifProb_eq_zero_iff]
  intro p hp
  exact hnot ((B.edgeReach_iff i u a b p).mp hp).2.2.2.2

theorem canTraverse_of_edgeReach_pos
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    {i : Fin T} {u : V} {a : A} {b : ℤˣ} (hpos : 0 < unifProb (B.edgeReach i u a b)) :
    B.canTraverse i u a b := by
  by_contra hnot
  linarith [B.unifProb_edgeReach_eq_zero_of_not_canTraverse i u a b hnot]

theorem reach_pos_of_edgeReach_pos
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    {i : Fin T} {u : V} {a : A} {b : ℤˣ} (hpos : 0 < unifProb (B.edgeReach i u a b)) :
    0 < unifProb (B.reach i.castSucc u) := by
  rcases (unifProb_pos_iff _).mp hpos with ⟨p, hp⟩
  exact (unifProb_pos_iff _).mpr ⟨p, ((B.edgeReach_iff i u a b p).mp hp).1⟩

private theorem edgeReach_disjoint
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    (i : Fin T) (e₁ e₂ : V × A × ℤˣ) (hne : e₁ ≠ e₂) (p : X × (Fin T → A)) :
    ¬ (B.edgeReach i e₁.1 e₁.2.1 e₁.2.2 p ∧ B.edgeReach i e₂.1 e₂.2.1 e₂.2.2 p) := by
  rintro ⟨h1, h2⟩
  rw [B.edgeReach_iff] at h1 h2
  apply hne
  have hu : e₁.1 = e₂.1 := B.reach_disjoint i.castSucc e₁.1 e₂.1 p h1.1 h2.1
  have ha : e₁.2.1 = e₂.2.1 := h1.2.2.1.symm.trans h2.2.2.1
  have hb : e₁.2.2 = e₂.2.2 := by rw [← h1.2.2.2.1, ha, h2.2.2.2.1]
  exact Prod.ext hu (Prod.ext ha hb)

private theorem reach_succ_prob_eq_sum [DecidableEq V]
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    (i : Fin T) (v : V) :
    unifProb (B.reach i.succ v) =
      ∑ e ∈ (Finset.univ : Finset (V × A × ℤˣ)).filter (fun e => B.step i e.1 e.2.1 e.2.2 = v),
        unifProb (B.edgeReach i e.1 e.2.1 e.2.2) := by
  rw [← unifProb_sum_disjoint]
  · refine unifProb_congr fun p => ?_
    rw [B.reach_succ]
    constructor
    · rintro ⟨u, a, b, he, hst⟩
      exact ⟨(u, a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩, he⟩
    · rintro ⟨⟨u, a, b⟩, hmem, he⟩
      exact ⟨u, a, b, he, (Finset.mem_filter.mp hmem).2⟩
  · intro e₁ _ e₂ _ hne p
    exact B.edgeReach_disjoint i e₁ e₂ hne p

private theorem condDistX_succ_eq_convex_combo [DecidableEq V]
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    (i : Fin T) (v : V) (hv : 0 < unifProb (B.reach i.succ v)) (x : X) :
    condDistX (B.reach i.succ v) x =
      ∑ e ∈ (Finset.univ : Finset (V × A × ℤˣ)).filter (fun e => B.step i e.1 e.2.1 e.2.2 = v),
        (unifProb (B.edgeReach i e.1 e.2.1 e.2.2) / unifProb (B.reach i.succ v)) *
          condDistX (B.edgeReach i e.1 e.2.1 e.2.2) x := by
  set S := (Finset.univ : Finset (V × A × ℤˣ)).filter (fun e => B.step i e.1 e.2.1 e.2.2 = v)
  have hnum : unifProb (fun p : X × (Fin T → A) => p.1 = x ∧ B.reach i.succ v p) =
      ∑ e ∈ S, unifProb (fun p : X × (Fin T → A) => p.1 = x ∧ B.edgeReach i e.1 e.2.1 e.2.2 p) := by
    rw [← unifProb_sum_disjoint]
    · refine unifProb_congr fun p => ?_
      rw [B.reach_succ]
      constructor
      · rintro ⟨hp1, u, a, b, he, hst⟩
        exact ⟨(u, a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩, hp1, he⟩
      · rintro ⟨⟨u, a, b⟩, hmem, hp1, he⟩
        exact ⟨hp1, u, a, b, he, (Finset.mem_filter.mp hmem).2⟩
    · intro e₁ _ e₂ _ hne p ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
      exact B.edgeReach_disjoint i e₁ e₂ hne p ⟨h1, h2⟩
  have hmul : condDistX (B.reach i.succ v) x * unifProb (B.reach i.succ v) =
      ∑ e ∈ S, unifProb (B.edgeReach i e.1 e.2.1 e.2.2) *
        condDistX (B.edgeReach i e.1 e.2.1 e.2.2) x := by
    rw [condDistX_mul_prob, hnum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← condDistX_mul_prob, mul_comm]
  have hdiv : (∑ e ∈ S, (unifProb (B.edgeReach i e.1 e.2.1 e.2.2) / unifProb (B.reach i.succ v)) *
      condDistX (B.edgeReach i e.1 e.2.1 e.2.2) x) * unifProb (B.reach i.succ v) =
      ∑ e ∈ S, unifProb (B.edgeReach i e.1 e.2.1 e.2.2) *
        condDistX (B.edgeReach i e.1 e.2.1 e.2.2) x := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    field_simp [ne_of_gt hv]
  exact mul_right_cancel₀ (ne_of_gt hv) (hmul.trans hdiv.symm)

end Basic

section Analysis

variable {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
  [Nonempty A] [Nonempty X] {M : A → X → ℤˣ}
  {k_ext r_ext ell_s ell_sigv ell_high ell_bias : ℝ}

omit [Nonempty X] in
/-- Exact traversal probability of edge `(u, (a, b))` at layer `i` when `canTraverse i u a b`. -/
theorem unifProb_edgeReach_eq
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    (i : Fin T) (u : V) (a : A) (b : ℤˣ) (hcan : B.canTraverse i u a b) :
    unifProb (B.edgeReach i u a b) =
      (Fintype.card A : ℝ)⁻¹ * unifProb (B.reach i.castSucc u) * B.edgeNormFactor i u a b := by
  have hcongr : unifProb (B.edgeReach i u a b) =
      unifProb (fun p : X × (Fin T → A) =>
        B.reach i.castSucc u p ∧ (¬ B.sigValAll i u p.1 ∧ M a p.1 = b) ∧ p.2 i = a) :=
    unifProb_congr fun p => by
      rw [B.edgeReach_iff]
      constructor
      · rintro ⟨hr, hns, ha, hM, _⟩; exact ⟨hr, ⟨hns, hM⟩, ha⟩
      · rintro ⟨hr, ⟨hns, hM⟩, ha⟩; exact ⟨hr, hns, ha, hM, hcan⟩
  rw [hcongr, unifProb_prefix_and_coord i (B.reach i.castSucc u) (B.reach_prefix i u)
    (fun x => ¬ B.sigValAll i u x ∧ M a x = b) a,
    unifProb_and_of_X_pred_massOf (B.reach i.castSucc u)
      (fun x => ¬ B.sigValAll i u x ∧ M a x = b), edgeNormFactor, mul_assoc]

omit [Nonempty X] in
theorem edgeNormFactor_pos_of_edgeReach_pos
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    {i : Fin T} {u : V} {a : A} {b : ℤˣ} (hpos : 0 < unifProb (B.edgeReach i u a b)) :
    0 < B.edgeNormFactor i u a b := by
  have hcan := B.canTraverse_of_edgeReach_pos hpos
  have hu : 0 < unifProb (B.reach i.castSucc u) := B.reach_pos_of_edgeReach_pos hpos
  have heq := B.unifProb_edgeReach_eq i u a b hcan
  rw [heq] at hpos
  have hA : (0 : ℝ) < (Fintype.card A : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  by_contra hle
  have h0 : B.edgeNormFactor i u a b ≤ 0 := not_lt.mp hle
  nlinarith [mul_pos hA hu]

omit [Nonempty X] in
/-- **Claim 7 (`significant-analysis.tex:111-176`, `edge-evolution-second-pass`)**:
Exact formula for `ℙ_{x | e}` along any surviving edge `e = (u, (a, b))`. -/
theorem edge_evolution_condDistX
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    {i : Fin T} {u : V} {a : A} {b : ℤˣ} (hpos : 0 < unifProb (B.edgeReach i u a b)) (x' : X) :
    ((¬ B.sigValAll i u x' ∧ M a x' = b) →
      condDistX (B.edgeReach i u a b) x' =
        condDistX (B.reach i.castSucc u) x' * (B.edgeNormFactor i u a b)⁻¹) ∧
    (¬ (¬ B.sigValAll i u x' ∧ M a x' = b) →
      condDistX (B.edgeReach i u a b) x' = 0) := by
  have hcan := B.canTraverse_of_edgeReach_pos hpos
  have hu : 0 < unifProb (B.reach i.castSucc u) := B.reach_pos_of_edgeReach_pos hpos
  have hce : 0 < B.edgeNormFactor i u a b := B.edgeNormFactor_pos_of_edgeReach_pos hpos
  have hA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · intro hx
    have hnum : unifProb (fun p : X × (Fin T → A) => p.1 = x' ∧ B.edgeReach i u a b p) =
        (Fintype.card A : ℝ)⁻¹ *
          unifProb (fun p : X × (Fin T → A) => B.reach i.castSucc u p ∧ p.1 = x') := by
      have hc : unifProb (fun p : X × (Fin T → A) => p.1 = x' ∧ B.edgeReach i u a b p) =
          unifProb (fun p : X × (Fin T → A) =>
            B.reach i.castSucc u p ∧ (p.1 = x') ∧ p.2 i = a) :=
        unifProb_congr fun p => by
          rw [B.edgeReach_iff]
          constructor
          · rintro ⟨hp1, hr, _, ha, _, _⟩; exact ⟨hr, hp1, ha⟩
          · rintro ⟨hr, hp1, ha⟩
            rw [hp1]
            exact ⟨rfl, hr, hx.1, ha, hx.2, hcan⟩
      rw [hc, unifProb_prefix_and_coord i (B.reach i.castSucc u) (B.reach_prefix i u)
        (fun x => x = x') a]
    have hnum' : unifProb (fun p : X × (Fin T → A) => B.reach i.castSucc u p ∧ p.1 = x') =
        condDistX (B.reach i.castSucc u) x' * unifProb (B.reach i.castSucc u) := by
      rw [condDistX_mul_prob]
      exact unifProb_congr fun _ => and_comm
    rw [condDistX_eq_div_unifProb, hnum, hnum', B.unifProb_edgeReach_eq i u a b hcan]
    field_simp [hA, ne_of_gt hu, ne_of_gt hce]
  · intro hx
    have h0 : unifProb (fun p : X × (Fin T → A) => p.1 = x' ∧ B.edgeReach i u a b p) = 0 := by
      rw [unifProb_eq_zero_iff]
      rintro p ⟨hp1, he⟩
      rw [B.edgeReach_iff] at he
      rw [hp1] at he
      exact hx ⟨he.2.1, he.2.2.2.1⟩
    rw [condDistX_eq_div_unifProb, h0, zero_div]

omit [Nonempty A] [Nonempty X] in
/-- Normalization factor lower bound (`significant-analysis.tex:122-127`, Claim 7) parameterized
by `δ > 0` with `2^(-r_ext) ≤ δ` and `j · 2^(2 ℓ_s - ℓ_sigv) ≤ 2^(-ℓ_bias - 1) · (δ / 4)`. -/
theorem edgeNormFactor_ge
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    {δ : ℝ} (hδ_pos : 0 < δ) (hbias_nonneg : 0 ≤ ell_bias)
    (hr_ext : (2 : ℝ) ^ (-r_ext) ≤ δ)
    (hsigv : (B.j : ℝ) * (2 : ℝ) ^ (2 * ell_s - ell_sigv) ≤
      (2 : ℝ) ^ (-ell_bias - 1) * (δ / 4))
    {i : Fin T} {u : V} {a : A} {b : ℤˣ} (hpos : 0 < unifProb (B.edgeReach i u a b)) :
    (¬ B.high i u a → (1 / 2 : ℝ) * (1 - (9 / 4 : ℝ) * δ) ≤ B.edgeNormFactor i u a b) ∧
    (B.high i u a →
      (2 : ℝ) ^ (-((B.cb i.succ (B.step i u a b) : ℝ) - (B.cb i.castSucc u : ℝ)) - 1) *
        (1 - δ / 4) ≤ B.edgeNormFactor i u a b) := by
  classical
  have hcan := B.canTraverse_of_edgeReach_pos hpos
  have hu := B.reach_pos_of_edgeReach_pos hpos
  have hsplit :
      massOf (fun x => M a x = b) (condDistX (B.reach i.castSucc u)) -
        massOf (B.sigValAll i u) (condDistX (B.reach i.castSucc u)) ≤
        B.edgeNormFactor i u a b := by
    rw [edgeNormFactor, massOf_eq_sum, massOf_eq_sum, massOf_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hnn := condDistX_nonneg (B.reach i.castSucc u) x
    by_cases h1 : M a x = b <;> by_cases h2 : B.sigValAll i u x <;> simp [h1, h2]; linarith
  have htail := (B.sigValAll_tail i u a b hcan hu).trans hsigv
  constructor
  · intro hnh
    have hM := B.nonHigh_unbiased i u a b hcan hnh hu
    have hbias_le : (2 : ℝ) ^ (-ell_bias - 1) ≤ (1 / 2 : ℝ) := by
      have h1 : (2 : ℝ) ^ (-ell_bias - 1) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hhalf : (2 : ℝ) ^ (-1 : ℝ) = (1 / 2 : ℝ) := by norm_num
      exact h1.trans (le_of_eq hhalf)
    have htail' : massOf (B.sigValAll i u) (condDistX (B.reach i.castSucc u)) ≤ δ / 8 := by
      calc massOf (B.sigValAll i u) (condDistX (B.reach i.castSucc u))
          ≤ (2 : ℝ) ^ (-ell_bias - 1) * (δ / 4) := htail
        _ ≤ (1 / 2 : ℝ) * (δ / 4) := mul_le_mul_of_nonneg_right hbias_le (by linarith)
        _ = δ / 8 := by ring
    have hcoeff : (1 / 2 : ℝ) * (1 - (9 / 4 : ℝ) * δ) = (1 / 2 : ℝ) - δ - δ / 8 := by ring
    linarith
  · intro hh
    rcases B.high_counters i u a b hcan hh hu with ⟨_, _, hΔle, hM⟩
    set Δ : ℝ := (B.cb i.succ (B.step i u a b) : ℝ) - (B.cb i.castSucc u : ℝ)
    have hpow : (2 : ℝ) ^ (-ell_bias - 1) ≤ (2 : ℝ) ^ (-Δ - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have htail' : massOf (B.sigValAll i u) (condDistX (B.reach i.castSucc u)) ≤
        (2 : ℝ) ^ (-Δ - 1) * (δ / 4) :=
      htail.trans (mul_le_mul_of_nonneg_right hpow (by linarith))
    have hdiff : (2 : ℝ) ^ (-Δ - 1) * (1 - δ / 4) =
        (2 : ℝ) ^ (-Δ - 1) - (2 : ℝ) ^ (-Δ - 1) * (δ / 4) := by ring
    linarith

/-! ### Posterior `ℓ₂`-Norm Bounds (`significant-analysis.tex`, Lemma 10 & Corollary 3) -/

omit [Nonempty X] in
/-- **Lemma 10 (`significant-analysis.tex:182-207`, `lemma:Pe-bound`)**:
Every surviving edge `e` satisfies `‖ℙ_{x | e}‖₂ ≤ C_ce · 2^(ℓ_s + ℓ_bias) · |X|⁻¹`. -/
theorem lemma_Pe_bound
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    {δ C_ce : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4) (hbias_nonneg : 0 ≤ ell_bias)
    (hCce_nonHigh : (1 / 2 : ℝ) * (1 - (9 / 4 : ℝ) * δ) ≥ C_ce⁻¹)
    (hCce_high : (1 / 2 : ℝ) * (1 - δ / 4) ≥ C_ce⁻¹)
    (hCce_pos : 0 < C_ce)
    (hr_ext : (2 : ℝ) ^ (-r_ext) ≤ δ)
    (hsigv : (B.j : ℝ) * (2 : ℝ) ^ (2 * ell_s - ell_sigv) ≤
      (2 : ℝ) ^ (-ell_bias - 1) * (δ / 4))
    {i : Fin T} {u : V} {a : A} {b : ℤˣ} (hpos : 0 < unifProb (B.edgeReach i u a b)) :
    l2Norm (condDistX (B.edgeReach i u a b)) ≤
      C_ce * (2 : ℝ) ^ (ell_s + ell_bias) * (Fintype.card X : ℝ)⁻¹ := by
  have hcan := B.canTraverse_of_edgeReach_pos hpos
  have hu := B.reach_pos_of_edgeReach_pos hpos
  have hce_pos := B.edgeNormFactor_pos_of_edgeReach_pos hpos
  have hbounds := B.edgeNormFactor_ge hδ_pos hbias_nonneg hr_ext hsigv hpos
  have hce_inv : (B.edgeNormFactor i u a b)⁻¹ ≤ C_ce * (2 : ℝ) ^ ell_bias := by
    by_cases hh : B.high i u a
    · have h1 := hbounds.2 hh
      rcases B.high_counters i u a b hcan hh hu with ⟨_, _, hΔle, _⟩
      have hpow : (2 : ℝ) ^ (-ell_bias - 1) ≤
          (2 : ℝ) ^ (-((B.cb i.succ (B.step i u a b) : ℝ) - (B.cb i.castSucc u : ℝ)) - 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (C_ce * (2 : ℝ) ^ ell_bias)⁻¹ ≤ B.edgeNormFactor i u a b := by
        calc (C_ce * (2 : ℝ) ^ ell_bias)⁻¹
            = (2 : ℝ) ^ (-ell_bias) * C_ce⁻¹ := by
                rw [mul_inv, Real.rpow_neg (by norm_num), mul_comm]
          _ ≤ (2 : ℝ) ^ (-ell_bias) * ((1 / 2 : ℝ) * (1 - δ / 4)) :=
                mul_le_mul_of_nonneg_left hCce_high (Real.rpow_nonneg (by norm_num) _)
          _ = (2 : ℝ) ^ (-ell_bias - 1) * (1 - δ / 4) := by
                rw [Real.rpow_sub (by norm_num), Real.rpow_one]; ring
          _ ≤ (2 : ℝ) ^ (-((B.cb i.succ (B.step i u a b) : ℝ) - (B.cb i.castSucc u : ℝ)) - 1) *
                (1 - δ / 4) := mul_le_mul_of_nonneg_right hpow (by linarith)
          _ ≤ B.edgeNormFactor i u a b := h1
      have hC2_pos : 0 < C_ce * (2 : ℝ) ^ ell_bias :=
        mul_pos hCce_pos (Real.rpow_pos_of_pos (by norm_num) _)
      exact (inv_le_comm₀ hC2_pos hce_pos).mp h2
    · have h1 := hbounds.1 hh
      have h3 : (B.edgeNormFactor i u a b)⁻¹ ≤ C_ce :=
        (inv_le_comm₀ hCce_pos hce_pos).mp (hCce_nonHigh.trans h1)
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ell_bias :=
        Real.one_le_rpow (by norm_num) hbias_nonneg
      nlinarith
  have hpt : ∀ x : X, condDistX (B.edgeReach i u a b) x ≤
      (B.edgeNormFactor i u a b)⁻¹ * condDistX (B.reach i.castSucc u) x := by
    intro x
    by_cases hx : ¬ B.sigValAll i u x ∧ M a x = b
    · rw [(B.edge_evolution_condDistX hpos x).1 hx, mul_comm]
    · rw [(B.edge_evolution_condDistX hpos x).2 hx]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt hce_pos)) (condDistX_nonneg _ _)
  calc l2Norm (condDistX (B.edgeReach i u a b))
      ≤ l2Norm (fun x => (B.edgeNormFactor i u a b)⁻¹ * condDistX (B.reach i.castSucc u) x) :=
        l2Norm_mono (condDistX_nonneg _) hpt
    _ = (B.edgeNormFactor i u a b)⁻¹ * l2Norm (condDistX (B.reach i.castSucc u)) :=
        l2Norm_const_mul (inv_nonneg.mpr (le_of_lt hce_pos)) _
    _ ≤ (C_ce * (2 : ℝ) ^ ell_bias) * ((2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹) :=
        mul_le_mul hce_inv (B.not_sig_of_canTraverse i u a b hcan hu)
          (l2Norm_nonneg _) (by positivity)
    _ = C_ce * (2 : ℝ) ^ (ell_s + ell_bias) * (Fintype.card X : ℝ)⁻¹ := by
        rw [Real.rpow_add (by norm_num)]; ring

/-- **Corollary 3 (`significant-analysis.tex:209-215`, `coro:sig-state-ell2-bound`)**:
For any reachable vertex `s` at any layer `i`, `‖ℙ_{x | s}‖₂ ≤ C_ce · 2^(ℓ_s + ℓ_bias) · |X|⁻¹`.
-/
theorem coro_sig_state_ell2_bound
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    {δ C_ce : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4) (hbias_nonneg : 0 ≤ ell_bias)
    (hCce_nonHigh : (1 / 2 : ℝ) * (1 - (9 / 4 : ℝ) * δ) ≥ C_ce⁻¹)
    (hCce_high : (1 / 2 : ℝ) * (1 - δ / 4) ≥ C_ce⁻¹)
    (hCce_pos : 0 < C_ce)
    (hge1 : 1 ≤ C_ce * (2 : ℝ) ^ (ell_s + ell_bias))
    (hr_ext : (2 : ℝ) ^ (-r_ext) ≤ δ)
    (hsigv : (B.j : ℝ) * (2 : ℝ) ^ (2 * ell_s - ell_sigv) ≤
      (2 : ℝ) ^ (-ell_bias - 1) * (δ / 4))
    (i : Fin (T + 1)) (s : V) (hs : 0 < unifProb (B.reach i s)) :
    l2Norm (condDistX (B.reach i s)) ≤
      C_ce * (2 : ℝ) ^ (ell_s + ell_bias) * (Fintype.card X : ℝ)⁻¹ := by
  classical
  refine Fin.cases ?_ ?_ i hs
  · intro hs0
    have hs_eq : s = B.start := by
      rcases (unifProb_pos_iff _).mp hs0 with ⟨p, hp⟩
      exact (B.reach_zero s p).mp hp
    subst hs_eq
    have hcongr : condDistX (B.reach 0 B.start) = fun _ : X => (Fintype.card X : ℝ)⁻¹ := by
      rw [condDistX_congr (fun p => ⟨fun _ => trivial, fun _ => (B.reach_zero B.start p).mpr rfl⟩)]
      funext x
      exact condDistX_true x
    rw [hcongr, l2Norm_unif]
    have hXinv : (0 : ℝ) ≤ (Fintype.card X : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    nlinarith
  · intro i hs_pos
    set S := (Finset.univ : Finset (V × A × ℤˣ)).filter (fun e => B.step i e.1 e.2.1 e.2.2 = s)
    set Spos := S.filter (fun e => 0 < unifProb (B.edgeReach i e.1 e.2.1 e.2.2))
    have hsum_w : ∑ e ∈ Spos,
        (unifProb (B.edgeReach i e.1 e.2.1 e.2.2) / unifProb (B.reach i.succ s)) = 1 := by
      rw [← Finset.sum_div]
      have hSpos : ∑ e ∈ Spos, unifProb (B.edgeReach i e.1 e.2.1 e.2.2) =
          ∑ e ∈ S, unifProb (B.edgeReach i e.1 e.2.1 e.2.2) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs with h
        · rfl
        · exact (le_antisymm (not_lt.mp h) (unifProb_nonneg _)).symm
      rw [hSpos, ← B.reach_succ_prob_eq_sum i s, div_self (ne_of_gt hs_pos)]
    have hconv : condDistX (B.reach i.succ s) = fun x =>
        ∑ e ∈ Spos, (unifProb (B.edgeReach i e.1 e.2.1 e.2.2) / unifProb (B.reach i.succ s)) *
          condDistX (B.edgeReach i e.1 e.2.1 e.2.2) x := by
      funext x
      rw [B.condDistX_succ_eq_convex_combo i s hs_pos x]
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs with h
      · rfl
      · have h0 : unifProb (B.edgeReach i e.1 e.2.1 e.2.2) = 0 :=
          le_antisymm (not_lt.mp h) (unifProb_nonneg _)
        simp [h0]
    rw [hconv]
    refine l2Norm_convex_combo_le Spos _ _
      (fun e _ => div_nonneg (unifProb_nonneg _) (le_of_lt hs_pos)) hsum_w fun e he => ?_
    exact B.lemma_Pe_bound hδ_pos hδ_le hbias_nonneg hCce_nonHigh hCce_high hCce_pos hr_ext hsigv
      (Finset.mem_filter.mp he).2

/-! ### Progress Function `Z_i` and `Z'_i` (`significant-analysis.tex`, Section A.4) -/

/-- Layer-`i` progress function `Z_i` with target distribution `Ps`
(`significant-analysis.tex:221`). -/
noncomputable def progressZ
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    (k : ℝ) (Ps : X → ℝ) (i : Fin (T + 1)) : ℝ :=
  ∑ v : V,
    unifProb (B.reach i v) *
      (2 : ℝ) ^ (-k * ((B.ch i v : ℝ) + (B.cb i v : ℝ))) *
      (innerX (condDistX (B.reach i v)) Ps) ^ k

/-- Transition-layer progress function `Z'_{i+1}` (`significant-analysis.tex:248`). -/
noncomputable def progressZEdge
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    (k : ℝ) (Ps : X → ℝ) (i : Fin T) : ℝ :=
  ∑ e : V × A × ℤˣ,
    unifProb (B.edgeReach i e.1 e.2.1 e.2.2) *
      (2 : ℝ) ^ (-k * ((B.ch i.succ (B.step i e.1 e.2.1 e.2.2) : ℝ) +
        (B.cb i.succ (B.step i e.1 e.2.1 e.2.2) : ℝ))) *
      (innerX (condDistX (B.edgeReach i e.1 e.2.1 e.2.2)) Ps) ^ k

theorem progressZ_zero
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    {k : ℝ} {Ps : X → ℝ} (hPs_sum : ∑ x : X, Ps x = 1) :
    B.progressZ k Ps 0 = ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k := by
  classical
  unfold progressZ
  rw [Finset.sum_eq_single B.start]
  · have hprob : unifProb (B.reach 0 B.start) = 1 := by
      rw [← unifProb_true (Ω := X × (Fin T → A))]
      exact unifProb_congr fun p => by simp [B.reach_zero]
    have hdist : condDistX (B.reach 0 B.start) = fun _ : X => (Fintype.card X : ℝ)⁻¹ := by
      rw [condDistX_congr (fun p => ⟨fun _ => trivial, fun _ => (B.reach_zero B.start p).mpr rfl⟩)]
      funext x; exact condDistX_true x
    rw [hprob, B.ch_zero, B.cb_zero, hdist, innerX_unif_left hPs_sum]
    simp
  · intro v _ hne
    have h0 : unifProb (B.reach 0 v) = 0 := by
      rw [unifProb_eq_zero_iff]; intro p hp; exact hne ((B.reach_zero v p).mp hp)
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Nonempty A] [Nonempty X] in
/-- Each vertex's term is bounded above by the total layer progress `Z_i`. -/
theorem progressZ_ge_single
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    {k : ℝ} {Ps : X → ℝ} (hPs_nn : ∀ x, 0 ≤ Ps x) (i : Fin (T + 1)) (s : V) :
    unifProb (B.reach i s) *
        (2 : ℝ) ^ (-k * ((B.ch i s : ℝ) + (B.cb i s : ℝ))) *
        (innerX (condDistX (B.reach i s)) Ps) ^ k ≤
      B.progressZ k Ps i :=
  Finset.single_le_sum (f := fun v : V =>
    unifProb (B.reach i v) *
      (2 : ℝ) ^ (-k * ((B.ch i v : ℝ) + (B.cb i v : ℝ))) *
      (innerX (condDistX (B.reach i v)) Ps) ^ k)
    (fun v _ => mul_nonneg (mul_nonneg (unifProb_nonneg _) (Real.rpow_nonneg (by norm_num) _))
      (Real.rpow_nonneg (innerX_nonneg (condDistX_nonneg _) hPs_nn) _))
    (Finset.mem_univ s)

omit [Nonempty A] [Nonempty X] in
/-- Convexity step `Z_{i+1} ≤ Z'_{i+1}` (`significant-analysis.tex:251`). -/
theorem progressZ_succ_le_edge
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    {k : ℝ} (hk : 1 ≤ k) {Ps : X → ℝ} (hPs : ∀ x, 0 ≤ Ps x) (i : Fin T) :
    B.progressZ k Ps i.succ ≤ B.progressZEdge k Ps i := by
  classical
  unfold progressZ progressZEdge
  have hpart : (∑ e : V × A × ℤˣ,
      unifProb (B.edgeReach i e.1 e.2.1 e.2.2) *
        (2 : ℝ) ^ (-k * ((B.ch i.succ (B.step i e.1 e.2.1 e.2.2) : ℝ) +
          (B.cb i.succ (B.step i e.1 e.2.1 e.2.2) : ℝ))) *
        (innerX (condDistX (B.edgeReach i e.1 e.2.1 e.2.2)) Ps) ^ k) =
      ∑ v : V,
        ∑ e ∈ (Finset.univ : Finset (V × A × ℤˣ)).filter (fun e => B.step i e.1 e.2.1 e.2.2 = v),
          unifProb (B.edgeReach i e.1 e.2.1 e.2.2) *
            (2 : ℝ) ^ (-k * ((B.ch i.succ v : ℝ) + (B.cb i.succ v : ℝ))) *
            (innerX (condDistX (B.edgeReach i e.1 e.2.1 e.2.2)) Ps) ^ k := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : V × A × ℤˣ => B.step i e.1 e.2.1 e.2.2)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e he => ?_
    rw [(Finset.mem_filter.mp he).2]
  rw [hpart]
  refine Finset.sum_le_sum fun v _ => ?_
  set S := (Finset.univ : Finset (V × A × ℤˣ)).filter (fun e => B.step i e.1 e.2.1 e.2.2 = v)
  by_cases hv : 0 < unifProb (B.reach i.succ v)
  · set w : V × A × ℤˣ → ℝ := fun e =>
      unifProb (B.edgeReach i e.1 e.2.1 e.2.2) / unifProb (B.reach i.succ v)
    have hw_nn : ∀ e ∈ S, 0 ≤ w e := fun e _ => div_nonneg (unifProb_nonneg _) (le_of_lt hv)
    have hw_sum : ∑ e ∈ S, w e = 1 := by
      rw [← Finset.sum_div, ← B.reach_succ_prob_eq_sum i v, div_self (ne_of_gt hv)]
    have hinner : innerX (condDistX (B.reach i.succ v)) Ps =
        ∑ e ∈ S, w e * innerX (condDistX (B.edgeReach i e.1 e.2.1 e.2.2)) Ps := by
      have hconv : condDistX (B.reach i.succ v) =
          fun x => ∑ e ∈ S, w e * condDistX (B.edgeReach i e.1 e.2.1 e.2.2) x :=
        funext (B.condDistX_succ_eq_convex_combo i v hv)
      rw [hconv, innerX_sum_left]
      exact Finset.sum_congr rfl fun e _ => innerX_const_mul_left _ _ _
    have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow S w
      (fun e => innerX (condDistX (B.edgeReach i e.1 e.2.1 e.2.2)) Ps)
      hw_nn hw_sum (fun e _ => innerX_nonneg (condDistX_nonneg _) hPs) hk
    rw [← hinner] at hjensen
    set C : ℝ := unifProb (B.reach i.succ v) *
      (2 : ℝ) ^ (-k * ((B.ch i.succ v : ℝ) + (B.cb i.succ v : ℝ)))
    have hCnn : 0 ≤ C := mul_nonneg (le_of_lt hv) (Real.rpow_nonneg (by norm_num) _)
    calc C * (innerX (condDistX (B.reach i.succ v)) Ps) ^ k
        ≤ C * ∑ e ∈ S, w e * (innerX (condDistX (B.edgeReach i e.1 e.2.1 e.2.2)) Ps) ^ k :=
          mul_le_mul_of_nonneg_left hjensen hCnn
      _ = ∑ e ∈ S, unifProb (B.edgeReach i e.1 e.2.1 e.2.2) *
            (2 : ℝ) ^ (-k * ((B.ch i.succ v : ℝ) + (B.cb i.succ v : ℝ))) *
            (innerX (condDistX (B.edgeReach i e.1 e.2.1 e.2.2)) Ps) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [C, w]
          field_simp [ne_of_gt hv]
  · have hv0 : unifProb (B.reach i.succ v) = 0 := le_antisymm (not_lt.mp hv) (unifProb_nonneg _)
    rw [hv0, zero_mul, zero_mul]
    exact Finset.sum_nonneg fun e _ =>
      mul_nonneg (mul_nonneg (unifProb_nonneg _) (Real.rpow_nonneg (by norm_num) _))
        (Real.rpow_nonneg (innerX_nonneg (condDistX_nonneg _) hPs) _)

private noncomputable def edgeProgressTerm
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    (k : ℝ) (Ps : X → ℝ) (i : Fin T) (u : V) (a : A) (b : ℤˣ) : ℝ :=
  (unifProb (B.edgeReach i u a b) / unifProb (B.reach i.castSucc u)) *
    (2 : ℝ) ^ (-k * (((B.ch i.succ (B.step i u a b) : ℝ) +
      (B.cb i.succ (B.step i u a b) : ℝ)) -
      ((B.ch i.castSucc u : ℝ) + (B.cb i.castSucc u : ℝ)))) *
    (innerX (condDistX (B.edgeReach i u a b)) Ps) ^ k

omit [Nonempty A] [Nonempty X] in
private theorem sum_edgeNormFactor_le_one
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    (i : Fin T) (u : V) (hu : 0 < unifProb (B.reach i.castSucc u)) (a : A) :
    ∑ b : ℤˣ, B.edgeNormFactor i u a b ≤ 1 := by
  classical
  simp only [edgeNormFactor, massOf_eq_sum]
  rw [Finset.sum_comm]
  calc (∑ x : X, ∑ b : ℤˣ,
          if ¬ B.sigValAll i u x ∧ M a x = b then condDistX (B.reach i.castSucc u) x else 0)
      ≤ ∑ x : X, condDistX (B.reach i.castSucc u) x := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Finset.sum_eq_single (M a x)]
        · by_cases h : B.sigValAll i u x
          · simp only [h, not_true_eq_false, false_and, ↓reduceIte]; exact condDistX_nonneg _ _
          · simp [h]
        · intro b _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = 1 := sum_condDistX hu

omit [Nonempty X] in
private theorem edge_innerX_eq_masked
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    (Ps : X → ℝ) (i : Fin T) (u : V) (a : A) (b : ℤˣ)
    (hpos : 0 < unifProb (B.edgeReach i u a b)) :
    innerX (condDistX (B.edgeReach i u a b)) Ps =
      (B.edgeNormFactor i u a b)⁻¹ *
        unifExpect (fun x =>
          if M a x = b then
            (by classical exact
              if B.sigValAll i u x then 0 else condDistX (B.reach i.castSucc u) x) * Ps x
          else 0) := by
  classical
  rw [innerX_eq_unifExpect, ← unifExpect_const_mul]
  congr 1
  funext x
  by_cases hx : ¬ B.sigValAll i u x ∧ M a x = b
  · rw [(B.edge_evolution_condDistX hpos x).1 hx]
    simp only [hx.1, hx.2, ↓reduceIte]; ring
  · rw [(B.edge_evolution_condDistX hpos x).2 hx, zero_mul]
    by_cases h1 : B.sigValAll i u x <;> by_cases h2 : M a x = b
    · simp [h1, h2]
    · simp [h2]
    · exact absurd ⟨h1, h2⟩ hx
    · simp [h2]

omit [Nonempty X] in
/-- High-probability edge contribution in Claim 8 (`significant-analysis.tex:296-319`). -/
private theorem claim_v1_to_e_high
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    {δ : ℝ} (hk : 1 ≤ k_ext / 2)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4) (hbias_nonneg : 0 ≤ ell_bias)
    (hr_ext : (2 : ℝ) ^ (-r_ext) ≤ δ)
    (hsigv : (B.j : ℝ) * (2 : ℝ) ^ (2 * ell_s - ell_sigv) ≤
      (2 : ℝ) ^ (-ell_bias - 1) * (δ / 4))
    {Ps : X → ℝ} (hPs_nn : ∀ x, 0 ≤ Ps x)
    (i : Fin T) (u : V) (hu : 0 < unifProb (B.reach i.castSucc u)) :
    let k := k_ext / 2
    (by classical exact ∑ a ∈ Finset.univ.filter (B.high i u), ∑ b : ℤˣ,
      B.edgeProgressTerm k Ps i u a b) ≤
      (2 : ℝ) ^ (-k) * (1 + δ) ^ k * (innerX (condDistX (B.reach i.castSucc u)) Ps) ^ k := by
  classical
  dsimp only
  set k : ℝ := k_ext / 2
  set Pu : X → ℝ := condDistX (B.reach i.castSucc u)
  have hPuPs_nn : 0 ≤ innerX Pu Ps := innerX_nonneg (condDistX_nonneg _) hPs_nn
  have h1d_nn : 0 ≤ 1 + δ := by linarith
  have hk_nn : 0 ≤ k := by linarith
  have hper_a : ∀ a ∈ Finset.univ.filter (B.high i u),
      ∑ b : ℤˣ, B.edgeProgressTerm k Ps i u a b ≤
        (Fintype.card A : ℝ)⁻¹ * (1 + δ) ^ k * (innerX Pu Ps) ^ k := by
    intro a ha
    have hha : B.high i u a := (Finset.mem_filter.mp ha).2
    have hper_b : ∀ b : ℤˣ, B.edgeProgressTerm k Ps i u a b ≤
        (Fintype.card A : ℝ)⁻¹ * B.edgeNormFactor i u a b *
          ((1 + δ) ^ k * (innerX Pu Ps) ^ k) := by
      intro b
      by_cases hpos : 0 < unifProb (B.edgeReach i u a b)
      · have hcan := B.canTraverse_of_edgeReach_pos hpos
        have hce_pos := B.edgeNormFactor_pos_of_edgeReach_pos hpos
        have hce_ge := (B.edgeNormFactor_ge hδ_pos hbias_nonneg hr_ext hsigv hpos).2 hha
        rcases B.high_counters i u a b hcan hha hu with ⟨hch, _, _, _⟩
        set Δ : ℝ := (B.cb i.succ (B.step i u a b) : ℝ) - (B.cb i.castSucc u : ℝ)
        have hdiff : ((B.ch i.succ (B.step i u a b) : ℝ) +
            (B.cb i.succ (B.step i u a b) : ℝ)) -
            ((B.ch i.castSucc u : ℝ) + (B.cb i.castSucc u : ℝ)) = Δ + 1 := by
          rw [hch]; push_cast; simp only [Δ]; ring
        have hprob_ratio : unifProb (B.edgeReach i u a b) / unifProb (B.reach i.castSucc u) =
            (Fintype.card A : ℝ)⁻¹ * B.edgeNormFactor i u a b := by
          rw [B.unifProb_edgeReach_eq i u a b hcan]; field_simp [ne_of_gt hu]
        have hinner_le : innerX (condDistX (B.edgeReach i u a b)) Ps ≤
            (B.edgeNormFactor i u a b)⁻¹ * innerX Pu Ps := by
          rw [B.edge_innerX_eq_masked Ps i u a b hpos]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hce_pos))
          rw [innerX_eq_unifExpect]
          refine unifExpect_mono fun x => ?_
          by_cases h1 : M a x = b <;> by_cases h2 : B.sigValAll i u x
          · simp only [h1, h2, ↓reduceIte, zero_mul]
            exact mul_nonneg (condDistX_nonneg _ _) (hPs_nn x)
          · simp [h1, h2, Pu]
          · simp only [h1, ↓reduceIte]
            exact mul_nonneg (condDistX_nonneg _ _) (hPs_nn x)
          · simp only [h1, ↓reduceIte]
            exact mul_nonneg (condDistX_nonneg _ _) (hPs_nn x)
        have hratio_ce : (2 : ℝ) ^ (-Δ - 1) * (B.edgeNormFactor i u a b)⁻¹ ≤ 1 + δ := by
          have h1d : (1 : ℝ) ≤ (1 - δ / 4) * (1 + δ) := by nlinarith
          have h2 : (2 : ℝ) ^ (-Δ - 1) ≤ B.edgeNormFactor i u a b * (1 + δ) := by
            calc (2 : ℝ) ^ (-Δ - 1)
                ≤ (2 : ℝ) ^ (-Δ - 1) * ((1 - δ / 4) * (1 + δ)) :=
                  le_mul_of_one_le_right (Real.rpow_nonneg (by norm_num) _) h1d
              _ = ((2 : ℝ) ^ (-Δ - 1) * (1 - δ / 4)) * (1 + δ) := by ring
              _ ≤ B.edgeNormFactor i u a b * (1 + δ) := mul_le_mul_of_nonneg_right hce_ge h1d_nn
          exact (mul_inv_le_iff₀ hce_pos).mpr (by linarith)
        have hpow_le : (2 : ℝ) ^ (-k * (Δ + 1)) *
            (innerX (condDistX (B.edgeReach i u a b)) Ps) ^ k ≤
            (1 + δ) ^ k * (innerX Pu Ps) ^ k := by
          have h1 : (2 : ℝ) ^ (-k * (Δ + 1)) = ((2 : ℝ) ^ (-Δ - 1)) ^ k := by
            rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
          rw [h1, ← Real.mul_rpow (Real.rpow_nonneg (by norm_num) _)
            (innerX_nonneg (condDistX_nonneg _) hPs_nn), ← Real.mul_rpow h1d_nn hPuPs_nn]
          refine Real.rpow_le_rpow
            (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
              (innerX_nonneg (condDistX_nonneg _) hPs_nn)) ?_ hk_nn
          calc (2 : ℝ) ^ (-Δ - 1) * innerX (condDistX (B.edgeReach i u a b)) Ps
              ≤ (2 : ℝ) ^ (-Δ - 1) * ((B.edgeNormFactor i u a b)⁻¹ * innerX Pu Ps) :=
                mul_le_mul_of_nonneg_left hinner_le (Real.rpow_nonneg (by norm_num) _)
            _ = ((2 : ℝ) ^ (-Δ - 1) * (B.edgeNormFactor i u a b)⁻¹) * innerX Pu Ps := by ring
            _ ≤ (1 + δ) * innerX Pu Ps := mul_le_mul_of_nonneg_right hratio_ce hPuPs_nn
        unfold edgeProgressTerm
        rw [hprob_ratio, hdiff, mul_assoc]
        exact mul_le_mul_of_nonneg_left hpow_le
          (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (le_of_lt hce_pos))
      · have h0 : unifProb (B.edgeReach i u a b) = 0 :=
          le_antisymm (not_lt.mp hpos) (unifProb_nonneg _)
        have hce_nn : 0 ≤ B.edgeNormFactor i u a b := massOf_nonneg _ (condDistX_nonneg _)
        unfold edgeProgressTerm
        rw [h0, zero_div, zero_mul, zero_mul]
        exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hce_nn)
          (mul_nonneg (Real.rpow_nonneg h1d_nn _) (Real.rpow_nonneg hPuPs_nn _))
    calc ∑ b : ℤˣ, B.edgeProgressTerm k Ps i u a b
        ≤ ∑ b : ℤˣ, (Fintype.card A : ℝ)⁻¹ * B.edgeNormFactor i u a b *
            ((1 + δ) ^ k * (innerX Pu Ps) ^ k) := Finset.sum_le_sum fun b _ => hper_b b
      _ = (Fintype.card A : ℝ)⁻¹ * (∑ b : ℤˣ, B.edgeNormFactor i u a b) *
            ((1 + δ) ^ k * (innerX Pu Ps) ^ k) := by rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (Fintype.card A : ℝ)⁻¹ * 1 * ((1 + δ) ^ k * (innerX Pu Ps) ^ k) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (B.sum_edgeNormFactor_le_one i u hu a)
              (inv_nonneg.mpr (Nat.cast_nonneg _)))
            (mul_nonneg (Real.rpow_nonneg h1d_nn _) (Real.rpow_nonneg hPuPs_nn _))
      _ = (Fintype.card A : ℝ)⁻¹ * (1 + δ) ^ k * (innerX Pu Ps) ^ k := by ring
  calc (∑ a ∈ Finset.univ.filter (B.high i u), ∑ b : ℤˣ, B.edgeProgressTerm k Ps i u a b)
      ≤ ∑ _a ∈ Finset.univ.filter (B.high i u),
          (Fintype.card A : ℝ)⁻¹ * (1 + δ) ^ k * (innerX Pu Ps) ^ k := Finset.sum_le_sum hper_a
    _ = unifProb (B.high i u) * (1 + δ) ^ k * (innerX Pu Ps) ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul, unifProb_eq_card_div, div_eq_mul_inv]; ring
    _ ≤ (2 : ℝ) ^ (-k) * (1 + δ) ^ k * (innerX Pu Ps) ^ k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (B.high_card i u) (Real.rpow_nonneg h1d_nn _))
          (Real.rpow_nonneg hPuPs_nn _)

/-- Non-high edge contribution in Claim 8 (`significant-analysis.tex:320-392`). -/
private theorem claim_v1_to_e_other
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    {ell_ext δ C_inv C_ce : ℝ}
    (hM_ext : IsL2Extractor M k_ext ell_ext r_ext)
    (hk : 1 ≤ k_ext / 2)
    (hδ_pos : 0 < δ) (hbias_nonneg : 0 ≤ ell_bias)
    (hCinv : 1 ≤ (1 - (9 / 4 : ℝ) * δ) * (1 + C_inv * δ)) (hCinv_nn : 0 ≤ C_inv)
    (hCce_nonHigh : (1 / 2 : ℝ) * (1 - (9 / 4 : ℝ) * δ) ≥ C_ce⁻¹)
    (hCce_pos : 0 < C_ce)
    (hr_ext : (2 : ℝ) ^ (-r_ext) ≤ δ)
    (hsigv : (B.j : ℝ) * (2 : ℝ) ^ (2 * ell_s - ell_sigv) ≤
      (2 : ℝ) ^ (-ell_bias - 1) * (δ / 4))
    (hell_ext : C_ce ^ 2 * (2 : ℝ) ^ (ell_s + ell_sigv + ell_bias) ≤ (2 : ℝ) ^ ell_ext)
    {Ps : X → ℝ} (hPs_nn : ∀ x, 0 ≤ Ps x)
    (hPs_l2 : l2Norm Ps ≤ C_ce * (2 : ℝ) ^ (ell_s + ell_bias) * (Fintype.card X : ℝ)⁻¹)
    (i : Fin T) (u : V) (hu : 0 < unifProb (B.reach i.castSucc u)) :
    let k := k_ext / 2
    (by classical exact ∑ a ∈ Finset.univ.filter (fun a => ¬ B.high i u a), ∑ b : ℤˣ,
      B.edgeProgressTerm k Ps i u a b) ≤
      ((1 + C_inv * δ) * (1 + δ + (2 : ℝ) ^ (-k))) ^ k *
        (innerX (condDistX (B.reach i.castSucc u)) Ps) ^ k +
        ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k := by
  classical
  dsimp only
  set k : ℝ := k_ext / 2
  set Pu : X → ℝ := condDistX (B.reach i.castSucc u)
  set P : X → ℝ := fun x => if B.sigValAll i u x then 0 else Pu x
  set f : X → ℝ := fun x => P x * Ps x
  have hP_nn : ∀ x, 0 ≤ P x := fun x => by
    dsimp only [P]; by_cases h : B.sigValAll i u x
    · simp [h]
    · simp only [h, ↓reduceIte]; exact condDistX_nonneg _ _
  have hf_nn : ∀ x, 0 ≤ f x := fun x => mul_nonneg (hP_nn x) (hPs_nn x)
  have hPuPs_nn : 0 ≤ innerX Pu Ps := innerX_nonneg (condDistX_nonneg _) hPs_nn
  have hC1_nn : 0 ≤ 1 + C_inv * δ := by nlinarith
  have hk_nn : 0 ≤ k := by linarith
  have hf_l1_le_inner : l1Norm f ≤ innerX Pu Ps := by
    rw [l1Norm_of_nonneg hf_nn, innerX_eq_unifExpect]
    refine unifExpect_mono fun x => ?_
    dsimp only [f, P]
    by_cases h : B.sigValAll i u x
    · simp only [h, ↓reduceIte, zero_mul]
      exact mul_nonneg (condDistX_nonneg _ _) (hPs_nn x)
    · simp [h]
  by_cases htriv : ∀ a b, ¬ B.high i u a → unifProb (B.edgeReach i u a b) = 0
  · have hzero : (∑ a ∈ Finset.univ.filter (fun a => ¬ B.high i u a),
        ∑ b : ℤˣ, B.edgeProgressTerm k Ps i u a b) = 0 := by
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => ?_
      unfold edgeProgressTerm
      rw [htriv a b (Finset.mem_filter.mp ha).2, zero_div, zero_mul, zero_mul]
    rw [hzero]
    exact add_nonneg
      (mul_nonneg (Real.rpow_nonneg (mul_nonneg hC1_nn (by positivity)) _)
        (Real.rpow_nonneg hPuPs_nn _))
      (Real.rpow_nonneg (sq_nonneg _) _)
  · push Not at htriv
    rcases htriv with ⟨a₀, b₀, _, hne₀⟩
    have hpos₀ : 0 < unifProb (B.edgeReach i u a₀ b₀) :=
      lt_of_le_of_ne (unifProb_nonneg _) (Ne.symm hne₀)
    have hcan₀ := B.canTraverse_of_edgeReach_pos hpos₀
    by_cases hsmall : l1Norm f ≤ C_ce⁻¹ * (Fintype.card X : ℝ)⁻¹ ^ 2
    · have hbound_e : ∀ a b, ¬ B.high i u a →
          B.edgeProgressTerm k Ps i u a b ≤
            (unifProb (B.edgeReach i u a b) / unifProb (B.reach i.castSucc u)) *
              ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k := by
        intro a b hnh
        by_cases hpos : 0 < unifProb (B.edgeReach i u a b)
        · have hcan := B.canTraverse_of_edgeReach_pos hpos
          have hce_pos := B.edgeNormFactor_pos_of_edgeReach_pos hpos
          have hce_ge := (B.edgeNormFactor_ge hδ_pos hbias_nonneg hr_ext hsigv hpos).1 hnh
          have hce_inv : (B.edgeNormFactor i u a b)⁻¹ ≤ C_ce :=
            (inv_le_comm₀ hCce_pos hce_pos).mp (hCce_nonHigh.trans hce_ge)
          rcases B.nonHigh_counters i u a b hcan hnh with ⟨hch, hcb⟩
          have hinner_le : innerX (condDistX (B.edgeReach i u a b)) Ps ≤
              (Fintype.card X : ℝ)⁻¹ ^ 2 := by
            rw [B.edge_innerX_eq_masked Ps i u a b hpos]
            have hexp_le : unifExpect (fun x => if M a x = b then f x else 0) ≤ l1Norm f := by
              rw [l1Norm_of_nonneg hf_nn]
              exact unifExpect_mono fun x => by by_cases h : M a x = b <;> simp [h, hf_nn x]
            calc (B.edgeNormFactor i u a b)⁻¹ *
                  unifExpect (fun x => if M a x = b then f x else 0)
                ≤ C_ce * (C_ce⁻¹ * (Fintype.card X : ℝ)⁻¹ ^ 2) :=
                  mul_le_mul hce_inv (hexp_le.trans hsmall)
                    (unifExpect_nonneg fun x => by by_cases h : M a x = b <;> simp [h, hf_nn x])
                    (le_of_lt hCce_pos)
              _ = (Fintype.card X : ℝ)⁻¹ ^ 2 := by field_simp [ne_of_gt hCce_pos]
          unfold edgeProgressTerm
          rw [hch, hcb, sub_self, mul_zero, Real.rpow_zero, mul_one]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (innerX_nonneg (condDistX_nonneg _) hPs_nn) hinner_le hk_nn)
            (div_nonneg (le_of_lt hpos) (le_of_lt hu))
        · have h0 : unifProb (B.edgeReach i u a b) = 0 :=
            le_antisymm (not_lt.mp hpos) (unifProb_nonneg _)
          unfold edgeProgressTerm
          simp only [h0, zero_div, zero_mul, le_refl]
      have hprob_sum :
          (∑ a ∈ Finset.univ.filter (fun a => ¬ B.high i u a),
            ∑ b : ℤˣ, unifProb (B.edgeReach i u a b) / unifProb (B.reach i.castSucc u)) ≤ 1 := by
        simp_rw [← Finset.sum_div]
        rw [div_le_one hu]
        calc (∑ a ∈ Finset.univ.filter (fun a => ¬ B.high i u a),
                ∑ b : ℤˣ, unifProb (B.edgeReach i u a b))
            ≤ ∑ a : A, ∑ b : ℤˣ, unifProb (B.edgeReach i u a b) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ =>
                Finset.sum_nonneg fun _ _ => unifProb_nonneg _
          _ = ∑ ab : A × ℤˣ, unifProb (B.edgeReach i u ab.1 ab.2) :=
              (Fintype.sum_prod_type (fun ab : A × ℤˣ => unifProb (B.edgeReach i u ab.1 ab.2))).symm
          _ = unifProb (fun p => ∃ ab ∈ (Finset.univ : Finset (A × ℤˣ)),
                B.edgeReach i u ab.1 ab.2 p) := by
              symm
              refine unifProb_sum_disjoint Finset.univ _ fun ab₁ _ ab₂ _ hne p => ?_
              exact B.edgeReach_disjoint i (u, ab₁) (u, ab₂) (fun h => hne (by simpa using h)) p
          _ ≤ unifProb (B.reach i.castSucc u) :=
              unifProb_mono fun p ⟨ab, _, he⟩ => ((B.edgeReach_iff i u ab.1 ab.2 p).mp he).1
      have hsum_le :
          (∑ a ∈ Finset.univ.filter (fun a => ¬ B.high i u a),
            ∑ b : ℤˣ, B.edgeProgressTerm k Ps i u a b) ≤ ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k := by
        calc (∑ a ∈ Finset.univ.filter (fun a => ¬ B.high i u a),
                ∑ b : ℤˣ, B.edgeProgressTerm k Ps i u a b)
            ≤ ∑ a ∈ Finset.univ.filter (fun a => ¬ B.high i u a), ∑ b : ℤˣ,
                (unifProb (B.edgeReach i u a b) / unifProb (B.reach i.castSucc u)) *
                  ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k :=
              Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b _ =>
                hbound_e a b (Finset.mem_filter.mp ha).2
          _ = (∑ a ∈ Finset.univ.filter (fun a => ¬ B.high i u a),
                ∑ b : ℤˣ, unifProb (B.edgeReach i u a b) / unifProb (B.reach i.castSucc u)) *
                ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k := by simp_rw [← Finset.sum_mul]
          _ ≤ 1 * ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k :=
              mul_le_mul_of_nonneg_right hprob_sum (Real.rpow_nonneg (sq_nonneg _) _)
          _ = ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k := one_mul _
      have hterm1_nn : 0 ≤ ((1 + C_inv * δ) * (1 + δ + (2 : ℝ) ^ (-k))) ^ k * (innerX Pu Ps) ^ k :=
        mul_nonneg (Real.rpow_nonneg (mul_nonneg hC1_nn (by positivity)) _)
          (Real.rpow_nonneg hPuPs_nn _)
      linarith
    · push Not at hsmall
      have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hf_l1_pos : 0 < l1Norm f :=
        lt_trans (mul_pos (inv_pos.mpr hCce_pos) (sq_pos_of_pos (inv_pos.mpr hXpos))) hsmall
      have hP_linf : linfNorm P ≤ (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ := by
        rw [linfNorm_le_iff]
        intro x
        rw [abs_of_nonneg (hP_nn x)]
        dsimp only [P]
        by_cases h : B.sigValAll i u x
        · simp only [h, ↓reduceIte]; positivity
        · simp only [h, ↓reduceIte]; exact B.not_sigValAll_le i u a₀ b₀ hcan₀ x h
      have hf_l2 : l2Norm f ≤ (2 : ℝ) ^ ell_ext * l1Norm f := by
        have hf1 : l2Norm f ≤ l2Norm Ps * linfNorm P := by
          have heq : f = fun x => Ps x * P x := funext fun x => mul_comm (P x) (Ps x)
          rw [heq]; exact l2Norm_mul_le_l2Norm_mul_linfNorm Ps P
        calc l2Norm f
            ≤ l2Norm Ps * linfNorm P := hf1
          _ ≤ (C_ce * (2 : ℝ) ^ (ell_s + ell_bias) * (Fintype.card X : ℝ)⁻¹) *
                ((2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹) :=
              mul_le_mul hPs_l2 hP_linf (linfNorm_nonneg P) (by positivity)
          _ = (C_ce ^ 2 * (2 : ℝ) ^ (ell_s + ell_sigv + ell_bias)) *
                (C_ce⁻¹ * (Fintype.card X : ℝ)⁻¹ ^ 2) := by
              have hpow : (2 : ℝ) ^ (ell_s + ell_sigv + ell_bias) =
                  (2 : ℝ) ^ (ell_s + ell_bias) * (2 : ℝ) ^ ell_sigv := by
                rw [← Real.rpow_add (by norm_num)]; congr 1; ring
              rw [hpow]; field_simp [ne_of_gt hCce_pos]
          _ ≤ (2 : ℝ) ^ ell_ext * l1Norm f :=
              mul_le_mul hell_ext (le_of_lt hsmall) (by positivity) (by positivity)
      have hext := hM_ext.apply f hf_nn hf_l1_pos hf_l2
      set t : A → ℝ := fun a => |innerX (fun x => signReal (M a x)) f| / l1Norm f
      have ht_nn : ∀ a, 0 ≤ t a := fun a => div_nonneg (abs_nonneg _) (le_of_lt hf_l1_pos)
      have ht_le_one : ∀ a, t a ≤ 1 := by
        intro a
        rw [div_le_one hf_l1_pos, l1Norm_of_nonneg hf_nn, innerX_eq_unifExpect,
          unifExpect_eq_div, unifExpect_eq_div]
        have h1 : |∑ x : X, signReal (M a x) * f x| ≤ ∑ x : X, f x := by
          calc |∑ x : X, signReal (M a x) * f x|
              ≤ ∑ x : X, |signReal (M a x) * f x| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ x : X, f x := Finset.sum_congr rfl fun x _ => by
                  rw [abs_mul, abs_signReal, one_mul, abs_of_nonneg (hf_nn x)]
        rw [abs_div, abs_of_pos hXpos]
        exact div_le_div_of_nonneg_right h1 (le_of_lt hXpos)
      have hindicator : ∀ a b,
          unifExpect (fun x => if M a x = b then f x else 0) ≤
            (1 / 2 : ℝ) * l1Norm f * (1 + t a) := by
        intro a b
        have hpt : ∀ x : X, (if M a x = b then f x else 0) =
            (1 / 2 : ℝ) * (f x + signReal b * (signReal (M a x) * f x)) := by
          intro x
          rcases Int.units_eq_one_or (M a x) with hM | hM <;>
          rcases Int.units_eq_one_or b with hb | hb <;>
          simp [hM, hb] <;> ring
        have hsum_eq : unifExpect (fun x => if M a x = b then f x else 0) =
            (1 / 2 : ℝ) * (l1Norm f + signReal b * innerX (fun x => signReal (M a x)) f) := by
          simp_rw [hpt, unifExpect_const_mul, unifExpect_add, unifExpect_const_mul]
          rw [l1Norm_of_nonneg hf_nn, innerX_eq_unifExpect]
        rw [hsum_eq]
        have hmul : signReal b * innerX (fun x => signReal (M a x)) f ≤
            |innerX (fun x => signReal (M a x)) f| := by
          calc signReal b * innerX (fun x => signReal (M a x)) f
              ≤ |signReal b * innerX (fun x => signReal (M a x)) f| := le_abs_self _
            _ = |innerX (fun x => signReal (M a x)) f| := by rw [abs_mul, abs_signReal, one_mul]
        have hmul' : |innerX (fun x => signReal (M a x)) f| = l1Norm f * t a := by
          simp only [t]; field_simp [ne_of_gt hf_l1_pos]
        linarith
      have hper_a : ∀ a ∈ Finset.univ.filter (fun a => ¬ B.high i u a),
          ∑ b : ℤˣ, B.edgeProgressTerm k Ps i u a b ≤
            (Fintype.card A : ℝ)⁻¹ * ((1 + C_inv * δ) * (1 + t a)) ^ k * (innerX Pu Ps) ^ k := by
        intro a ha
        have hnh : ¬ B.high i u a := (Finset.mem_filter.mp ha).2
        have h1ta_nn : 0 ≤ 1 + t a := add_nonneg zero_le_one (ht_nn a)
        have hbase_nn : 0 ≤ (1 + C_inv * δ) * (1 + t a) := mul_nonneg hC1_nn h1ta_nn
        have hper_b : ∀ b : ℤˣ, B.edgeProgressTerm k Ps i u a b ≤
            (Fintype.card A : ℝ)⁻¹ * B.edgeNormFactor i u a b *
              (((1 + C_inv * δ) * (1 + t a)) ^ k * (innerX Pu Ps) ^ k) := by
          intro b
          by_cases hpos : 0 < unifProb (B.edgeReach i u a b)
          · have hcan := B.canTraverse_of_edgeReach_pos hpos
            have hce_pos := B.edgeNormFactor_pos_of_edgeReach_pos hpos
            have hce_ge := (B.edgeNormFactor_ge hδ_pos hbias_nonneg hr_ext hsigv hpos).1 hnh
            rcases B.nonHigh_counters i u a b hcan hnh with ⟨hch, hcb⟩
            have hprob_ratio : unifProb (B.edgeReach i u a b) / unifProb (B.reach i.castSucc u) =
                (Fintype.card A : ℝ)⁻¹ * B.edgeNormFactor i u a b := by
              rw [B.unifProb_edgeReach_eq i u a b hcan]; field_simp [ne_of_gt hu]
            have h2ce : (1 / 2 : ℝ) * (B.edgeNormFactor i u a b)⁻¹ ≤ 1 + C_inv * δ := by
              rw [mul_inv_le_iff₀ hce_pos]
              calc (1 / 2 : ℝ)
                  ≤ (1 / 2 : ℝ) * ((1 - (9 / 4 : ℝ) * δ) * (1 + C_inv * δ)) := by nlinarith
                _ = ((1 / 2 : ℝ) * (1 - (9 / 4 : ℝ) * δ)) * (1 + C_inv * δ) := by ring
                _ ≤ B.edgeNormFactor i u a b * (1 + C_inv * δ) :=
                    mul_le_mul_of_nonneg_right hce_ge hC1_nn
                _ = (1 + C_inv * δ) * B.edgeNormFactor i u a b := mul_comm _ _
            have hinner_le : innerX (condDistX (B.edgeReach i u a b)) Ps ≤
                (1 + C_inv * δ) * (1 + t a) * innerX Pu Ps := by
              rw [B.edge_innerX_eq_masked Ps i u a b hpos]
              calc (B.edgeNormFactor i u a b)⁻¹ *
                    unifExpect (fun x => if M a x = b then f x else 0)
                  ≤ (B.edgeNormFactor i u a b)⁻¹ * ((1 / 2 : ℝ) * l1Norm f * (1 + t a)) :=
                    mul_le_mul_of_nonneg_left (hindicator a b) (inv_nonneg.mpr (le_of_lt hce_pos))
                _ = ((1 / 2 : ℝ) * (B.edgeNormFactor i u a b)⁻¹) * (1 + t a) * l1Norm f := by ring
                _ ≤ (1 + C_inv * δ) * (1 + t a) * innerX Pu Ps :=
                    mul_le_mul (mul_le_mul_of_nonneg_right h2ce h1ta_nn)
                      hf_l1_le_inner (l1Norm_nonneg f) hbase_nn
            unfold edgeProgressTerm
            rw [hprob_ratio, hch, hcb, sub_self, mul_zero, Real.rpow_zero, mul_one]
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (le_of_lt hce_pos))
            rw [← Real.mul_rpow hbase_nn hPuPs_nn]
            exact Real.rpow_le_rpow (innerX_nonneg (condDistX_nonneg _) hPs_nn) hinner_le hk_nn
          · have h0 : unifProb (B.edgeReach i u a b) = 0 :=
              le_antisymm (not_lt.mp hpos) (unifProb_nonneg _)
            have hce_nn : 0 ≤ B.edgeNormFactor i u a b := massOf_nonneg _ (condDistX_nonneg _)
            unfold edgeProgressTerm
            rw [h0, zero_div, zero_mul, zero_mul]
            exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hce_nn)
              (mul_nonneg (Real.rpow_nonneg hbase_nn _) (Real.rpow_nonneg hPuPs_nn _))
        calc ∑ b : ℤˣ, B.edgeProgressTerm k Ps i u a b
            ≤ ∑ b : ℤˣ, (Fintype.card A : ℝ)⁻¹ * B.edgeNormFactor i u a b *
                (((1 + C_inv * δ) * (1 + t a)) ^ k * (innerX Pu Ps) ^ k) :=
              Finset.sum_le_sum fun b _ => hper_b b
          _ = (Fintype.card A : ℝ)⁻¹ * (∑ b : ℤˣ, B.edgeNormFactor i u a b) *
                (((1 + C_inv * δ) * (1 + t a)) ^ k * (innerX Pu Ps) ^ k) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ ≤ (Fintype.card A : ℝ)⁻¹ * 1 *
                (((1 + C_inv * δ) * (1 + t a)) ^ k * (innerX Pu Ps) ^ k) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (B.sum_edgeNormFactor_le_one i u hu a)
                  (inv_nonneg.mpr (Nat.cast_nonneg _)))
                (mul_nonneg (Real.rpow_nonneg hbase_nn _) (Real.rpow_nonneg hPuPs_nn _))
          _ = (Fintype.card A : ℝ)⁻¹ * ((1 + C_inv * δ) * (1 + t a)) ^ k * (innerX Pu Ps) ^ k := by
              ring
      have hexpect_t : unifExpect (fun a : A => (1 + t a) ^ k) ≤ (1 + δ + (2 : ℝ) ^ (-k)) ^ k := by
        set badA : A → Prop := fun a => (2 : ℝ) ^ (-r_ext) ≤ t a
        have hbad_prob : unifProb badA ≤ (2 : ℝ) ^ (-k_ext) := by
          refine (unifProb_mono fun a ha => ?_).trans hext
          dsimp only [badA, t] at ha
          exact (le_div_iff₀ hf_l1_pos).mp ha
        have hsplit_e : unifExpect (fun a : A => (1 + t a) ^ k) ≤
            unifProb badA * (2 : ℝ) ^ k + (1 + δ) ^ k := by
          rw [unifExpect_eq_div, unifProb_eq_sum, div_mul_eq_mul_div, Finset.sum_mul]
          have hApos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
          have h1 : (∑ a : A, (1 + t a) ^ k) ≤
              (∑ a : A, (if badA a then (1 : ℝ) else 0) * (2 : ℝ) ^ k) +
                (Fintype.card A : ℝ) * (1 + δ) ^ k := by
            have hc : (Fintype.card A : ℝ) * (1 + δ) ^ k = ∑ _a : A, (1 + δ) ^ k := by simp
            rw [hc, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun a _ => ?_
            by_cases hba : badA a
            · simp only [hba, ↓reduceIte, one_mul]
              have h2k : (1 + t a) ^ k ≤ (2 : ℝ) ^ k :=
                Real.rpow_le_rpow (add_nonneg zero_le_one (ht_nn a))
                  (by linarith [ht_le_one a]) hk_nn
              linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 + δ) k]
            · simp only [hba, ↓reduceIte, zero_mul, zero_add]
              have ht_lt : t a < (2 : ℝ) ^ (-r_ext) := not_le.mp hba
              exact Real.rpow_le_rpow (add_nonneg zero_le_one (ht_nn a)) (by linarith) hk_nn
          calc (∑ a : A, (1 + t a) ^ k) / (Fintype.card A : ℝ)
              ≤ ((∑ a : A, (if badA a then (1 : ℝ) else 0) * (2 : ℝ) ^ k) +
                  (Fintype.card A : ℝ) * (1 + δ) ^ k) / (Fintype.card A : ℝ) :=
                div_le_div_of_nonneg_right h1 (le_of_lt hApos)
            _ = (∑ a : A, (if badA a then (1 : ℝ) else 0) * (2 : ℝ) ^ k) / (Fintype.card A : ℝ) +
                  (1 + δ) ^ k := by rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hApos)]
        have h2k_eq : (2 : ℝ) ^ (-k_ext) * (2 : ℝ) ^ k = (2 : ℝ) ^ (-k) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; simp only [k]; ring
        calc unifExpect (fun a : A => (1 + t a) ^ k)
            ≤ unifProb badA * (2 : ℝ) ^ k + (1 + δ) ^ k := hsplit_e
          _ ≤ (2 : ℝ) ^ (-k_ext) * (2 : ℝ) ^ k + (1 + δ) ^ k :=
              add_le_add
                (mul_le_mul_of_nonneg_right hbad_prob (Real.rpow_nonneg (by norm_num) _)) le_rfl
          _ = (1 + δ) ^ k + (2 : ℝ) ^ (-k) := by rw [h2k_eq, add_comm]
          _ ≤ (1 + δ + (2 : ℝ) ^ (-k)) ^ k :=
              rpow_add_le_add_rpow (by linarith) (Real.rpow_nonneg (by norm_num) _) hk
      have hmain_sum :
          (∑ a ∈ Finset.univ.filter (fun a => ¬ B.high i u a),
            ∑ b : ℤˣ, B.edgeProgressTerm k Ps i u a b) ≤
            ((1 + C_inv * δ) * (1 + δ + (2 : ℝ) ^ (-k))) ^ k * (innerX Pu Ps) ^ k := by
        calc (∑ a ∈ Finset.univ.filter (fun a => ¬ B.high i u a),
                ∑ b : ℤˣ, B.edgeProgressTerm k Ps i u a b)
            ≤ ∑ a ∈ Finset.univ.filter (fun a => ¬ B.high i u a),
                (Fintype.card A : ℝ)⁻¹ * ((1 + C_inv * δ) * (1 + t a)) ^ k * (innerX Pu Ps) ^ k :=
              Finset.sum_le_sum hper_a
          _ ≤ ∑ a : A,
                (Fintype.card A : ℝ)⁻¹ * ((1 + C_inv * δ) * (1 + t a)) ^ k * (innerX Pu Ps) ^ k :=
              Finset.sum_le_univ_sum_of_nonneg fun a =>
                mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
                  (Real.rpow_nonneg (mul_nonneg hC1_nn (add_nonneg zero_le_one (ht_nn a))) _))
                  (Real.rpow_nonneg hPuPs_nn _)
          _ = (1 + C_inv * δ) ^ k * unifExpect (fun a : A => (1 + t a) ^ k) *
                (innerX Pu Ps) ^ k := by
              rw [unifExpect_eq_div, div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Real.mul_rpow hC1_nn (add_nonneg zero_le_one (ht_nn a))]; ring
          _ ≤ (1 + C_inv * δ) ^ k * (1 + δ + (2 : ℝ) ^ (-k)) ^ k * (innerX Pu Ps) ^ k :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexpect_t (Real.rpow_nonneg hC1_nn _))
                (Real.rpow_nonneg hPuPs_nn _)
          _ = ((1 + C_inv * δ) * (1 + δ + (2 : ℝ) ^ (-k))) ^ k * (innerX Pu Ps) ^ k := by
              rw [Real.mul_rpow hC1_nn (by positivity)]
      linarith [Real.rpow_nonneg (sq_nonneg ((Fintype.card X : ℝ)⁻¹)) k]

/-- **Claim 8 (`significant-analysis.tex:257-393`, `claim:v1-to-e-slow-grow`)**:
Per-vertex outgoing edge progress bound at layer `i`. -/
theorem claim_v1_to_e_slow_grow
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    {ell_ext δ C_inv C_ce : ℝ}
    (hM_ext : IsL2Extractor M k_ext ell_ext r_ext)
    (hk : 1 ≤ k_ext / 2)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4) (hbias_nonneg : 0 ≤ ell_bias)
    (hCinv : 1 ≤ (1 - (9 / 4 : ℝ) * δ) * (1 + C_inv * δ)) (hCinv_nn : 0 ≤ C_inv)
    (hCce_nonHigh : (1 / 2 : ℝ) * (1 - (9 / 4 : ℝ) * δ) ≥ C_ce⁻¹)
    (hCce_high : (1 / 2 : ℝ) * (1 - δ / 4) ≥ C_ce⁻¹)
    (hCce_pos : 0 < C_ce)
    (hr_ext : (2 : ℝ) ^ (-r_ext) ≤ δ)
    (hsigv : (B.j : ℝ) * (2 : ℝ) ^ (2 * ell_s - ell_sigv) ≤
      (2 : ℝ) ^ (-ell_bias - 1) * (δ / 4))
    (hell_ext : C_ce ^ 2 * (2 : ℝ) ^ (ell_s + ell_sigv + ell_bias) ≤ (2 : ℝ) ^ ell_ext)
    {Ps : X → ℝ} (hPs_nn : ∀ x, 0 ≤ Ps x)
    (hPs_l2 : l2Norm Ps ≤ C_ce * (2 : ℝ) ^ (ell_s + ell_bias) * (Fintype.card X : ℝ)⁻¹)
    (i : Fin T) (u : V) (hu : 0 < unifProb (B.reach i.castSucc u)) :
    let k := k_ext / 2
    let M_step := (1 + (2 : ℝ) ^ (-k)) * (1 + C_inv * δ) * (1 + δ + (2 : ℝ) ^ (-k))
    ∑ ab : A × ℤˣ,
      (unifProb (B.edgeReach i u ab.1 ab.2) / unifProb (B.reach i.castSucc u)) *
        (2 : ℝ) ^ (-k * (((B.ch i.succ (B.step i u ab.1 ab.2) : ℝ) +
          (B.cb i.succ (B.step i u ab.1 ab.2) : ℝ)) -
          ((B.ch i.castSucc u : ℝ) + (B.cb i.castSucc u : ℝ)))) *
        (innerX (condDistX (B.edgeReach i u ab.1 ab.2)) Ps) ^ k ≤
      M_step ^ k * (innerX (condDistX (B.reach i.castSucc u)) Ps) ^ k +
        ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k := by
  classical
  have _ := hCce_high
  set k : ℝ := k_ext / 2
  set M_step : ℝ := (1 + (2 : ℝ) ^ (-k)) * (1 + C_inv * δ) * (1 + δ + (2 : ℝ) ^ (-k))
  set Pu : X → ℝ := condDistX (B.reach i.castSucc u)
  have hsplit_ab : ∑ ab : A × ℤˣ, B.edgeProgressTerm k Ps i u ab.1 ab.2 =
      (∑ a ∈ Finset.univ.filter (B.high i u), ∑ b : ℤˣ, B.edgeProgressTerm k Ps i u a b) +
      (∑ a ∈ Finset.univ.filter (fun a => ¬ B.high i u a),
        ∑ b : ℤˣ, B.edgeProgressTerm k Ps i u a b) := by
    rw [Fintype.sum_prod_type, Finset.sum_filter_add_sum_filter_not]
  change ∑ ab : A × ℤˣ, B.edgeProgressTerm k Ps i u ab.1 ab.2 ≤ _
  rw [hsplit_ab]
  have hhigh_part := B.claim_v1_to_e_high hk hδ_pos hδ_le hbias_nonneg hr_ext hsigv hPs_nn i u hu
  have hother_part := B.claim_v1_to_e_other hM_ext hk hδ_pos hbias_nonneg hCinv hCinv_nn
    hCce_nonHigh hCce_pos hr_ext hsigv hell_ext hPs_nn hPs_l2 i u hu
  set A_fac : ℝ := (1 + C_inv * δ) * (1 + δ + (2 : ℝ) ^ (-k))
  have h1d_le_A : 1 + δ ≤ A_fac := by
    have h1 : 1 ≤ 1 + C_inv * δ := by nlinarith
    have h2 : 1 + δ ≤ 1 + δ + (2 : ℝ) ^ (-k) := by
      linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-k)]
    nlinarith
  have hcomb : (2 : ℝ) ^ (-k) * (1 + δ) ^ k + A_fac ^ k ≤ M_step ^ k := by
    have h1 : (2 : ℝ) ^ (-k) * (1 + δ) ^ k + A_fac ^ k ≤ (1 + (2 : ℝ) ^ (-k)) * A_fac ^ k := by
      have hle : (1 + δ) ^ k ≤ A_fac ^ k :=
        Real.rpow_le_rpow (by linarith) h1d_le_A (by linarith)
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-k)]
    have h2 : (1 + (2 : ℝ) ^ (-k)) ≤ (1 + (2 : ℝ) ^ (-k)) ^ k := by
      calc 1 + (2 : ℝ) ^ (-k)
          = (1 + (2 : ℝ) ^ (-k)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 + (2 : ℝ) ^ (-k)) ^ k :=
            Real.rpow_le_rpow_of_exponent_le
              (by linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-k)]) hk
    have h3 : (1 + (2 : ℝ) ^ (-k)) * A_fac ^ k ≤ M_step ^ k := by
      have hM : M_step = (1 + (2 : ℝ) ^ (-k)) * A_fac := by simp only [M_step, A_fac]; ring
      have hA_nn : 0 ≤ A_fac := by positivity
      calc (1 + (2 : ℝ) ^ (-k)) * A_fac ^ k
          ≤ (1 + (2 : ℝ) ^ (-k)) ^ k * A_fac ^ k :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hA_nn k)
        _ = ((1 + (2 : ℝ) ^ (-k)) * A_fac) ^ k :=
            (Real.mul_rpow (by positivity) hA_nn).symm
        _ = M_step ^ k := by rw [← hM]
    exact h1.trans h3
  calc (∑ a ∈ Finset.univ.filter (B.high i u), ∑ b : ℤˣ, B.edgeProgressTerm k Ps i u a b) +
        (∑ a ∈ Finset.univ.filter (fun a => ¬ B.high i u a),
          ∑ b : ℤˣ, B.edgeProgressTerm k Ps i u a b)
      ≤ (2 : ℝ) ^ (-k) * (1 + δ) ^ k * (innerX Pu Ps) ^ k +
          (A_fac ^ k * (innerX Pu Ps) ^ k + ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k) :=
        add_le_add hhigh_part hother_part
    _ = ((2 : ℝ) ^ (-k) * (1 + δ) ^ k + A_fac ^ k) * (innerX Pu Ps) ^ k +
          ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k := by ring
    _ ≤ M_step ^ k * (innerX Pu Ps) ^ k + ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k :=
        add_le_add
          (mul_le_mul_of_nonneg_right hcomb
            (Real.rpow_nonneg (innerX_nonneg (condDistX_nonneg _) hPs_nn) _)) le_rfl

/-- **Lemma 11 (`significant-analysis.tex:225-227`, `lemma:Zi-grow`)**:
One-layer recurrence `Z_{i+1} ≤ M_step^k · Z_i + |X|⁻^(2k)`. -/
theorem lemma_Zi_grow
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    {ell_ext δ C_inv C_ce : ℝ}
    (hM_ext : IsL2Extractor M k_ext ell_ext r_ext)
    (hk : 1 ≤ k_ext / 2)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4) (hbias_nonneg : 0 ≤ ell_bias)
    (hCinv : 1 ≤ (1 - (9 / 4 : ℝ) * δ) * (1 + C_inv * δ)) (hCinv_nn : 0 ≤ C_inv)
    (hCce_nonHigh : (1 / 2 : ℝ) * (1 - (9 / 4 : ℝ) * δ) ≥ C_ce⁻¹)
    (hCce_high : (1 / 2 : ℝ) * (1 - δ / 4) ≥ C_ce⁻¹)
    (hCce_pos : 0 < C_ce)
    (hr_ext : (2 : ℝ) ^ (-r_ext) ≤ δ)
    (hsigv : (B.j : ℝ) * (2 : ℝ) ^ (2 * ell_s - ell_sigv) ≤
      (2 : ℝ) ^ (-ell_bias - 1) * (δ / 4))
    (hell_ext : C_ce ^ 2 * (2 : ℝ) ^ (ell_s + ell_sigv + ell_bias) ≤ (2 : ℝ) ^ ell_ext)
    {Ps : X → ℝ} (hPs_nn : ∀ x, 0 ≤ Ps x)
    (hPs_l2 : l2Norm Ps ≤ C_ce * (2 : ℝ) ^ (ell_s + ell_bias) * (Fintype.card X : ℝ)⁻¹)
    (i : Fin T) :
    let k := k_ext / 2
    let M_step := (1 + (2 : ℝ) ^ (-k)) * (1 + C_inv * δ) * (1 + δ + (2 : ℝ) ^ (-k))
    B.progressZ k Ps i.succ ≤ M_step ^ k * B.progressZ k Ps i.castSucc +
      ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k := by
  classical
  dsimp only
  set k : ℝ := k_ext / 2
  set M_step : ℝ := (1 + (2 : ℝ) ^ (-k)) * (1 + C_inv * δ) * (1 + δ + (2 : ℝ) ^ (-k))
  refine (B.progressZ_succ_le_edge hk hPs_nn i).trans ?_
  unfold progressZEdge progressZ
  rw [Fintype.sum_prod_type]
  have hsum_prob : ∑ u : V, unifProb (B.reach i.castSucc u) ≤ 1 := by
    rw [← unifProb_sum_disjoint Finset.univ _
      (fun u₁ _ u₂ _ hne p ⟨h1, h2⟩ => hne (B.reach_disjoint i.castSucc u₁ u₂ p h1 h2))]
    exact unifProb_le_one _
  have hper_u : ∀ u : V,
      ∑ ab : A × ℤˣ,
        unifProb (B.edgeReach i u ab.1 ab.2) *
          (2 : ℝ) ^ (-k * ((B.ch i.succ (B.step i u ab.1 ab.2) : ℝ) +
            (B.cb i.succ (B.step i u ab.1 ab.2) : ℝ))) *
          (innerX (condDistX (B.edgeReach i u ab.1 ab.2)) Ps) ^ k ≤
        M_step ^ k *
          (unifProb (B.reach i.castSucc u) *
            (2 : ℝ) ^ (-k * ((B.ch i.castSucc u : ℝ) + (B.cb i.castSucc u : ℝ))) *
            (innerX (condDistX (B.reach i.castSucc u)) Ps) ^ k) +
          unifProb (B.reach i.castSucc u) * ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k := by
    intro u
    by_cases hu : 0 < unifProb (B.reach i.castSucc u)
    · have hclaim := B.claim_v1_to_e_slow_grow hM_ext hk hδ_pos hδ_le hbias_nonneg hCinv hCinv_nn
        hCce_nonHigh hCce_high hCce_pos hr_ext hsigv hell_ext hPs_nn hPs_l2 i u hu
      set W : ℝ := unifProb (B.reach i.castSucc u) *
        (2 : ℝ) ^ (-k * ((B.ch i.castSucc u : ℝ) + (B.cb i.castSucc u : ℝ)))
      have hW_nn : 0 ≤ W := mul_nonneg (le_of_lt hu) (Real.rpow_nonneg (by norm_num) _)
      have hW_le : W ≤ unifProb (B.reach i.castSucc u) := by
        have hch_nn : (0 : ℝ) ≤ (B.ch i.castSucc u : ℝ) := Nat.cast_nonneg _
        have hcb_nn : (0 : ℝ) ≤ (B.cb i.castSucc u : ℝ) := Nat.cast_nonneg _
        have hpow_le :
            (2 : ℝ) ^ (-k * ((B.ch i.castSucc u : ℝ) + (B.cb i.castSucc u : ℝ))) ≤ 1 := by
          calc (2 : ℝ) ^ (-k * ((B.ch i.castSucc u : ℝ) + (B.cb i.castSucc u : ℝ)))
              ≤ (2 : ℝ) ^ (0 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
            _ = 1 := Real.rpow_zero 2
        exact mul_le_of_le_one_right (le_of_lt hu) hpow_le
      have hlhs : ∑ ab : A × ℤˣ,
            unifProb (B.edgeReach i u ab.1 ab.2) *
              (2 : ℝ) ^ (-k * ((B.ch i.succ (B.step i u ab.1 ab.2) : ℝ) +
                (B.cb i.succ (B.step i u ab.1 ab.2) : ℝ))) *
              (innerX (condDistX (B.edgeReach i u ab.1 ab.2)) Ps) ^ k =
          W * ∑ ab : A × ℤˣ,
            (unifProb (B.edgeReach i u ab.1 ab.2) / unifProb (B.reach i.castSucc u)) *
              (2 : ℝ) ^ (-k * (((B.ch i.succ (B.step i u ab.1 ab.2) : ℝ) +
                (B.cb i.succ (B.step i u ab.1 ab.2) : ℝ)) -
                ((B.ch i.castSucc u : ℝ) + (B.cb i.castSucc u : ℝ)))) *
              (innerX (condDistX (B.edgeReach i u ab.1 ab.2)) Ps) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ab _ => ?_
        simp only [W]
        have hpow : (2 : ℝ) ^ (-k * ((B.ch i.castSucc u : ℝ) + (B.cb i.castSucc u : ℝ))) *
            (2 : ℝ) ^ (-k * (((B.ch i.succ (B.step i u ab.1 ab.2) : ℝ) +
              (B.cb i.succ (B.step i u ab.1 ab.2) : ℝ)) -
              ((B.ch i.castSucc u : ℝ) + (B.cb i.castSucc u : ℝ)))) =
            (2 : ℝ) ^ (-k * ((B.ch i.succ (B.step i u ab.1 ab.2) : ℝ) +
              (B.cb i.succ (B.step i u ab.1 ab.2) : ℝ))) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        calc unifProb (B.edgeReach i u ab.1 ab.2) *
              (2 : ℝ) ^ (-k * ((B.ch i.succ (B.step i u ab.1 ab.2) : ℝ) +
                (B.cb i.succ (B.step i u ab.1 ab.2) : ℝ))) *
              (innerX (condDistX (B.edgeReach i u ab.1 ab.2)) Ps) ^ k
            = (unifProb (B.reach i.castSucc u) *
                (unifProb (B.edgeReach i u ab.1 ab.2) / unifProb (B.reach i.castSucc u))) *
              ((2 : ℝ) ^ (-k * ((B.ch i.castSucc u : ℝ) + (B.cb i.castSucc u : ℝ))) *
                (2 : ℝ) ^ (-k * (((B.ch i.succ (B.step i u ab.1 ab.2) : ℝ) +
                  (B.cb i.succ (B.step i u ab.1 ab.2) : ℝ)) -
                  ((B.ch i.castSucc u : ℝ) + (B.cb i.castSucc u : ℝ))))) *
              (innerX (condDistX (B.edgeReach i u ab.1 ab.2)) Ps) ^ k := by
                rw [mul_div_cancel₀ _ (ne_of_gt hu), hpow]
          _ = _ := by ring
      rw [hlhs]
      calc W * _
          ≤ W * (M_step ^ k * (innerX (condDistX (B.reach i.castSucc u)) Ps) ^ k +
              ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k) := mul_le_mul_of_nonneg_left hclaim hW_nn
        _ = M_step ^ k * (W * (innerX (condDistX (B.reach i.castSucc u)) Ps) ^ k) +
              W * ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k := by ring
        _ ≤ M_step ^ k * (W * (innerX (condDistX (B.reach i.castSucc u)) Ps) ^ k) +
              unifProb (B.reach i.castSucc u) * ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hW_le (Real.rpow_nonneg (sq_nonneg _) _))
    · have hu0 : unifProb (B.reach i.castSucc u) = 0 :=
        le_antisymm (not_lt.mp hu) (unifProb_nonneg _)
      have he0 : ∀ ab : A × ℤˣ, unifProb (B.edgeReach i u ab.1 ab.2) = 0 := by
        intro ab
        apply le_antisymm _ (unifProb_nonneg _)
        rw [← hu0]
        exact unifProb_mono fun p hp => ((B.edgeReach_iff i u ab.1 ab.2 p).mp hp).1
      simp [hu0, he0]
  calc ∑ u : V, ∑ ab : A × ℤˣ,
        unifProb (B.edgeReach i u ab.1 ab.2) *
          (2 : ℝ) ^ (-k * ((B.ch i.succ (B.step i u ab.1 ab.2) : ℝ) +
            (B.cb i.succ (B.step i u ab.1 ab.2) : ℝ))) *
          (innerX (condDistX (B.edgeReach i u ab.1 ab.2)) Ps) ^ k
      ≤ ∑ u : V, (M_step ^ k *
          (unifProb (B.reach i.castSucc u) *
            (2 : ℝ) ^ (-k * ((B.ch i.castSucc u : ℝ) + (B.cb i.castSucc u : ℝ))) *
            (innerX (condDistX (B.reach i.castSucc u)) Ps) ^ k) +
          unifProb (B.reach i.castSucc u) * ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k) :=
        Finset.sum_le_sum fun u _ => hper_u u
    _ = M_step ^ k * ∑ u : V,
          (unifProb (B.reach i.castSucc u) *
            (2 : ℝ) ^ (-k * ((B.ch i.castSucc u : ℝ) + (B.cb i.castSucc u : ℝ))) *
            (innerX (condDistX (B.reach i.castSucc u)) Ps) ^ k) +
          (∑ u : V, unifProb (B.reach i.castSucc u)) * ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ M_step ^ k * _ + 1 * ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hsum_prob (Real.rpow_nonneg (sq_nonneg _) _))
    _ = _ := by rw [one_mul]

end Analysis

end TruncatedPass

end Papers.arxiv_2310_08070

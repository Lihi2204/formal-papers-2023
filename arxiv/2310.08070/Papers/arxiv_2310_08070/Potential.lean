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

public import Papers.arxiv_2310_08070.SignificantState
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupled-Pass Potential Analysis for Bias Counter Overflow (`arXiv:2310.08070`)

This module formalizes Sections 4.3 (`two-pass-potential.tex`), 5.3 (`multi-pass-potential.tex`),
and Appendix B.2 (`missing-multi-pass.tex`) of Lyu–Tal–Wu–Yang (`arXiv:2310.08070`).

## Main definitions

- `CoupledPasses`: abstract coupled pair `(T₁, T₂)` of length-`T` truncated passes (representing
  pass `j - 1` starting from `v_{j-2}` and pass `j` starting from `v_{j-1}` under the natural
  coupling on `(x, a) ∈ X × A^T`).
- `CoupledPasses.vertPot`, `CoupledPasses.edgePot`: vertex potential `Φ(u) = 2^(cb₂(u) - ch₂(u))`
  and pre-overflow edge potential `Φ^{(a, b)}(u)`.
- `CoupledPasses.layerPotSum`, `CoupledPasses.edgePotSum`: expected potential restricted to
  `v_{j-2} → u'` and `v_{j-2} → e'`.

## Main results

- `CoupledPasses.lem_edge_potential`: single-edge potential evolution
  (`two-pass-potential.tex`, Lemma 3; `multi-pass-potential.tex`, Lemma 7).
- `CoupledPasses.lemma_multi_pass_pot_vertex_to_edge`: vertex-to-edge inductive step
  (`two-pass-potential.tex`, Lemma 5; `missing-multi-pass.tex`, Lemma 12).
- `CoupledPasses.lemma_multi_pass_pot_slow_grow`: coupled potential growth bound
  (`two-pass-potential.tex`, Lemma 4; `multi-pass-potential.tex`, Lemma 8).
- `CoupledPasses.coro_multi_counter_overflow`: conditional probability bound for `cb^{(j)}`
  overflow given `v_{j-2} → v'` (`two-pass-potential.tex`, Corollary 1; `multi-pass-potential.tex`,
  Corollary 2).
- `two_pass_pot_growth_bound`, `multi_pass_pot_growth_bound`: explicit upper bounds on `R^T` in
  the two-pass (`r_ext ≥ 2 r_len`) and multi-pass (`r_ext ≥ 4 r_len`) regimes.
-/

public section

namespace Papers.arxiv_2310_08070

/-! ### Bias increment helper -/

/-- Bias counter increment `Δ = ⌊-log₂(p)⌋₊` for a conditional probability `p ∈ (0, 1]`. -/
noncomputable def biasDelta (p : ℝ) : ℕ :=
  if 0 < p then Nat.floor (-Real.logb 2 p) else 0

theorem two_rpow_neg_biasDelta_sub_one_lt {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (2 : ℝ) ^ (-((biasDelta p : ℝ) + 1)) < p := by
  have hlog_nonpos : Real.logb 2 p ≤ 0 := Real.logb_nonpos (by norm_num) (le_of_lt hp) hp1
  have hlt : -Real.logb 2 p < (biasDelta p : ℝ) + 1 := by
    simp only [biasDelta, hp, ↓reduceIte]
    exact Nat.lt_floor_add_one _
  calc (2 : ℝ) ^ (-((biasDelta p : ℝ) + 1))
      < (2 : ℝ) ^ (Real.logb 2 p) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    _ = p := Real.rpow_logb (by norm_num) (by norm_num) hp

theorem two_rpow_biasDelta_le_inv {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (2 : ℝ) ^ (biasDelta p : ℝ) ≤ p⁻¹ := by
  have hlog_nonpos : Real.logb 2 p ≤ 0 := Real.logb_nonpos (by norm_num) (le_of_lt hp) hp1
  have hle : (biasDelta p : ℝ) ≤ -Real.logb 2 p := by
    simp only [biasDelta, hp, ↓reduceIte]
    exact Nat.floor_le (neg_nonneg.mpr hlog_nonpos)
  calc (2 : ℝ) ^ (biasDelta p : ℝ)
      ≤ (2 : ℝ) ^ (-Real.logb 2 p) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
    _ = ((2 : ℝ) ^ Real.logb 2 p)⁻¹ := Real.rpow_neg (by norm_num) _
    _ = p⁻¹ := by rw [Real.rpow_logb (by norm_num) (by norm_num) hp]

theorem two_rpow_biasDelta_sub_one_le {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (2 : ℝ) ^ ((biasDelta p : ℝ) - 1) ≤ (2 * p)⁻¹ := by
  rw [Real.rpow_sub (by norm_num), Real.rpow_one, div_eq_mul_inv, mul_inv, mul_comm (2 : ℝ)⁻¹]
  exact mul_le_mul_of_nonneg_right (two_rpow_biasDelta_le_inv hp hp1) (by norm_num)

/-- Abstract coupled pair `(T₁, T₂)` of length-`T` truncated one-pass processes on the same input
space `X × (Fin T → A)` (`two-pass-potential.tex`, `multi-pass-potential.tex`,
`missing-multi-pass.tex`). Pass `T₂` simulates `T₁` via `proj : Fin (T + 1) → V₂ → V₁` and stops
whenever `T₁` stops. -/
structure CoupledPasses (T : ℕ) (V₁ V₂ A X : Type*)
    [Fintype V₁] [Fintype V₂] [Fintype A] [Fintype X]
    (M : A → X → ℤˣ) (r_ext η₁ ell_high₂ ell_bias₂ : ℝ) where
  /-- Starting vertex `v_{j-2}` of `T₁`. -/
  start₁ : V₁
  /-- Starting vertex `v_{j-1}` of `T₂`. -/
  start₂ : V₂
  /-- Deterministic step map of `T₁`. -/
  step₁ : Fin T → V₁ → A → ℤˣ → V₁
  /-- Deterministic step map of `T₂`. -/
  step₂ : Fin T → V₂ → A → ℤˣ → V₂
  /-- Projection from pass-`j` vertices to the remembered pass-`(j-1)` vertex. -/
  proj : Fin (T + 1) → V₂ → V₁
  proj_start : proj 0 start₂ = start₁
  proj_step : ∀ i u a b, proj i.succ (step₂ i u a b) = step₁ i (proj i.castSucc u) a b
  /-- Bias counter `cb^{(j-1)}` of `T₁`. -/
  cb₁ : Fin (T + 1) → V₁ → ℕ
  cb₁_zero : cb₁ 0 start₁ = 0
  /-- High-probability counter `ch^{(j)}` of `T₂`. -/
  ch₂ : Fin (T + 1) → V₂ → ℕ
  /-- Bias counter `cb^{(j)}` of `T₂`. -/
  cb₂ : Fin (T + 1) → V₂ → ℕ
  ch₂_zero : ch₂ 0 start₂ = 0
  cb₂_zero : cb₂ 0 start₂ = 0
  /-- Truncated reachability event `v_{j-2} → u'` in `T₁`. -/
  reach₁ : Fin (T + 1) → V₁ → X × (Fin T → A) → Prop
  /-- Truncated reachability event `v_{j-1} → u` in `T₂`. -/
  reach₂ : Fin (T + 1) → V₂ → X × (Fin T → A) → Prop
  /-- Truncated edge-reachability event in `T₁`. -/
  edgeReach₁ : Fin T → V₁ → A → ℤˣ → X × (Fin T → A) → Prop
  /-- Truncated edge-reachability event in `T₂`. -/
  edgeReach₂ : Fin T → V₂ → A → ℤˣ → X × (Fin T → A) → Prop
  /-- High-probability input set `High₂(u)` for pass `T₂`. -/
  high₂ : Fin T → V₂ → A → Prop
  /-- Pre-overflow edge admissibility for pass `T₂` (vertex `u` does not stop and
  `a ∉ Bad₂(u) \ High₂(u)`). -/
  potEdgeOK : Fin T → V₂ → A → ℤˣ → Prop
  /-- Layer-`0` reachability. -/
  reach₁_zero : ∀ u' p, reach₁ 0 u' p ↔ u' = start₁
  reach₂_zero : ∀ u p, reach₂ 0 u p ↔ u = start₂
  /-- Disjointness of layer reachability. -/
  reach₁_disjoint : ∀ i u₁ u₂ p, reach₁ i u₁ p → reach₁ i u₂ p → u₁ = u₂
  reach₂_disjoint : ∀ i u₁ u₂ p, reach₂ i u₁ p → reach₂ i u₂ p → u₁ = u₂
  /-- Prefix dependence of `reach₂` on `a_{< i}`. -/
  reach₂_prefix : ∀ (i : Fin T) u x a₁ a₂,
    (∀ t : Fin T, t.val < i.val → a₁ t = a₂ t) →
    (reach₂ i.castSucc u (x, a₁) ↔ reach₂ i.castSucc u (x, a₂))
  /-- Coupling invariant: `T₂` reaching `u` implies `T₁` reaches `proj i u`. -/
  reach₂_implies_reach₁ : ∀ i u p, reach₂ i u p → reach₁ i (proj i u) p
  /-- Partition of `reach₁ i.succ v'` into incoming `edgeReach₁`. -/
  edgeReach₁_disjoint : ∀ i (e₁ e₂ : V₁ × A × ℤˣ), e₁ ≠ e₂ → ∀ p,
    ¬ (edgeReach₁ i e₁.1 e₁.2.1 e₁.2.2 p ∧ edgeReach₁ i e₂.1 e₂.2.1 e₂.2.2 p)
  reach₁_succ : ∀ (i : Fin T) v' p,
    reach₁ i.succ v' p ↔ ∃ u' a' b', edgeReach₁ i u' a' b' p ∧ step₁ i u' a' b' = v'
  /-- Partition of `reach₂ i.succ v` into incoming `edgeReach₂`. -/
  edgeReach₂_disjoint : ∀ i (e₁ e₂ : V₂ × A × ℤˣ), e₁ ≠ e₂ → ∀ p,
    ¬ (edgeReach₂ i e₁.1 e₁.2.1 e₁.2.2 p ∧ edgeReach₂ i e₂.1 e₂.2.1 e₂.2.2 p)
  reach₂_succ : ∀ (i : Fin T) v p,
    reach₂ i.succ v p ↔ ∃ u a b, edgeReach₂ i u a b p ∧ step₂ i u a b = v
  /-- Every surviving `T₂`-edge has `reach₂`, `(a_i = a, M a x = b)`, `potEdgeOK`, and matches
  the untruncated counter updates. -/
  edgeReach₂_spec : ∀ i u a b p, edgeReach₂ i u a b p →
    reach₂ i.castSucc u p ∧ p.2 i = a ∧ M a p.1 = b ∧ potEdgeOK i u a b ∧
      edgeReach₁ i (proj i.castSucc u) a b p
  /-- Denominator lower bound on surviving edges of `T₁` (`missing-multi-pass.tex:145, 161`). -/
  edgeReach₁_lower : ∀ i u' a' b', 0 < unifProb (edgeReach₁ i u' a' b') →
    (Fintype.card A : ℝ)⁻¹ * ((1 / 2 : ℝ) - η₁) *
      unifProb (reach₁ i.castSucc u') * (2 : ℝ) ^ (cb₁ i.castSucc u' : ℝ) ≤
      unifProb (edgeReach₁ i u' a' b') * (2 : ℝ) ^ (cb₁ i.succ (step₁ i u' a' b') : ℝ)
  /-- Non-high edges in `potEdgeOK` are unbiased (`Pr[M a x = b | u] ≤ 1/2 + 2^(-r_ext)`). -/
  nonHigh₂_upper : ∀ i u a b, potEdgeOK i u a b → ¬ high₂ i u a →
    0 < unifProb (reach₂ i.castSucc u) →
    massOf (fun x => M a x = b) (condDistX (reach₂ i.castSucc u)) ≤
      (1 / 2 : ℝ) + (2 : ℝ) ^ (-r_ext)
  /-- Counter updates along surviving `edgeReach₂` edges. -/
  nonHigh₂_counters : ∀ i u a b, potEdgeOK i u a b → ¬ high₂ i u a →
    0 < unifProb (edgeReach₂ i u a b) →
    ch₂ i.succ (step₂ i u a b) = ch₂ i.castSucc u ∧ cb₂ i.succ (step₂ i u a b) = cb₂ i.castSucc u
  high₂_counters : ∀ i u a b, potEdgeOK i u a b → high₂ i u a →
    0 < unifProb (edgeReach₂ i u a b) →
    ch₂ i.succ (step₂ i u a b) = ch₂ i.castSucc u + 1 ∧
      cb₂ i.succ (step₂ i u a b) =
        cb₂ i.castSucc u +
          biasDelta (massOf (fun x => M a x = b) (condDistX (reach₂ i.castSucc u)))
  /-- `ch₂(u) ≤ ell_high₂` on every reachable vertex `u`. -/
  ch₂_le : ∀ i u, 0 < unifProb (reach₂ i u) → (ch₂ i u : ℝ) ≤ ell_high₂

namespace CoupledPasses

variable {T : ℕ} {V₁ V₂ A X : Type*}
  [Fintype V₁] [Fintype V₂] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
  {M : A → X → ℤˣ} {r_ext η₁ ell_high₂ ell_bias₂ : ℝ}

/-- Vertex potential `Φ(u) = 2^(cb₂(u) - ch₂(u))` (`two-pass-potential.tex:23`). -/
noncomputable def vertPot (C : CoupledPasses T V₁ V₂ A X M r_ext η₁ ell_high₂ ell_bias₂)
    (i : Fin (T + 1)) (u : V₂) : ℝ :=
  (2 : ℝ) ^ ((C.cb₂ i u : ℝ) - (C.ch₂ i u : ℝ))

/-- Conditional label probability `Pr_{x' ~ ℙ_{x | v_{j-1} → u}}[M(a, x') = b]`. -/
noncomputable def labelProb (C : CoupledPasses T V₁ V₂ A X M r_ext η₁ ell_high₂ ell_bias₂)
    (i : Fin T) (u : V₂) (a : A) (b : ℤˣ) : ℝ :=
  massOf (fun x => M a x = b) (condDistX (C.reach₂ i.castSucc u))

omit [Nonempty A] [Nonempty X] in
theorem labelProb_eq (C : CoupledPasses T V₁ V₂ A X M r_ext η₁ ell_high₂ ell_bias₂)
    (i : Fin T) (u : V₂) (a : A) (b : ℤˣ) :
    C.labelProb i u a b = massOf (fun x => M a x = b) (condDistX (C.reach₂ i.castSucc u)) := by
  rfl

/-- Pre-overflow edge potential `Φ^{(a, b)}(u)` (`two-pass-potential.tex:27`,
`missing-multi-pass.tex:66-78`). Evaluates `2^(cb₂(u) + Δ - (ch₂(u) + 1))` on high-probability
edges even when `cb₂(u) + Δ` overflows `ell_bias₂`, and `0` on stopped vertices/edges. -/
noncomputable def edgePot (C : CoupledPasses T V₁ V₂ A X M r_ext η₁ ell_high₂ ell_bias₂)
    (i : Fin T) (u : V₂) (a : A) (b : ℤˣ) : ℝ := by
  classical
  exact if C.potEdgeOK i u a b then
    if C.high₂ i u a then
      C.vertPot i.castSucc u * (2 : ℝ) ^ ((biasDelta (C.labelProb i u a b) : ℝ) - 1)
    else C.vertPot i.castSucc u
  else 0

omit [Nonempty A] [Nonempty X] in
theorem vertPot_nonneg (C : CoupledPasses T V₁ V₂ A X M r_ext η₁ ell_high₂ ell_bias₂)
    (i : Fin (T + 1)) (u : V₂) : 0 ≤ C.vertPot i u :=
  Real.rpow_nonneg (by norm_num) _

omit [Nonempty A] [Nonempty X] in
theorem edgePot_nonneg (C : CoupledPasses T V₁ V₂ A X M r_ext η₁ ell_high₂ ell_bias₂)
    (i : Fin T) (u : V₂) (a : A) (b : ℤˣ) : 0 ≤ C.edgePot i u a b := by
  classical
  unfold edgePot
  split_ifs
  · exact mul_nonneg (C.vertPot_nonneg _ _) (Real.rpow_nonneg (by norm_num) _)
  · exact C.vertPot_nonneg _ _
  · exact le_rfl

omit [Nonempty A] [Nonempty X] in
theorem labelProb_nonneg (C : CoupledPasses T V₁ V₂ A X M r_ext η₁ ell_high₂ ell_bias₂)
    (i : Fin T) (u : V₂) (a : A) (b : ℤˣ) : 0 ≤ C.labelProb i u a b :=
  massOf_nonneg _ (condDistX_nonneg _)

omit [Nonempty A] [Nonempty X] in
theorem labelProb_le_one (C : CoupledPasses T V₁ V₂ A X M r_ext η₁ ell_high₂ ell_bias₂)
    (i : Fin T) (u : V₂) (a : A) (b : ℤˣ) (hu : 0 < unifProb (C.reach₂ i.castSucc u)) :
    C.labelProb i u a b ≤ 1 := by
  calc C.labelProb i u a b
      ≤ ∑ x : X, condDistX (C.reach₂ i.castSucc u) x := massOf_le_sum _ (condDistX_nonneg _)
    _ = 1 := sum_condDistX hu

omit [Nonempty A] [Nonempty X] in
theorem vertPot_succ_eq_edgePot (C : CoupledPasses T V₁ V₂ A X M r_ext η₁ ell_high₂ ell_bias₂)
    (i : Fin T) (u : V₂) (a : A) (b : ℤˣ) (hpos : 0 < unifProb (C.edgeReach₂ i u a b)) :
    C.vertPot i.succ (C.step₂ i u a b) = C.edgePot i u a b := by
  classical
  rcases (unifProb_pos_iff _).mp hpos with ⟨p, hp⟩
  have hok : C.potEdgeOK i u a b := (C.edgeReach₂_spec i u a b p hp).2.2.2.1
  unfold edgePot vertPot
  simp only [hok, ↓reduceIte]
  by_cases hh : C.high₂ i u a
  · simp only [hh, ↓reduceIte]
    rcases C.high₂_counters i u a b hok hh hpos with ⟨hch, hcb⟩
    rw [hch, hcb, ← Real.rpow_add (by norm_num)]
    congr 1
    simp only [labelProb]
    push_cast
    ring
  · simp only [hh, ↓reduceIte]
    rcases C.nonHigh₂_counters i u a b hok hh hpos with ⟨hch, hcb⟩
    rw [hch, hcb]

omit [Nonempty A] [Nonempty X] in
/-- **Lemma 3 (`two-pass-potential.tex:65-81`, `lem:edge-potential`) / Lemma 7
(`multi-pass-potential.tex:28-33`, `lemma:edge-potetial-multi`)**:
For every vertex `u` with `Pr[v_{j-1} → u] > 0` and every edge label `(a, b)`,
`Φ^{(a, b)}(u) · Pr_{x | v_{j-1} → u}[M(a, x) = b] ≤ Φ(u) · (1/2 + 2^(-r_ext))`. -/
theorem lem_edge_potential (C : CoupledPasses T V₁ V₂ A X M r_ext η₁ ell_high₂ ell_bias₂)
    (i : Fin T) (u : V₂) (a : A) (b : ℤˣ) (hu : 0 < unifProb (C.reach₂ i.castSucc u)) :
    C.edgePot i u a b * C.labelProb i u a b ≤
      C.vertPot i.castSucc u * ((1 / 2 : ℝ) + (2 : ℝ) ^ (-r_ext)) := by
  classical
  unfold edgePot
  split_ifs with hok hh
  · by_cases hp : 0 < C.labelProb i u a b
    · have hp1 := C.labelProb_le_one i u a b hu
      have hΔ := two_rpow_biasDelta_sub_one_le hp hp1
      have hmul : (2 : ℝ) ^ ((biasDelta (C.labelProb i u a b) : ℝ) - 1) * C.labelProb i u a b ≤
          (1 / 2 : ℝ) := by
        calc (2 : ℝ) ^ ((biasDelta (C.labelProb i u a b) : ℝ) - 1) * C.labelProb i u a b
            ≤ (2 * C.labelProb i u a b)⁻¹ * C.labelProb i u a b :=
              mul_le_mul_of_nonneg_right hΔ (le_of_lt hp)
          _ = 1 / 2 := by field_simp [ne_of_gt hp]
      have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (-r_ext) := Real.rpow_nonneg (by norm_num) _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (C.vertPot_nonneg _ _)
    · have hp0 : C.labelProb i u a b = 0 := le_antisymm (not_lt.mp hp) (C.labelProb_nonneg _ _ _ _)
      rw [hp0, mul_zero]
      exact mul_nonneg (C.vertPot_nonneg _ _) (by positivity)
  · exact mul_le_mul_of_nonneg_left (C.nonHigh₂_upper i u a b hok hh hu) (C.vertPot_nonneg _ _)
  · rw [zero_mul]
    exact mul_nonneg (C.vertPot_nonneg _ _) (by positivity)

/-- Total weighted vertex potential restricted to `v_{j-2} → u'` at layer `i`:
`E[Φ(u) · 1_{v_{j-2} → u'}]`. -/
noncomputable def layerPotSum (C : CoupledPasses T V₁ V₂ A X M r_ext η₁ ell_high₂ ell_bias₂)
    (i : Fin (T + 1)) (u' : V₁) : ℝ := by
  classical
  exact ∑ u ∈ Finset.univ.filter (fun u => C.proj i u = u'),
    unifProb (C.reach₂ i u) * C.vertPot i u

/-- Total weighted pre-overflow edge potential along `e' = (u', a', b')` at step `i`:
`E[Φ(e) · 1_{v_{j-2} → e'}]` (upper-bounded by dropping `x ∉ SigV(u)`). -/
noncomputable def edgePotSum (C : CoupledPasses T V₁ V₂ A X M r_ext η₁ ell_high₂ ell_bias₂)
    (i : Fin T) (u' : V₁) (a' : A) (b' : ℤˣ) : ℝ := by
  classical
  exact ∑ u ∈ Finset.univ.filter (fun u => C.proj i.castSucc u = u'),
    unifProb (fun p : X × (Fin T → A) =>
      C.reach₂ i.castSucc u p ∧ p.2 i = a' ∧ M a' p.1 = b') * C.edgePot i u a' b'

omit [Nonempty X] in
private theorem unifProb_reach₂_step_eq
    (C : CoupledPasses T V₁ V₂ A X M r_ext η₁ ell_high₂ ell_bias₂)
    (i : Fin T) (u : V₂) (a' : A) (b' : ℤˣ) :
    unifProb (fun p : X × (Fin T → A) =>
        C.reach₂ i.castSucc u p ∧ p.2 i = a' ∧ M a' p.1 = b') =
      (Fintype.card A : ℝ)⁻¹ * unifProb (C.reach₂ i.castSucc u) * C.labelProb i u a' b' := by
  have hcongr : unifProb (fun p : X × (Fin T → A) =>
      C.reach₂ i.castSucc u p ∧ p.2 i = a' ∧ M a' p.1 = b') =
      unifProb (fun p : X × (Fin T → A) =>
        C.reach₂ i.castSucc u p ∧ M a' p.1 = b' ∧ p.2 i = a') :=
    unifProb_congr fun _ => by tauto
  rw [hcongr, unifProb_prefix_and_coord i (C.reach₂ i.castSucc u) (C.reach₂_prefix i u)
    (fun x => M a' x = b') a',
    unifProb_and_of_X_pred_massOf (C.reach₂ i.castSucc u) (fun x => M a' x = b'),
    labelProb, mul_assoc]

omit [Nonempty X] in
/-- Numerator upper bound (`two-pass-potential.tex:158-164`, `missing-multi-pass.tex:166-171`):
`edgePotSum i u' a' b' ≤ |A|⁻¹ · (1/2 + 2^(-r_ext)) · layerPotSum i u'`. -/
theorem edgePotSum_le_layerPotSum (C : CoupledPasses T V₁ V₂ A X M r_ext η₁ ell_high₂ ell_bias₂)
    (i : Fin T) (u' : V₁) (a' : A) (b' : ℤˣ) :
    C.edgePotSum i u' a' b' ≤
      (Fintype.card A : ℝ)⁻¹ * ((1 / 2 : ℝ) + (2 : ℝ) ^ (-r_ext)) *
        C.layerPotSum i.castSucc u' := by
  classical
  unfold edgePotSum layerPotSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [C.unifProb_reach₂_step_eq i u a' b']
  by_cases hu : 0 < unifProb (C.reach₂ i.castSucc u)
  · calc (Fintype.card A : ℝ)⁻¹ * unifProb (C.reach₂ i.castSucc u) *
            C.labelProb i u a' b' * C.edgePot i u a' b'
        = (Fintype.card A : ℝ)⁻¹ * unifProb (C.reach₂ i.castSucc u) *
            (C.edgePot i u a' b' * C.labelProb i u a' b') := by ring
      _ ≤ (Fintype.card A : ℝ)⁻¹ * unifProb (C.reach₂ i.castSucc u) *
            (C.vertPot i.castSucc u * ((1 / 2 : ℝ) + (2 : ℝ) ^ (-r_ext))) :=
          mul_le_mul_of_nonneg_left (C.lem_edge_potential i u a' b' hu)
            (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (le_of_lt hu))
      _ = (Fintype.card A : ℝ)⁻¹ * ((1 / 2 : ℝ) + (2 : ℝ) ^ (-r_ext)) *
            (unifProb (C.reach₂ i.castSucc u) * C.vertPot i.castSucc u) := by ring
  · have hu0 : unifProb (C.reach₂ i.castSucc u) = 0 :=
      le_antisymm (not_lt.mp hu) (unifProb_nonneg _)
    simp [hu0]

omit [Nonempty X] in
/-- **Lemma 5 (`two-pass-potential.tex:122-131`, `lemma:two-pass-pot-vertex-to-edge`) / Lemma 12
(`missing-multi-pass.tex:101-111`, `lemma:multi-pass-pot-vertex-to-edge`)**:
Vertex-to-edge potential ratio bound with exact growth factor `R = (1/2 + 2^(-r_ext)) / (1/2 - η₁)`.
-/
theorem lemma_multi_pass_pot_vertex_to_edge
    (C : CoupledPasses T V₁ V₂ A X M r_ext η₁ ell_high₂ ell_bias₂)
    (hη : η₁ < 1 / 2) {R : ℝ}
    (hR : ((1 / 2 : ℝ) + (2 : ℝ) ^ (-r_ext)) / ((1 / 2 : ℝ) - η₁) ≤ R)
    (i : Fin T) {u' : V₁} {a' : A} {b' : ℤˣ}
    (ih : C.layerPotSum i.castSucc u' ≤
      R ^ i.val * unifProb (C.reach₁ i.castSucc u') * (2 : ℝ) ^ (C.cb₁ i.castSucc u' : ℝ))
    (he' : 0 < unifProb (C.edgeReach₁ i u' a' b')) :
    C.edgePotSum i u' a' b' ≤
      R ^ (i.val + 1) * unifProb (C.edgeReach₁ i u' a' b') *
        (2 : ℝ) ^ (C.cb₁ i.succ (C.step₁ i u' a' b') : ℝ) := by
  have hden_pos : (0 : ℝ) < (1 / 2 : ℝ) - η₁ := by linarith
  have hR_pos : 0 < R := lt_of_lt_of_le (div_pos (by positivity) hden_pos) hR
  have hR_mul : (1 / 2 : ℝ) + (2 : ℝ) ^ (-r_ext) ≤ R * ((1 / 2 : ℝ) - η₁) :=
    (div_le_iff₀ hden_pos).mp hR
  have hlow := C.edgeReach₁_lower i u' a' b' he'
  calc C.edgePotSum i u' a' b'
      ≤ (Fintype.card A : ℝ)⁻¹ * ((1 / 2 : ℝ) + (2 : ℝ) ^ (-r_ext)) *
          C.layerPotSum i.castSucc u' := C.edgePotSum_le_layerPotSum i u' a' b'
    _ ≤ (Fintype.card A : ℝ)⁻¹ * ((1 / 2 : ℝ) + (2 : ℝ) ^ (-r_ext)) *
          (R ^ i.val * unifProb (C.reach₁ i.castSucc u') * (2 : ℝ) ^ (C.cb₁ i.castSucc u' : ℝ)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
    _ ≤ (Fintype.card A : ℝ)⁻¹ * (R * ((1 / 2 : ℝ) - η₁)) *
          (R ^ i.val * unifProb (C.reach₁ i.castSucc u') * (2 : ℝ) ^ (C.cb₁ i.castSucc u' : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hR_mul (inv_nonneg.mpr (Nat.cast_nonneg _)))
          (mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hR_pos) _) (unifProb_nonneg _))
            (Real.rpow_nonneg (by norm_num) _))
    _ = R ^ (i.val + 1) *
          ((Fintype.card A : ℝ)⁻¹ * ((1 / 2 : ℝ) - η₁) *
            unifProb (C.reach₁ i.castSucc u') * (2 : ℝ) ^ (C.cb₁ i.castSucc u' : ℝ)) := by
        rw [pow_succ]; ring
    _ ≤ R ^ (i.val + 1) *
          (unifProb (C.edgeReach₁ i u' a' b') *
            (2 : ℝ) ^ (C.cb₁ i.succ (C.step₁ i u' a' b') : ℝ)) :=
        mul_le_mul_of_nonneg_left hlow (pow_nonneg (le_of_lt hR_pos) _)
    _ = R ^ (i.val + 1) * unifProb (C.edgeReach₁ i u' a' b') *
          (2 : ℝ) ^ (C.cb₁ i.succ (C.step₁ i u' a' b') : ℝ) := by ring

omit [Nonempty A] [Nonempty X] in
/-- Incoming edge sum bound for `layerPotSum` at layer `i + 1`. -/
private theorem layerPotSum_succ_le_sum_edgePotSum
    (C : CoupledPasses T V₁ V₂ A X M r_ext η₁ ell_high₂ ell_bias₂)
    (i : Fin T) (v' : V₁) :
    C.layerPotSum i.succ v' ≤
      (by classical exact ∑ e' ∈ ((Finset.univ : Finset (V₁ × A × ℤˣ)).filter
        (fun e' => C.step₁ i e'.1 e'.2.1 e'.2.2 = v' ∧
          0 < unifProb (C.edgeReach₁ i e'.1 e'.2.1 e'.2.2))),
        C.edgePotSum i e'.1 e'.2.1 e'.2.2) := by
  classical
  set S₁ := (Finset.univ : Finset (V₁ × A × ℤˣ)).filter
    (fun e' => C.step₁ i e'.1 e'.2.1 e'.2.2 = v' ∧
      0 < unifProb (C.edgeReach₁ i e'.1 e'.2.1 e'.2.2))
  unfold layerPotSum
  -- Expand each `unifProb (reach₂ i.succ v) * vertPot i.succ v` over incoming surviving edges.
  have hper_v : ∀ v ∈ Finset.univ.filter (fun v => C.proj i.succ v = v'),
      unifProb (C.reach₂ i.succ v) * C.vertPot i.succ v =
        ∑ e ∈ (Finset.univ : Finset (V₂ × A × ℤˣ)).filter
          (fun e => C.step₂ i e.1 e.2.1 e.2.2 = v ∧
            0 < unifProb (C.edgeReach₂ i e.1 e.2.1 e.2.2)),
          unifProb (C.edgeReach₂ i e.1 e.2.1 e.2.2) * C.edgePot i e.1 e.2.1 e.2.2 := by
    intro v _
    set E₂ := (Finset.univ : Finset (V₂ × A × ℤˣ)).filter
      (fun e => C.step₂ i e.1 e.2.1 e.2.2 = v)
    have hprob : unifProb (C.reach₂ i.succ v) =
        ∑ e ∈ (Finset.univ : Finset (V₂ × A × ℤˣ)).filter
          (fun e => C.step₂ i e.1 e.2.1 e.2.2 = v ∧
            0 < unifProb (C.edgeReach₂ i e.1 e.2.1 e.2.2)),
          unifProb (C.edgeReach₂ i e.1 e.2.1 e.2.2) := by
      have hall : unifProb (C.reach₂ i.succ v) =
          ∑ e ∈ E₂, unifProb (C.edgeReach₂ i e.1 e.2.1 e.2.2) := by
        rw [← unifProb_sum_disjoint]
        · refine unifProb_congr fun p => ?_
          rw [C.reach₂_succ]
          constructor
          · rintro ⟨u, a, b, he, hst⟩
            exact ⟨(u, a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩, he⟩
          · rintro ⟨⟨u, a, b⟩, hmem, he⟩
            exact ⟨u, a, b, he, (Finset.mem_filter.mp hmem).2⟩
        · intro e₁ _ e₂ _ hne p
          exact C.edgeReach₂_disjoint i e₁ e₂ hne p
      have hfil : (Finset.univ : Finset (V₂ × A × ℤˣ)).filter
          (fun e => C.step₂ i e.1 e.2.1 e.2.2 = v ∧
            0 < unifProb (C.edgeReach₂ i e.1 e.2.1 e.2.2)) =
          E₂.filter (fun e => 0 < unifProb (C.edgeReach₂ i e.1 e.2.1 e.2.2)) := by
        ext e; simp [E₂]
      rw [hall, hfil, Finset.sum_filter (s := E₂)]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs with h
      · rfl
      · exact le_antisymm (not_lt.mp h) (unifProb_nonneg _)
    rw [hprob, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    rcases (Finset.mem_filter.mp he).2 with ⟨hst, hpos⟩
    rw [← hst, C.vertPot_succ_eq_edgePot i e.1 e.2.1 e.2.2 hpos]
  rw [Finset.sum_congr rfl hper_v]
  -- Collapse the double sum over `(v, e)` into a single sum over `e` projecting to `S₁`.
  set T₂ := (Finset.univ : Finset (V₂ × A × ℤˣ)).filter
    (fun e => C.proj i.succ (C.step₂ i e.1 e.2.1 e.2.2) = v' ∧
      0 < unifProb (C.edgeReach₂ i e.1 e.2.1 e.2.2))
  have hcollapse :
      (∑ v ∈ Finset.univ.filter (fun v => C.proj i.succ v = v'),
        ∑ e ∈ (Finset.univ : Finset (V₂ × A × ℤˣ)).filter
          (fun e => C.step₂ i e.1 e.2.1 e.2.2 = v ∧
            0 < unifProb (C.edgeReach₂ i e.1 e.2.1 e.2.2)),
          unifProb (C.edgeReach₂ i e.1 e.2.1 e.2.2) * C.edgePot i e.1 e.2.1 e.2.2) =
      ∑ e ∈ T₂, unifProb (C.edgeReach₂ i e.1 e.2.1 e.2.2) * C.edgePot i e.1 e.2.1 e.2.2 := by
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (s := T₂)
      (t := Finset.univ.filter (fun v => C.proj i.succ v = v'))
      (g := fun e => C.step₂ i e.1 e.2.1 e.2.2)
      (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩)]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv' : C.proj i.succ v = v' := (Finset.mem_filter.mp hv).2
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [T₂, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hpos⟩, hst⟩; exact ⟨hst, hpos⟩
    · rintro ⟨hst, hpos⟩; exact ⟨⟨hst ▸ hv', hpos⟩, hst⟩
  rw [hcollapse]
  -- Group `T₂` by projected edge `e' = (proj i u, a, b) ∈ S₁`.
  have hmaps : ∀ e ∈ T₂, (C.proj i.castSucc e.1, e.2.1, e.2.2) ∈ S₁ := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨hproj, hpos⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [← C.proj_step, hproj]
    · rcases (unifProb_pos_iff _).mp hpos with ⟨p, hp⟩
      exact (unifProb_pos_iff _).mpr ⟨p, (C.edgeReach₂_spec i e.1 e.2.1 e.2.2 p hp).2.2.2.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := T₂) (t := S₁)
    (g := fun e : V₂ × A × ℤˣ => (C.proj i.castSucc e.1, e.2.1, e.2.2)) hmaps]
  refine Finset.sum_le_sum fun e' _ => ?_
  unfold edgePotSum
  -- Each `e ∈ T₂` in the fiber over `e' = (u', a', b')` has `e = (u, a', b')` with `proj i u = u'`.
  let ι : V₂ × A × ℤˣ → V₂ := fun e => e.1
  have hinj : ∀ e₁ ∈ T₂.filter (fun e => (C.proj i.castSucc e.1, e.2.1, e.2.2) = e'),
      ∀ e₂ ∈ T₂.filter (fun e => (C.proj i.castSucc e.1, e.2.1, e.2.2) = e'),
      ι e₁ = ι e₂ → e₁ = e₂ := by
    intro e₁ h1 e₂ h2 hu
    have he1 := (Finset.mem_filter.mp h1).2
    have he2 := (Finset.mem_filter.mp h2).2
    have ha : e₁.2.1 = e₂.2.1 :=
      (congrArg (fun x => x.2.1) he1).trans (congrArg (fun x => x.2.1) he2).symm
    have hb : e₁.2.2 = e₂.2.2 :=
      (congrArg (fun x => x.2.2) he1).trans (congrArg (fun x => x.2.2) he2).symm
    exact Prod.ext hu (Prod.ext ha hb)
  have hsub : Finset.image ι (T₂.filter (fun e => (C.proj i.castSucc e.1, e.2.1, e.2.2) = e')) ⊆
      Finset.univ.filter (fun u => C.proj i.castSucc u = e'.1) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨e, he, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst (Finset.mem_filter.mp he).2⟩
  calc ∑ e ∈ T₂.filter (fun e => (C.proj i.castSucc e.1, e.2.1, e.2.2) = e'),
        unifProb (C.edgeReach₂ i e.1 e.2.1 e.2.2) * C.edgePot i e.1 e.2.1 e.2.2
      ≤ ∑ e ∈ T₂.filter (fun e => (C.proj i.castSucc e.1, e.2.1, e.2.2) = e'),
          unifProb (fun p : X × (Fin T → A) =>
            C.reach₂ i.castSucc e.1 p ∧ p.2 i = e'.2.1 ∧ M e'.2.1 p.1 = e'.2.2) *
            C.edgePot i e.1 e'.2.1 e'.2.2 := by
        refine Finset.sum_le_sum fun e he => ?_
        have hproj_eq := (Finset.mem_filter.mp he).2
        have ha : e.2.1 = e'.2.1 := congrArg (fun x => x.2.1) hproj_eq
        have hb : e.2.2 = e'.2.2 := congrArg (fun x => x.2.2) hproj_eq
        rw [ha, hb]
        refine mul_le_mul_of_nonneg_right ?_ (C.edgePot_nonneg _ _ _ _)
        refine unifProb_mono fun p hp => ?_
        have hsp := C.edgeReach₂_spec i e.1 e'.2.1 e'.2.2 p hp
        exact ⟨hsp.1, hsp.2.1, hsp.2.2.1⟩
    _ = ∑ u ∈ Finset.image ι (T₂.filter (fun e => (C.proj i.castSucc e.1, e.2.1, e.2.2) = e')),
          unifProb (fun p : X × (Fin T → A) =>
            C.reach₂ i.castSucc u p ∧ p.2 i = e'.2.1 ∧ M e'.2.1 p.1 = e'.2.2) *
            C.edgePot i u e'.2.1 e'.2.2 :=
        (Finset.sum_image (f := fun u : V₂ =>
          unifProb (fun p : X × (Fin T → A) =>
            C.reach₂ i.castSucc u p ∧ p.2 i = e'.2.1 ∧ M e'.2.1 p.1 = e'.2.2) *
            C.edgePot i u e'.2.1 e'.2.2) hinj).symm
    _ ≤ ∑ u ∈ Finset.univ.filter (fun u => C.proj i.castSucc u = e'.1),
          unifProb (fun p : X × (Fin T → A) =>
            C.reach₂ i.castSucc u p ∧ p.2 i = e'.2.1 ∧ M e'.2.1 p.1 = e'.2.2) *
            C.edgePot i u e'.2.1 e'.2.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          mul_nonneg (unifProb_nonneg _) (C.edgePot_nonneg _ _ _ _)

/-- **Lemma 4 (`two-pass-potential.tex:98-103`, `lemma:two-pass-pot-slow-grow`) / Lemma 8
(`multi-pass-potential.tex:39-44`, `lemma:multi-pass-pot-slow-grow`)**:
For every layer `i ≤ T` and every `v' ∈ V₁`,
`E[Φ(v) · 1_{v_{j-2} → v'}] ≤ R^i · Pr[v_{j-2} → v'] · 2^(cb^{(j-1)}(v'))`. -/
theorem lemma_multi_pass_pot_slow_grow
    (C : CoupledPasses T V₁ V₂ A X M r_ext η₁ ell_high₂ ell_bias₂)
    (hη : η₁ < 1 / 2) {R : ℝ}
    (hR : ((1 / 2 : ℝ) + (2 : ℝ) ^ (-r_ext)) / ((1 / 2 : ℝ) - η₁) ≤ R)
    (i : Fin (T + 1)) (v' : V₁) :
    C.layerPotSum i v' ≤
      R ^ i.val * unifProb (C.reach₁ i v') * (2 : ℝ) ^ (C.cb₁ i v' : ℝ) := by
  classical
  have hden_pos : (0 : ℝ) < (1 / 2 : ℝ) - η₁ := by linarith
  have hR_pos : 0 < R := lt_of_lt_of_le (div_pos (by positivity) hden_pos) hR
  -- Induct on `k ≤ T`.
  have hind : ∀ (k : ℕ) (hk : k ≤ T) (v' : V₁),
      C.layerPotSum ⟨k, Nat.lt_succ_of_le hk⟩ v' ≤
        R ^ k * unifProb (C.reach₁ ⟨k, Nat.lt_succ_of_le hk⟩ v') *
          (2 : ℝ) ^ (C.cb₁ ⟨k, Nat.lt_succ_of_le hk⟩ v' : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _ v'
      have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le T)⟩ : Fin (T + 1)) = 0 := rfl
      rw [h0, pow_zero, one_mul]
      by_cases hv : v' = C.start₁
      · subst hv
        unfold layerPotSum
        have hprob1 : unifProb (C.reach₁ 0 C.start₁) = 1 := by
          rw [← unifProb_true (Ω := X × (Fin T → A))]
          exact unifProb_congr fun p => by simp [C.reach₁_zero]
        have hprob2 : unifProb (C.reach₂ 0 C.start₂) = 1 := by
          rw [← unifProb_true (Ω := X × (Fin T → A))]
          exact unifProb_congr fun p => by simp [C.reach₂_zero]
        rw [Finset.sum_eq_single C.start₂]
        · rw [hprob1, hprob2, C.cb₁_zero, vertPot, C.ch₂_zero, C.cb₂_zero]
          simp
        · intro u _ hne
          have h0u : unifProb (C.reach₂ 0 u) = 0 := by
            rw [unifProb_eq_zero_iff]; intro p hp; exact hne ((C.reach₂_zero u p).mp hp)
          simp [h0u]
        · intro hmem
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ C.start₂, C.proj_start⟩) hmem
      · unfold layerPotSum
        have hsum0 : ∑ u ∈ Finset.univ.filter (fun u => C.proj 0 u = v'),
            unifProb (C.reach₂ 0 u) * C.vertPot 0 u = 0 := by
          refine Finset.sum_eq_zero fun u hu => ?_
          have hne : u ≠ C.start₂ := by
            intro heq; subst heq
            exact hv (C.proj_start.symm.trans (Finset.mem_filter.mp hu).2).symm
          have h0u : unifProb (C.reach₂ 0 u) = 0 := by
            rw [unifProb_eq_zero_iff]; intro p hp; exact hne ((C.reach₂_zero u p).mp hp)
          simp [h0u]
        rw [hsum0]
        exact mul_nonneg (unifProb_nonneg _) (Real.rpow_nonneg (by norm_num) _)
    | succ k ih =>
      intro hk v'
      let idx : Fin T := ⟨k, hk⟩
      have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (T + 1)) = idx.succ := rfl
      rw [hsucc]
      set E₁ := (Finset.univ : Finset (V₁ × A × ℤˣ)).filter
        (fun e' => C.step₁ idx e'.1 e'.2.1 e'.2.2 = v')
      set S₁ := (Finset.univ : Finset (V₁ × A × ℤˣ)).filter
        (fun e' => C.step₁ idx e'.1 e'.2.1 e'.2.2 = v' ∧
          0 < unifProb (C.edgeReach₁ idx e'.1 e'.2.1 e'.2.2))
      have hprob₁ : unifProb (C.reach₁ idx.succ v') =
          ∑ e' ∈ S₁, unifProb (C.edgeReach₁ idx e'.1 e'.2.1 e'.2.2) := by
        have hall : unifProb (C.reach₁ idx.succ v') =
            ∑ e' ∈ E₁, unifProb (C.edgeReach₁ idx e'.1 e'.2.1 e'.2.2) := by
          rw [← unifProb_sum_disjoint]
          · refine unifProb_congr fun p => ?_
            rw [C.reach₁_succ]
            constructor
            · rintro ⟨u', a', b', he', hst⟩
              exact ⟨(u', a', b'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩, he'⟩
            · rintro ⟨⟨u', a', b'⟩, hmem, he'⟩
              exact ⟨u', a', b', he', (Finset.mem_filter.mp hmem).2⟩
          · intro e₁ _ e₂ _ hne p
            exact C.edgeReach₁_disjoint idx e₁ e₂ hne p
        have hS1_eq : S₁ =
            E₁.filter (fun e' => 0 < unifProb (C.edgeReach₁ idx e'.1 e'.2.1 e'.2.2)) := by
          ext e'; simp [S₁, E₁]
        rw [hall, hS1_eq, Finset.sum_filter (s := E₁)]
        refine Finset.sum_congr rfl fun e' _ => ?_
        split_ifs with h
        · rfl
        · exact le_antisymm (not_lt.mp h) (unifProb_nonneg _)
      calc C.layerPotSum idx.succ v'
          ≤ ∑ e' ∈ S₁, C.edgePotSum idx e'.1 e'.2.1 e'.2.2 :=
            C.layerPotSum_succ_le_sum_edgePotSum idx v'
        _ ≤ ∑ e' ∈ S₁, R ^ (k + 1) * unifProb (C.edgeReach₁ idx e'.1 e'.2.1 e'.2.2) *
              (2 : ℝ) ^ (C.cb₁ idx.succ v' : ℝ) := by
            refine Finset.sum_le_sum fun e' he' => ?_
            rcases (Finset.mem_filter.mp he').2 with ⟨hst, hpos⟩
            have hstep := C.lemma_multi_pass_pot_vertex_to_edge hη hR idx
              (ih (Nat.le_of_succ_le hk) e'.1) hpos
            simpa only [idx, hst] using hstep
        _ = R ^ (k + 1) * (∑ e' ∈ S₁, unifProb (C.edgeReach₁ idx e'.1 e'.2.1 e'.2.2)) *
              (2 : ℝ) ^ (C.cb₁ idx.succ v' : ℝ) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = R ^ (k + 1) * unifProb (C.reach₁ idx.succ v') * (2 : ℝ) ^ (C.cb₁ idx.succ v' : ℝ) := by
            rw [← hprob₁]
  exact hind i.val (Nat.le_of_lt_succ i.isLt) v'

/-- Edge-level bias-counter overflow event arriving at `v' ∈ V₁` at step `i` (`0 ≤ i < T`):
pass `T₂` is at an active vertex `u` with `proj i u = u'`, traverses an edge `(a', b')` with
`a' ∈ High₂(u)` and `step₁ i u' a' b' = v'`, and `cb₂(u) + Δ > ell_bias₂`. -/
def biasOverflowAt (C : CoupledPasses T V₁ V₂ A X M r_ext η₁ ell_high₂ ell_bias₂)
    (i : Fin T) (v' : V₁) (p : X × (Fin T → A)) : Prop :=
  ∃ u : V₂,
    C.reach₂ i.castSucc u p ∧
    C.edgeReach₁ i (C.proj i.castSucc u) (p.2 i) (M (p.2 i) p.1) p ∧
    C.step₁ i (C.proj i.castSucc u) (p.2 i) (M (p.2 i) p.1) = v' ∧
    C.potEdgeOK i u (p.2 i) (M (p.2 i) p.1) ∧
    C.high₂ i u (p.2 i) ∧
    ell_bias₂ < (C.cb₂ i.castSucc u : ℝ) + (biasDelta (C.labelProb i u (p.2 i) (M (p.2 i) p.1)) : ℝ)

omit [Nonempty A] [Nonempty X] in
theorem biasOverflowAt_iff (C : CoupledPasses T V₁ V₂ A X M r_ext η₁ ell_high₂ ell_bias₂)
    (i : Fin T) (v' : V₁) (p : X × (Fin T → A)) :
    C.biasOverflowAt i v' p ↔
      ∃ u : V₂,
        C.reach₂ i.castSucc u p ∧
        C.edgeReach₁ i (C.proj i.castSucc u) (p.2 i) (M (p.2 i) p.1) p ∧
        C.step₁ i (C.proj i.castSucc u) (p.2 i) (M (p.2 i) p.1) = v' ∧
        C.potEdgeOK i u (p.2 i) (M (p.2 i) p.1) ∧
        C.high₂ i u (p.2 i) ∧
        ell_bias₂ <
          (C.cb₂ i.castSucc u : ℝ) +
            (biasDelta (C.labelProb i u (p.2 i) (M (p.2 i) p.1)) : ℝ) := by
  rfl

/-- **Corollary 1 (`two-pass-potential.tex:180-191`, `cor:edge-potential-exp`) / Corollary 2
(`multi-pass-potential.tex:57-76`, `coro:multi-counter-overflow`)**:
For every step `i < T` and every `v' ∈ V₁` at layer `i + 1`,
`Pr[biasOverflowAt i v'] ≤ R^(i+1) · 2^(cb₁(v') - ell_bias₂ + ell_high₂ + 1) · Pr[v_{j-2} → v']`.
-/
theorem coro_multi_counter_overflow
    (C : CoupledPasses T V₁ V₂ A X M r_ext η₁ ell_high₂ ell_bias₂)
    (hη : η₁ < 1 / 2) {R : ℝ}
    (hR : ((1 / 2 : ℝ) + (2 : ℝ) ^ (-r_ext)) / ((1 / 2 : ℝ) - η₁) ≤ R)
    (i : Fin T) (v' : V₁) :
    unifProb (C.biasOverflowAt i v') ≤
      R ^ (i.val + 1) * (2 : ℝ) ^ ((C.cb₁ i.succ v' : ℝ) - ell_bias₂ + ell_high₂ + 1) *
        unifProb (C.reach₁ i.succ v') := by
  classical
  set S₁ := (Finset.univ : Finset (V₁ × A × ℤˣ)).filter
    (fun e' => C.step₁ i e'.1 e'.2.1 e'.2.2 = v' ∧ 0 < unifProb (C.edgeReach₁ i e'.1 e'.2.1 e'.2.2))
  -- Partition `biasOverflowAt i v'` over `(e' ∈ S₁, u with proj i u = e'.1)`.
  let ovEdge : V₁ × A × ℤˣ → V₂ → X × (Fin T → A) → Prop := fun e' u p =>
    C.reach₂ i.castSucc u p ∧ C.proj i.castSucc u = e'.1 ∧
    p.2 i = e'.2.1 ∧ M e'.2.1 p.1 = e'.2.2 ∧
    C.edgeReach₁ i e'.1 e'.2.1 e'.2.2 p ∧
    C.potEdgeOK i u e'.2.1 e'.2.2 ∧ C.high₂ i u e'.2.1 ∧
    ell_bias₂ < (C.cb₂ i.castSucc u : ℝ) + (biasDelta (C.labelProb i u e'.2.1 e'.2.2) : ℝ)
  have hbound_ov : unifProb (C.biasOverflowAt i v') ≤
      ∑ e' ∈ S₁, ∑ u ∈ Finset.univ.filter (fun u => C.proj i.castSucc u = e'.1),
        unifProb (ovEdge e' u) := by
    set E₁ := (Finset.univ : Finset (V₁ × A × ℤˣ)).filter
      (fun e' => C.step₁ i e'.1 e'.2.1 e'.2.2 = v')
    have hcov : ∀ p, C.biasOverflowAt i v' p →
        ∃ e' ∈ E₁,
          ∃ u ∈ Finset.univ.filter (fun u => C.proj i.castSucc u = e'.1), ovEdge e' u p := by
      rintro p ⟨u, hr2, he1, hst, hok, hh, hov⟩
      refine ⟨(C.proj i.castSucc u, p.2 i, M (p.2 i) p.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩,
        u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
        hr2, rfl, rfl, rfl, he1, hok, hh, hov⟩
    have hall : unifProb (C.biasOverflowAt i v') ≤
        ∑ e' ∈ E₁,
          ∑ u ∈ Finset.univ.filter (fun u => C.proj i.castSucc u = e'.1),
            unifProb (ovEdge e' u) := by
      calc unifProb (C.biasOverflowAt i v')
          ≤ unifProb (fun p => ∃ e' ∈ E₁,
              ∃ u ∈ Finset.univ.filter (fun u => C.proj i.castSucc u = e'.1), ovEdge e' u p) :=
            unifProb_mono hcov
        _ ≤ ∑ e' ∈ E₁,
              unifProb (fun p => ∃ u ∈ Finset.univ.filter (fun u => C.proj i.castSucc u = e'.1),
                ovEdge e' u p) := unifProb_exists_le _ _
        _ ≤ ∑ e' ∈ E₁,
              ∑ u ∈ Finset.univ.filter (fun u => C.proj i.castSucc u = e'.1),
                unifProb (ovEdge e' u) :=
            Finset.sum_le_sum fun e' _ => unifProb_exists_le _ _
    refine hall.trans (le_of_eq ?_)
    have hS1_eq : S₁ = E₁.filter (fun e' => 0 < unifProb (C.edgeReach₁ i e'.1 e'.2.1 e'.2.2)) := by
      ext e'; simp [S₁, E₁]
    rw [hS1_eq, Finset.sum_filter (s := E₁)]
    refine Finset.sum_congr rfl fun e' _ => ?_
    split_ifs with hpos
    · rfl
    · have h0 : unifProb (C.edgeReach₁ i e'.1 e'.2.1 e'.2.2) = 0 :=
        le_antisymm (not_lt.mp hpos) (unifProb_nonneg _)
      refine Finset.sum_eq_zero fun u _ => ?_
      exact le_antisymm ((unifProb_mono fun _ hp => hp.2.2.2.2.1).trans (le_of_eq h0))
        (unifProb_nonneg _)
  -- Markov's inequality on `(e', u)`: `2^(ell_bias₂ - ell_high₂ - 1) * Pr[ovEdge] ≤ Pr * edgePot`.
  set thresh : ℝ := (2 : ℝ) ^ (ell_bias₂ - ell_high₂ - 1)
  have hthresh_pos : 0 < thresh := Real.rpow_pos_of_pos (by norm_num) _
  have hmarkov : ∀ e' ∈ S₁, ∀ u ∈ Finset.univ.filter (fun u => C.proj i.castSucc u = e'.1),
      thresh * unifProb (ovEdge e' u) ≤
        unifProb (fun p : X × (Fin T → A) =>
          C.reach₂ i.castSucc u p ∧ p.2 i = e'.2.1 ∧ M e'.2.1 p.1 = e'.2.2) *
          C.edgePot i u e'.2.1 e'.2.2 := by
    intro e' _ u _
    by_cases hov : 0 < unifProb (ovEdge e' u)
    · rcases (unifProb_pos_iff _).mp hov with ⟨p₀, hr2, _, _, _, _, hok, hh, hgt⟩
      have hu_pos : 0 < unifProb (C.reach₂ i.castSucc u) :=
        (unifProb_pos_iff _).mpr ⟨p₀, hr2⟩
      have hch_le := C.ch₂_le i.castSucc u hu_pos
      have hpot_ge : thresh ≤ C.edgePot i u e'.2.1 e'.2.2 := by
        unfold edgePot vertPot
        simp only [hok, hh, ↓reduceIte]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hprob_le : unifProb (ovEdge e' u) ≤
          unifProb (fun p : X × (Fin T → A) =>
            C.reach₂ i.castSucc u p ∧ p.2 i = e'.2.1 ∧ M e'.2.1 p.1 = e'.2.2) :=
        unifProb_mono fun _ h => ⟨h.1, h.2.2.1, h.2.2.2.1⟩
      rw [mul_comm]
      exact mul_le_mul hprob_le hpot_ge (le_of_lt hthresh_pos) (unifProb_nonneg _)
    · have h0 : unifProb (ovEdge e' u) = 0 := le_antisymm (not_lt.mp hov) (unifProb_nonneg _)
      rw [h0, mul_zero]
      exact mul_nonneg (unifProb_nonneg _) (C.edgePot_nonneg _ _ _ _)
  have hprob₁ : unifProb (C.reach₁ i.succ v') =
      ∑ e' ∈ S₁, unifProb (C.edgeReach₁ i e'.1 e'.2.1 e'.2.2) := by
    set E₁' := (Finset.univ : Finset (V₁ × A × ℤˣ)).filter
      (fun e' => C.step₁ i e'.1 e'.2.1 e'.2.2 = v')
    have hall : unifProb (C.reach₁ i.succ v') =
        ∑ e' ∈ E₁', unifProb (C.edgeReach₁ i e'.1 e'.2.1 e'.2.2) := by
      rw [← unifProb_sum_disjoint]
      · refine unifProb_congr fun p => ?_
        rw [C.reach₁_succ]
        constructor
        · rintro ⟨u', a', b', he', hst⟩
          exact ⟨(u', a', b'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩, he'⟩
        · rintro ⟨⟨u', a', b'⟩, hmem, he'⟩
          exact ⟨u', a', b', he', (Finset.mem_filter.mp hmem).2⟩
      · intro e₁ _ e₂ _ hne p
        exact C.edgeReach₁_disjoint i e₁ e₂ hne p
    have hS1_eq : S₁ = E₁'.filter (fun e' => 0 < unifProb (C.edgeReach₁ i e'.1 e'.2.1 e'.2.2)) := by
      ext e'; simp [S₁, E₁']
    rw [hall, hS1_eq, Finset.sum_filter (s := E₁')]
    refine Finset.sum_congr rfl fun e' _ => ?_
    split_ifs with h
    · rfl
    · exact le_antisymm (not_lt.mp h) (unifProb_nonneg _)
  have hscaled : thresh * unifProb (C.biasOverflowAt i v') ≤
      R ^ (i.val + 1) * unifProb (C.reach₁ i.succ v') * (2 : ℝ) ^ (C.cb₁ i.succ v' : ℝ) := by
    calc thresh * unifProb (C.biasOverflowAt i v')
        ≤ thresh * ∑ e' ∈ S₁, ∑ u ∈ Finset.univ.filter (fun u => C.proj i.castSucc u = e'.1),
            unifProb (ovEdge e' u) := mul_le_mul_of_nonneg_left hbound_ov (le_of_lt hthresh_pos)
      _ = ∑ e' ∈ S₁, ∑ u ∈ Finset.univ.filter (fun u => C.proj i.castSucc u = e'.1),
            thresh * unifProb (ovEdge e' u) := by simp_rw [Finset.mul_sum]
      _ ≤ ∑ e' ∈ S₁, C.edgePotSum i e'.1 e'.2.1 e'.2.2 :=
          Finset.sum_le_sum fun e' he' => Finset.sum_le_sum fun u hu => hmarkov e' he' u hu
      _ ≤ ∑ e' ∈ S₁, R ^ (i.val + 1) * unifProb (C.edgeReach₁ i e'.1 e'.2.1 e'.2.2) *
            (2 : ℝ) ^ (C.cb₁ i.succ v' : ℝ) := by
          refine Finset.sum_le_sum fun e' he' => ?_
          rcases (Finset.mem_filter.mp he').2 with ⟨hst, hpos⟩
          have hv2e := C.lemma_multi_pass_pot_vertex_to_edge hη hR i
            (C.lemma_multi_pass_pot_slow_grow hη hR i.castSucc e'.1) hpos
          simpa only [hst] using hv2e
      _ = R ^ (i.val + 1) * unifProb (C.reach₁ i.succ v') * (2 : ℝ) ^ (C.cb₁ i.succ v' : ℝ) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← hprob₁]
  rw [← le_div_iff₀' hthresh_pos] at hscaled
  refine hscaled.trans (le_of_eq ?_)
  simp only [thresh]
  have hsub : (2 : ℝ) ^ (C.cb₁ i.succ v' : ℝ) / (2 : ℝ) ^ (ell_bias₂ - ell_high₂ - 1) =
      (2 : ℝ) ^ ((C.cb₁ i.succ v' : ℝ) - ell_bias₂ + ell_high₂ + 1) := by
    rw [← Real.rpow_sub (by norm_num)]; congr 1; ring
  rw [mul_div_assoc, hsub]
  ring

end CoupledPasses

/-! ### Explicit Growth Bounds on `R^T` for Two-Pass and Multi-Pass Regimes -/

/-- In the two-pass regime (`r_len ≥ 1`, `T ≤ 2^r_len`, `r_ext ≥ 2 r_len`,
`η₁ ≤ (9 / 8) · 2^(-2 r_len)`), the coupled-pass potential growth factor `R^T` is at most `16`. -/
theorem two_pass_pot_growth_bound {T : ℕ} {r_len r_ext η₁ : ℝ}
    (hr_ge1 : 1 ≤ r_len) (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len)
    (hr_ext : 2 * r_len ≤ r_ext)
    (hη : η₁ ≤ (9 / 8 : ℝ) * (2 : ℝ) ^ (-2 * r_len)) :
    η₁ < 1 / 2 ∧
    let R := ((1 / 2 : ℝ) + (2 : ℝ) ^ (-r_ext)) / ((1 / 2 : ℝ) - η₁)
    R ^ T ≤ 16 := by
  set δ : ℝ := (2 : ℝ) ^ (-2 * r_len)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by norm_num) _
  have hδ_le : δ ≤ 1 / 4 := by
    calc δ ≤ (2 : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 4 := by norm_num
  have hη_lt : η₁ < 1 / 2 := by linarith
  refine ⟨hη_lt, ?_⟩
  set R : ℝ := ((1 / 2 : ℝ) + (2 : ℝ) ^ (-r_ext)) / ((1 / 2 : ℝ) - η₁)
  have h2r_le : (2 : ℝ) ^ (-r_ext) ≤ δ :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hR_nn : 0 ≤ R := div_nonneg (by positivity) (by linarith)
  by_cases hT2 : T ≤ 2
  · have hR_le4 : R ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    calc R ^ T
        ≤ 4 ^ T := pow_le_pow_left₀ hR_nn hR_le4 T
      _ ≤ 4 ^ 2 := pow_le_pow_right₀ (by norm_num) hT2
      _ = 16 := by norm_num
  · have hT3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 3 ≤ T by omega)
    have h2r_ge3 : (3 : ℝ) ≤ (2 : ℝ) ^ r_len := hT3.trans hT
    have hδ_le9 : δ ≤ 1 / 9 := by
      have hsq : (9 : ℝ) ≤ (2 : ℝ) ^ (2 * r_len) := by
        calc (9 : ℝ) = 3 * 3 := by norm_num
          _ ≤ (2 : ℝ) ^ r_len * (2 : ℝ) ^ r_len :=
              mul_le_mul h2r_ge3 h2r_ge3 (by norm_num) (by positivity)
          _ = (2 : ℝ) ^ (2 * r_len) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * r_len) := Real.rpow_pos_of_pos (by norm_num) _
      calc δ = ((2 : ℝ) ^ (2 * r_len))⁻¹ := by
            simp only [δ]
            rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; ring
        _ ≤ 9⁻¹ := inv_anti₀ (by norm_num) hsq
        _ = 1 / 9 := by norm_num
    have hR_le : R ≤ 1 + (23 / 4 : ℝ) * δ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hTδ : (T : ℝ) * δ ≤ 1 / 3 := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ r_len := Real.rpow_pos_of_pos (by norm_num) _
      calc (T : ℝ) * δ
          ≤ (2 : ℝ) ^ r_len * (2 : ℝ) ^ (-2 * r_len) :=
            mul_le_mul_of_nonneg_right hT (le_of_lt hδ_pos)
        _ = ((2 : ℝ) ^ r_len)⁻¹ := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_neg (by norm_num)]
            congr 1; ring
        _ ≤ 3⁻¹ := inv_anti₀ (by norm_num) h2r_ge3
        _ = 1 / 3 := by norm_num
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    calc R ^ T
        ≤ (Real.exp ((23 / 4 : ℝ) * δ)) ^ T :=
          pow_le_pow_left₀ hR_nn
            (hR_le.trans (by linarith [Real.add_one_le_exp ((23 / 4 : ℝ) * δ)])) T
      _ = Real.exp ((T : ℝ) * ((23 / 4 : ℝ) * δ)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (4 * Real.log 2) := Real.exp_le_exp.mpr (by nlinarith)
      _ = (2 : ℝ) ^ (4 : ℝ) := by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      _ = 16 := by norm_num

/-- In the multi-pass regime (`r_len ≥ 1`, `T ≤ 2^r_len`, `r_ext ≥ 4 r_len`,
`η₁ ≤ (1 / 4) · 2^(-2 r_len)`), the coupled-pass potential growth factor `R^T` is at most `2`. -/
theorem multi_pass_pot_growth_bound {T : ℕ} {r_len r_ext η₁ : ℝ}
    (hr_ge1 : 1 ≤ r_len) (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len)
    (hr_ext : 4 * r_len ≤ r_ext)
    (hη : η₁ ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-2 * r_len)) :
    η₁ < 1 / 2 ∧
    let R := ((1 / 2 : ℝ) + (2 : ℝ) ^ (-r_ext)) / ((1 / 2 : ℝ) - η₁)
    R ^ T ≤ 2 := by
  set δ : ℝ := (2 : ℝ) ^ (-2 * r_len)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by norm_num) _
  have hδ_le : δ ≤ 1 / 4 := by
    calc δ ≤ (2 : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 4 := by norm_num
  have hη_lt : η₁ < 1 / 2 := by linarith
  refine ⟨hη_lt, ?_⟩
  set R : ℝ := ((1 / 2 : ℝ) + (2 : ℝ) ^ (-r_ext)) / ((1 / 2 : ℝ) - η₁)
  have h2r_le : (2 : ℝ) ^ (-r_ext) ≤ (1 / 4 : ℝ) * δ := by
    calc (2 : ℝ) ^ (-r_ext)
        ≤ (2 : ℝ) ^ (-4 * r_len) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ (-2 * r_len) * (2 : ℝ) ^ (-2 * r_len) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (1 / 4 : ℝ) * δ := mul_le_mul_of_nonneg_right hδ_le (le_of_lt hδ_pos)
  have hR_le : R ≤ 1 + (8 / 7 : ℝ) * δ := by
    have hden_pos : (0 : ℝ) < (1 / 2 : ℝ) - η₁ := by linarith
    rw [div_le_iff₀ hden_pos]
    -- `(1/2 + δ/4) ≤ (1 + (8/7) δ) * (1/2 - δ/4) = 1/2 + (9/28) δ - (2/7) δ²`.
    -- For `δ ≤ 1/4`, `(9/28) - (2/7) δ ≥ 9/28 - 1/14 = 7/28 = 1/4`!
    nlinarith
  have hTδ : (T : ℝ) * δ ≤ 1 / 2 := by
    calc (T : ℝ) * δ
        ≤ (2 : ℝ) ^ r_len * (2 : ℝ) ^ (-2 * r_len) :=
          mul_le_mul_of_nonneg_right hT (le_of_lt hδ_pos)
      _ = (2 : ℝ) ^ (-r_len) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  have hR_nn : 0 ≤ R := div_nonneg (by positivity) (by linarith)
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  calc R ^ T
      ≤ (Real.exp ((8 / 7 : ℝ) * δ)) ^ T :=
        pow_le_pow_left₀ hR_nn (hR_le.trans (by linarith [Real.add_one_le_exp ((8 / 7 : ℝ) * δ)])) T
    _ = Real.exp ((T : ℝ) * ((8 / 7 : ℝ) * δ)) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by nlinarith)
    _ = 2 := Real.exp_log (by norm_num)

end Papers.arxiv_2310_08070

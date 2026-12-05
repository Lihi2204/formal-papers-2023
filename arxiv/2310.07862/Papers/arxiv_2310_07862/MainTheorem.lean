module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Zihan Tan, "An
   $\tilde\Omega\big(\sqrt{\log |T|}\big)$ Lower Bound for Steiner Point Removal",
   arXiv:2310.07862, https://arxiv.org/abs/2310.07862. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07862.DirPaths
public import Papers.arxiv_2310_07862.PendantGraph
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Papers.arxiv_2310_07862.Covering
import Papers.arxiv_2310_07862.CubicHighGirth
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Lower Bound Theorems for Steiner Point Removal (`arXiv:2310.07862`)

This module proves the main results of Yu Chen and Zihan Tan,
*"An $\tilde\Omega\big(\sqrt{\log |T|}\big)$ Lower Bound for Steiner Point Removal"*
(`arXiv:2310.07862`, `main.tex`):

- `paramM`, `paramS`, `thresholdK`: exact parameter choices `M = ⌊√(log₂ k · log₂ log₂ k)⌋`
  (`main.tex:245`) and `S = ⌊10 · log₂ log₂ k⌋` (`main.tex:391`), with explicit threshold
  `thresholdK = 2 ^ (2 ^ 26)`.
- `lem_main_edist` and `lem_main`: **Lemma 1** (`\label{lem: main}`, `main.tex:259-263`), proving
  that for any graph `H` on `T` with `|E(H)| ≤ |E(G)|` and edge lengths dominating `dist_G`, some
  terminal pair `(t, t')` satisfies
  `dist_H(t, t') ≥ (1 / 300) * √(log₂ k / log₂ log₂ k) * dist_G(t, t')`.
- `thm_main`: **Theorem 1** (`\label{thm: main}`, `main.tex:166-169`), proving that for every
  integer `k ≥ thresholdK` (both even and odd), there exists a connected positively weighted graph
  `(G, wG)` and a `k`-element terminal subset `T ⊆ V(G)` such that every SPR solution `(H, wH)` of
  stretch `α` satisfies `(1 / 300) * √(log₂ k / log₂ log₂ k) ≤ α`.
- `obs_dir_cover_counterexample`: witness showing that under the directed path convention of
  Observation 6 (`k · 3 · 2^{S-1}` paths), a single path in `𝒬` can cover strictly more than
  `(log₂ k) / 100` directed length-`S` paths (requiring the sharp factor-`2` bound of
  `card_coveredDirPaths_le`).
- `not_exists_cubic_of_odd`: parity lemma showing no `3`-regular graph exists on an odd number of
  vertices, motivating the single extra pendant terminal for odd `k`.
-/

public section

namespace Papers.arxiv_2310_07862

open SimpleGraph

section Parameters

/-- Parameter `M(k) = ⌊√(log₂ k · log₂ log₂ k)⌋` from `main.tex:245`. -/
noncomputable def paramM (k : ℕ) : ℕ :=
  Nat.floor (Real.sqrt (Real.logb 2 (k : ℝ) * Real.logb 2 (Real.logb 2 (k : ℝ))))

/-- Parameter `S(k) = ⌊10 · log₂ log₂ k⌋` from `main.tex:391`. -/
noncomputable def paramS (k : ℕ) : ℕ :=
  Nat.floor (10 * Real.logb 2 (Real.logb 2 (k : ℝ)))

/-- Explicit threshold `K₀ = ⌈2 ^ (2 ^ 26)⌉ = 2 ^ (2 ^ 26)` above which all asymptotic
inequalities hold. Defined via `Nat.ceil` of a real power so the kernel never evaluates a
67-million-bit `Nat` literal. -/
noncomputable def thresholdK : ℕ := Nat.ceil ((2 : ℝ) ^ (2 ^ 26 : ℝ))

/-- Elementary exponential-vs-linear bound: `1000000 * x ≤ 2 ^ x` for all `x ≥ 26`. -/
private lemma mul_le_two_rpow_of_twentysix_le {x : ℝ} (hx : 26 ≤ x) :
    1000000 * x ≤ (2 : ℝ) ^ x := by
  have hnat : ∀ n : ℕ, 26 ≤ n → 1000000 * (n + 1) ≤ 2 ^ n := by
    intro n hn
    obtain ⟨d, rfl⟩ : ∃ d, n = 26 + d := ⟨n - 26, by omega⟩
    induction d with
    | zero => norm_num
    | succ d ih =>
      have h1 : 1000000 * (26 + d + 1) ≤ 2 ^ (26 + d) := ih (by omega)
      have h2 : 1000000 ≤ 2 ^ (26 + d) := by omega
      rw [show 26 + (d + 1) = (26 + d) + 1 by omega, pow_succ]
      omega
  let n : ℕ := Nat.floor x
  have hn26 : 26 ≤ n := Nat.le_floor hx
  have hxn : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxlt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hpow : ((2 ^ n : ℕ) : ℝ) ≤ (2 : ℝ) ^ x := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hxn
  have hnatR : 1000000 * ((n : ℝ) + 1) ≤ ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast hnat n hn26
  linarith

/-- Every `k ≥ thresholdK` satisfies `16 ≤ k`. -/
theorem sixteen_le_of_thresholdK_le {k : ℕ} (hk : thresholdK ≤ k) : 16 ≤ k := by
  have h1 : (16 : ℝ) ≤ (2 : ℝ) ^ (2 ^ 26 : ℝ) := by
    calc (16 : ℝ) = (2 : ℝ) ^ ((4 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_num
      _ ≤ (2 : ℝ) ^ (2 ^ 26 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2 : (2 : ℝ) ^ (2 ^ 26 : ℝ) ≤ (k : ℝ) := Nat.ceil_le.mp hk
  exact_mod_cast h1.trans h2

/-- Every `k ≥ thresholdK` satisfies `2 ≤ k`. -/
theorem two_le_of_thresholdK_le {k : ℕ} (hk : thresholdK ≤ k) : 2 ≤ k := by
  have := sixteen_le_of_thresholdK_le hk; omega

/-- Bundled numeric inequalities for all integers `k ≥ thresholdK`. -/
private structure ParamBounds (k : ℕ) : Prop where
  hk_pos : (0 : ℝ) < (k : ℝ)
  hL_ge : (2 ^ 26 : ℝ) ≤ Real.logb 2 (k : ℝ)
  hℓ_ge : (26 : ℝ) ≤ Real.logb 2 (Real.logb 2 (k : ℝ))
  hℓ_le_L : 1000000 * Real.logb 2 (Real.logb 2 (k : ℝ)) ≤ Real.logb 2 (k : ℝ)
  hM_ge_one : 1 ≤ paramM k
  hM_le_L : (paramM k : ℝ) ≤ Real.logb 2 (k : ℝ) / 1000
  hM_ge_half : Real.sqrt (Real.logb 2 (k : ℝ) * Real.logb 2 (Real.logb 2 (k : ℝ))) / 2 ≤
    (paramM k : ℝ)
  hS_ge_one : 1 ≤ paramS k
  hS_le_ℓ : (paramS k : ℝ) ≤ 10 * Real.logb 2 (Real.logb 2 (k : ℝ))
  h4S_le_M : 4 * paramS k ≤ paramM k
  hL_le_powS : Real.logb 2 (k : ℝ) ≤ ((2 ^ (paramS k - 1) : ℕ) : ℝ)
  h100R_le_powS : 100 * Nat.floor (Real.logb 2 (k : ℝ) / 100) ≤ 2 ^ (paramS k - 1)
  hg_ge_3 : 3 ≤ Nat.ceil (Real.logb 2 (k : ℝ) / 10)
  hg_le_n : Nat.ceil (Real.logb 2 (k : ℝ) / 10) ≤ k / 2
  hES : 3 * 2 ^ (Nat.ceil (Real.logb 2 (k : ℝ) / 10) - 1) ≤ k / 2
  hM_add_R_lt_g : paramM k + Nat.floor (Real.logb 2 (k : ℝ) / 100) <
    Nat.ceil (Real.logb 2 (k : ℝ) / 10)
  h2M_lt_g : 2 * paramM k < Nat.ceil (Real.logb 2 (k : ℝ) / 10)
  hg_sub_3M : Real.logb 2 (k : ℝ) / 100 ≤
    ((Nat.ceil (Real.logb 2 (k : ℝ) / 10) : ℕ) : ℝ) - 3 * (paramM k : ℝ)

private lemma paramBounds_of_ge {k : ℕ} (hk : thresholdK ≤ k) : ParamBounds k := by
  have hk_ge_16 : 16 ≤ k := sixteen_le_of_thresholdK_le hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set L : ℝ := Real.logb 2 (k : ℝ) with hL_def
  set ℓ : ℝ := Real.logb 2 L with hℓ_def
  have hL_ge : (2 ^ 26 : ℝ) ≤ L := by
    rw [hL_def, Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hk_pos]
    exact Nat.ceil_le.mp hk
  have hL_pos : 0 < L := by linarith [show (0 : ℝ) < 2 ^ 26 by norm_num]
  have hℓ_ge : (26 : ℝ) ≤ ℓ := by
    rw [hℓ_def, Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hL_pos]
    have h26 : (2 : ℝ) ^ (26 : ℝ) = (2 ^ 26 : ℝ) := by
      rw [show (26 : ℝ) = ((26 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h26]
    exact hL_ge
  have hℓ_pos : 0 < ℓ := by linarith
  have htwo_pow_ℓ : (2 : ℝ) ^ ℓ = L :=
    Real.rpow_logb (by norm_num) (by norm_num) hL_pos
  have hℓ_le_L : 1000000 * ℓ ≤ L := by
    rw [← htwo_pow_ℓ]
    exact mul_le_two_rpow_of_twentysix_le hℓ_ge
  have hsqrt_le : Real.sqrt (L * ℓ) ≤ L / 1000 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith only [hL_pos, hℓ_pos, hℓ_le_L]
  have hsqrt_ge : (4000 : ℝ) ≤ Real.sqrt (L * ℓ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith only [hL_ge, hℓ_ge, show (2 ^ 26 : ℝ) = 67108864 by norm_num]
  have hM_def : paramM k = Nat.floor (Real.sqrt (L * ℓ)) := rfl
  have hS_def : paramS k = Nat.floor (10 * ℓ) := rfl
  have hM_le_sqrt : (paramM k : ℝ) ≤ Real.sqrt (L * ℓ) := by
    rw [hM_def]; exact Nat.floor_le (Real.sqrt_nonneg _)
  have hM_gt_sqrt : Real.sqrt (L * ℓ) - 1 < (paramM k : ℝ) := by
    rw [hM_def]
    have := Nat.lt_floor_add_one (Real.sqrt (L * ℓ))
    linarith
  have hM_le_L : (paramM k : ℝ) ≤ L / 1000 := hM_le_sqrt.trans hsqrt_le
  have hM_ge_4000 : 4000 ≤ paramM k := by
    rw [hM_def]; exact Nat.le_floor hsqrt_ge
  have hM_ge_one : 1 ≤ paramM k := by omega
  have hM_ge_half : Real.sqrt (L * ℓ) / 2 ≤ (paramM k : ℝ) := by linarith
  have hS_ge_200 : 200 ≤ paramS k := by
    rw [hS_def]; exact Nat.le_floor (by norm_num; linarith)
  have hS_ge_one : 1 ≤ paramS k := by omega
  have hS_le_ℓ : (paramS k : ℝ) ≤ 10 * ℓ := by
    rw [hS_def]; exact Nat.floor_le (by positivity)
  have hS_gt_ℓ : 10 * ℓ - 1 < (paramS k : ℝ) := by
    rw [hS_def]
    have := Nat.lt_floor_add_one (10 * ℓ)
    linarith
  have h4S_le_M : 4 * paramS k ≤ paramM k := by
    have h40ℓ : 40 * ℓ ≤ Real.sqrt (L * ℓ) / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      rw [Real.le_sqrt (by positivity) (by positivity)]
      nlinarith only [hL_pos, hℓ_pos, hℓ_le_L]
    have hreal : (4 * paramS k : ℝ) ≤ (paramM k : ℝ) := by linarith
    exact_mod_cast hreal
  have hL_le_powS : L ≤ ((2 ^ (paramS k - 1) : ℕ) : ℝ) := by
    have hS1 : ℓ ≤ ((paramS k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hS_ge_one, Nat.cast_one]
      linarith
    rw [← htwo_pow_ℓ, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hS1
  have h100R_le_powS : 100 * Nat.floor (L / 100) ≤ 2 ^ (paramS k - 1) := by
    have hR : (Nat.floor (L / 100) : ℝ) ≤ L / 100 := Nat.floor_le (by positivity)
    have hreal : ((100 * Nat.floor (L / 100) : ℕ) : ℝ) ≤
        ((2 ^ (paramS k - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith
    exact_mod_cast hreal
  set g : ℕ := Nat.ceil (L / 10) with hg_def
  have hg_ge_L : L / 10 ≤ (g : ℝ) := Nat.le_ceil (L / 10)
  have hg_ge_3 : 3 ≤ g := by
    have hreal : (3 : ℝ) ≤ (g : ℝ) := by linarith [show (2 ^ 26 : ℝ) = 67108864 by norm_num]
    exact_mod_cast hreal
  have hg1_le_L5 : ((g - 1 : ℕ) : ℝ) ≤ L / 5 := by
    have hceil_lt : (g : ℝ) < L / 10 + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]
    linarith [show (2 ^ 26 : ℝ) = 67108864 by norm_num]
  have h8pow_le_k : 8 * 2 ^ (g - 1) ≤ k := by
    have h2L : (2 : ℝ) ^ L = (k : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hk_pos
    have hpow_le : (2 : ℝ) ^ ((g - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (L / 5) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hg1_le_L5
    have h8_le : (8 : ℝ) ≤ (2 : ℝ) ^ (4 * L / 5) := by
      have h3 : (3 : ℝ) ≤ 4 * L / 5 := by linarith [show (2 ^ 26 : ℝ) = 67108864 by norm_num]
      calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
        _ ≤ (2 : ℝ) ^ (4 * L / 5) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
    have hmul : (8 : ℝ) * (2 : ℝ) ^ ((g - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
      calc (8 : ℝ) * (2 : ℝ) ^ ((g - 1 : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ (4 * L / 5) * (2 : ℝ) ^ (L / 5) :=
            mul_le_mul h8_le hpow_le (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (4 * L / 5 + L / 5) :=
            (Real.rpow_add (by norm_num : (0 : ℝ) < 2) (4 * L / 5) (L / 5)).symm
        _ = (2 : ℝ) ^ L := by ring_nf
        _ = (k : ℝ) := h2L
    rw [Real.rpow_natCast] at hmul
    exact_mod_cast hmul
  have hES : 3 * 2 ^ (g - 1) ≤ k / 2 := by
    have hpos : 1 ≤ 2 ^ (g - 1) := Nat.one_le_two_pow
    omega
  have hg_le_n : g ≤ k / 2 := by
    have hlin : g - 1 ≤ 2 ^ (g - 1) := Nat.le_of_lt (Nat.lt_two_pow_self)
    have hpos : 1 ≤ 2 ^ (g - 1) := Nat.one_le_two_pow
    omega
  have hM_add_R_lt_g : paramM k + Nat.floor (L / 100) < g := by
    have hR : (Nat.floor (L / 100) : ℝ) ≤ L / 100 := Nat.floor_le (by positivity)
    have hreal : ((paramM k + Nat.floor (L / 100) : ℕ) : ℝ) < (g : ℝ) := by
      push_cast; linarith
    exact_mod_cast hreal
  have h2M_lt_g : 2 * paramM k < g := by
    have hreal : ((2 * paramM k : ℕ) : ℝ) < (g : ℝ) := by push_cast; linarith
    exact_mod_cast hreal
  have hg_sub_3M : L / 100 ≤ (g : ℝ) - 3 * (paramM k : ℝ) := by linarith
  exact
    { hk_pos := hk_pos
      hL_ge := hL_ge
      hℓ_ge := hℓ_ge
      hℓ_le_L := hℓ_le_L
      hM_ge_one := hM_ge_one
      hM_le_L := hM_le_L
      hM_ge_half := hM_ge_half
      hS_ge_one := hS_ge_one
      hS_le_ℓ := hS_le_ℓ
      h4S_le_M := h4S_le_M
      hL_le_powS := hL_le_powS
      h100R_le_powS := h100R_le_powS
      hg_ge_3 := hg_ge_3
      hg_le_n := hg_le_n
      hES := hES
      hM_add_R_lt_g := hM_add_R_lt_g
      h2M_lt_g := h2M_lt_g
      hg_sub_3M := hg_sub_3M }

/-- Attachment map sending `Fin k` onto `Fin (2 * (k / 2))`: identity for even `k`, and mapping
the single last terminal to vertex `0` for odd `k`. -/
def hardAttach (k : ℕ) (hk : 2 ≤ k) (i : Fin k) : Fin (2 * (k / 2)) :=
  if h : i.val < 2 * (k / 2) then ⟨i.val, h⟩ else ⟨0, by omega⟩

/-- For indices `u < 2 * (k / 2)`, `hardAttach` maps terminal `u` to vertex `u` itself. -/
theorem hardAttach_lt {k : ℕ} (hk : 2 ≤ k) (u : Fin (2 * (k / 2))) :
    hardAttach k hk ⟨u.val, by omega⟩ = u := by
  simp [hardAttach, u.isLt]

end Parameters

section MainLemmas

private lemma walkLength_copy {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ)
    {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    SimpleGraph.walkLength w (p.copy hu hv) = SimpleGraph.walkLength w p := by
  simp [SimpleGraph.walkLength]

private lemma walkLength_reverse {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ)
    {u v : V} (p : G.Walk u v) :
    SimpleGraph.walkLength w p.reverse = SimpleGraph.walkLength w p := by
  simp [SimpleGraph.walkLength, Walk.edges_reverse]

/-- **Lemma 1 (`\label{lem: main}`, `main.tex:259-263`, extended-real form)**:
for any `k ≥ thresholdK`, any connected `3`-regular graph `G'` on `k' = 2 * (k / 2)` vertices with
girth at least `⌈(log₂ k) / 10⌉`, letting `(G, wG, T)` be the pendant-terminal instance
(`pendantGraph G' (hardAttach k _)`, `pendantWeight (paramM k)`, `terminalSet _ (Fin k)`), for
EVERY graph `H` on `T` with nonnegative edge weights `wH` such that:
1. `H.edgeSet.ncard ≤ G.edgeSet.ncard`; and
2. every edge `(t, t')` in `H` has `wH s(t, t') ≥ dist_G(t, t')`,
there exist terminals `t, t' ∈ T` with `t ≠ t'` such that
`((1 / 300) * √(log₂ k / log₂ log₂ k) * dist_G(t, t') : EReal)` is at most
`weightedEDist H wH t t'`. -/
theorem lem_main_edist {k : ℕ} (hk : thresholdK ≤ k)
    (G' : SimpleGraph (Fin (2 * (k / 2)))) [DecidableRel G'.Adj]
    (hconn' : G'.Connected) (hreg' : G'.IsRegularOfDegree 3)
    (hgir' : (Nat.ceil (Real.logb 2 (k : ℝ) / 10) : ℕ∞) ≤ G'.egirth)
    (H : SimpleGraph (terminalSet (Fin (2 * (k / 2))) (Fin k)))
    (wH : Sym2 (terminalSet (Fin (2 * (k / 2))) (Fin k)) → ℝ)
    (hwH : ∀ ⦃a b⦄, H.Adj a b → 0 ≤ wH s(a, b))
    (hEdges : H.edgeSet.ncard ≤
      (pendantGraph G' (hardAttach k (two_le_of_thresholdK_le hk))).edgeSet.ncard)
    (hLen : ∀ ⦃a b⦄, H.Adj a b →
      SimpleGraph.vertexDist (pendantGraph G' (hardAttach k (two_le_of_thresholdK_le hk)))
        (pendantWeight (paramM k : ℝ)) a.val b.val ≤ wH s(a, b)) :
    ∃ t t' : terminalSet (Fin (2 * (k / 2))) (Fin k),
      t ≠ t' ∧
      (((1 / 300 : ℝ) *
        Real.sqrt (Real.logb 2 (k : ℝ) / Real.logb 2 (Real.logb 2 (k : ℝ))) *
        SimpleGraph.vertexDist (pendantGraph G' (hardAttach k (two_le_of_thresholdK_le hk)))
          (pendantWeight (paramM k : ℝ)) t.val t'.val : ℝ) : EReal) ≤
        weightedEDist H wH t t' := by
  classical
  have pb := paramBounds_of_ge hk
  have hk2 : 2 ≤ k := two_le_of_thresholdK_le hk
  let attach := hardAttach k hk2
  let k' : ℕ := 2 * (k / 2)
  let M : ℕ := paramM k
  let S : ℕ := paramS k
  let L : ℝ := Real.logb 2 (k : ℝ)
  let ℓ : ℝ := Real.logb 2 L
  let g : ℕ := Nat.ceil (L / 10)
  let R_max : ℕ := Nat.floor (L / 100)
  let G := pendantGraph G' attach
  let wG : Sym2 (Fin k' ⊕ Fin k) → ℝ := pendantWeight (M : ℝ)
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hwG_nn := pendantWeight_nonneg G' attach hM_nn
  have hGconn : G.Connected := pendantGraph_connected attach hconn'
  -- Edge count bound `H.edgeSet.ncard ≤ 4 * k'`.
  have hGedges : G.edgeSet.ncard ≤ 4 * k' := by
    have h1 := ncard_edgeSet_pendantGraph G' attach
    have h2 := two_mul_ncard_edgeSet_of_isRegularOfDegree hreg'
    simp only [Fintype.card_fin, Nat.card_eq_fintype_card] at h1 h2
    have hk'_ge2 : 2 ≤ k' := by
      have := sixteen_le_of_thresholdK_le hk
      dsimp only [k']; omega
    dsimp only [G, k'] at h1 h2 ⊢
    omega
  have hHedges : H.edgeSet.ncard ≤ 4 * k' := hEdges.trans hGedges
  -- For each edge `e ∈ H.edgeSet`, choose a canonical shortest interior path `q'_e` in `G'` and
  -- corresponding shortest `G`-walk `Q_e` between `e.out.1` and `e.out.2`.
  have hchoose_edge : ∀ (e : H.edgeSet),
      let a := e.val.out.1
      let b := e.val.out.2
      let ta := (terminalEquiv (Fin k') (Fin k)).symm a
      let tb := (terminalEquiv (Fin k') (Fin k)).symm b
      ∃ (q' : G'.Walk (attach ta) (attach tb)),
        q'.IsPath ∧
        q'.length = G'.dist (attach ta) (attach tb) ∧
        let h₁ : G.Adj (.inr ta) (.inl (attach ta)) :=
          (pendantGraph_adj_inr_inl G' attach ta (attach ta)).mpr rfl
        let h₂ : G.Adj (.inl (attach tb)) (.inr tb) :=
          (pendantGraph_adj_inl_inr G' attach (attach tb) tb).mpr rfl
        let Q : G.Walk (.inr ta) (.inr tb) :=
          Walk.cons h₁ ((q'.map (pendantInlHom G' attach)).concat h₂)
        SimpleGraph.walkLength wG Q = SimpleGraph.vertexDist G wG (.inr ta) (.inr tb) ∧
        ∀ e' : Sym2 (Fin k'), Sym2.map Sum.inl e' ∈ Q.edges ↔ e' ∈ q'.edges := by
    intro e
    have hadj_out : H.Adj e.val.out.1 e.val.out.2 := by
      have hmem : s(e.val.out.1, e.val.out.2) ∈ H.edgeSet := by
        have hout : s(e.val.out.1, e.val.out.2) = e.val := Quot.out_eq e.val
        rw [hout]; exact e.property
      exact H.mem_edgeSet.mp hmem
    have hne_out : e.val.out.1 ≠ e.val.out.2 := H.ne_of_adj hadj_out
    have hne_t : (terminalEquiv (Fin k') (Fin k)).symm e.val.out.1 ≠
        (terminalEquiv (Fin k') (Fin k)).symm e.val.out.2 :=
      fun h ↦ hne_out ((terminalEquiv (Fin k') (Fin k)).symm.injective h)
    obtain ⟨q', hqp, hql, hQw, hQe⟩ := exists_shortest_terminal_walk attach hM_nn hne_t (hconn' _ _)
    refine ⟨q', hqp, hql, hQw, fun e' ↦ ?_⟩
    induction e' using Sym2.ind with
    | _ u v => exact hQe u v
  let qObj : H.edgeSet → SimplePathObj G' := fun e ↦
    ⟨_, _, (hchoose_edge e).choose, (hchoose_edge e).choose_spec.1⟩
  -- Define `geo a b : G.Walk a.val b.val` symmetrically along `e = s(a, b)`.
  have hval_eq : ∀ x : terminalSet (Fin k') (Fin k),
      x.val = Sum.inr ((terminalEquiv (Fin k') (Fin k)).symm x) := by
    intro x
    have := (terminalEquiv (Fin k') (Fin k)).apply_symm_apply x
    rw [← terminalEquiv_apply_val (Fin k') (Fin k)]
    exact congrArg Subtype.val this.symm
  let geo : ∀ a b : terminalSet (Fin k') (Fin k), G.Walk a.val b.val := fun a b ↦
    if hadj : H.Adj a b then
      let e : H.edgeSet := ⟨s(a, b), H.mem_edgeSet.mpr hadj⟩
      let q' := (hchoose_edge e).choose
      let h₁ : G.Adj (.inr ((terminalEquiv (Fin k') (Fin k)).symm e.val.out.1))
          (.inl (attach ((terminalEquiv (Fin k') (Fin k)).symm e.val.out.1))) :=
        (pendantGraph_adj_inr_inl G' attach _ _).mpr rfl
      let h₂ : G.Adj (.inl (attach ((terminalEquiv (Fin k') (Fin k)).symm e.val.out.2)))
          (.inr ((terminalEquiv (Fin k') (Fin k)).symm e.val.out.2)) :=
        (pendantGraph_adj_inl_inr G' attach _ _).mpr rfl
      let Q : G.Walk e.val.out.1.val e.val.out.2.val :=
        (Walk.cons h₁ ((q'.map (pendantInlHom G' attach)).concat h₂)).copy
          (hval_eq e.val.out.1).symm (hval_eq e.val.out.2).symm
      if hdir : a = e.val.out.1 ∧ b = e.val.out.2 then
        Q.copy (congrArg Subtype.val hdir.1.symm) (congrArg Subtype.val hdir.2.symm)
      else
        have hrev : a = e.val.out.2 ∧ b = e.val.out.1 := by
          have hout : s(e.val.out.1, e.val.out.2) = s(a, b) := Quot.out_eq s(a, b)
          rcases Sym2.eq_iff.mp hout.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd ⟨h1, h2⟩ hdir
          · exact ⟨h1, h2⟩
        Q.reverse.copy (congrArg Subtype.val hrev.1.symm) (congrArg Subtype.val hrev.2.symm)
    else
      (hGconn a.val b.val).some
  have hgeo_len : ∀ ⦃a b : terminalSet (Fin k') (Fin k)⦄, H.Adj a b →
      SimpleGraph.walkLength wG (geo a b) = SimpleGraph.vertexDist G wG a.val b.val := by
    intro a b hadj
    simp only [geo, hadj, ↓reduceDIte]
    set e : H.edgeSet := ⟨s(a, b), H.mem_edgeSet.mpr hadj⟩
    have hspec := (hchoose_edge e).choose_spec.2.2.1
    split_ifs with hdir
    · rcases hdir with ⟨ha, hb⟩
      rw [walkLength_copy, walkLength_copy, hspec, ← hval_eq e.val.out.1, ← hval_eq e.val.out.2]
      exact congrArg₂ (SimpleGraph.vertexDist G wG)
        (congrArg Subtype.val ha.symm) (congrArg Subtype.val hb.symm)
    · have hout : s(e.val.out.1, e.val.out.2) = s(a, b) := Quot.out_eq s(a, b)
      have hrev : a = e.val.out.2 ∧ b = e.val.out.1 := by
        rcases Sym2.eq_iff.mp hout.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd ⟨h1, h2⟩ hdir
        · exact ⟨h1, h2⟩
      rw [walkLength_copy, walkLength_reverse, walkLength_copy, hspec,
        ← hval_eq e.val.out.1, ← hval_eq e.val.out.2, ← hrev.1, ← hrev.2,
        SimpleGraph.vertexDist_comm]
  have hgeo_edge : ∀ ⦃a b : terminalSet (Fin k') (Fin k)⦄ (hadj : H.Adj a b) (e' : Sym2 (Fin k')),
      Sym2.map Sum.inl e' ∈ (geo a b).edges ↔
        e' ∈ (qObj ⟨s(a, b), H.mem_edgeSet.mpr hadj⟩).walk.edges := by
    intro a b hadj e'
    simp only [geo, hadj, ↓reduceDIte]
    set e : H.edgeSet := ⟨s(a, b), H.mem_edgeSet.mpr hadj⟩
    have hspec := (hchoose_edge e).choose_spec.2.2.2 e'
    split_ifs with hdir
    · rw [Walk.edges_copy, Walk.edges_copy]
      exact hspec
    · rw [Walk.edges_copy, Walk.edges_reverse, List.mem_reverse, Walk.edges_copy]
      exact hspec
  -- Build the collection `𝒬` of interior paths of short edges of `H`.
  let shortEdges : Finset H.edgeSet :=
    Finset.univ.filter fun e ↦
      SimpleGraph.vertexDist G wG e.val.out.1.val e.val.out.2.val ≤ L / 100
  let 𝒬 : Finset (SimplePathObj G') := shortEdges.image qObj
  have h𝒬_card : 𝒬.card ≤ 4 * k' := by
    calc 𝒬.card ≤ shortEdges.card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset H.edgeSet).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = H.edgeSet.ncard := by
          rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      _ ≤ 4 * k' := hHedges
  have h𝒬_len : ∀ Q ∈ 𝒬, Q.walk.length ≤ R_max := by
    intro Q hQ
    rw [Finset.mem_image] at hQ
    obtain ⟨e, he, rfl⟩ := hQ
    have hshort : SimpleGraph.vertexDist G wG e.val.out.1.val e.val.out.2.val ≤ L / 100 :=
      (Finset.mem_filter.mp he).2
    have hadj_out : H.Adj e.val.out.1 e.val.out.2 := by
      have : s(e.val.out.1, e.val.out.2) ∈ H.edgeSet := by
        have hout : s(e.val.out.1, e.val.out.2) = e.val := Quot.out_eq e.val
        rw [hout]; exact e.property
      exact H.mem_edgeSet.mp this
    have hne_t : (terminalEquiv (Fin k') (Fin k)).symm e.val.out.1 ≠
        (terminalEquiv (Fin k') (Fin k)).symm e.val.out.2 :=
      fun h ↦ H.ne_of_adj hadj_out ((terminalEquiv (Fin k') (Fin k)).symm.injective h)
    have hdist_eq := vertexDist_pendantGraph_inr_inr attach hM_nn hne_t (hconn' _ _)
    rw [← hval_eq e.val.out.1, ← hval_eq e.val.out.2] at hdist_eq
    have hqlen : (qObj e).walk.length = G'.dist _ _ := (hchoose_edge e).choose_spec.2.1
    have hreal : ((qObj e).walk.length : ℝ) ≤ L / 100 := by
      rw [hqlen]; linarith
    exact Nat.le_floor hreal
  -- Apply Lemma 2 (`lem_cover`) to find a hard length-`M` path `P : DirPath G' M`.
  have hfrac : 𝒬.card * (2 * R_max) * 10 ≤ Fintype.card (Fin k') * 3 * 2 ^ (S - 1) := by
    simp only [Fintype.card_fin]
    have h1 : 𝒬.card * (2 * R_max) * 10 ≤ (4 * k') * (2 * R_max) * 10 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h𝒬_card)
    have h2 : (4 * k') * (2 * R_max) * 10 = 80 * k' * R_max := by ring
    have h3 : 80 * k' * R_max ≤ k' * 3 * (100 * R_max) := by nlinarith
    have h4 : k' * 3 * (100 * R_max) ≤ k' * 3 * 2 ^ (S - 1) :=
      Nat.mul_le_mul_left _ pb.h100R_le_powS
    omega
  have hgir_MR : ((M + R_max : ℕ) : ℕ∞) < G'.egirth :=
    lt_of_lt_of_le (Nat.cast_lt.mpr pb.hM_add_R_lt_g) hgir'
  have hk'_ge1 : 1 ≤ Fintype.card (Fin k') := by
    simp only [Fintype.card_fin, k']
    have : 2 ≤ k := hk2
    omega
  obtain ⟨P, hP_cov⟩ := lem_cover hreg' hk'_ge1 pb.hS_ge_one (by have := pb.h4S_le_M; omega)
    𝒬 h𝒬_len hgir_MR hfrac
  -- Endpoints of `P` and their terminals `t_u, t_v`.
  let u : Fin k' := P.verts 0
  let v : Fin k' := P.verts (Fin.last M)
  let tu : Fin k := ⟨u.val, by have := u.isLt; dsimp only [k'] at this; omega⟩
  let tv : Fin k := ⟨v.val, by have := v.isLt; dsimp only [k'] at this; omega⟩
  have hatu : attach tu = u := hardAttach_lt hk2 u
  have hatv : attach tv = v := hardAttach_lt hk2 v
  have huv_ne : u ≠ v := by
    have hgirM : (M : ℕ∞) < G'.egirth :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (by have := pb.h2M_lt_g; omega)) hgir'
    intro heq
    have h0last := P.injective_verts_of_lt_egirth hgirM heq
    have : (0 : ℕ) = M := congrArg Fin.val h0last
    have := pb.hM_ge_one
    omega
  have htuv_ne : tu ≠ tv := fun h ↦ huv_ne (by rw [← hatu, ← hatv, h])
  let t₁ : terminalSet (Fin k') (Fin k) := terminalEquiv (Fin k') (Fin k) tu
  let t₂ : terminalSet (Fin k') (Fin k) := terminalEquiv (Fin k') (Fin k) tv
  have ht₁₂_ne : t₁ ≠ t₂ :=
    fun h ↦ htuv_ne ((terminalEquiv (Fin k') (Fin k)).injective h)
  refine ⟨t₁, t₂, ht₁₂_ne, ?_⟩
  -- Compute `dist_G(t₁, t₂) = 3 * M`.
  have hdist_uv : G'.dist u v = M :=
    P.dist_endpoints_of_two_mul_lt_egirth (lt_of_lt_of_le (Nat.cast_lt.mpr pb.h2M_lt_g) hgir')
  have hdist_G : SimpleGraph.vertexDist G wG t₁.val t₂.val = 3 * (M : ℝ) := by
    have hd := vertexDist_pendantGraph_inr_inr attach hM_nn htuv_ne (hconn' _ _)
    simp only [t₁, t₂, terminalEquiv_apply_val, hatu, hatv, hdist_uv] at hd ⊢
    rw [hd]
    ring
  -- Handle reachability in `H`.
  by_cases hreach : H.Reachable t₁ t₂
  · rw [weightedEDist_eq_coe_vertexDist hwH hreach, EReal.coe_le_coe_iff]
    obtain ⟨W_H, -, hWH_len⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hwH hreach
    let R : G.Walk t₁.val t₂.val := imageWalk geo W_H
    have hR_le_H : SimpleGraph.walkLength wG R ≤ SimpleGraph.vertexDist H wH t₁ t₂ := by
      rw [← hWH_len]
      refine walkLength_imageWalk_le geo (fun a b hab ↦ ?_) W_H
      rw [hgeo_len hab]
      exact hLen hab
    -- Show that `walkLength wG R` achieves the target lower bound in all three cases.
    have hsqrt_id1 : Real.sqrt (L / ℓ) * (3 * (M : ℝ)) ≤ 3 * L := by
      have hL_pos : 0 < L := by linarith [pb.hL_ge, show (0 : ℝ) < 2 ^ 26 by norm_num]
      have hℓ_pos : 0 < ℓ := by linarith [pb.hℓ_ge]
      have hM_le_sq : (M : ℝ) ≤ Real.sqrt (L * ℓ) := Nat.floor_le (Real.sqrt_nonneg _)
      have hprod : Real.sqrt (L / ℓ) * Real.sqrt (L * ℓ) = L := by
        rw [← Real.sqrt_mul (by positivity),
          show L / ℓ * (L * ℓ) = L * L by field_simp, Real.sqrt_mul_self hL_pos.le]
      nlinarith [Real.sqrt_nonneg (L / ℓ)]
    have hR_ge : (1 / 300 : ℝ) * Real.sqrt (L / ℓ) * (3 * (M : ℝ)) ≤
        SimpleGraph.walkLength wG R := by
      by_cases hP_in_R : ∀ i : Fin M, Sym2.map Sum.inl (P.edge i) ∈ R.edges
      · by_cases hlong :
            ∃ d ∈ W_H.darts, L / 100 < SimpleGraph.vertexDist G wG d.fst.val d.snd.val
        · -- Case 2: some edge of `W_H` has `G`-distance `> L / 100`.
          obtain ⟨d₀, hd₀_mem, hd₀_gt⟩ := hlong
          have hge_dart : ∀ {x y : terminalSet (Fin k') (Fin k)} (p : H.Walk x y)
              (d : H.Dart), d ∈ p.darts →
              SimpleGraph.walkLength wG (geo d.fst d.snd) ≤
                SimpleGraph.walkLength wG (imageWalk geo p) := by
            intro x y p
            induction p with
            | nil => intro d hd; simp at hd
            | cons hadj q ih =>
              rename_i u' v' w'
              intro d hd
              rw [Walk.darts_cons, List.mem_cons] at hd
              rw [walkLength_imageWalk_cons]
              have hnn1 := SimpleGraph.walkLength_nonneg wG hwG_nn (geo u' v')
              have hnn2 := SimpleGraph.walkLength_nonneg wG hwG_nn (imageWalk geo q)
              rcases hd with rfl | hdq
              · linarith
              · linarith [ih d hdq]
          have hR_big : L / 100 ≤ SimpleGraph.walkLength wG R := by
            have h1 := hge_dart W_H d₀ hd₀_mem
            rw [hgeo_len d₀.adj] at h1
            linarith
          linarith
        · -- Case 3: `P ⊆ R` and every edge of `W_H` has `G`-distance `≤ L / 100`.
          push Not at hlong
          let 𝒬' : Finset (SimplePathObj G') :=
            W_H.darts.toFinset.image fun d ↦ qObj ⟨s(d.fst, d.snd), H.mem_edgeSet.mpr d.adj⟩
          have h𝒬'_sub : 𝒬' ⊆ 𝒬 := by
            intro Q hQ
            rw [Finset.mem_image] at hQ
            obtain ⟨d, hd, rfl⟩ := hQ
            rw [List.mem_toFinset] at hd
            have hle : SimpleGraph.vertexDist G wG d.fst.val d.snd.val ≤ L / 100 := hlong d hd
            refine Finset.mem_image.mpr
              ⟨⟨s(d.fst, d.snd), H.mem_edgeSet.mpr d.adj⟩, ?_, rfl⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp only
            have hout : s((s(d.fst, d.snd)).out.1, (s(d.fst, d.snd)).out.2) = s(d.fst, d.snd) :=
              Quot.out_eq s(d.fst, d.snd)
            rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]; exact hle
            · rw [h1, h2, SimpleGraph.vertexDist_comm]; exact hle
          have h𝒬'_cov : CoversDirPath 𝒬' P := by
            rw [coversDirPath_iff]
            intro i
            have hiR := hP_in_R i
            rw [mem_edges_imageWalk_iff] at hiR
            obtain ⟨d, hd, hdi⟩ := hiR
            refine ⟨qObj ⟨s(d.fst, d.snd), H.mem_edgeSet.mpr d.adj⟩,
              Finset.mem_image.mpr ⟨d, List.mem_toFinset.mpr hd, rfl⟩, ?_⟩
            exact (hgeo_edge d.adj (P.edge i)).mp hdi
          have hcov_le_len : covDirPath 𝒬 P ≤ (W_H.length : ℕ∞) := by
            have h1 := covDirPath_le h𝒬'_sub h𝒬'_cov
            have h2 : 𝒬'.card ≤ W_H.length := by
              calc 𝒬'.card ≤ W_H.darts.toFinset.card := Finset.card_image_le
                _ ≤ W_H.darts.length := List.toFinset_card_le _
                _ = W_H.length := Walk.length_darts W_H
            exact h1.trans (Nat.cast_le.mpr h2)
          have h9_le_10len : 9 * (M / S - 1) ≤ 10 * W_H.length := by
            have hle_e :
                ((9 * (M / S - 1) : ℕ) : ℕ∞) ≤ ((10 * W_H.length : ℕ) : ℕ∞) := by
              calc ((9 * (M / S - 1) : ℕ) : ℕ∞)
                  ≤ 10 * covDirPath 𝒬 P := hP_cov
                _ ≤ 10 * (W_H.length : ℕ∞) := mul_le_mul_right hcov_le_len 10
                _ = ((10 * W_H.length : ℕ) : ℕ∞) := by push_cast; rfl
            exact Nat.cast_le.mp hle_e
          -- Each edge of `W_H` contributes at least `2 * M` to `walkLength wG R`.
          have hR_ge_2M : (W_H.length : ℝ) * (2 * (M : ℝ)) ≤ SimpleGraph.walkLength wG R := by
            have hwalk_ge : ∀ {x y : terminalSet (Fin k') (Fin k)} (p : H.Walk x y),
                (p.length : ℝ) * (2 * (M : ℝ)) ≤
                  SimpleGraph.walkLength wG (imageWalk geo p) := by
              intro x y p
              induction p with
              | nil => simp
              | cons hadj q ih =>
                rename_i a b c
                rw [Walk.length_cons, walkLength_imageWalk_cons, hgeo_len hadj]
                have hne_ab : (terminalEquiv (Fin k') (Fin k)).symm a ≠
                    (terminalEquiv (Fin k') (Fin k)).symm b :=
                  fun h ↦ H.ne_of_adj hadj ((terminalEquiv (Fin k') (Fin k)).symm.injective h)
                have h2M := two_mul_le_vertexDist_pendantGraph_inr_inr attach hM_nn hne_ab
                  (hconn' _ _)
                rw [← hval_eq a, ← hval_eq b] at h2M
                push_cast
                linarith
            exact hwalk_ge W_H
          -- Combine `9 * (M / S - 1) ≤ 10 * W_H.length`, `M / S - 1 ≥ M / (20 * ℓ)`, and
          -- `M ≥ √(L * ℓ) / 2`.
          have hL_pos : 0 < L := by linarith [pb.hL_ge, show (0 : ℝ) < 2 ^ 26 by norm_num]
          have hℓ_pos : 0 < ℓ := by linarith [pb.hℓ_ge]
          have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast pb.hS_ge_one
          have hdiv_ge : (M : ℝ) / (20 * ℓ) ≤ ((M / S - 1 : ℕ) : ℝ) := by
            have h4S : 4 * S ≤ M := pb.h4S_le_M
            have hms_ge : 1 ≤ M / S := by
              have : S ≤ M := by omega
              exact Nat.div_pos this pb.hS_ge_one
            have hmod : M = (M / S) * S + M % S := (Nat.div_add_mod' M S).symm
            have hlt : M % S < S := Nat.mod_lt M pb.hS_ge_one
            have hnat_mul : M ≤ (M / S - 1) * S + 2 * S := by
              have : (M / S) * S = (M / S - 1) * S + S := by
                cases hm : M / S with
                | zero => omega
                | succ m => simp [Nat.succ_mul]
              omega
            have h2MS : M ≤ 2 * ((M / S - 1) * S) := by omega
            have hreal_mul : (M : ℝ) ≤ 2 * (((M / S - 1 : ℕ) : ℝ) * (S : ℝ)) := by
              exact_mod_cast h2MS
            have hreal_div : (M : ℝ) / (2 * (S : ℝ)) ≤ ((M / S - 1 : ℕ) : ℝ) := by
              rw [div_le_iff₀ (by positivity)]; linarith
            have hdenom : (M : ℝ) / (20 * ℓ) ≤ (M : ℝ) / (2 * (S : ℝ)) :=
              div_le_div_of_nonneg_left hM_nn (by positivity) (by linarith [pb.hS_le_ℓ])
            exact hdenom.trans hreal_div
          have hlen_ge : (9 / 200 : ℝ) * ((M : ℝ) / ℓ) ≤ (W_H.length : ℝ) := by
            have h9real : 9 * ((M / S - 1 : ℕ) : ℝ) ≤ 10 * (W_H.length : ℝ) := by
              exact_mod_cast h9_le_10len
            have h1 : 9 * ((M : ℝ) / (20 * ℓ)) ≤ 10 * (W_H.length : ℝ) :=
              (mul_le_mul_of_nonneg_left hdiv_ge (by norm_num)).trans h9real
            have heq : 9 * ((M : ℝ) / (20 * ℓ)) = 10 * ((9 / 200 : ℝ) * ((M : ℝ) / ℓ)) := by ring
            linarith
          have hR_ge_M2 : (9 / 100 : ℝ) * ((M : ℝ) * (M : ℝ) / ℓ) ≤
              SimpleGraph.walkLength wG R := by
            have h1 := mul_le_mul_of_nonneg_right hlen_ge (by linarith : 0 ≤ 2 * (M : ℝ))
            have h2 : (9 / 200 : ℝ) * ((M : ℝ) / ℓ) * (2 * (M : ℝ)) =
                (9 / 100 : ℝ) * ((M : ℝ) * (M : ℝ) / ℓ) := by ring
            linarith
          have hsqrt_eq : Real.sqrt (L / ℓ) = Real.sqrt (L * ℓ) / ℓ := by
            rw [Real.sqrt_div hL_pos.le, Real.sqrt_mul hL_pos.le]
            have hspos : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ_pos
            field_simp [hspos.ne', hℓ_pos.ne']
            exact (Real.sq_sqrt hℓ_pos.le).symm
          have hfinal3 : (1 / 300 : ℝ) * Real.sqrt (L / ℓ) * (3 * (M : ℝ)) ≤
              (9 / 100 : ℝ) * ((M : ℝ) * (M : ℝ) / ℓ) := by
            rw [hsqrt_eq]
            have hMhalf := pb.hM_ge_half
            have hdiv : Real.sqrt (L * ℓ) / ℓ ≤ 2 * (M : ℝ) / ℓ :=
              div_le_div_of_nonneg_right (by linarith) hℓ_pos.le
            have hmul := mul_le_mul_of_nonneg_right hdiv hM_nn
            have hring1 : (1 / 300 : ℝ) * (Real.sqrt (L * ℓ) / ℓ) * (3 * (M : ℝ)) =
                (1 / 100 : ℝ) * (Real.sqrt (L * ℓ) / ℓ * (M : ℝ)) := by ring
            have hring2 :
                (2 * (M : ℝ) / ℓ) * (M : ℝ) = 2 * ((M : ℝ) * (M : ℝ) / ℓ) := by ring
            have hnn_M2 : 0 ≤ (M : ℝ) * (M : ℝ) / ℓ := by positivity
            linarith
          exact hfinal3.trans hR_ge_M2
      · -- Case 1: `P ⊈ R`; apply Observation 1 (`obs_girth_of_isPath`) to `P'` and `R`.
        push Not at hP_in_R
        obtain ⟨i₀, hi₀_not⟩ := hP_in_R
        have h₁ : G.Adj (.inr tu) (.inl u) :=
          (pendantGraph_adj_inr_inl G' attach tu u).mpr hatu
        have h₂ : G.Adj (.inl v) (.inr tv) :=
          (pendantGraph_adj_inl_inr G' attach v tv).mpr hatv
        let P'₀ : G.Walk (.inr tu) (.inr tv) :=
          Walk.cons h₁ ((P.toWalk.map (pendantInlHom G' attach)).concat h₂)
        have ht₁_val : t₁.val = Sum.inr tu := terminalEquiv_apply_val (Fin k') (Fin k) tu
        have ht₂_val : t₂.val = Sum.inr tv := terminalEquiv_apply_val (Fin k') (Fin k) tv
        let P' : G.Walk t₁.val t₂.val := P'₀.copy ht₁_val.symm ht₂_val.symm
        have hgirM : (M : ℕ∞) < G'.egirth :=
          lt_of_lt_of_le (Nat.cast_lt.mpr (by have := pb.h2M_lt_g; omega)) hgir'
        have hP'_path : P'.IsPath := by
          refine Walk.IsPath.mk' ?_
          rw [show P' = P'₀.copy ht₁_val.symm ht₂_val.symm from rfl, Walk.support_copy]
          have hP_nodup : P.toWalk.support.Nodup :=
            (P.isPath_toWalk_of_lt_egirth hgirM).support_nodup
          have hinj_hom : Function.Injective (pendantInlHom G' attach) := fun x y h ↦ by
            simpa [pendantInlHom_apply] using h
          have hmap_nodup : (P.toWalk.map (pendantInlHom G' attach)).support.Nodup := by
            rw [Walk.support_map]
            exact hP_nodup.map hinj_hom
          have hcat_nodup :
              ((P.toWalk.map (pendantInlHom G' attach)).concat h₂).support.Nodup := by
            rw [Walk.support_concat, List.nodup_append]
            refine ⟨hmap_nodup, List.nodup_singleton _, fun x hx y hy ↦ ?_⟩
            rw [Walk.support_map, List.mem_map] at hx
            rw [List.mem_singleton] at hy
            obtain ⟨z, _, rfl⟩ := hx
            subst hy
            simp [pendantInlHom_apply]
          rw [Walk.support_cons, List.nodup_cons]
          refine ⟨?_, hcat_nodup⟩
          rw [Walk.support_concat, Walk.support_map, List.mem_append, List.mem_singleton]
          simp [htuv_ne]
        have hP'_len : SimpleGraph.walkLength wG P' = 3 * (M : ℝ) := by
          rw [show P' = P'₀.copy ht₁_val.symm ht₂_val.symm from rfl, walkLength_copy]
          simp only [P'₀, Walk.concat_eq_append, SimpleGraph.walkLength_cons,
            SimpleGraph.walkLength_append, walkLength_map_pendantInlHom,
            SimpleGraph.walkLength_nil, DirPath.length_toWalk, wG,
            pendantInlHom_apply, pendantWeight_inr_inl, pendantWeight_inl_inr]
          ring
        have hP'_not_sub : ¬ ∀ e ∈ P'.edges, e ∈ R.edges := by
          intro hall
          apply hi₀_not
          apply hall
          simp only [P', P'₀, Walk.edges_copy, Walk.concat_eq_append, Walk.edges_cons,
            Walk.edges_append, Walk.edges_map, List.mem_cons, List.mem_append, List.mem_map]
          right; left
          refine ⟨P.edge i₀, P.mem_edges_toWalk_iff (P.edge i₀) |>.mpr ⟨i₀, rfl⟩, ?_⟩
          have hfn : (⇑(pendantInlHom G' attach) : Fin k' → Fin k' ⊕ Fin k) = Sum.inl := by
            funext z; exact pendantInlHom_apply G' attach z
          rw [hfn]
        have hobs := obs_girth_of_isPath hwG_nn P' R hP'_path
        have hgir_le : weightedGirth G wG ≤
            (SimpleGraph.walkLength wG P' + SimpleGraph.walkLength wG R : EReal) :=
          hobs.resolve_left hP'_not_sub
        have hg_le_gir : ((g : ℝ) : EReal) ≤ weightedGirth G wG :=
          le_weightedGirth_pendantGraph_of_le_egirth attach (M : ℝ) hgir'
        have hreal_gir : (g : ℝ) ≤ 3 * (M : ℝ) + SimpleGraph.walkLength wG R := by
          have := EReal.coe_le_coe_iff.mp (hg_le_gir.trans hgir_le)
          rwa [hP'_len] at this
        have hR_big : L / 100 ≤ SimpleGraph.walkLength wG R := by
          have := pb.hg_sub_3M
          linarith
        linarith
    rw [hdist_G]
    exact hR_ge.trans hR_le_H
  · rw [weightedEDist_of_not_reachable wH hreach]
    exact le_top

/-- **Lemma 1 (`\label{lem: main}`, `main.tex:259-263`, real-valued form for connected `H`)**:
for any connected graph `H` on `T` with nonnegative edge weights `wH` satisfying
`|E(H)| ≤ |E(G)|` and `wH(t, t') ≥ dist_G(t, t')` on all edges, there exist `t, t' ∈ T` with
`(1 / 300) * √(log₂ k / log₂ log₂ k) * dist_G(t, t') ≤ dist_H(t, t')`. -/
theorem lem_main {k : ℕ} (hk : thresholdK ≤ k)
    (G' : SimpleGraph (Fin (2 * (k / 2)))) [DecidableRel G'.Adj]
    (hconn' : G'.Connected) (hreg' : G'.IsRegularOfDegree 3)
    (hgir' : (Nat.ceil (Real.logb 2 (k : ℝ) / 10) : ℕ∞) ≤ G'.egirth)
    (H : SimpleGraph (terminalSet (Fin (2 * (k / 2))) (Fin k)))
    (hHconn : H.Connected)
    (wH : Sym2 (terminalSet (Fin (2 * (k / 2))) (Fin k)) → ℝ)
    (hwH : ∀ ⦃a b⦄, H.Adj a b → 0 ≤ wH s(a, b))
    (hEdges : H.edgeSet.ncard ≤
      (pendantGraph G' (hardAttach k (two_le_of_thresholdK_le hk))).edgeSet.ncard)
    (hLen : ∀ ⦃a b⦄, H.Adj a b →
      SimpleGraph.vertexDist (pendantGraph G' (hardAttach k (two_le_of_thresholdK_le hk)))
        (pendantWeight (paramM k : ℝ)) a.val b.val ≤ wH s(a, b)) :
    ∃ t t' : terminalSet (Fin (2 * (k / 2))) (Fin k),
      t ≠ t' ∧
      (1 / 300 : ℝ) *
        Real.sqrt (Real.logb 2 (k : ℝ) / Real.logb 2 (Real.logb 2 (k : ℝ))) *
        SimpleGraph.vertexDist (pendantGraph G' (hardAttach k (two_le_of_thresholdK_le hk)))
          (pendantWeight (paramM k : ℝ)) t.val t'.val ≤
        SimpleGraph.vertexDist H wH t t' := by
  obtain ⟨t, t', hne, hle⟩ := lem_main_edist hk G' hconn' hreg' hgir' H wH hwH hEdges hLen
  rw [weightedEDist_eq_coe_vertexDist hwH (hHconn t t'), EReal.coe_le_coe_iff] at hle
  exact ⟨t, t', hne, hle⟩

/-- **Theorem 1 (`\label{thm: main}`, `main.tex:166-169`)**:
for every integer `k ≥ thresholdK` (both even and odd), there exists a connected, positively
weighted finite graph `(G, wG)` and a subset `T ⊆ V(G)` of `k` terminals such that every SPR
solution `(H, wH)` of `(G, wG)` with respect to `T` of stretch `α` satisfies
`(1 / 300) * √(log₂ k / log₂ log₂ k) ≤ α`. -/
theorem thm_main :
    ∃ (K₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ k : ℕ, K₀ ≤ k →
        ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (wG : Sym2 V → ℝ) (T : Set V),
          G.Connected ∧
          (∀ ⦃u v : V⦄, G.Adj u v → 0 < wG s(u, v)) ∧
          T.ncard = k ∧
          ∀ (H : SimpleGraph T) (wH : Sym2 T → ℝ) (α : ℝ),
            IsSPRSolution G wG T H wH α →
            c * Real.sqrt (Real.logb 2 (k : ℝ) / Real.logb 2 (Real.logb 2 (k : ℝ))) ≤ α := by
  refine ⟨thresholdK, 1 / 300, by norm_num, fun k hk ↦ ?_⟩
  have pb := paramBounds_of_ge hk
  obtain ⟨G', hdec', hconn', hreg', hgir'⟩ :=
    exists_connected_cubic_le_egirth pb.hg_ge_3 pb.hg_le_n pb.hES
  let V := Fin (2 * (k / 2)) ⊕ Fin k
  let G := pendantGraph G' (hardAttach k (two_le_of_thresholdK_le hk))
  let wG : Sym2 V → ℝ := pendantWeight (paramM k : ℝ)
  let T : Set V := terminalSet (Fin (2 * (k / 2))) (Fin k)
  have hM_pos : (0 : ℝ) < (paramM k : ℝ) := by exact_mod_cast pb.hM_ge_one
  refine ⟨V, inferInstance, G, wG, T, pendantGraph_connected _ hconn',
    pendantWeight_pos G' _ hM_pos, ?_, ?_⟩
  · dsimp only [T]
    rw [ncard_terminalSet, Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro H wH α hspr
    have hGconn : G.Connected := pendantGraph_connected _ hconn'
    have hHedges : H.edgeSet.ncard ≤ G.edgeSet.ncard := obs_minor hspr.isMinor
    have hHLen : ∀ ⦃a b : T⦄, H.Adj a b →
        SimpleGraph.vertexDist G wG a.val b.val ≤ wH s(a, b) :=
      fun _ _ hab ↦ obs_length hspr (hGconn _ _) hab
    obtain ⟨t, t', ht_ne, hle_edist⟩ :=
      lem_main_edist hk G' hconn' hreg' hgir' H wH hspr.weight_nonneg hHedges hHLen
    have hreachH : H.Reachable t t' := hspr.reachable t t' (hGconn t.val t'.val)
    rw [weightedEDist_eq_coe_vertexDist hspr.weight_nonneg hreachH,
      EReal.coe_le_coe_iff] at hle_edist
    have hupper : SimpleGraph.vertexDist H wH t t' ≤
        α * SimpleGraph.vertexDist G wG t.val t'.val :=
      hspr.dist_le t t' (hGconn t.val t'.val)
    have hdist_pos : 0 < SimpleGraph.vertexDist G wG t.val t'.val :=
      SimpleGraph.vertexDist_pos_of_ne (pendantWeight_pos G' _ hM_pos) (hGconn t.val t'.val)
        (fun h ↦ ht_ne (Subtype.ext h))
    have hcomb : (1 / 300 : ℝ) *
        Real.sqrt (Real.logb 2 (k : ℝ) / Real.logb 2 (Real.logb 2 (k : ℝ))) *
        SimpleGraph.vertexDist G wG t.val t'.val ≤
        α * SimpleGraph.vertexDist G wG t.val t'.val :=
      hle_edist.trans hupper
    exact le_of_mul_le_mul_right hcomb hdist_pos

/-- **Parity observation (`main.tex:249`)**: no `3`-regular graph exists on an odd number of
vertices. Thus for odd `k`, Theorem 1 cannot use a `3`-regular graph on `k` vertices directly;
attaching one extra pendant terminal to a `(k - 1)`-vertex cubic high-girth graph extends the
lower bound to all `k ≥ thresholdK`. -/
theorem not_exists_cubic_of_odd {k : ℕ} (hodd : Odd k) :
    ¬ ∃ (G : SimpleGraph (Fin k)) (_ : DecidableRel G.Adj), G.IsRegularOfDegree 3 := by
  rintro ⟨G, _, hreg⟩
  have h2 := two_mul_ncard_edgeSet_of_isRegularOfDegree hreg
  simp only [Fintype.card_fin] at h2
  obtain ⟨m, rfl⟩ := hodd
  omega

/-- **Counterexample to Observation 7 (`main.tex:420-422`) under directed path counting**:
consistent with Observation 6 (`main.tex:404-407`, which counts `k · 3 · 2^{S-1}` directed
length-`S` paths), for every `k ≥ thresholdK` and any `3`-regular graph `G'` on `2 * (k / 2)`
vertices with girth at least `⌈(log₂ k) / 10⌉`, there exists a shortest path `q` in `G'`
realizing an image path in `𝒬` (with `G`-distance `2M + |q| ≤ (log₂ k) / 100`) that covers
strictly more than `(log₂ k) / 100` directed length-`S` paths in `G'`. -/
theorem obs_dir_cover_counterexample {k : ℕ} (hk : thresholdK ≤ k)
    (G' : SimpleGraph (Fin (2 * (k / 2)))) [DecidableRel G'.Adj]
    (hreg' : G'.IsRegularOfDegree 3)
    (hgir' : (Nat.ceil (Real.logb 2 (k : ℝ) / 10) : ℕ∞) ≤ G'.egirth) :
    ∃ (u v : Fin (2 * (k / 2))) (q : G'.Walk u v),
      q.IsPath ∧
      q.length = G'.dist u v ∧
      2 * (paramM k : ℝ) + (q.length : ℝ) ≤ Real.logb 2 (k : ℝ) / 100 ∧
      Real.logb 2 (k : ℝ) / 100 < ((coveredDirPaths q (paramS k)).card : ℝ) := by
  classical
  have pb := paramBounds_of_ge hk
  let L : ℝ := Real.logb 2 (k : ℝ)
  have hL_nn : 0 ≤ L / 100 := by
    have : (0 : ℝ) < 2 ^ 26 := by norm_num
    linarith [pb.hL_ge]
  let r : ℕ := Nat.floor (L / 100) - 2 * paramM k
  have hr_ge : 1 ≤ r := by
    have hR : L / 100 - 1 < (Nat.floor (L / 100) : ℝ) := by
      have := Nat.lt_floor_add_one (L / 100); linarith
    have hreal : (1 : ℝ) ≤ (Nat.floor (L / 100) : ℝ) - 2 * (paramM k : ℝ) := by
      linarith [pb.hL_ge, pb.hM_le_L, show (2 ^ 26 : ℝ) = 67108864 by norm_num]
    have hnat : 1 + 2 * paramM k ≤ Nat.floor (L / 100) := by
      have : ((1 + 2 * paramM k : ℕ) : ℝ) ≤ (Nat.floor (L / 100) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    omega
  have hcard_pos : 0 < Fintype.card (DirPath G' r) := by
    rw [card_dirPath hreg' hr_ge, Fintype.card_fin]
    have hk'pos : 0 < 2 * (k / 2) := by
      have := sixteen_le_of_thresholdK_le hk
      omega
    exact Nat.mul_pos (Nat.mul_pos hk'pos (by omega)) (Nat.pow_pos (by omega))
  obtain ⟨p₀⟩ := Fintype.card_pos_iff.mp hcard_pos
  have h2r_lt : ((2 * r : ℕ) : ℕ∞) < G'.egirth := by
    have hR_le : (Nat.floor (L / 100) : ℝ) ≤ L / 100 := Nat.floor_le hL_nn
    have h2r_nat : 2 * r < Nat.ceil (L / 10) := by
      have hreal : ((2 * r : ℕ) : ℝ) < (Nat.ceil (L / 10) : ℝ) := by
        have hr_le : r ≤ Nat.floor (L / 100) := Nat.sub_le _ _
        have hr_real : (r : ℝ) ≤ L / 100 := (Nat.cast_le.mpr hr_le).trans hR_le
        have hg_ge : L / 10 ≤ (Nat.ceil (L / 10) : ℝ) := Nat.le_ceil _
        push_cast
        linarith [pb.hL_ge, show (0 : ℝ) < 2 ^ 26 by norm_num]
      exact_mod_cast hreal
    exact lt_of_lt_of_le (Nat.cast_lt.mpr h2r_nat) hgir'
  have hr_lt : (r : ℕ∞) < G'.egirth :=
    lt_of_le_of_lt (Nat.cast_le.mpr (by omega)) h2r_lt
  refine ⟨p₀.verts 0, p₀.verts (Fin.last r), p₀.toWalk,
    p₀.isPath_toWalk_of_lt_egirth hr_lt,
    by rw [p₀.length_toWalk, p₀.dist_endpoints_of_two_mul_lt_egirth h2r_lt], ?_, ?_⟩
  · rw [p₀.length_toWalk]
    have h2M_le : 2 * paramM k ≤ Nat.floor (L / 100) := by
      have hR : L / 100 - 1 < (Nat.floor (L / 100) : ℝ) := by
        have := Nat.lt_floor_add_one (L / 100); linarith
      have : ((2 * paramM k : ℕ) : ℝ) ≤ (Nat.floor (L / 100) : ℝ) := by
        push_cast; linarith [pb.hL_ge, pb.hM_le_L, show (2 ^ 26 : ℝ) = 67108864 by norm_num]
      exact_mod_cast this
    have hadd : 2 * paramM k + r = Nat.floor (L / 100) := by dsimp only [r]; omega
    have hR : (Nat.floor (L / 100) : ℝ) ≤ L / 100 := Nat.floor_le hL_nn
    have hcast : 2 * (paramM k : ℝ) + (r : ℝ) = (Nat.floor (L / 100) : ℝ) := by
      exact_mod_cast hadd
    linarith
  · rw [card_coveredDirPaths_eq (p₀.isPath_toWalk_of_lt_egirth hr_lt) pb.hS_ge_one,
      p₀.length_toWalk]
    have hS_le_r : paramS k ≤ r := by
      have hR : L / 100 - 1 < (Nat.floor (L / 100) : ℝ) := by
        have := Nat.lt_floor_add_one (L / 100); linarith
      have h4S := pb.h4S_le_M
      have hreal : ((paramS k + 2 * paramM k : ℕ) : ℝ) ≤ (Nat.floor (L / 100) : ℝ) := by
        push_cast
        have hS_le_M : (paramS k : ℝ) ≤ (paramM k : ℝ) := by
          exact_mod_cast (by omega : paramS k ≤ paramM k)
        linarith [pb.hL_ge, pb.hM_le_L, show (2 ^ 26 : ℝ) = 67108864 by norm_num]
      have hnat : paramS k + 2 * paramM k ≤ Nat.floor (L / 100) := by exact_mod_cast hreal
      omega
    simp only [hS_le_r, ↓reduceIte]
    have h2M_le : 2 * paramM k ≤ Nat.floor (L / 100) := by
      have hR : L / 100 - 1 < (Nat.floor (L / 100) : ℝ) := by
        have := Nat.lt_floor_add_one (L / 100); linarith
      have : ((2 * paramM k : ℕ) : ℝ) ≤ (Nat.floor (L / 100) : ℝ) := by
        push_cast; linarith [pb.hL_ge, pb.hM_le_L, show (2 ^ 26 : ℝ) = 67108864 by norm_num]
      exact_mod_cast this
    have hR : L / 100 - 1 < (Nat.floor (L / 100) : ℝ) := by
      have := Nat.lt_floor_add_one (L / 100); linarith
    have hS_le_L : (paramS k : ℝ) ≤ L / 100000 := by
      linarith [pb.hS_le_ℓ, pb.hℓ_le_L]
    have hr_real : (r : ℝ) = (Nat.floor (L / 100) : ℝ) - 2 * (paramM k : ℝ) := by
      dsimp only [r]
      rw [Nat.cast_sub h2M_le, Nat.cast_mul, Nat.cast_ofNat]
    have hsub_real : ((r + 1 - paramS k : ℕ) : ℝ) = (r : ℝ) + 1 - (paramS k : ℝ) := by
      rw [Nat.cast_sub (by omega : paramS k ≤ r + 1), Nat.cast_add, Nat.cast_one]
    rw [Nat.cast_mul, Nat.cast_ofNat, hsub_real, hr_real]
    linarith [pb.hL_ge, pb.hM_le_L, show (2 ^ 26 : ℝ) = 67108864 by norm_num]

/-- **Unconditional non-vacuity and existential counterexample to the directed-path reading of
Observation 7 (`main.tex:420-422`)**: jointly witnesses all standing Section 3 hypotheses
(`k ≥ thresholdK`, `k` even, `G'` connected `3`-regular on `k` vertices with girth at least
`⌈(log₂ k) / 10⌉`) together with an image-path interior `q` in `G'` of total terminal distance
`2M + |q| ≤ (log₂ k) / 100` covering strictly more than `(log₂ k) / 100` directed length-`S`
paths. -/
theorem exists_obs_dir_cover_counterexample :
    ∃ (k : ℕ) (_ : Even k) (G' : SimpleGraph (Fin (2 * (k / 2)))) (_ : DecidableRel G'.Adj),
      thresholdK ≤ k ∧
      G'.Connected ∧
      G'.IsRegularOfDegree 3 ∧
      (Nat.ceil (Real.logb 2 (k : ℝ) / 10) : ℕ∞) ≤ G'.egirth ∧
      ∃ (u v : Fin (2 * (k / 2))) (q : G'.Walk u v),
        q.IsPath ∧
        q.length = G'.dist u v ∧
        2 * (paramM k : ℝ) + (q.length : ℝ) ≤ Real.logb 2 (k : ℝ) / 100 ∧
        Real.logb 2 (k : ℝ) / 100 < ((coveredDirPaths q (paramS k)).card : ℝ) := by
  let k : ℕ := 2 * thresholdK
  have hk : thresholdK ≤ k := by omega
  have heven : Even k := ⟨thresholdK, by omega⟩
  have pb := paramBounds_of_ge hk
  obtain ⟨G', hdec', hconn', hreg', hgir'⟩ :=
    exists_connected_cubic_le_egirth pb.hg_ge_3 pb.hg_le_n pb.hES
  exact ⟨k, heven, G', hdec', hk, hconn', hreg', hgir',
    obs_dir_cover_counterexample hk G' hreg' hgir'⟩

end MainLemmas

end Papers.arxiv_2310_07862

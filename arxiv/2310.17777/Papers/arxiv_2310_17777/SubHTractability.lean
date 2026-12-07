module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onyekachi Emenike, Fred J. Hickernell,
   Peter Kritzer, "A unified treatment of tractability for approximation problems defined on
   Hilbert spaces", arXiv:2310.17777, https://arxiv.org/abs/2310.17777v2, DOI:
   https://doi.org/10.1016/j.jco.2024.101856. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17777.Defs

import Mathlib.Analysis.PSeries

/-!
# Sub-h Tractability and Weak Tractability

This module formalizes sub-`h`-`T` tractability for linear approximation problems between Hilbert
spaces, following Section 4 of Emenike, Hickernell, and Kritzer (*A Unified Treatment of
Tractability for Approximation Problems Defined on Hilbert Spaces*).

Given a sub-`h` function `h : ℝ → ℝ` (`Papers.arxiv_2310_17777.IsSubHTFun`) and its generalized
inverse `Papers.arxiv_2310_17777.hInv`, sub-`h`-`T` tractability
(`Papers.arxiv_2310_17777.IsSubHTTractable`) requires `h⁻¹(max 1 (comp(ε, d))) / T(ε⁻¹, d, p) →
0` as `ε⁻¹ + d → ∞` along `Papers.arxiv_2310_17777.jointAtTopFilter`. We prove the main
characterization `Papers.arxiv_2310_17777.isSubHTTractable_iff` showing equivalence with the
uniform singular-value summability condition `Papers.arxiv_2310_17777.SubHTSumCond` for all `c >
0`, and specialize it to `(s, t)`-weak tractability
(`Papers.arxiv_2310_17777.weakTractable_iff`) via `Real.exp` and `weakTractFun`.

## Main declarations

* Sub-`h` functions and generalized inverse: `Papers.arxiv_2310_17777.IsSubHTFun`,
  `Papers.arxiv_2310_17777.hInv`, `Papers.arxiv_2310_17777.hInv_def`,
  `Papers.arxiv_2310_17777.IsSubHTFun.tendsto_atTop`,
  `Papers.arxiv_2310_17777.IsSubHTFun.hInv_nonneg`,
  `Papers.arxiv_2310_17777.IsSubHTFun.hInv_one`, `Papers.arxiv_2310_17777.IsSubHTFun.hInv_h`,
  `Papers.arxiv_2310_17777.IsSubHTFun.hInv_mono`,
  `Papers.arxiv_2310_17777.IsSubHTFun.hInv_mul_le`,
  `Papers.arxiv_2310_17777.IsSubHTFun.le_h_of_hInv_lt`,
  `Papers.arxiv_2310_17777.IsSubHTFun.h_hInv_of_continuous`.
* Joint asymptotics and sub-`h`-`T` tractability: `Papers.arxiv_2310_17777.jointAtTopFilter`,
  `Papers.arxiv_2310_17777.jointAtTopFilter_def`,
  `Papers.arxiv_2310_17777.tendsto_jointAtTopFilter_iff`,
  `Papers.arxiv_2310_17777.IsSubHTTractable`, `Papers.arxiv_2310_17777.isSubHTTractable_def`,
  `Papers.arxiv_2310_17777.SubHTSumCond`, `Papers.arxiv_2310_17777.subHTSumCond_def`,
  `Papers.arxiv_2310_17777.isSubHTTractable_iff`.
* Weak tractability specialization: `Papers.arxiv_2310_17777.weakTractFun`,
  `Papers.arxiv_2310_17777.weakTractFun_def`,
  `Papers.arxiv_2310_17777.isBaseTractabilityFun_weakTractFun`,
  `Papers.arxiv_2310_17777.tendsto_jointAtTop_weakTractFun`,
  `Papers.arxiv_2310_17777.isSubHTFun_exp`, `Papers.arxiv_2310_17777.hInv_exp`,
  `Papers.arxiv_2310_17777.weakTractable_iff`.

## Source correspondence

* `Submission_231023_arxiv.tex` (`arXiv:2310.17777v2`): Section 4
  (`\label{sec:subh}`, `\eqref{eq:h_cond}`, `\eqref{eq:submult_h_inverse}`, and the weak
  tractability example, lines 758–968).

## Formalization Notes

* Section 4 writes `h^{-1}` on `[1, \infty)` without assuming continuity or
  surjectivity of `h : [0, \infty) \to [1, \infty)`. Defining `hInv` as the generalized inverse
  `sInf {x : ℝ | 0 ≤ x ∧ z ≤ h x}` yields all inverse inequalities needed for the sub-`h`-`T`
  characterization, while `h (hInv h z) = z` holds under `ContinuousOn h (Set.Ici 0)`.
* In the sufficiency proof of `\label{thm:subhT}`, deducing `\lambda_{n,d} \le \varepsilon` from
  `T(\lambda_{n,d}^{-1}, d) \ge T(\varepsilon^{-1}, d)` requires strict monotonicity of `T(\cdot,
  d)`, which fails for `weakTractFun` on `(0, 1]`. Summing `(h(c * T(\lambda_{i,d}^{-1}, d,
  p)))^{-1}` directly over `1 \le i \le comp(\varepsilon, d)` avoids strict monotonicity of `T`.
* In the necessity proof of `\label{thm:subhT}`, the paper assumes `n(\varepsilon, d, c)` attains
  every integer above `n^*(d, c)` (requiring continuity of `T(\cdot, d)` and `h`) and defines
  `d_c^*` independently of `d` despite `\lambda_{1,d}^{-1}` depending on `d`. Right-continuity of
  `T(\cdot, d, p)` alone yields a nearby `\varepsilon < \lambda_{i,d}` with `T(\varepsilon^{-1},
  d, p) \le 2 * T(\lambda_{i,d}^{-1}, d, p)` without continuity of `h`, and splitting the finite
  head on `V - d \le \lambda_{1,d}^{-1}` versus `\lambda_{1,d}^{-1} < V - d` gives a `d`-uniform
  bound.
* In the weak tractability example, the source omits `\max(1, \cdot)` inside
  `\log(\comp(\varepsilon, d))` (leaving `\log 0` when `\comp(\varepsilon, d) = 0`) and writes
  `\min\{1, \lambda_{i,d}\}^s` instead of `\max\{1, \lambda_{i,d}^{-1}\}^s` (equivalently
  `\min\{1, \lambda_{i,d}\}^{-s}`) in the exponential sum, where positive exponent `+s` causes the
  terms to remain bounded away from `0` as `\lambda_{i,d} \to 0`.
-/

public section

namespace Papers.arxiv_2310_17777

open Filter Topology

/-! ### 1. Sub-`h` Functions and Generalized Inverse -/

section SubHFun

/-- A function `h : ℝ → ℝ` is a sub-`h` tractability scaling function if on `[0, ∞)` it takes
values in `[1, ∞)`, is strictly increasing, maps `0` to `1`, and is supermultiplicative:
`h x * h y ≤ h (x + y)` for `x, y ≥ 0`. -/
structure IsSubHTFun (h : ℝ → ℝ) : Prop where
  /-- Lower bound `1 ≤ h x` for every `x ≥ 0`. -/
  pos_one_le : ∀ x, 0 ≤ x → 1 ≤ h x
  /-- Strict monotonicity of `h` on `[0, ∞)`. -/
  strictMono : StrictMonoOn h (Set.Ici 0)
  /-- Normalization `h 0 = 1`. -/
  map_zero : h 0 = 1
  /-- Supermultiplicativity `h x * h y ≤ h (x + y)` for `x, y ≥ 0`. -/
  supermul : ∀ x y, 0 ≤ x → 0 ≤ y → h x * h y ≤ h (x + y)

/-- Generalized right-continuous inverse `h⁻¹(z) = inf {x ≥ 0 | z ≤ h x}` of a sub-`h` function
`h`. -/
noncomputable def hInv (h : ℝ → ℝ) (z : ℝ) : ℝ :=
  sInf {x : ℝ | 0 ≤ x ∧ z ≤ h x}

/-- Definitional formula for `hInv`. -/
theorem hInv_def (h : ℝ → ℝ) (z : ℝ) :
    hInv h z = sInf {x : ℝ | 0 ≤ x ∧ z ≤ h x} := by
  rw [hInv]

namespace IsSubHTFun

private lemma bddBelow_invSet (h : ℝ → ℝ) (z : ℝ) :
    BddBelow {x : ℝ | 0 ≤ x ∧ z ≤ h x} :=
  ⟨0, fun _ hx ↦ hx.1⟩

/-- Every sub-`h` function tends to `∞` as `x → ∞`. -/
theorem tendsto_atTop {h : ℝ → ℝ} (hh : IsSubHTFun h) :
    Tendsto h atTop atTop := by
  have h1_gt : 1 < h 1 := by
    simpa [hh.map_zero] using hh.strictMono (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
      (zero_le_one : (1 : ℝ) ∈ Set.Ici 0) zero_lt_one
  have h1_nonneg : 0 ≤ h 1 := zero_le_one.trans (hh.pos_one_le 1 zero_le_one)
  have hpow : ∀ n : ℕ, h 1 ^ n ≤ h (n : ℝ) := by
    intro n
    induction n with
    | zero => simp [hh.map_zero]
    | succ n ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      exact (mul_le_mul_of_nonneg_right ih h1_nonneg).trans
        (hh.supermul n 1 (Nat.cast_nonneg n) zero_le_one)
  refine Filter.tendsto_atTop.mpr fun B ↦ ?_
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt h1_gt).eventually_ge_atTop B)
  refine Filter.eventually_atTop.mpr ⟨(N : ℝ), fun x hx ↦ ?_⟩
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  exact (hN N le_rfl).trans ((hpow N).trans (hh.strictMono.monotoneOn hN0 (hN0.trans hx) hx))

private lemma nonempty_invSet {h : ℝ → ℝ} (hh : IsSubHTFun h) (z : ℝ) :
    {x : ℝ | 0 ≤ x ∧ z ≤ h x}.Nonempty := by
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp (hh.tendsto_atTop.eventually_ge_atTop z)
  exact ⟨max 0 x₀, le_max_left 0 x₀, hx₀ (max 0 x₀) (le_max_right 0 x₀)⟩

/-- `hInv h z` is nonnegative for every `z : ℝ`. -/
theorem hInv_nonneg {h : ℝ → ℝ} (hh : IsSubHTFun h) (z : ℝ) :
    0 ≤ hInv h z := by
  rw [hInv_def]
  exact le_csInf (hh.nonempty_invSet z) fun _ hx ↦ hx.1

/-- `hInv h 1 = 0`. -/
theorem hInv_one {h : ℝ → ℝ} (hh : IsSubHTFun h) :
    hInv h 1 = 0 := by
  refine le_antisymm ?_ (hh.hInv_nonneg 1)
  rw [hInv_def]
  exact csInf_le (bddBelow_invSet h 1) ⟨le_rfl, hh.map_zero.ge⟩

/-- Left-inverse property `hInv h (h x) = x` for every `x ≥ 0`. -/
theorem hInv_h {h : ℝ → ℝ} (hh : IsSubHTFun h) {x : ℝ} (hx : 0 ≤ x) :
    hInv h (h x) = x := by
  refine le_antisymm ?_ ?_
  · rw [hInv_def]
    exact csInf_le (bddBelow_invSet h (h x)) ⟨hx, le_rfl⟩
  · rw [hInv_def]
    refine le_csInf (hh.nonempty_invSet (h x)) fun y hy ↦ ?_
    exact (hh.strictMono.le_iff_le hx hy.1).mp hy.2

/-- `hInv h` is monotone on `[1, ∞)`. -/
theorem hInv_mono {h : ℝ → ℝ} (hh : IsSubHTFun h) :
    MonotoneOn (hInv h) (Set.Ici 1) := by
  intro z₁ _ z₂ _ hz
  rw [hInv_def, hInv_def]
  exact csInf_le_csInf (bddBelow_invSet h z₁) (hh.nonempty_invSet z₂)
    fun x hx ↦ ⟨hx.1, hz.trans hx.2⟩

/-- Subadditivity of `hInv h` under multiplication on `[1, ∞)`:
`hInv h (z * w) ≤ hInv h z + hInv h w`. -/
theorem hInv_mul_le {h : ℝ → ℝ} (hh : IsSubHTFun h) {z w : ℝ} (hz : 1 ≤ z) (hw : 1 ≤ w) :
    hInv h (z * w) ≤ hInv h z + hInv h w := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hltz : sInf {x : ℝ | 0 ≤ x ∧ z ≤ h x} < hInv h z + δ / 2 := by
    rw [← hInv_def]; linarith
  have hltw : sInf {x : ℝ | 0 ≤ x ∧ w ≤ h x} < hInv h w + δ / 2 := by
    rw [← hInv_def]; linarith
  obtain ⟨x, ⟨hx0, hzx⟩, hxz⟩ := (csInf_lt_iff (bddBelow_invSet h z) (hh.nonempty_invSet z)).mp hltz
  obtain ⟨y, ⟨hy0, hwy⟩, hyw⟩ := (csInf_lt_iff (bddBelow_invSet h w) (hh.nonempty_invSet w)).mp hltw
  have hzw_le : z * w ≤ h (x + y) := by
    have hw0 : 0 ≤ w := zero_le_one.trans hw
    have hzx0 : 0 ≤ h x := (zero_le_one.trans hz).trans hzx
    exact (mul_le_mul hzx hwy hw0 hzx0).trans (hh.supermul x y hx0 hy0)
  have hinf_le : hInv h (z * w) ≤ x + y := by
    rw [hInv_def]
    exact csInf_le (bddBelow_invSet h (z * w)) ⟨add_nonneg hx0 hy0, hzw_le⟩
  linarith

/-- If `1 ≤ z`, `0 ≤ x`, and `hInv h z < x`, then `z ≤ h x`. -/
theorem le_h_of_hInv_lt {h : ℝ → ℝ} (hh : IsSubHTFun h) {z x : ℝ}
    (_hz : 1 ≤ z) (hx : 0 ≤ x) (hlt : hInv h z < x) :
    z ≤ h x := by
  rw [hInv_def] at hlt
  obtain ⟨y, ⟨hy0, hzy⟩, hyx⟩ :=
    (csInf_lt_iff (bddBelow_invSet h z) (hh.nonempty_invSet z)).mp hlt
  exact hzy.trans (hh.strictMono.monotoneOn hy0 hx hyx.le)

/-- Right-inverse identity `h (hInv h z) = z` for `z ≥ 1` when `h` is continuous on `[0, ∞)`. -/
theorem h_hInv_of_continuous {h : ℝ → ℝ} (hh : IsSubHTFun h)
    (hc : ContinuousOn h (Set.Ici 0)) {z : ℝ} (hz : 1 ≤ z) :
    h (hInv h z) = z := by
  set a : ℝ := hInv h z
  have ha0 : 0 ≤ a := hh.hInv_nonneg z
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    have hmem : z ∈ Set.Icc (h 0) (h a) := ⟨hh.map_zero.symm ▸ hz, hlt.le⟩
    have hc_icc : ContinuousOn h (Set.Icc 0 a) := hc.mono fun _ hx ↦ hx.1
    obtain ⟨c, hc_mem, hcz⟩ := intermediate_value_Icc ha0 hc_icc hmem
    have hca : c < a := lt_of_le_of_ne hc_mem.2 fun heq ↦ by
      rw [heq] at hcz
      exact hlt.ne hcz.symm
    have ha_le : a ≤ c := by
      dsimp [a]
      rw [hInv_def]
      exact csInf_le (bddBelow_invSet h z) ⟨hc_mem.1, hcz.ge⟩
    exact hca.not_ge ha_le
  · have hseq : ∀ n : ℕ, z ≤ h (a + ((n : ℝ) + 1)⁻¹) := by
      intro n
      have hinv_pos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      exact hh.le_h_of_hInv_lt hz (by positivity) (by linarith)
    have htend : Tendsto (fun n : ℕ ↦ a + ((n : ℝ) + 1)⁻¹) atTop (𝓝[Set.Ici 0] a) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa only [add_zero, one_div] using
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · exact Filter.Eventually.of_forall fun n ↦ show (0 : ℝ) ≤ a + ((n : ℝ) + 1)⁻¹ by positivity
    exact ge_of_tendsto ((hc a ha0).tendsto.comp htend) (Filter.Eventually.of_forall hseq)

end IsSubHTFun

end SubHFun

/-! ### 2. Joint Filter, Sub-`h`-`T` Tractability, and Summability Equivalence -/

section SubHTTractability

/-- Joint filter capturing `x + d → ∞` over `{x : ℝ // 0 < x} × ℕ+`. -/
def jointAtTopFilter : Filter ({x : ℝ // 0 < x} × ℕ+) :=
  Filter.comap (fun q ↦ q.1.1 + (q.2 : ℝ)) atTop

/-- Definitional formula for `jointAtTopFilter`. -/
theorem jointAtTopFilter_def :
    jointAtTopFilter =
      Filter.comap (fun q : {x : ℝ // 0 < x} × ℕ+ ↦ q.1.1 + (q.2 : ℝ)) atTop := by
  rw [jointAtTopFilter]

/-- Filter-limit characterization along `jointAtTopFilter`. -/
theorem tendsto_jointAtTopFilter_iff {β : Type*} (f : {x : ℝ // 0 < x} × ℕ+ → β)
    (l : Filter β) :
    Tendsto f jointAtTopFilter l ↔
      ∀ s ∈ l, ∃ M : ℝ, ∀ (x : ℝ) (hx : 0 < x) (d : ℕ+),
        M ≤ x + (d : ℝ) → f (⟨x, hx⟩, d) ∈ s := by
  rw [jointAtTopFilter_def, Filter.tendsto_def]
  simp only [Filter.mem_comap, Filter.mem_atTop_sets]
  constructor
  · intro h s hs
    obtain ⟨t, ⟨M, hM⟩, ht⟩ := h s hs
    exact ⟨M, fun x hx d hxd ↦ ht (hM _ hxd)⟩
  · intro h s hs
    obtain ⟨M, hM⟩ := h s hs
    exact ⟨Set.Ici M, ⟨M, fun _ hle ↦ hle⟩, fun q hq ↦ hM q.1.1 q.1.2 q.2 hq⟩

variable {𝕜 : Type*} [RCLike 𝕜] {F G : ℕ+ → Type*}
  [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace 𝕜 (F d)]
  [∀ d, NormedAddCommGroup (G d)] [∀ d, InnerProductSpace 𝕜 (G d)]

/-- A linear approximation problem `sol` is sub-`h`-`T` tractable with parameter `p` if every
component of `p` is strictly positive and `h⁻¹(max 1 (comp(ε, d))) / T(ε⁻¹, d, p) → 0` as
`ε⁻¹ + d → ∞`. -/
def IsSubHTTractable (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (h : ℝ → ℝ) (p : Fin s → ℝ) : Prop :=
  (∀ j, 0 < p j) ∧
    Tendsto (fun q : {x : ℝ // 0 < x} × ℕ+ ↦
      hInv h (max 1 ((sol q.2).infoComplexity q.1.1⁻¹ : ℝ)) / T q.1.1 q.2 p)
      jointAtTopFilter (𝓝 0)

/-- Definitional equivalence for `IsSubHTTractable`. -/
theorem isSubHTTractable_def (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (h : ℝ → ℝ) (p : Fin s → ℝ) :
    IsSubHTTractable sol T h p ↔
      (∀ j, 0 < p j) ∧
        Tendsto (fun q : {x : ℝ // 0 < x} × ℕ+ ↦
          hInv h (max 1 ((sol q.2).infoComplexity q.1.1⁻¹ : ℝ)) / T q.1.1 q.2 p)
          jointAtTopFilter (𝓝 0) := by
  rw [IsSubHTTractable]

/-- Singular-value summability condition for sub-`h`-`T` tractability: every component of `p` is
strictly positive, and for every `c > 0`, the series `∑_{i ≥ 1} (h(c * T(λ_{i,d}⁻¹, d, p)))⁻¹`
converges for every `d` and is uniformly bounded in `d`. -/
def SubHTSumCond (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (h : ℝ → ℝ) (p : Fin s → ℝ) : Prop :=
  (∀ j, 0 < p j) ∧
    ∀ c > (0 : ℝ),
      (∀ d : ℕ+, Summable fun i : ℕ+ ↦ (h (c * T (singVal sol d i)⁻¹ d p))⁻¹) ∧
      BddAbove (Set.range fun d : ℕ+ ↦
        ∑' i : ℕ+, (h (c * T (singVal sol d i)⁻¹ d p))⁻¹)

/-- Definitional equivalence for `SubHTSumCond`. -/
theorem subHTSumCond_def (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (h : ℝ → ℝ) (p : Fin s → ℝ) :
    SubHTSumCond sol T h p ↔
      (∀ j, 0 < p j) ∧
        ∀ c > (0 : ℝ),
          (∀ d : ℕ+, Summable fun i : ℕ+ ↦ (h (c * T (singVal sol d i)⁻¹ d p))⁻¹) ∧
          BddAbove (Set.range fun d : ℕ+ ↦
            ∑' i : ℕ+, (h (c * T (singVal sol d i)⁻¹ d p))⁻¹) := by
  rw [SubHTSumCond]

private lemma isSubHTTractable_of_subHTSumCond
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+} {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} {h : ℝ → ℝ}
    (hT : IsBaseTractabilityFun T)
    (hTjoint : ∀ p : Fin s → ℝ, (∀ j, 0 < p j) →
      Tendsto (fun q : {x : ℝ // 0 < x} × ℕ+ ↦ T q.1.1 q.2 p) jointAtTopFilter atTop)
    (hh : IsSubHTFun h) (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n})
    {p : Fin s → ℝ} (hp : ∀ j, 0 < p j) (hsum : SubHTSumCond sol T h p) :
    IsSubHTTractable sol T h p := by
  have hp0 : ∀ j, 0 ≤ p j := fun j ↦ (hp j).le
  have hsing_pos : ∀ d i : ℕ+, 0 < singVal sol d i :=
    fun d ↦ (singVal_pos_iff_infinite sol d).mpr (hpos d)
  rw [isSubHTTractable_def]
  refine ⟨hp, ?_⟩
  rw [tendsto_jointAtTopFilter_iff]
  intro u hu
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hu
  set c : ℝ := δ / 2
  have hc : 0 < c := half_pos hδ
  obtain ⟨_, hsumc⟩ := (subHTSumCond_def sol T h p).mp hsum
  obtain ⟨hsumm, S₀, hS₀⟩ := hsumc c hc
  set S : ℝ := max S₀ 1
  have hS_ge1 : 1 ≤ S := le_max_right S₀ 1
  have hS_pos : 0 < S := zero_lt_one.trans_le hS_ge1
  have hcomp_bound : ∀ (x : ℝ) (hx : 0 < x) (d : ℕ+),
      ((sol d).infoComplexity x⁻¹ : ℝ) ≤ S * h (c * T x d p) := by
    intro x hx d
    set k : ℕ := (sol d).infoComplexity x⁻¹
    have hTxd_pos : 0 < T x d p := hT.pos hx hp0
    have hh_pos : 0 < h (c * T x d p) :=
      zero_lt_one.trans_le (hh.pos_one_le _ (mul_nonneg hc.le hTxd_pos.le))
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · rw [hk0, Nat.cast_zero]
      exact mul_nonneg hS_pos.le hh_pos.le
    · let t : Finset ℕ+ := Finset.Iio (Nat.succPNat k)
      have ht_map : t.map ⟨PNat.val, PNat.coe_injective⟩ = Finset.Ico 1 (k + 1) := by
        ext m
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_Iio, Finset.mem_Ico, t]
        constructor
        · rintro ⟨i, hi, rfl⟩
          rw [← PNat.coe_lt_coe, Nat.succPNat_coe] at hi
          exact ⟨i.pos, hi⟩
        · rintro ⟨hm1, hmk⟩
          let mp : ℕ+ := ⟨m, hm1⟩
          refine ⟨mp, ?_, rfl⟩
          rw [← PNat.coe_lt_coe, Nat.succPNat_coe]
          exact hmk
      have ht_card : t.card = k := by
        rw [← Finset.card_map ⟨PNat.val, PNat.coe_injective⟩, ht_map, Nat.card_Ico,
          Nat.add_sub_cancel]
      have ht_le : ∀ i ∈ t,
          (h (c * T x d p))⁻¹ ≤ (h (c * T (singVal sol d i)⁻¹ d p))⁻¹ := by
        intro i hi
        have hi_lt : (i : ℕ) < k + 1 := by
          simpa [t, Finset.mem_Iio, ← PNat.coe_lt_coe, Nat.succPNat_coe] using hi
        have hi_pred : (i : ℕ) - 1 < (sol d).infoComplexity x⁻¹ := by
          have hip : 0 < (i : ℕ) := i.pos
          change (i : ℕ) - 1 < k
          omega
        have hxinv_lt : x⁻¹ < singVal sol d i := by
          have hlt := (lt_infoComplexity_iff_singVal (hcomp d) (inv_pos.mpr hx) ((i : ℕ) - 1)).mp
            hi_pred
          have hsucc : Nat.succPNat ((i : ℕ) - 1) = i := PNat.succPNat_natPred i
          rwa [hsucc] at hlt
        have hlam_pos : 0 < singVal sol d i := hsing_pos d i
        have hinv_le : (singVal sol d i)⁻¹ ≤ x := by
          simpa [inv_inv] using (inv_anti₀ (inv_pos.mpr hx) hxinv_lt.le)
        have hT_le : T (singVal sol d i)⁻¹ d p ≤ T x d p :=
          hT.mono (inv_pos.mpr hlam_pos) hinv_le le_rfl hp0 fun _ ↦ le_rfl
        have hTlam_pos : 0 < T (singVal sol d i)⁻¹ d p := hT.pos (inv_pos.mpr hlam_pos) hp0
        have hcT0 : 0 ≤ c * T (singVal sol d i)⁻¹ d p := mul_nonneg hc.le hTlam_pos.le
        have hcT_le : c * T (singVal sol d i)⁻¹ d p ≤ c * T x d p :=
          mul_le_mul_of_nonneg_left hT_le hc.le
        have hh_le : h (c * T (singVal sol d i)⁻¹ d p) ≤ h (c * T x d p) :=
          hh.strictMono.monotoneOn hcT0 (hcT0.trans hcT_le) hcT_le
        have hh_lam_pos : 0 < h (c * T (singVal sol d i)⁻¹ d p) :=
          zero_lt_one.trans_le (hh.pos_one_le _ hcT0)
        exact inv_anti₀ hh_lam_pos hh_le
      have hsum_le : (k : ℝ) * (h (c * T x d p))⁻¹ ≤ S := by
        calc (k : ℝ) * (h (c * T x d p))⁻¹
            = ∑ _i ∈ t, (h (c * T x d p))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul, ht_card]
          _ ≤ ∑ i ∈ t, (h (c * T (singVal sol d i)⁻¹ d p))⁻¹ := Finset.sum_le_sum ht_le
          _ ≤ ∑' i : ℕ+, (h (c * T (singVal sol d i)⁻¹ d p))⁻¹ := by
              refine (hsumm d).sum_le_tsum t fun i _ ↦ ?_
              have hTlam_pos : 0 < T (singVal sol d i)⁻¹ d p :=
                hT.pos (inv_pos.mpr (hsing_pos d i)) hp0
              exact inv_nonneg.mpr
                (zero_le_one.trans (hh.pos_one_le _ (mul_nonneg hc.le hTlam_pos.le)))
          _ ≤ S₀ := hS₀ ⟨d, rfl⟩
          _ ≤ S := le_max_left S₀ 1
      have hmul := mul_le_mul_of_nonneg_right hsum_le hh_pos.le
      rwa [mul_assoc, inv_mul_cancel₀ hh_pos.ne', mul_one] at hmul
  have hT_large : ∃ M : ℝ, ∀ (x : ℝ) (hx : 0 < x) (d : ℕ+),
      M ≤ x + (d : ℝ) → hInv h S / c < T x d p := by
    exact (tendsto_jointAtTopFilter_iff _ _).mp (hTjoint p hp) _
      (Filter.Ioi_mem_atTop (hInv h S / c))
  obtain ⟨M, hM⟩ := hT_large
  refine ⟨M, fun x hx d hxd ↦ hball ?_⟩
  have hTxd_pos : 0 < T x d p := hT.pos hx hp0
  have hmax_le : max 1 ((sol d).infoComplexity x⁻¹ : ℝ) ≤ S * h (c * T x d p) := by
    refine max_le ?_ (hcomp_bound x hx d)
    have hh_ge1 : 1 ≤ h (c * T x d p) := hh.pos_one_le _ (mul_nonneg hc.le hTxd_pos.le)
    exact one_le_mul_of_one_le_of_one_le hS_ge1 hh_ge1
  have hh_ge1 : 1 ≤ h (c * T x d p) := hh.pos_one_le _ (mul_nonneg hc.le hTxd_pos.le)
  have hhInv_le : hInv h (max 1 ((sol d).infoComplexity x⁻¹ : ℝ)) ≤ hInv h S + c * T x d p := by
    calc hInv h (max 1 ((sol d).infoComplexity x⁻¹ : ℝ))
        ≤ hInv h (S * h (c * T x d p)) :=
          hh.hInv_mono (le_max_left _ _) (one_le_mul_of_one_le_of_one_le hS_ge1 hh_ge1) hmax_le
      _ ≤ hInv h S + hInv h (h (c * T x d p)) := hh.hInv_mul_le hS_ge1 hh_ge1
      _ = hInv h S + c * T x d p := by
          rw [hh.hInv_h (mul_nonneg hc.le hTxd_pos.le)]
  have hdiv_nonneg : 0 ≤ hInv h (max 1 ((sol d).infoComplexity x⁻¹ : ℝ)) / T x d p :=
    div_nonneg (hh.hInv_nonneg _) hTxd_pos.le
  have hdiv_lt : hInv h (max 1 ((sol d).infoComplexity x⁻¹ : ℝ)) / T x d p < δ := by
    have hS_div_lt : hInv h S / T x d p < c := by
      rw [div_lt_iff₀ hTxd_pos]
      have h1 : hInv h S / c < T x d p := hM x hx d hxd
      rwa [div_lt_iff₀ hc, mul_comm] at h1
    calc hInv h (max 1 ((sol d).infoComplexity x⁻¹ : ℝ)) / T x d p
        ≤ (hInv h S + c * T x d p) / T x d p := div_le_div_of_nonneg_right hhInv_le hTxd_pos.le
      _ = hInv h S / T x d p + c := by rw [add_div, mul_div_cancel_right₀ _ hTxd_pos.ne']
      _ < c + c := by linarith
      _ = δ := add_halves δ
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hdiv_nonneg]
  exact hdiv_lt

private lemma subHT_xMax_le_singVal_inv
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+} {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} {h : ℝ → ℝ}
    (hT : IsBaseTractabilityFun T) (hh : IsSubHTFun h)
    (hcomp : ∀ d, IsCompactOperator (sol d)) (hsing_pos : ∀ d i : ℕ+, 0 < singVal sol d i)
    {p : Fin s → ℝ} (hp0 : ∀ j, 0 ≤ p j) {c V : ℝ} (hc : 0 < c)
    (hcomp_V : ∀ (ε : ℝ) (d : ℕ+), 0 < ε → V ≤ ε⁻¹ + (d : ℝ) →
      ((sol d).infoComplexity ε : ℝ) ≤ h (c * T ε⁻¹ d p))
    (d : ℕ+) {i : ℕ+}
    (hi : Nat.floor (h (c * T (max (V - (d : ℝ)) (singVal sol d 1)⁻¹) d p)) + 1 ≤ (i : ℕ)) :
    max (V - (d : ℝ)) (singVal sol d 1)⁻¹ ≤ (singVal sol d i)⁻¹ := by
  set xMax : ℝ := max (V - (d : ℝ)) (singVal sol d 1)⁻¹
  set nStar : ℕ := Nat.floor (h (c * T xMax d p)) + 1
  refine max_le ?_ (inv_anti₀ (hsing_pos d i) (singVal_antitone sol d i.pos))
  by_cases hVd : V - (d : ℝ) ≤ 0
  · exact hVd.trans (inv_pos.mpr (hsing_pos d i)).le
  · push Not at hVd
    by_contra! hlt
    set ε : ℝ := (V - (d : ℝ))⁻¹
    have hε : 0 < ε := inv_pos.mpr hVd
    have hε_comp : ((sol d).infoComplexity ε : ℝ) ≤ h (c * T ε⁻¹ d p) :=
      hcomp_V ε d hε (by simp [ε])
    have hTε_le : T ε⁻¹ d p ≤ T xMax d p := by
      refine hT.mono (inv_pos.mpr hε) ?_ le_rfl hp0 fun _ ↦ le_rfl
      dsimp [ε, xMax]
      rw [inv_inv]
      exact le_max_left (V - (d : ℝ)) (singVal sol d 1)⁻¹
    have hcTε0 : 0 ≤ c * T ε⁻¹ d p := mul_nonneg hc.le (hT.pos (inv_pos.mpr hε) hp0).le
    have hh_le : h (c * T ε⁻¹ d p) ≤ h (c * T xMax d p) :=
      hh.strictMono.monotoneOn hcTε0 (hcTε0.trans (mul_le_mul_of_nonneg_left hTε_le hc.le))
        (mul_le_mul_of_nonneg_left hTε_le hc.le)
    have hcomp_nat : (sol d).infoComplexity ε ≤ Nat.floor (h (c * T xMax d p)) :=
      Nat.le_floor (hε_comp.trans hh_le)
    have hcomp_pred : (sol d).infoComplexity ε ≤ (i : ℕ) - 1 := by
      change (sol d).infoComplexity ε ≤ nStar - 1 at hcomp_nat
      change nStar ≤ (i : ℕ) at hi
      omega
    have hsing_le : singVal sol d i ≤ ε := by
      have hle := (infoComplexity_le_iff_singVal (hcomp d) hε ((i : ℕ) - 1)).mp hcomp_pred
      have hsucc : Nat.succPNat ((i : ℕ) - 1) = i := PNat.succPNat_natPred i
      rwa [hsucc] at hle
    have hinv_ge : V - (d : ℝ) ≤ (singVal sol d i)⁻¹ := by
      simpa [ε, inv_inv] using inv_anti₀ (hsing_pos d i) hsing_le
    exact hlt.not_ge hinv_ge

private lemma subHT_tail_sq_inv_bound
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+} {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} {h : ℝ → ℝ}
    (hT : IsBaseTractabilityFun T) (hh : IsSubHTFun h)
    (hcomp : ∀ d, IsCompactOperator (sol d)) (hsing_pos : ∀ d i : ℕ+, 0 < singVal sol d i)
    {p : Fin s → ℝ} (hp0 : ∀ j, 0 ≤ p j) {c₀ V : ℝ} (hc₀ : 0 < c₀)
    (hcomp_V : ∀ (ε : ℝ) (d : ℕ+), 0 < ε → V ≤ ε⁻¹ + (d : ℝ) →
      ((sol d).infoComplexity ε : ℝ) ≤ h ((c₀ / 4) * T ε⁻¹ d p))
    (d : ℕ+) {i : ℕ+}
    (hi : Nat.floor (h ((c₀ / 4) * T (max (V - (d : ℝ)) (singVal sol d 1)⁻¹) d p)) + 1 ≤
      (i : ℕ)) :
    (h (c₀ * T (singVal sol d i)⁻¹ d p))⁻¹ ≤ ((i : ℝ) ^ (2 : ℕ))⁻¹ := by
  set c : ℝ := c₀ / 4
  have hc : 0 < c := by positivity
  set lam : ℝ := singVal sol d i
  set xi : ℝ := lam⁻¹
  have hlam_pos : 0 < lam := hsing_pos d i
  have hxi_pos : 0 < xi := inv_pos.mpr hlam_pos
  have hTxi_pos : 0 < T xi d p := hT.pos hxi_pos hp0
  have hrc : ContinuousWithinAt (fun t ↦ T t d p) (Set.Ici xi) xi :=
    hT.rightContinuous d p xi hp0 hxi_pos
  have hnhds : {t : ℝ | T t d p < 2 * T xi d p} ∈ 𝓝[Set.Ici xi] xi :=
    hrc.tendsto (Iio_mem_nhds (by linarith : T xi d p < 2 * T xi d p))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  set t₀ : ℝ := xi + δ / 2
  have hxi_lt_t₀ : xi < t₀ := by dsimp [t₀]; linarith
  have ht₀_pos : 0 < t₀ := hxi_pos.trans hxi_lt_t₀
  have ht₀_mem : t₀ ∈ Metric.ball xi δ ∩ Set.Ici xi := by
    refine ⟨?_, hxi_lt_t₀.le⟩
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp [t₀]
    rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hTt₀_lt : T t₀ d p < 2 * T xi d p := hball ht₀_mem
  set ε : ℝ := t₀⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr ht₀_pos
  have hε_lt_lam : ε < lam := by
    simpa [ε, xi, inv_inv] using inv_strictAnti₀ hxi_pos hxi_lt_t₀
  have hxMax_le := subHT_xMax_le_singVal_inv hT hh hcomp hsing_pos hp0 hc hcomp_V d hi
  have hV_le_ε : V ≤ ε⁻¹ + (d : ℝ) := by
    have hx_le : V - (d : ℝ) ≤ xi := (le_max_left _ _).trans hxMax_le
    rw [inv_inv]
    linarith
  have hi_le_comp : (i : ℝ) ≤ ((sol d).infoComplexity ε : ℝ) := by
    have hsucc : Nat.succPNat ((i : ℕ) - 1) = i := PNat.succPNat_natPred i
    have hlt := (lt_infoComplexity_iff_singVal (hcomp d) hε_pos ((i : ℕ) - 1)).mpr (by rwa [hsucc])
    have hipos : 0 < (i : ℕ) := i.pos
    exact_mod_cast (by omega : (i : ℕ) ≤ (sol d).infoComplexity ε)
  have hcomp_le : ((sol d).infoComplexity ε : ℝ) ≤ h (c * T t₀ d p) := by
    simpa [ε, inv_inv] using hcomp_V ε d hε_pos hV_le_ε
  have hcT0 : 0 ≤ c * T t₀ d p := mul_nonneg hc.le (hT.pos ht₀_pos hp0).le
  have hcT_le : c * T t₀ d p ≤ 2 * c * T xi d p := by
    calc c * T t₀ d p ≤ c * (2 * T xi d p) := mul_le_mul_of_nonneg_left hTt₀_lt.le hc.le
      _ = 2 * c * T xi d p := by ring
  have hi_le_h2 : (i : ℝ) ≤ h (2 * c * T xi d p) :=
    hi_le_comp.trans (hcomp_le.trans (hh.strictMono.monotoneOn hcT0 (hcT0.trans hcT_le) hcT_le))
  have hh2_nonneg : 0 ≤ 2 * c * T xi d p := mul_nonneg (by positivity) hTxi_pos.le
  have hsq_le : (i : ℝ) ^ (2 : ℕ) ≤ h (c₀ * T xi d p) := by
    have hmul_sq : (i : ℝ) ^ (2 : ℕ) ≤ h (2 * c * T xi d p) * h (2 * c * T xi d p) := by
      rw [sq]
      exact mul_self_le_mul_self (Nat.cast_nonneg i) hi_le_h2
    have hsup : h (2 * c * T xi d p) * h (2 * c * T xi d p) ≤ h (c₀ * T xi d p) := by
      have heq : 2 * c * T xi d p + 2 * c * T xi d p = c₀ * T xi d p := by
        dsimp [c]
        ring
      simpa [heq] using hh.supermul (2 * c * T xi d p) (2 * c * T xi d p) hh2_nonneg hh2_nonneg
    exact hmul_sq.trans hsup
  exact inv_anti₀ (by positivity : 0 < (i : ℝ) ^ (2 : ℕ)) hsq_le

private lemma subHT_sum_bound_at_d
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+} {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} {h : ℝ → ℝ}
    (hT : IsBaseTractabilityFun T) (hh : IsSubHTFun h)
    (hcomp : ∀ d, IsCompactOperator (sol d)) (hsing_pos : ∀ d i : ℕ+, 0 < singVal sol d i)
    (hpser : Summable fun i : ℕ+ ↦ ((i : ℝ) ^ (2 : ℕ))⁻¹)
    {p : Fin s → ℝ} (hp0 : ∀ j, 0 ≤ p j) {c₀ V : ℝ} (hc₀ : 0 < c₀)
    (hcomp_V : ∀ (ε : ℝ) (d : ℕ+), 0 < ε → V ≤ ε⁻¹ + (d : ℝ) →
      ((sol d).infoComplexity ε : ℝ) ≤ h ((c₀ / 4) * T ε⁻¹ d p))
    (d : ℕ+) :
    Summable (fun i : ℕ+ ↦ (h (c₀ * T (singVal sol d i)⁻¹ d p))⁻¹) ∧
      (∑' i : ℕ+, (h (c₀ * T (singVal sol d i)⁻¹ d p))⁻¹) ≤
        h ((c₀ / 4) * T (max V 1) (Nat.floor V).succPNat p) + 1 +
          ∑' i : ℕ+, ((i : ℝ) ^ (2 : ℕ))⁻¹ := by
  set c : ℝ := c₀ / 4
  have hc : 0 < c := by positivity
  set dCap : ℕ+ := (Nat.floor V).succPNat
  let f : ℕ+ → ℝ := fun i ↦ (h (c₀ * T (singVal sol d i)⁻¹ d p))⁻¹
  have hf_nonneg : ∀ i : ℕ+, 0 ≤ f i := fun i ↦ inv_nonneg.mpr (zero_le_one.trans
    (hh.pos_one_le _ (mul_nonneg hc₀.le (hT.pos (inv_pos.mpr (hsing_pos d i)) hp0).le)))
  have hf_le_one : ∀ i : ℕ+, f i ≤ 1 := fun i ↦ inv_le_one_of_one_le₀
    (hh.pos_one_le _ (mul_nonneg hc₀.le (hT.pos (inv_pos.mpr (hsing_pos d i)) hp0).le))
  have hf_anti : ∀ i : ℕ+, f i ≤ f 1 := by
    intro i
    have hinv_le : (singVal sol d 1)⁻¹ ≤ (singVal sol d i)⁻¹ :=
      inv_anti₀ (hsing_pos d i) (singVal_antitone sol d i.pos)
    have hT1_pos : 0 < T (singVal sol d 1)⁻¹ d p := hT.pos (inv_pos.mpr (hsing_pos d 1)) hp0
    have hT_le : T (singVal sol d 1)⁻¹ d p ≤ T (singVal sol d i)⁻¹ d p :=
      hT.mono (inv_pos.mpr (hsing_pos d 1)) hinv_le le_rfl hp0 fun _ ↦ le_rfl
    have hcT1 : 0 ≤ c₀ * T (singVal sol d 1)⁻¹ d p := mul_nonneg hc₀.le hT1_pos.le
    have hcT_le : c₀ * T (singVal sol d 1)⁻¹ d p ≤ c₀ * T (singVal sol d i)⁻¹ d p :=
      mul_le_mul_of_nonneg_left hT_le hc₀.le
    have hh_le : h (c₀ * T (singVal sol d 1)⁻¹ d p) ≤ h (c₀ * T (singVal sol d i)⁻¹ d p) :=
      hh.strictMono.monotoneOn hcT1 (hcT1.trans hcT_le) hcT_le
    exact inv_anti₀ (zero_lt_one.trans_le (hh.pos_one_le _ hcT1)) hh_le
  let xMax : ℝ := max (V - (d : ℝ)) (singVal sol d 1)⁻¹
  have hxMax_pos : 0 < xMax :=
    lt_of_lt_of_le (inv_pos.mpr (hsing_pos d 1)) (le_max_right _ _)
  have hTxMax_pos : 0 < T xMax d p := hT.pos hxMax_pos hp0
  let nStar : ℕ := Nat.floor (h (c * T xMax d p)) + 1
  have hnStar_pos : 0 < nStar := Nat.succ_pos _
  have htail_bound : ∀ i : ℕ+, nStar ≤ (i : ℕ) → f i ≤ ((i : ℝ) ^ (2 : ℕ))⁻¹ :=
    fun _ hi ↦ subHT_tail_sq_inv_bound hT hh hcomp hsing_pos hp0 hc₀ hcomp_V d hi
  let nP : ℕ+ := ⟨nStar, hnStar_pos⟩
  let sFin : Finset ℕ+ := Finset.Iio nP
  have mem_sFin : ∀ i : ℕ+, i ∈ sFin ↔ (i : ℕ) < nStar := fun i ↦ by
    change i ∈ Finset.Iio nP ↔ (i : ℕ) < nStar
    rw [Finset.mem_Iio, ← PNat.coe_lt_coe]
    rfl
  have hdom_summ : Summable fun i : ℕ+ ↦
      ((i : ℝ) ^ (2 : ℕ))⁻¹ + if (i : ℕ) < nStar then (1 : ℝ) else 0 := by
    refine hpser.add (summable_of_ne_finset_zero (s := sFin) fun i hi ↦ ?_)
    have hge : ¬ (i : ℕ) < nStar := (mem_sFin i).not.mp hi
    simp [hge]
  have hf_summ : Summable f := by
    refine Summable.of_nonneg_of_le hf_nonneg (fun i ↦ ?_) hdom_summ
    by_cases hi : (i : ℕ) < nStar
    · simpa [hi] using le_add_of_nonneg_of_le (by positivity : 0 ≤ ((i : ℝ) ^ (2 : ℕ))⁻¹)
        (hf_le_one i)
    · simpa [hi] using htail_bound i (not_lt.mp hi)
  refine ⟨hf_summ, ?_⟩
  let g₁ : ℕ+ → ℝ := fun i ↦ if (i : ℕ) < nStar then f i else 0
  let g₂ : ℕ+ → ℝ := fun i ↦ if nStar ≤ (i : ℕ) then f i else 0
  have hg₁_summ : Summable g₁ := Summable.of_nonneg_of_le
    (fun i ↦ by dsimp [g₁]; split_ifs <;> [exact hf_nonneg i; exact le_rfl])
    (fun i ↦ by dsimp [g₁]; split_ifs <;> [exact le_rfl; exact hf_nonneg i]) hf_summ
  have hg₂_summ : Summable g₂ := Summable.of_nonneg_of_le
    (fun i ↦ by dsimp [g₂]; split_ifs <;> [exact hf_nonneg i; exact le_rfl])
    (fun i ↦ by dsimp [g₂]; split_ifs <;> [exact le_rfl; exact hf_nonneg i]) hf_summ
  have hf_eq : f = fun i ↦ g₁ i + g₂ i := by
    ext i; dsimp [g₁, g₂]; split_ifs <;> [omega; rw [add_zero]; rw [zero_add]; omega]
  have hs_card : sFin.card = nStar - 1 := by
    have hs_map : sFin.map ⟨PNat.val, PNat.coe_injective⟩ = Finset.Ico 1 nStar := by
      ext m
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_Ico]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i.pos, (mem_sFin i).mp hi⟩
      · rintro ⟨hm1, hmn⟩
        let mp : ℕ+ := ⟨m, hm1⟩
        exact ⟨mp, (mem_sFin mp).mpr hmn, rfl⟩
    rw [← Finset.card_map ⟨PNat.val, PNat.coe_injective⟩, hs_map, Nat.card_Ico]
  have hg₁_tsum : ∑' i : ℕ+, g₁ i = ∑ i ∈ sFin, f i := by
    rw [tsum_eq_sum (s := sFin)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [g₁, (mem_sFin i).mp hi]
    · intro i hi
      simp [g₁, (mem_sFin i).not.mp hi]
  have hg₁_bound : ∑' i : ℕ+, g₁ i ≤ h (c * T (max V 1) dCap p) + 1 := by
    rw [hg₁_tsum]
    have hhead : ∑ i ∈ sFin, f i ≤ ((nStar - 1 : ℕ) : ℝ) * f 1 := calc
      ∑ i ∈ sFin, f i ≤ ∑ _i ∈ sFin, f 1 := Finset.sum_le_sum fun i _ ↦ hf_anti i
      _ = (sFin.card : ℝ) * f 1 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((nStar - 1 : ℕ) : ℝ) * f 1 := by rw [hs_card]
    have hnStar_le : ((nStar - 1 : ℕ) : ℝ) ≤ h (c * T xMax d p) := by
      have heq : nStar - 1 = Nat.floor (h (c * T xMax d p)) := Nat.add_sub_cancel _ 1
      rw [heq]
      exact Nat.floor_le (zero_le_one.trans (hh.pos_one_le _ (mul_nonneg hc.le hTxMax_pos.le)))
    have hratio : h (c * T xMax d p) * f 1 ≤ h (c * T (max V 1) dCap p) + 1 := by
      by_cases hcase : V - (d : ℝ) ≤ (singVal sol d 1)⁻¹
      · have hx_eq : xMax = (singVal sol d 1)⁻¹ := max_eq_right hcase
        have hT1_pos : 0 < T (singVal sol d 1)⁻¹ d p :=
          hT.pos (inv_pos.mpr (hsing_pos d 1)) hp0
        have hc1 : 0 ≤ c * T (singVal sol d 1)⁻¹ d p := mul_nonneg hc.le hT1_pos.le
        have hc_le : c * T (singVal sol d 1)⁻¹ d p ≤ c₀ * T (singVal sol d 1)⁻¹ d p :=
          mul_le_mul_of_nonneg_right (by dsimp [c]; linarith) hT1_pos.le
        have hh_le : h (c * T (singVal sol d 1)⁻¹ d p) ≤ h (c₀ * T (singVal sol d 1)⁻¹ d p) :=
          hh.strictMono.monotoneOn hc1 (hc1.trans hc_le) hc_le
        have hh0_pos : 0 < h (c₀ * T (singVal sol d 1)⁻¹ d p) :=
          zero_lt_one.trans_le (hh.pos_one_le _ (hc1.trans hc_le))
        have hmul_le1 : h (c * T xMax d p) * f 1 ≤ 1 := by
          rw [hx_eq]
          dsimp [f]
          rw [← div_eq_mul_inv, div_le_one hh0_pos]
          exact hh_le
        have hnonneg : 0 ≤ h (c * T (max V 1) dCap p) :=
          zero_le_one.trans (hh.pos_one_le _ (mul_nonneg hc.le (hT.pos (by positivity) hp0).le))
        linarith
      · push Not at hcase
        have hx_eq : xMax = V - (d : ℝ) := max_eq_left hcase.le
        have hd_lt_V : (d : ℝ) < V := by
          have h1_pos : 0 < (singVal sol d 1)⁻¹ := inv_pos.mpr (hsing_pos d 1)
          linarith
        have hd_le_dCap : d ≤ dCap := by
          change (d : ℕ) ≤ Nat.floor V + 1
          exact_mod_cast (hd_lt_V.trans (Nat.lt_floor_add_one V)).le
        have hxMax_le_V : xMax ≤ max V 1 := by
          rw [hx_eq]
          exact le_trans (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))]) (le_max_left V 1)
        have hT_le : T xMax d p ≤ T (max V 1) dCap p :=
          hT.mono hxMax_pos hxMax_le_V hd_le_dCap hp0 fun _ ↦ le_rfl
        have hcTx0 : 0 ≤ c * T xMax d p := mul_nonneg hc.le hTxMax_pos.le
        have hcT_le : c * T xMax d p ≤ c * T (max V 1) dCap p :=
          mul_le_mul_of_nonneg_left hT_le hc.le
        have hh_le : h (c * T xMax d p) ≤ h (c * T (max V 1) dCap p) :=
          hh.strictMono.monotoneOn hcTx0 (hcTx0.trans hcT_le) hcT_le
        have hh_mul : h (c * T xMax d p) * f 1 ≤ h (c * T xMax d p) :=
          mul_le_of_le_one_right (zero_le_one.trans (hh.pos_one_le _ hcTx0)) (hf_le_one 1)
        linarith
    exact hhead.trans ((mul_le_mul_of_nonneg_right hnStar_le (hf_nonneg 1)).trans hratio)
  have hg₂_bound : ∑' i : ℕ+, g₂ i ≤ ∑' i : ℕ+, ((i : ℝ) ^ (2 : ℕ))⁻¹ := by
    refine hg₂_summ.tsum_le_tsum (fun i ↦ ?_) hpser
    dsimp [g₂]
    split_ifs with hge
    · exact htail_bound i hge
    · positivity
  calc ∑' i : ℕ+, f i = ∑' i : ℕ+, (g₁ i + g₂ i) := by rw [hf_eq]
    _ = ∑' i : ℕ+, g₁ i + ∑' i : ℕ+, g₂ i := hg₁_summ.tsum_add hg₂_summ
    _ ≤ (h (c * T (max V 1) dCap p) + 1) + ∑' i : ℕ+, ((i : ℝ) ^ (2 : ℕ))⁻¹ :=
        add_le_add hg₁_bound hg₂_bound

private lemma subHTSumCond_of_isSubHTTractable
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+} {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} {h : ℝ → ℝ}
    (hT : IsBaseTractabilityFun T) (hh : IsSubHTFun h)
    (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n})
    {p : Fin s → ℝ} (hp : ∀ j, 0 < p j) (htract : IsSubHTTractable sol T h p) :
    SubHTSumCond sol T h p := by
  have hp0 : ∀ j, 0 ≤ p j := fun j ↦ (hp j).le
  have hsing_pos : ∀ d i : ℕ+, 0 < singVal sol d i :=
    fun d ↦ (singVal_pos_iff_infinite sol d).mpr (hpos d)
  have hpser : Summable fun i : ℕ+ ↦ ((i : ℝ) ^ (2 : ℕ))⁻¹ :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective PNat.coe_injective
  rw [subHTSumCond_def]
  refine ⟨hp, fun c₀ hc₀ ↦ ?_⟩
  set c : ℝ := c₀ / 4
  have hc : 0 < c := by positivity
  have hlim : Tendsto (fun q : {x : ℝ // 0 < x} × ℕ+ ↦
      hInv h (max 1 ((sol q.2).infoComplexity q.1.1⁻¹ : ℝ)) / T q.1.1 q.2 p)
      jointAtTopFilter (𝓝 0) := ((isSubHTTractable_def _ _ _ _).mp htract).2
  obtain ⟨V₀, hV₀⟩ := (tendsto_jointAtTopFilter_iff _ _).mp hlim _ (Iio_mem_nhds hc)
  set V : ℝ := max V₀ 1
  have hcomp_V : ∀ (ε : ℝ) (d : ℕ+), 0 < ε → V ≤ ε⁻¹ + (d : ℝ) →
      ((sol d).infoComplexity ε : ℝ) ≤ h (c * T ε⁻¹ d p) := by
    intro ε d hε hVd
    have hεinv_pos : 0 < ε⁻¹ := inv_pos.mpr hε
    have hlt := hV₀ ε⁻¹ hεinv_pos d ((le_max_left V₀ 1).trans hVd)
    have hTpos : 0 < T ε⁻¹ d p := hT.pos hεinv_pos hp0
    have hmul : hInv h (max 1 ((sol d).infoComplexity ε : ℝ)) < c * T ε⁻¹ d p := by
      simpa [inv_inv] using (div_lt_iff₀ hTpos).mp hlt
    have hmax := hh.le_h_of_hInv_lt (le_max_left _ _) (mul_nonneg hc.le hTpos.le) hmul
    exact (le_max_right 1 _).trans hmax
  have hd_bound := fun d : ℕ+ ↦
    subHT_sum_bound_at_d hT hh hcomp hsing_pos hpser hp0 hc₀ hcomp_V d
  exact ⟨fun d ↦ (hd_bound d).1,
    h (c * T (max V 1) (Nat.floor V).succPNat p) + 1 + ∑' i : ℕ+, ((i : ℝ) ^ (2 : ℕ))⁻¹,
    by rintro _ ⟨d, rfl⟩; exact (hd_bound d).2⟩

/-- **Sub-`h`-`T` tractability characterization**: under `IsBaseTractabilityFun T`, joint
divergence of `T` along `jointAtTopFilter`, `IsSubHTFun h`, compactness, and infinitely many
positive singular values, a linear problem is sub-`h`-`T` tractable at `p > 0` if and only if
the uniform exponential-type singular-value sum condition `SubHTSumCond` holds for all `c > 0`. -/
theorem isSubHTTractable_iff
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+} {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} {h : ℝ → ℝ}
    (hT : IsBaseTractabilityFun T)
    (hTjoint : ∀ p : Fin s → ℝ, (∀ j, 0 < p j) →
      Tendsto (fun q : {x : ℝ // 0 < x} × ℕ+ ↦ T q.1.1 q.2 p) jointAtTopFilter atTop)
    (hh : IsSubHTFun h) (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n})
    {p : Fin s → ℝ} (hp : ∀ j, 0 < p j) :
    IsSubHTTractable sol T h p ↔ SubHTSumCond sol T h p :=
  ⟨subHTSumCond_of_isSubHTTractable hT hh hcomp hpos hp,
    isSubHTTractable_of_subHTSumCond hT hTjoint hh hcomp hpos hp⟩

end SubHTTractability

/-! ### 3. Weak Tractability Specialization -/

section WeakTractability

/-- Tractability function `T(x, d, p) = max(1, x) ^ p₀ + d ^ p₁` for `(p₀, p₁)`-weak
tractability. -/
noncomputable def weakTractFun (x : ℝ) (d : ℕ+) (p : Fin 2 → ℝ) : ℝ :=
  max 1 x ^ p 0 + (d : ℝ) ^ p 1

/-- Definitional formula for `weakTractFun`. -/
theorem weakTractFun_def (x : ℝ) (d : ℕ+) (p : Fin 2 → ℝ) :
    weakTractFun x d p = max 1 x ^ p 0 + (d : ℝ) ^ p 1 := by
  rw [weakTractFun]

private lemma weakTractFun_pos {x : ℝ} (d : ℕ+) (p : Fin 2 → ℝ) :
    0 < weakTractFun x d p := by
  rw [weakTractFun_def]
  have h1 : 0 < max 1 x ^ p 0 :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 x)) _
  have h2 : 0 < (d : ℝ) ^ p 1 := Real.rpow_pos_of_pos (Nat.cast_pos.mpr d.pos) _
  exact add_pos h1 h2

private lemma weakTractFun_mono {x₁ x₂ : ℝ} {d₁ d₂ : ℕ+} {p₁ p₂ : Fin 2 → ℝ}
    (hx : x₁ ≤ x₂) (hd : d₁ ≤ d₂) (hp₁ : ∀ j, 0 ≤ p₁ j) (hp : ∀ j, p₁ j ≤ p₂ j) :
    weakTractFun x₁ d₁ p₁ ≤ weakTractFun x₂ d₂ p₂ := by
  rw [weakTractFun_def, weakTractFun_def]
  have hm1 : 1 ≤ max 1 x₁ := le_max_left 1 x₁
  have hm_le : max 1 x₁ ≤ max 1 x₂ := max_le_max_left 1 hx
  have h0_nn : 0 ≤ p₂ 0 := (hp₁ 0).trans (hp 0)
  have hx_rpow : max 1 x₁ ^ p₁ 0 ≤ max 1 x₂ ^ p₂ 0 :=
    (Real.rpow_le_rpow_of_exponent_le hm1 (hp 0)).trans
      (Real.rpow_le_rpow (zero_le_one.trans hm1) hm_le h0_nn)
  have hd1_ge1 : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast d₁.pos
  have hd_le : (d₁ : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd
  have h1_nn : 0 ≤ p₂ 1 := (hp₁ 1).trans (hp 1)
  have hd_rpow : (d₁ : ℝ) ^ p₁ 1 ≤ (d₂ : ℝ) ^ p₂ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hd1_ge1 (hp 1)).trans
      (Real.rpow_le_rpow (zero_le_one.trans hd1_ge1) hd_le h1_nn)
  exact add_le_add hx_rpow hd_rpow

private lemma weakTractFun_tendsto_top (d : ℕ+) (p : Fin 2 → ℝ) (hp : ∀ j, 0 < p j) :
    Tendsto (fun x ↦ weakTractFun x d p) atTop atTop := by
  simp_rw [weakTractFun_def]
  have hpow : Tendsto (fun x : ℝ ↦ x ^ p 0) atTop atTop := tendsto_rpow_atTop (hp 0)
  have hmax : Tendsto (fun x : ℝ ↦ max 1 x ^ p 0) atTop atTop := by
    refine hpow.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    rw [max_eq_right hx]
  exact hmax.atTop_add tendsto_const_nhds

private lemma weakTractFun_rightContinuous (d : ℕ+) (p : Fin 2 → ℝ) (x : ℝ) :
    ContinuousWithinAt (fun t ↦ weakTractFun t d p) (Set.Ici x) x := by
  simp_rw [weakTractFun_def]
  have hcont : Continuous fun t : ℝ ↦ max 1 t ^ p 0 + (d : ℝ) ^ p 1 := by
    refine Continuous.add ?_ continuous_const
    refine (continuous_const.max continuous_id).rpow_const fun t ↦ Or.inl ?_
    exact (lt_of_lt_of_le zero_lt_one (le_max_left 1 t)).ne'
  exact hcont.continuousAt.continuousWithinAt

/-- `weakTractFun` satisfies `IsBaseTractabilityFun`. -/
theorem isBaseTractabilityFun_weakTractFun : IsBaseTractabilityFun (s := 2) weakTractFun where
  pos {_ d p} _ _ := weakTractFun_pos d p
  mono {_ _ _ _ _ _} _ hx hd hp₁ hp := weakTractFun_mono hx hd hp₁ hp
  tZero_pos := by
    let T₂ : ℝ → ℕ+ → (Fin ((2 : ℕ+) : ℕ) → ℝ) → ℝ := fun x d p ↦ weakTractFun x d p
    change 0 < TZero T₂ 1 0
    rw [TZero_def]
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) ?_
    refine le_csInf ⟨T₂ 1 1 0, 1, zero_lt_one, rfl⟩ ?_
    rintro _ ⟨x, _, rfl⟩
    change 2 ≤ weakTractFun x 1 (0 : Fin 2 → ℝ)
    rw [weakTractFun_def]
    simp only [Pi.zero_apply, Real.rpow_zero]
    norm_num
  tendsto_top d p hp := weakTractFun_tendsto_top d p hp
  rightContinuous d p x _ _ := weakTractFun_rightContinuous d p x

/-- `weakTractFun` tends to `∞` along `jointAtTopFilter` whenever both
exponents in `p` are strictly positive. -/
theorem tendsto_jointAtTop_weakTractFun (p : Fin 2 → ℝ) (hp : ∀ j, 0 < p j) :
    Tendsto (fun q : {x : ℝ // 0 < x} × ℕ+ ↦ weakTractFun q.1.1 q.2 p) jointAtTopFilter atTop := by
  rw [tendsto_jointAtTopFilter_iff]
  intro s hs
  obtain ⟨B, hB⟩ := Filter.mem_atTop_sets.mp hs
  set B₀ : ℝ := max B 0
  set M₁ : ℝ := max 1 (B₀ ^ (p 0)⁻¹)
  set M₂ : ℝ := max 1 (B₀ ^ (p 1)⁻¹)
  refine ⟨M₁ + M₂, fun x _ d hxd ↦ hB (weakTractFun x d p) ?_⟩
  rw [weakTractFun_def]
  have hp0 : 0 < p 0 := hp 0
  have hp1 : 0 < p 1 := hp 1
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  have hB_le : B ≤ B₀ := le_max_left B 0
  have hx_nonneg : 0 ≤ max 1 x ^ p 0 := Real.rpow_nonneg (by positivity) _
  have hd_nonneg : 0 ≤ (d : ℝ) ^ p 1 := Real.rpow_nonneg (Nat.cast_nonneg d) _
  rcases le_total M₁ x with hxM₁ | hxM₁
  · have hM₁_pos : 0 ≤ M₁ := zero_le_one.trans (le_max_left _ _)
    have h1 : B₀ ≤ x ^ p 0 := by
      calc B₀ = (B₀ ^ (p 0)⁻¹) ^ p 0 := (Real.rpow_inv_rpow hB₀ hp0.ne').symm
        _ ≤ M₁ ^ p 0 := Real.rpow_le_rpow (Real.rpow_nonneg hB₀ _) (le_max_right _ _) hp0.le
        _ ≤ x ^ p 0 := Real.rpow_le_rpow hM₁_pos hxM₁ hp0.le
    have h2 : x ^ p 0 ≤ max 1 x ^ p 0 :=
      Real.rpow_le_rpow (by linarith [zero_le_one.trans (le_max_left 1 (B₀ ^ (p 0)⁻¹))])
        (le_max_right 1 x) hp0.le
    exact hB_le.trans (h1.trans (h2.trans (le_add_of_nonneg_right hd_nonneg)))
  · have hdM₂ : M₂ ≤ (d : ℝ) := by linarith
    have hM₂_pos : 0 ≤ M₂ := zero_le_one.trans (le_max_left _ _)
    have h1 : B₀ ≤ (d : ℝ) ^ p 1 := by
      calc B₀ = (B₀ ^ (p 1)⁻¹) ^ p 1 := (Real.rpow_inv_rpow hB₀ hp1.ne').symm
        _ ≤ M₂ ^ p 1 := Real.rpow_le_rpow (Real.rpow_nonneg hB₀ _) (le_max_right _ _) hp1.le
        _ ≤ (d : ℝ) ^ p 1 := Real.rpow_le_rpow hM₂_pos hdM₂ hp1.le
    exact hB_le.trans (h1.trans (le_add_of_nonneg_left hx_nonneg))

/-- The exponential function `Real.exp` satisfies `IsSubHTFun`. -/
theorem isSubHTFun_exp : IsSubHTFun Real.exp where
  pos_one_le _ hx := Real.one_le_exp hx
  strictMono := Real.exp_strictMono.strictMonoOn (Set.Ici 0)
  map_zero := Real.exp_zero
  supermul x y _ _ := (Real.exp_add x y).ge

/-- For `z ≥ 1`, the generalized inverse `hInv Real.exp z` equals `Real.log z`. -/
theorem hInv_exp {z : ℝ} (hz : 1 ≤ z) :
    hInv Real.exp z = Real.log z := by
  calc hInv Real.exp z
      = hInv Real.exp (Real.exp (Real.log z)) := by
        rw [Real.exp_log (zero_lt_one.trans_le hz)]
    _ = Real.log z := isSubHTFun_exp.hInv_h (Real.log_nonneg hz)

variable {𝕜 : Type*} [RCLike 𝕜] {F G : ℕ+ → Type*}
  [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace 𝕜 (F d)]
  [∀ d, NormedAddCommGroup (G d)] [∀ d, InnerProductSpace 𝕜 (G d)]

/-- **Weak tractability characterization**: for compact operators `sol d` with infinitely many
positive singular values and `s, t > 0`, `(s, t)`-weak tractability (with `max 1` guarding `\log`)
holds if and only if for every `c > 0`,
`∑_{i ≥ 1} exp(-c * (max 1 (λ_{i,d}⁻¹) ^ s + d ^ t))` converges for each `d` and is uniformly
bounded in `d`. -/
theorem weakTractable_iff
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n})
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun q : {x : ℝ // 0 < x} × ℕ+ ↦
        Real.log (max 1 ((sol q.2).infoComplexity q.1.1⁻¹ : ℝ)) / (q.1.1 ^ s + (q.2 : ℝ) ^ t))
        jointAtTopFilter (𝓝 0) ↔
      ∀ c > (0 : ℝ),
        (∀ d : ℕ+, Summable fun i : ℕ+ ↦
          Real.exp (-c * (max 1 (singVal sol d i)⁻¹ ^ s + (d : ℝ) ^ t))) ∧
        BddAbove (Set.range fun d : ℕ+ ↦
          ∑' i : ℕ+, Real.exp (-c * (max 1 (singVal sol d i)⁻¹ ^ s + (d : ℝ) ^ t))) := by
  let p₂ : Fin ((2 : ℕ+) : ℕ) → ℝ := Fin.cases s (fun _ ↦ t)
  let T₂ : ℝ → ℕ+ → (Fin ((2 : ℕ+) : ℕ) → ℝ) → ℝ := fun x d q ↦ weakTractFun x d q
  have hp : ∀ j : Fin ((2 : ℕ+) : ℕ), 0 < p₂ j := Fin.forall_fin_two.mpr ⟨hs, ht⟩
  have hmain := isSubHTTractable_iff (sol := sol) (s := 2) (T := T₂)
    isBaseTractabilityFun_weakTractFun tendsto_jointAtTop_weakTractFun
    isSubHTFun_exp hcomp hpos hp
  have hweak_T₂ : ∀ (x : ℝ) (d : ℕ+), T₂ x d p₂ = max 1 x ^ s + (d : ℝ) ^ t := fun x d ↦ by
    dsimp [T₂]
    rw [weakTractFun_def]
    rfl
  have hlhs : IsSubHTTractable (s := 2) sol T₂ Real.exp p₂ ↔
      Tendsto (fun q : {x : ℝ // 0 < x} × ℕ+ ↦
        Real.log (max 1 ((sol q.2).infoComplexity q.1.1⁻¹ : ℝ)) / (q.1.1 ^ s + (q.2 : ℝ) ^ t))
        jointAtTopFilter (𝓝 0) := by
    rw [isSubHTTractable_def]
    simp only [hp, forall_const, true_and]
    let f₁ : {x : ℝ // 0 < x} × ℕ+ → ℝ := fun q ↦
      Real.log (max 1 ((sol q.2).infoComplexity q.1.1⁻¹ : ℝ)) / (q.1.1 ^ s + (q.2 : ℝ) ^ t)
    let f₂ : {x : ℝ // 0 < x} × ℕ+ → ℝ := fun q ↦
      hInv Real.exp (max 1 ((sol q.2).infoComplexity q.1.1⁻¹ : ℝ)) / T₂ q.1.1 q.2 p₂
    change Tendsto f₂ jointAtTopFilter (𝓝 0) ↔ Tendsto f₁ jointAtTopFilter (𝓝 0)
    have hf₂_eq : f₂ = fun q ↦
        Real.log (max 1 ((sol q.2).infoComplexity q.1.1⁻¹ : ℝ)) /
          (max 1 q.1.1 ^ s + (q.2 : ℝ) ^ t) := by
      ext q
      dsimp [f₂]
      rw [hInv_exp (le_max_left _ _), hweak_T₂]
    have hbound : ∀ q : {x : ℝ // 0 < x} × ℕ+,
        0 ≤ f₂ q ∧ f₂ q ≤ f₁ q ∧ f₁ q ≤ 2 * f₂ q := by
      intro q
      have hnum_nn : 0 ≤ Real.log (max 1 ((sol q.2).infoComplexity q.1.1⁻¹ : ℝ)) :=
        Real.log_nonneg (le_max_left _ _)
      have hxs_nn : 0 ≤ q.1.1 ^ s := Real.rpow_nonneg q.1.2.le s
      have hd₁_pos : 0 < q.1.1 ^ s + (q.2 : ℝ) ^ t :=
        add_pos (Real.rpow_pos_of_pos q.1.2 s) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr q.2.pos) t)
      have hm_le : max 1 q.1.1 ^ s ≤ 1 + q.1.1 ^ s := by
        rcases le_total q.1.1 1 with hqx | hqx
        · rw [max_eq_left hqx, Real.one_rpow]
          exact le_add_of_nonneg_right hxs_nn
        · rw [max_eq_right hqx]
          exact le_add_of_nonneg_left zero_le_one
      have hdt_ge1 : (1 : ℝ) ≤ (q.2 : ℝ) ^ t :=
        Real.one_le_rpow (by exact_mod_cast q.2.pos) ht.le
      have hd₁_le_d₂ : q.1.1 ^ s + (q.2 : ℝ) ^ t ≤ max 1 q.1.1 ^ s + (q.2 : ℝ) ^ t :=
        add_le_add (Real.rpow_le_rpow q.1.2.le (le_max_right 1 q.1.1) hs.le) le_rfl
      have hd₂_le : max 1 q.1.1 ^ s + (q.2 : ℝ) ^ t ≤ 2 * (q.1.1 ^ s + (q.2 : ℝ) ^ t) := by
        linarith
      have hd₂_pos : 0 < max 1 q.1.1 ^ s + (q.2 : ℝ) ^ t := hd₁_pos.trans_le hd₁_le_d₂
      have hf₂_nn : 0 ≤ f₂ q := by
        rw [hf₂_eq]
        exact div_nonneg hnum_nn hd₂_pos.le
      have hf₂_le : f₂ q ≤ f₁ q := by
        rw [hf₂_eq]
        exact div_le_div_of_nonneg_left hnum_nn hd₁_pos hd₁_le_d₂
      have hf₁_le : f₁ q ≤ 2 * f₂ q := by
        rw [hf₂_eq, mul_div_assoc']
        rw [div_le_div_iff₀ hd₁_pos hd₂_pos]
        calc Real.log (max 1 ((sol q.2).infoComplexity q.1.1⁻¹ : ℝ)) *
              (max 1 q.1.1 ^ s + (q.2 : ℝ) ^ t)
            ≤ Real.log (max 1 ((sol q.2).infoComplexity q.1.1⁻¹ : ℝ)) *
                (2 * (q.1.1 ^ s + (q.2 : ℝ) ^ t)) :=
              mul_le_mul_of_nonneg_left hd₂_le hnum_nn
          _ = 2 * Real.log (max 1 ((sol q.2).infoComplexity q.1.1⁻¹ : ℝ)) *
                (q.1.1 ^ s + (q.2 : ℝ) ^ t) := by ring
      exact ⟨hf₂_nn, hf₂_le, hf₁_le⟩
    constructor
    · intro hlim₂
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (tendsto_const_nhds : Tendsto (fun _ : {x : ℝ // 0 < x} × ℕ+ ↦ (0 : ℝ)) _ (𝓝 0))
        (by simpa using hlim₂.const_mul 2)
        (fun q ↦ (hbound q).1.trans (hbound q).2.1)
        (fun q ↦ (hbound q).2.2)
    · intro hlim₁
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (tendsto_const_nhds : Tendsto (fun _ : {x : ℝ // 0 < x} × ℕ+ ↦ (0 : ℝ)) _ (𝓝 0))
        hlim₁
        (fun q ↦ (hbound q).1)
        (fun q ↦ (hbound q).2.1)
  have hrhs : SubHTSumCond (s := 2) sol T₂ Real.exp p₂ ↔
      ∀ c > (0 : ℝ),
        (∀ d : ℕ+, Summable fun i : ℕ+ ↦
          Real.exp (-c * (max 1 (singVal sol d i)⁻¹ ^ s + (d : ℝ) ^ t))) ∧
        BddAbove (Set.range fun d : ℕ+ ↦
          ∑' i : ℕ+, Real.exp (-c * (max 1 (singVal sol d i)⁻¹ ^ s + (d : ℝ) ^ t))) := by
    rw [subHTSumCond_def]
    simp only [hp, forall_const, true_and, hweak_T₂, ← Real.exp_neg, neg_mul_eq_neg_mul]
  exact (hlhs.symm.trans hmain).trans hrhs

end WeakTractability

end Papers.arxiv_2310_17777

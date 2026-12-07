module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Jun Gao, Hong Liu, "Many
   Hamiltonian subsets in large graphs with given density", arXiv:2301.07467
   (arXiv:2301.07467v1), https://arxiv.org/abs/2301.07467,
   DOI: https://doi.org/10.1017/s0963548323000317. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07467.ChainAndWheel
public import Papers.arxiv_2301_07467.Defs
public import Papers.arxiv_2301_07467.DisjointCycles

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Large Wheels in Sublinear Expanders and Heavy Vertices (`arXiv:2301.07467v1`)

This module formalizes under standard Lean axioms the wheel-embedding theorem in
Komlós–Szemerédi sublinear expanders and the existence of a vertex belonging to exponentially many
Hamiltonian subsets in graphs of given crux order from Stijn Cambie, Jun Gao, and Hong Liu,
*Many Hamiltonian subsets in large graphs with given density* (`arXiv:2301.07467v1`):

1. **Large wheels in $(\varepsilon_1, 15)$-expanders (`exists_wheel_in_sublinearExpander`)**:
   combining the disjoint-cycles construction (`exists_many_disjoint_cycles`) with the cycle-DFS
   chain and wheel closure (`exists_wheel_of_disjoint_cycles`) yields an $\ell$-wheel in any
   sufficiently large $(\varepsilon_1, 15)$-expander $H$ ($0 < \varepsilon_1 < 1$) of order $n$
   with $\ell \ge (\varepsilon_1 / 20)^{16} (2 n / \log^{16} n)$.
2. **Polylogarithmic growth and heavy-vertex theorem (`exists_vertex_many_hamiltonianSubsets`)**:
   for every $0 < \alpha < 1 / 2$, every finite simple graph $G$ of sufficiently large average
   degree $d$ contains a vertex lying in at least $2^{\beta t / \log^{16} t}$ distinct Hamiltonian
   subsets, where $t = c_\alpha(G)$ and $\beta = (6000 \log 3)^{-16}$.
3. **Single-step heavy-vertex extraction for dense induced complements and bipartite cuts**:
   `exists_heavy_vertex_induce_compl` and `exists_heavy_vertex_bipartiteSubgraph`, providing the
   iterative building blocks for Strategies 1 and 2 of the main theorem.

## Main declarations

- `Papers.«arxiv-2301.07467».exists_wheel_in_sublinearExpander`
- `Papers.«arxiv-2301.07467».exists_vertex_many_hamiltonianSubsets`
- `Papers.«arxiv-2301.07467».exists_main_parameters`
- `Papers.«arxiv-2301.07467».exists_heavy_vertex_induce_compl`,
  `Papers.«arxiv-2301.07467».exists_heavy_vertex_bipartiteSubgraph`

## Source correspondence

- Section 2.2 & Section 3 (`main.tex`, `arXiv:2301.07467v1`, lines 277–279, 633–634,
  `\label{thr:expander-cycle}`): `exists_wheel_in_sublinearExpander`.
- Section 1 & Section 3 (`main.tex`, `arXiv:2301.07467v1`, lines 119–121, 636–643,
  `\label{cor:cycles with v}`): `exists_vertex_many_hamiltonianSubsets`.
- Section 4 (`main.tex`, `arXiv:2301.07467v1`, lines 651–684, `\label{sec:mainthr}`):
  `exists_main_parameters`, `exists_heavy_vertex_induce_compl`,
  `exists_heavy_vertex_bipartiteSubgraph`.
-/

public section

open Filter Finset Function SimpleGraph
open scoped BigOperators Topology

namespace Papers.arxiv_2301_07467

universe u

/-! ### 1. Large Wheels in $(\varepsilon_1, 15)$-Sublinear Expanders -/

section ExpanderWheel

/-- Every $(\varepsilon_1, 15)$-sublinear expander $H$ ($0 < \varepsilon_1 < 1$) of sufficiently
large order $n = |V|$ contains an $\ell$-wheel with
$\ell \ge (\varepsilon_1 / 20)^{16} (2 n / \log^{16} n)$. -/
theorem exists_wheel_in_sublinearExpander {ε₁ : ℝ} (hε₀ : 0 < ε₁) (hε₁ : ε₁ < 1) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (H : SimpleGraph V),
      N₀ ≤ Fintype.card V → IsSublinearExpander H ε₁ 15 →
      ∃ (l : ℕ) (_ : Wheel H l),
        (ε₁ / 20) ^ 16 *
          (2 * (Fintype.card V : ℝ) / (Real.log (Fintype.card V : ℝ)) ^ 16) ≤ (l : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := exists_many_disjoint_cycles.{u} hε₀ hε₁
  obtain ⟨N₂, hN₂⟩ := exists_wheel_of_disjoint_cycles.{u} hε₀ hε₁
  refine ⟨max N₁ N₂, fun {V} _ H hN hexp ↦ ?_⟩
  obtain ⟨m_cyc, roots, cycles, hm_ge, hcyc_all, hdisj⟩ :=
    hN₁ H ((le_max_left N₁ N₂).trans hN) hexp
  exact hN₂ H ((le_max_right N₁ N₂).trans hN) hexp roots cycles hm_ge
    (fun i ↦ (hcyc_all i).1)
    (fun i ↦ (hcyc_all i).2)
    (fun i j hij v hvi hvj ↦ hdisj i j hij hvi hvj)

end ExpanderWheel

/-! ### 2. Polylogarithmic Monotonicity and Parameter Selection -/

section PolylogEstimates

private lemma u_div_log_mono {u w : ℝ} (hu : Real.exp 1 ≤ u) (huw : u ≤ w) :
    u / Real.log u ≤ w / Real.log w := by
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu
  have hw_pos : 0 < w := lt_of_lt_of_le hu_pos huw
  have hlogu : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu_pos).mpr hu
  have hlogw : 1 ≤ Real.log w := hlogu.trans (Real.log_le_log hu_pos huw)
  have hanti := (div_le_div_iff₀ hw_pos hu_pos).mp
    (Real.log_div_self_antitoneOn hu (hu.trans huw) huw)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

private lemma log_rpow_inv {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : k ≠ 0) :
    (k : ℝ) * Real.log (x ^ (1 / (k : ℝ))) = Real.log x := by
  rw [Real.log_rpow hx]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  field_simp [hk_ne]

private lemma div_log_pow16_mono {x y : ℝ} (hx : Real.exp 16 ≤ x) (hxy : x ≤ y) :
    x / (Real.log x) ^ 16 ≤ y / (Real.log y) ^ 16 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 16) hx
  have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
  let u := x ^ (1 / (16 : ℝ))
  let w := y ^ (1 / (16 : ℝ))
  have hexp1 : Real.exp 1 = (Real.exp 16) ^ (1 / (16 : ℝ)) := by
    rw [← Real.exp_mul]; norm_num
  have hu_ge : Real.exp 1 ≤ u :=
    hexp1 ▸ Real.rpow_le_rpow (Real.exp_pos 16).le hx (by positivity)
  have huw : u ≤ w := Real.rpow_le_rpow hx_pos.le hxy (by positivity)
  have hu_pow : u ^ 16 = x := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
  have hw_pow : w ^ 16 = y := by
    dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]; norm_num
  have hlogx : Real.log x = 16 * Real.log u := (log_rpow_inv hx_pos (k := 16) (by decide)).symm
  have hlogy : Real.log y = 16 * Real.log w := (log_rpow_inv hy_pos (k := 16) (by decide)).symm
  have hx_eq : x / (Real.log x) ^ 16 = (1 / 16 : ℝ) ^ 16 * (u / Real.log u) ^ 16 := by
    rw [hlogx, ← hu_pow, mul_pow, div_pow]; ring
  have hy_eq : y / (Real.log y) ^ 16 = (1 / 16 : ℝ) ^ 16 * (w / Real.log w) ^ 16 := by
    rw [hlogy, ← hw_pow, mul_pow, div_pow]; ring
  rw [hx_eq, hy_eq]
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu_ge
  have hlogu_pos : 0 < Real.log u :=
    lt_of_lt_of_le zero_lt_one ((Real.le_log_iff_exp_le hu_pos).mpr hu_ge)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (u_div_log_mono hu_ge huw) 16) (by positivity)

private lemma sqrt_div_log_pow16_mono {x y : ℝ} (hx : Real.exp 32 ≤ x) (hxy : x ≤ y) :
    Real.sqrt x / (Real.log x) ^ 16 ≤ Real.sqrt y / (Real.log y) ^ 16 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 32) hx
  have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
  let u := x ^ (1 / (32 : ℝ))
  let w := y ^ (1 / (32 : ℝ))
  have hexp1 : Real.exp 1 = (Real.exp 32) ^ (1 / (32 : ℝ)) := by
    rw [← Real.exp_mul]; norm_num
  have hu_ge : Real.exp 1 ≤ u :=
    hexp1 ▸ Real.rpow_le_rpow (Real.exp_pos 32).le hx (by positivity)
  have huw : u ≤ w := Real.rpow_le_rpow hx_pos.le hxy (by positivity)
  have hu_pow : u ^ 16 = Real.sqrt x := by
    dsimp [u]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
  have hw_pow : w ^ 16 = Real.sqrt y := by
    dsimp [w]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]; norm_num
  have hlogx : Real.log x = 32 * Real.log u := (log_rpow_inv hx_pos (k := 32) (by decide)).symm
  have hlogy : Real.log y = 32 * Real.log w := (log_rpow_inv hy_pos (k := 32) (by decide)).symm
  have hx_eq : Real.sqrt x / (Real.log x) ^ 16 = (1 / 32 : ℝ) ^ 16 * (u / Real.log u) ^ 16 := by
    rw [← hu_pow, hlogx, mul_pow, div_pow]; ring
  have hy_eq : Real.sqrt y / (Real.log y) ^ 16 = (1 / 32 : ℝ) ^ 16 * (w / Real.log w) ^ 16 := by
    rw [← hw_pow, hlogy, mul_pow, div_pow]; ring
  rw [hx_eq, hy_eq]
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu_ge
  have hlogu_pos : 0 < Real.log u :=
    lt_of_lt_of_le zero_lt_one ((Real.le_log_iff_exp_le hu_pos).mpr hu_ge)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (u_div_log_mono hu_ge huw) 16) (by positivity)

private lemma komlos_default_params :
    let C : ℝ := 30 * Real.log 3
    let ε₁ : ℝ := 1 / (300 * Real.log 3)
    30 < C ∧ 0 < ε₁ ∧ ε₁ ≤ 1 / (10 * C) ∧ ε₁ < 1 ∧
      (9 : ℝ) / 10 < 1 - C * ε₁ / Real.log 3 ∧
      (ε₁ / 20) ^ 16 = (6000 * Real.log 3) ^ (-(16 : ℝ)) := by
  intro C ε₁
  have hlog3 : 1 < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
  have hlog3_pos : 0 < Real.log 3 := lt_trans zero_lt_one hlog3
  have hC30 : 30 < C := by dsimp [C]; linarith
  have hε₀ : 0 < ε₁ := by dsimp [ε₁]; positivity
  have hε_eq : ε₁ = 1 / (10 * C) := by
    dsimp [ε₁, C]; field_simp [hlog3_pos.ne']; ring
  have hε₁ : ε₁ < 1 := by
    rw [hε_eq]; exact (div_lt_one (by positivity)).mpr (by linarith)
  have hprod : C * ε₁ = (1 : ℝ) / 10 := by
    dsimp [C, ε₁]; field_simp [hlog3_pos.ne']; ring
  have h910 : (9 : ℝ) / 10 < 1 - C * ε₁ / Real.log 3 := by
    rw [hprod]
    linarith [div_lt_self (by norm_num : (0 : ℝ) < 1 / 10) hlog3]
  have hbeta : (ε₁ / 20) ^ 16 = (6000 * Real.log 3) ^ (-(16 : ℝ)) := by
    have hpos : 0 < 6000 * Real.log 3 := by positivity
    have hbase : ε₁ / 20 = (6000 * Real.log 3)⁻¹ := by
      dsimp [ε₁]; field_simp [hlog3_pos.ne']; ring
    rw [hbase, inv_pow, show (-(16 : ℝ)) = -((16 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hpos.le, Real.rpow_natCast]
  exact ⟨hC30, hε₀, hε_eq.le, hε₁, h910, hbeta⟩

private lemma exists_threshold_one_le_beta_div_log16 :
    let β : ℝ := (6000 * Real.log 3) ^ (-(16 : ℝ))
    ∃ X₀ : ℝ, Real.exp 32 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x → 1 ≤ β * x / (Real.log x) ^ 16 := by
  intro β
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos (by positivity) _
  have htend : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 16 / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 16 one_ne_zero
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend).2 β hβ_pos)
  refine ⟨max (Real.exp 32) X₁, le_max_left _ _, fun x hx ↦ ?_⟩
  have hx_exp : Real.exp 32 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 32) hx_exp
  have hlog_pos : 0 < Real.log x :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 32) ((Real.le_log_iff_exp_le hx_pos).mpr hx_exp)
  have hlt : (Real.log x) ^ 16 / x < β := hX₁ x ((le_max_right _ _).trans hx)
  exact (one_le_div (pow_pos hlog_pos 16)).mpr ((div_lt_iff₀ hx_pos).mp hlt).le

private lemma nonempty_of_averageDegree_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hd : 0 < G.averageDegree) : Nonempty V := by
  by_contra hemp
  have := not_nonempty_iff.mp hemp
  rw [SimpleGraph.averageDegree_eq_zero_of_isEmpty] at hd
  linarith

private lemma two_rpow_le_wheel_half_count {V W : Type*} [Fintype V] [Finite W] [DecidableEq W]
    {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G) {l : ℕ} {w : W}
    (Wh : Wheel H l) (hw : w ∈ Wh.verts) {M : ℝ} (hM_ge1 : 1 ≤ M) (hl : 2 * M ≤ (l : ℝ)) :
    (2 : ℝ) ^ M ≤ (hamiltonianSubsetCountAt G (f w) : ℝ) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have hl_ge2 : (2 : ℝ) ≤ (l : ℝ) := by linarith
  have hl1 : 1 ≤ l := by
    have : 2 ≤ l := by exact_mod_cast hl_ge2
    omega
  have hM_le_sub : M ≤ ((l - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hl1, Nat.cast_one]; linarith
  have hcount_G : 2 ^ (l - 1) ≤ hamiltonianSubsetCountAt G (f w) :=
    (Wh.two_pow_sub_one_le_hamiltonianSubsetCountAt hw).trans
      (hamiltonianSubsetCountAt_le_of_copy f w)
  calc (2 : ℝ) ^ M
      ≤ (2 : ℝ) ^ ((l - 1 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hM_le_sub
    _ = ((2 ^ (l - 1) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    _ ≤ (hamiltonianSubsetCountAt G (f w) : ℝ) := Nat.cast_le.mpr hcount_G

private lemma wheel_bound_from_crux_le_card {t n_sub : ℝ} {l : ℕ}
    (ht_exp16 : Real.exp 16 ≤ t) (ht_le : t ≤ n_sub)
    (hM_ge1 : 1 ≤ (6000 * Real.log 3) ^ (-(16 : ℝ)) * t / (Real.log t) ^ 16)
    (hl_ge : ((1 / (300 * Real.log 3) : ℝ) / 20) ^ 16 * (2 * n_sub / (Real.log n_sub) ^ 16) ≤
      (l : ℝ)) :
    let β : ℝ := (6000 * Real.log 3) ^ (-(16 : ℝ))
    0 < l ∧ 2 * (β * t / (Real.log t) ^ 16) ≤ (l : ℝ) := by
  intro β
  obtain ⟨_, _, _, _, _, hβ_eq⟩ := komlos_default_params
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos (by positivity) _
  have hmono : t / (Real.log t) ^ 16 ≤ n_sub / (Real.log n_sub) ^ 16 :=
    div_log_pow16_mono ht_exp16 ht_le
  have h2M_le_l : 2 * (β * t / (Real.log t) ^ 16) ≤ (l : ℝ) := by
    calc 2 * (β * t / (Real.log t) ^ 16)
        = β * (2 * (t / (Real.log t) ^ 16)) := by ring
      _ ≤ β * (2 * (n_sub / (Real.log n_sub) ^ 16)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (by norm_num)) hβ_pos.le
      _ = ((1 / (300 * Real.log 3) : ℝ) / 20) ^ 16 * (2 * n_sub / (Real.log n_sub) ^ 16) := by
          rw [hβ_eq]; ring
      _ ≤ (l : ℝ) := hl_ge
  have hl_pos : 0 < l := by
    have : (2 : ℝ) ≤ (l : ℝ) := by linarith
    have : 2 ≤ l := by exact_mod_cast this
    omega
  exact ⟨hl_pos, h2M_le_l⟩

end PolylogEstimates

/-! ### 3. Heavy Vertices in Dense Graphs (`\label{cor:cycles with v}`) -/

section HeavyVertexTheorem

/-- For every $0 < \alpha < 1 / 2$, there exists a threshold $d_0 > 0$ such that every finite
simple graph $G$ with average degree $d(G) \ge d_0$ contains a vertex lying in at least
$2^{\beta t / \log^{16} t}$ distinct Hamiltonian subsets of $G$, where $t = c_\alpha(G)$ and
$\beta = (6000 \log 3)^{-16}$. -/
theorem exists_vertex_many_hamiltonianSubsets {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      d₀ ≤ G.averageDegree →
      let t : ℝ := cruxOrder G α
      let β : ℝ := (6000 * Real.log 3) ^ (-(16 : ℝ))
      ∃ v : V, (2 : ℝ) ^ (β * t / (Real.log t) ^ 16) ≤ (hamiltonianSubsetCountAt G v : ℝ) := by
  obtain ⟨hC30, hε₀, hε_le, hε₁, h910, _⟩ := komlos_default_params
  obtain ⟨N₀, hN₀⟩ := exists_wheel_in_sublinearExpander.{u} hε₀ hε₁
  obtain ⟨X₀, hX₀_exp, hX₀_one⟩ := exists_threshold_one_le_beta_div_log16
  let T₀ : ℝ := max (N₀ : ℝ) X₀
  let d₀ : ℝ := max 1 (T₀ / α)
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨d₀, hd₀_pos, fun {V} _ G _ hdG ↦ ?_⟩
  classical
  intro t β
  have hd_pos : 0 < G.averageDegree := lt_of_lt_of_le hd₀_pos hdG
  have _ : Nonempty V := nonempty_of_averageDegree_pos hd_pos
  obtain ⟨S, hS_ne, H, _, hH_le, hexp, hH_avg, _, _⟩ :=
    exists_isSublinearExpander_simpleGraph_subgraph G hC30 hε₀ hε_le (by norm_num : (0 : ℝ) < 15)
      hd_pos rfl
  have _ : Nonempty S := hS_ne.to_subtype
  let f : Copy H G :=
    { toHom := (Embedding.induce (S : Set V)).toHom.comp (Hom.ofLE hH_le)
      injective' := fun _ _ h ↦ Subtype.ext h }
  have hα_avg : α * G.averageDegree ≤ H.averageDegree :=
    (mul_le_mul_of_nonneg_right (by linarith) hd_pos.le).trans hH_avg
  have ht_le_S : cruxOrder G α ≤ Fintype.card S := cruxOrder_le_card_of_copy f hα_avg
  have hT₀_le_t : T₀ ≤ t := by
    have ht_ge_mul : α * G.averageDegree + 1 ≤ t :=
      mul_averageDegree_add_one_le_cruxOrder G (by linarith)
    have h2 : T₀ ≤ α * d₀ := by
      have hmul := mul_le_mul_of_nonneg_left (le_max_right 1 (T₀ / α)) hα₀.le
      rwa [mul_div_cancel₀ _ hα₀.ne'] at hmul
    linarith [mul_le_mul_of_nonneg_left hdG hα₀.le]
  have hN₀_le_S : N₀ ≤ Fintype.card S := by
    exact_mod_cast ((le_max_left _ _).trans hT₀_le_t).trans (Nat.cast_le.mpr ht_le_S)
  obtain ⟨l, Wh, hl_ge⟩ := hN₀ H hN₀_le_S hexp
  have ht_exp16 : Real.exp 16 ≤ t :=
    (Real.exp_le_exp.mpr (by norm_num : (16 : ℝ) ≤ 32)).trans
      (hX₀_exp.trans ((le_max_right _ _).trans hT₀_le_t))
  have hM_ge1 : 1 ≤ β * t / (Real.log t) ^ 16 :=
    hX₀_one t ((le_max_right _ _).trans hT₀_le_t)
  obtain ⟨hl_pos, h2M_le_l⟩ :=
    wheel_bound_from_crux_le_card ht_exp16 (Nat.cast_le.mpr ht_le_S) hM_ge1 hl_ge
  let w : S := (Wh.nodes ⟨0, hl_pos⟩).inV
  have hw_verts : w ∈ Wh.verts :=
    (Wh.mem_verts_iff_of_pos hl_pos).mpr
      ⟨⟨0, hl_pos⟩, Or.inl (Wh.nodes ⟨0, hl_pos⟩).cycle.start_mem_support⟩
  exact ⟨f w, two_rpow_le_wheel_half_count f Wh hw_verts hM_ge1 h2M_le_l⟩

end HeavyVertexTheorem

/-! ### 4. Main-Theorem Constants and Single-Step Strategy Lemmas -/

section MainTheoremSteps

private lemma sqrt_sub_one_ge_log2 {u : ℝ} (hu : 1000 ≤ u) :
    Real.log (5 * u) / Real.log 2 ≤ Real.sqrt u - 1 := by
  have hu_pos : 0 < u := by linarith
  have hs_ge30 : 30 ≤ Real.sqrt u := by rw [Real.le_sqrt (by norm_num) hu_pos.le]; linarith
  have hs_pos : 0 < Real.sqrt u := by linarith
  have h5u_eq : 5 * u = 320 * (Real.sqrt u / 8) ^ 2 := by
    have hsq : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu_pos.le
    calc 5 * u = 5 * (Real.sqrt u) ^ 2 := by rw [hsq]
      _ = 320 * (Real.sqrt u / 8) ^ 2 := by ring
  have hlog_5u : Real.log (5 * u) = Real.log 320 + 2 * Real.log (Real.sqrt u / 8) := by
    rw [h5u_eq, Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
  have hlog320_le : Real.log 320 ≤ 6 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he1 : (2.7 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
    rw [show Real.exp 6 = (Real.exp 1) ^ 6 by rw [← Real.exp_nat_mul]; norm_num]
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) he1 6,
      show (320 : ℝ) ≤ (2.7 : ℝ) ^ 6 by norm_num]
  have hlog_div8 : Real.log (Real.sqrt u / 8) ≤ Real.sqrt u / 8 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  rw [div_le_iff₀ (lt_trans (by positivity) hlog2_gt), hlog_5u]
  linarith [mul_le_mul_of_nonneg_left hlog2_gt.le (show 0 ≤ Real.sqrt u - 1 by linarith)]

/-- Simultaneous choice of the constants $B \ge 5000$, $d_0 \ge 100$, and expander wheel threshold
$N_0$ used in the proof of the main theorem (`\label{main:1}`). -/
theorem exists_main_parameters :
    let ε₁ : ℝ := 1 / (300 * Real.log 3)
    let β : ℝ := (6000 * Real.log 3) ^ (-(16 : ℝ))
    ∃ (N₀ : ℕ) (B d₀ : ℝ),
      5000 ≤ B ∧ 100 ≤ d₀ ∧
      (∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
        N₀ ≤ Fintype.card W → IsSublinearExpander H ε₁ 15 →
        ∃ (l : ℕ) (_ : Wheel H l),
          (ε₁ / 20) ^ 16 *
            (2 * (Fintype.card W : ℝ) / (Real.log (Fintype.card W : ℝ)) ^ 16) ≤ (l : ℝ)) ∧
      (N₀ : ℝ) ≤ (1 / 5) * d₀ ∧
      Real.exp 32 ≤ (1 / 5) * d₀ ∧
      (∀ t : ℝ, (1 / 5) * d₀ ≤ t → 1 ≤ β * t / (Real.log t) ^ 16) ∧
      (∀ t u : ℝ, (1 / 5) * d₀ ≤ t → B / 5 ≤ u →
        β * t / (Real.log t) ^ 16 + Real.log (5 * u) / Real.log 2 ≤
          β * (u * t) / (Real.log (u * t)) ^ 16) := by
  intro ε₁ β
  obtain ⟨_, hε₀, _, hε₁, _, _⟩ := komlos_default_params
  obtain ⟨N₀, hN₀⟩ := exists_wheel_in_sublinearExpander.{u} hε₀ hε₁
  obtain ⟨X₀, hX₀_exp, hX₀_one⟩ := exists_threshold_one_le_beta_div_log16
  let B : ℝ := 5000
  let d₀ : ℝ := max 100 (5 * max (N₀ : ℝ) X₀)
  have hX₀_d₀ : X₀ ≤ (1 / 5) * d₀ := by
    have : 5 * X₀ ≤ d₀ :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans (le_max_right _ _)
    linarith
  refine ⟨N₀, B, d₀, le_rfl, le_max_left _ _, hN₀, ?_, hX₀_exp.trans hX₀_d₀,
    fun t ht ↦ hX₀_one t (hX₀_d₀.trans ht), fun t u ht hu ↦ ?_⟩
  · have : 5 * (N₀ : ℝ) ≤ d₀ :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans (le_max_right _ _)
    linarith
  · have ht_exp32 : Real.exp 32 ≤ t := hX₀_exp.trans (hX₀_d₀.trans ht)
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 32) ht_exp32
    have hu_ge1000 : 1000 ≤ u := by dsimp [B] at hu; linarith
    have hut_ge_t : t ≤ u * t := le_mul_of_one_le_left ht_pos.le (by linarith)
    have hmono := sqrt_div_log_pow16_mono ht_exp32 hut_ge_t
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hβ_pos : 0 < β := Real.rpow_pos_of_pos (by positivity) _
    have hft_ge1 : 1 ≤ β * t / (Real.log t) ^ 16 := hX₀_one t (hX₀_d₀.trans ht)
    have hscale : Real.sqrt u * (β * t / (Real.log t) ^ 16) ≤
        β * (u * t) / (Real.log (u * t)) ^ 16 := by
      have hlhs : Real.sqrt u * (β * t / (Real.log t) ^ 16) =
          β * Real.sqrt u * Real.sqrt t * (Real.sqrt t / (Real.log t) ^ 16) := by
        have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
        calc Real.sqrt u * (β * t / (Real.log t) ^ 16)
            = β * Real.sqrt u * (Real.sqrt t * Real.sqrt t) / (Real.log t) ^ 16 := by
                rw [hsq]; ring
          _ = β * Real.sqrt u * Real.sqrt t * (Real.sqrt t / (Real.log t) ^ 16) := by ring
      have hrhs : β * (u * t) / (Real.log (u * t)) ^ 16 =
          β * Real.sqrt u * Real.sqrt t * (Real.sqrt (u * t) / (Real.log (u * t)) ^ 16) := by
        have hsq : Real.sqrt (u * t) * Real.sqrt (u * t) = u * t :=
          Real.mul_self_sqrt (by positivity)
        calc β * (u * t) / (Real.log (u * t)) ^ 16
            = β * (Real.sqrt (u * t) * Real.sqrt (u * t)) / (Real.log (u * t)) ^ 16 := by rw [hsq]
          _ = β * Real.sqrt u * Real.sqrt t * (Real.sqrt (u * t) / (Real.log (u * t)) ^ 16) := by
                rw [Real.sqrt_mul (by positivity) t]; ring
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_left hmono (by positivity)
    have hsub_ge : Real.sqrt u - 1 ≤ (Real.sqrt u - 1) * (β * t / (Real.log t) ^ 16) :=
      le_mul_of_one_le_right (by
        have : 30 ≤ Real.sqrt u := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        linarith) hft_ge1
    linarith [sqrt_sub_one_ge_log2 hu_ge1000]

private lemma exists_wheel_in_quarter_dense_copy {V W : Type u} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (c : Copy G' G)
    {N₀ : ℕ} {d₀ : ℝ}
    (hd₀_ge : 100 ≤ d₀)
    (hN₀_wheel : ∀ {Z : Type u} [Fintype Z] (H : SimpleGraph Z),
      N₀ ≤ Fintype.card Z → IsSublinearExpander H (1 / (300 * Real.log 3)) 15 →
      ∃ (l : ℕ) (_ : Wheel H l),
        ((1 / (300 * Real.log 3) : ℝ) / 20) ^ 16 *
          (2 * (Fintype.card Z : ℝ) / (Real.log (Fintype.card Z : ℝ)) ^ 16) ≤ (l : ℝ))
    (hN₀_d₀ : (N₀ : ℝ) ≤ (1 / 5) * d₀)
    (hexp_d₀ : Real.exp 32 ≤ (1 / 5) * d₀)
    (hone_d₀ : ∀ t : ℝ, (1 / 5) * d₀ ≤ t →
      1 ≤ (6000 * Real.log 3) ^ (-(16 : ℝ)) * t / (Real.log t) ^ 16)
    (hdG : d₀ ≤ G.averageDegree)
    (hG'_avg : (1 / 4) * G.averageDegree ≤ G'.averageDegree) :
    let t : ℝ := cruxOrder G (1 / 5)
    let β : ℝ := (6000 * Real.log 3) ^ (-(16 : ℝ))
    ∃ (U : Finset W) (_ : Fintype U) (H : SimpleGraph U) (_ : Copy H G')
        (l : ℕ) (_ : Wheel H l),
      0 < l ∧ 1 ≤ β * t / (Real.log t) ^ 16 ∧ 2 * (β * t / (Real.log t) ^ 16) ≤ (l : ℝ) := by
  classical
  intro t β
  have hd_pos : 0 < G.averageDegree := lt_of_lt_of_le (by linarith) hdG
  have _ : Nonempty V := nonempty_of_averageDegree_pos hd_pos
  obtain ⟨hC30, hε₀, hε_le, _, h910, _⟩ := komlos_default_params
  obtain ⟨U, hU_ne, H, _, hH_le, hexp, hH_avg, _, _⟩ :=
    exists_isSublinearExpander_simpleGraph_subgraph_of_le G' hC30 hε₀ hε_le
      (by norm_num : (0 : ℝ) < 15) (by positivity) hG'_avg
  have _ : Nonempty U := hU_ne.to_subtype
  let fG' : Copy H G' :=
    { toHom := (Embedding.induce (U : Set W)).toHom.comp (Hom.ofLE hH_le)
      injective' := fun _ _ h ↦ Subtype.ext h }
  let fG : Copy H G := c.comp fG'
  have hfifth_avg : (1 / 5) * G.averageDegree ≤ H.averageDegree := by
    have h1 : (1 / 5 : ℝ) ≤ (1 - (30 * Real.log 3) * (1 / (300 * Real.log 3)) / Real.log 3) *
        (1 / 4) := by linarith
    calc (1 / 5) * G.averageDegree
        ≤ ((1 - (30 * Real.log 3) * (1 / (300 * Real.log 3)) / Real.log 3) * (1 / 4)) *
            G.averageDegree := mul_le_mul_of_nonneg_right h1 hd_pos.le
      _ = (1 - (30 * Real.log 3) * (1 / (300 * Real.log 3)) / Real.log 3) *
            ((1 / 4) * G.averageDegree) := by ring
      _ ≤ H.averageDegree := hH_avg
  have ht_le_U : cruxOrder G (1 / 5) ≤ Fintype.card U := cruxOrder_le_card_of_copy fG hfifth_avg
  have ht_ge_d₀ : (1 / 5) * d₀ ≤ t := by
    have := mul_averageDegree_add_one_le_cruxOrder G (α := 1 / 5) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hdG (by norm_num : (0 : ℝ) ≤ 1 / 5)]
  have hN₀_le_U : N₀ ≤ Fintype.card U := by
    exact_mod_cast (hN₀_d₀.trans ht_ge_d₀).trans (Nat.cast_le.mpr ht_le_U)
  obtain ⟨l, Wh, hl_ge⟩ := hN₀_wheel H hN₀_le_U hexp
  have ht_exp16 : Real.exp 16 ≤ t :=
    (Real.exp_le_exp.mpr (by norm_num : (16 : ℝ) ≤ 32)).trans (hexp_d₀.trans ht_ge_d₀)
  have hM_ge1 : 1 ≤ β * t / (Real.log t) ^ 16 := hone_d₀ t ht_ge_d₀
  obtain ⟨hl_pos, h2M_le_l⟩ :=
    wheel_bound_from_crux_le_card ht_exp16 (Nat.cast_le.mpr ht_le_U) hM_ge1 hl_ge
  exact ⟨U, inferInstance, H, fG', l, Wh, hl_pos, hM_ge1, h2M_le_l⟩

/-- **Strategy 1 single step**: if `G.induce Sᶜ` retains at least `(1 / 4) * #G.edgeFinset` edges
and `d₀ ≤ G.averageDegree`, then there exist a vertex `s ∉ S` and a family
`F ⊆ hamiltonianSubsets G` of cardinality at least `2 ^ (β * t / (log t) ^ 16)` whose members all
contain `s` and are disjoint from `S`. -/
theorem exists_heavy_vertex_induce_compl {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {N₀ : ℕ} {d₀ : ℝ}
    (hd₀_ge : 100 ≤ d₀)
    (hN₀_wheel : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      N₀ ≤ Fintype.card W → IsSublinearExpander H (1 / (300 * Real.log 3)) 15 →
      ∃ (l : ℕ) (_ : Wheel H l),
        ((1 / (300 * Real.log 3) : ℝ) / 20) ^ 16 *
          (2 * (Fintype.card W : ℝ) / (Real.log (Fintype.card W : ℝ)) ^ 16) ≤ (l : ℝ))
    (hN₀_d₀ : (N₀ : ℝ) ≤ (1 / 5) * d₀)
    (hexp_d₀ : Real.exp 32 ≤ (1 / 5) * d₀)
    (hone_d₀ : ∀ t : ℝ, (1 / 5) * d₀ ≤ t →
      1 ≤ (6000 * Real.log 3) ^ (-(16 : ℝ)) * t / (Real.log t) ^ 16)
    (hdG : d₀ ≤ G.averageDegree)
    (hedges : (1 / 4) * (#G.edgeFinset : ℝ) ≤
      (#(G.induce ((Sᶜ : Finset V) : Set V)).edgeFinset : ℝ)) :
    let t : ℝ := cruxOrder G (1 / 5)
    let β : ℝ := (6000 * Real.log 3) ^ (-(16 : ℝ))
    ∃ (s : V) (F : Finset (Finset V)),
      s ∉ S ∧ F ⊆ hamiltonianSubsets G ∧
      (∀ A ∈ F, s ∈ A ∧ Disjoint A S) ∧
      (2 : ℝ) ^ (β * t / (Real.log t) ^ 16) ≤ (#F : ℝ) := by
  classical
  intro t β
  have hd_pos : 0 < G.averageDegree := lt_of_lt_of_le (by linarith) hdG
  have _ : Nonempty V := nonempty_of_averageDegree_pos hd_pos
  have hm_pos : 0 < (#G.edgeFinset : ℝ) := by
    have := G.averageDegree_mul_card_eq_two_mul_card_edgeFinset
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    nlinarith
  let G' := G.induce ((Sᶜ : Finset V) : Set V)
  have hedg_Sc_pos : 0 < (#G'.edgeFinset : ℝ) := by linarith
  have hSc_ne : (Sᶜ : Finset V).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : IsEmpty ((Sᶜ : Finset V) : Set V) := by simp [hemp]
    have h0 : G'.edgeFinset = ∅ := Finset.eq_empty_of_isEmpty _
    simp [h0] at hedg_Sc_pos
  have _ : Nonempty ((Sᶜ : Finset V) : Set V) := hSc_ne.to_subtype
  have hG'_avg : (1 / 4) * G.averageDegree ≤ G'.averageDegree := by
    rw [G'.averageDegree_def, G.averageDegree_def]
    have hcard_le : (Fintype.card ((Sᶜ : Finset V) : Set V) : ℝ) ≤ (Fintype.card V : ℝ) :=
      Nat.cast_le.mpr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
    calc (1 / 4) * (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ))
        = (2 * ((1 / 4) * (#G.edgeFinset : ℝ))) / (Fintype.card V : ℝ) := by ring
      _ ≤ (2 * (#G'.edgeFinset : ℝ)) / (Fintype.card V : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ ≤ (2 * (#G'.edgeFinset : ℝ)) / (Fintype.card ((Sᶜ : Finset V) : Set V) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr Fintype.card_pos) hcard_le
  obtain ⟨U, _, H, fG', l, Wh, hl_pos, hM_ge1, h2M_le_l⟩ :=
    exists_wheel_in_quarter_dense_copy (Embedding.induce ((Sᶜ : Finset V) : Set V)).toCopy
      hd₀_ge hN₀_wheel hN₀_d₀ hexp_d₀ hone_d₀ hdG hG'_avg
  let w : U := (Wh.nodes ⟨0, hl_pos⟩).inV
  have hw_verts : w ∈ Wh.verts :=
    (Wh.mem_verts_iff_of_pos hl_pos).mpr
      ⟨⟨0, hl_pos⟩, Or.inl (Wh.nodes ⟨0, hl_pos⟩).cycle.start_mem_support⟩
  let uSc : ((Sᶜ : Finset V) : Set V) := fG' w
  have hbd_G' : (2 : ℝ) ^ (β * t / (Real.log t) ^ 16) ≤
      (hamiltonianSubsetCountAt G' uSc : ℝ) :=
    two_rpow_le_wheel_half_count fG' Wh hw_verts hM_ge1 h2M_le_l
  let embSc := (Embedding.induce (G := G) ((Sᶜ : Finset V) : Set V)).toEmbedding
  let F : Finset (Finset V) :=
    (hamiltonianSubsetsContaining G' uSc).image (fun A ↦ A.map embSc)
  have hF_card : #F = hamiltonianSubsetCountAt G' uSc := by
    rw [hamiltonianSubsetCountAt_def]
    exact Finset.card_image_of_injective _ (fun _ _ h ↦ Finset.map_injective embSc h)
  refine ⟨uSc.1, F, Finset.mem_compl.mp uSc.2, ?_, ?_, hF_card ▸ hbd_G'⟩
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    exact mem_hamiltonianSubsets_iff.mpr
      ((mem_hamiltonianSubsetsContaining_iff.mp hB).1.map_embedding _)
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨_, huB⟩ := mem_hamiltonianSubsetsContaining_iff.mp hB
    refine ⟨Finset.mem_map.mpr ⟨uSc, huB, rfl⟩, Finset.disjoint_left.mpr fun x hxA hxS ↦ ?_⟩
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hxA
    exact (Finset.mem_compl.mp y.2) hxS

/-- **Strategy 2 single step**: if `bipartiteSubgraph G S` retains at least
`(1 / 4) * #G.edgeFinset` edges and `d₀ ≤ G.averageDegree`, then there exists a vertex `s ∉ S`
contained in at least `2 ^ (β * t / (log t) ^ 16)` Hamiltonian subsets of `bipartiteSubgraph G S`.
-/
theorem exists_heavy_vertex_bipartiteSubgraph {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {N₀ : ℕ} {d₀ : ℝ}
    (hd₀_ge : 100 ≤ d₀)
    (hN₀_wheel : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      N₀ ≤ Fintype.card W → IsSublinearExpander H (1 / (300 * Real.log 3)) 15 →
      ∃ (l : ℕ) (_ : Wheel H l),
        ((1 / (300 * Real.log 3) : ℝ) / 20) ^ 16 *
          (2 * (Fintype.card W : ℝ) / (Real.log (Fintype.card W : ℝ)) ^ 16) ≤ (l : ℝ))
    (hN₀_d₀ : (N₀ : ℝ) ≤ (1 / 5) * d₀)
    (hexp_d₀ : Real.exp 32 ≤ (1 / 5) * d₀)
    (hone_d₀ : ∀ t : ℝ, (1 / 5) * d₀ ≤ t →
      1 ≤ (6000 * Real.log 3) ^ (-(16 : ℝ)) * t / (Real.log t) ^ 16)
    (hdG : d₀ ≤ G.averageDegree)
    (hedges : (1 / 4) * (#G.edgeFinset : ℝ) ≤
      (#(bipartiteSubgraph G (S : Set V)).edgeFinset : ℝ)) :
    let t : ℝ := cruxOrder G (1 / 5)
    let β : ℝ := (6000 * Real.log 3) ^ (-(16 : ℝ))
    ∃ s : V, s ∉ S ∧
      (2 : ℝ) ^ (β * t / (Real.log t) ^ 16) ≤
        (hamiltonianSubsetCountAt (bipartiteSubgraph G (S : Set V)) s : ℝ) := by
  classical
  intro t β
  let G' := bipartiteSubgraph G (S : Set V)
  have hG'_avg : (1 / 4) * G.averageDegree ≤ G'.averageDegree := by
    rw [G'.averageDegree_def, G.averageDegree_def]
    calc (1 / 4) * (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ))
        = (2 * ((1 / 4) * (#G.edgeFinset : ℝ))) / (Fintype.card V : ℝ) := by ring
      _ ≤ (2 * (#G'.edgeFinset : ℝ)) / (Fintype.card V : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  let cBip : Copy G' G :=
    { toHom := Hom.ofLE (bipartiteSubgraph_le G (S : Set V))
      injective' := injective_id }
  obtain ⟨U, _, H, fG', l, Wh, hl_pos, hM_ge1, h2M_le_l⟩ :=
    exists_wheel_in_quarter_dense_copy cBip hd₀_ge hN₀_wheel hN₀_d₀ hexp_d₀ hone_d₀ hdG hG'_avg
  let cyc := (Wh.nodes ⟨0, hl_pos⟩).cycle
  have hcyc_ne_nil : ¬cyc.Nil := (Wh.nodes ⟨0, hl_pos⟩).isCycle.not_nil
  have hex_notS : ∃ w : U, w ∈ cyc.support ∧ fG' w ∉ S := by
    have hadj : H.Adj (Wh.nodes ⟨0, hl_pos⟩).inV cyc.snd := cyc.adj_snd hcyc_ne_nil
    have hbip : G'.Adj (fG' (Wh.nodes ⟨0, hl_pos⟩).inV) (fG' cyc.snd) := fG'.toHom.map_adj hadj
    rcases hbip.2 with ⟨_, hbS⟩ | ⟨haS, _⟩
    · exact ⟨cyc.snd, List.mem_of_mem_tail (cyc.snd_mem_tail_support hcyc_ne_nil), hbS⟩
    · exact ⟨(Wh.nodes ⟨0, hl_pos⟩).inV, cyc.start_mem_support, haS⟩
  obtain ⟨w, hw_sup, hw_notS⟩ := hex_notS
  have hw_verts : w ∈ Wh.verts :=
    (Wh.mem_verts_iff_of_pos hl_pos).mpr ⟨⟨0, hl_pos⟩, Or.inl hw_sup⟩
  exact ⟨fG' w, hw_notS, two_rpow_le_wheel_half_count fG' Wh hw_verts hM_ge1 h2M_le_l⟩

end MainTheoremSteps

end Papers.arxiv_2301_07467

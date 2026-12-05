module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt DeVos, "Longer cycles in vertex
   transitive graphs", arXiv:2302.04255, https://arxiv.org/abs/2302.04255. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Papers.arxiv_2302_04255.LongestCycleHitting

/-!
# Main Theorem: Cycles of Length $(1 - o(1)) n^{3/5}$ in Vertex-Transitive Graphs

This module formalizes **Theorem 4** (`main.tex:109-115`) of Matt DeVos,
*Longer cycles in vertex transitive graphs* (`arXiv:2302.04255`), together with the intermediate
min-intersection tradeoff, the exact polynomial bound $n^3 \le t^5 + n t^3$, the explicit
universal lower bound $(1 - n^{-1/5}) n^{3/5} \le c(X)$ for all $n \ge 3$, asymptotic
$(1 - o(1)) n^{3/5}$ formulations, and non-vacuity witnesses on concrete vertex-transitive graphs.

## Main declarations

- `Papers.arxiv_2302_04255.exists_min_longestCycle_inter_bounds`: extracts the minimum
  intersection size $k = \min |V(C_1) \cap V(C_2)|$ over longest cycles and proves
  $t \ge \max\{\sqrt{kn}, \frac{n}{k^2 + k}\}$ (`main.tex:114`).
- `Papers.arxiv_2302_04255.natCard_cube_le_circumference_pow_five_add`: exact polynomial
  circumference inequality $n^3 \le c(X)^5 + n \cdot c(X)^3$.
- `Papers.arxiv_2302_04255.one_sub_rpow_mul_rpow_le_circumference`: explicit universal lower
  bound $(1 - n^{-1/5}) n^{3/5} \le c(X)$ for all connected vertex-transitive graphs on $n \ge 3$
  vertices.
- `Papers.arxiv_2302_04255.main_theorem`: **Theorem 4** (`main.tex:109-111`), exhibiting a
  function $f(n) \to 0$ (in fact $f = o(1)$) such that every finite connected vertex-transitive
  graph on $n \ge 3$ vertices contains a cycle of length at least $(1 - f(n)) n^{3/5}$.
- `Papers.arxiv_2302_04255.main_theorem_eps`: $\varepsilon$-$N$ formulation of **Theorem 4**.
- `Papers.arxiv_2302_04255.nonvacuity_completeGraph_fin4`,
  `Papers.arxiv_2302_04255.nonvacuity_cycleGraph_fin4`: non-vacuity witnesses inhabiting the
  joint hypotheses of Theorems 1 and 4.
-/

public section

namespace Papers.arxiv_2302_04255

open SimpleGraph Finset Filter Topology

variable {V : Type*} {X : SimpleGraph V}

section TradeoffAndPolynomialBound

/-- **Minimum longest-cycle intersection tradeoff** (`main.tex:114`, proof of Theorem 4):
For every finite connected vertex-transitive graph $X$ on $n \ge 3$ vertices, letting $t = c(X)$
and letting $k$ be the minimum of $|V(C_1) \cap V(C_2)|$ over all pairs of longest cycles
$C_1, C_2$, we have $k \ge 2$, $kn \le t^2$, $n \le (k^2 + k) t$, and
$$\max\Big\{\sqrt{kn},\; \frac{n}{k^2 + k}\Big\} \le t.$$ -/
theorem exists_min_longestCycle_inter_bounds [Finite V]
    (hconn : X.Connected) (hvt : X.IsVertexTransitive) (hn : 3 ≤ Nat.card V) :
    ∃ k : ℕ, 2 ≤ k ∧
      k * Nat.card V ≤ X.circumference ^ 2 ∧
      Nat.card V ≤ (k ^ 2 + k) * X.circumference ∧
      max (Real.sqrt ((k : ℝ) * (Nat.card V : ℝ)))
        ((Nat.card V : ℝ) / ((k : ℝ) ^ 2 + (k : ℝ))) ≤ (X.circumference : ℝ) := by
  classical
  have h2 : X.IsVertexConnected 2 := isVertexConnected_two_of_isVertexTransitive hconn hvt hn
  have hacyc : ¬ X.IsAcyclic := not_isAcyclic_of_isVertexConnected_two h2
  obtain ⟨C₀, hC₀⟩ := exists_isLongestCycleSet hacyc
  let P : ℕ → Prop := fun m ↦ ∃ C₁ C₂ : Finset V,
    IsLongestCycleSet X C₁ ∧ IsLongestCycleSet X C₂ ∧ #(C₁ ∩ C₂) = m
  have hexP : ∃ m, P m := ⟨#(C₀ ∩ C₀), C₀, C₀, hC₀, hC₀, rfl⟩
  let k := Nat.find hexP
  obtain ⟨C₁, C₂, hC₁, hC₂, hk_eq⟩ := Nat.find_spec hexP
  have hk_min : ∀ ⦃D₁ D₂ : Finset V⦄, IsLongestCycleSet X D₁ → IsLongestCycleSet X D₂ →
      k ≤ #(D₁ ∩ D₂) := fun D₁ D₂ hD₁ hD₂ ↦ Nat.find_min' hexP ⟨D₁, D₂, hD₁, hD₂, rfl⟩
  have hk2 : 2 ≤ k := by
    dsimp only [k]
    rw [← hk_eq]
    exact two_le_card_inter_of_isVertexConnected_two h2 hC₁ hC₂
  have hhit_k : IsLongestCycleHittingSet X C₁ k :=
    isLongestCycleHittingSet_iff.mpr fun C hC ↦ hk_min hC₁ hC
  have hbd1 : k * Nat.card V ≤ X.circumference ^ 2 := by
    have h := mul_natCard_le_card_mul_circumference_of_isLongestCycleHittingSet hvt hacyc hhit_k
    rwa [hC₁.card_eq_circumference, ← sq] at h
  obtain ⟨B, hB_card, hB_hit⟩ := exists_hittingSet_card_le_sq_add h2 hC₁ hC₂ hk_eq
  have hbd2 : Nat.card V ≤ (k ^ 2 + k) * X.circumference := by
    have h := mul_natCard_le_card_mul_circumference_of_isLongestCycleHittingSet hvt hacyc hB_hit
    rw [one_mul] at h
    exact h.trans (Nat.mul_le_mul_right X.circumference hB_card)
  refine ⟨k, hk2, hbd1, hbd2, max_le ?_ ?_⟩
  · have hreal1 : (k : ℝ) * (Nat.card V : ℝ) ≤ (X.circumference : ℝ) ^ 2 := by
      exact_mod_cast hbd1
    calc Real.sqrt ((k : ℝ) * (Nat.card V : ℝ))
        ≤ Real.sqrt ((X.circumference : ℝ) ^ 2) := Real.sqrt_le_sqrt hreal1
      _ = (X.circumference : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
  · have hden_pos : (0 : ℝ) < (k : ℝ) ^ 2 + (k : ℝ) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    rw [div_le_iff₀ hden_pos, mul_comm (X.circumference : ℝ)]
    exact_mod_cast hbd2

/-- **Exact polynomial circumference bound** (`main.tex:114`):
Eliminating $k$ from $kn \le t^2$ and $n \le (k^2 + k) t$ yields $n^3 \le t^5 + n t^3$ for every
finite connected vertex-transitive graph $X$ on $n \ge 3$ vertices. -/
theorem natCard_cube_le_circumference_pow_five_add [Finite V]
    (hconn : X.Connected) (hvt : X.IsVertexTransitive) (hn : 3 ≤ Nat.card V) :
    Nat.card V ^ 3 ≤ X.circumference ^ 5 + Nat.card V * X.circumference ^ 3 := by
  obtain ⟨k, -, hbd1, hbd2, -⟩ := exists_min_longestCycle_inter_bounds hconn hvt hn
  set n := Nat.card V
  set t := X.circumference
  have hsq : (k * n) ^ 2 ≤ (t ^ 2) ^ 2 := Nat.pow_le_pow_left hbd1 2
  calc n ^ 3
      = n ^ 2 * n := by ring
    _ ≤ n ^ 2 * ((k ^ 2 + k) * t) := Nat.mul_le_mul_left (n ^ 2) hbd2
    _ = ((k * n) ^ 2 + n * (k * n)) * t := by ring
    _ ≤ ((t ^ 2) ^ 2 + n * t ^ 2) * t :=
        Nat.mul_le_mul_right t (Nat.add_le_add hsq (Nat.mul_le_mul_left n hbd1))
    _ = t ^ 5 + n * t ^ 3 := by ring

end TradeoffAndPolynomialBound

section QuantitativeAndAsymptoticMainTheorem

private lemma one_sub_le_of_one_le_pow_five_add_pow_three_mul {u y : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hy0 : 0 ≤ y) (h : 1 ≤ y ^ 5 + y ^ 3 * u) :
    1 - u ≤ y := by
  by_contra hlt
  push Not at hlt
  have hz0 : 0 < 1 - u := by linarith
  have hz1 : 1 - u < 1 := by linarith
  have hy3 : y ^ 3 ≤ (1 - u) ^ 3 := pow_le_pow_left₀ hy0 hlt.le 3
  have hy5 : y ^ 5 ≤ (1 - u) ^ 5 := pow_le_pow_left₀ hy0 hlt.le 5
  have hpoly : (1 - u) ^ 5 + (1 - u) ^ 3 * u < 1 := by
    have hfac : (1 - u) ^ 5 + (1 - u) ^ 3 * u = (1 - u) ^ 3 * (1 - u * (1 - u)) := by ring
    rw [hfac]
    have h1 : (1 - u) ^ 3 < 1 := pow_lt_one₀ hz0.le hz1 (by norm_num)
    have h2 : 1 - u * (1 - u) < 1 := by nlinarith
    have h3 : 0 ≤ 1 - u * (1 - u) := by nlinarith
    nlinarith
  nlinarith

/-- **Explicit quantitative form of Theorem 4** (`main.tex:109-115`):
Every finite connected vertex-transitive graph $X$ on $n \ge 3$ vertices satisfies
$$(1 - n^{-1/5})\, n^{3/5} \le c(X).$$ -/
theorem one_sub_rpow_mul_rpow_le_circumference [Finite V]
    (hconn : X.Connected) (hvt : X.IsVertexTransitive) (hn : 3 ≤ Nat.card V) :
    (1 - (Nat.card V : ℝ) ^ (-(1 : ℝ) / 5)) * (Nat.card V : ℝ) ^ ((3 : ℝ) / 5) ≤
      (X.circumference : ℝ) := by
  set N : ℝ := (Nat.card V : ℝ)
  set t : ℝ := (X.circumference : ℝ)
  have hN1 : (1 : ℝ) < N := by
    have : (3 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hn
    linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hpoly : N ^ 3 ≤ t ^ 5 + N * t ^ 3 := by
    dsimp only [N, t]
    exact_mod_cast natCard_cube_le_circumference_pow_five_add hconn hvt hn
  set u : ℝ := N ^ (-(1 : ℝ) / 5)
  set s : ℝ := N ^ ((3 : ℝ) / 5)
  have hu0 : 0 < u := Real.rpow_pos_of_pos hN0 _
  have hu1 : u < 1 := Real.rpow_lt_one_of_one_lt_of_neg hN1 (by norm_num)
  have hs0 : 0 < s := Real.rpow_pos_of_pos hN0 _
  have hs5 : s ^ 5 = N ^ 3 := by
    rw [show s ^ 5 = s ^ (5 : ℝ) by norm_cast, ← Real.rpow_mul hN0.le]
    norm_num
  have hs3 : N * s ^ 3 = u * N ^ 3 := by
    have h1 : N * s ^ 3 = N ^ ((14 : ℝ) / 5) := by
      calc N * s ^ 3 = N ^ (1 : ℝ) * (N ^ ((3 : ℝ) / 5)) ^ (3 : ℝ) := by
            rw [Real.rpow_one]; norm_cast
        _ = N ^ (1 : ℝ) * N ^ (((3 : ℝ) / 5) * 3) := by rw [← Real.rpow_mul hN0.le]
        _ = N ^ ((1 : ℝ) + ((3 : ℝ) / 5) * 3) := by rw [← Real.rpow_add hN0]
        _ = N ^ ((14 : ℝ) / 5) := by norm_num
    have h2 : u * N ^ 3 = N ^ ((14 : ℝ) / 5) := by
      calc u * N ^ 3 = N ^ (-(1 : ℝ) / 5) * N ^ (3 : ℝ) := by dsimp only [u]; norm_cast
        _ = N ^ ((-(1 : ℝ) / 5) + 3) := by rw [← Real.rpow_add hN0]
        _ = N ^ ((14 : ℝ) / 5) := by norm_num
    exact h1.trans h2.symm
  set y : ℝ := t / s
  have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) hs0.le
  have hty : t = y * s := (div_mul_cancel₀ t hs0.ne').symm
  have hN3_pos : (0 : ℝ) < N ^ 3 := pow_pos hN0 3
  have hy_ineq : 1 ≤ y ^ 5 + y ^ 3 * u := by
    have hmul : 1 * N ^ 3 ≤ (y ^ 5 + y ^ 3 * u) * N ^ 3 := by
      calc 1 * N ^ 3 = N ^ 3 := one_mul _
        _ ≤ t ^ 5 + N * t ^ 3 := hpoly
        _ = (y * s) ^ 5 + N * (y * s) ^ 3 := by rw [hty]
        _ = y ^ 5 * s ^ 5 + y ^ 3 * (N * s ^ 3) := by ring
        _ = y ^ 5 * N ^ 3 + y ^ 3 * (u * N ^ 3) := by rw [hs5, hs3]
        _ = (y ^ 5 + y ^ 3 * u) * N ^ 3 := by ring
    exact le_of_mul_le_mul_right hmul hN3_pos
  have h1u : 1 - u ≤ y := one_sub_le_of_one_le_pow_five_add_pow_three_mul hu0 hu1 hy0 hy_ineq
  have hmul := mul_le_mul_of_nonneg_right h1u hs0.le
  rwa [← hty] at hmul

/-- **Explicit cycle-existence form of Theorem 4** (`main.tex:109-115`):
Every finite connected vertex-transitive graph $X$ on $n \ge 3$ vertices contains a cycle of length
$m \ge (1 - n^{-1/5}) n^{3/5}$. -/
theorem exists_cycle_length_ge_one_sub_rpow_mul_rpow [Finite V]
    (hconn : X.Connected) (hvt : X.IsVertexTransitive) (hn : 3 ≤ Nat.card V) :
    ∃ m : ℕ, X.HasCycleOfLength m ∧
      (1 - (Nat.card V : ℝ) ^ (-(1 : ℝ) / 5)) * (Nat.card V : ℝ) ^ ((3 : ℝ) / 5) ≤ (m : ℝ) := by
  have h2 : X.IsVertexConnected 2 := isVertexConnected_two_of_isVertexTransitive hconn hvt hn
  exact ⟨X.circumference, hasCycleOfLength_circumference_of_isVertexConnected_two h2,
    one_sub_rpow_mul_rpow_le_circumference hconn hvt hn⟩

/-- **Theorem 4** (`main.tex:109-111`, $o(1)$-function form):
There exists a function $f : \mathbb{N} \to \mathbb{R}$ with $f(n) \to 0$ as $n \to \infty$
(equivalently $f = o(1)$) such that every finite connected vertex-transitive graph on $n \ge 3$
vertices contains a cycle of length at least $(1 - f(n)) n^{3/5}$. -/
theorem main_theorem.{u} :
    ∃ f : ℕ → ℝ, Filter.Tendsto f atTop (nhds 0) ∧
      f =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ {V : Type u} [Finite V] (X : SimpleGraph V),
        X.Connected → X.IsVertexTransitive → 3 ≤ Nat.card V →
        ∃ m : ℕ, X.HasCycleOfLength m ∧
          (1 - f (Nat.card V)) * (Nat.card V : ℝ) ^ ((3 : ℝ) / 5) ≤ (m : ℝ) := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / 5)) atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ ↦ x ^ (-(1 : ℝ) / 5)) atTop (nhds 0) := by
      simpa [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 5)
    exact h1.comp tendsto_natCast_atTop_atTop
  refine ⟨fun n ↦ (n : ℝ) ^ (-(1 : ℝ) / 5), hlim, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 : ℝ) / 5) < c :=
      hlim.eventually (gt_mem_nhds hc)
    filter_upwards [hev] with n hn
    have hnonneg : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 5) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1), mul_one]
    exact hn.le
  · intro V _ X hconn hvt hn
    exact exists_cycle_length_ge_one_sub_rpow_mul_rpow hconn hvt hn

/-- **Theorem 4** (`main.tex:109-111`, $\varepsilon$-$N$ form):
For every $\varepsilon > 0$, there exists $N \in \mathbb{N}$ such that every finite connected
vertex-transitive graph on $n \ge \max(N, 3)$ vertices contains a cycle of length at least
$(1 - \varepsilon) n^{3/5}$. -/
theorem main_theorem_eps.{u} :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ {V : Type u} [Finite V] (X : SimpleGraph V),
        X.Connected → X.IsVertexTransitive → N ≤ Nat.card V → 3 ≤ Nat.card V →
        ∃ m : ℕ, X.HasCycleOfLength m ∧
          (1 - ε) * (Nat.card V : ℝ) ^ ((3 : ℝ) / 5) ≤ (m : ℝ) := by
  intro ε hε
  obtain ⟨f, hf_lim, -, hbound⟩ := main_theorem.{u}
  have hev : ∀ᶠ n : ℕ in atTop, f n < ε := hf_lim.eventually (gt_mem_nhds hε)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun {V} _ X hconn hvt hnN hn3 ↦ ?_⟩
  obtain ⟨m, hm_cyc, hm_bd⟩ := hbound X hconn hvt hn3
  refine ⟨m, hm_cyc, le_trans ?_ hm_bd⟩
  have hf_lt : f (Nat.card V) < ε := hN (Nat.card V) hnN
  have hpow_nonneg : (0 : ℝ) ≤ (Nat.card V : ℝ) ^ ((3 : ℝ) / 5) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact mul_le_mul_of_nonneg_right (by linarith) hpow_nonneg

end QuantitativeAndAsymptoticMainTheorem

section NonVacuityAndErratumWitness

/-- **Non-vacuity witness (3-connected case)**: the complete graph $K_4$ on `Fin 4` is finite,
connected, vertex-transitive, $3$-vertex-connected, and satisfies $n = 4 \ge 3$. -/
theorem nonvacuity_completeGraph_fin4 :
    (completeGraph (Fin 4)).Connected ∧
    (completeGraph (Fin 4)).IsVertexTransitive ∧
    (completeGraph (Fin 4)).IsVertexConnected 3 ∧
    3 ≤ Nat.card (Fin 4) := by
  refine ⟨?_, ?_, ?_, by simp⟩
  · refine Connected.mk fun u v ↦ ?_
    by_cases huv : u = v
    · exact huv ▸ Reachable.refl u
    · exact Adj.reachable huv
  · rw [SimpleGraph.isVertexTransitive_iff]
    intro u v
    refine ⟨⟨Equiv.swap u v, ?_⟩, Equiv.swap_apply_left u v⟩
    intro a b
    simp [completeGraph]
  · rw [isVertexConnected_iff]
    refine ⟨by norm_num, fun s _ u v ↦ ?_⟩
    by_cases huv : u = v
    · exact huv ▸ Reachable.refl u
    · exact Adj.reachable (show u.1 ≠ v.1 from fun h ↦ huv (Subtype.ext h))

/-- **Non-vacuity witness (2-regular cycle case)**: the $4$-cycle `cycleGraph 4` on `Fin 4` is
finite, connected, vertex-transitive, and satisfies $n = 4 \ge 3$. -/
theorem nonvacuity_cycleGraph_fin4 :
    (cycleGraph 4).Connected ∧
    (cycleGraph 4).IsVertexTransitive ∧
    3 ≤ Nat.card (Fin 4) := by
  refine ⟨?_, SimpleGraph.cycleGraph_four_isVertexTransitive, by simp⟩
  have h01 : (cycleGraph 4).Adj (0 : Fin 4) 1 := by decide
  have h12 : (cycleGraph 4).Adj (1 : Fin 4) 2 := by decide
  have h23 : (cycleGraph 4).Adj (2 : Fin 4) 3 := by decide
  refine Connected.mk fun u v ↦ ?_
  have h0 : ∀ w : Fin 4, (cycleGraph 4).Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  exact (h0 u).symm.trans (h0 v)

/-- **Concrete witness for the proof erratum in `main.tex:104`**: in a $5$-vertex graph formed by
two triangles $(0, 1, 2)$ and $(0, 3, 4)$ joined by single-edge paths $P = (1, 3)$ and
$P' = (2, 4)$, the two rerouted cycles $C_1', C_2'$ produced by
`exists_two_cycles_of_two_paths_rerouting` have $|V(C_1')| + |V(C_2')| = 10$, equal to
$|V(C_1)| + |V(C_2)| + 2|E(P)| + 2|E(P')| = 3 + 3 + 2 + 2 = 10$, whereas the formula
$|V(C_1)| + |V(C_2)| + 2|V(P)| + 2|V(P')|$ printed in `main.tex:104` evaluates to $14 \ne 10$. -/
theorem erratum_lemma3_rerouting_sum_witness :
    ∃ (X : SimpleGraph (Fin 5)) (c₁ c₂ : X.Walk 0 0)
      (p₁ : X.Walk 1 3) (p₂ : X.Walk 2 4)
      (c₁' : X.Walk 1 1) (c₂' : X.Walk 3 3),
      c₁.IsCycle ∧ c₂.IsCycle ∧ p₁.IsPath ∧ p₂.IsPath ∧
      c₁'.IsCycle ∧ c₂'.IsCycle ∧
      c₁'.length + c₂'.length = c₁.length + c₂.length + 2 * p₁.length + 2 * p₂.length ∧
      c₁'.length + c₂'.length ≠
        c₁.length + c₂.length + 2 * p₁.support.length + 2 * p₂.support.length := by
  let X : SimpleGraph (Fin 5) := completeGraph (Fin 5)
  have h01 : X.Adj 0 1 := by decide
  have h12 : X.Adj 1 2 := by decide
  have h20 : X.Adj 2 0 := by decide
  have h03 : X.Adj 0 3 := by decide
  have h34 : X.Adj 3 4 := by decide
  have h40 : X.Adj 4 0 := by decide
  have h13 : X.Adj 1 3 := by decide
  have h24 : X.Adj 2 4 := by decide
  let c₁ : X.Walk 0 0 := Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil))
  let c₂ : X.Walk 0 0 := Walk.cons h03 (Walk.cons h34 (Walk.cons h40 Walk.nil))
  let p₁ : X.Walk 1 3 := h13.toWalk
  let p₂ : X.Walk 2 4 := h24.toWalk
  let c₁' : X.Walk 1 1 :=
    Walk.cons h01.symm (Walk.cons h20.symm
      (Walk.cons h24 (Walk.cons h34.symm (Walk.cons h13.symm Walk.nil))))
  let c₂' : X.Walk 3 3 :=
    Walk.cons h03.symm (Walk.cons h40.symm
      (Walk.cons h24.symm (Walk.cons h12.symm (Walk.cons h13 Walk.nil))))
  refine ⟨X, c₁, c₂, p₁, p₂, c₁', c₂', ?_, ?_, h13.isPath_toWalk, h24.isPath_toWalk, ?_, ?_,
    by simp [c₁, c₂, c₁', c₂', p₁, p₂], by simp [c₁, c₂, c₁', c₂', p₁, p₂]⟩
  · rw [Walk.isCycle_def]
    exact ⟨⟨by simp [c₁, Walk.edges_cons]⟩, by simp [c₁], by simp [c₁, Walk.support_cons]⟩
  · rw [Walk.isCycle_def]
    exact ⟨⟨by simp [c₂, Walk.edges_cons]⟩, by simp [c₂], by simp [c₂, Walk.support_cons]⟩
  · rw [Walk.isCycle_def]
    exact ⟨⟨by simp [c₁', Walk.edges_cons]⟩, by simp [c₁'], by simp [c₁', Walk.support_cons]⟩
  · rw [Walk.isCycle_def]
    exact ⟨⟨by simp [c₂', Walk.edges_cons]⟩, by simp [c₂'], by simp [c₂', Walk.support_cons]⟩

end NonVacuityAndErratumWitness

end Papers.arxiv_2302_04255

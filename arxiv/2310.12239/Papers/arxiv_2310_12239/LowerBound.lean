module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsvi Kopelowitz, Ariel Korin, Liam Roditty,
   "On the Space Usage of Approximate Distance Oracles with Sub-2 Stretch", arXiv:2310.12239,
   https://arxiv.org/abs/2310.12239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12239.LowerBoundInfra
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 Conditional Lower Bounds: Lemma 1.7, Theorem 1.5, and Theorem 1.6

This module completes the conditional lower bounds of `arXiv:2310.12239` under Hypothesis 1.2
(`SetIntersectionHypothesis`):

- **Lemma 1.7** (`lem:CLB general distinguisher`, `main.tex:304-306, 633-707`): for any
  `2 ≤ k(n) ≤ log₂ n`, every constant-query-time, `O(log n)`-word-size `(k, k + 2)`-distinguisher
  oracle for connected `n`-vertex graphs with maximum degree `Θ(n^{1/k})` requires
  `\tilde{\Omega}(n^2)` space.
- **Theorem 1.5** (`thm:main lower bound`, `main.tex:240-242, 631`): immediate corollary for
  `(2, 1 - k)`-stretch ADOs on connected graphs with maximum degree `Θ(n^{1/k})`.
- **Theorem 1.6** (`thm:mult lower bound`, `main.tex:249-251, 713-723`): for every `ε, c > 0`,
  every `(2 - ε, c)`-stretch ADO for connected graphs with maximum degree `\tilde{Θ}(1)` (in fact,
  for any polylogarithmic degree window `c₁ (log₂ n + 1)^{d₁} ≤ Δ_G ≤ c₂ (log₂ n + 1)^{d₂}`,
  including constant degree `d₁ = d₂ = 0`) requires `\tilde{\Omega}(n^2)` space.

## Main results

- `Papers.arxiv_2310_12239.lem_clb_general_distinguisher`: **Lemma 1.7**.
- `Papers.arxiv_2310_12239.thm_main_lower_bound`: **Theorem 1.5**.
- `Papers.arxiv_2310_12239.thm_mult_lower_bound`: **Theorem 1.6**.
- Non-vacuity witnesses for the graph families and parameter regimes of Lemma 1.7, Theorem 1.5,
  and Theorem 1.6.
-/

public section

namespace Papers.arxiv_2310_12239

open SimpleGraph Finset


/-- Helper: wrap any base `(K, K + 2)`-separated graph gadget `H` via `padToTargetGraph` into a
connected `m`-vertex graph with max degree in `[c₁ * m^{1/K}, c₂ * m^{1/K}]` and reduce `ds`. -/
private theorem wrap_distinguisher_reduction
    {N X m K ΔStar : ℕ} {c₁ c₂ : ℝ} (hK1 : 1 ≤ K) (hΔ1 : 1 ≤ ΔStar) (hΔ3 : 3 ≤ ΔStar)
    (hΔ_10 : 10 * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) ≤ (ΔStar : ℝ))
    (hΔ_c1 : c₁ * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) ≤ (ΔStar : ℝ))
    (hΔ_c2 : (ΔStar : ℝ) ≤ c₂ * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)))
    (P : SimpleGraph (Fin m) → Prop)
    (hP : ∀ G : SimpleGraph (Fin m), by
      classical
      exact G.Connected ∧
        c₁ * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) ≤ (G.maxDegree : ℝ) ∧
        (G.maxDegree : ℝ) ≤ c₂ * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) → P G)
    {S w T : ℕ}
    (ds : StaticCellProbeDS {G : SimpleGraph (Fin m) // P G} (Fin m × Fin m) Bool S w T)
    (hcorr : ∀ G : {G : SimpleGraph (Fin m) // P G},
      IsDistinguisher G.1 K (K + 2) (fun u v => ds.eval G (u, v)))
    {V : Type} [Fintype V]
    (hV1 : 1 ≤ Fintype.card V)
    (hVfit : Fintype.card V * (K + 1) + ΔStar ≤ m)
    (H : SetIntersectionInstance N X → SimpleGraph V)
    (uOf vOf : Fin N → V)
    (hdeg : ∀ inst, by
      classical
      exact ((H inst).maxDegree : ℝ) + 1 ≤ 10 * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)))
    (hyes : ∀ inst i j, (inst i ∩ inst j).Nonempty → (H inst).edist (uOf i) (vOf j) ≤ (K : ℕ∞))
    (hno : ∀ inst i j, ¬ (inst i ∩ inst j).Nonempty →
      ((K + 2 : ℕ) : ℕ∞) ≤ (H inst).edist (uOf i) (vOf j)) :
    ∃ dsSI : StaticCellProbeDS (SetIntersectionInstance N X) (Fin N × Fin N) Bool S w T,
      SolvesSetIntersection dsSI := by
  classical
  let encI : SetIntersectionInstance N X → {G : SimpleGraph (Fin m) // P G} := fun inst =>
    ⟨padToTargetGraph hΔ1 hVfit (H inst), hP _ ⟨
      padToTargetGraph_connected hV1 hK1 hΔ1 hVfit (H inst),
      by
        have hlo := padToTargetGraph_le_maxDegree hV1 hK1 hΔ1 hVfit (H inst)
        exact hΔ_c1.trans (by exact_mod_cast hlo),
      by
        have hH_le : (H inst).maxDegree + 1 ≤ ΔStar := by
          have h1 : (((H inst).maxDegree + 1 : ℕ) : ℝ) ≤ (ΔStar : ℝ) := by
            push_cast; exact (hdeg inst).trans hΔ_10
          exact_mod_cast h1
        have hmax : (padToTargetGraph hΔ1 hVfit (H inst)).maxDegree ≤ ΔStar :=
          (padToTargetGraph_maxDegree_le hV1 hK1 hΔ1 hVfit (H inst)).trans
            (max_le hH_le (max_le hΔ3 le_rfl))
        exact (by exact_mod_cast hmax : (_ : ℝ) ≤ (ΔStar : ℝ)).trans hΔ_c2⟩⟩
  let encQ : Fin N × Fin N → Fin m × Fin m := fun q =>
    (padToTargetVertex hΔ1 hVfit (uOf q.1), padToTargetVertex hΔ1 hVfit (vOf q.2))
  refine ⟨ds.reduce encI encQ id, (solvesSetIntersection_iff _).mpr fun inst i j => ?_⟩
  rw [StaticCellProbeDS.eval_reduce]
  dsimp only [id, encI, encQ]
  have hdist := isDistinguisher_iff.mp (hcorr (encI inst))
    (padToTargetVertex hΔ1 hVfit (uOf i)) (padToTargetVertex hΔ1 hVfit (vOf j))
  by_cases hne : (inst i ∩ inst j).Nonempty
  · have hle : (padToTargetGraph hΔ1 hVfit (H inst)).edist
        (padToTargetVertex hΔ1 hVfit (uOf i))
        (padToTargetVertex hΔ1 hVfit (vOf j)) ≤ (K : ℕ∞) :=
      (padToTargetGraph_edist_le hΔ1 hVfit (H inst) _ _).trans (hyes inst i j hne)
    simpa [hne] using hdist.1 hle
  · have hge : ((K + 2 : ℕ) : ℕ∞) ≤ (padToTargetGraph hΔ1 hVfit (H inst)).edist
        (padToTargetVertex hΔ1 hVfit (uOf i))
        (padToTargetVertex hΔ1 hVfit (vOf j)) :=
      padToTargetGraph_edist_ge hK1 hΔ1 hVfit (H inst)
        (by omega : K + 2 ≤ 2 * K + 1) (hno inst i j hne)
    simpa [hne] using hdist.2 hge

/-- Regime A (`K = 2`) of the fixed-window distinguisher reduction. -/
private theorem fixed_window_regimeA
    {N X m ΔStar : ℕ} {c₁ c₂ : ℝ} (hN : 4 ≤ N) (hX : 1 ≤ X)
    (hNm : N ≤ m) (hm_rad : 512 * X ^ 6 * N ≤ m)
    (hm_fit : 64 * (2 + 5) * (2 + 1) * X * N ≤ m)
    (hm_star : 4 * ΔStar ≤ m)
    (hΔ1 : 1 ≤ ΔStar) (hΔ3 : 3 ≤ ΔStar)
    (hΔ_10 : 10 * (m : ℝ) ^ ((1 : ℝ) / (2 : ℝ)) ≤ (ΔStar : ℝ))
    (hΔ_c1 : c₁ * (m : ℝ) ^ ((1 : ℝ) / (2 : ℝ)) ≤ (ΔStar : ℝ))
    (hΔ_c2 : (ΔStar : ℝ) ≤ c₂ * (m : ℝ) ^ ((1 : ℝ) / (2 : ℝ)))
    (P : SimpleGraph (Fin m) → Prop)
    (hP : ∀ G : SimpleGraph (Fin m), by
      classical
      exact G.Connected ∧
        c₁ * (m : ℝ) ^ ((1 : ℝ) / (2 : ℕ)) ≤ (G.maxDegree : ℝ) ∧
        (G.maxDegree : ℝ) ≤ c₂ * (m : ℝ) ^ ((1 : ℝ) / (2 : ℕ)) → P G)
    {S w T : ℕ}
    (ds : StaticCellProbeDS {G : SimpleGraph (Fin m) // P G} (Fin m × Fin m) Bool S w T)
    (hcorr : ∀ G : {G : SimpleGraph (Fin m) // P G},
      IsDistinguisher G.1 2 (2 + 2) (fun u v => ds.eval G (u, v))) :
    ∃ dsSI : StaticCellProbeDS (SetIntersectionInstance N X) (Fin N × Fin N) Bool S w T,
      SolvesSetIntersection dsSI := by
  classical
  have hm_ge1 : 1 ≤ m := by omega
  have hm_rpow_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / (2 : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast hm_ge1) (by positivity)
  have hN_rpow_le_m : (N : ℝ) ^ ((1 : ℝ) / (2 : ℝ)) ≤ (m : ℝ) ^ ((1 : ℝ) / (2 : ℝ)) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hNm) (by positivity)
  obtain ⟨d, _, hd_ge, hd_le, hd_rad⟩ := exists_balanced_radices (k := 2) (M := N)
    (by decide) (by omega)
  let ι := embedFinMixedRadix hd_ge
  have hcard : Fintype.card (UnionVert 2 d X) = (2 + X) * ∏ i : Fin 2, d i := by
    simpa using card_unionVert d X
  have hV1 : 1 ≤ Fintype.card (UnionVert 2 d X) := by
    rw [hcard]; exact Nat.mul_pos (by omega) (by omega)
  have hVfit : Fintype.card (UnionVert 2 d X) * (2 + 1) + ΔStar ≤ m := by
    rw [hcard]
    have h1 : (2 + X) * (∏ i : Fin 2, d i) ≤ 6 * X * N := by
      calc (2 + X) * (∏ i : Fin 2, d i)
          ≤ (3 * X) * (2 * N) := Nat.mul_le_mul (by omega) hd_le
        _ = 6 * X * N := by ring
    have h2 : 4 * ((2 + X) * (∏ i : Fin 2, d i) * (2 + 1)) ≤ 64 * (2 + 5) * (2 + 1) * X * N := by
      calc 4 * ((2 + X) * (∏ i : Fin 2, d i) * (2 + 1))
          ≤ 4 * (6 * X * N * 3) := by gcongr
        _ = 72 * (X * N) := by ring
        _ ≤ 1344 * (X * N) := Nat.mul_le_mul_right (X * N) (by decide)
        _ = 64 * (2 + 5) * (2 + 1) * X * N := by ring
    omega
  refine wrap_distinguisher_reduction (by decide) hΔ1 hΔ3
    (by simpa using hΔ_10) (by simpa using hΔ_c1) (by simpa using hΔ_c2) P hP ds hcorr
    hV1 hVfit (fun inst => setUnionGraph inst d ι)
    (fun i => .left (ι i)) (fun j => .right (ι j)) ?_ ?_ ?_
  · intro inst
    have hD : ∀ i : Fin 2, (d i : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / (2 : ℝ)) := by
      simpa using hd_rad
    have hXsqrt : (X : ℝ) * (N : ℝ) ^ ((1 : ℝ) / (2 : ℝ)) ≤ (m : ℝ) ^ ((1 : ℝ) / (2 : ℝ)) := by
      have h1 : (X : ℝ) ^ 2 * (N : ℝ) ≤ (m : ℝ) := by
        have : X ^ 2 * N ≤ 512 * X ^ 6 * N := by
          have hX1 : X ^ 2 ≤ X ^ 6 := Nat.pow_le_pow_right hX (by decide)
          nlinarith
        exact_mod_cast this.trans hm_rad
      have h2 : (X : ℝ) = ((X : ℝ) ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [h2, ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) h1 (by positivity)
    have hmax : ((setUnionGraph inst d ι).maxDegree : ℝ) ≤ 4 * (m : ℝ) ^ ((1 : ℝ) / (2 : ℝ)) := by
      have hdeg_all : ∀ u : UnionVert 2 d X,
          ((setUnionGraph inst d ι).degree u : ℝ) ≤ 4 * (m : ℝ) ^ ((1 : ℝ) / (2 : ℝ)) := by
        intro u
        have hu := setUnionGraph_degree_le (by decide) inst d ι u
        cases u with
        | left x =>
          have h1 : ((setUnionGraph inst d ι).degree (.left x) : ℝ) ≤
              (X : ℝ) * (d ⟨0, by decide⟩ : ℝ) := by exact_mod_cast hu
          have h2 := hD ⟨0, by decide⟩
          have hXnn : (0 : ℝ) ≤ (X : ℝ) := by positivity
          calc ((setUnionGraph inst d ι).degree (.left x) : ℝ)
              ≤ (X : ℝ) * (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) := by nlinarith
            _ = 2 * ((X : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2)) := by ring
            _ ≤ 4 * (m : ℝ) ^ ((1 : ℝ) / 2) := by linarith
        | right x =>
          have h1 : ((setUnionGraph inst d ι).degree (.right x) : ℝ) ≤
              (X : ℝ) * (d ⟨1, by decide⟩ : ℝ) := by exact_mod_cast hu
          have h2 := hD ⟨1, by decide⟩
          have hXnn : (0 : ℝ) ≤ (X : ℝ) := by positivity
          calc ((setUnionGraph inst d ι).degree (.right x) : ℝ)
              ≤ (X : ℝ) * (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) := by nlinarith
            _ = 2 * ((X : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2)) := by ring
            _ ≤ 4 * (m : ℝ) ^ ((1 : ℝ) / 2) := by linarith
        | mid t y z =>
          have h1 : ((setUnionGraph inst d ι).degree (.mid t y z) : ℝ) ≤
              (d ⟨t.1, by omega⟩ : ℝ) + (d ⟨t.1 + 1, by omega⟩ : ℝ) := by exact_mod_cast hu
          have ha := hD ⟨t.1, by omega⟩
          have hb := hD ⟨t.1 + 1, by omega⟩
          linarith
      have hnat : (setUnionGraph inst d ι).maxDegree ≤
          Nat.floor (4 * (m : ℝ) ^ ((1 : ℝ) / (2 : ℝ))) :=
        SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun u => Nat.le_floor (hdeg_all u)
      exact (by exact_mod_cast hnat : (_ : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    norm_num at hm_rpow_ge1 hmax ⊢
    linarith
  · intro inst i j hne
    rw [setUnionGraph_edist_eq_k (by decide) inst d ι hne]
  · intro inst i j hdisj
    exact setUnionGraph_edist_ge_k_add_two (by decide) inst d ι hdisj

/-- Regime B (`3 ≤ K`, `2 * h * K ≤ log₂ N`) of the fixed-window distinguisher reduction. -/
private theorem fixed_window_regimeB
    {N X m K h ΔStar : ℕ} {c₁ c₂ : ℝ} (hN : 4 ≤ N) (hX : 1 ≤ X) (hK3 : 3 ≤ K)
    (hh1 : 1 ≤ h) (hX_le_2h : X ≤ 2 ^ h) (hRegB : 2 * h * K ≤ Nat.log 2 N)
    (hNm : N ≤ m) (hm_rad : 512 * X ^ 6 * N ≤ m)
    (hm_fit : 64 * (K + 5) * (K + 1) * X * N ≤ m)
    (hm_star : 4 * ΔStar ≤ m)
    (hΔ1 : 1 ≤ ΔStar) (hΔ3 : 3 ≤ ΔStar)
    (hΔ_10 : 10 * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) ≤ (ΔStar : ℝ))
    (hΔ_c1 : c₁ * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) ≤ (ΔStar : ℝ))
    (hΔ_c2 : (ΔStar : ℝ) ≤ c₂ * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)))
    (P : SimpleGraph (Fin m) → Prop)
    (hP : ∀ G : SimpleGraph (Fin m), by
      classical
      exact G.Connected ∧
        c₁ * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) ≤ (G.maxDegree : ℝ) ∧
        (G.maxDegree : ℝ) ≤ c₂ * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) → P G)
    {S w T : ℕ}
    (ds : StaticCellProbeDS {G : SimpleGraph (Fin m) // P G} (Fin m × Fin m) Bool S w T)
    (hcorr : ∀ G : {G : SimpleGraph (Fin m) // P G},
      IsDistinguisher G.1 K (K + 2) (fun u v => ds.eval G (u, v))) :
    ∃ dsSI : StaticCellProbeDS (SetIntersectionInstance N X) (Fin N × Fin N) Bool S w T,
      SolvesSetIntersection dsSI := by
  classical
  have hK2 : 2 ≤ K := by omega
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hK_rpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hm_rpow_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ m)) (by positivity)
  have hN_rpow_le_m : (N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) ≤ (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hNm) (by positivity)
  have hX_le_half : (X : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (2 * (K : ℝ))) := by
    have hpow1 : X ^ (2 * K) ≤ N := by
      calc X ^ (2 * K) ≤ (2 ^ h) ^ (2 * K) := Nat.pow_le_pow_left hX_le_2h _
        _ = 2 ^ (h * (2 * K)) := (pow_mul 2 h (2 * K)).symm
        _ = 2 ^ (2 * h * K) := by congr 1; ring
        _ ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by decide) hRegB
        _ ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hpow2 : (X : ℝ) ^ ((2 * (K : ℝ)) : ℝ) ≤ (N : ℝ) := by
      have hEq : ((2 * (K : ℝ)) : ℝ) = ((2 * K : ℕ) : ℝ) := by push_cast; ring
      rw [hEq, Real.rpow_natCast]
      exact_mod_cast hpow1
    calc (X : ℝ) = ((X : ℝ) ^ ((2 * (K : ℝ)) : ℝ)) ^ ((1 : ℝ) / (2 * (K : ℝ))) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity), Real.rpow_one]
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / (2 * (K : ℝ))) :=
          Real.rpow_le_rpow (by positivity) hpow2 (by positivity)
  have h2_le_half : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (2 * (K : ℝ))) := by
    have hpow1 : 2 ^ (2 * K) ≤ N := by
      calc 2 ^ (2 * K) ≤ 2 ^ (2 * h * K) :=
            Nat.pow_le_pow_right (by decide) (by nlinarith)
        _ ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by decide) hRegB
        _ ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hpow2 : (2 : ℝ) ^ ((2 * (K : ℝ)) : ℝ) ≤ (N : ℝ) := by
      have hEq : ((2 * (K : ℝ)) : ℝ) = ((2 * K : ℕ) : ℝ) := by push_cast; ring
      rw [hEq, Real.rpow_natCast]
      exact_mod_cast hpow1
    calc (2 : ℝ) = ((2 : ℝ) ^ ((2 * (K : ℝ)) : ℝ)) ^ ((1 : ℝ) / (2 * (K : ℝ))) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity), Real.rpow_one]
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / (2 * (K : ℝ))) :=
          Real.rpow_le_rpow (by positivity) hpow2 (by positivity)
  have hsplit_rpow : (N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) =
      (N : ℝ) ^ ((1 : ℝ) / (2 * (K : ℝ))) * (N : ℝ) ^ ((1 : ℝ) / (2 * (K : ℝ))) := by
    rw [← Real.rpow_add hN_rpos]; congr 1; field_simp; ring
  have hratio_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) / (X : ℝ) := by
    rw [le_div_iff₀ (by positivity), hsplit_rpow]
    exact mul_le_mul h2_le_half hX_le_half (by positivity) (by positivity)
  let d₀ : ℕ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) / (X : ℝ))
  have hd0_ge2 : 2 ≤ d₀ := Nat.le_floor hratio_ge2
  have hd0_le : (d₀ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) / (X : ℝ) :=
    Nat.floor_le (by positivity)
  have hXd0_le : (X : ℝ) * (d₀ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < (X : ℝ))).mp hd0_le
    linarith
  have hd0_ge_half : (N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) / (2 * (X : ℝ)) ≤ (d₀ : ℝ) := by
    have hlt : (N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) / (X : ℝ) < (d₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hd0_ge1r : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ d₀)
    have : (N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) / (2 * (X : ℝ)) =
        ((N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) / (X : ℝ)) / 2 := by ring
    rw [this]; linarith
  have hd0_sq_le_N : d₀ ^ 2 ≤ N := by
    have h1 : (d₀ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
      have hX1r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      calc (d₀ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) / (X : ℝ) := hd0_le
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) / 1 := div_le_div_of_nonneg_left (by positivity)
              (by positivity) hX1r
        _ = (N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := div_one _
    have h2 : (d₀ : ℝ) ^ (2 : ℝ) ≤ (N : ℝ) := by
      calc (d₀ : ℝ) ^ (2 : ℝ)
          ≤ ((N : ℝ) ^ ((1 : ℝ) / (K : ℝ))) ^ (2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) h1 (by positivity)
        _ = (N : ℝ) ^ ((2 : ℝ) / (K : ℝ)) := by
              rw [← Real.rpow_mul (by positivity)]; congr 1; ring
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast (by omega : 1 ≤ N))
              (by rw [div_le_one hK_rpos]; exact_mod_cast (by omega : 2 ≤ K))
        _ = (N : ℝ) := Real.rpow_one _
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
    exact_mod_cast h2
  let M : ℕ := (N + d₀ ^ 2 - 1) / d₀ ^ 2
  have hM_ge1 : 1 ≤ M := by
    have hpos : 0 < d₀ ^ 2 := by positivity
    exact (Nat.le_div_iff_mul_le hpos).mpr (by omega)
  have hN_le_d0M : N ≤ d₀ ^ 2 * M := by
    dsimp only [M]
    have hpos : 0 < d₀ ^ 2 := by positivity
    have hdiv := Nat.div_add_mod (N + d₀ ^ 2 - 1) (d₀ ^ 2)
    have hmod := Nat.mod_lt (N + d₀ ^ 2 - 1) hpos
    omega
  have hd0M_le : d₀ ^ 2 * M ≤ N + d₀ ^ 2 := by
    dsimp only [M]
    have h1 := Nat.mul_div_le (N + d₀ ^ 2 - 1) (d₀ ^ 2)
    omega
  obtain ⟨dMid, _, hdMid_ge, hdMid_le, hdMid_rad⟩ :=
    exists_balanced_radices (k := K - 2) (M := M) (by omega) hM_ge1
  let d : Fin K → ℕ := fun i =>
    if h0 : i.1 = 0 then d₀
    else if hL : i.1 = K - 1 then d₀
    else dMid ⟨i.1 - 1, by have := i.2; omega⟩
  have hprod_d : ∏ i : Fin K, d i = d₀ ^ 2 * ∏ j : Fin (K - 2), dMid j := by
    have hK_eq : K = (K - 2) + 2 := by omega
    let e : Fin ((K - 2) + 2) ≃ Fin K := finCongr hK_eq.symm
    rw [← Equiv.prod_comp e d, Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    have hd_last : d (e (Fin.last ((K - 2) + 1))) = d₀ := by
      have hv : (e (Fin.last ((K - 2) + 1))).1 = K - 1 := by dsimp [e]; omega
      simp only [d, hv, ↓reduceDIte]
      split_ifs <;> rfl
    have hd_zero : d (e (Fin.castSucc 0)) = d₀ := by
      have hv : (e (Fin.castSucc 0)).1 = 0 := rfl
      simp only [d, hv, ↓reduceDIte]
    have hmid : ∀ j : Fin (K - 2), d (e (Fin.castSucc j.succ)) = dMid j := fun j => by
      have hv : (e (Fin.castSucc j.succ)).1 = j.1 + 1 := rfl
      have hne0 : (e (Fin.castSucc j.succ)).1 ≠ 0 := by omega
      have hneL : (e (Fin.castSucc j.succ)).1 ≠ K - 1 := by have := j.2; omega
      simp only [d, hne0, hneL, ↓reduceDIte]
      exact congrArg dMid (Fin.ext (by dsimp only; omega))
    rw [hd_last, hd_zero]
    simp_rw [hmid]
    ring
  have hN_le_prod : N ≤ ∏ i : Fin K, d i := by
    rw [hprod_d]
    exact hN_le_d0M.trans (Nat.mul_le_mul_left _ hdMid_ge)
  have hprod_le_4N : ∏ i : Fin K, d i ≤ 4 * N := by
    rw [hprod_d]
    calc d₀ ^ 2 * ∏ j : Fin (K - 2), dMid j
        ≤ d₀ ^ 2 * (2 * M) := Nat.mul_le_mul_left _ hdMid_le
      _ = 2 * (d₀ ^ 2 * M) := by ring
      _ ≤ 2 * (N + d₀ ^ 2) := Nat.mul_le_mul_left 2 hd0M_le
      _ ≤ 4 * N := by omega
  let ι := embedFinMixedRadix hN_le_prod
  have hcard : Fintype.card (UnionVert K d X) = (2 + (K - 1) * X) * ∏ i : Fin K, d i :=
    card_unionVert d X
  have hV1 : 1 ≤ Fintype.card (UnionVert K d X) := by
    rw [hcard]; exact Nat.mul_pos (by omega) (by omega)
  have hVfit : Fintype.card (UnionVert K d X) * (K + 1) + ΔStar ≤ m := by
    rw [hcard]
    have h1 : (2 + (K - 1) * X) * (∏ i : Fin K, d i) ≤ 4 * (K + 1) * X * N := by
      have h2 : 2 + (K - 1) * X ≤ (K + 1) * X := by
        have hKeq : (K - 1) + 2 = K + 1 := by omega
        calc 2 + (K - 1) * X ≤ 2 * X + (K - 1) * X :=
              Nat.add_le_add_right (Nat.le_mul_of_pos_right 2 hX) _
          _ = ((K - 1) + 2) * X := by ring
          _ = (K + 1) * X := by rw [hKeq]
      calc (2 + (K - 1) * X) * (∏ i : Fin K, d i)
          ≤ ((K + 1) * X) * (4 * N) := Nat.mul_le_mul h2 hprod_le_4N
        _ = 4 * (K + 1) * X * N := by ring
    have h2 : 4 * ((2 + (K - 1) * X) * (∏ i : Fin K, d i) * (K + 1)) ≤
        64 * (K + 5) * (K + 1) * X * N := by
      calc 4 * ((2 + (K - 1) * X) * (∏ i : Fin K, d i) * (K + 1))
          ≤ 4 * (4 * (K + 1) * X * N * (K + 1)) := by gcongr
        _ = 16 * (K + 1) * (K + 1) * X * N := by ring
        _ ≤ 64 * (K + 5) * (K + 1) * X * N := by gcongr <;> decide
    omega
  have hM_real : (M : ℝ) ≤ 8 * (X : ℝ) ^ 2 * (N : ℝ) ^ (1 - 2 / (K : ℝ)) := by
    have hd0_sq_ge : (N : ℝ) ^ (2 / (K : ℝ)) / (4 * (X : ℝ) ^ 2) ≤ (d₀ : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hd0_ge_half 2
      calc (N : ℝ) ^ (2 / (K : ℝ)) / (4 * (X : ℝ) ^ 2)
          = ((N : ℝ) ^ ((1 : ℝ) / (K : ℝ))) ^ 2 / (2 * (X : ℝ)) ^ 2 := by
              rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul (by positivity)]
              congr 1; · congr 1; ring
              · ring
        _ = ((N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) / (2 * (X : ℝ))) ^ 2 := (div_pow _ _ 2).symm
        _ ≤ (d₀ : ℝ) ^ 2 := hsq
    have hdiv_le : (N : ℝ) / (d₀ : ℝ) ^ 2 ≤ 4 * (X : ℝ) ^ 2 * (N : ℝ) ^ (1 - 2 / (K : ℝ)) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (d₀ : ℝ) ^ 2)]
      have hNr : (N : ℝ) = (N : ℝ) ^ (1 - 2 / (K : ℝ)) * (N : ℝ) ^ (2 / (K : ℝ)) := by
        rw [← Real.rpow_add hN_rpos]; ring_nf; exact (Real.rpow_one _).symm
      calc (N : ℝ) = (N : ℝ) ^ (1 - 2 / (K : ℝ)) * (N : ℝ) ^ (2 / (K : ℝ)) := hNr
        _ = 4 * (X : ℝ) ^ 2 * (N : ℝ) ^ (1 - 2 / (K : ℝ)) *
              ((N : ℝ) ^ (2 / (K : ℝ)) / (4 * (X : ℝ) ^ 2)) := by
              field_simp
        _ ≤ 4 * (X : ℝ) ^ 2 * (N : ℝ) ^ (1 - 2 / (K : ℝ)) * (d₀ : ℝ) ^ 2 := by gcongr
    have h1_le : (1 : ℝ) ≤ 4 * (X : ℝ) ^ 2 * (N : ℝ) ^ (1 - 2 / (K : ℝ)) := by
      have hX1r : (1 : ℝ) ≤ (X : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
        nlinarith
      have hNpow1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - 2 / (K : ℝ)) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N))
          (by rw [sub_nonneg, div_le_one hK_rpos]; exact_mod_cast (by omega : 2 ≤ K))
      nlinarith
    have hM_le_div : (M : ℝ) ≤ (N : ℝ) / (d₀ : ℝ) ^ 2 + 1 := by
      have h1 : (d₀ : ℝ) ^ 2 * (M : ℝ) ≤ (N : ℝ) + (d₀ : ℝ) ^ 2 := by exact_mod_cast hd0M_le
      have h2 : (M : ℝ) ≤ ((N : ℝ) + (d₀ : ℝ) ^ 2) / (d₀ : ℝ) ^ 2 :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      rw [add_div, div_self (by positivity)] at h2
      exact h2
    linarith
  have hMid_le_2m : ∀ j : Fin (K - 2), (dMid j : ℝ) ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
    intro j
    have hKm2_pos : (0 : ℝ) < ((K - 2 : ℕ) : ℝ) := by
      have : 1 ≤ K - 2 := by omega
      exact_mod_cast this
    have hKm2_eq : ((K - 2 : ℕ) : ℝ) = (K : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hexp_le : (1 : ℝ) / ((K - 2 : ℕ) : ℝ) ≤ 3 / (K : ℝ) := by
      rw [div_le_div_iff₀ hKm2_pos hK_rpos, hKm2_eq]
      have hK3r : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK3
      linarith
    have h8X2_ge1 : (1 : ℝ) ≤ 8 * (X : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      nlinarith
    have hMrpow : (M : ℝ) ^ ((1 : ℝ) / ((K - 2 : ℕ) : ℝ)) ≤ (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
      calc (M : ℝ) ^ ((1 : ℝ) / ((K - 2 : ℕ) : ℝ))
          ≤ (8 * (X : ℝ) ^ 2 * (N : ℝ) ^ (1 - 2 / (K : ℝ))) ^ ((1 : ℝ) / ((K - 2 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hM_real (by positivity)
        _ = (8 * (X : ℝ) ^ 2) ^ ((1 : ℝ) / ((K - 2 : ℕ) : ℝ)) *
              ((N : ℝ) ^ (1 - 2 / (K : ℝ))) ^ ((1 : ℝ) / ((K - 2 : ℕ) : ℝ)) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (8 * (X : ℝ) ^ 2) ^ (3 / (K : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
            have hNpart : ((N : ℝ) ^ (1 - 2 / (K : ℝ))) ^ ((1 : ℝ) / ((K - 2 : ℕ) : ℝ)) =
                (N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
              rw [← Real.rpow_mul (by positivity), hKm2_eq]
              congr 1
              have hKm2_ne : (K : ℝ) - 2 ≠ 0 := by linarith
              field_simp [hK_rpos.ne', hKm2_ne]
            rw [hNpart]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le h8X2_ge1 hexp_le) (by positivity)
        _ = ((512 * (X : ℝ) ^ 6) ^ ((1 : ℝ) / (K : ℝ))) * (N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
            congr 1
            have h512 : (512 : ℝ) * (X : ℝ) ^ 6 = (8 * (X : ℝ) ^ 2) ^ (3 : ℝ) := by
              rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
            rw [h512, ← Real.rpow_mul (by positivity)]; congr 1; ring
        _ = (512 * (X : ℝ) ^ 6 * (N : ℝ)) ^ ((1 : ℝ) / (K : ℝ)) :=
            (Real.mul_rpow (by positivity) (by positivity)).symm
        _ ≤ (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
            exact_mod_cast hm_rad
    exact (hdMid_rad j).trans (by linarith)
  have hd0_le_N : (d₀ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) :=
    (le_mul_of_one_le_left (Nat.cast_nonneg d₀) (by exact_mod_cast hX)).trans hXd0_le
  have hd0_le_2m : (d₀ : ℝ) ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) :=
    hd0_le_N.trans (hN_rpow_le_m.trans (by linarith))
  have hd_all : ∀ i : Fin K, (d i : ℝ) ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
    intro i
    dsimp only [d]
    split_ifs
    · exact hd0_le_2m
    · exact hd0_le_2m
    · exact hMid_le_2m _
  refine wrap_distinguisher_reduction (by omega) hΔ1 hΔ3 hΔ_10 hΔ_c1 hΔ_c2 P hP ds hcorr
    hV1 hVfit (fun inst => setUnionGraph inst d ι)
    (fun i => .left (ι i)) (fun j => .right (ι j)) ?_ ?_ ?_
  · intro inst
    have hdeg_all : ∀ u : UnionVert K d X,
        ((setUnionGraph inst d ι).degree u : ℝ) ≤ 4 * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
      intro u
      have hu := setUnionGraph_degree_le hK2 inst d ι u
      cases u with
      | left x =>
        have h1 : ((setUnionGraph inst d ι).degree (.left x) : ℝ) ≤
            (X : ℝ) * (d ⟨0, by omega⟩ : ℝ) := by exact_mod_cast hu
        have hd0eq : d ⟨0, by omega⟩ = d₀ := by
          dsimp only [d]; split_ifs with h1 <;> first | rfl | exact False.elim (h1 rfl)
        rw [hd0eq] at h1
        linarith
      | right x =>
        have h1 : ((setUnionGraph inst d ι).degree (.right x) : ℝ) ≤
            (X : ℝ) * (d ⟨K - 1, by omega⟩ : ℝ) := by exact_mod_cast hu
        have hdLeq : d ⟨K - 1, by omega⟩ = d₀ := by
          dsimp only [d]; split_ifs with h1 h2 <;> first | rfl | exact False.elim (h2 rfl)
        rw [hdLeq] at h1
        linarith
      | mid t y z =>
        have h1 : ((setUnionGraph inst d ι).degree (.mid t y z) : ℝ) ≤
            (d ⟨t.1, by omega⟩ : ℝ) + (d ⟨t.1 + 1, by omega⟩ : ℝ) := by exact_mod_cast hu
        have ha := hd_all ⟨t.1, by omega⟩
        have hb := hd_all ⟨t.1 + 1, by omega⟩
        linarith
    have hnat : (setUnionGraph inst d ι).maxDegree ≤
        Nat.floor (4 * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ))) :=
      SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun u => Nat.le_floor (hdeg_all u)
    have hmax : ((setUnionGraph inst d ι).maxDegree : ℝ) ≤ 4 * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) :=
      (by exact_mod_cast hnat : (_ : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    linarith
  · intro inst i j hne
    rw [setUnionGraph_edist_eq_k hK2 inst d ι hne]
  · intro inst i j hdisj
    exact setUnionGraph_edist_ge_k_add_two hK2 inst d ι hdisj

/-- Regime C (`3 ≤ K`, `log₂ N < 2 * h * K`) of the fixed-window distinguisher reduction. -/
private theorem fixed_window_regimeC
    {N X m K h ΔStar : ℕ} {c₁ c₂ : ℝ} (hN : 4 ≤ N) (hK3 : 3 ≤ K)
    (hh1 : 1 ≤ h) (hX_le_2h : X ≤ 2 ^ h) (h2h_le_2X : 2 ^ h ≤ 2 * X)
    (hlog_h : 32 * h ^ 3 ≤ Nat.log 2 N) (hK_gt : Nat.log 2 N < 2 * h * K)
    (hNm : N ≤ m) (hm_fit : 64 * (K + 5) * (K + 1) * X * N ≤ m)
    (hm_star : 4 * ΔStar ≤ m)
    (hΔ1 : 1 ≤ ΔStar) (hΔ3 : 3 ≤ ΔStar)
    (hΔ_10 : 10 * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) ≤ (ΔStar : ℝ))
    (hΔ_c1 : c₁ * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) ≤ (ΔStar : ℝ))
    (hΔ_c2 : (ΔStar : ℝ) ≤ c₂ * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)))
    (P : SimpleGraph (Fin m) → Prop)
    (hP : ∀ G : SimpleGraph (Fin m), by
      classical
      exact G.Connected ∧
        c₁ * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) ≤ (G.maxDegree : ℝ) ∧
        (G.maxDegree : ℝ) ≤ c₂ * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) → P G)
    {S w T : ℕ}
    (ds : StaticCellProbeDS {G : SimpleGraph (Fin m) // P G} (Fin m × Fin m) Bool S w T)
    (hcorr : ∀ G : {G : SimpleGraph (Fin m) // P G},
      IsDistinguisher G.1 K (K + 2) (fun u v => ds.eval G (u, v))) :
    ∃ dsSI : StaticCellProbeDS (SetIntersectionInstance N X) (Fin N × Fin N) Bool S w T,
      SolvesSetIntersection dsSI := by
  classical
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hK_rpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hm_rpow_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ m)) (by positivity)
  have hN_rpow_le_m : (N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) ≤ (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hNm) (by positivity)
  have hK_ge_4h : 4 * h ≤ K := by
    have : 32 * h ^ 3 < 2 * h * K := lt_of_le_of_lt hlog_h hK_gt
    have : 16 * h ^ 2 < K := by nlinarith
    nlinarith
  let K' := K - 2 * h
  have hK'_ge : 2 ≤ K' := by omega
  have h2K'_ge_K : K ≤ 2 * K' := by omega
  have hKK_eq : 2 * h + K' = K := by omega
  have hN_rpow_ratio : (N : ℝ) ^ ((1 : ℝ) / (K' : ℝ)) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
    have hK'_rpos : (0 : ℝ) < (K' : ℝ) := by exact_mod_cast (by omega : 0 < K')
    have hlog_le_2nat : Real.logb 2 (N : ℝ) ≤ 2 * (Nat.log 2 N : ℝ) := by
      have hlt : (N : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
      have h1 : Real.logb 2 (N : ℝ) < (Nat.log 2 N + 1 : ℕ) := by
        rw [Real.logb_lt_iff_lt_rpow (by norm_num) hN_rpos, Real.rpow_natCast]
        exact hlt
      have hlog1 : 1 ≤ Nat.log 2 N :=
        (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega : 2 ^ 1 ≤ N)
      push_cast at h1
      have : (1 : ℝ) ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast hlog1
      linarith
    have hdiff_le : ((1 : ℝ) / (K' : ℝ) - (1 : ℝ) / (K : ℝ)) * Real.logb 2 (N : ℝ) ≤ 1 := by
      have hdiff_eq : (1 : ℝ) / (K' : ℝ) - (1 : ℝ) / (K : ℝ) =
          (2 * (h : ℝ)) / ((K : ℝ) * (K' : ℝ)) := by
        have hsub : (K : ℝ) - (K' : ℝ) = 2 * (h : ℝ) := by
          have hKeq : (K : ℝ) = (K' : ℝ) + 2 * (h : ℝ) := by
            have : K = K' + 2 * h := by omega
            exact_mod_cast this
          linarith
        field_simp [hK'_rpos.ne', hK_rpos.ne']
        linarith
      rw [hdiff_eq]
      have hlog_lt_r : (Nat.log 2 N : ℝ) < 2 * (h : ℝ) * (K : ℝ) := by exact_mod_cast hK_gt
      have hKK' : (Nat.log 2 N : ℝ) ^ 2 ≤ 8 * (h : ℝ) ^ 2 * ((K : ℝ) * (K' : ℝ)) := by
        have hsq : (Nat.log 2 N : ℝ) ^ 2 ≤ (2 * (h : ℝ) * (K : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlog_lt_r.le 2
        have h2K' : (K : ℝ) ≤ 2 * (K' : ℝ) := by exact_mod_cast h2K'_ge_K
        nlinarith
      have h32 : 32 * (h : ℝ) ^ 3 ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast hlog_h
      have hnum : 2 * (h : ℝ) * Real.logb 2 (N : ℝ) ≤ (K : ℝ) * (K' : ℝ) := by
        have h1 : 2 * (h : ℝ) * Real.logb 2 (N : ℝ) ≤ 4 * (h : ℝ) * (Nat.log 2 N : ℝ) := by
          nlinarith
        have h2 : 4 * (h : ℝ) * (Nat.log 2 N : ℝ) * (8 * (h : ℝ) ^ 2) ≤
            (Nat.log 2 N : ℝ) ^ 2 := by nlinarith
        have h3 : 4 * (h : ℝ) * (Nat.log 2 N : ℝ) * (8 * (h : ℝ) ^ 2) ≤
            8 * (h : ℝ) ^ 2 * ((K : ℝ) * (K' : ℝ)) := h2.trans hKK'
        have hh_pos : (0 : ℝ) < 8 * (h : ℝ) ^ 2 := by positivity
        nlinarith
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      exact hnum
    have hfactor : (N : ℝ) ^ ((1 : ℝ) / (K' : ℝ) - (1 : ℝ) / (K : ℝ)) ≤ 2 := by
      have hN_eq : (N : ℝ) = (2 : ℝ) ^ Real.logb 2 (N : ℝ) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hN_rpos).symm
      conv_lhs => rw [hN_eq]
      rw [← Real.rpow_mul (by norm_num)]
      calc (2 : ℝ) ^ (Real.logb 2 (N : ℝ) * ((1 : ℝ) / (K' : ℝ) - (1 : ℝ) / (K : ℝ)))
          ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by rw [mul_comm]; exact hdiff_le)
        _ = 2 := Real.rpow_one 2
    calc (N : ℝ) ^ ((1 : ℝ) / (K' : ℝ))
        = (N : ℝ) ^ ((1 : ℝ) / (K' : ℝ) - (1 : ℝ) / (K : ℝ)) *
            (N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
            rw [← Real.rpow_add hN_rpos]; congr 1; ring
      _ ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by gcongr
  obtain ⟨d, _, hd_ge, hd_le, hd_rad⟩ :=
    exists_balanced_radices (k := K') (M := N) (by omega) (by omega)
  let ι := embedFinMixedRadix hd_ge
  have hV1 : 1 ≤ Fintype.card (TreeBflyVert h K' d X) := by
    have : Nonempty (TreeBflyVert h K' d X) := ⟨treeLeftRoot hh1 (ι ⟨0, by omega⟩)⟩
    exact Fintype.card_pos
  have hVfit : Fintype.card (TreeBflyVert h K' d X) * (K + 1) + ΔStar ≤ m := by
    have hcard := card_treeBflyVert (h := h) (k' := K') d X
    have h1 : Fintype.card (TreeBflyVert h K' d X) ≤ 2 * (K + 5) * X * N := by
      calc Fintype.card (TreeBflyVert h K' d X)
          ≤ (2 * 2 ^ h + (K' + 1) * X) * (∏ i : Fin K', d i) := hcard
        _ ≤ (4 * X + (K + 1) * X) * (2 * N) :=
            Nat.mul_le_mul (Nat.add_le_add (by omega) (Nat.mul_le_mul_right X (by omega))) hd_le
        _ = 2 * (K + 5) * X * N := by ring
    have h2 : 4 * (Fintype.card (TreeBflyVert h K' d X) * (K + 1)) ≤
        64 * (K + 5) * (K + 1) * X * N := by
      calc 4 * (Fintype.card (TreeBflyVert h K' d X) * (K + 1))
          ≤ 4 * (2 * (K + 5) * X * N * (K + 1)) := by gcongr
        _ = 8 * ((K + 5) * (K + 1) * X * N) := by ring
        _ ≤ 64 * ((K + 5) * (K + 1) * X * N) := Nat.mul_le_mul_right _ (by decide)
        _ = 64 * (K + 5) * (K + 1) * X * N := by ring
    omega
  refine wrap_distinguisher_reduction (by omega) hΔ1 hΔ3 hΔ_10 hΔ_c1 hΔ_c2 P hP ds hcorr
    hV1 hVfit (fun inst => treeButterflyGraph inst d ι)
    (fun i => treeLeftRoot hh1 (ι i)) (fun j => treeRightRoot hh1 (ι j)) ?_ ?_ ?_
  · intro inst
    let D : ℕ := Nat.floor (4 * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)))
    have hD : ∀ i : Fin K', d i ≤ D := fun i =>
      Nat.le_floor ((hd_rad i).trans (by linarith))
    have hmax_nat : (treeButterflyGraph (h := h) inst d ι).maxDegree ≤ max 3 (2 * D + 1) :=
      SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun u =>
        treeButterflyGraph_degree_le (by omega) inst d ι hD u
    have hD_le : (D : ℝ) ≤ 4 * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := Nat.floor_le (by positivity)
    have hmax_r : ((treeButterflyGraph (h := h) inst d ι).maxDegree : ℝ) ≤
        9 * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
      have h1 : ((treeButterflyGraph (h := h) inst d ι).maxDegree : ℝ) ≤
          max (3 : ℝ) (2 * (D : ℝ) + 1) := by
        have hc : ((treeButterflyGraph (h := h) inst d ι).maxDegree : ℝ) ≤
            ((max 3 (2 * D + 1) : ℕ) : ℝ) := by exact_mod_cast hmax_nat
        simpa [Nat.cast_max] using hc
      exact h1.trans (max_le (by linarith) (by linarith))
    linarith
  · intro inst i j hne
    rw [treeButterflyGraph_edist_eq hh1 hX_le_2h (by omega) inst d ι hne, hKK_eq]
  · intro inst i j hdisj
    have := treeButterflyGraph_edist_ge_add_two hh1 (by omega) inst d ι hdisj
    rwa [hKK_eq] at this

/-- Fixed-size `(N, m, K)` reduction for Lemma 1.7: dispatches across the three regimes of `K`. -/
private theorem fixed_window_distinguisher_reduction
    {N X m K : ℕ} {c₁ c₂ : ℝ} (hN : 4 ≤ N) (hX : 1 ≤ X) (hK2 : 2 ≤ K)
    (hc₁ : 0 < c₁) (hc₂ : max c₁ 10 + 1 ≤ c₂)
    (hNm : N ≤ m)
    (hm_rad : 512 * X ^ 6 * N ≤ m)
    (hm_fit : 64 * (K + 5) * (K + 1) * X * N ≤ m)
    (hm_star : 4 * (Nat.ceil (max c₁ 10 * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)))) ≤ m)
    (hlog_h : 32 * (max 1 (Nat.clog 2 X)) ^ 3 ≤ Nat.log 2 N)
    (P : SimpleGraph (Fin m) → Prop)
    (hP : ∀ G : SimpleGraph (Fin m), by
      classical
      exact G.Connected ∧
        c₁ * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) ≤ (G.maxDegree : ℝ) ∧
        (G.maxDegree : ℝ) ≤ c₂ * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) → P G)
    {S w T : ℕ}
    (ds : StaticCellProbeDS {G : SimpleGraph (Fin m) // P G} (Fin m × Fin m) Bool S w T)
    (hcorr : ∀ G : {G : SimpleGraph (Fin m) // P G},
      IsDistinguisher G.1 K (K + 2) (fun u v => ds.eval G (u, v))) :
    ∃ dsSI : StaticCellProbeDS (SetIntersectionInstance N X) (Fin N × Fin N) Bool S w T,
      SolvesSetIntersection dsSI := by
  have hm_ge1 : 1 ≤ m := by omega
  have hm_rpow_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast hm_ge1) (by positivity)
  let ΔStar : ℕ := Nat.ceil (max c₁ 10 * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)))
  have hΔStar_ge10 : 10 ≤ ΔStar := by
    have h1 : (10 : ℝ) ≤ max c₁ 10 * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
      have := le_max_right c₁ 10
      nlinarith
    have h2 : (10 : ℝ) ≤ (ΔStar : ℝ) := h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have hΔStar_ge1 : 1 ≤ ΔStar := by omega
  have hΔStar_ge3 : 3 ≤ ΔStar := by omega
  have hΔStar_ge_10pow : 10 * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) ≤ (ΔStar : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_right c₁ 10) (by positivity)).trans (Nat.le_ceil _)
  have hΔStar_ge_c1 : c₁ * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) ≤ (ΔStar : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_left c₁ 10) (by positivity)).trans (Nat.le_ceil _)
  have hΔStar_le_c2 : (ΔStar : ℝ) ≤ c₂ * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
    have hlt : (ΔStar : ℝ) < max c₁ 10 * (m : ℝ) ^ ((1 : ℝ) / (K : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    nlinarith
  let h := max 1 (Nat.clog 2 X)
  have hh1 : 1 ≤ h := le_max_left _ _
  have hX_le_2h : X ≤ 2 ^ h :=
    (Nat.le_pow_clog (by decide : 1 < 2) X).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have h2h_le_2X : 2 ^ h ≤ 2 * X := by
    by_cases hX1 : X = 1
    · subst hX1; simp [h]
    · have hclog_ge1 : 1 ≤ Nat.clog 2 X := by
        by_contra h0
        have h0' : Nat.clog 2 X = 0 := by omega
        have := Nat.le_pow_clog (by decide : 1 < 2) X
        rw [h0', pow_zero] at this; omega
      have hh_eq : h = Nat.clog 2 X := max_eq_right hclog_ge1
      rw [hh_eq]
      have hlt : 2 ^ (Nat.clog 2 X - 1) < X := by
        simpa [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 (by omega : 1 < X)
      have hpow : 2 ^ Nat.clog 2 X = 2 * 2 ^ (Nat.clog 2 X - 1) := by
        conv_lhs => rw [show Nat.clog 2 X = (Nat.clog 2 X - 1) + 1 by omega, pow_succ, mul_comm]
      omega
  have hm_star' : 4 * ΔStar ≤ m := hm_star
  by_cases hK_eq2 : K = 2
  · subst hK_eq2
    exact fixed_window_regimeA hN hX hNm hm_rad hm_fit hm_star' hΔStar_ge1 hΔStar_ge3
      (by simpa only [Nat.cast_ofNat] using hΔStar_ge_10pow)
      (by simpa only [Nat.cast_ofNat] using hΔStar_ge_c1)
      (by simpa only [Nat.cast_ofNat] using hΔStar_le_c2) P hP ds hcorr
  · have hK3 : 3 ≤ K := by omega
    by_cases hRegB : 2 * h * K ≤ Nat.log 2 N
    · exact fixed_window_regimeB hN hX hK3 hh1 hX_le_2h hRegB hNm hm_rad hm_fit hm_star'
        hΔStar_ge1 hΔStar_ge3 hΔStar_ge_10pow hΔStar_ge_c1 hΔStar_le_c2 P hP ds hcorr
    · exact fixed_window_regimeC hN hK3 hh1 hX_le_2h h2h_le_2X hlog_h
        (Nat.lt_of_not_ge hRegB) hNm hm_fit hm_star' hΔStar_ge1 hΔStar_ge3 hΔStar_ge_10pow
        hΔStar_ge_c1 hΔStar_le_c2 P hP ds hcorr

/-! ### Lemma 1.7 (`lem:CLB general distinguisher`) and Theorem 1.5 (`thm:main lower bound`) -/

/-- **Lemma 1.7** (`lem:CLB general distinguisher`, `main.tex:304-306, 633-707`):
Let `2 ≤ k(n) ≤ log₂ n` for all sufficiently large `n`. Assuming Hypothesis 1.2
(`SetIntersectionHypothesis`), any constant-query-time, `O(log n)`-word-size `(k, k + 2)`-
distinguisher oracle for connected `n`-vertex graphs with maximum degree
`c₁ * n^{1/k} ≤ Δ_G ≤ c₂ * n^{1/k}` (for constants `0 < c₁`, `max c₁ 10 + 1 ≤ c₂`) must use
`\tilde{\Omega}(n^2)` space. -/
theorem lem_clb_general_distinguisher
    (hSIH : SetIntersectionHypothesis)
    (k : ℕ → ℕ)
    (hk : ∃ n₀, ∀ n ≥ n₀, 2 ≤ k n ∧ (k n : ℝ) ≤ Real.logb 2 n)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : max c₁ 10 + 1 ≤ c₂)
    (oracle : DistinguisherOracleFamily
      (fun n G => by
        classical
        exact G.Connected ∧
          c₁ * (n : ℝ) ^ ((1 : ℝ) / k n) ≤ (G.maxDegree : ℝ) ∧
          (G.maxDegree : ℝ) ≤ c₂ * (n : ℝ) ^ ((1 : ℝ) / k n))
      k (fun n => k n + 2)) :
    IsPolylogOmegaSq oracle.space := by
  classical
  obtain ⟨c, hc1, hSIHc⟩ := setIntersectionHypothesis_iff.mp hSIH
  obtain ⟨n₀, hn₀⟩ := hk
  let E : ℕ := 6 * c + 3
  let C_L : ℕ := 1024
  -- Thresholds guaranteeing all side inequalities of `fixed_window_distinguisher_reduction`.
  obtain ⟨N₁, _, hN₁⟩ := exists_polylog_le_self (4 * C_L) E
  obtain ⟨M_h, hM_h⟩ := exists_poly_le_two_pow (32 * (2 * c + 2) ^ 3) 3
  let C_star : ℕ := 4 * (Nat.ceil (max c₁ 10) + 1)
  let N_cut : ℕ := max n₀ (max N₁ (max 16 (max (2 ^ (2 ^ M_h)) (C_star ^ 2 + 1))))
  refine polylog_omega_sq_of_window_reduction (c := c) (C_L := C_L) (E := E) (N_cut := N_cut)
    (by decide) (by omega) ((setIntersectionHypothesisAt_iff c).mpr hSIHc) oracle.space
    oracle.wordBits oracle.queryTime oracle.wordBits_bound fun N hN m hm_lo hm_hi => ?_
  have hN4 : 4 ≤ N := by
    have : 16 ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_max_right _ _))) hN
    omega
  have hN_le_m : N ≤ m := by
    have h1 : 1 ≤ C_L * (Nat.log 2 N + 2) ^ E := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
    exact (Nat.le_mul_of_pos_left N h1).trans hm_lo
  have hm_ge_n0 : n₀ ≤ m := (le_trans (le_max_left _ _) hN).trans hN_le_m
  obtain ⟨hK2, hKlog⟩ := hn₀ m hm_ge_n0
  let X := setIntersectionUniverse c N
  have hX1 : 1 ≤ X := by
    dsimp only [X]; rw [setIntersectionUniverse_eq]; exact le_max_left 1 _
  have hX_le : X ≤ (Nat.log 2 N + 2) ^ c := setIntersectionUniverse_le_log_pow hc1 (by omega)
  have hm_rad : 512 * X ^ 6 * N ≤ m := by
    have hX6 : X ^ 6 ≤ (Nat.log 2 N + 2) ^ (6 * c) := by
      calc X ^ 6 ≤ ((Nat.log 2 N + 2) ^ c) ^ 6 := Nat.pow_le_pow_left hX_le 6
        _ = (Nat.log 2 N + 2) ^ (6 * c) := by rw [← pow_mul, mul_comm]
    have hpow : (Nat.log 2 N + 2) ^ (6 * c) ≤ (Nat.log 2 N + 2) ^ E :=
      Nat.pow_le_pow_right (by omega) (by omega)
    calc 512 * X ^ 6 * N ≤ C_L * (Nat.log 2 N + 2) ^ E * N := by
          have h512 : 512 * X ^ 6 ≤ C_L * (Nat.log 2 N + 2) ^ E := by
            dsimp only [C_L]
            exact (Nat.mul_le_mul_right _ (by decide : 512 ≤ 1024)).trans
              (Nat.mul_le_mul_left 1024 (hX6.trans hpow))
          exact Nat.mul_le_mul_right N h512
      _ ≤ m := hm_lo
  have hm_le_N2 : m ≤ N * N := by
    have hN1_le : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have h := hN₁ N hN1_le
    calc m ≤ 4 * (C_L * (Nat.log 2 N + 2) ^ E * N) := hm_hi
      _ = (4 * C_L * (Nat.log 2 N + 2) ^ E) * N := by ring
      _ ≤ N * N := Nat.mul_le_mul_right N h
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hK_le_2log : k m ≤ 2 * (Nat.log 2 N + 1) := by
    have hlogm : Real.logb 2 (m : ℝ) ≤ ((2 * (Nat.log 2 N + 1) : ℕ) : ℝ) := by
      have hlt : (m : ℝ) < (2 : ℝ) ^ (2 * (Nat.log 2 N + 1)) := by
        have h1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide) N
        have h2 : m < 2 ^ (2 * (Nat.log 2 N + 1)) := by
          calc m ≤ N * N := hm_le_N2
            _ < 2 ^ (Nat.log 2 N + 1) * 2 ^ (Nat.log 2 N + 1) := Nat.mul_lt_mul'' h1 h1
            _ = 2 ^ (2 * (Nat.log 2 N + 1)) := by rw [← pow_add]; congr 1; omega
        exact_mod_cast h2
      have hlt' : Real.logb 2 (m : ℝ) < ((2 * (Nat.log 2 N + 1) : ℕ) : ℝ) :=
        (Real.logb_lt_iff_lt_rpow (b := 2) (x := (m : ℝ)) (by norm_num) hm_rpos).mpr
          (by rw [Real.rpow_natCast]; exact hlt)
      exact hlt'.le
    exact_mod_cast hKlog.trans hlogm
  have hm_fit : 64 * (k m + 5) * (k m + 1) * X * N ≤ m := by
    have h1 : k m + 5 ≤ 4 * (Nat.log 2 N + 2) := by omega
    have h2 : k m + 1 ≤ 2 * (Nat.log 2 N + 2) := by omega
    have h3 : (Nat.log 2 N + 2) ^ (c + 2) ≤ (Nat.log 2 N + 2) ^ E :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 64 * (k m + 5) * (k m + 1) * X ≤ C_L * (Nat.log 2 N + 2) ^ E := by
      calc 64 * (k m + 5) * (k m + 1) * X
          ≤ 64 * (4 * (Nat.log 2 N + 2)) * (2 * (Nat.log 2 N + 2)) * (Nat.log 2 N + 2) ^ c := by
              gcongr
        _ = 512 * (Nat.log 2 N + 2) ^ (c + 2) := by rw [pow_add, pow_two]; ring
        _ ≤ C_L * (Nat.log 2 N + 2) ^ E := by
              dsimp only [C_L]
              exact (Nat.mul_le_mul_right _ (by decide : 512 ≤ 1024)).trans
                (Nat.mul_le_mul_left 1024 h3)
    exact (Nat.mul_le_mul_right N h4).trans hm_lo
  have hm_star : 4 * (Nat.ceil (max c₁ 10 * (m : ℝ) ^ ((1 : ℝ) / (k m : ℝ)))) ≤ m := by
    have hm_ge_star : C_star ^ 2 + 1 ≤ m :=
      (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))) hN).trans hN_le_m
    have hpow_le : (m : ℝ) ^ ((1 : ℝ) / (k m : ℝ)) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := by
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) ?_
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hK2)
    have hceil_le : (Nat.ceil (max c₁ 10 * (m : ℝ) ^ ((1 : ℝ) / (k m : ℝ))) : ℝ) ≤
        ((Nat.ceil (max c₁ 10) + 1 : ℕ) : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (Nat.ceil (max c₁ 10 * (m : ℝ) ^ ((1 : ℝ) / (k m : ℝ))) : ℝ) <
          max c₁ 10 * (m : ℝ) ^ ((1 : ℝ) / (k m : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : max c₁ 10 ≤ (Nat.ceil (max c₁ 10) : ℝ) := Nat.le_ceil _
      have h3 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ m)) (by norm_num)
      have hmul : max c₁ 10 * (m : ℝ) ^ ((1 : ℝ) / (k m : ℝ)) ≤
          (Nat.ceil (max c₁ 10) : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 2) :=
        mul_le_mul h2 hpow_le (by positivity) (by positivity)
      push_cast
      linarith
    have h4 : (4 * (Nat.ceil (max c₁ 10 * (m : ℝ) ^ ((1 : ℝ) / (k m : ℝ)))) : ℝ) ≤ (m : ℝ) := by
      have hC_le : (C_star : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := by
        have hsq : (C_star : ℝ) ^ (2 : ℝ) ≤ (m : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact_mod_cast (by omega : C_star ^ 2 ≤ m)
        calc (C_star : ℝ) = ((C_star : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hsq (by positivity)
      have hmul : (m : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ ((1 : ℝ) / 2) = (m : ℝ) := by
        rw [← Real.rpow_add hm_rpos]; norm_num
      have hCs_eq : (C_star : ℝ) = 4 * ((Nat.ceil (max c₁ 10) + 1 : ℕ) : ℝ) := by
        dsimp only [C_star]; push_cast; ring
      nlinarith
    exact_mod_cast h4
  have hlog_h : 32 * (max 1 (Nat.clog 2 X)) ^ 3 ≤ Nat.log 2 N := by
    have hN_ge_2M : 2 ^ (2 ^ M_h) ≤ N :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))) hN
    have hlogN_ge : 2 ^ M_h ≤ Nat.log 2 N :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hN_ge_2M
    let L1 := Nat.log 2 N
    have hL1_pos : 0 < L1 := lt_of_lt_of_le (Nat.two_pow_pos M_h) hlogN_ge
    have hlog2L1 : M_h ≤ Nat.log 2 L1 :=
      (Nat.le_log_iff_pow_le (by decide) hL1_pos.ne').mpr hlogN_ge
    have hclog_X : max 1 (Nat.clog 2 X) ≤ (2 * c + 2) * (Nat.log 2 L1 + 1) := by
      have h1 : Nat.clog 2 X ≤ c * (Nat.log 2 L1 + 2) := by
        refine (Nat.clog_le_iff_le_pow (by decide)).mpr ?_
        have hL1_lt : L1 + 2 ≤ 2 ^ (Nat.log 2 L1 + 2) := by
          have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) L1
          rw [pow_succ]; omega
        calc X ≤ (L1 + 2) ^ c := hX_le
          _ ≤ (2 ^ (Nat.log 2 L1 + 2)) ^ c := Nat.pow_le_pow_left hL1_lt c
          _ = 2 ^ ((Nat.log 2 L1 + 2) * c) := (pow_mul _ _ _).symm
          _ = 2 ^ (c * (Nat.log 2 L1 + 2)) := by rw [mul_comm]
      have h2 : c * (Nat.log 2 L1 + 2) ≤ (2 * c + 2) * (Nat.log 2 L1 + 1) := by nlinarith
      exact max_le (by nlinarith) (h1.trans h2)
    calc 32 * (max 1 (Nat.clog 2 X)) ^ 3
        ≤ 32 * ((2 * c + 2) * (Nat.log 2 L1 + 1)) ^ 3 :=
            Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hclog_X 3)
      _ = 32 * (2 * c + 2) ^ 3 * (Nat.log 2 L1 + 1) ^ 3 := by rw [mul_pow]; ring
      _ ≤ 2 ^ Nat.log 2 L1 := hM_h (Nat.log 2 L1) hlog2L1
      _ ≤ L1 := Nat.pow_log_le_self 2 (by omega)
  exact fixed_window_distinguisher_reduction hN4 hX1 hK2 hc₁ hc₂ hN_le_m hm_rad hm_fit
    hm_star hlog_h _ (fun G hG => hG) (oracle.ds m) (oracle.correct m)

/-- **Theorem 1.5** (`thm:main lower bound`, `main.tex:240-242, 631`):
Let `2 ≤ k(n) ≤ log₂ n` for all sufficiently large `n`. Assuming Hypothesis 1.2
(`SetIntersectionHypothesis`), every constant-query-time, `O(log n)`-word-size `(2, 1 - k)`-
stretch ADO for connected `n`-vertex graphs with maximum degree
`c₁ * n^{1/k} ≤ Δ_G ≤ c₂ * n^{1/k}` (for constants `0 < c₁`, `max c₁ 10 + 1 ≤ c₂`) must use
`\tilde{\Omega}(n^2)` space. -/
theorem thm_main_lower_bound
    (hSIH : SetIntersectionHypothesis)
    (k : ℕ → ℕ)
    (hk : ∃ n₀, ∀ n ≥ n₀, 2 ≤ k n ∧ (k n : ℝ) ≤ Real.logb 2 n)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : max c₁ 10 + 1 ≤ c₂)
    (ado : ApproxDistanceOracleFamily
      (fun n G => by
        classical
        exact G.Connected ∧
          c₁ * (n : ℝ) ^ ((1 : ℝ) / k n) ≤ (G.maxDegree : ℝ) ∧
          (G.maxDegree : ℝ) ≤ c₂ * (n : ℝ) ^ ((1 : ℝ) / k n))
      (fun _ => 2) (fun n => 1 - (k n : ℝ))) :
    IsPolylogOmegaSq ado.space := by
  rw [← ado.toDistinguisher_space]
  exact lem_clb_general_distinguisher hSIH k hk hc₁ hc₂ ado.toDistinguisher

/-! ### Theorem 1.6 (`thm:mult lower bound`) -/

/-- Fixed-size reduction helper for Theorem 1.6: wraps `treeEdgeSplitGraph` via `padToTargetGraph`
and thresholds a `(2 - ε, c)`-stretch ADO at `D_no = 2 * h + 4 * t + k - 4`. -/
private theorem mult_window_reduction
    {N X m h k t ΔStar d₁ d₂ S w T : ℕ} {ε c c₁ c₂ : ℝ}
    (hN1 : 1 ≤ N) (hh1 : 1 ≤ h) (hX_le_2h : X ≤ 2 ^ h) (hk2 : 2 ≤ k) (hN_le_2k : N ≤ 2 ^ k)
    (ht2 : 2 ≤ t) (hε : 0 < ε) (ht_ge_c : c ≤ (t : ℝ))
    (ht_ge_real : (2 * (h : ℝ) + (k : ℝ) + c) / (2 * ε) ≤ (t : ℝ))
    (hΔ6 : 6 ≤ ΔStar)
    (hΔ_c1 : c₁ * (Real.logb 2 (m : ℝ) + 1) ^ d₁ ≤ (ΔStar : ℝ))
    (hΔ_c2 : (ΔStar : ℝ) ≤ c₂ * (Real.logb 2 (m : ℝ) + 1) ^ d₂)
    (hVfit : Fintype.card (TreeSplitVert h k t X) * (2 * h + 2 * t + k + 1) + ΔStar ≤ m)
    (ds : StaticCellProbeDS
      {G : SimpleGraph (Fin m) // by
        classical
        exact G.Connected ∧
          c₁ * (Real.logb 2 (m : ℝ) + 1) ^ d₁ ≤ (G.maxDegree : ℝ) ∧
          (G.maxDegree : ℝ) ≤ c₂ * (Real.logb 2 (m : ℝ) + 1) ^ d₂}
      (Fin m × Fin m) (Option ℕ) S w T)
    (hcorr : ∀ G, HasStretch G.1 (2 - ε) c (fun u v => ds.eval G (u, v))) :
    ∃ dsSI : StaticCellProbeDS (SetIntersectionInstance N X) (Fin N × Fin N) Bool S w T,
      SolvesSetIntersection dsSI := by
  classical
  let ι := embedFinLabel2 hN_le_2k
  let Lpad := 2 * h + 2 * t + k
  have hLpad_ge1 : 1 ≤ Lpad := by omega
  have hΔ1 : 1 ≤ ΔStar := by omega
  have hΔ3 : 3 ≤ ΔStar := by omega
  have hV1 : 1 ≤ Fintype.card (TreeSplitVert h k t X) := by
    have : Nonempty (TreeSplitVert h k t X) := ⟨treeSplitLeftRoot hh1 (ι ⟨0, by omega⟩)⟩
    exact Fintype.card_pos
  let D_yes : ℕ := 2 * h + 2 * t + k - 4
  let D_no : ℕ := 2 * h + 4 * t + k - 4
  let encI : SetIntersectionInstance N X →
      {G : SimpleGraph (Fin m) //
        G.Connected ∧
          c₁ * (Real.logb 2 m + 1) ^ d₁ ≤ (G.maxDegree : ℝ) ∧
          (G.maxDegree : ℝ) ≤ c₂ * (Real.logb 2 m + 1) ^ d₂} := fun inst =>
    ⟨padToTargetGraph (L := Lpad) (ΔStar := ΔStar) hΔ1 hVfit
        (treeEdgeSplitGraph (h := h) hk2 ht2 inst ι),
      ⟨padToTargetGraph_connected hV1 hLpad_ge1 hΔ1 hVfit _,
       by
         have hlo := padToTargetGraph_le_maxDegree hV1 hLpad_ge1 hΔ1 hVfit
           (treeEdgeSplitGraph (h := h) hk2 ht2 inst ι)
         exact hΔ_c1.trans (by exact_mod_cast hlo),
       by
         have hHmax : (treeEdgeSplitGraph (h := h) hk2 ht2 inst ι).maxDegree ≤ 5 :=
           SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun u =>
             treeEdgeSplitGraph_degree_le hk2 ht2 inst ι u
         have hmax : (padToTargetGraph (L := Lpad) hΔ1 hVfit
             (treeEdgeSplitGraph (h := h) hk2 ht2 inst ι)).maxDegree ≤ ΔStar :=
           (padToTargetGraph_maxDegree_le hV1 hLpad_ge1 hΔ1 hVfit _).trans
             (max_le (by omega) (max_le hΔ3 le_rfl))
         exact (by exact_mod_cast hmax : (_ : ℝ) ≤ (ΔStar : ℝ)).trans hΔ_c2⟩⟩
  let encQ : Fin N × Fin N → Fin m × Fin m := fun q =>
    (padToTargetVertex (L := Lpad) hΔ1 hVfit (treeSplitLeftRoot hh1 (ι q.1)),
     padToTargetVertex (L := Lpad) hΔ1 hVfit (treeSplitRightRoot hh1 (ι q.2)))
  let dec : Option ℕ → Bool := fun o =>
    match o with
    | some d => decide (d < D_no)
    | none => false
  refine ⟨ds.reduce encI encQ dec, (solvesSetIntersection_iff _).mpr fun inst i j => ?_⟩
  rw [StaticCellProbeDS.eval_reduce]
  have hGconn : (encI inst).1.Connected := (encI inst).2.1
  have hReach : (encI inst).1.Reachable (encQ (i, j)).1 (encQ (i, j)).2 := hGconn _ _
  obtain ⟨dAns, hdAns, hLo, hUp⟩ :=
    (hasStretch_iff.mp (hcorr (encI inst)) (encQ (i, j)).1 (encQ (i, j)).2).2 hReach
  rw [hdAns]
  dsimp only [dec]
  by_cases hne : (inst i ∩ inst j).Nonempty
  · rcases hne with ⟨x, hx⟩
    have hne' : (inst i ∩ inst j).Nonempty := ⟨x, hx⟩
    obtain ⟨hxi, hxj⟩ := Finset.mem_inter.mp hx
    have hed_le : (encI inst).1.edist (encQ (i, j)).1 (encQ (i, j)).2 ≤ (D_yes : ℕ∞) := by
      calc (encI inst).1.edist (encQ (i, j)).1 (encQ (i, j)).2
          ≤ (treeEdgeSplitGraph (h := h) hk2 ht2 inst ι).edist
              (treeSplitLeftRoot hh1 (ι i)) (treeSplitRightRoot hh1 (ι j)) :=
              padToTargetGraph_edist_le hΔ1 hVfit _ _ _
        _ = (D_yes : ℕ∞) := treeEdgeSplitGraph_edist_eq hh1 hX_le_2h hk2 ht2 inst ι hxi hxj
    have hdist_le : (encI inst).1.dist (encQ (i, j)).1 (encQ (i, j)).2 ≤ D_yes := by
      have : ((encI inst).1.dist (encQ (i, j)).1 (encQ (i, j)).2 : ℕ∞) ≤ (D_yes : ℕ∞) := by
        rwa [hReach.coe_dist_eq_edist]
      exact_mod_cast this
    have hdAns_lt : (dAns : ℝ) < (D_no : ℝ) := by
      have hD_r : ((encI inst).1.dist (encQ (i, j)).1 (encQ (i, j)).2 : ℝ) ≤ (D_yes : ℝ) := by
        exact_mod_cast hdist_le
      have hDyes_r : (D_yes : ℝ) = 2 * (h : ℝ) + 2 * (t : ℝ) + (k : ℝ) - 4 := by
        dsimp only [D_yes]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hDno_r : (D_no : ℝ) = 2 * (h : ℝ) + 4 * (t : ℝ) + (k : ℝ) - 4 := by
        dsimp only [D_no]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      have h2et : 2 * (h : ℝ) + (k : ℝ) + c ≤ 2 * ε * (t : ℝ) := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp ht_ge_real
        linarith
      have hlt1 : ((encI inst).1.dist (encQ (i, j)).1 (encQ (i, j)).2 : ℝ) < (D_no : ℝ) := by
        have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
        linarith
      have hlt2 : (2 - ε) * ((encI inst).1.dist (encQ (i, j)).1 (encQ (i, j)).2 : ℝ) + c <
          (D_no : ℝ) := by
        by_cases h2e : 0 ≤ 2 - ε
        · have hstep : (2 - ε) * ((encI inst).1.dist (encQ (i, j)).1 (encQ (i, j)).2 : ℝ) + c ≤
              (2 - ε) * (D_yes : ℝ) + c := by nlinarith
          have hhk4 : (0 : ℝ) ≤ 2 * (h : ℝ) + (k : ℝ) - 4 := by
            have hh1r : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
            have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
            linarith
          have hstrict : (2 - ε) * (D_yes : ℝ) + c < (D_no : ℝ) := by
            rw [hDyes_r, hDno_r]
            nlinarith
          exact hstep.trans_lt hstrict
        · have hneg : (2 - ε) * ((encI inst).1.dist (encQ (i, j)).1 (encQ (i, j)).2 : ℝ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
          have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
          have hh1r : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
          have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          rw [hDno_r]
          linarith
      exact hUp.trans_lt (max_lt hlt1 hlt2)
    have hdAns_nat : dAns < D_no := by exact_mod_cast hdAns_lt
    simp [hne', hdAns_nat]
  · have hed_ge : (D_no : ℕ∞) ≤ (encI inst).1.edist (encQ (i, j)).1 (encQ (i, j)).2 :=
      padToTargetGraph_edist_ge hLpad_ge1 hΔ1 hVfit _ (by dsimp only [D_no, Lpad]; omega)
        (treeEdgeSplitGraph_edist_ge hh1 hk2 ht2 inst ι hne)
    have hdist_ge : D_no ≤ (encI inst).1.dist (encQ (i, j)).1 (encQ (i, j)).2 := by
      have : (D_no : ℕ∞) ≤ ((encI inst).1.dist (encQ (i, j)).1 (encQ (i, j)).2 : ℕ∞) := by
        rwa [hReach.coe_dist_eq_edist]
      exact_mod_cast this
    have hdAns_ge : D_no ≤ dAns := by
      have : (D_no : ℝ) ≤ (dAns : ℝ) := (by exact_mod_cast hdist_ge : (D_no : ℝ) ≤ _).trans hLo
      exact_mod_cast this
    have hnot : ¬ dAns < D_no := by omega
    simp [hne, hnot]

/-- **Theorem 1.6** (`thm:mult lower bound`, `main.tex:249-251, 713-723`):
Let `ε, c > 0` be constants. Assuming Hypothesis 1.2 (`SetIntersectionHypothesis`), every
constant-query-time, `O(log n)`-word-size `(2 - ε, c)`-stretch ADO for connected `n`-vertex graphs
with maximum degree `\tilde{Θ}(1)` — specifically, for any exponents `d₁ ≤ d₂` and constants
`0 < c₁`, `max c₁ 6 + 1 ≤ c₂` (including constant-degree graphs `d₁ = d₂ = 0`), graphs satisfying
`c₁ * (log₂ n + 1)^d₁ ≤ Δ_G ≤ c₂ * (log₂ n + 1)^d₂` — must use `\tilde{\Omega}(n^2)` space. -/
theorem thm_mult_lower_bound
    (hSIH : SetIntersectionHypothesis)
    {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : max c₁ 6 + 1 ≤ c₂)
    (ado : ApproxDistanceOracleFamily
      (fun n G => by
        classical
        exact G.Connected ∧
          c₁ * (Real.logb 2 n + 1) ^ d₁ ≤ (G.maxDegree : ℝ) ∧
          (G.maxDegree : ℝ) ≤ c₂ * (Real.logb 2 n + 1) ^ d₂)
      (fun _ => 2 - ε) (fun _ => c)) :
    IsPolylogOmegaSq ado.space := by
  classical
  obtain ⟨cSIH, hcSIH, hSIHc⟩ := setIntersectionHypothesis_iff.mp hSIH
  -- Choose `E = cSIH + d₁ + 4`, `C_L = 1`, and a sufficiently large threshold `N_cut`.
  let E : ℕ := cSIH + d₁ + 4
  let C_eps : ℕ := Nat.ceil (1 / (2 * ε)) + 1
  let C_c : ℕ := Nat.ceil c + 1
  let C_star : ℕ := (Nat.ceil (max c₁ 6) + 1) * 4 ^ d₁
  let C_big : ℕ := 256 * (C_eps * (2 * cSIH + 3 + C_c) + C_c + 4) ^ 2 + 2 * C_star
  obtain ⟨Nsq, _, hNsq⟩ := exists_polylog_le_self 4 E
  let N_cut : ℕ := max Nsq (max 4 (2 ^ C_big))
  refine polylog_omega_sq_of_window_reduction (c := cSIH) (C_L := 1) (E := E) (N_cut := N_cut)
    le_rfl (by omega) ((setIntersectionHypothesisAt_iff cSIH).mpr hSIHc) ado.space ado.wordBits
    ado.queryTime ado.wordBits_bound fun N hN m hm_lo hm_hi => ?_
  have hN4 : 4 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_le_m : N ≤ m := by
    have h1 : 1 ≤ 1 * (Nat.log 2 N + 2) ^ E := Nat.mul_pos Nat.one_pos (Nat.pow_pos (by omega))
    exact (Nat.le_mul_of_pos_left N h1).trans hm_lo
  have hlog_ge_Cbig : C_big ≤ Nat.log 2 N :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
  have hm_le_N2 : m ≤ N * N := by
    have h1 := hNsq N (le_trans (le_max_left _ _) hN)
    calc m ≤ 4 * (1 * (Nat.log 2 N + 2) ^ E * N) := hm_hi
      _ = (4 * (Nat.log 2 N + 2) ^ E) * N := by ring
      _ ≤ N * N := Nat.mul_le_mul_right N h1
  let X := setIntersectionUniverse cSIH N
  have hX1 : 1 ≤ X := by
    dsimp only [X]; rw [setIntersectionUniverse_eq]; exact le_max_left 1 _
  have hX_le : X ≤ (Nat.log 2 N + 2) ^ cSIH := setIntersectionUniverse_le_log_pow hcSIH (by omega)
  let h := max 1 (Nat.clog 2 X)
  have hh1 : 1 ≤ h := le_max_left _ _
  have hX_le_2h : X ≤ 2 ^ h :=
    (Nat.le_pow_clog (by decide) X).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have h2h_le_2X : 2 ^ h ≤ 2 * X := by
    by_cases hX1eq : X = 1
    · dsimp only [h]; rw [hX1eq]; simp
    · have hclog1 : 1 ≤ Nat.clog 2 X := by
        by_contra h0
        have h0' : Nat.clog 2 X = 0 := by omega
        have := Nat.le_pow_clog (by decide : 1 < 2) X
        rw [h0', pow_zero] at this; omega
      have hheq : h = Nat.clog 2 X := max_eq_right hclog1
      rw [hheq]
      have hlt : 2 ^ (Nat.clog 2 X - 1) < X := by
        simpa [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 (by omega : 1 < X)
      have hpow : 2 ^ Nat.clog 2 X = 2 * 2 ^ (Nat.clog 2 X - 1) := by
        conv_lhs => rw [show Nat.clog 2 X = (Nat.clog 2 X - 1) + 1 by omega, pow_succ, mul_comm]
      omega
  have hh_le_log : h ≤ cSIH * (Nat.log 2 N + 2) := by
    have h1 : Nat.clog 2 X ≤ cSIH * (Nat.log 2 N + 2) := by
      refine (Nat.clog_le_iff_le_pow (by decide)).mpr ?_
      have hL : Nat.log 2 N + 2 ≤ 2 ^ (Nat.log 2 N + 2) :=
        Nat.le_of_lt (Nat.lt_two_pow_self)
      calc X ≤ (Nat.log 2 N + 2) ^ cSIH := hX_le
        _ ≤ (2 ^ (Nat.log 2 N + 2)) ^ cSIH := Nat.pow_le_pow_left hL cSIH
        _ = 2 ^ ((Nat.log 2 N + 2) * cSIH) := (pow_mul _ _ _).symm
        _ = 2 ^ (cSIH * (Nat.log 2 N + 2)) := by rw [mul_comm]
    exact max_le (by nlinarith) h1
  let k := max 2 (Nat.clog 2 N)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hN_le_2k : N ≤ 2 ^ k :=
    (Nat.le_pow_clog (by decide) N).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have h2k_le_4N : 2 ^ k ≤ 4 * N := by
    have hclog_ge2 : 2 ≤ Nat.clog 2 N := by
      by_contra hlt
      have hle1 : Nat.clog 2 N ≤ 1 := by omega
      have := (Nat.le_pow_clog (by decide : 1 < 2) N).trans
        (Nat.pow_le_pow_right (by decide) hle1)
      omega
    have hkeq : k = Nat.clog 2 N := max_eq_right hclog_ge2
    rw [hkeq]
    have hlt : 2 ^ (Nat.clog 2 N - 1) < N := by
      simpa [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 (by omega : 1 < N)
    have hpow : 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N - 1) := by
      conv_lhs => rw [show Nat.clog 2 N = (Nat.clog 2 N - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  have hk_le_log : k ≤ Nat.log 2 N + 2 := by
    have h1 : Nat.clog 2 N ≤ Nat.log 2 N + 1 :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_pow_succ_log_self (by decide) N).le
    omega
  let t : ℕ := max 2 (max (Nat.ceil c) (Nat.ceil ((2 * (h : ℝ) + (k : ℝ) + c) / (2 * ε))))
  have ht2 : 2 ≤ t := le_max_left _ _
  have ht_ge_c : c ≤ (t : ℝ) := by
    have hle : Nat.ceil c ≤ t := le_trans (le_max_left _ _) (le_max_right 2 _)
    exact (Nat.le_ceil c).trans (by exact_mod_cast hle)
  have ht_ge_real : (2 * (h : ℝ) + (k : ℝ) + c) / (2 * ε) ≤ (t : ℝ) := by
    have hle : Nat.ceil ((2 * (h : ℝ) + (k : ℝ) + c) / (2 * ε)) ≤ t :=
      le_trans (le_max_right _ _) (le_max_right 2 _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have ht_le_lin : t ≤ (C_eps * (2 * cSIH + 3 + C_c) + C_c + 2) * (Nat.log 2 N + 2) := by
    have hceil_le : Nat.ceil ((2 * (h : ℝ) + (k : ℝ) + c) / (2 * ε)) ≤
        C_eps * (2 * h + k + C_c) := by
      refine Nat.ceil_le.mpr ?_
      have h1 : 1 / (2 * ε) ≤ (C_eps : ℝ) :=
        (Nat.le_ceil _).trans (by dsimp only [C_eps]; push_cast; linarith)
      have h2 : c ≤ (C_c : ℝ) :=
        (Nat.le_ceil _).trans (by dsimp only [C_c]; push_cast; linarith)
      have h3 : (2 * (h : ℝ) + (k : ℝ) + c) / (2 * ε) =
          (1 / (2 * ε)) * (2 * (h : ℝ) + (k : ℝ) + c) := by ring
      rw [h3]
      push_cast
      nlinarith
    have hlin : 2 * h + k + C_c ≤ (2 * cSIH + 3 + C_c) * (Nat.log 2 N + 2) := by
      have hCc : C_c ≤ C_c * (Nat.log 2 N + 2) := Nat.le_mul_of_pos_right C_c (by omega)
      calc 2 * h + k + C_c
          ≤ 2 * (cSIH * (Nat.log 2 N + 2)) + (Nat.log 2 N + 2) + C_c * (Nat.log 2 N + 2) := by
            omega
        _ = (2 * cSIH + 1 + C_c) * (Nat.log 2 N + 2) := by ring
        _ ≤ (2 * cSIH + 3 + C_c) * (Nat.log 2 N + 2) := Nat.mul_le_mul_right _ (by omega)
    have h1 : C_eps * (2 * h + k + C_c) ≤ C_eps * (2 * cSIH + 3 + C_c) * (Nat.log 2 N + 2) := by
      calc C_eps * (2 * h + k + C_c)
          ≤ C_eps * ((2 * cSIH + 3 + C_c) * (Nat.log 2 N + 2)) := Nat.mul_le_mul_left _ hlin
        _ = C_eps * (2 * cSIH + 3 + C_c) * (Nat.log 2 N + 2) := by ring
    have hc_le : Nat.ceil c ≤ C_c * (Nat.log 2 N + 2) := by
      have : Nat.ceil c ≤ C_c := by dsimp only [C_c]; omega
      exact this.trans (Nat.le_mul_of_pos_right C_c (by omega))
    have hlog2 : 1 ≤ Nat.log 2 N + 2 := by omega
    have h2_le : 2 ≤ (C_eps * (2 * cSIH + 3 + C_c) + C_c + 2) * (Nat.log 2 N + 2) :=
      (by omega : 2 ≤ C_eps * (2 * cSIH + 3 + C_c) + C_c + 2).trans
        (Nat.le_mul_of_pos_right _ hlog2)
    have hc_le' : Nat.ceil c ≤ (C_eps * (2 * cSIH + 3 + C_c) + C_c + 2) * (Nat.log 2 N + 2) :=
      hc_le.trans (Nat.mul_le_mul_right _ (by omega))
    have hceil_le' : Nat.ceil ((2 * (h : ℝ) + (k : ℝ) + c) / (2 * ε)) ≤
        (C_eps * (2 * cSIH + 3 + C_c) + C_c + 2) * (Nat.log 2 N + 2) :=
      (hceil_le.trans h1).trans (Nat.mul_le_mul_right _ (by omega))
    exact max_le h2_le (max_le hc_le' hceil_le')
  -- Star degree target `ΔStar = ⌈max c₁ 6 * (log₂ m + 1)^d₁⌉`
  have hm_ge1 : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogm_nn : 0 ≤ Real.logb 2 (m : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hm_ge1)
  have hlogm1_ge1 : 1 ≤ Real.logb 2 (m : ℝ) + 1 := by linarith
  have hlogm_pow_ge1 : 1 ≤ (Real.logb 2 (m : ℝ) + 1) ^ d₁ := one_le_pow₀ hlogm1_ge1
  let ΔStar : ℕ := Nat.ceil (max c₁ 6 * (Real.logb 2 (m : ℝ) + 1) ^ d₁)
  have hΔStar_ge6 : 6 ≤ ΔStar := by
    have h1 : (6 : ℝ) ≤ max c₁ 6 * (Real.logb 2 (m : ℝ) + 1) ^ d₁ := by
      have := le_max_right c₁ 6; nlinarith
    have h6r : (6 : ℝ) ≤ (ΔStar : ℝ) := h1.trans (Nat.le_ceil _)
    exact_mod_cast h6r
  have hΔStar_ge_c1 : c₁ * (Real.logb 2 (m : ℝ) + 1) ^ d₁ ≤ (ΔStar : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_left c₁ 6) (by positivity)).trans (Nat.le_ceil _)
  have hΔStar_le_c2 : (ΔStar : ℝ) ≤ c₂ * (Real.logb 2 (m : ℝ) + 1) ^ d₂ := by
    have hlt : (ΔStar : ℝ) < max c₁ 6 * (Real.logb 2 (m : ℝ) + 1) ^ d₁ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hpow_mono : (Real.logb 2 (m : ℝ) + 1) ^ d₁ ≤ (Real.logb 2 (m : ℝ) + 1) ^ d₂ :=
      pow_le_pow_right₀ hlogm1_ge1 hd
    have h1 : (ΔStar : ℝ) ≤ c₂ * (Real.logb 2 (m : ℝ) + 1) ^ d₁ := by nlinarith
    have hc2_nn : 0 ≤ c₂ := by have := le_max_right c₁ 6; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hpow_mono hc2_nn)
  have hΔStar_le_m2 : ΔStar ≤ C_star * (Nat.log 2 N + 2) ^ d₁ := by
    have hlogm_le : Real.logb 2 (m : ℝ) + 1 ≤ 4 * (Nat.log 2 N + 2 : ℕ) := by
      have h1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide) N
      have h2 : (m : ℝ) < (2 : ℝ) ^ (2 * (Nat.log 2 N + 1)) := by
        have hm2 : m < 2 ^ (2 * (Nat.log 2 N + 1)) := by
          calc m ≤ N * N := hm_le_N2
            _ < 2 ^ (Nat.log 2 N + 1) * 2 ^ (Nat.log 2 N + 1) := Nat.mul_lt_mul'' h1 h1
            _ = 2 ^ (2 * (Nat.log 2 N + 1)) := by rw [← pow_add]; congr 1; omega
        exact_mod_cast hm2
      have h3 : Real.logb 2 (m : ℝ) < ((2 * (Nat.log 2 N + 1) : ℕ) : ℝ) := by
        rw [Real.logb_lt_iff_lt_rpow (by norm_num) hm_rpos, Real.rpow_natCast]
        exact h2
      push_cast at h3 ⊢
      linarith
    have hceil : (ΔStar : ℝ) ≤ (C_star : ℝ) * ((Nat.log 2 N + 2 : ℕ) : ℝ) ^ d₁ := by
      have hlt : (ΔStar : ℝ) < max c₁ 6 * (Real.logb 2 (m : ℝ) + 1) ^ d₁ + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hpow : (Real.logb 2 (m : ℝ) + 1) ^ d₁ ≤
          (4 : ℝ) ^ d₁ * ((Nat.log 2 N + 2 : ℕ) : ℝ) ^ d₁ := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hlogm_le d₁
      have hmc : max c₁ 6 ≤ (Nat.ceil (max c₁ 6) : ℝ) := Nat.le_ceil _
      have h1_le : (1 : ℝ) ≤ (4 : ℝ) ^ d₁ * ((Nat.log 2 N + 2 : ℕ) : ℝ) ^ d₁ := by
        have ha : (1 : ℝ) ≤ (4 : ℝ) ^ d₁ := one_le_pow₀ (by norm_num)
        have hb : (1 : ℝ) ≤ ((Nat.log 2 N + 2 : ℕ) : ℝ) ^ d₁ :=
          one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ Nat.log 2 N + 2))
        nlinarith
      have hCeq : (C_star : ℝ) = ((Nat.ceil (max c₁ 6) : ℝ) + 1) * (4 : ℝ) ^ d₁ := by
        dsimp only [C_star]; push_cast; ring
      have hmul : max c₁ 6 * (Real.logb 2 (m : ℝ) + 1) ^ d₁ ≤
          (Nat.ceil (max c₁ 6) : ℝ) * ((4 : ℝ) ^ d₁ * ((Nat.log 2 N + 2 : ℕ) : ℝ) ^ d₁) :=
        mul_le_mul hmc hpow (by positivity) (by positivity)
      rw [hCeq]
      linarith
    exact_mod_cast hceil
  -- Size bound `Fintype.card (TreeSplitVert h k t X) * (2h + 2t + k + 1) + ΔStar ≤ m`
  have hVfit : Fintype.card (TreeSplitVert h k t X) * (2 * h + 2 * t + k + 1) + ΔStar ≤ m := by
    let Q := C_eps * (2 * cSIH + 3 + C_c) + C_c + 4
    have hCeps1 : 1 ≤ C_eps := by dsimp only [C_eps]; omega
    have h2cQ : 2 * cSIH + 3 ≤ Q := by
      have h1 : 2 * cSIH + 3 ≤ 1 * (2 * cSIH + 3 + C_c) := by omega
      have h2 : 1 * (2 * cSIH + 3 + C_c) ≤ C_eps * (2 * cSIH + 3 + C_c) :=
        Nat.mul_le_mul_right _ hCeps1
      dsimp only [Q]; omega
    have ht_le_Q : t ≤ Q * (Nat.log 2 N + 2) :=
      ht_le_lin.trans (Nat.mul_le_mul_right _ (by dsimp only [Q]; omega))
    have hLpad_le : 2 * h + 2 * t + k + 1 ≤ 4 * Q * (Nat.log 2 N + 2) := by
      have h1 : 2 * h + k + 1 ≤ (2 * cSIH + 3) * (Nat.log 2 N + 2) := by
        calc 2 * h + k + 1
            ≤ 2 * (cSIH * (Nat.log 2 N + 2)) + (Nat.log 2 N + 2) + (Nat.log 2 N + 2) := by omega
          _ = (2 * cSIH + 2) * (Nat.log 2 N + 2) := by ring
          _ ≤ (2 * cSIH + 3) * (Nat.log 2 N + 2) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (2 * cSIH + 3) * (Nat.log 2 N + 2) ≤ Q * (Nat.log 2 N + 2) :=
        Nat.mul_le_mul_right _ h2cQ
      have h3 : 2 * t ≤ 2 * (Q * (Nat.log 2 N + 2)) := Nat.mul_le_mul_left 2 ht_le_Q
      calc 2 * h + 2 * t + k + 1 = (2 * h + k + 1) + 2 * t := by ring
        _ ≤ Q * (Nat.log 2 N + 2) + 2 * (Q * (Nat.log 2 N + 2)) := Nat.add_le_add (h1.trans h2) h3
        _ = 3 * Q * (Nat.log 2 N + 2) := by ring
        _ ≤ 4 * Q * (Nat.log 2 N + 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right Q (by decide))
    have hcard_le : Fintype.card (TreeSplitVert h k t X) ≤
        32 * Q * (Nat.log 2 N + 2) ^ (cSIH + 1) * N := by
      have hcard := card_treeSplitVert_le h k t X
      have h1 : 2 * 2 ^ h + (k - 1) * X + 4 * (t - 1) * X ≤ 8 * Q * (Nat.log 2 N + 2) * X := by
        have h2h : 2 * 2 ^ h ≤ 4 * X := by omega
        have hQ1 : 1 ≤ Q := by dsimp only [Q]; omega
        have hlog1 : 1 ≤ Nat.log 2 N + 2 := by omega
        have h4X : 4 * X ≤ 4 * (Q * (Nat.log 2 N + 2)) * X :=
          Nat.mul_le_mul_right X (Nat.mul_le_mul_left 4 (Nat.mul_pos hQ1 hlog1))
        have hkX : (k - 1) * X ≤ (Nat.log 2 N + 2) * X := Nat.mul_le_mul_right X (by omega)
        have hlogX : (Nat.log 2 N + 2) * X ≤ Q * (Nat.log 2 N + 2) * X :=
          Nat.mul_le_mul_right X (Nat.le_mul_of_pos_left _ hQ1)
        have htX : 4 * (t - 1) * X ≤ 4 * (Q * (Nat.log 2 N + 2)) * X := by
          have ht1 : t - 1 ≤ Q * (Nat.log 2 N + 2) := le_trans (Nat.sub_le t 1) ht_le_Q
          exact Nat.mul_le_mul_right X (Nat.mul_le_mul_left 4 ht1)
        have hQ3 : 3 ≤ Q := by dsimp only [Q]; omega
        have h4X' : 4 * X ≤ 3 * (Q * (Nat.log 2 N + 2)) * X := by
          have : 4 ≤ 3 * (Q * (Nat.log 2 N + 2)) := by
            have : 3 * 1 ≤ Q * (Nat.log 2 N + 2) := Nat.mul_le_mul hQ3 hlog1
            omega
          exact Nat.mul_le_mul_right X this
        calc 2 * 2 ^ h + (k - 1) * X + 4 * (t - 1) * X
            ≤ 4 * X + (Nat.log 2 N + 2) * X + 4 * (t - 1) * X :=
              Nat.add_le_add (Nat.add_le_add h2h hkX) le_rfl
          _ ≤ 3 * (Q * (Nat.log 2 N + 2)) * X + Q * (Nat.log 2 N + 2) * X +
                4 * (Q * (Nat.log 2 N + 2)) * X :=
              Nat.add_le_add (Nat.add_le_add h4X' hlogX) htX
          _ = 8 * Q * (Nat.log 2 N + 2) * X := by ring
      calc Fintype.card (TreeSplitVert h k t X)
          ≤ (2 * 2 ^ h + (k - 1) * X + 4 * (t - 1) * X) * 2 ^ k := hcard
        _ ≤ (8 * Q * (Nat.log 2 N + 2) * X) * (4 * N) := Nat.mul_le_mul h1 h2k_le_4N
        _ = 32 * Q * (Nat.log 2 N + 2) * X * N := by ring
        _ ≤ 32 * Q * (Nat.log 2 N + 2) * (Nat.log 2 N + 2) ^ cSIH * N := by gcongr
        _ = 32 * Q * (Nat.log 2 N + 2) ^ (cSIH + 1) * N := by rw [pow_succ]; ring
    have hterm1 : Fintype.card (TreeSplitVert h k t X) * (2 * h + 2 * t + k + 1) ≤
        128 * Q ^ 2 * (Nat.log 2 N + 2) ^ (cSIH + 2) * N := by
      calc Fintype.card (TreeSplitVert h k t X) * (2 * h + 2 * t + k + 1)
          ≤ (32 * Q * (Nat.log 2 N + 2) ^ (cSIH + 1) * N) * (4 * Q * (Nat.log 2 N + 2)) :=
            Nat.mul_le_mul hcard_le hLpad_le
        _ = 128 * Q ^ 2 * (Nat.log 2 N + 2) ^ (cSIH + 2) * N := by rw [pow_succ]; ring
    have hpow1 : (Nat.log 2 N + 2) ^ (cSIH + 2) * (Nat.log 2 N + 2) ≤ (Nat.log 2 N + 2) ^ E := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hpow2 : (Nat.log 2 N + 2) ^ d₁ * (Nat.log 2 N + 2) ≤ (Nat.log 2 N + 2) ^ E := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hsum_le : 128 * Q ^ 2 * (Nat.log 2 N + 2) ^ (cSIH + 2) * N +
        C_star * (Nat.log 2 N + 2) ^ d₁ ≤ (Nat.log 2 N + 2) ^ E * N := by
      have h128 : 128 * Q ^ 2 + C_star ≤ C_big := by dsimp only [C_big, Q]; omega
      have h1 : 128 * Q ^ 2 + C_star ≤ Nat.log 2 N + 2 := by omega
      have hA : 128 * Q ^ 2 * (Nat.log 2 N + 2) ^ (cSIH + 2) * N +
          C_star * (Nat.log 2 N + 2) ^ d₁ ≤
          (128 * Q ^ 2 + C_star) * max ((Nat.log 2 N + 2) ^ (cSIH + 2))
            ((Nat.log 2 N + 2) ^ d₁) * N := by
        have h1' : 128 * Q ^ 2 * (Nat.log 2 N + 2) ^ (cSIH + 2) * N ≤
            128 * Q ^ 2 * max ((Nat.log 2 N + 2) ^ (cSIH + 2)) ((Nat.log 2 N + 2) ^ d₁) * N := by
          gcongr
          exact le_max_left _ _
        have h2' : C_star * (Nat.log 2 N + 2) ^ d₁ ≤
            C_star * max ((Nat.log 2 N + 2) ^ (cSIH + 2)) ((Nat.log 2 N + 2) ^ d₁) * N := by
          calc C_star * (Nat.log 2 N + 2) ^ d₁
              ≤ C_star * max ((Nat.log 2 N + 2) ^ (cSIH + 2)) ((Nat.log 2 N + 2) ^ d₁) := by
                  gcongr
                  exact le_max_right _ _
            _ ≤ C_star * max ((Nat.log 2 N + 2) ^ (cSIH + 2)) ((Nat.log 2 N + 2) ^ d₁) * N :=
                  Nat.le_mul_of_pos_right _ (by omega)
        calc 128 * Q ^ 2 * (Nat.log 2 N + 2) ^ (cSIH + 2) * N + C_star * (Nat.log 2 N + 2) ^ d₁
            ≤ 128 * Q ^ 2 * max ((Nat.log 2 N + 2) ^ (cSIH + 2)) ((Nat.log 2 N + 2) ^ d₁) * N +
              C_star * max ((Nat.log 2 N + 2) ^ (cSIH + 2)) ((Nat.log 2 N + 2) ^ d₁) * N :=
              Nat.add_le_add h1' h2'
          _ = (128 * Q ^ 2 + C_star) * max ((Nat.log 2 N + 2) ^ (cSIH + 2))
                ((Nat.log 2 N + 2) ^ d₁) * N := by ring
      have hM : max ((Nat.log 2 N + 2) ^ (cSIH + 2)) ((Nat.log 2 N + 2) ^ d₁) *
          (Nat.log 2 N + 2) ≤ (Nat.log 2 N + 2) ^ E := by
        rcases le_total ((Nat.log 2 N + 2) ^ (cSIH + 2)) ((Nat.log 2 N + 2) ^ d₁) with hle | hle
        · rw [max_eq_right hle]; exact hpow2
        · rw [max_eq_left hle]; exact hpow1
      calc 128 * Q ^ 2 * (Nat.log 2 N + 2) ^ (cSIH + 2) * N + C_star * (Nat.log 2 N + 2) ^ d₁
          ≤ (128 * Q ^ 2 + C_star) *
              max ((Nat.log 2 N + 2) ^ (cSIH + 2)) ((Nat.log 2 N + 2) ^ d₁) * N := hA
        _ ≤ (Nat.log 2 N + 2) *
              max ((Nat.log 2 N + 2) ^ (cSIH + 2)) ((Nat.log 2 N + 2) ^ d₁) * N := by gcongr
        _ = max ((Nat.log 2 N + 2) ^ (cSIH + 2)) ((Nat.log 2 N + 2) ^ d₁) *
              (Nat.log 2 N + 2) * N := by ring
        _ ≤ (Nat.log 2 N + 2) ^ E * N := Nat.mul_le_mul_right N hM
    calc Fintype.card (TreeSplitVert h k t X) * (2 * h + 2 * t + k + 1) + ΔStar
        ≤ 128 * Q ^ 2 * (Nat.log 2 N + 2) ^ (cSIH + 2) * N + C_star * (Nat.log 2 N + 2) ^ d₁ :=
          Nat.add_le_add hterm1 hΔStar_le_m2
      _ ≤ (Nat.log 2 N + 2) ^ E * N := hsum_le
      _ ≤ m := by simpa using hm_lo
  exact mult_window_reduction (by omega) hh1 hX_le_2h hk2 hN_le_2k ht2 hε ht_ge_c ht_ge_real
    hΔStar_ge6 hΔStar_ge_c1 hΔStar_le_c2 hVfit (ado.ds m) (ado.correct m)

/-! ### Non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Non-vacuity witness for the parameter condition of Lemma 1.7 and Theorem 1.5 (`k(n) = 2`,
together with a genuine connected non-trivial graph family for `c₁ = 10, c₂ = 11`). -/
theorem lem_clb_and_thm_main_lower_bound_nonvacuous :
    ∃ (k : ℕ → ℕ) (c₁ c₂ : ℝ),
      (∃ n₀, ∀ n ≥ n₀, 2 ≤ k n ∧ (k n : ℝ) ≤ Real.logb 2 n) ∧
      0 < c₁ ∧ max c₁ 10 + 1 ≤ c₂ := by
  refine ⟨fun _ => 2, 10, 11, ⟨4, fun n hn => ⟨le_rfl, ?_⟩⟩, by norm_num, by norm_num⟩
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  norm_num
  exact_mod_cast hn

/-- Non-vacuity witness for the growing-`k` regime `k(n) = max 2 (Nat.log 2 n)` of Lemma 1.7 and
Theorem 1.5. -/
theorem lem_clb_growing_k_nonvacuous :
    ∃ n₀, ∀ n ≥ n₀, 2 ≤ max 2 (Nat.log 2 n) ∧ (max 2 (Nat.log 2 n) : ℝ) ≤ Real.logb 2 n := by
  refine ⟨4, fun n hn => ⟨le_max_left _ _, ?_⟩⟩
  have h2 : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    norm_num; exact_mod_cast hn
  have hlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  exact max_le h2 hlog

/-- Concrete connected graph witness (`n = 144`, `k = 2`, `c₁ = 10`, `c₂ = 11`, exact
`maxDegree = 125 ∈ [10 · √144, 11 · √144] = [120, 132]`) for the graph family of Lemma 1.7 and
Theorem 1.5. -/
theorem lem_clb_graph_family_nonvacuous :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      100 ≤ n ∧ G.Connected ∧
      by classical exact
        (10 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 : ℕ)) ≤ (G.maxDegree : ℝ) ∧
        (G.maxDegree : ℝ) ≤ (11 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 : ℕ)) := by
  classical
  let H : SimpleGraph (Fin 4) := ⊥
  let P := padConnectedWithStar (L := 1) (ΔStar := 125) (tailLen := 11) H
  have hcard : Fintype.card (PadVert 4 1 125 11) = 144 := by rw [card_padVert (by decide)]
  let e : PadVert 4 1 125 11 ≃ Fin 144 := (Fintype.equivFin _).trans (finCongr hcard)
  refine ⟨144, transportGraph e P, by decide,
    transportGraph_connected e (padConnectedWithStar_connected (by decide) (by decide) H), ?_⟩
  have hmax_eq : (transportGraph e P).maxDegree = P.maxDegree := transportGraph_maxDegree e P
  have hlo : 125 ≤ P.maxDegree :=
    padConnectedWithStar_le_maxDegree (by decide) (by decide) (by decide) H
  have hHmax : H.maxDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact SimpleGraph.maxDegree_le_of_forall_degree_le H 0 fun v => by simp [H]
  have hhi : P.maxDegree ≤ 125 := by
    have hle := padConnectedWithStar_maxDegree_le (L := 1) (ΔStar := 125) (tailLen := 11)
      (by decide) (by decide) (by decide) H
    simpa [P, hHmax] using hle
  have h125 : (transportGraph e P).maxDegree = 125 := by omega
  have hsqrt : ((144 : ℕ) : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) = 12 := by
    have h144 : ((144 : ℕ) : ℝ) = (12 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h144, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h125, hsqrt]
  norm_num

/-- Non-vacuity witness for the parameters and constant-degree (`d₁ = d₂ = 0`) graph family of
Theorem 1.6 (`ε = 1/2, c = 1, c₁ = 6, c₂ = 7`), realized by `padConnectedWithStar` on a nontrivial
`18`-vertex graph (`K_{1,6}` star component inside a connected graph with exact max degree `6`). -/
theorem thm_mult_lower_bound_nonvacuous :
    ∃ (ε c c₁ c₂ : ℝ) (d₁ d₂ : ℕ),
      0 < ε ∧ 0 < c ∧ d₁ ≤ d₂ ∧ 0 < c₁ ∧ max c₁ 6 + 1 ≤ c₂ ∧
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        10 ≤ n ∧ G.Connected ∧
        by classical exact
          c₁ * (Real.logb 2 n + 1) ^ d₁ ≤ (G.maxDegree : ℝ) ∧
          (G.maxDegree : ℝ) ≤ c₂ * (Real.logb 2 n + 1) ^ d₂ := by
  classical
  refine ⟨1 / 2, 1, 6, 7, 0, 0, by norm_num, by norm_num, le_rfl, by norm_num, by norm_num, ?_⟩
  let H : SimpleGraph (Fin 4) := ⊥
  let P := padConnectedWithStar (L := 2) (ΔStar := 6) (tailLen := 0) H
  have hcard : Fintype.card (PadVert 4 2 6 0) = 18 := by rw [card_padVert (by decide)]
  let e : PadVert 4 2 6 0 ≃ Fin 18 := (Fintype.equivFin _).trans (finCongr hcard)
  refine ⟨18, transportGraph e P, by decide,
    transportGraph_connected e (padConnectedWithStar_connected (by decide) (by decide) H), ?_⟩
  have hmax_eq : (transportGraph e P).maxDegree = P.maxDegree := transportGraph_maxDegree e P
  have hlo : 6 ≤ P.maxDegree :=
    padConnectedWithStar_le_maxDegree (by decide) (by decide) (by decide) H
  have hHmax : H.maxDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact SimpleGraph.maxDegree_le_of_forall_degree_le H 0 fun v => by simp [H]
  have hhi : P.maxDegree ≤ 6 := by
    have hle := padConnectedWithStar_maxDegree_le (L := 2) (ΔStar := 6) (tailLen := 0)
      (by decide) (by decide) (by decide) H
    simpa [P, hHmax] using hle
  have h6 : (transportGraph e P).maxDegree = 6 := by omega
  simp [h6]
  norm_num

end Papers.arxiv_2310_12239

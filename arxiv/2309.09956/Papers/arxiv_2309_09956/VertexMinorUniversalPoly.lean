module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, Mehdi Mhalla, Simon
   Perdrix, "Small k-pairable states", arXiv:2309.09956, https://arxiv.org/abs/2309.09956.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09956.Pairability
public import Papers.arxiv_2309_09956.RandomGraphLemma

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Existence of Small `k`-Vertex-Minor Universal Graphs (Proposition 7)

Formalizes Proposition 7 (`prop:vmu`, `main.tex:554-578`) of Nathan Claudet, Mehdi Mhalla, and
Simon Perdrix, *Small $k$-pairable states* (`arXiv:2309.09956`): for every constant
`c > 3 * exp 2 / 4`, for all sufficiently large `k`, there exists a `k`-vertex-minor universal
graph on at most `c * k ^ 4 * log k` vertices.

## Main results

* `Papers.arxiv_2309_09956.exists_vertexMinorUniversal_graph_poly`: Proposition 7
  (`prop:vmu`, `main.tex:554-578`).
-/

public section

namespace Papers.arxiv_2309_09956

open MeasureTheory ProbabilityTheory SimpleGraph Finset

section GraphEquivTransport

private theorem isVertexMinorUniversal_comap {V W : Type*} [Fintype V] [Fintype W]
    (e : W ≃ V) {G : SimpleGraph V} {k : ℕ}
    (h : IsVertexMinorUniversal G k) : IsVertexMinorUniversal (G.comap e) k := by
  classical
  refine IsVertexMinorUniversal.mk (by rw [Fintype.card_congr e]; exact h.le_card) fun K hK H => ?_
  let K' : Finset V := K.map e.toEmbedding
  have hK' : K'.card = k := by rw [Finset.card_map, hK]
  let eqK : K ≃ K' := {
    toFun := fun x => ⟨e x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
    invFun := fun y => ⟨e.symm y.1, by
      obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.2
      simpa [← hxy] using hx⟩
    left_inv := fun ⟨x, _⟩ => Subtype.ext (e.symm_apply_apply x)
    right_inv := fun ⟨y, _⟩ => Subtype.ext (e.apply_symm_apply y)
  }
  let H' : SimpleGraph K' := H.comap eqK.symm
  have hvm : IsVertexMinorOn G K' H' := h.isVertexMinorOn K' hK' H'
  rcases (isVertexMinorOn_iff G K' H').mp hvm with ⟨G', hGG', hG'ind⟩
  rw [isVertexMinorOn_iff]
  refine ⟨G'.comap e, hGG'.comap e, ?_⟩
  ext x y
  have h1 : (G'.induce (K' : Set V)).Adj (eqK x) (eqK y) ↔ H'.Adj (eqK x) (eqK y) := by
    rw [hG'ind]
  simpa [SimpleGraph.induce_adj, SimpleGraph.comap_adj, H', eqK] using h1

end GraphEquivTransport

section ElementaryLogBounds

/-- For any `A > 0` and `x > 0`, `log x ≤ log A + x / A - 1`. -/
private theorem log_le_log_add_div_sub_one {A x : ℝ} (hA : 0 < A) (hx : 0 < x) :
    Real.log x ≤ Real.log A + x / A - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hA)
  rw [Real.log_div (ne_of_gt hx) (ne_of_gt hA)] at h
  linarith

private theorem nat_choose_two_le_sq (k : ℕ) : k.choose 2 ≤ k ^ 2 := by
  rw [Nat.choose_two_right, sq]
  exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left k (Nat.sub_le k 1))

private theorem log_ge_one_of_four_le {k : ℕ} (hk : 4 ≤ k) : (1 : ℝ) ≤ Real.log (k : ℝ) := by
  have h4 : Real.exp 1 ≤ (k : ℝ) := by
    have he := Real.exp_one_lt_d9
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (k : ℝ) := Real.log_le_log (Real.exp_pos 1) h4

/-- Analytic threshold lemma for Proposition 7 (`main.tex:570-577`). -/
private theorem exists_k0_prop8 {c : ℝ} (hc : 3 * Real.exp 2 / 4 < c) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k →
      let m := Nat.floor (c * (k : ℝ) ^ 4 / ((k : ℝ) + 1) * Real.log (k : ℝ))
      4 ≤ k ∧ k.choose 2 < m ∧ 2 ≤ m ∧
        ((m * (k + 1) : ℕ) : ℝ) ≤ c * (k : ℝ) ^ 4 * Real.log (k : ℝ) ∧
        ((k : ℝ) + 1) * (Real.log (m : ℝ) + 1) <
          4 * Real.exp (-2) * (m : ℝ) / (k : ℝ) ^ 2 := by
  have hexp_mul : Real.exp (-2) * Real.exp 2 = 1 := by
    rw [← Real.exp_add]; norm_num
  have h4ec : 3 < 4 * Real.exp (-2) * c := by
    have hpos : 0 < Real.exp (-2) := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_left hc (by positivity : (0 : ℝ) < 4 * Real.exp (-2))
    have hlhs : 4 * Real.exp (-2) * (3 * Real.exp 2 / 4) = 3 := by
      calc 4 * Real.exp (-2) * (3 * Real.exp 2 / 4)
          = 3 * (Real.exp (-2) * Real.exp 2) := by ring
        _ = 3 := by rw [hexp_mul, mul_one]
    linarith
  set ε : ℝ := 4 * Real.exp (-2) * c - 3
  have hε : 0 < ε := by linarith
  have hc5 : 5 < c := by
    have he2 : (7 : ℝ) < Real.exp 2 := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    nlinarith
  have hc_pos : 0 < c := by linarith
  set A : ℝ := 4 / ε
  have hA : 0 < A := by positivity
  set M_log : ℝ := (4 / ε) * (|Real.log c| + |Real.log A| + 1) + 1
  set K_lin : ℝ := (4 / ε) * (7 + ε + |Real.log c| + |Real.log A| + 5) + 4
  refine ⟨max (Nat.ceil (Real.exp M_log)) (Nat.ceil K_lin) + 4, fun k hk => ?_⟩
  have hk4 : 4 ≤ k := by omega
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog_ge1 : 1 ≤ Real.log (k : ℝ) := log_ge_one_of_four_le hk4
  have hlog_gtM : M_log ≤ Real.log (k : ℝ) := by
    have hk_exp : Real.exp M_log ≤ (k : ℝ) := by
      have h1 : Nat.ceil (Real.exp M_log) ≤ k := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    calc M_log = Real.log (Real.exp M_log) := (Real.log_exp _).symm
      _ ≤ Real.log (k : ℝ) := Real.log_le_log (Real.exp_pos _) hk_exp
  have hk_geK : K_lin ≤ (k : ℝ) := by
    have h1 : Nat.ceil K_lin ≤ k := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  set x : ℝ := c * (k : ℝ) ^ 4 / ((k : ℝ) + 1) * Real.log (k : ℝ)
  have hx_pos : 0 < x := by positivity
  set m : ℕ := Nat.floor x
  have hm_le : (m : ℝ) ≤ x := Nat.floor_le (le_of_lt hx_pos)
  have hm_gt : x - 1 < (m : ℝ) := Nat.sub_one_lt_floor x
  have hx_lb : 2 * (k : ℝ) ^ 3 ≤ x := by
    have hk1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
    have hdiv : (k : ℝ) ^ 4 / (2 * (k : ℝ)) ≤ (k : ℝ) ^ 4 / ((k : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hk1_le
    have hsimp : (k : ℝ) ^ 4 / (2 * (k : ℝ)) = (k : ℝ) ^ 3 / 2 := by field_simp
    have h1 : 5 * ((k : ℝ) ^ 3 / 2) ≤ c * (k : ℝ) ^ 4 / ((k : ℝ) + 1) := by
      rw [mul_div_assoc]
      calc 5 * ((k : ℝ) ^ 3 / 2) ≤ c * ((k : ℝ) ^ 3 / 2) := by
            nlinarith [pow_pos hk_pos 3]
        _ = c * ((k : ℝ) ^ 4 / (2 * (k : ℝ))) := by rw [hsimp]
        _ ≤ c * ((k : ℝ) ^ 4 / ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hdiv (le_of_lt hc_pos)
    have h2 : c * (k : ℝ) ^ 4 / ((k : ℝ) + 1) * 1 ≤ x :=
      mul_le_mul_of_nonneg_left hlog_ge1 (by positivity)
    nlinarith [pow_pos hk_pos 3]
  have hch_lt_m : k.choose 2 < m := by
    have hch : (k.choose 2 : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast nat_choose_two_le_sq k
    have hltR : (k.choose 2 : ℝ) < (m : ℝ) := by
      nlinarith [pow_pos hk_pos 2]
    exact_mod_cast hltR
  have hm2 : 2 ≤ m := by
    have h42 : 2 ≤ (4 : ℕ).choose 2 := by decide
    have : (4 : ℕ).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 hk4
    omega
  have hn_le : ((m * (k + 1) : ℕ) : ℝ) ≤ c * (k : ℝ) ^ 4 * Real.log (k : ℝ) := by
    push_cast
    calc (m : ℝ) * ((k : ℝ) + 1) ≤ x * ((k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hm_le (by positivity)
      _ = c * (k : ℝ) ^ 4 * Real.log (k : ℝ) := by dsimp only [x]; field_simp
  -- Upper bound on `log m`.
  have hm_le_ck3 : (m : ℝ) ≤ c * (k : ℝ) ^ 3 * Real.log (k : ℝ) := by
    have h1 : (k : ℝ) ^ 4 / ((k : ℝ) + 1) ≤ (k : ℝ) ^ 3 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [pow_pos hk_pos 3]
    calc (m : ℝ) ≤ x := hm_le
      _ = c * ((k : ℝ) ^ 4 / ((k : ℝ) + 1)) * Real.log (k : ℝ) := by dsimp only [x]; ring
      _ ≤ c * (k : ℝ) ^ 3 * Real.log (k : ℝ) := by
          gcongr
  have hlogm_le : Real.log (m : ℝ) ≤
      Real.log c + 3 * Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    calc Real.log (m : ℝ) ≤ Real.log (c * (k : ℝ) ^ 3 * Real.log (k : ℝ)) :=
          Real.log_le_log hm_pos hm_le_ck3
      _ = Real.log (c * (k : ℝ) ^ 3) + Real.log (Real.log (k : ℝ)) :=
          Real.log_mul (by positivity) (by positivity)
      _ = Real.log c + Real.log ((k : ℝ) ^ 3) + Real.log (Real.log (k : ℝ)) := by
          rw [Real.log_mul (ne_of_gt hc_pos) (by positivity)]
      _ = Real.log c + 3 * Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) := by
          rw [Real.log_pow]; push_cast; ring
  have hloglog : Real.log (Real.log (k : ℝ)) ≤
      Real.log A + (ε / 4) * Real.log (k : ℝ) - 1 := by
    have h := log_le_log_add_div_sub_one hA (by linarith : (0 : ℝ) < Real.log (k : ℝ))
    have hdiv : Real.log (k : ℝ) / A = (ε / 4) * Real.log (k : ℝ) := by
      dsimp only [A]; field_simp
    linarith
  have hloglog_le_log : Real.log (Real.log (k : ℝ)) ≤ Real.log (k : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Real.log (k : ℝ))
    linarith
  -- Lower bound on `4 * exp (-2) * m / k^2`.
  have hrhs_lb : (3 + ε) * (k : ℝ) * Real.log (k : ℝ) - (3 + ε) * Real.log (k : ℝ) - 4 <
      4 * Real.exp (-2) * (m : ℝ) / (k : ℝ) ^ 2 := by
    have h1 : 4 * Real.exp (-2) * (x - 1) / (k : ℝ) ^ 2 <
        4 * Real.exp (-2) * (m : ℝ) / (k : ℝ) ^ 2 := by
      apply div_lt_div_of_pos_right _ (by positivity)
      exact mul_lt_mul_of_pos_left hm_gt (by positivity)
    have hcoef_eq : 4 * Real.exp (-2) * c = 3 + ε := by linarith
    have hx_term : 4 * Real.exp (-2) * x / (k : ℝ) ^ 2 =
        (3 + ε) * ((k : ℝ) ^ 2 / ((k : ℝ) + 1)) * Real.log (k : ℝ) := by
      dsimp only [x]
      have hne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      have hne1 : (k : ℝ) + 1 ≠ 0 := by linarith
      calc 4 * Real.exp (-2) * (c * (k : ℝ) ^ 4 / ((k : ℝ) + 1) * Real.log (k : ℝ)) / (k : ℝ) ^ 2
          = (4 * Real.exp (-2) * c) * ((k : ℝ) ^ 2 / ((k : ℝ) + 1)) * Real.log (k : ℝ) := by
            field_simp
        _ = (3 + ε) * ((k : ℝ) ^ 2 / ((k : ℝ) + 1)) * Real.log (k : ℝ) := by rw [hcoef_eq]
    have hk_frac : (k : ℝ) - 1 ≤ (k : ℝ) ^ 2 / ((k : ℝ) + 1) := by
      rw [le_div_iff₀ (by linarith)]
      have hsq : ((k : ℝ) - 1) * ((k : ℝ) + 1) = (k : ℝ) ^ 2 - 1 := by ring
      linarith
    have hrem : 4 * Real.exp (-2) / (k : ℝ) ^ 2 ≤ 4 := by
      have he1 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (4 : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hkR 2
        linarith
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hsplit : 4 * Real.exp (-2) * (x - 1) / (k : ℝ) ^ 2 =
        4 * Real.exp (-2) * x / (k : ℝ) ^ 2 - 4 * Real.exp (-2) / (k : ℝ) ^ 2 := by ring
    rw [hsplit, hx_term] at h1
    have h2 : (3 + ε) * ((k : ℝ) - 1) * Real.log (k : ℝ) ≤
        (3 + ε) * ((k : ℝ) ^ 2 / ((k : ℝ) + 1)) * Real.log (k : ℝ) := by
      have h3e : 0 ≤ 3 + ε := by linarith
      have hlog0 : 0 ≤ Real.log (k : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_frac h3e) hlog0
    linarith
  -- Combine LHS upper bound and RHS lower bound.
  have hlhs_ub : ((k : ℝ) + 1) * (Real.log (m : ℝ) + 1) ≤
      (3 + ε / 4) * (k : ℝ) * Real.log (k : ℝ) +
        (|Real.log c| + |Real.log A|) * (k : ℝ) +
        4 * Real.log (k : ℝ) + |Real.log c| + 1 := by
    have hlc : Real.log c ≤ |Real.log c| := le_abs_self _
    have hlA : Real.log A ≤ |Real.log A| := le_abs_self _
    have h1 : Real.log (m : ℝ) + 1 ≤
        (3 + ε / 4) * Real.log (k : ℝ) + (|Real.log c| + |Real.log A|) := by linarith
    have h2 : Real.log (m : ℝ) + 1 ≤ 4 * Real.log (k : ℝ) + |Real.log c| + 1 := by linarith
    have hk_mul := mul_le_mul_of_nonneg_left h1 (le_of_lt hk_pos)
    calc ((k : ℝ) + 1) * (Real.log (m : ℝ) + 1)
        = (k : ℝ) * (Real.log (m : ℝ) + 1) + (Real.log (m : ℝ) + 1) := by ring
      _ ≤ (k : ℝ) * ((3 + ε / 4) * Real.log (k : ℝ) + (|Real.log c| + |Real.log A|)) +
          (4 * Real.log (k : ℝ) + |Real.log c| + 1) := by linarith
      _ = _ := by ring
  have hterm1 : (|Real.log c| + |Real.log A|) * (k : ℝ) ≤
      (ε / 4) * (k : ℝ) * Real.log (k : ℝ) := by
    have h1 : |Real.log c| + |Real.log A| ≤ (ε / 4) * Real.log (k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_gtM (by positivity : (0 : ℝ) ≤ ε / 4)
      have hsimp : (ε / 4) * M_log = (|Real.log c| + |Real.log A| + 1) + ε / 4 := by
        dsimp only [M_log]; field_simp
      linarith
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hk_pos)
    linarith [show (ε / 4) * Real.log (k : ℝ) * (k : ℝ) =
      (ε / 4) * (k : ℝ) * Real.log (k : ℝ) by ring]
  have hterm2 : (7 + ε) * Real.log (k : ℝ) + |Real.log c| + 5 ≤
      (ε / 2) * (k : ℝ) * Real.log (k : ℝ) := by
    have h1 : 7 + ε + |Real.log c| + 5 ≤ (ε / 4) * (k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hk_geK (by positivity : (0 : ℝ) ≤ ε / 4)
      have hsimp : (ε / 4) * K_lin = (7 + ε + |Real.log c| + |Real.log A| + 5) + ε := by
        dsimp only [K_lin]; field_simp
      have : 0 ≤ |Real.log A| := abs_nonneg _
      linarith
    have h2 : (7 + ε) * Real.log (k : ℝ) + |Real.log c| + 5 ≤
        (7 + ε + |Real.log c| + 5) * Real.log (k : ℝ) := by
      have hpos : 0 ≤ |Real.log c| + 5 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hlog_ge1 hpos
      linarith
    have h3 : (7 + ε + |Real.log c| + 5) * Real.log (k : ℝ) ≤
        ((ε / 4) * (k : ℝ)) * Real.log (k : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have h4 : (ε / 4) * (k : ℝ) * Real.log (k : ℝ) ≤ (ε / 2) * (k : ℝ) * Real.log (k : ℝ) := by
      have hnn : 0 ≤ (k : ℝ) * Real.log (k : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_right (by linarith : ε / 4 ≤ ε / 2) hnn
      linarith
    linarith
  exact ⟨hk4, hch_lt_m, hm2, hn_le, by linarith⟩

end ElementaryLogBounds

section Proposition8

/-- Deleting all intra-part edges of a graph on `Fin (k + 1) × Fin m` yields a `(k + 1)`-partite
graph (`main.tex:558`). -/
private def mkMultipartite {k m : ℕ} (G : SimpleGraph (Fin (k + 1) × Fin m)) :
    SimpleGraph (Fin (k + 1) × Fin m) where
  Adj u v := u.1 ≠ v.1 ∧ G.Adj u v
  symm := ⟨fun _ _ ⟨hne, hadj⟩ => ⟨hne.symm, (G.adj_comm _ _).mp hadj⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Exact probability that no vertex in `{ (i₀, j) | j ∈ J }` has neighborhood inside `K` equal to
the 2-element subset `P ⊆ K`, under `SimpleGraph.binomialRandom (Fin (k + 1) × Fin m) p`
(`main.tex:563`). -/
private theorem binomialRandom_prob_no_neighbor_eq_pair {k m : ℕ} (p : unitInterval)
    (i₀ : Fin (k + 1)) (K P : Finset (Fin (k + 1) × Fin m))
    (hdisj : ∀ x ∈ K, x.1 ≠ i₀) (hPK : P ⊆ K) (hP2 : P.card = 2)
    (J : Finset (Fin m)) :
    (SimpleGraph.binomialRandom (Fin (k + 1) × Fin m) p).real
        { G : SimpleGraph (Fin (k + 1) × Fin m) |
          ∀ j ∈ J, ¬ (∀ x ∈ K, G.Adj (i₀, j) x ↔ x ∈ P) } =
      (1 - (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (K.card - 2)) ^ J.card := by
  classical
  let V := Fin (k + 1) × Fin m
  let ι := { e : Sym2 V // ¬ e.IsDiag }
  induction J using Finset.induction_on with
  | empty =>
    have huniv : ({ G : SimpleGraph V |
        ∀ j ∈ (∅ : Finset (Fin m)), ¬ (∀ x ∈ K, G.Adj (i₀, j) x ↔ x ∈ P) }) = Set.univ := by
      ext G; simp
    rw [huniv, Finset.card_empty, pow_zero]
    simp [measureReal_def]
  | @insert j J' hjJ ih =>
    let mkE : K → ι := fun x =>
      ⟨s((i₀, j), x.1),
        Sym2.mk_isDiag_iff.not.mpr fun h => hdisj x.1 x.2 (congrArg Prod.fst h).symm⟩
    have hmkE_inj : Function.Injective mkE := by
      intro x₁ x₂ hEq
      have hsym : s((i₀, j), x₁.1) = s((i₀, j), x₂.1) := congrArg Subtype.val hEq
      rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨h1, _⟩
      · exact Subtype.ext h
      · exact absurd (congrArg Prod.fst h1).symm (hdisj x₂.1 x₂.2)
    let E_j : Finset ι := Finset.univ.image mkE
    have hEj_card : E_j.card = K.card := by
      rw [Finset.card_image_of_injective _ hmkE_inj, Finset.card_univ, Fintype.card_coe]
    have hmkE_mem : ∀ x : K, mkE x ∈ E_j :=
      fun x => Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    let hit (α : E_j → Bool) : Prop :=
      ∀ x : K, α ⟨mkE x, hmkE_mem x⟩ = true ↔ x.1 ∈ P
    let D (α : E_j → Bool) (ω : ι → Bool) : Prop :=
      ¬ hit α ∧ ∀ j' ∈ J', ¬ (∀ x ∈ K, (edgeBoolEquiv V ω).Adj (i₀, j') x ↔ x ∈ P)
    have hindep : ∀ (α : E_j → Bool) (ω₁ ω₂ : ι → Bool),
        (∀ e, e ∉ E_j → ω₁ e = ω₂ e) → (D α ω₁ ↔ D α ω₂) := by
      intro α ω₁ ω₂ hEq
      refine and_congr_right fun _ => forall₂_congr fun j' hj' => not_congr <|
        forall₂_congr fun x hxK => iff_congr ?_ Iff.rfl
      have hne : (i₀, j') ≠ x := fun h => hdisj x hxK (congrArg Prod.fst h).symm
      rw [edgeBoolEquiv_adj, edgeBoolEquiv_adj]
      refine exists_congr fun hne' => ?_
      have hnot : (⟨s((i₀, j'), x), Sym2.mk_isDiag_iff.not.mpr hne'⟩ : ι) ∉ E_j := by
        intro hmem
        obtain ⟨y, _, hmk⟩ := Finset.mem_image.mp hmem
        have hsym : s((i₀, j), y.1) = s((i₀, j'), x) := congrArg Subtype.val hmk
        rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨_, h2⟩
        · have hj : j = j' := congrArg Prod.snd h1
          exact hjJ (hj ▸ hj')
        · exact hdisj y.1 y.2 (congrArg Prod.fst h2)
      rw [hEq _ hnot]
    have hset_eq : { G : SimpleGraph V |
          ∀ j' ∈ insert j J', ¬ (∀ x ∈ K, G.Adj (i₀, j') x ↔ x ∈ P) } =
        { G : SimpleGraph V | D (fun e : E_j => (edgeBoolEquiv V).symm G e.1)
          ((edgeBoolEquiv V).symm G) } := by
      ext G
      simp only [Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp, D]
      set ω : ι → Bool := (edgeBoolEquiv V).symm G
      have hGeq : edgeBoolEquiv V ω = G := (edgeBoolEquiv V).apply_symm_apply G
      rw [hGeq]
      refine and_congr_left fun _ => not_congr ?_
      constructor
      · intro h x
        have hne : (i₀, j) ≠ x.1 := fun heq => hdisj x.1 x.2 (congrArg Prod.fst heq).symm
        have hadj : G.Adj (i₀, j) x.1 ↔ ω (mkE x) = true := by
          rw [← hGeq, edgeBoolEquiv_adj]; exact ⟨fun ⟨_, h'⟩ => h', fun h' => ⟨hne, h'⟩⟩
        rw [← hadj]; exact h x.1 x.2
      · intro h x hxK
        have hne : (i₀, j) ≠ x := fun heq => hdisj x hxK (congrArg Prod.fst heq).symm
        have hadj : G.Adj (i₀, j) x ↔ ω (mkE ⟨x, hxK⟩) = true := by
          rw [← hGeq, edgeBoolEquiv_adj]; exact ⟨fun ⟨_, h'⟩ => h', fun h' => ⟨hne, h'⟩⟩
        rw [hadj]; exact h ⟨x, hxK⟩
    rw [hset_eq, binomialRandom_real_factor_dep p E_j D hindep]
    -- Unique hitting assignment `α₀ : E_j → Bool`.
    let α₀ : E_j → Bool := fun e => decide (∃ x : K, x.1 ∈ P ∧ mkE x = e.1)
    have hα₀_hit : hit α₀ := by
      intro x
      simp only [α₀, decide_eq_true_eq]
      exact ⟨fun ⟨y, hyP, hmk⟩ => hmkE_inj hmk ▸ hyP, fun hxP => ⟨x, hxP, rfl⟩⟩
    have hhit_iff : ∀ α : E_j → Bool, hit α ↔ α = α₀ := by
      intro α
      constructor
      · intro h
        funext ⟨e, he⟩
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
        have h1 := h x
        have h2 := hα₀_hit x
        cases hα : α ⟨mkE x, he⟩ <;> cases hβ : α₀ ⟨mkE x, he⟩
        · rfl
        · exfalso; rw [hα] at h1; rw [hβ] at h2; exact absurd (h1.mpr (h2.mp rfl)) (by decide)
        · exfalso; rw [hα] at h1; rw [hβ] at h2; exact absurd (h2.mpr (h1.mp rfl)) (by decide)
        · rfl
      · rintro rfl; exact hα₀_hit
    have hweight_α₀ : bernoulliWeight p α₀ = (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (K.card - 2) := by
      rw [bernoulliWeight_eq]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : E_j => α₀ e = true)]
      have htrue_card : (Finset.univ.filter fun e : E_j => α₀ e = true).card = 2 := by
        have hbij : (Finset.univ.filter fun e : E_j => α₀ e = true) =
            P.attach.image fun x => ⟨mkE ⟨x.1, hPK x.2⟩, hmkE_mem _⟩ := by
          ext ⟨e, he⟩
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach]
          rw [hα₀_hit y]
          constructor
          · intro hyP
            exact ⟨⟨y.1, hyP⟩, rfl⟩
          · rintro ⟨⟨z, hzP⟩, hmk⟩
            have hzy : (⟨z, hPK hzP⟩ : K) = y := hmkE_inj (congrArg Subtype.val hmk)
            have : z = y.1 := congrArg Subtype.val hzy
            exact this ▸ hzP
        rw [hbij, Finset.card_image_of_injective, Finset.card_attach, hP2]
        intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hEq
        have hval : (⟨x₁, hPK hx₁⟩ : K) = ⟨x₂, hPK hx₂⟩ := hmkE_inj (congrArg Subtype.val hEq)
        exact Subtype.ext (congrArg (Subtype.val : K → V) hval)
      have hfalse_card : (Finset.univ.filter fun e : E_j => ¬ α₀ e = true).card = K.card - 2 := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset E_j))
          (fun e : E_j => α₀ e = true)
        rw [Finset.card_univ, Fintype.card_coe, hEj_card, htrue_card] at htot
        omega
      have h1 : ∏ e ∈ Finset.univ.filter (fun e : E_j => α₀ e = true),
          (if α₀ e then (p : ℝ) else 1 - (p : ℝ)) = (p : ℝ) ^ 2 := by
        calc _ = ∏ _e ∈ Finset.univ.filter (fun e : E_j => α₀ e = true), (p : ℝ) :=
              Finset.prod_congr rfl fun e he => by simp [(Finset.mem_filter.mp he).2]
          _ = (p : ℝ) ^ 2 := by rw [Finset.prod_const, htrue_card]
      have h2 : ∏ e ∈ Finset.univ.filter (fun e : E_j => ¬ α₀ e = true),
          (if α₀ e then (p : ℝ) else 1 - (p : ℝ)) = (1 - (p : ℝ)) ^ (K.card - 2) := by
        calc _ = ∏ _e ∈ Finset.univ.filter (fun e : E_j => ¬ α₀ e = true), (1 - (p : ℝ)) :=
              Finset.prod_congr rfl fun e he => by simp [(Finset.mem_filter.mp he).2]
          _ = (1 - (p : ℝ)) ^ (K.card - 2) := by rw [Finset.prod_const, hfalse_card]
      rw [h1, h2]
    have hterm : ∀ α : E_j → Bool,
        bernoulliWeight p α *
          (SimpleGraph.binomialRandom V p).real
            { G : SimpleGraph V | D α ((edgeBoolEquiv V).symm G) } =
        (if α = α₀ then 0 else bernoulliWeight p α) *
          (1 - (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (K.card - 2)) ^ J'.card := by
      intro α
      by_cases hα : α = α₀
      · subst hα
        have hemp : { G : SimpleGraph V | D α₀ ((edgeBoolEquiv V).symm G) } = ∅ := by
          ext G; simp [D, hα₀_hit]
        rw [hemp, measureReal_empty]; simp
      · have hnot : ¬ hit α := fun h => hα ((hhit_iff α).mp h)
        have hset : { G : SimpleGraph V | D α ((edgeBoolEquiv V).symm G) } =
            { G : SimpleGraph V | ∀ j' ∈ J', ¬ (∀ x ∈ K, G.Adj (i₀, j') x ↔ x ∈ P) } := by
          ext G; simp [D, hnot]
        rw [hset, ih]; simp [hα]
    simp_rw [hterm, ← Finset.sum_mul]
    have hsum_compl : ∑ α : E_j → Bool, (if α = α₀ then 0 else bernoulliWeight p α) =
        1 - (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (K.card - 2) := by
      have htot := sum_bernoulliWeight_univ (ι := E_j) p
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α₀), hweight_α₀] at htot
      have herase : ∑ α : E_j → Bool, (if α = α₀ then 0 else bernoulliWeight p α) =
          ∑ α ∈ Finset.univ.erase α₀, bernoulliWeight p α := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α₀)]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun α hα => by simp [(Finset.mem_erase.mp hα).1]
      linarith
    rw [hsum_compl, Finset.card_insert_of_notMem hjJ]
    exact (pow_succ' _ _).symm

/-- **Proposition 7 (`prop:vmu`, `main.tex:554-578`)**: For every constant `c > 3 * exp 2 / 4`,
there exists `k₀` such that for every `k > k₀`, there exists a `k`-vertex-minor universal graph on
`n ≤ c * k ^ 4 * log k` vertices. -/
theorem exists_vertexMinorUniversal_graph_poly {c : ℝ} (hc : 3 * Real.exp 2 / 4 < c) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k →
      ∃ n : ℕ, (n : ℝ) ≤ c * (k : ℝ) ^ 4 * Real.log (k : ℝ) ∧
        ∃ G : SimpleGraph (Fin n), IsVertexMinorUniversal G k := by
  classical
  obtain ⟨k₀, hk₀⟩ := exists_k0_prop8 hc
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨hk4, hch_lt_m, hm2, hn_le, hexp_lt⟩ := hk₀ k hk
  set m : ℕ := Nat.floor (c * (k : ℝ) ^ 4 / ((k : ℝ) + 1) * Real.log (k : ℝ))
  refine ⟨m * (k + 1), hn_le, ?_⟩
  let V := Fin (k + 1) × Fin m
  have hVcard : Fintype.card V = m * (k + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hp_mem : 2 / (k : ℝ) ∈ unitInterval := by
    have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩
  let p : unitInterval := ⟨2 / (k : ℝ), hp_mem⟩
  -- For each `k`-subset `K ⊆ V`, pick a part `i_K : Fin (k + 1)` disjoint from `K`.
  have hex_part : ∀ K : Finset V, K.card = k → ∃ i : Fin (k + 1), ∀ x ∈ K, x.1 ≠ i := by
    intro K hK
    have hcard_lt : (K.image Prod.fst).card < (Finset.univ : Finset (Fin (k + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_image_le (by omega)
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    exact ⟨i, fun x hxK hEq => hi (Finset.mem_image.mpr ⟨x, hxK, hEq⟩)⟩
  let partOf (K : Finset V) : Fin (k + 1) :=
    if h : K.card = k then (hex_part K h).choose else 0
  have hpartOf : ∀ K : Finset V, K.card = k → ∀ x ∈ K, x.1 ≠ partOf K := by
    intro K hK
    simp only [partOf, hK, ↓reduceDIte]
    exact (hex_part K hK).choose_spec
  -- Index set of all bad events `(K, P)` with `|K| = k`, `P ⊆ K`, `|P| = 2`.
  let Idx : Finset ((_ : Finset V) × Finset V) :=
    ((Finset.univ : Finset V).powersetCard k).sigma fun K => K.powersetCard 2
  have hIdx_card : Idx.card = (m * (k + 1)).choose k * k.choose 2 := by
    rw [Finset.card_sigma]
    have hconst : ∀ K ∈ (Finset.univ : Finset V).powersetCard k,
        (K.powersetCard 2).card = k.choose 2 := by
      intro K hK
      rw [Finset.card_powersetCard, (Finset.mem_powersetCard.mp hK).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ, hVcard]
  let badEvent (idx : (_ : Finset V) × Finset V) : Set (SimpleGraph V) :=
    { G : SimpleGraph V |
      ∀ j : Fin m, ¬ (∀ x ∈ idx.1, G.Adj (partOf idx.1, j) x ↔ x ∈ idx.2) }
  let p₀ : ℝ := Real.exp (-(4 * Real.exp (-2) * (m : ℝ) / (k : ℝ) ^ 2))
  have hbad_le : ∀ idx ∈ Idx, (SimpleGraph.binomialRandom V p).real (badEvent idx) ≤ p₀ := by
    intro ⟨K, P⟩ hidx
    rcases Finset.mem_sigma.mp hidx with ⟨hK, hP⟩
    have hKcard : K.card = k := (Finset.mem_powersetCard.mp hK).2
    have hPK : P ⊆ K := (Finset.mem_powersetCard.mp hP).1
    have hP2 : P.card = 2 := (Finset.mem_powersetCard.mp hP).2
    have hprob := binomialRandom_prob_no_neighbor_eq_pair p (partOf K) K P
      (hpartOf K hKcard) hPK hP2 Finset.univ
    have hset_eq : badEvent ⟨K, P⟩ =
        { G : SimpleGraph V |
          ∀ j ∈ (Finset.univ : Finset (Fin m)),
            ¬ (∀ x ∈ K, G.Adj (partOf K, j) x ↔ x ∈ P) } := by
      ext G; simp [badEvent]
    rw [hset_eq, hprob, Finset.card_univ, Fintype.card_fin, hKcard]
    set q : ℝ := (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (k - 2)
    have hq_lb : 4 * Real.exp (-2) / (k : ℝ) ^ 2 < q := by
      dsimp only [q, p]
      exact technical1_nat_lower_bound (by omega)
    have h1mq_nonneg : 0 ≤ 1 - q := by
      have hp1 : (p : ℝ) ≤ 1 := p.2.2
      have h1mp0 : 0 ≤ 1 - (p : ℝ) := by linarith
      have h1mp1 : 1 - (p : ℝ) ≤ 1 := by linarith [p.2.1]
      have hq1 : q ≤ 1 := by
        dsimp only [q]
        have : (p : ℝ) ^ 2 ≤ 1 := by nlinarith [p.2.1]
        have : (1 - (p : ℝ)) ^ (k - 2) ≤ 1 := pow_le_one₀ h1mp0 h1mp1
        nlinarith
      linarith
    have h1 : (1 - q) ^ m ≤ Real.exp (-((m : ℝ) * q)) := by
      calc (1 - q) ^ m ≤ (Real.exp (-q)) ^ m := by
            apply pow_le_pow_left₀ h1mq_nonneg
            have := Real.add_one_le_exp (-q); linarith
        _ = Real.exp ((m : ℝ) * (-q)) := (Real.exp_nat_mul (-q) m).symm
        _ = Real.exp (-((m : ℝ) * q)) := by ring_nf
    have h2 : Real.exp (-((m : ℝ) * q)) ≤ p₀ := by
      apply Real.exp_le_exp.mpr
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hmul := mul_lt_mul_of_pos_left hq_lb hm_pos
      linarith [show (m : ℝ) * (4 * Real.exp (-2) / (k : ℝ) ^ 2) =
        4 * Real.exp (-2) * (m : ℝ) / (k : ℝ) ^ 2 by ring]
    exact h1.trans h2
  have hdp_lt : (Idx.card : ℝ) * p₀ < 1 := by
    have hch1 : Idx.card ≤ (m * (k + 1)).choose (k + 1) := by
      rw [hIdx_card]
      exact choose_mul_choose_two_le_choose_succ hch_lt_m
    have hNpos : 0 < m * (k + 1) := by positivity
    have hkle : k + 1 ≤ m * (k + 1) := by nlinarith
    have hch2 : ((m * (k + 1)).choose (k + 1) : ℝ) ≤
        Real.exp (((k : ℝ) + 1) * (Real.log (m : ℝ) + 1)) := by
      have hbe := choose_le_exp_mul_binEntropy hNpos hkle
      have hrat : ((k + 1 : ℕ) : ℝ) / ((m * (k + 1) : ℕ) : ℝ) = (m : ℝ)⁻¹ := by
        push_cast; field_simp
      rw [hrat] at hbe
      have hbound := mul_binEntropy_inv_le_log_add_one hm2
      have harg : ((m * (k + 1) : ℕ) : ℝ) * Real.binEntropy ((m : ℝ)⁻¹) ≤
          ((k : ℝ) + 1) * (Real.log (m : ℝ) + 1) := by
        push_cast
        calc (m : ℝ) * ((k : ℝ) + 1) * Real.binEntropy ((m : ℝ)⁻¹)
            = ((k : ℝ) + 1) * ((m : ℝ) * Real.binEntropy ((m : ℝ)⁻¹)) := by ring
          _ ≤ ((k : ℝ) + 1) * (Real.log (m : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hbound (by positivity)
      exact hbe.trans (Real.exp_le_exp.mpr harg)
    have hIdx_le : (Idx.card : ℝ) ≤ Real.exp (((k : ℝ) + 1) * (Real.log (m : ℝ) + 1)) :=
      (by exact_mod_cast hch1 : (Idx.card : ℝ) ≤ _).trans hch2
    calc (Idx.card : ℝ) * p₀
        ≤ Real.exp (((k : ℝ) + 1) * (Real.log (m : ℝ) + 1)) * p₀ :=
          mul_le_mul_of_nonneg_right hIdx_le (le_of_lt (Real.exp_pos _))
      _ = Real.exp (((k : ℝ) + 1) * (Real.log (m : ℝ) + 1) -
            4 * Real.exp (-2) * (m : ℝ) / (k : ℝ) ^ 2) := by
          dsimp only [p₀]; rw [← Real.exp_add, sub_eq_add_neg]
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  obtain ⟨G₀, hG₀⟩ := exists_not_mem_of_unionBound (SimpleGraph.binomialRandom V p) Idx badEvent
    (fun _ _ => measurableSet_simpleGraph_of_fintype _) hbad_le hdp_lt
  -- Pass to the `(k + 1)`-partite projection `G₁ = mkMultipartite G₀` and verify universality.
  let G₁ : SimpleGraph V := mkMultipartite G₀
  have hG₁_vmu : IsVertexMinorUniversal G₁ k := by
    refine IsVertexMinorUniversal.mk (by rw [hVcard]; nlinarith) fun K hK H => ?_
    let S : Finset V := Finset.univ.image fun j : Fin m => (partOf K, j)
    have hS_indep : G₁.IsIndepSet (S : Set V) := by
      intro x hx y hy _ hadj
      obtain ⟨jx, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨jy, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact hadj.1 rfl
    refine isVertexMinorOn_of_indepSet_toggles G₁ K S hS_indep H fun a b hab _ => ?_
    let P : Finset V := {a.1, b.1}
    have habV : a.1 ≠ b.1 := Subtype.coe_ne_coe.mpr hab
    have hidx_mem : (⟨K, P⟩ : (_ : Finset V) × Finset V) ∈ Idx := by
      refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hK⟩,
        Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair habV⟩⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact a.2
      · rw [Finset.mem_singleton.mp hx']; exact b.2
    have hgood := hG₀ ⟨K, P⟩ hidx_mem
    simp only [badEvent, Set.mem_ofPred_eq] at hgood
    push Not at hgood
    obtain ⟨j, hj⟩ := hgood
    refine ⟨(partOf K, j), Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, fun v hvK => ?_⟩
    have hvne : (partOf K, j).1 ≠ v.1 := (hpartOf K hK v hvK).symm
    have hG1_adj : G₁.Adj (partOf K, j) v ↔ G₀.Adj (partOf K, j) v :=
      ⟨fun h => h.2, fun h => ⟨hvne, h⟩⟩
    rw [hG1_adj, hj v hvK]
    simp [P]
  let eqV : Fin (m * (k + 1)) ≃ V := (Fintype.equivFinOfCardEq hVcard).symm
  exact ⟨G₁.comap eqV, isVertexMinorUniversal_comap eqV hG₁_vmu⟩

end Proposition8

end Papers.arxiv_2309_09956

end

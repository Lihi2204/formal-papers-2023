module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoin Hurley, François Pirot, "Uniformly
   Random Colourings of Sparse Graphs", arXiv:2303.15367 (v1), https://arxiv.org/abs/2303.15367,
   DOI: https://doi.org/10.1145/3564246.3585242. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2303_15367.CouponCollector
public import Papers.arxiv_2303_15367.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Local List-Colouring, Vu's Bound, Counting, and Free Energy

Formalization of the local list-colouring theorem, the neighbourhood-sparsity regularization lemma
and Vu-type list chromatic number bound, the colouring-count lower bound, and the Potts free-energy
lower bound from Sections 2.2, 2.3, and Appendix A of Hurley and Pirot, *Uniformly Random
Colourings of Sparse Graphs* (`arXiv:2303.15367v1`), under standard Lean axioms.

## Main declarations

- `local_list_coloring_card_ge`, `local_list_coloring_main`,
  `local_list_coloring_main_of_min_deg_pos`, `expectation_availCount_ge_of_delete`,
  `local_list_coloring_main_full_graph`: local list-colouring theorem and its full-graph version.
- `exists_regularization_preserving_neighborhoodEdgeCount`, `isChoosable_of_embedding`, `cor_vu`:
  regularization preserving neighbourhood edge counts and asymptotic Vu-type list-colouring bound.
- `coloring_count_lower_bound_exp_avg`, `coloring_count_lower_bound_lambertW`,
  `coloring_count_lower_bound`: lower bounds on the number of proper list-colourings.
- `relativeFreeEnergy_ge_one_sub`: asymptotic relative Potts free-energy lower bound
  `h(G, k) ≥ 1 - o_Δ(1)` for `Δ`-regular triangle-free graphs.

## Source correspondence

Corresponds to `HuPi23.tex` (`arXiv:2303.15367v1`):
- Section 2.2 (L487-494) and Appendix A (L1108-1172): `local_list_coloring_card_ge`,
  `local_list_coloring_main`, `local_list_coloring_main_of_min_deg_pos`,
  `local_list_coloring_main_full_graph`.
- Section 2.2 (L499-503) and Appendix A (L1277-1293):
  `exists_regularization_preserving_neighborhoodEdgeCount`, `cor_vu`.
- Section 2.3 (L530-537) and Appendix A (L1297-1324): `coloring_count_lower_bound_exp_avg`,
  `coloring_count_lower_bound_lambertW`, `coloring_count_lower_bound`.
- Section 2.3 (L565): `relativeFreeEnergy_ge_one_sub`.

## Formalization notes

In `coloring_count_lower_bound` (Section 2.3, L530-537; Appendix A, L1321), the final step
`W(deg(v) / ((d + 1) (ln ρ)^3)) ≤ ln (deg(v) / (d + 1))` requires
`deg(v) ≥ exp(1 / (ln ρ)^3) * (d + 1)` at every vertex `v`. We prove both the unconditional
exponential-average and Lambert-`W` lower bounds (`coloring_count_lower_bound_exp_avg`,
`coloring_count_lower_bound_lambertW`) for all finite graphs and the geometric-mean bound
(`coloring_count_lower_bound`) under this sharp minimum-degree condition.
-/

public section

open MeasureTheory ProbabilityTheory SimpleGraph Finset
open scoped ProbabilityTheory BigOperators

namespace Papers.arxiv_2303_15367

/-! ### Analytic Lambert-`W` and Logarithmic Helpers -/

section AnalyticLambertW

private lemma seven_fourths_lt_log_of_ge_six {ρ : ℝ} (hρ : 6 ≤ ρ) :
    (7 / 4 : ℝ) < Real.log ρ := by
  have h1 : Real.exp (7 / 4 : ℝ) < 6 := by
    have hexp7 : Real.exp (7 : ℝ) < (6 : ℝ) ^ 4 := by
      rw [show (7 : ℝ) = (7 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      have hpow := pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num : _ < (2.72 : ℝ)))
        (Real.exp_pos 1).le (by norm_num : 7 ≠ 0)
      linarith [show (2.72 : ℝ) ^ 7 < (6 : ℝ) ^ 4 by norm_num]
    have hpow4 : (Real.exp (7 / 4 : ℝ)) ^ 4 < (6 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul, show (4 : ℕ) * (7 / 4 : ℝ) = 7 by norm_num]; exact hexp7
    by_contra hge; push Not at hge
    exact not_lt.mpr (pow_le_pow_left₀ (by norm_num) hge 4) hpow4
  exact ((Real.lt_log_iff_exp_lt (by norm_num)).mpr h1).trans_le (Real.log_le_log (by norm_num) hρ)

private lemma lambertW_div_log_cube_le_log_sub_one {ρ : ℝ} (hρ : 6 ≤ ρ) :
    Real.lambertW (ρ / (Real.log ρ) ^ 3) ≤ Real.log ρ - 1 := by
  set u := Real.log ρ
  have hu : (7 / 4 : ℝ) < u := seven_fourths_lt_log_of_ge_six hρ
  have hρpos : 0 < ρ := by linarith
  rw [Real.lambertW_le_iff (le_trans (neg_nonpos.mpr (Real.exp_pos _).le) (by positivity))
    (by linarith), Real.exp_sub, Real.exp_log hρpos]
  have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hprod : Real.exp 1 ≤ u ^ 3 * (u - 1) := by
    have h1 := mul_le_mul (pow_le_pow_left₀ (by norm_num) hu.le 3) (by linarith : 7 / 4 - 1 ≤ u - 1)
      (by norm_num) (pow_nonneg (by linarith) 3)
    linarith [show (4 : ℝ) ≤ (7 / 4 : ℝ) ^ 3 * (7 / 4 - 1) by norm_num]
  rw [show (u - 1) * (ρ / Real.exp 1) = ρ * (u - 1) / Real.exp 1 by ring,
    div_le_div_iff₀ (pow_pos (by linarith) 3) (Real.exp_pos 1)]
  nlinarith

private lemma lambertW_div_le_log_sub_one {Δ d ℓ : ℝ} (hd : 0 ≤ d) (hΔ : 6 * (d + 1) ≤ Δ)
    (hℓ : (d + 1) * (Real.log (Δ / (d + 1))) ^ 3 ≤ ℓ) {x : ℝ} (hx0 : 0 ≤ x) (hxΔ : x ≤ Δ) :
    Real.lambertW (x / ℓ) ≤ Real.log (Δ / (d + 1)) - 1 := by
  set ρ := Δ / (d + 1); have hd1 : 0 < d + 1 := by linarith
  have hρ : 6 ≤ ρ := (le_div_iff₀ hd1).mpr hΔ
  have hu : (7 / 4 : ℝ) < Real.log ρ := seven_fourths_lt_log_of_ge_six hρ
  have hℓpos : 0 < ℓ := lt_of_lt_of_le (mul_pos hd1 (pow_pos (by linarith) 3)) hℓ
  have hdiv : x / ℓ ≤ ρ / (Real.log ρ) ^ 3 :=
    ((div_le_div_of_nonneg_right hxΔ hℓpos.le).trans
      (div_le_div_of_nonneg_left (by linarith) (mul_pos hd1 (pow_pos (by linarith) 3)) hℓ)).trans_eq
      (by dsimp [ρ]; rw [div_mul_eq_div_div])
  have hneg : -Real.exp (-1) ≤ 0 := neg_nonpos.mpr (Real.exp_pos _).le
  exact (Real.lambertW_monoOn (hneg.trans (div_nonneg hx0 hℓpos.le))
    (hneg.trans (div_nonneg (by linarith) (pow_nonneg (by linarith) 3))) hdiv).trans
    (lambertW_div_log_cube_le_log_sub_one hρ)

private lemma mul_exp_lambertW_eq_div {x ℓ : ℝ} (hx : 0 < x) (hℓ : 0 < ℓ) :
    ℓ * Real.exp (Real.lambertW (x / ℓ)) = x / Real.lambertW (x / ℓ) := by
  have hpos : 0 < x / ℓ := div_pos hx hℓ
  have hW : Real.lambertW (x / ℓ) ≠ 0 := (Real.lambertW_pos hpos).ne'
  rw [Real.exp_lambertW (le_trans (neg_nonpos.mpr (Real.exp_pos _).le) hpos.le) hW]
  field_simp [hℓ.ne', hW]

private lemma div_mul_exp_lambertW_eq {x ℓ : ℝ} (hx : 0 ≤ x) (hℓ : 0 < ℓ) :
    x / (ℓ * Real.exp (Real.lambertW (x / ℓ))) = Real.lambertW (x / ℓ) := by
  have hmul := Real.lambertW_mul_exp
    (le_trans (neg_nonpos.mpr (Real.exp_pos _).le) (div_nonneg hx hℓ.le))
  rw [div_eq_iff (mul_ne_zero hℓ.ne' (Real.exp_pos _).ne')]
  calc x = ℓ * (x / ℓ) := (mul_div_cancel₀ x hℓ.ne').symm
    _ = ℓ * (Real.lambertW (x / ℓ) * Real.exp (Real.lambertW (x / ℓ))) := by rw [hmul]
    _ = Real.lambertW (x / ℓ) * (ℓ * Real.exp (Real.lambertW (x / ℓ))) := by ring

private lemma short_term_le_inv_log_mul_exp_lambertW {Δ d ℓ x : ℝ} (hd : 0 ≤ d)
    (hΔ : 6 * (d + 1) ≤ Δ) (hℓ : (d + 1) * (Real.log (Δ / (d + 1))) ^ 3 ≤ ℓ)
    (hx0 : 0 ≤ x) (hxΔ : x ≤ Δ) :
    (d + 1) * (Real.log (Δ / (d + 1)) + 1) * x / ℓ ≤
      (1 / Real.log (Δ / (d + 1))) * (ℓ * Real.exp (Real.lambertW (x / ℓ))) := by
  set ρ := Δ / (d + 1); set u := Real.log ρ; have hd1 : 0 < d + 1 := by linarith
  have hu : (7 / 4 : ℝ) < u := seven_fourths_lt_log_of_ge_six ((le_div_iff₀ hd1).mpr hΔ)
  have hℓpos : 0 < ℓ := lt_of_lt_of_le (mul_pos hd1 (pow_pos (by linarith) 3)) hℓ
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp only [mul_zero, zero_div, Real.lambertW_zero, Real.exp_zero, mul_one]; positivity
  · rw [mul_exp_lambertW_eq_div hxpos hℓpos]
    have hWpos : 0 < Real.lambertW (x / ℓ) := Real.lambertW_pos (div_pos hxpos hℓpos)
    have hfrac1 : (d + 1) * (u + 1) * x / ℓ ≤ (u + 1) / u ^ 3 * x :=
      (div_le_div_of_nonneg_left (a := (d + 1) * (u + 1) * x)
        (mul_nonneg (mul_nonneg hd1.le (by linarith)) hxpos.le)
        (mul_pos hd1 (pow_pos (by linarith) 3)) hℓ).trans_eq
        (by field_simp [hd1.ne', (show u ≠ 0 by linarith)])
    have hfrac2 : (u + 1) / u ^ 3 ≤ 1 / (u * (u - 1)) := by
      rw [div_le_div_iff₀ (pow_pos (by linarith) 3) (mul_pos (by linarith) (by linarith))]
      nlinarith
    have hfrac3 : 1 / (u * (u - 1)) ≤ 1 / (u * Real.lambertW (x / ℓ)) :=
      one_div_le_one_div_of_le (mul_pos (by linarith) hWpos)
        (mul_le_mul_of_nonneg_left
          (lambertW_div_le_log_sub_one hd hΔ hℓ hxpos.le hxΔ) (by linarith))
    exact (hfrac1.trans (mul_le_mul_of_nonneg_right (hfrac2.trans hfrac3) hxpos.le)).trans_eq
      (by ring)

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at hsq; linarith

private lemma log_le_four_rpow_quarter {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 4 : ℝ))
  rw [Real.log_rpow hx] at h1; linarith

private lemma rpow_quarter_ge_192 {ρ : ℝ} (hρ : (192 : ℝ) ^ 4 ≤ ρ) :
    (192 : ℝ) ≤ ρ ^ (1 / 4 : ℝ) := by
  have h4 : ((192 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 192 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  simpa only [h4] using Real.rpow_le_rpow (by positivity) hρ (by norm_num : (0 : ℝ) ≤ 1 / 4)

private lemma lambertW_div_log_cube_ge_sub_eight_sqrt {ρ : ℝ} (hρ : (192 : ℝ) ^ 4 ≤ ρ) :
    Real.log ρ - 8 * Real.sqrt (Real.log ρ) ≤ Real.lambertW (ρ / (Real.log ρ) ^ 3) := by
  set u := Real.log ρ
  have hρpos : 0 < ρ := by linarith [show (0 : ℝ) < (192 : ℝ) ^ 4 by norm_num]
  have hu_pos : 0 < u := Real.log_pos (by linarith [show (1 : ℝ) < (192 : ℝ) ^ 4 by norm_num])
  have hu3_le : u ^ 3 ≤ 64 * ρ ^ (3 / 4 : ℝ) :=
    (pow_le_pow_left₀ hu_pos.le (log_le_four_rpow_quarter hρpos) 3).trans_eq (by
      rw [mul_pow, ← Real.rpow_natCast (ρ ^ (1 / 4 : ℝ)), ← Real.rpow_mul hρpos.le]; norm_num)
  have harg_ge : Real.exp 1 ≤ ρ / u ^ 3 := by
    have h64 : 192 * ρ ^ (3 / 4 : ℝ) ≤ ρ :=
      (mul_le_mul_of_nonneg_right (rpow_quarter_ge_192 hρ) (Real.rpow_nonneg hρpos.le _)).trans_eq
        (by rw [← Real.rpow_add hρpos]; norm_num)
    exact (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans
      ((le_div_iff₀ (pow_pos hu_pos 3)).mpr (by nlinarith))
  have hW := Real.log_sub_log_log_le_lambertW harg_ge
  have hlog_arg : Real.log (ρ / u ^ 3) = u - 3 * Real.log u := by
    rw [Real.log_div hρpos.ne' (pow_pos hu_pos 3).ne', Real.log_pow]; ring
  have hlog_pos : 0 < Real.log (ρ / u ^ 3) :=
    Real.log_pos (lt_of_lt_of_le (lt_trans (by norm_num) Real.exp_one_gt_d9) harg_ge)
  have hlog_le_u : Real.log (ρ / u ^ 3) ≤ u := by
    have hu1 : 1 ≤ u := by
      simpa using Real.log_le_log (Real.exp_pos 1)
        (by linarith [Real.exp_one_lt_d9, show (3 : ℝ) ≤ (192 : ℝ) ^ 4 by norm_num] :
          Real.exp 1 ≤ ρ)
    linarith [hlog_arg, Real.log_nonneg hu1]
  linarith [hW, hlog_arg, Real.log_le_log hlog_pos hlog_le_u, log_le_two_sqrt hu_pos]

end AnalyticLambertW

/-! ### Local List-Colouring Induction and Main Theorem (`thm:main`, Appendix A) -/

section LocalListColoring

private def induceUnivIso {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.induce ((Finset.univ : Finset V) : Set V) ≃g G where
  toFun := Subtype.val
  invFun v := ⟨v, mem_univ v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def induceEraseIso {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    {v : V} (hv : v ∈ S) :
    G.induce ((S.erase v : Finset V) : Set V) ≃g
      (G.induce (S : Set V)).induce ({(⟨v, hv⟩ : ↥(S : Set V))}ᶜ : Set ↥(S : Set V)) where
  toFun u := ⟨⟨u.1, Finset.mem_of_mem_erase u.2⟩,
    fun h ↦ (Finset.mem_erase.mp u.2).1 (congrArg Subtype.val h)⟩
  invFun u := ⟨u.1.1, Finset.mem_erase.mpr ⟨fun h ↦ u.2 (Subtype.ext h), u.1.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma card_listColoringSet_congr {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {L : V → Finset ℕ} {L' : W → Finset ℕ} (hL : ∀ v : V, L' (e v) = L v) :
    (listColoringSet G L).card = (listColoringSet H L').card := by
  classical
  refine Finset.card_bij (fun c _ w ↦ c (e.symm w)) ?_ (fun _ _ _ _ h ↦ by
      funext v; simpa using congrFun h (e v)) ?_
  · intro c hc; rw [mem_listColoringSet, SimpleGraph.isListColoring_iff] at hc ⊢
    refine ⟨fun w ↦ ?_, fun _ _ huw ↦ hc.2 (e.symm.map_rel_iff.mpr huw)⟩
    have := hc.1 (e.symm w); rwa [← hL (e.symm w), e.apply_symm_apply] at this
  · intro c hc; rw [mem_listColoringSet, SimpleGraph.isListColoring_iff] at hc
    exact ⟨fun v ↦ c (e v), mem_listColoringSet.mpr (SimpleGraph.isListColoring_iff.mpr
      ⟨fun v ↦ by rw [← hL v]; exact hc.1 (e v), fun _ _ huw ↦ hc.2 (e.map_rel_iff.mpr huw)⟩),
      by funext w; simp⟩

private lemma isListColorable_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {L : V → Finset ℕ} {L' : W → Finset ℕ} (hL : ∀ v : V, L' (e v) = L v) :
    G.IsListColorable L ↔ H.IsListColorable L' := by
  rw [SimpleGraph.isListColorable_iff, SimpleGraph.isListColorable_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨fun w ↦ c (e.symm w), SimpleGraph.isListColoring_iff.mpr ⟨fun w ↦ by
        have h1 := (SimpleGraph.isListColoring_iff.mp hc).1 (e.symm w)
        rwa [← hL (e.symm w), e.apply_symm_apply] at h1,
      fun _ _ huw ↦ (SimpleGraph.isListColoring_iff.mp hc).2 (e.symm.map_rel_iff.mpr huw)⟩⟩,
    fun ⟨c, hc⟩ ↦ ⟨fun v ↦ c (e v), SimpleGraph.isListColoring_iff.mpr
      ⟨fun v ↦ by rw [← hL v]; exact (SimpleGraph.isListColoring_iff.mp hc).1 _,
        fun _ _ huw ↦ (SimpleGraph.isListColoring_iff.mp hc).2 (e.map_rel_iff.mpr huw)⟩⟩⟩

private noncomputable def neighDegSum {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℝ :=
  let S' : Set V := (S.erase v : Finset V)
  let N : Finset ↥S' := Finset.univ.filter (fun u : ↥S' ↦ G.Adj v u.1)
  ∑ u : ↥(N : Set ↥S'), ((((G.induce S').induce (N : Set ↥S')).degree u : ℝ) + 1)

private lemma sum_induce_neighbor_deg_add_one_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℝ}
    (havg : HasNeighborhoodAvgDegreeAtMost G d) (S : Finset V) (v : V) :
    neighDegSum G S v ≤ (d + 1) * (G.degree v : ℝ) := by
  classical
  dsimp only [neighDegSum]
  set S' : Set V := ((S.erase v : Finset V) : Set V)
  set N : Finset ↥S' := Finset.univ.filter (fun u : ↥S' ↦ G.Adj v u.1)
  set HN := (G.induce S').induce (N : Set ↥S'); let GN := G.induce (G.neighborSet v)
  let emb : ↥(N : Set ↥S') → G.neighborSet v := fun u ↦ ⟨u.1.1, (mem_filter.mp u.2).2⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun x : G.neighborSet v ↦ x.1) h))
  have hdeg_le : ∀ u : ↥(N : Set ↥S'), HN.degree u ≤ GN.degree (emb u) := fun u ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card_of_injOn emb (fun w hw ↦ by
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw)
      (fun _ _ _ _ h ↦ hemb_inj h)
  have hsum_nat : ∑ u : ↥(N : Set ↥S'), (HN.degree u + 1) ≤
      ∑ x : G.neighborSet v, (GN.degree x + 1) :=
    ((Finset.sum_le_sum fun u _ ↦ Nat.add_le_add_right (hdeg_le u) 1).trans_eq
      (Finset.sum_image (f := fun x ↦ GN.degree x + 1) fun _ _ _ _ h ↦ hemb_inj h).symm).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
  have hsum_eq : ∑ x : G.neighborSet v, (GN.degree x + 1) =
      2 * neighborhoodEdgeCount G v + G.degree v := by
    rw [Finset.sum_add_distrib, SimpleGraph.sum_degrees_eq_twice_card_edges,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      SimpleGraph.card_neighborSet_eq_degree, neighborhoodEdgeCount_def,
      Nat.card_eq_fintype_card, SimpleGraph.edgeFinset, Set.toFinset_card]
  have hnatR : ∑ u : ↥(N : Set ↥S'), ((HN.degree u : ℝ) + 1) ≤
      2 * (neighborhoodEdgeCount G v : ℝ) + (G.degree v : ℝ) := by
    exact_mod_cast (hsum_eq ▸ hsum_nat)
  have havgv := hasNeighborhoodAvgDegreeAtMost_iff.mp havg v
  rw [vertexDegree_eq_degree] at havgv; linarith

private lemma tail_short_list_bound_list {W : Type*} [Finite W]
    (H : SimpleGraph W) (L : W → Finset ℕ) {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : 0 ≤ r)
    (hHcol : H.IsListColorable L) (u : W)
    (hcard : ℓ * ((listColoringSet (H.induce ({u}ᶜ : Set W)) (fun w ↦ L w.1)).card : ℝ) ≤
      ((listColoringSet H L).card : ℝ)) :
    (((listColoringSet H L).filter (fun σ ↦ (availCount H L σ u : ℝ) < r)).card : ℝ) /
        ((listColoringSet H L).card : ℝ) ≤ r / ℓ := by
  classical
  have hHpos : (0 : ℝ) < ((listColoringSet H L).card : ℝ) := by
    exact_mod_cast (listColoringSet_nonempty_iff.mpr hHcol).card_pos
  let Hu := H.induce ({u}ᶜ : Set W); let Lu : ({u}ᶜ : Set W) → Finset ℕ := fun w ↦ L w.1
  let F := (listColoringSet H L).filter (fun σ ↦ (availCount H L σ u : ℝ) < r)
  let resu : (W → ℕ) → (({u}ᶜ : Set W) → ℕ) := fun σ w ↦ σ w.1
  have hmapu : ∀ σ ∈ F, resu σ ∈ listColoringSet Hu Lu := fun σ hσ ↦ by
    rw [mem_filter, mem_listColoringSet, SimpleGraph.isListColoring_iff] at hσ
    exact mem_listColoringSet.mpr (SimpleGraph.isListColoring_iff.mpr
      ⟨fun w ↦ hσ.1.1 w.1, fun _ _ hab ↦ hσ.1.2 hab⟩)
  have hnum : (F.card : ℝ) ≤ r * ((listColoringSet Hu Lu).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise hmapu]; push_cast
    refine (Finset.sum_le_sum fun σ' _ ↦ ?_).trans
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
    by_cases hne : (F.filter (fun σ ↦ resu σ = σ')).Nonempty
    · obtain ⟨σ₀, hσ₀⟩ := hne; have hσ₀F := mem_filter.mp hσ₀
      have hlt : (availCountOn H L ({u}ᶜ : Set W) σ' u : ℝ) < r := by
        have heq := availColorsOn_compl_singleton H L σ₀ u
        dsimp [resu] at hσ₀F; rw [hσ₀F.2] at heq
        rw [availCountOn_def, heq, ← availCount_def]; exact (mem_filter.mp hσ₀F.1).2
      have hfib_le : (F.filter (fun σ ↦ resu σ = σ')).card ≤
          availCountOn H L ({u}ᶜ : Set W) σ' u := by
        rw [availCountOn_def]
        refine Finset.card_le_card_of_injOn (fun σ ↦ σ u) (fun σ hσ ↦ ?_) (fun σ₁ hσ₁ σ₂ hσ₂ h ↦ ?_)
        · rw [Finset.mem_coe, mem_filter, mem_filter, mem_listColoringSet,
            SimpleGraph.isListColoring_iff] at hσ
          exact mem_availColorsOn.mpr ⟨hσ.1.1.1 u, fun w hw ↦ by
            rw [← hσ.2]; exact (hσ.1.1.2 hw).symm⟩
        · rw [Finset.mem_coe, mem_filter] at hσ₁ hσ₂; funext w
          by_cases hw : w = u
          · exact hw ▸ h
          · exact (congrFun hσ₁.2 ⟨w, hw⟩).trans (congrFun hσ₂.2 ⟨w, hw⟩).symm
      exact le_trans (by exact_mod_cast hfib_le) hlt.le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; exact hr
  rw [div_le_div_iff₀ hHpos hℓ]; nlinarith

private lemma sum_fiber_list_split_eq {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (L : W → Finset ℕ) (N : Finset W)
    (σ₀ : ↥((Finset.univ \ N : Finset W) : Set W) → ℕ)
    (hσ₀ : σ₀ ∈ listColoringSet (H.induce ((Finset.univ \ N : Finset W) : Set W))
      (fun w ↦ L w.1))
    (f : (W → ℕ) → ℝ) (g : (↥(N : Set W) → ℕ) → ℝ)
    (hfg : ∀ σ ∈ listColoringSet H L,
      (fun w : ↥((Finset.univ \ N : Finset W) : Set W) ↦ σ w.1) = σ₀ →
        f σ = g (fun u : ↥(N : Set W) ↦ σ u.1)) :
    ∑ σ ∈ (listColoringSet H L).filter
        (fun σ ↦ (fun w : ↥((Finset.univ \ N : Finset W) : Set W) ↦ σ w.1) = σ₀), f σ =
      ∑ σ₁ ∈ listColoringSet (H.induce (N : Set W))
          (fun u ↦ availColorsOn H L ((Finset.univ \ N : Finset W) : Set W) σ₀ u.1), g σ₁ := by
  classical
  rw [mem_listColoringSet, SimpleGraph.isListColoring_iff] at hσ₀
  refine Finset.sum_bij (fun σ _ (u : ↥(N : Set W)) ↦ σ u.1) ?_ ?_ ?_
    (fun σ hσ ↦ hfg σ (mem_filter.mp hσ).1 (mem_filter.mp hσ).2)
  · intro σ hσ; rw [mem_filter, mem_listColoringSet, SimpleGraph.isListColoring_iff] at hσ
    exact mem_listColoringSet.mpr (SimpleGraph.isListColoring_iff.mpr
      ⟨fun u ↦ mem_availColorsOn.mpr
          ⟨hσ.1.1 u.1, fun w hw ↦ by rw [← hσ.2]; exact (hσ.1.2 hw).symm⟩,
        fun _ _ hab ↦ hσ.1.2 hab⟩)
  · intro σ₁ hσ₁ σ₂ hσ₂ heq; rw [mem_filter] at hσ₁ hσ₂; funext w
    by_cases hw : w ∈ N
    · exact congrFun heq ⟨w, hw⟩
    · exact (congrFun hσ₁.2 ⟨w, mem_sdiff.mpr ⟨mem_univ w, hw⟩⟩).trans
        (congrFun hσ₂.2 ⟨w, mem_sdiff.mpr ⟨mem_univ w, hw⟩⟩).symm
  · intro σ₁ hσ₁; rw [mem_listColoringSet, SimpleGraph.isListColoring_iff] at hσ₁
    refine ⟨fun w ↦ if hw : w ∈ N then σ₁ ⟨w, hw⟩
        else σ₀ ⟨w, mem_sdiff.mpr ⟨mem_univ w, hw⟩⟩, ?_, by funext u; simp⟩
    rw [mem_filter, mem_listColoringSet, SimpleGraph.isListColoring_iff]
    refine ⟨⟨fun w ↦ ?_, fun a b hab ↦ ?_⟩, by
      funext w; have hw : w.1 ∉ N := (mem_sdiff.mp w.2).2; simp [hw]⟩
    · by_cases hw : w ∈ N
      · simpa [hw] using (mem_availColorsOn.mp (hσ₁.1 ⟨w, hw⟩)).1
      · simpa [hw] using hσ₀.1 ⟨w, mem_sdiff.mpr ⟨mem_univ w, hw⟩⟩
    · by_cases ha : a ∈ N <;> by_cases hb : b ∈ N
      · simpa [ha, hb] using hσ₁.2 (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) hab
      · simpa [ha, hb] using ((mem_availColorsOn.mp (hσ₁.1 ⟨a, ha⟩)).2
            ⟨b, mem_sdiff.mpr ⟨mem_univ b, hb⟩⟩ hab).symm
      · simpa [ha, hb] using (mem_availColorsOn.mp (hσ₁.1 ⟨b, hb⟩)).2
            ⟨a, mem_sdiff.mpr ⟨mem_univ a, ha⟩⟩ hab.symm
      · simpa [ha, hb] using hσ₀.2 (u := ⟨a, mem_sdiff.mpr ⟨mem_univ a, ha⟩⟩)
          (v := ⟨b, mem_sdiff.mpr ⟨mem_univ b, hb⟩⟩) hab

private lemma local_list_coloring_step {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    {ℓ t₀ qv : ℝ} (hℓ : 0 < ℓ) (ht₀ : 0 < t₀) (hqv : 0 < qv)
    (S : Finset V) {v : V} (hv : v ∈ S)
    (hS'col : (G.induce ((S.erase v : Finset V) : Set V)).IsListColorable (fun u ↦ L u.1))
    (hS'card : ∀ u : ↥((S.erase v : Finset V) : Set V),
      ℓ * ((listColoringSet (G.induce (((S.erase v).erase u.1 : Finset V) : Set V))
          (fun w ↦ L w.1)).card : ℝ) ≤
        ((listColoringSet (G.induce ((S.erase v : Finset V) : Set V))
          (fun w ↦ L w.1)).card : ℝ))
    (hqv_le : qv ≤ ((L v).card : ℝ) - neighDegSum G S v * (t₀ + 1) / ℓ) :
    qv * Real.exp (-(1 + 1 / t₀) * ((G.induce (S : Set V)).degree ⟨v, hv⟩ : ℝ) / qv) *
        ((listColoringSet (G.induce ((S.erase v : Finset V) : Set V))
          (fun w ↦ L w.1)).card : ℝ) ≤
      ((listColoringSet (G.induce (S : Set V)) (fun w ↦ L w.1)).card : ℝ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let H := G.induce (S : Set V); let LS : ↥(S : Set V) → Finset ℕ := fun w ↦ L w.1
  let S' := S.erase v; let S'V : Set V := (S' : Set V)
  let H' := G.induce S'V; let L' : ↥S'V → Finset ℕ := fun w ↦ L w.1
  let cH' := listColoringSet H' L'
  have hH'pos : (0 : ℝ) < (cH'.card : ℝ) := by
    exact_mod_cast (listColoringSet_nonempty_iff.mpr hS'col).card_pos
  let N : Finset ↥S'V := Finset.univ.filter (fun u : ↥S'V ↦ G.Adj v u.1)
  let HN := H'.induce (N : Set ↥S'V)
  have hN_card : N.card = H.degree ⟨v, hv⟩ := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun u _ ↦ ⟨u.1, Finset.mem_of_mem_erase u.2⟩)
      (fun u hu ↦ by simpa [SimpleGraph.mem_neighborFinset, H] using (mem_filter.mp hu).2)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : ↥(S : Set V) ↦ x.1) h))
      (fun w hw ↦ by
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact ⟨⟨w.1, Finset.mem_erase.mpr ⟨(G.ne_of_adj hw).symm, w.2⟩⟩,
          mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩)
  let R : Finset ↥S'V := Finset.univ \ N
  let cR := listColoringSet (H'.induce (R : Set ↥S'V)) (fun w ↦ L' w.1)
  let resN : (↥S'V → ℕ) → (↥(R : Set ↥S'V) → ℕ) := fun σ w ↦ σ w.1
  let fib := fun σ₀ ↦ cH'.filter (fun σ ↦ resN σ = σ₀)
  have hmapsN : ∀ σ ∈ cH', resN σ ∈ cR := fun σ hσ ↦ by
    rw [mem_listColoringSet, SimpleGraph.isListColoring_iff] at hσ ⊢
    exact ⟨fun w ↦ hσ.1 w.1, fun _ _ hab ↦ hσ.2 hab⟩
  let Lσ₀ : (↥(R : Set ↥S'V) → ℕ) → ↥(N : Set ↥S'V) → Finset ℕ :=
    fun σ₀ u ↦ availColorsOn H' L' (R : Set ↥S'V) σ₀ u.1
  let C' : ℝ := (1 + 1 / t₀) * (N.card : ℝ); have hC'_nn : 0 ≤ C' := by positivity
  let X : (↥S'V → ℕ) → ℕ := fun σ ↦
    (Finset.univ.filter fun u : ↥(N : Set ↥S'V) ↦
      (availCount H' L' σ u.1 : ℝ) < ((HN.degree u : ℝ) + 1) * (t₀ + 1)).card
  have hexpX : (∑ σ ∈ cH', (X σ : ℝ)) / (cH'.card : ℝ) ≤
      neighDegSum G S v * (t₀ + 1) / ℓ := by
    rw [show neighDegSum G S v * (t₀ + 1) =
        ∑ u : ↥(N : Set ↥S'V), (((HN.degree u : ℝ) + 1) * (t₀ + 1)) by
          dsimp only [neighDegSum]; rw [Finset.sum_mul]]
    simp_rw [show ∀ σ, (X σ : ℝ) = ∑ u : ↥(N : Set ↥S'V),
      if (availCount H' L' σ u.1 : ℝ) < ((HN.degree u : ℝ) + 1) * (t₀ + 1) then (1 : ℝ) else 0 by
        intro σ; simp [X, Finset.sum_boole]]
    rw [Finset.sum_comm, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hcard_u : ℓ * ((listColoringSet (H'.induce ({u.1}ᶜ : Set ↥S'V))
        (fun w ↦ L' w.1)).card : ℝ) ≤ (cH'.card : ℝ) := by
      rw [← card_listColoringSet_congr (induceEraseIso G S' u.1.2)
        (L := fun w ↦ L w.1) (L' := fun w ↦ L' w.1) (fun _ ↦ rfl)]
      exact hS'card u.1
    simpa [cH', Finset.sum_boole] using tail_short_list_bound_list H' L' hℓ
      (mul_nonneg (by positivity) (by linarith)) hS'col u.1 hcard_u
  have hfib_bound : ∀ σ₀ ∈ cR,
      couponConvexFun C' (((L v).card : ℝ) - ((shortVertexSet HN (Lσ₀ σ₀) t₀).card : ℝ)) *
          ((fib σ₀).card : ℝ) ≤
        ∑ σ ∈ fib σ₀, (availCountOn G L S'V σ v : ℝ) := fun σ₀ hσ₀ ↦ by
    have hcard_eq : ((fib σ₀).card : ℝ) = ((listColoringSet HN (Lσ₀ σ₀)).card : ℝ) := by
      simpa [fib, cH', resN, Lσ₀, HN, R] using
        sum_fiber_list_split_eq H' L' N σ₀ hσ₀ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
    have hsum_eq : ∑ σ ∈ fib σ₀, (availCountOn G L S'V σ v : ℝ) =
        ∑ σ₁ ∈ listColoringSet HN (Lσ₀ σ₀), ((L v \ Finset.univ.image σ₁).card : ℝ) :=
      sum_fiber_list_split_eq H' L' N σ₀ hσ₀ _ _ fun σ _ _ ↦ by
        congr 1; rw [availCountOn_def]; congr 1; ext c
        simp only [mem_availColorsOn, mem_sdiff, mem_image, mem_univ, true_and, not_exists]
        exact and_congr Iff.rfl ⟨fun hc u ↦ hc u.1 (mem_filter.mp u.2).2,
          fun hc u hu ↦ hc ⟨u, mem_filter.mpr ⟨mem_univ u, hu⟩⟩⟩
    rw [hcard_eq, hsum_eq]
    by_cases hne : (listColoringSet HN (Lσ₀ σ₀)).Nonempty
    · have hpos₀ : (0 : ℝ) < ((listColoringSet HN (Lσ₀ σ₀)).card : ℝ) := by
        exact_mod_cast hne.card_pos
      have hdet := det_generalized_coupon_collector HN (Lσ₀ σ₀)
        (listColoringSet_nonempty_iff.mp hne) (L v) ht₀
      rw [show Fintype.card ↥(N : Set ↥S'V) = N.card by simp, uniformListColoringMeasure_def,
        Finset.integral_uniformOn_finset, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hpos₀] at hdet
      exact hdet
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  let w : (↥(R : Set ↥S'V) → ℕ) → ℝ := fun σ₀ ↦ ((fib σ₀).card : ℝ) / (cH'.card : ℝ)
  have hw1 : ∑ σ₀ ∈ cR, w σ₀ = 1 := by
    have htot : ∑ σ₀ ∈ cR, ((fib σ₀).card : ℝ) = (cH'.card : ℝ) := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise hmapsN).symm
    dsimp only [w]; rw [← Finset.sum_div, htot, div_self hH'pos.ne']
  have hshort_avg : ∑ σ₀ ∈ cR, w σ₀ * ((shortVertexSet HN (Lσ₀ σ₀) t₀).card : ℝ) ≤
      (∑ σ ∈ cH', (X σ : ℝ)) / (cH'.card : ℝ) := by
    dsimp only [w]; simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hH'pos.le
    rw [← Finset.sum_fiberwise_of_maps_to hmapsN]
    refine Finset.sum_le_sum fun σ₀ _ ↦ ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun σ hσ ↦ ?_; rw [mem_filter] at hσ
    exact_mod_cast Finset.card_le_card fun u hu ↦ by
      rw [mem_shortVertexSet] at hu; rw [mem_filter]
      refine ⟨mem_univ u, lt_of_le_of_lt ?_ hu⟩; rw [availCount_def]
      exact_mod_cast Finset.card_le_card fun c hc ↦ by
        rw [mem_availColors] at hc; rw [mem_availColorsOn]
        exact ⟨hc.1, fun w hw ↦ by rw [← hσ.2]; exact hc.2 w.1 hw⟩
  have havg_ge : qv ≤
      ∑ σ₀ ∈ cR, w σ₀ * (((L v).card : ℝ) - ((shortVertexSet HN (Lσ₀ σ₀) t₀).card : ℝ)) := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
    linarith [hshort_avg, hexpX, hqv_le]
  have hjensen := (convexOn_couponConvexFun hC'_nn).map_sum_le
    (fun _ _ ↦ by dsimp only [w]; positivity) hw1
    (p := fun σ₀ ↦ ((L v).card : ℝ) - ((shortVertexSet HN (Lσ₀ σ₀) t₀).card : ℝ))
    (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul] at hjensen
  have hcardH_eq : ((listColoringSet H LS).card : ℝ) =
      ∑ σ ∈ cH', (availCountOn G L S'V σ v : ℝ) := by
    let e := induceEraseIso G S hv
    have hnat : (listColoringSet H LS).card = ∑ σ ∈ cH', availCountOn G L S'V σ v := by
      rw [card_listColoringSet_eq_sum_delete H LS ⟨v, hv⟩]; symm
      refine Finset.sum_bij (fun σ _ u ↦ σ (e.symm u)) ?_
        (fun _ _ _ _ h ↦ by funext u; have := congrFun h (e u); rwa [e.symm_apply_apply] at this)
        ?_ ?_
      · intro σ hσ; rw [mem_listColoringSet, SimpleGraph.isListColoring_iff] at hσ ⊢
        exact ⟨fun u ↦ hσ.1 (e.symm u), fun _ _ huw ↦ hσ.2 (e.symm.map_rel_iff.mpr huw)⟩
      · intro τ hτ; rw [mem_listColoringSet, SimpleGraph.isListColoring_iff] at hτ
        exact ⟨fun u ↦ τ (e u), mem_listColoringSet.mpr (SimpleGraph.isListColoring_iff.mpr
          ⟨fun u ↦ hτ.1 (e u), fun _ _ huw ↦ hτ.2 (e.map_rel_iff.mpr huw)⟩),
          by funext u; exact congrArg τ (e.apply_symm_apply u)⟩
      · intro σ _; rw [availCountOn_def, availCountOn_def]; congr 1; ext c
        simp only [mem_availColorsOn]
        exact and_congr Iff.rfl
          ⟨fun hc u hu ↦ hc (e.symm u) hu,
            fun hc u hu ↦ by have := hc (e u) hu; rwa [e.symm_apply_apply] at this⟩
    exact_mod_cast hnat
  refine (le_div_iff₀ hH'pos).mp ?_
  calc qv * Real.exp (-(1 + 1 / t₀) * (H.degree ⟨v, hv⟩ : ℝ) / qv)
      = couponConvexFun C' qv := by
        rw [couponConvexFun_of_pos hqv]; dsimp [C']; rw [hN_card]; congr 2; ring
    _ ≤ couponConvexFun C'
          (∑ σ₀ ∈ cR, w σ₀ * (((L v).card : ℝ) - ((shortVertexSet HN (Lσ₀ σ₀) t₀).card : ℝ))) :=
        monotone_couponConvexFun hC'_nn havg_ge
    _ ≤ ∑ σ₀ ∈ cR, w σ₀ *
          couponConvexFun C' (((L v).card : ℝ) - ((shortVertexSet HN (Lσ₀ σ₀) t₀).card : ℝ)) :=
        hjensen
    _ ≤ ∑ σ₀ ∈ cR, (∑ σ ∈ fib σ₀, (availCountOn G L S'V σ v : ℝ)) / (cH'.card : ℝ) :=
        Finset.sum_le_sum fun σ₀ hσ₀ ↦ by
          dsimp only [w]; rw [div_mul_eq_mul_div, mul_comm]
          exact div_le_div_of_nonneg_right (hfib_bound σ₀ hσ₀) hH'pos.le
    _ = ((listColoringSet H LS).card : ℝ) / (cH'.card : ℝ) := by
        rw [← Finset.sum_div, Finset.sum_fiberwise_of_maps_to hmapsN, hcardH_eq]

private lemma local_list_coloring_induce_card_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} {d ℓ : ℝ} (hd : 0 ≤ d)
    (hdeg : ∀ v : V, G.degree v ≤ Δ) (havg : HasNeighborhoodAvgDegreeAtMost G d)
    (hdΔ : d ≤ (Δ : ℝ) / 6 - 1) (hℓ : (d + 1) * (Real.log ((Δ : ℝ) / (d + 1))) ^ 3 ≤ ℓ)
    {L : V → Finset ℕ}
    (hL : ∀ v : V,
      (1 + 2 / Real.log ((Δ : ℝ) / (d + 1))) *
          (ℓ * Real.exp (Real.lambertW ((G.degree v : ℝ) / ℓ))) ≤ ((L v).card : ℝ)) :
    ∀ S : Finset V,
      (G.induce (S : Set V)).IsListColorable (fun u ↦ L u.1) ∧
      ∀ v : ↥(S : Set V),
        ℓ * ((listColoringSet (G.induce ((S.erase v.1 : Finset V) : Set V))
            (fun u ↦ L u.1)).card : ℝ) ≤
          ((listColoringSet (G.induce (S : Set V)) (fun u ↦ L u.1)).card : ℝ) := by
  classical
  set ρ := (Δ : ℝ) / (d + 1); set u := Real.log ρ
  have hd1 : 0 < d + 1 := by linarith
  have hΔ6 : 6 * (d + 1) ≤ (Δ : ℝ) := by linarith
  have hu_pos : 0 < u := by linarith [seven_fourths_lt_log_of_ge_six ((le_div_iff₀ hd1).mpr hΔ6)]
  have hℓpos : 0 < ℓ := lt_of_lt_of_le (mul_pos hd1 (pow_pos hu_pos 3)) hℓ
  intro S
  induction hn : S.card generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hn; subst hS
    exact ⟨⟨fun v ↦ absurd v.2 (Finset.notMem_empty _), fun v ↦ absurd v.2 (Finset.notMem_empty _),
      fun {a} ↦ absurd a.2 (Finset.notMem_empty _)⟩, fun v ↦ absurd v.2 (Finset.notMem_empty _)⟩
  | succ n ih =>
    have hstep : ∀ v : ↥(S : Set V),
        (G.induce ((S.erase v.1 : Finset V) : Set V)).IsListColorable (fun w ↦ L w.1) ∧
        ℓ * ((listColoringSet (G.induce ((S.erase v.1 : Finset V) : Set V))
            (fun w ↦ L w.1)).card : ℝ) ≤
          ((listColoringSet (G.induce (S : Set V)) (fun w ↦ L w.1)).card : ℝ) := fun v ↦ by
      obtain ⟨hS'col, hS'card⟩ := ih (S.erase v.1) (by rw [Finset.card_erase_of_mem v.2, hn]; simp)
      let qv : ℝ := (1 + 1 / u) * (ℓ * Real.exp (Real.lambertW ((G.degree v.1 : ℝ) / ℓ)))
      have hqv_pos : 0 < qv := mul_pos (by positivity) (mul_pos hℓpos (Real.exp_pos _))
      have hsum_short : neighDegSum G S v.1 * (u + 1) / ℓ ≤
          (1 / u) * (ℓ * Real.exp (Real.lambertW ((G.degree v.1 : ℝ) / ℓ))) :=
        (div_le_div_of_nonneg_right
          ((mul_le_mul_of_nonneg_right (sum_induce_neighbor_deg_add_one_le G havg S v.1)
            (by linarith)).trans_eq (by ring)) hℓpos.le).trans
          (short_term_le_inv_log_mul_exp_lambertW hd hΔ6 hℓ (Nat.cast_nonneg _)
            (by exact_mod_cast hdeg v.1))
      have hloc := local_list_coloring_step G L hℓpos hu_pos hqv_pos S v.2 hS'col hS'card (by
        linarith [hL v.1, show (1 + 2 / u) * (ℓ * Real.exp (Real.lambertW ((G.degree v.1 : ℝ) / ℓ)))
          = qv + (1 / u) * (ℓ * Real.exp (Real.lambertW ((G.degree v.1 : ℝ) / ℓ))) by
            dsimp [qv]; ring])
      have hdegH : ((G.induce (S : Set V)).degree v : ℝ) ≤ (G.degree v.1 : ℝ) := by
        exact_mod_cast (show (G.induce (S : Set V)).degree v ≤ G.degree v.1 by
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_le_card_of_injOn Subtype.val
            (fun w hw ↦ by simpa [SimpleGraph.mem_neighborFinset] using hw)
            (fun _ _ _ _ h ↦ Subtype.ext h))
      have hqv_exp : ℓ ≤ qv *
          Real.exp (-(1 + 1 / u) * ((G.induce (S : Set V)).degree v : ℝ) / qv) := by
        have harg : -Real.lambertW ((G.degree v.1 : ℝ) / ℓ) ≤
            -(1 + 1 / u) * ((G.induce (S : Set V)).degree v : ℝ) / qv := by
          have h1 := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdegH (by positivity : (0 : ℝ) ≤ 1 + 1 / u)) hqv_pos.le
          have h2 : (1 + 1 / u) * (G.degree v.1 : ℝ) / qv =
              Real.lambertW ((G.degree v.1 : ℝ) / ℓ) := by
            dsimp [qv]; rw [mul_div_mul_left _ _ (by positivity : (1 + 1 / u : ℝ) ≠ 0)]
            exact div_mul_exp_lambertW_eq (Nat.cast_nonneg _) hℓpos
          linarith [show -(1 + 1 / u) * ((G.induce (S : Set V)).degree v : ℝ) / qv =
            -((1 + 1 / u) * ((G.induce (S : Set V)).degree v : ℝ) / qv) by ring]
        calc ℓ ≤ (1 + 1 / u) * ℓ :=
              le_mul_of_one_le_left hℓpos.le (by linarith [div_nonneg zero_le_one hu_pos.le])
          _ = qv * Real.exp (-Real.lambertW ((G.degree v.1 : ℝ) / ℓ)) := by
              dsimp [qv]
              rw [mul_assoc, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          _ ≤ qv * Real.exp (-(1 + 1 / u) * ((G.induce (S : Set V)).degree v : ℝ) / qv) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hqv_pos.le
      exact ⟨hS'col, (mul_le_mul_of_nonneg_right hqv_exp (Nat.cast_nonneg _)).trans hloc⟩
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨hS'col, hS'le⟩ := hstep ⟨v₀, hv₀⟩
    have hS'pos : (0 : ℝ) < ((listColoringSet (G.induce ((S.erase v₀ : Finset V) : Set V))
        (fun w ↦ L w.1)).card : ℝ) := by
      exact_mod_cast (listColoringSet_nonempty_iff.mpr hS'col).card_pos
    have hSpos : (0 : ℝ) < ((listColoringSet (G.induce (S : Set V)) (fun w ↦ L w.1)).card : ℝ) :=
      lt_of_lt_of_le (mul_pos hℓpos hS'pos) hS'le
    exact ⟨listColoringSet_nonempty_iff.mp (Finset.card_pos.mp (by exact_mod_cast hSpos)),
      fun v ↦ (hstep v).2⟩

/-- Quantitative counting form of the local list-colouring theorem (`thm:main`, Appendix A):
using the continuous extension `ℓ * exp (W(deg(v) / ℓ))` of `deg(v) / W(deg(v) / ℓ)`, every
finite graph `G` of maximum degree at most `Δ` with neighbourhood average degree at most
`d ≤ Δ / 6 - 1` is `L`-colourable and satisfies `|C_L(G)| ≥ ℓ * |C_L(G \ {v})|` for every `v`. -/
theorem local_list_coloring_card_ge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} {d ℓ : ℝ} (hd : 0 ≤ d) (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (havg : HasNeighborhoodAvgDegreeAtMost G d) (hdΔ : d ≤ (Δ : ℝ) / 6 - 1)
    (hℓ : (d + 1) * (Real.log ((Δ : ℝ) / (d + 1))) ^ 3 ≤ ℓ) {L : V → Finset ℕ}
    (hL : ∀ v : V,
      (1 + 2 / Real.log ((Δ : ℝ) / (d + 1))) *
          (ℓ * Real.exp (Real.lambertW ((G.degree v : ℝ) / ℓ))) ≤ ((L v).card : ℝ)) :
    G.IsListColorable L ∧
      ∀ v : V,
        ℓ * ((listColoringSet (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1)).card : ℝ) ≤
          ((listColoringSet G L).card : ℝ) := by
  classical
  obtain ⟨hcolU, hcardU⟩ := local_list_coloring_induce_card_ge G hd hdeg havg hdΔ hℓ hL Finset.univ
  refine ⟨(isListColorable_congr (induceUnivIso G) (fun _ ↦ rfl)).mp hcolU, fun v ↦ ?_⟩
  let ev : G.induce (((Finset.univ : Finset V).erase v : Finset V) : Set V) ≃g
      G.induce ({v}ᶜ : Set V) :=
    { toFun := fun u ↦ ⟨u.1, (Finset.mem_erase.mp u.2).1⟩,
      invFun := fun u ↦ ⟨u.1, Finset.mem_erase.mpr ⟨u.2, mem_univ u.1⟩⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  rw [← card_listColoringSet_congr (induceUnivIso G) (L := fun u ↦ L u.1) (L' := L) (fun _ ↦ rfl),
    ← card_listColoringSet_congr ev (L := fun u ↦ L u.1) (L' := fun u ↦ L u.1) (fun _ ↦ rfl)]
  exact hcardU ⟨v, mem_univ v⟩

/-- Local list-colouring theorem (`thm:main`, Section 2.2 and Appendix A), stated using the
continuous extension `ℓ * exp (W(deg(v) / ℓ))` of `deg(v) / W(deg(v) / ℓ)` so that it holds for
all finite graphs including isolated vertices. -/
theorem local_list_coloring_main {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} {d ℓ : ℝ} (hd : 0 ≤ d) (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (havg : HasNeighborhoodAvgDegreeAtMost G d) (hdΔ : d ≤ (Δ : ℝ) / 6 - 1)
    (hℓ : (d + 1) * (Real.log ((Δ : ℝ) / (d + 1))) ^ 3 ≤ ℓ) {L : V → Finset ℕ}
    (hL : ∀ v : V,
      (1 + 2 / Real.log ((Δ : ℝ) / (d + 1))) *
          (ℓ * Real.exp (Real.lambertW ((G.degree v : ℝ) / ℓ))) ≤ ((L v).card : ℝ)) :
    G.IsListColorable L ∧
      ∀ v : V, ℓ ≤
        ∫ σ, (availCountOn G L ({v}ᶜ : Set V) σ v : ℝ)
          ∂(uniformListColoringMeasure (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1)) := by
  obtain ⟨hcol, hcard⟩ := local_list_coloring_card_ge G hd hdeg havg hdΔ hℓ hL
  refine ⟨hcol, fun v ↦ ?_⟩
  rw [expectation_availCountOn_eq_div]
  obtain ⟨c, hc⟩ := SimpleGraph.isListColorable_iff.mp hcol
  have hdel : (G.induce ({v}ᶜ : Set V)).IsListColorable (fun u ↦ L u.1) :=
    ⟨fun u ↦ c u.1, SimpleGraph.isListColoring_iff.mpr
      ⟨fun u ↦ (SimpleGraph.isListColoring_iff.mp hc).1 u.1,
        fun _ _ huw ↦ (SimpleGraph.isListColoring_iff.mp hc).2 huw⟩⟩
  have hpos : (0 : ℝ) <
      ((listColoringSet (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1)).card : ℝ) := by
    exact_mod_cast (listColoringSet_nonempty_iff.mpr hdel).card_pos
  exact (le_div_iff₀ hpos).mpr (hcard v)

/-- Local list-colouring theorem (`thm:main`, Section 2.2) with the exact paper formula
`(1 + 2 / ln ρ) * (deg(v) / W(deg(v) / ℓ))` when every vertex has positive degree. -/
theorem local_list_coloring_main_of_min_deg_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} {d ℓ : ℝ} (hd : 0 ≤ d) (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (hmin : ∀ v : V, 1 ≤ G.degree v) (havg : HasNeighborhoodAvgDegreeAtMost G d)
    (hdΔ : d ≤ (Δ : ℝ) / 6 - 1) (hℓ : (d + 1) * (Real.log ((Δ : ℝ) / (d + 1))) ^ 3 ≤ ℓ)
    {L : V → Finset ℕ}
    (hL : ∀ v : V,
      (1 + 2 / Real.log ((Δ : ℝ) / (d + 1))) *
          ((G.degree v : ℝ) / Real.lambertW ((G.degree v : ℝ) / ℓ)) ≤ ((L v).card : ℝ)) :
    G.IsListColorable L ∧
      ∀ v : V, ℓ ≤
        ∫ σ, (availCountOn G L ({v}ᶜ : Set V) σ v : ℝ)
          ∂(uniformListColoringMeasure (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1)) := by
  have hd1 : 0 < d + 1 := by linarith
  have hΔ6 : 6 * (d + 1) ≤ (Δ : ℝ) := by linarith
  have hu := seven_fourths_lt_log_of_ge_six ((le_div_iff₀ hd1).mpr hΔ6)
  have hℓpos : 0 < ℓ := lt_of_lt_of_le (mul_pos hd1 (pow_pos (by linarith) 3)) hℓ
  refine local_list_coloring_main G hd hdeg havg hdΔ hℓ fun v ↦ ?_
  have hvpos : (0 : ℝ) < (G.degree v : ℝ) := by
    exact_mod_cast (show 0 < G.degree v by have := hmin v; omega)
  rw [mul_exp_lambertW_eq_div hvpos hℓpos]; exact hL v

/-- Size-biasing inequality for list-colourings: for a uniformly random proper `L`-colouring `τ`
of `G` and `σ` of `G \ {v}`, `E[ℓ_τ(v)] ≥ E[ℓ_σ(v)]` by Cauchy-Schwarz. -/
theorem expectation_availCount_ge_of_delete {V : Type*} [Finite V] (G : SimpleGraph V)
    (L : V → Finset ℕ) (v : V) (hcol : G.IsListColorable L) :
    ∫ σ, (availCountOn G L ({v}ᶜ : Set V) σ v : ℝ)
        ∂(uniformListColoringMeasure (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1)) ≤
      ∫ τ, (availCount G L τ v : ℝ) ∂(uniformListColoringMeasure G L) := by
  classical
  let H := G.induce ({v}ᶜ : Set V); let L' : ({v}ᶜ : Set V) → Finset ℕ := fun u ↦ L u.1
  let restrict : (V → ℕ) → (({v}ᶜ : Set V) → ℕ) := fun c u ↦ c u.1
  have hmaps : ∀ c ∈ listColoringSet G L, restrict c ∈ listColoringSet H L' := fun c hc ↦ by
    rw [mem_listColoringSet, SimpleGraph.isListColoring_iff] at hc ⊢
    exact ⟨fun u ↦ hc.1 u.1, fun _ _ huw ↦ hc.2 huw⟩
  have hsum_sq : ∑ τ ∈ listColoringSet G L, (availCount G L τ v : ℝ) =
      ∑ σ ∈ listColoringSet H L', ((availCountOn G L ({v}ᶜ : Set V) σ v : ℝ) ^ 2) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hconst : ∀ τ ∈ (listColoringSet G L).filter (fun c ↦ restrict c = σ),
        (availCount G L τ v : ℝ) = (availCountOn G L ({v}ᶜ : Set V) σ v : ℝ) := fun τ hτ ↦ by
      rw [mem_filter] at hτ
      rw [availCount_def, availCountOn_def, ← hτ.2, availColorsOn_compl_singleton]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rw [mem_listColoringSet, SimpleGraph.isListColoring_iff] at hσ
    have hfib : ((listColoringSet G L).filter (fun c ↦ restrict c = σ)).card =
        availCountOn G L ({v}ᶜ : Set V) σ v := by
      rw [availCountOn_def]; refine Finset.card_bij (fun c _ ↦ c v) ?_ ?_ ?_
      · intro c hc; rw [mem_filter, mem_listColoringSet, SimpleGraph.isListColoring_iff] at hc
        exact mem_availColorsOn.mpr ⟨hc.1.1 v, fun u hu ↦ by rw [← hc.2]; exact (hc.1.2 hu).symm⟩
      · intro c₁ hc₁ c₂ hc₂ heq; rw [mem_filter] at hc₁ hc₂; funext w
        by_cases hw : w = v
        · exact hw ▸ heq
        · exact (congrFun hc₁.2 ⟨w, hw⟩).trans (congrFun hc₂.2 ⟨w, hw⟩).symm
      · intro x hx; rw [mem_availColorsOn] at hx
        refine ⟨fun w ↦ if hw : w = v then x else σ ⟨w, hw⟩, ?_, by simp⟩
        rw [mem_filter, mem_listColoringSet, SimpleGraph.isListColoring_iff]
        refine ⟨⟨fun w ↦ ?_, fun u w huw ↦ ?_⟩, by
          funext u; have hu : u.1 ≠ v := u.2; simp [restrict, hu]⟩
        · by_cases hw : w = v
          · simpa [hw] using hx.1
          · simpa [hw] using hσ.1 ⟨w, hw⟩
        · by_cases hu : u = v <;> by_cases hw : w = v
          · exact (G.ne_of_adj huw (hu.trans hw.symm)).elim
          · simp only [hu, hw, ↓reduceDIte]; exact (hx.2 ⟨w, hw⟩ (hu ▸ huw)).symm
          · simp only [hu, hw, ↓reduceDIte]; exact hx.2 ⟨u, hu⟩ (hw ▸ huw.symm)
          · simp only [hu, hw, ↓reduceDIte]; exact hσ.2 (u := ⟨u, hu⟩) (v := ⟨w, hw⟩) huw
    rw [hfib, sq]
  have hGpos : (0 : ℝ) < ((listColoringSet G L).card : ℝ) := by
    exact_mod_cast (listColoringSet_nonempty_iff.mpr hcol).card_pos
  have hHpos : (0 : ℝ) < ((listColoringSet H L').card : ℝ) := by
    obtain ⟨c, hc⟩ := listColoringSet_nonempty_iff.mpr hcol
    have hHne : (listColoringSet H L').Nonempty := ⟨restrict c, hmaps c hc⟩
    exact_mod_cast hHne.card_pos
  rw [uniformListColoringMeasure_def, uniformListColoringMeasure_def,
    Finset.integral_uniformOn_finset, Finset.integral_uniformOn_finset, smul_eq_mul, smul_eq_mul,
    ← div_eq_inv_mul, ← div_eq_inv_mul, hsum_sq, div_le_div_iff₀ hHpos hGpos]
  have hcardG : ((listColoringSet G L).card : ℝ) =
      ∑ σ ∈ listColoringSet H L', (availCountOn G L ({v}ᶜ : Set V) σ v : ℝ) := by
    exact_mod_cast card_listColoringSet_eq_sum_delete G L v
  rw [hcardG, ← sq]
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (listColoringSet H L')
    (fun σ ↦ (availCountOn G L ({v}ᶜ : Set V) σ v : ℝ)) (fun _ ↦ (1 : ℝ))

/-- Full-graph version of the local list-colouring theorem (Section 2.2 remark): under the
hypotheses of `local_list_coloring_main`, a uniformly random proper `L`-colouring `τ` of `G`
satisfies `E[ℓ_τ(v)] ≥ ℓ` for every vertex `v`. -/
theorem local_list_coloring_main_full_graph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} {d ℓ : ℝ} (hd : 0 ≤ d) (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (havg : HasNeighborhoodAvgDegreeAtMost G d) (hdΔ : d ≤ (Δ : ℝ) / 6 - 1)
    (hℓ : (d + 1) * (Real.log ((Δ : ℝ) / (d + 1))) ^ 3 ≤ ℓ) {L : V → Finset ℕ}
    (hL : ∀ v : V,
      (1 + 2 / Real.log ((Δ : ℝ) / (d + 1))) *
          (ℓ * Real.exp (Real.lambertW ((G.degree v : ℝ) / ℓ))) ≤ ((L v).card : ℝ)) :
    G.IsListColorable L ∧
      ∀ v : V, ℓ ≤
        ∫ τ, (availCount G L τ v : ℝ) ∂(uniformListColoringMeasure G L) := by
  obtain ⟨hcol, hdel⟩ := local_list_coloring_main G hd hdeg havg hdΔ hℓ hL
  exact ⟨hcol, fun v ↦ (hdel v).trans (expectation_availCount_ge_of_delete G L v hcol)⟩

end LocalListColoring

/-! ### Regularization Preserving Neighbourhood Edge Counts and Corollary `cor:vu` -/

section RegularizationAndVu

universe u

private def regularizeStep {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) : SimpleGraph (Bool × V) where
  Adj p q := (p.1 = q.1 ∧ G.Adj p.2 q.2) ∨ (p.1 ≠ q.1 ∧ p.2 = q.2 ∧ G.degree p.2 < Δ)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hb, ha⟩ ↦ Or.inl ⟨hb.symm, ha.symm⟩)
    (fun ⟨hb, hv, hd⟩ ↦ Or.inr ⟨hb.symm, hv.symm, hv ▸ hd⟩)⟩
  loopless := ⟨fun p h ↦ h.elim (fun ⟨_, ha⟩ ↦ G.loopless.irrefl p.2 ha)
    (fun ⟨hb, _, _⟩ ↦ hb rfl)⟩

private def regularizeStep_embedding {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Δ : ℕ) : G ↪g regularizeStep G Δ where
  toFun v := (false, v)
  inj' _ _ h := congrArg Prod.snd h
  map_rel_iff' := fun {u v} ↦ by
    change ((false = false ∧ G.Adj u v) ∨ (false ≠ false ∧ u = v ∧ G.degree u < Δ)) ↔ G.Adj u v
    simp

private lemma regularizeStep_degree {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Δ : ℕ) [DecidableRel (regularizeStep G Δ).Adj] (p : Bool × V) :
    (regularizeStep G Δ).degree p =
      if G.degree p.2 < Δ then G.degree p.2 + 1 else G.degree p.2 := by
  classical
  let s₁ : Finset (Bool × V) := (G.neighborFinset p.2).map
    ⟨fun u ↦ (p.1, u), fun _ _ h ↦ congrArg Prod.snd h⟩
  let s₂ : Finset (Bool × V) := if G.degree p.2 < Δ then {(!p.1, p.2)} else ∅
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hq₁
    by_cases hlt : G.degree p.2 < Δ
    · simp only [s₂, hlt, ↓reduceIte, mem_singleton] at hq₂; cases hb : p.1 <;> simp [hb] at hq₂
    · simp [s₂, hlt] at hq₂
  have hnb : (regularizeStep G Δ).neighborFinset p = s₁ ∪ s₂ := by
    ext q; rw [SimpleGraph.mem_neighborFinset, Finset.mem_union]
    change ((p.1 = q.1 ∧ G.Adj p.2 q.2) ∨ (p.1 ≠ q.1 ∧ p.2 = q.2 ∧ G.degree p.2 < Δ)) ↔
      q ∈ s₁ ∨ q ∈ s₂
    constructor
    · rintro (⟨hb, hadj⟩ | ⟨hb, hv, hlt⟩)
      · exact Or.inl (Finset.mem_map.mpr
          ⟨q.2, (SimpleGraph.mem_neighborFinset G p.2 q.2).mpr hadj, Prod.ext hb rfl⟩)
      · right; simp only [s₂, hlt, ↓reduceIte, mem_singleton]
        exact Prod.ext (by cases hb₁ : p.1 <;> cases hb₂ : q.1 <;> simp_all) hv.symm
    · rintro (hq₁ | hq₂)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hq₁
        exact Or.inl ⟨rfl, (SimpleGraph.mem_neighborFinset G p.2 u).mp hu⟩
      · by_cases hlt : G.degree p.2 < Δ
        · simp only [s₂, hlt, ↓reduceIte, mem_singleton] at hq₂; subst hq₂
          exact Or.inr ⟨by cases p.1 <;> simp, rfl, hlt⟩
        · simp [s₂, hlt] at hq₂
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
  split_ifs <;> simp [s₂, *]

private lemma regularizeStep_neighborhoodEdgeCount {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Δ : ℕ) (p : Bool × V) :
    neighborhoodEdgeCount (regularizeStep G Δ) p = neighborhoodEdgeCount G p.2 := by
  classical
  let G' := regularizeStep G Δ
  let N := G.neighborSet p.2; let N' := G'.neighborSet p
  let f : N → N' := fun u ↦ ⟨(p.1, u.1), Or.inl ⟨rfl, u.2⟩⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦ Subtype.ext (congrArg (fun x : N' ↦ x.1.2) h)
  have hbij : Function.Bijective (fun e : (G.induce N).edgeSet ↦
      (⟨Sym2.map f e.1, by
        rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u w => exact Or.inl ⟨rfl, he⟩⟩ :
        (G'.induce N').edgeSet)) := by
    refine ⟨fun _ _ h ↦ Subtype.ext (Sym2.map.injective hf_inj (congrArg Subtype.val h)), ?_⟩
    rintro ⟨e, he⟩; induction e using Sym2.ind with
    | _ x y =>
      have hfirst : ∀ z w : N', G'.Adj z.1 w.1 → z.1.1 = p.1 := fun z w hzw ↦ by
        by_contra hne
        have hz_eq : z.1 = (!p.1, p.2) := by
          rcases z.2 with ⟨hb, _⟩ | ⟨hb, hv, _⟩
          · exact (hne hb.symm).elim
          · exact Prod.ext (by cases hb₁ : p.1 <;> cases hb₂ : z.1.1 <;> simp_all) hv.symm
        rw [hz_eq] at hzw
        rcases hzw with ⟨hb, hadj⟩ | ⟨_, hv, _⟩
        · rcases w.2 with ⟨hbw, _⟩ | ⟨_, hvw, _⟩
          · rw [← hb] at hbw; cases p.1 <;> simp at hbw
          · exact G.ne_of_adj hadj hvw
        · rcases w.2 with ⟨_, hadj⟩ | ⟨hbw, _, _⟩
          · exact G.loopless.irrefl p.2 (hv ▸ hadj)
          · cases hb₁ : p.1 <;> cases hb₂ : w.1.1 <;> simp_all
      have hx1 := hfirst x y he; have hy1 := hfirst y x he.symm
      have hxN : G.Adj p.2 x.1.2 := x.2.elim (fun h ↦ h.2) (fun h ↦ (h.1 hx1.symm).elim)
      have hyN : G.Adj p.2 y.1.2 := y.2.elim (fun h ↦ h.2) (fun h ↦ (h.1 hy1.symm).elim)
      have hxyG : G.Adj x.1.2 y.1.2 :=
        he.elim (fun h ↦ h.2) (fun h ↦ (h.1 (hx1.trans hy1.symm)).elim)
      refine ⟨⟨s(⟨x.1.2, hxN⟩, ⟨y.1.2, hyN⟩), hxyG⟩, Subtype.ext ?_⟩
      change s(f ⟨x.1.2, hxN⟩, f ⟨y.1.2, hyN⟩) = s(x, y)
      congr 1 <;> [exact Subtype.ext (Prod.ext hx1.symm rfl);
        exact Subtype.ext (Prod.ext hy1.symm rfl)]
  rw [neighborhoodEdgeCount_def, neighborhoodEdgeCount_def]
  exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm

private lemma exists_regularization_aux (Δ k : ℕ) :
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v : V, G.degree v ≤ Δ) → (∀ v : V, Δ - G.degree v ≤ k) →
      ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
        (∀ w : W, H.degree w = Δ) ∧ Nonempty (G ↪g H) ∧
        ∃ φ : W → V, ∀ w : W, neighborhoodEdgeCount H w = neighborhoodEdgeCount G (φ w) := by
  induction k with
  | zero =>
    intro V _ G _ hdeg hgap
    exact ⟨V, inferInstance, G, inferInstance, fun v ↦ by have := hdeg v; have := hgap v; omega,
      ⟨SimpleGraph.Embedding.refl⟩, id, fun _ ↦ rfl⟩
  | succ k ih =>
    intro V _ G _ hdeg hgap; classical
    let G' := regularizeStep G Δ
    have hdeg' : ∀ p : Bool × V, G'.degree p ≤ Δ := fun p ↦ by
      rw [regularizeStep_degree]; split_ifs <;> have := hdeg p.2 <;> omega
    have hgap' : ∀ p : Bool × V, Δ - G'.degree p ≤ k := fun p ↦ by
      rw [regularizeStep_degree]; split_ifs <;> have := hdeg p.2 <;> have := hgap p.2 <;> omega
    obtain ⟨W, hW, H, hHd, hreg, ⟨e'⟩, φ', hφ'⟩ := ih G' hdeg' hgap'
    exact ⟨W, hW, H, hHd, hreg, ⟨e'.comp (regularizeStep_embedding G Δ)⟩,
      fun w ↦ (φ' w).2, fun w ↦ (hφ' w).trans (regularizeStep_neighborhoodEdgeCount G Δ (φ' w))⟩

/-- Neighbourhood-preserving regularization lemma (Appendix A, after Pirot–Sereni): every finite
graph `G` of maximum degree at most `Δ` embeds as an induced subgraph of a finite `Δ`-regular
graph `H` admitting a map `φ : V(H) → V(G)` that preserves neighbourhood edge counts at every
vertex. -/
theorem exists_regularization_preserving_neighborhoodEdgeCount {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      (∀ w : W, H.degree w = Δ) ∧ Nonempty (G ↪g H) ∧
      ∃ φ : W → V, ∀ w : W, neighborhoodEdgeCount H w = neighborhoodEdgeCount G (φ w) :=
  exists_regularization_aux Δ Δ G hdeg (fun _ ↦ Nat.sub_le _ _)

/-- Induced subgraphs inherit `k`-choosability. -/
theorem isChoosable_of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ↪g H) {k : ℕ} (hH : H.IsChoosable k) : G.IsChoosable k := by
  classical
  rw [SimpleGraph.isChoosable_iff] at hH ⊢; intro L hL
  let LH : W → Finset ℕ := fun w ↦ if h : ∃ v : V, e v = w then L h.choose else Finset.range k
  obtain ⟨c, hc⟩ := SimpleGraph.isListColorable_iff.mp (hH LH fun w ↦ by
    dsimp [LH]; split_ifs with h
    · exact hL h.choose
    · simp)
  have hc' := SimpleGraph.isListColoring_iff.mp hc
  refine SimpleGraph.isListColorable_iff.mpr ⟨fun v ↦ c (e v),
    SimpleGraph.isListColoring_iff.mpr ⟨fun v ↦ ?_, fun _ _ huw ↦ hc'.2 (e.map_rel_iff.mpr huw)⟩⟩
  have hex : ∃ v' : V, e v' = e v := ⟨v, rfl⟩
  simpa only [LH, hex, ↓reduceDIte, e.injective hex.choose_spec] using hc'.1 (e v)

/-- Vu-type list chromatic number bound (`cor:vu`, Section 2.2 and Appendix A): for every `ε > 0`,
there exists `f₀ ≥ 1` such that every finite graph `G` of maximum degree at most `Δ` whose
neighbourhoods each span at most `Δ^2 / f` edges (`f₀ ≤ f ≤ Δ^2 + 1`) satisfies
`χ_ℓ(G) ≤ (1 + ε) Δ / ln min{Δ, f}`. -/
theorem cor_vu (ε : ℝ) (hε : 0 < ε) :
    ∃ f₀ : ℝ, 1 ≤ f₀ ∧
      ∀ (Δ : ℕ) (f : ℝ), f₀ ≤ f → f ≤ (Δ : ℝ) ^ 2 + 1 →
        ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          (∀ v : V, G.degree v ≤ Δ) →
          HasNeighborhoodEdgesAtMost G ((Δ : ℝ) ^ 2 / f) →
          (G.listChromaticNumber : ℝ) ≤ (1 + ε) * (Δ : ℝ) / Real.log (min (Δ : ℝ) f) := by
  let U : ℝ := max 65 (((5 + 8 * (1 + ε / 2)) / (ε / 2)) ^ 2 + 1)
  let M : ℝ := max (3 * (192 : ℝ) ^ 4) (max (3 * Real.exp U) ((4 / ε) ^ 2 + 1))
  have hM1 : 1 ≤ M := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨M ^ 2 + 1, by nlinarith, fun Δ f hf_ge hf_le V _ G _ hdeg hedg ↦ ?_⟩
  have hM_le_Δ : M ≤ (Δ : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) Δ]
  have hM_le_f : M ≤ f := by nlinarith
  set m := min (Δ : ℝ) f
  have hM_le_m : M ≤ m := le_min hM_le_Δ hM_le_f
  have hm_pos : 0 < m := lt_of_lt_of_le (by linarith) hM_le_m
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := lt_of_lt_of_le hm_pos (min_le_left _ _)
  have hΔ_ge1 : 1 ≤ Δ := by exact_mod_cast (le_trans hM1 hM_le_Δ)
  have hf_pos : 0 < f := lt_of_lt_of_le hm_pos (min_le_right _ _)
  let d : ℝ := 2 * (Δ : ℝ) / f; set ρ := (Δ : ℝ) / (d + 1)
  have hρ_ge : m / 3 ≤ ρ := by
    have hden_pos : 0 < f + 2 * (Δ : ℝ) := by linarith
    rw [show ρ = (Δ : ℝ) * f / (f + 2 * (Δ : ℝ)) by
      dsimp [ρ, d]; field_simp [hf_pos.ne', hden_pos.ne']; ring,
      div_le_div_iff₀ (by norm_num) hden_pos]
    by_cases hle : f ≤ (Δ : ℝ)
    · dsimp only [m]; rw [min_eq_right hle]; nlinarith
    · dsimp only [m]; rw [min_eq_left (le_of_not_ge hle)]; nlinarith
  have hρ_192 : (192 : ℝ) ^ 4 ≤ ρ := by linarith [(le_max_left _ _).trans hM_le_m]
  have hρ_expU : Real.exp U ≤ ρ := by
    linarith [((le_max_left _ _).trans (le_max_right _ _)).trans hM_le_m]
  have hdΔ : d ≤ (Δ : ℝ) / 6 - 1 := by
    have := (le_div_iff₀ (by positivity : 0 < d + 1)).mp (le_trans (by norm_num) hρ_192 : 6 ≤ ρ)
    linarith
  set u := Real.log ρ
  have hu_geU : U ≤ u := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos U) hρ_expU
  have hu65 : 65 ≤ u := (le_max_left _ _).trans hu_geU
  have hu_pos : 0 < u := by linarith
  have hW_ge := lambertW_div_log_cube_ge_sub_eight_sqrt hρ_192
  have hsqrt_u_gt8 : 8 < Real.sqrt u := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hW_pos : 0 < Real.lambertW (ρ / u ^ 3) :=
    lt_of_lt_of_le (by nlinarith [Real.sq_sqrt hu_pos.le] : 0 < u - 8 * Real.sqrt u) hW_ge
  let B : ℝ := (1 + 2 / u) * ((Δ : ℝ) / Real.lambertW (ρ / u ^ 3)); let k : ℕ := Nat.ceil B
  obtain ⟨W, _, H, _, hHreg, ⟨e⟩, φ, hφ⟩ :=
    exists_regularization_preserving_neighborhoodEdgeCount G hdeg
  have hHavg : HasNeighborhoodAvgDegreeAtMost H d := by
    rw [hasNeighborhoodAvgDegreeAtMost_iff]; intro w
    rw [vertexDegree_eq_degree, hHreg w, hφ w]
    linarith [hasNeighborhoodEdgesAtMost_iff.mp hedg (φ w),
      show d * (Δ : ℝ) = 2 * ((Δ : ℝ) ^ 2 / f) by dsimp [d]; ring]
  have hHchoos : H.IsChoosable k := by
    rw [SimpleGraph.isChoosable_iff]; intro L hL
    have hΔdiv : (Δ : ℝ) / ((d + 1) * u ^ 3) = ρ / u ^ 3 := by dsimp [ρ]; rw [div_mul_eq_div_div]
    exact (local_list_coloring_main_of_min_deg_pos H (by positivity) (fun w ↦ (hHreg w).le)
      (fun w ↦ by rw [hHreg w]; exact hΔ_ge1) hHavg hdΔ le_rfl fun w ↦ by
        rw [hHreg w, hΔdiv]; exact (Nat.le_ceil B).trans (by exact_mod_cast hL w)).1
  have hchi_le : (G.listChromaticNumber : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (G.listChromaticNumber_le_iff k).mpr (isChoosable_of_embedding e hHchoos)
  have hk_lt : (k : ℝ) ≤ B + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ B)).le
  have hlogm_pos : 0 < Real.log m := Real.log_pos
    (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3 * (192 : ℝ) ^ 4) ((le_max_left _ _).trans hM_le_m))
  have hlogm_le : Real.log m ≤ u + 2 := by
    have hlog3 : Real.log 3 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have hsq := pow_lt_pow_left₀ (lt_trans (by norm_num : (2 : ℝ) < _) Real.exp_one_gt_d9)
        (by norm_num) (by norm_num : 2 ≠ 0)
      rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; linarith
    rw [show m = 3 * (m / 3) by ring, Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_log (by linarith) hρ_ge]
  have hB_le : B ≤ (1 + ε / 2) * (Δ : ℝ) / Real.log m := by
    dsimp [B]
    have hsqrt_ge : (5 + 8 * (1 + ε / 2)) / (ε / 2) ≤ Real.sqrt u :=
      (Real.le_sqrt (by positivity) hu_pos.le).mpr
        ((le_add_of_nonneg_right zero_le_one).trans ((le_max_right _ _).trans hu_geU))
    have hstep1 : (1 + 2 / u) * (u + 2) ≤ u + 5 := by
      have h4u : 4 / u ≤ 1 := (div_le_one hu_pos).mpr (by linarith)
      linarith [show (1 + 2 / u) * (u + 2) = u + 4 + 4 / u by field_simp [hu_pos.ne']; ring]
    have hstep2 : u + 5 ≤ (1 + ε / 2) * (u - 8 * Real.sqrt u) := by
      have hmul := mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg u)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < ε / 2)] at hmul
      nlinarith [hsqrt_u_gt8, Real.sq_sqrt hu_pos.le]
    have hratio : (1 + 2 / u) / Real.lambertW (ρ / u ^ 3) ≤ (1 + ε / 2) / Real.log m :=
      (div_le_div_iff₀ hW_pos hlogm_pos).mpr
        (((mul_le_mul_of_nonneg_left hlogm_le (by positivity)).trans hstep1).trans
          (hstep2.trans (mul_le_mul_of_nonneg_left hW_ge (by linarith))))
    have hmul := mul_le_mul_of_nonneg_right hratio hΔ_pos.le
    linarith [show (1 + 2 / u) * ((Δ : ℝ) / Real.lambertW (ρ / u ^ 3)) =
        ((1 + 2 / u) / Real.lambertW (ρ / u ^ 3)) * (Δ : ℝ) by ring,
      show (1 + ε / 2) * (Δ : ℝ) / Real.log m = ((1 + ε / 2) / Real.log m) * (Δ : ℝ) by ring]
  have hone_le : (1 : ℝ) ≤ (ε / 2) * (Δ : ℝ) / Real.log m := by
    rw [le_div_iff₀ hlogm_pos, one_mul]
    have hsqrt_m : 4 / ε ≤ Real.sqrt m := (Real.le_sqrt (by positivity) hm_pos.le).mpr
      ((le_add_of_nonneg_right zero_le_one).trans
        (((le_max_right _ _).trans (le_max_right _ _)).trans hM_le_m))
    have hmul := mul_le_mul_of_nonneg_right hsqrt_m (Real.sqrt_nonneg m)
    rw [Real.mul_self_sqrt hm_pos.le, div_mul_eq_mul_div, div_le_iff₀ hε] at hmul
    exact (log_le_two_sqrt hm_pos).trans
      ((by linarith : 2 * Real.sqrt m ≤ (ε / 2) * m).trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)))
  linarith [show (1 + ε / 2) * (Δ : ℝ) / Real.log m + (ε / 2) * (Δ : ℝ) / Real.log m =
    (1 + ε) * (Δ : ℝ) / Real.log m by ring]

end RegularizationAndVu

/-! ### Counting Theorem (`thm:count`) and Potts Free Energy Lower Bound -/

section CountingAndFreeEnergy

private lemma sum_backDeg_div_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {q : V → ℝ} (hq_pos : ∀ v : V, 0 < q v)
    (e : Fin (Fintype.card V) ≃ V) (hmono : Monotone (fun i ↦ q (e i))) :
    ∑ i : Fin (Fintype.card V),
        ((Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ j < i ∧ G.Adj (e j) (e i))).card :
          ℝ) / q (e i) ≤
      ∑ v : V, (G.degree v : ℝ) / (2 * q v) := by
  classical
  let n := Fintype.card V
  let F : Fin n → Finset (Fin n) := fun i ↦ Finset.univ.filter (fun j ↦ j < i ∧ G.Adj (e j) (e i))
  let F' : Fin n → Finset (Fin n) := fun i ↦ Finset.univ.filter (fun j ↦ i < j ∧ G.Adj (e i) (e j))
  have h1 : ∑ i : Fin n, ((F i).card : ℝ) / q (e i) ≤
      ∑ i : Fin n, ∑ j ∈ F i, (1 / (2 * q (e i)) + 1 / (2 * q (e j))) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [show ((F i).card : ℝ) / q (e i) = ∑ _j ∈ F i, 1 / q (e i) by
      rw [Finset.sum_const, nsmul_eq_mul]; ring]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hinv : 1 / (2 * q (e i)) ≤ 1 / (2 * q (e j)) :=
      one_div_le_one_div_of_le (by linarith [hq_pos (e j)])
        (by linarith [hmono (mem_filter.mp hj).2.1.le])
    linarith [show 1 / q (e i) = 1 / (2 * q (e i)) + 1 / (2 * q (e i)) by
      field_simp [(hq_pos (e i)).ne']; ring]
  have h2 : ∑ i : Fin n, ∑ j ∈ F i, (1 / (2 * q (e i)) + 1 / (2 * q (e j))) =
      ∑ i : Fin n, (G.degree (e i) : ℝ) / (2 * q (e i)) := by
    have hswap : ∑ i : Fin n, ∑ j ∈ F i, (1 / (2 * q (e j))) =
        ∑ i : Fin n, ∑ _j ∈ F' i, (1 / (2 * q (e i))) := by
      simp_rw [F, F', Finset.sum_filter]; rw [Finset.sum_comm]
    simp_rw [Finset.sum_add_distrib]; rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdisj : Disjoint (F i) (F' i) := Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
      lt_asymm (mem_filter.mp hj₁).2.1 (mem_filter.mp hj₂).2.1
    have hcard : (F i ∪ F' i).card = G.degree (e i) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun j _ ↦ e j) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
      · intro j hj; rw [Finset.mem_union, mem_filter, mem_filter] at hj
        exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
          (hj.elim (fun h ↦ h.2.2.symm) (fun h ↦ h.2.2))
      · intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw
        refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        have hne : e.symm w ≠ i := fun h ↦ G.ne_of_adj hw (by rw [← h, e.apply_symm_apply])
        rw [Finset.mem_union, mem_filter, mem_filter]
        exact (lt_or_gt_of_ne hne).elim
          (fun hlt ↦ Or.inl ⟨mem_univ _, hlt, by simpa using hw.symm⟩)
          (fun hgt ↦ Or.inr ⟨mem_univ _, hgt, by simpa using hw⟩)
    rw [← Finset.sum_union hdisj, Finset.sum_const, nsmul_eq_mul, hcard]; ring
  exact h1.trans (h2.trans (Fintype.sum_equiv e _ _ (fun _ ↦ rfl))).le

/-- Unconditional exponential-average counting lower bound (Appendix A, L1320): for every finite
graph `G` of maximum degree at most `Δ` with neighbourhood average degree at most `d ≤ Δ / 6 - 1`,
and any `q(v) ≥ (1 + 1 / ln ρ) * ℓ * exp (W(deg(v) / ℓ))` with `|L(v)| ≥ (1 + 1 / ln ρ) * q(v)`
where `ρ = Δ / (d + 1)` and `ℓ = (d + 1) * (ln ρ)^3`, we have
`|C_L(G)| ≥ (∏ v, q(v)) * exp (-(1 + 1 / ln ρ) * ∑ v, deg(v) / (2 q(v)))`. -/
theorem coloring_count_lower_bound_exp_avg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} {d : ℝ} (hd : 0 ≤ d) (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (havg : HasNeighborhoodAvgDegreeAtMost G d) (hdΔ : d ≤ (Δ : ℝ) / 6 - 1)
    {L : V → Finset ℕ} {q : V → ℝ}
    (hq : ∀ v : V,
      (1 + 1 / Real.log ((Δ : ℝ) / (d + 1))) *
          (((d + 1) * (Real.log ((Δ : ℝ) / (d + 1))) ^ 3) *
            Real.exp (Real.lambertW ((G.degree v : ℝ) /
              ((d + 1) * (Real.log ((Δ : ℝ) / (d + 1))) ^ 3)))) ≤ q v)
    (hL : ∀ v : V, (1 + 1 / Real.log ((Δ : ℝ) / (d + 1))) * q v ≤ ((L v).card : ℝ)) :
    (∏ v : V, q v) *
        Real.exp (-(1 + 1 / Real.log ((Δ : ℝ) / (d + 1))) *
          ∑ v : V, (G.degree v : ℝ) / (2 * q v)) ≤
      ((listColoringSet G L).card : ℝ) := by
  classical
  set ρ := (Δ : ℝ) / (d + 1); set u := Real.log ρ; set ℓ := (d + 1) * u ^ 3
  have hd1 : 0 < d + 1 := by linarith
  have hΔ6 : 6 * (d + 1) ≤ (Δ : ℝ) := by linarith
  have hu_pos : 0 < u := by linarith [seven_fourths_lt_log_of_ge_six ((le_div_iff₀ hd1).mpr hΔ6)]
  have hℓpos : 0 < ℓ := mul_pos hd1 (pow_pos hu_pos 3)
  have hq_pos : ∀ v : V, 0 < q v := fun v ↦
    lt_of_lt_of_le (mul_pos (by positivity) (mul_pos hℓpos (Real.exp_pos _))) (hq v)
  have hL_main : ∀ v : V,
      (1 + 2 / u) * (ℓ * Real.exp (Real.lambertW ((G.degree v : ℝ) / ℓ))) ≤ ((L v).card : ℝ) :=
    fun v ↦ by
      have h1 : 1 + 2 / u ≤ (1 + 1 / u) ^ 2 := by
        linarith [sq_nonneg (1 / u), show (1 + 1 / u) ^ 2 - (1 + 2 / u) = (1 / u) ^ 2 by ring]
      have h2 := mul_le_mul_of_nonneg_right h1
        (mul_nonneg hℓpos.le (Real.exp_pos (Real.lambertW ((G.degree v : ℝ) / ℓ))).le)
      have h3 := mul_le_mul_of_nonneg_left (hq v) (by positivity : (0 : ℝ) ≤ 1 + 1 / u)
      linarith [hL v, show (1 + 1 / u) ^ 2 * (ℓ * Real.exp (Real.lambertW ((G.degree v : ℝ) / ℓ))) =
        (1 + 1 / u) * ((1 + 1 / u) * (ℓ * Real.exp (Real.lambertW ((G.degree v : ℝ) / ℓ)))) by
          ring]
  have hind := local_list_coloring_induce_card_ge G hd hdeg havg hdΔ le_rfl hL_main
  let n := Fintype.card V
  let e₀ : Fin n ≃ V := (Fintype.equivFin V).symm
  let e : Fin n ≃ V := (Tuple.sort (fun i : Fin n ↦ q (e₀ i))).trans e₀
  have hmono : Monotone (fun i : Fin n ↦ q (e i)) := Tuple.monotone_sort (fun i ↦ q (e₀ i))
  let S : ℕ → Finset V := fun m ↦ Finset.univ.filter (fun v ↦ (e.symm v).val < m)
  let backDeg : Fin n → ℕ := fun i ↦
    (Finset.univ.filter (fun j : Fin n ↦ j < i ∧ G.Adj (e j) (e i))).card
  have hstep : ∀ i : Fin n,
      q (e i) * Real.exp (-(1 + 1 / u) * (backDeg i : ℝ) / q (e i)) *
          ((listColoringSet (G.induce (S i.val : Set V)) (fun w ↦ L w.1)).card : ℝ) ≤
        ((listColoringSet (G.induce (S (i.val + 1) : Set V))
          (fun w ↦ L w.1)).card : ℝ) := fun i ↦ by
    have hmem : e i ∈ S (i.val + 1) := by simp [S]
    have herase : (S (i.val + 1)).erase (e i) = S i.val := by
      ext w; simp only [S, mem_erase, mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨hne, hlt⟩ ↦ ?_, fun hlt ↦ ⟨fun h ↦ by subst h; simp at hlt, by omega⟩⟩
      have : (e.symm w).val ≠ i.val := fun h ↦ hne (by
        rw [← e.apply_symm_apply w]; exact congrArg e (Fin.ext h))
      omega
    have hdeg_eq : (G.induce (S (i.val + 1) : Set V)).degree ⟨e i, hmem⟩ = backDeg i := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ ↦ e.symm w.1) ?_
        (fun _ _ _ _ h ↦ Subtype.ext (e.symm.injective h)) ?_
      · intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw
        have hwG : G.Adj (e i) w.1 := hw
        have hlt : (e.symm w.1).val < i.val + 1 := (mem_filter.mp w.2).2
        have hne : (e.symm w.1).val ≠ i.val := fun h ↦
          G.ne_of_adj hwG (by rw [← e.apply_symm_apply w.1]; exact congrArg e (Fin.ext h).symm)
        exact mem_filter.mpr ⟨mem_univ _, Fin.lt_def.mpr (by omega), by simpa using hwG.symm⟩
      · intro j hj; rw [mem_filter] at hj
        have hje : e j ∈ S (i.val + 1) := by
          simp only [S, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
          exact Nat.lt_succ_of_lt hj.2.1
        exact ⟨⟨e j, hje⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hj.2.2.symm,
          e.symm_apply_apply j⟩
    obtain ⟨hS'col, hS'card⟩ := hind ((S (i.val + 1)).erase (e i))
    have hsum_short : neighDegSum G (S (i.val + 1)) (e i) * (u + 1) / ℓ ≤ (1 / u) * q (e i) := by
      have hsum2 : neighDegSum G (S (i.val + 1)) (e i) * (u + 1) ≤
          (d + 1) * (u + 1) * (G.degree (e i) : ℝ) :=
        (mul_le_mul_of_nonneg_right
          (sum_induce_neighbor_deg_add_one_le G havg (S (i.val + 1)) (e i))
          (by linarith)).trans_eq (by ring)
      have hshort1 := (div_le_div_of_nonneg_right hsum2 hℓpos.le).trans
        (short_term_le_inv_log_mul_exp_lambertW hd hΔ6 le_rfl (Nat.cast_nonneg _)
          (by exact_mod_cast hdeg (e i)))
      have hq_ge : ℓ * Real.exp (Real.lambertW ((G.degree (e i) : ℝ) / ℓ)) ≤ q (e i) :=
        (le_mul_of_one_le_left (mul_nonneg hℓpos.le (Real.exp_pos _).le)
          (by linarith [div_nonneg zero_le_one hu_pos.le])).trans (hq (e i))
      exact hshort1.trans (mul_le_mul_of_nonneg_left hq_ge (by positivity))
    have hloc := local_list_coloring_step G L hℓpos hu_pos (hq_pos (e i)) (S (i.val + 1)) hmem
      hS'col hS'card (by linarith [hL (e i),
        show (1 + 1 / u) * q (e i) = q (e i) + (1 / u) * q (e i) by ring])
    rw [hdeg_eq] at hloc
    let eS : G.induce (((S (i.val + 1)).erase (e i) : Finset V) : Set V) ≃g
        G.induce (S i.val : Set V) :=
      { toFun := fun w ↦ ⟨w.1, herase ▸ w.2⟩, invFun := fun w ↦ ⟨w.1, herase.symm ▸ w.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    rwa [card_listColoringSet_congr eS (L := fun w ↦ L w.1) (L' := fun w ↦ L w.1)
      (fun _ ↦ rfl)] at hloc
  have htelesc : ∀ m ≤ n,
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < m),
          q (e i) * Real.exp (-(1 + 1 / u) * (backDeg i : ℝ) / q (e i))) ≤
        ((listColoringSet (G.induce (S m : Set V)) (fun w ↦ L w.1)).card : ℝ) := by
    intro m; induction m with
    | zero =>
      intro _
      rw [show Finset.univ.filter (fun i : Fin n ↦ i.val < 0) = ∅ by ext i; simp, Finset.prod_empty]
      exact_mod_cast (listColoringSet_nonempty_iff.mpr (hind (S 0)).1).card_pos
    | succ m ih =>
      intro hm; let im : Fin n := ⟨m, hm⟩
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.val < m + 1) =
          insert im (Finset.univ.filter (fun i : Fin n ↦ i.val < m)) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, im]; omega
      rw [hfilt, Finset.prod_insert (by simp [im])]
      exact (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm))
        (mul_nonneg (hq_pos (e im)).le (Real.exp_pos _).le)).trans (hstep im)
  have hfull := htelesc n le_rfl
  rw [show Finset.univ.filter (fun i : Fin n ↦ i.val < n) = Finset.univ by ext i; simp,
    show S n = Finset.univ by ext w; simp [S],
    card_listColoringSet_congr (induceUnivIso G) (L := fun w ↦ L w.1) (L' := L) (fun _ ↦ rfl),
    Finset.prod_mul_distrib, ← Real.exp_sum,
    Fintype.prod_equiv e (fun i ↦ q (e i)) q (fun _ ↦ rfl)] at hfull
  have hexp_ge : -(1 + 1 / u) * ∑ v : V, (G.degree v : ℝ) / (2 * q v) ≤
      ∑ i : Fin n, -(1 + 1 / u) * (backDeg i : ℝ) / q (e i) := by
    rw [show ∑ i : Fin n, -(1 + 1 / u) * (backDeg i : ℝ) / q (e i) =
        -(1 + 1 / u) * ∑ i : Fin n, (backDeg i : ℝ) / q (e i) by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact mul_le_mul_of_nonpos_left (sum_backDeg_div_le G hq_pos e hmono)
      (neg_nonpos.mpr (by positivity))
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_ge)
    (Finset.prod_nonneg fun v _ ↦ (hq_pos v).le)).trans hfull

/-- Unconditional Lambert-`W` counting lower bound for all finite graphs (including graphs with
isolated or low-degree vertices): under the hypotheses of `coloring_count_lower_bound_exp_avg`,
`|C_L(G)| ≥ (∏ v, q(v)) * exp (-(1 / 2) * ∑ v, W(deg(v) / ℓ))`. -/
theorem coloring_count_lower_bound_lambertW {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} {d : ℝ} (hd : 0 ≤ d) (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (havg : HasNeighborhoodAvgDegreeAtMost G d) (hdΔ : d ≤ (Δ : ℝ) / 6 - 1)
    {L : V → Finset ℕ} {q : V → ℝ}
    (hq : ∀ v : V,
      (1 + 1 / Real.log ((Δ : ℝ) / (d + 1))) *
          (((d + 1) * (Real.log ((Δ : ℝ) / (d + 1))) ^ 3) *
            Real.exp (Real.lambertW ((G.degree v : ℝ) /
              ((d + 1) * (Real.log ((Δ : ℝ) / (d + 1))) ^ 3)))) ≤ q v)
    (hL : ∀ v : V, (1 + 1 / Real.log ((Δ : ℝ) / (d + 1))) * q v ≤ ((L v).card : ℝ)) :
    (∏ v : V, q v) *
        Real.exp (-(1 / 2 : ℝ) * ∑ v : V,
          Real.lambertW ((G.degree v : ℝ) /
            ((d + 1) * (Real.log ((Δ : ℝ) / (d + 1))) ^ 3))) ≤
      ((listColoringSet G L).card : ℝ) := by
  set ρ := (Δ : ℝ) / (d + 1); set u := Real.log ρ; set ℓ := (d + 1) * u ^ 3
  have hd1 : 0 < d + 1 := by linarith
  have hu_pos : 0 < u :=
    lt_trans (by norm_num) (seven_fourths_lt_log_of_ge_six ((le_div_iff₀ hd1).mpr (by linarith)))
  have hℓpos : 0 < ℓ := mul_pos hd1 (pow_pos hu_pos 3)
  have hq_pos : ∀ v : V, 0 < q v := fun v ↦
    lt_of_lt_of_le (mul_pos (by positivity) (mul_pos hℓpos (Real.exp_pos _))) (hq v)
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (Finset.prod_nonneg fun v _ ↦ (hq_pos v).le)).trans
    (coloring_count_lower_bound_exp_avg G hd hdeg havg hdΔ hq hL)
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun v _ ↦ ?_
  have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg (G.degree v))
    (mul_pos two_pos (mul_pos (by positivity : (0 : ℝ) < 1 + 1 / u)
      (mul_pos hℓpos (Real.exp_pos _)))) (mul_le_mul_of_nonneg_left (hq v) two_pos.le)
  have hle : (1 + 1 / u) * ((G.degree v : ℝ) / (2 * q v)) ≤
      (1 / 2 : ℝ) * Real.lambertW ((G.degree v : ℝ) / ℓ) :=
    (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (by
      rw [show (1 + 1 / u) * ((G.degree v : ℝ) /
            (2 * ((1 + 1 / u) * (ℓ * Real.exp (Real.lambertW ((G.degree v : ℝ) / ℓ)))))) =
          (1 / 2 : ℝ) * ((G.degree v : ℝ) /
            (ℓ * Real.exp (Real.lambertW ((G.degree v : ℝ) / ℓ)))) by
        field_simp [(show (1 + 1 / u : ℝ) ≠ 0 by positivity)],
        div_mul_exp_lambertW_eq (Nat.cast_nonneg _) hℓpos])
  linarith

/-- Geometric-mean colouring count lower bound (`thm:count`, Section 2.3 and Appendix A), under the
sharp minimum-degree hypothesis `deg(v) ≥ exp(1 / (ln ρ)^3) * (d + 1)` ensuring
`W(deg(v) / ((d + 1) (ln ρ)^3)) ≤ ln (deg(v) / (d + 1))` at every vertex. -/
theorem coloring_count_lower_bound {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} {d : ℝ} (hd : 0 ≤ d) (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (havg : HasNeighborhoodAvgDegreeAtMost G d) (hdΔ : d ≤ (Δ : ℝ) / 6 - 1)
    (hmin : ∀ v : V,
      Real.exp (1 / (Real.log ((Δ : ℝ) / (d + 1))) ^ 3) * (d + 1) ≤ (G.degree v : ℝ))
    {L : V → Finset ℕ} {q : V → ℝ}
    (hq : ∀ v : V,
      (1 + 1 / Real.log ((Δ : ℝ) / (d + 1))) *
          ((G.degree v : ℝ) / Real.lambertW ((G.degree v : ℝ) /
            ((d + 1) * (Real.log ((Δ : ℝ) / (d + 1))) ^ 3))) ≤ q v)
    (hL : ∀ v : V, (1 + 1 / Real.log ((Δ : ℝ) / (d + 1))) * q v ≤ ((L v).card : ℝ)) :
    let n : ℕ := Fintype.card V
    let qGeom : ℝ := (∏ v : V, q v) ^ ((1 : ℝ) / (n : ℝ))
    let DGeom : ℝ := (∏ v : V, (G.degree v : ℝ)) ^ ((1 : ℝ) / (n : ℝ))
    (qGeom / Real.sqrt (DGeom / (d + 1))) ^ n ≤ ((listColoringSet G L).card : ℝ) := by
  intro n qGeom DGeom
  set ρ := (Δ : ℝ) / (d + 1); set u := Real.log ρ; set ℓ := (d + 1) * u ^ 3
  have hd1 : 0 < d + 1 := by linarith
  have hu_pos : 0 < u :=
    lt_trans (by norm_num) (seven_fourths_lt_log_of_ge_six ((le_div_iff₀ hd1).mpr (by linarith)))
  have hℓpos : 0 < ℓ := mul_pos hd1 (pow_pos hu_pos 3)
  have hdeg_pos : ∀ v : V, (0 : ℝ) < (G.degree v : ℝ) := fun v ↦
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hd1) (hmin v)
  have hq' : ∀ v : V, (1 + 1 / u) * (ℓ * Real.exp (Real.lambertW ((G.degree v : ℝ) / ℓ))) ≤ q v :=
    fun v ↦ by rw [mul_exp_lambertW_eq_div (hdeg_pos v) hℓpos]; exact hq v
  have hq_pos : ∀ v : V, 0 < q v := fun v ↦
    lt_of_lt_of_le (mul_pos (by positivity) (mul_pos hℓpos (Real.exp_pos _))) (hq' v)
  have hW_le_log : ∀ v : V,
      Real.lambertW ((G.degree v : ℝ) / ℓ) ≤ Real.log ((G.degree v : ℝ) / (d + 1)) := fun v ↦ by
    set x := (G.degree v : ℝ) / (d + 1)
    have hx_ge : Real.exp (1 / u ^ 3) ≤ x := (le_div_iff₀ hd1).mpr (hmin v)
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_ge
    have hlogx_ge : 1 / u ^ 3 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_ge
    rw [show (G.degree v : ℝ) / ℓ = x / u ^ 3 by dsimp [x, ℓ]; rw [div_mul_eq_div_div],
      Real.lambertW_le_iff (le_trans (neg_nonpos.mpr (Real.exp_pos _).le) (by positivity))
        (by linarith [show (0 : ℝ) < 1 / u ^ 3 by positivity]), Real.exp_log hx_pos]
    nlinarith [show x / u ^ 3 = (1 / u ^ 3) * x by ring]
  have hprod_q_pos : 0 < ∏ v : V, q v := Finset.prod_pos fun v _ ↦ hq_pos v
  have hprod_D_pos : 0 < ∏ v : V, (G.degree v : ℝ) := Finset.prod_pos fun v _ ↦ hdeg_pos v
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hpow : ∀ {x : ℝ}, 0 ≤ x → (x ^ ((1 : ℝ) / (n : ℝ))) ^ n = x := fun hx ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  have hsqrt_pow : (Real.sqrt (DGeom / (d + 1))) ^ n =
      Real.exp ((1 / 2 : ℝ) * ∑ v : V, Real.log ((G.degree v : ℝ) / (d + 1))) := by
    have hsum_log : ∑ v : V, Real.log ((G.degree v : ℝ) / (d + 1)) =
        Real.log ((∏ v : V, (G.degree v : ℝ)) / (d + 1) ^ n) := by
      rw [← Real.log_prod (fun v _ ↦ (div_pos (hdeg_pos v) hd1).ne'), Finset.prod_div_distrib,
        Finset.prod_const, Finset.card_univ]
    have hD_pos : 0 < DGeom / (d + 1) := div_pos (Real.rpow_pos_of_pos hprod_D_pos _) hd1
    rw [hsum_log, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le,
      show (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) * (1 / 2 : ℝ) by ring, Real.rpow_mul hD_pos.le,
      Real.rpow_natCast, div_pow, hpow hprod_D_pos.le,
      Real.rpow_def_of_pos (div_pos hprod_D_pos (pow_pos hd1 n)), mul_comm]
  rw [div_pow, hpow hprod_q_pos.le, hsqrt_pow, div_eq_mul_inv, ← Real.exp_neg, ← neg_mul]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (Finset.sum_le_sum fun v _ ↦ hW_le_log v) (by norm_num)))
    hprod_q_pos.le).trans (coloring_count_lower_bound_lambertW G hd hdeg havg hdΔ hq' hL)

private lemma card_kColoringSet_eq_card_listColoringSet_range {V : Type*} [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    (kColoringSet G k).card = (listColoringSet G (fun _ ↦ Finset.range k)).card := by
  classical
  refine Finset.card_bij (fun c _ v ↦ (c v).val) ?_
    (fun _ _ _ _ h ↦ by funext v; exact Fin.ext (congrFun h v)) ?_
  · intro c hc; rw [mem_kColoringSet] at hc
    rw [mem_listColoringSet, SimpleGraph.isListColoring_iff]
    exact ⟨fun v ↦ mem_range.mpr (c v).isLt, fun _ _ huv heq ↦ hc huv (Fin.ext heq)⟩
  · intro c hc; rw [mem_listColoringSet, SimpleGraph.isListColoring_iff] at hc
    exact ⟨fun v ↦ ⟨c v, mem_range.mp (hc.1 v)⟩,
      mem_kColoringSet.mpr fun _ _ huv heq ↦ hc.2 huv (congrArg Fin.val heq), by funext v; rfl⟩

private lemma freeEnergy_ratio_aux {Δ k : ℕ} {η fG : ℝ} (hη : 0 < η)
    (hΔ_pos : (0 : ℝ) < (Δ : ℝ)) (hu144 : 144 ≤ Real.log (Δ : ℝ))
    (hu_eta : 15 / η ≤ Real.log (Δ : ℝ))
    (hk_ge_div : (Δ : ℝ) / Real.log (Δ : ℝ) ≤ (k : ℝ)) (hk_ge4 : (4 : ℝ) ≤ (k : ℝ))
    (hfG : Real.log (k : ℝ) - Real.log (1 + 1 / Real.log (Δ : ℝ)) -
        (1 + 1 / Real.log (Δ : ℝ)) ^ 2 * (Δ : ℝ) / (2 * (k : ℝ)) ≤ fG) :
    1 - η ≤ fG / treeFreeEnergy Δ k := by
  set u := Real.log (Δ : ℝ)
  have hu_pos : 0 < u := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by linarith
  have h1u_pos : (0 : ℝ) < 1 + 1 / u := by positivity
  have h1subk_pos : 0 < 1 - 1 / (k : ℝ) := by linarith [(div_lt_one hk_pos).mpr hk_gt1]
  have htree_eq : treeFreeEnergy Δ k =
      Real.log (k : ℝ) + ((Δ : ℝ) / 2) * Real.log (1 - 1 / (k : ℝ)) := by
    rw [treeFreeEnergy_def, Real.log_mul hk_pos.ne' (Real.rpow_pos_of_pos h1subk_pos _).ne',
      Real.log_rpow h1subk_pos]
  have htree_le : treeFreeEnergy Δ k ≤ Real.log (k : ℝ) - (Δ : ℝ) / (2 * (k : ℝ)) := by
    rw [htree_eq]
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith [Real.log_le_sub_one_of_pos h1subk_pos] :
        Real.log (1 - 1 / (k : ℝ)) ≤ -(1 / (k : ℝ))) (by positivity : (0 : ℝ) ≤ (Δ : ℝ) / 2)
    linarith [show (Δ : ℝ) / 2 * -(1 / (k : ℝ)) = -((Δ : ℝ) / (2 * (k : ℝ))) by ring]
  have hΔ_over_k : (Δ : ℝ) / (k : ℝ) ≤ u :=
    (div_le_iff₀ hk_pos).mpr (by rw [mul_comm]; exact (div_le_iff₀ hu_pos).mp hk_ge_div)
  have htree_ge : (1 / 6 : ℝ) * u ≤ treeFreeEnergy Δ k := by
    rw [htree_eq]
    have hlog_lb : -(1 / ((k : ℝ) - 1)) ≤ Real.log (1 - 1 / (k : ℝ)) := by
      simpa [Real.log_exp] using
        Real.log_le_log (Real.exp_pos _) (exp_neg_inv_sub_one_le_one_sub_inv hk_gt1)
    have hΔ_over_k1 : (Δ : ℝ) / 2 * (1 / ((k : ℝ) - 1)) ≤ (2 / 3 : ℝ) * u := by
      have h1 : (Δ : ℝ) / ((k : ℝ) - 1) ≤ (4 / 3 : ℝ) * ((Δ : ℝ) / (k : ℝ)) := by
        rw [show (4 / 3 : ℝ) * ((Δ : ℝ) / (k : ℝ)) = (Δ : ℝ) / ((3 / 4 : ℝ) * (k : ℝ)) by ring]
        exact div_le_div_of_nonneg_left hΔ_pos.le (by positivity) (by linarith)
      rw [show (Δ : ℝ) / 2 * (1 / ((k : ℝ) - 1)) = ((Δ : ℝ) / ((k : ℝ) - 1)) / 2 by ring]; linarith
    have hlogk_ge : (5 / 6 : ℝ) * u ≤ Real.log (k : ℝ) := by
      have h1 : u - Real.log u ≤ Real.log (k : ℝ) := by
        rw [← Real.log_div hΔ_pos.ne' hu_pos.ne']
        exact Real.log_le_log (div_pos hΔ_pos hu_pos) hk_ge_div
      have hsqrt12 : 12 ≤ Real.sqrt u := (Real.le_sqrt (by norm_num) hu_pos.le).mpr (by linarith)
      linarith [log_le_two_sqrt hu_pos,
        show 2 * Real.sqrt u ≤ (1 / 6 : ℝ) * u by nlinarith [Real.sq_sqrt hu_pos.le]]
    have hmul := mul_le_mul_of_nonneg_left hlog_lb (by positivity : (0 : ℝ) ≤ (Δ : ℝ) / 2)
    linarith [show (Δ : ℝ) / 2 * -(1 / ((k : ℝ) - 1)) = -((Δ : ℝ) / 2 * (1 / ((k : ℝ) - 1))) by
      ring]
  have htree_pos : 0 < treeFreeEnergy Δ k := lt_of_lt_of_le (by positivity) htree_ge
  have hdiff_le : treeFreeEnergy Δ k - fG ≤ 5 / 2 := by
    have h1u : 1 / u ≤ 1 := (div_le_one hu_pos).mpr (by linarith)
    have hlog_1u : Real.log (1 + 1 / u) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos h1u_pos]
    have hcoef : (1 + 1 / u) ^ 2 - 1 ≤ 3 / u := by
      have h1 : (1 / u) ^ 2 ≤ 1 / u := by rw [sq]; exact mul_le_of_le_one_left (by positivity) h1u
      linarith [show (1 + 1 / u) ^ 2 - 1 = 2 / u + (1 / u) ^ 2 by ring,
        show 2 / u + 1 / u = 3 / u by ring]
    have hΔ2k : (Δ : ℝ) / (2 * (k : ℝ)) ≤ u / 2 := by
      linarith [show (Δ : ℝ) / (2 * (k : ℝ)) = (Δ : ℝ) / (k : ℝ) / 2 by ring]
    have hprod_le : ((1 + 1 / u) ^ 2 - 1) * ((Δ : ℝ) / (2 * (k : ℝ))) ≤ 3 / 2 :=
      (mul_le_mul hcoef hΔ2k (by positivity) (by positivity)).trans_eq (by field_simp [hu_pos.ne'])
    have heq : (1 + 1 / u) ^ 2 * (Δ : ℝ) / (2 * (k : ℝ)) - (Δ : ℝ) / (2 * (k : ℝ)) =
        ((1 + 1 / u) ^ 2 - 1) * ((Δ : ℝ) / (2 * (k : ℝ))) := by ring
    linarith only [htree_le, hfG, heq, hlog_1u, hprod_le]
  rw [le_div_iff₀ htree_pos]
  have h15 : 15 ≤ η * u := by linarith [(div_le_iff₀ hη).mp hu_eta]
  have h52 : (5 / 2 : ℝ) ≤ η * treeFreeEnergy Δ k := by nlinarith only [h15, htree_ge, hη]
  linarith only [hdiff_le, h52]

/-- Asymptotic relative Potts free-energy lower bound (Section 2.3, L565): for every `ε > 0` and
`η > 0`, for all sufficiently large `Δ` and every `k ≥ (1 + ε) Δ / ln Δ`, every nonempty
`Δ`-regular triangle-free finite graph `G` satisfies `h(G, k) ≥ 1 - η`. -/
theorem relativeFreeEnergy_ge_one_sub (ε : ℝ) (hε : 0 < ε) (η : ℝ) (hη : 0 < η) :
    ∃ Δ₀ : ℕ, 2 ≤ Δ₀ ∧ ∀ Δ ≥ Δ₀, ∀ k : ℕ,
      (1 + ε) * (Δ : ℝ) / Real.log (Δ : ℝ) ≤ (k : ℝ) →
      ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.CliqueFree 3 → (∀ v : V, G.degree v = Δ) →
        1 - η ≤ relativeFreeEnergy G Δ k := by
  let U : ℝ := max 144 (max (15 / η) (((3 + 8 * (1 + ε)) / ε) ^ 2 + 1))
  let Δ₀ : ℕ := max (192 ^ 4) (Nat.ceil (Real.exp U))
  refine ⟨Δ₀, le_trans (by norm_num) (le_max_left _ _), fun Δ hΔ k hk V _ _ G _ htf hreg ↦ ?_⟩
  have hΔ_192 : (192 : ℝ) ^ 4 ≤ (Δ : ℝ) := by exact_mod_cast ((le_max_left _ _).trans hΔ)
  have hΔ_expU : Real.exp U ≤ (Δ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hΔ))
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by linarith [show (0 : ℝ) < (192 : ℝ) ^ 4 by norm_num]
  set u := Real.log (Δ : ℝ)
  have hu_geU : U ≤ u := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos U) hΔ_expU
  have hu144 : 144 ≤ u := (le_max_left _ _).trans hu_geU
  have hu_eta : 15 / η ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu_geU
  have hu_eps : ((3 + 8 * (1 + ε)) / ε) ^ 2 ≤ u :=
    (le_add_of_nonneg_right zero_le_one).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans hu_geU)
  have hu_pos : 0 < u := by linarith
  have hsqrt_u_ge12 : 12 ≤ Real.sqrt u := (Real.le_sqrt (by norm_num) hu_pos.le).mpr (by linarith)
  have hsq_u := Real.sq_sqrt hu_pos.le
  have hk_ge_div : (Δ : ℝ) / u ≤ (k : ℝ) :=
    (div_le_div_of_nonneg_right (by nlinarith) hu_pos.le).trans hk
  have hk_ge4 : (4 : ℝ) ≤ (k : ℝ) := by
    have h34 : (192 : ℝ) ^ 3 ≤ (Δ : ℝ) ^ (3 / 4 : ℝ) :=
      (pow_le_pow_left₀ (by norm_num) (rpow_quarter_ge_192 hΔ_192) 3).trans_eq (by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ_pos.le]; norm_num)
    have h4u : 4 * u ≤ (Δ : ℝ) :=
      (show 4 * u ≤ (Δ : ℝ) ^ (1 / 4 : ℝ) * (Δ : ℝ) ^ (3 / 4 : ℝ) by
        nlinarith [log_le_four_rpow_quarter hΔ_pos, Real.rpow_pos_of_pos hΔ_pos (1 / 4 : ℝ),
          show (16 : ℝ) ≤ (192 : ℝ) ^ 3 by norm_num]).trans_eq
        (by rw [← Real.rpow_add hΔ_pos]; norm_num)
    exact ((le_div_iff₀ hu_pos).mpr h4u).trans hk_ge_div
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  let qv : ℝ := (k : ℝ) / (1 + 1 / u); have h1u_pos : (0 : ℝ) < 1 + 1 / u := by positivity
  have hW_ge := lambertW_div_log_cube_ge_sub_eight_sqrt hΔ_192
  have hW_pos : 0 < Real.lambertW ((Δ : ℝ) / u ^ 3) :=
    lt_of_lt_of_le (by nlinarith : 0 < u - 8 * Real.sqrt u) hW_ge
  have hq_cond : (1 + 1 / u) * (u ^ 3 * Real.exp (Real.lambertW ((Δ : ℝ) / u ^ 3))) ≤ qv := by
    rw [mul_exp_lambertW_eq_div hΔ_pos (pow_pos hu_pos 3)]
    dsimp [qv]; rw [le_div_iff₀ h1u_pos, mul_right_comm, ← sq]
    have hmul_eps : (3 + 8 * (1 + ε)) * Real.sqrt u ≤ ε * u := by
      have := mul_le_mul_of_nonneg_right
        ((Real.le_sqrt (by positivity) hu_pos.le).mpr hu_eps) (Real.sqrt_nonneg u)
      rw [div_mul_eq_mul_div, div_le_iff₀ hε] at this; nlinarith
    have hnum_le : (1 + 1 / u) ^ 2 * u ≤ (1 + ε) * (u - 8 * Real.sqrt u) := by
      have hexp : (1 + 1 / u) ^ 2 * u = u + 2 + 1 / u := by field_simp [hu_pos.ne']; ring
      have h1u : 1 / u ≤ 1 := (div_le_one hu_pos).mpr (by linarith)
      nlinarith
    have hratio : (1 + 1 / u) ^ 2 / Real.lambertW ((Δ : ℝ) / u ^ 3) ≤ (1 + ε) / u :=
      (div_le_div_iff₀ hW_pos hu_pos).mpr
        (hnum_le.trans (mul_le_mul_of_nonneg_left hW_ge (by linarith)))
    have hmul := mul_le_mul_of_nonneg_right hratio hΔ_pos.le
    linarith [hk,
      show (1 + 1 / u) ^ 2 * ((Δ : ℝ) / Real.lambertW ((Δ : ℝ) / u ^ 3)) =
        ((1 + 1 / u) ^ 2 / Real.lambertW ((Δ : ℝ) / u ^ 3)) * (Δ : ℝ) by ring,
      show ((1 + ε) / u) * (Δ : ℝ) = (1 + ε) * (Δ : ℝ) / u by ring]
  have hcount := coloring_count_lower_bound_exp_avg G le_rfl (fun v ↦ (hreg v).le)
    (hasNeighborhoodAvgDegreeAtMost_zero_of_cliqueFree_three htf)
    (by linarith [show (6 : ℝ) ≤ (192 : ℝ) ^ 4 by norm_num])
    (L := fun _ ↦ Finset.range k) (q := fun _ ↦ qv)
    (fun v ↦ by simpa [hreg v, u] using hq_cond) (fun _ ↦ by
      simp only [zero_add, div_one, Finset.card_range, qv]; rw [mul_div_cancel₀ _ h1u_pos.ne'])
  rw [← card_kColoringSet_eq_card_listColoringSet_range] at hcount
  simp only [zero_add, div_one, hreg, Finset.prod_const, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hcount
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hqv_pos : 0 < qv := div_pos hk_pos h1u_pos
  have hlog_card := Real.log_le_log (mul_pos (pow_pos hqv_pos n) (Real.exp_pos _)) hcount
  rw [Real.log_mul (pow_pos hqv_pos n).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
    show Real.log qv = Real.log (k : ℝ) - Real.log (1 + 1 / u) from
      Real.log_div hk_pos.ne' h1u_pos.ne'] at hlog_card
  have hfree_ge :
      Real.log (k : ℝ) - Real.log (1 + 1 / u) - (1 + 1 / u) ^ 2 * (Δ : ℝ) / (2 * (k : ℝ)) ≤
        freeEnergy G k := by
    rw [freeEnergy_def, Nat.card_eq_fintype_card, le_div_iff₀ hn_pos]
    have hterm : (1 + 1 / u) * ((n : ℝ) * ((Δ : ℝ) / (2 * qv))) =
        (1 + 1 / u) ^ 2 * (Δ : ℝ) / (2 * (k : ℝ)) * (n : ℝ) := by
      dsimp [qv]; field_simp [h1u_pos.ne', hk_pos.ne']
    linarith [hlog_card, hterm]
  rw [relativeFreeEnergy_def]
  exact freeEnergy_ratio_aux hη hΔ_pos hu144 hu_eta hk_ge_div hk_ge4 hfree_ge

end CountingAndFreeEnergy

end Papers.arxiv_2303_15367

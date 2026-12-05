module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Tomon, "Coloring lines and Delaunay
   graphs with respect to boxes", arXiv:2301.10129, https://arxiv.org/abs/2301.10129, DOI:
   https://doi.org/10.1002/rsa.21193. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10129.Defs
public import Papers.arxiv_2301_10129.GridBlocks
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Chazelle's Box-Incidence Construction and Separation-Dimension Bounds

This module formalizes Chazelle's Zarankiewicz construction for axis-parallel boxes and the
separation-dimension lower bound from István Tomon's *Coloring lines and Delaunay graphs with
respect to boxes* (`main.tex`, `arXiv:2301.10129`, lines 91–105
and 287–340), under standard Lean axioms:

1. `zarankiewiczGridCount` and `exists_zarankiewicz_params`: asymptotic parameter selection.
2. `card_edgeFinset_pointSetIncidenceGraph`, `free_K22_boxIncidenceGraph_of_subBlock_le_one`, and
   `card_edgeFinset_boxIncidenceGraph_of_generic`: degree sums and `K_{2,2}`-freeness on blocks.
3. `chazelle_box_zarankiewicz`: `K_{2,2}`-free point-box incidence graphs of average degree at
   least `c * (log n / log (log n)) ^ (d - 1)`.
4. `separationDimension_boxIncidenceGraph_le_two_mul` and
   `exists_graph_separationDimension_le_two_mul_avgDegree_ge`: embedding into `ℝ²ᵈ` and graphs of
   separation dimension at most `2 * d` with large average degree.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_10129

open Finset
open scoped SimpleGraph

/-! ### 1. Asymptotic Parameter Selection -/

/-- Grid-block cardinality `(100 * k ^ (2 * d)) ^ (k * (d - 1)) * (tupleSumFinset d k).card`
for Chazelle's `d`-dimensional Zarankiewicz construction (`2 ≤ d`). -/
def zarankiewiczGridCount (d k : ℕ) : ℕ :=
  (100 * k ^ (2 * d)) ^ (k * (d - 1)) * (tupleSumFinset d k).card

/-- Unapplied definitional expansion of `zarankiewiczGridCount`. -/
theorem zarankiewiczGridCount_def : zarankiewiczGridCount =
    fun d k : ℕ ↦ (100 * k ^ (2 * d)) ^ (k * (d - 1)) * (tupleSumFinset d k).card := by rfl

@[simp, grind =] theorem zarankiewiczGridCount_apply (d k : ℕ) : zarankiewiczGridCount d k =
    (100 * k ^ (2 * d)) ^ (k * (d - 1)) * (tupleSumFinset d k).card := by rfl

private lemma lt_zarankiewiczGridCount {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    k < zarankiewiczGridCount d k := by
  rw [zarankiewiczGridCount_apply]
  have hk_pow : k ≤ k ^ (2 * d) := (pow_one k).symm.trans_le (Nat.pow_le_pow_right hk (by omega))
  have hbase : 100 * k ^ (2 * d) ≤ (100 * k ^ (2 * d)) ^ (k * (d - 1)) :=
    (pow_one _).symm.trans_le (Nat.pow_le_pow_right (by positivity) (Nat.mul_pos hk (by omega)))
  exact (by omega : k < 100 * k).trans_le ((Nat.mul_le_mul_left 100 hk_pow).trans
    (hbase.trans (Nat.le_mul_of_pos_right _ (card_tupleSumFinset_pos (by omega)))))

private lemma twentySeven_le_zarankiewiczGridCount_two {d : ℕ} (hd : 2 ≤ d) :
    27 ≤ zarankiewiczGridCount d 2 := by
  rw [zarankiewiczGridCount_apply]
  have hpow : 1 ≤ 2 ^ (2 * d) := Nat.one_le_pow _ _ (by omega)
  have h1 : 100 ≤ (100 * 2 ^ (2 * d)) ^ (2 * (d - 1)) :=
    (by omega : 100 ≤ 100 * 2 ^ (2 * d)).trans
      ((pow_one _).symm.trans_le (Nat.pow_le_pow_right (by positivity) (by omega)))
  exact (by omega : 27 ≤ 100).trans
    (h1.trans (Nat.le_mul_of_pos_right _ (card_tupleSumFinset_pos (by omega))))

private lemma zarankiewiczGridCount_le_self_pow {d K : ℕ} (hd : 2 ≤ d) (hK : 2 ≤ K) :
    zarankiewiczGridCount d K ≤ (10 * d ^ 2 * K) ^ (10 * d ^ 2 * K) := by
  rw [zarankiewiczGridCount_apply]
  let B : ℕ := 100 * K ^ (2 * d); let M : ℕ := 10 * d ^ 2 * K
  have hcard : (tupleSumFinset d K).card ≤ B ^ K :=
    (card_tupleSumFinset_le_pow hd hK).trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans
      ((by dsimp [B]; omega : K ^ (2 * d) ≤ B).trans
        ((pow_one B).symm.trans_le (Nat.pow_le_pow_right (by dsimp [B]; positivity) (by omega)))))
  have hkd : K * (d - 1) + K = K * d := by rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
  have hB_le : B ≤ (10 * K) ^ (2 * d) := by
    dsimp [B]; rw [mul_pow]; exact Nat.mul_le_mul_right _
      ((by norm_num : 100 = 10 ^ 2).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
  have h10K_le : 10 * K ≤ M := Nat.mul_le_mul_right K (by rw [sq]; nlinarith)
  have hexp_le : 2 * d * (K * d) ≤ M := by dsimp [M]; rw [sq]; nlinarith
  calc B ^ (K * (d - 1)) * (tupleSumFinset d K).card
      ≤ B ^ (K * d) := (Nat.mul_le_mul_left _ hcard).trans_eq (by rw [← pow_add, hkd])
    _ ≤ (10 * K) ^ (2 * d * (K * d)) :=
        (Nat.pow_le_pow_left hB_le _).trans_eq (pow_mul _ _ _).symm
    _ ≤ M ^ (2 * d * (K * d)) := Nat.pow_le_pow_left h10K_le _
    _ ≤ M ^ M := Nat.pow_le_pow_right (by dsimp [M]; positivity) hexp_le

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) < Real.exp (-1 / 6) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 6 : ℝ) ≠ 0)]
  rw [show (-1 / 6 : ℝ) = -(1 / 6) by norm_num, Real.exp_neg] at h1
  have hexp : 0 < Real.exp (1 / 6) := Real.exp_pos _
  have h2 : Real.exp (1 / 6) < 6 / 5 := by
    linarith [(mul_lt_mul_of_pos_right h1 hexp).trans_eq (inv_mul_cancel₀ hexp.ne')]
  calc Real.exp 1 = Real.exp ((6 : ℕ) * (1 / 6 : ℝ)) := by norm_num
    _ = Real.exp (1 / 6) ^ 6 := Real.exp_nat_mul (1 / 6) 6
    _ < (6 / 5 : ℝ) ^ 6 := pow_lt_pow_left₀ h2 (Real.exp_nonneg _) (by omega)
    _ < 3 := by norm_num

private lemma one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x :=
  (Real.lt_log_iff_exp_lt (by linarith)).mpr (exp_one_lt_three.trans_le hx)

private lemma one_lt_log_log_of_twentySeven_le {x : ℝ} (hx : 27 ≤ x) :
    1 < Real.log (Real.log x) := by
  have hexp3 : Real.exp 3 < x := calc
    Real.exp 3 = Real.exp ((3 : ℕ) * (1 : ℝ)) := by norm_num
    _ = Real.exp 1 ^ 3 := Real.exp_nat_mul 1 3
    _ < (3 : ℝ) ^ 3 := pow_lt_pow_left₀ exp_one_lt_three (Real.exp_nonneg _) (by omega)
    _ ≤ x := by linarith
  exact one_lt_log_of_three_le ((Real.lt_log_iff_exp_lt (by linarith)).mpr hexp3).le

private lemma log_div_log_log_le_of_le_mul_log {y x : ℝ} (hy : 27 ≤ y) (hx : 1 < x)
    (hle : Real.log y ≤ x * Real.log x) : Real.log y / Real.log (Real.log y) ≤ x := by
  have hlogL : 1 < Real.log (Real.log y) := one_lt_log_log_of_twentySeven_le hy
  have hL : 1 < Real.log y := one_lt_log_of_three_le (by linarith)
  by_contra! hlt
  have hlogx : Real.log x < Real.log (Real.log y) :=
    Real.log_lt_log (by linarith) (hlt.trans (div_lt_self (by linarith) hlogL))
  linarith [(mul_lt_mul'' hlt hlogx (by linarith) (Real.log_pos hx).le).trans_eq
    (div_mul_cancel₀ _ (by linarith))]

/-- For `2 ≤ d`, there exist `c_k > 0` and `n₀ ≥ 3` such that every `n ≥ n₀` admits an integer
parameter `k ≥ 2` with `zarankiewiczGridCount d k ≤ n` and `c_k * (log n / log (log n)) ≤ k`. -/
theorem exists_zarankiewicz_params {d : ℕ} (hd : 2 ≤ d) :
    ∃ c_k : ℝ, 0 < c_k ∧ ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ k : ℕ, 2 ≤ k ∧ zarankiewiczGridCount d k ≤ n ∧
        c_k * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤ (k : ℝ) := by
  let c_k : ℝ := (20 * (d : ℝ) ^ 2)⁻¹; have hc_pos : 0 < c_k := by dsimp [c_k]; positivity
  have hn₀_27 : 27 ≤ zarankiewiczGridCount d 2 := twentySeven_le_zarankiewiczGridCount_two hd
  refine ⟨c_k, hc_pos, zarankiewiczGridCount d 2, by omega, fun n hn ↦ ?_⟩
  let S : Finset ℕ := (Icc 2 n).filter fun k ↦ zarankiewiczGridCount d k ≤ n
  have h2S : 2 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, hn⟩
  let k : ℕ := S.max' ⟨2, h2S⟩
  have hk_mem := mem_filter.mp (S.max'_mem ⟨2, h2S⟩)
  have hk2 : 2 ≤ k := (mem_Icc.mp hk_mem.1).1
  have hgt : n < zarankiewiczGridCount d (k + 1) := by
    by_contra! hle; have := lt_zarankiewiczGridCount hd (k := k + 1) (by omega)
    have := S.le_max' (k + 1) (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩); omega
  let M : ℕ := 10 * d ^ 2 * (k + 1)
  have hn_M : n ≤ M ^ M := hgt.le.trans (zarankiewiczGridCount_le_self_pow hd (by omega))
  have hM2 : 2 ≤ M := by dsimp [M]; rw [sq]; nlinarith
  have hM_gt : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM2
  have hn_27 : (27 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₀_27.trans hn
  have hlog_le : Real.log (n : ℝ) ≤ (M : ℝ) * Real.log (M : ℝ) :=
    (Real.log_le_log (by linarith) (by exact_mod_cast hn_M)).trans_eq (Real.log_pow (M : ℝ) M)
  have hdiv_le := log_div_log_log_le_of_le_mul_log hn_27 hM_gt hlog_le
  have hM_le : (M : ℝ) ≤ 20 * (d : ℝ) ^ 2 * (k : ℝ) := by
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
    rw [show (M : ℝ) = 10 * (d : ℝ) ^ 2 * ((k : ℝ) + 1) by dsimp [M]; push_cast; ring]; nlinarith
  have hd_pos : (0 : ℝ) < 20 * (d : ℝ) ^ 2 := by positivity
  exact ⟨k, hk2, hk_mem.2, ((mul_le_mul_of_nonneg_left hdiv_le hc_pos.le).trans
    (mul_le_mul_of_nonneg_left hM_le hc_pos.le)).trans_eq
      (by dsimp [c_k]; field_simp [hd_pos.ne'])⟩

/-! ### 2. Point-Box Incidence Degree and `K_{2,2}`-Freeness -/

/-- Exact edge count of any finite `pointSetIncidenceGraph P ℱ` as the sum over `p ∈ P` of the
number of sets in `ℱ` containing `p`. -/
theorem card_edgeFinset_pointSetIncidenceGraph {X S : Type*} [SetLike S X]
    (P : Finset X) (ℱ : Finset S) [instDec : ∀ (x : X) (F : S), Decidable (x ∈ F)]
    [instE : Fintype (pointSetIncidenceGraph P ℱ).edgeSet] :
    (pointSetIncidenceGraph P ℱ).edgeFinset.card =
      ∑ p ∈ P, (ℱ.filter fun F ↦ p ∈ F).card := by
  classical
  let G := pointSetIncidenceGraph P ℱ; have hhand := G.sum_degrees_eq_twice_card_edges
  rw [show (@SimpleGraph.edgeFinset _ G instE) = G.edgeFinset from
    congr_arg _ (Subsingleton.elim instE _)]; rw [Fintype.sum_sum_type] at hhand
  have hdegL (p : P) : G.degree (.inl p) = (ℱ.filter fun F ↦ (p : X) ∈ F).card := by
    rw [← G.card_neighborFinset_eq_degree]; symm
    refine card_bij (fun F hF ↦ (.inr ⟨F, (mem_filter.mp hF).1⟩ : P ⊕ ℱ))
      (fun F hF ↦ (G.mem_neighborFinset _ _).mpr
        ((pointSetIncidenceGraph_adj_inl_inr p _).mpr (mem_filter.mp hF).2))
      (fun _ _ _ _ h ↦ by cases h; rfl) ?_
    rintro (q | F) hv
    · exact False.elim
        (pointSetIncidenceGraph_not_adj_inl_inl p q ((G.mem_neighborFinset _ _).mp hv))
    · refine ⟨F.1, mem_filter.mpr ⟨F.2, ?_⟩, rfl⟩
      exact (pointSetIncidenceGraph_adj_inl_inr p F).mp ((G.mem_neighborFinset _ _).mp hv)
  have hdegR (F : ℱ) : G.degree (.inr F) = (P.filter fun p ↦ p ∈ (F : S)).card := by
    rw [← G.card_neighborFinset_eq_degree]; symm
    refine card_bij (fun p hp ↦ (.inl ⟨p, (mem_filter.mp hp).1⟩ : P ⊕ ℱ))
      (fun p hp ↦ (G.mem_neighborFinset _ _).mpr
        ((pointSetIncidenceGraph_adj_inr_inl F _).mpr (mem_filter.mp hp).2))
      (fun _ _ _ _ h ↦ by cases h; rfl) ?_
    rintro (p | G') hv
    · refine ⟨p.1, mem_filter.mpr ⟨p.2, ?_⟩, rfl⟩
      exact (pointSetIncidenceGraph_adj_inr_inl F p).mp ((G.mem_neighborFinset _ _).mp hv)
    · exact False.elim
        (pointSetIncidenceGraph_not_adj_inr_inr F G' ((G.mem_neighborFinset _ _).mp hv))
  have hsumL : (∑ p : P, G.degree (.inl p)) =
      ∑ p ∈ P, (@Finset.filter S (fun F ↦ p ∈ F) (instDec p) ℱ).card := by
    simp_rw [hdegL]; rw [Finset.sum_coe_sort P (fun x ↦ (ℱ.filter fun F ↦ x ∈ F).card)]
  have hsumR : (∑ F : ℱ, G.degree (.inr F)) =
      ∑ p ∈ P, (@Finset.filter S (fun F ↦ p ∈ F) (instDec p) ℱ).card := by
    simp_rw [hdegR]; rw [Finset.sum_coe_sort ℱ (fun F ↦ (P.filter fun p ↦ p ∈ F).card)]
    simp only [Finset.card_filter]; rw [Finset.sum_comm]
  have hEq : (∑ p, G.degree (.inl p)) + (∑ F, G.degree (.inr F)) = 2 * G.edgeFinset.card := by
    convert hhand
  rw [hsumL, hsumR] at hEq; omega

/-- If `P` consists of generic cube points in `[0, m]^d` and every sub-block in
`subBlockFamily d s k` contains at most `1` point of `P`, then
`boxIncidenceGraph P (blockFamily d s k)` is `K_{2,2}`-free. -/
theorem free_K22_boxIncidenceGraph_of_subBlock_le_one {d s k m : ℕ}
    (hd : 1 ≤ d) (hs : 2 ≤ s) (hk : 1 ≤ k) (hm : m = s ^ k)
    {P : Finset (EuclideanSpace ℝ (Fin d))}
    [∀ (B : AxisBox d) (x : EuclideanSpace ℝ (Fin d)), Decidable (x ∈ B)]
    (hgen : ∀ x ∈ P, IsGenericCubePoint d m x)
    (hsub : ∀ B_sub ∈ subBlockFamily d s k, (P.filter (· ∈ B_sub)).card ≤ 1) :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Free
      (boxIncidenceGraph P (blockFamily d s k)) := by
  rw [free_completeBipartiteGraph_two_pointSetIncidenceGraph_iff]
  intro p₁ hp₁ p₂ hp₂ hp B₁ hB₁ B₂ hB₂ hB ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
  obtain ⟨B', hB', hp₁B', hp₂B'⟩ := exists_mem_subBlockFamily_of_two_mem_two_blockFamily
    hd hs hk hm (hgen p₁ hp₁) hB₁ hB₂ hB h₁₁ h₁₂ h₂₁ h₂₂
  exact absurd (hsub B' hB') (not_le_of_gt (Finset.one_lt_card.mpr
    ⟨p₁, Finset.mem_filter.mpr ⟨hp₁, hp₁B'⟩, p₂, Finset.mem_filter.mpr ⟨hp₂, hp₂B'⟩, hp⟩))

/-- If every point of `P` is a generic cube point in `[0, m]^d` (`m = s ^ k`, `2 ≤ s`), then
`boxIncidenceGraph P (blockFamily d s k)` has `P.card * (tupleSumFinset d k).card` edges. -/
theorem card_edgeFinset_boxIncidenceGraph_of_generic {d s k m : ℕ}
    (hs : 2 ≤ s) (hm : m = s ^ k) {P : Finset (EuclideanSpace ℝ (Fin d))}
    [Fintype (boxIncidenceGraph P (blockFamily d s k)).edgeSet]
    (hgen : ∀ x ∈ P, IsGenericCubePoint d m x) :
    (boxIncidenceGraph P (blockFamily d s k)).edgeFinset.card =
      P.card * (tupleSumFinset d k).card := by
  let _ : ∀ (x : EuclideanSpace ℝ (Fin d)) (B : AxisBox d), Decidable (x ∈ B) :=
    fun _ _ ↦ Classical.propDecidable _
  rw [card_edgeFinset_pointSetIncidenceGraph P (blockFamily d s k)]
  exact (Finset.sum_congr rfl fun p hp ↦ card_filter_mem_blockFamily_eq hs hm (hgen p hp)).trans
    (by rw [Finset.sum_const, smul_eq_mul])

/-! ### 3. Chazelle's Zarankiewicz Construction for Boxes -/

private noncomputable def shiftCoord0 {d : ℕ} (hd : 1 ≤ d) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ if i = ⟨0, hd⟩ then x i + δ else x i

private lemma shiftCoord0_apply_zero {d : ℕ} (hd : 1 ≤ d) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : shiftCoord0 hd δ x ⟨0, hd⟩ = x ⟨0, hd⟩ + δ := by
  simp [shiftCoord0]

private lemma shiftCoord0_injective {d : ℕ} (hd : 1 ≤ d) (δ : ℝ) :
    Function.Injective (shiftCoord0 hd δ) := fun x y hxy ↦ by
  ext i; have hi := congr_arg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) hxy
  by_cases h0 : i = ⟨0, hd⟩ <;> simpa [shiftCoord0, h0] using hi

private def shiftAxisBox0 {d : ℕ} (hd : 1 ≤ d) (δ : ℝ) (B : AxisBox d) : AxisBox d where
  lower i := if i = ⟨0, hd⟩ then B.lower i + δ else B.lower i
  upper i := if i = ⟨0, hd⟩ then B.upper i + δ else B.upper i
  lower_le_upper i := by split_ifs <;> linarith [B.lower_le_upper i]

private lemma shiftAxisBox0_injective {d : ℕ} (hd : 1 ≤ d) (δ : ℝ) :
    Function.Injective (shiftAxisBox0 hd δ) := fun B₁ B₂ hB ↦ by
  ext i
  · have hi := congr_arg (fun B : AxisBox d ↦ B.lower i) hB
    by_cases h0 : i = ⟨0, hd⟩ <;> simpa [shiftAxisBox0, h0] using hi
  · have hi := congr_arg (fun B : AxisBox d ↦ B.upper i) hB
    by_cases h0 : i = ⟨0, hd⟩ <;> simpa [shiftAxisBox0, h0] using hi

private lemma mem_shiftAxisBox0_iff {d : ℕ} (hd : 1 ≤ d) (δ : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} {B : AxisBox d} :
    shiftCoord0 hd δ x ∈ shiftAxisBox0 hd δ B ↔ x ∈ B := by
  rw [mem_axisBox_iff, mem_axisBox_iff]; refine forall_congr' fun i ↦ ?_
  dsimp [shiftCoord0, shiftAxisBox0]
  split_ifs <;> constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma exists_chazelle_box_one {d : ℕ} (hd : d = 1) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin d))) (ℬ : Finset (AxisBox d)),
      P.card = n ∧ ℬ.card = n ∧ (∀ B ∈ ℬ, ∀ i : Fin d, B.lower i < B.upper i) ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).Free (boxIncidenceGraph P ℬ) ∧
      (1 : ℝ) ≤ avgDegree (boxIncidenceGraph P ℬ) := by
  classical
  subst hd
  let pt (t : ℕ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (2 * t : ℝ)
  let bx (t : ℕ) : AxisBox 1 := ⟨fun _ ↦ 2 * t, fun _ ↦ 2 * t + 1, fun _ ↦ by linarith⟩
  have hpt_inj : Function.Injective pt := fun a b h ↦ by
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h; simp only [pt] at h0
    exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ))
  have hbx_inj : Function.Injective bx := fun a b h ↦ by
    have h0 := congr_arg (fun B : AxisBox 1 ↦ B.lower 0) h; simp only [bx] at h0
    exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ))
  have hmem_iff (a b : ℕ) : pt a ∈ bx b ↔ a = b := by
    rw [mem_axisBox_iff]; refine ⟨fun h ↦ ?_, fun h ↦ by subst h; intro _; simp [pt, bx]⟩
    obtain ⟨h1, h2⟩ := h 0; simp only [pt, bx] at h1 h2
    have hab1 : b ≤ a := by exact_mod_cast (by linarith : (b : ℝ) ≤ (a : ℝ))
    have hab2 : a < b + 1 := by exact_mod_cast (by linarith : (a : ℝ) < (b : ℝ) + 1)
    omega
  let P := (range n).image pt; let ℬ := (range n).image bx
  have hP_card : P.card = n := by rw [card_image_of_injective _ hpt_inj, card_range]
  have hℬ_card : ℬ.card = n := by rw [card_image_of_injective _ hbx_inj, card_range]
  refine ⟨P, ℬ, hP_card, hℬ_card, ?_, ?_, ?_⟩
  · intro B hB _; rcases mem_image.mp hB with ⟨_, _, rfl⟩; simp [bx]
  · rw [free_completeBipartiteGraph_two_pointSetIncidenceGraph_iff]
    intro p₁ hp₁ _ _ _ B₁ hB₁ B₂ hB₂ hB ⟨h₁₁, h₁₂, _, _⟩
    rcases mem_image.mp hp₁ with ⟨a, _, rfl⟩; rcases mem_image.mp hB₁ with ⟨b₁, _, rfl⟩
    rcases mem_image.mp hB₂ with ⟨b₂, _, rfl⟩
    rw [hmem_iff] at h₁₁ h₁₂; exact hB (by rw [← h₁₁, ← h₁₂])
  · rw [avgDegree_def, card_edgeFinset_pointSetIncidenceGraph P ℬ]
    have hedge : (∑ p ∈ P, (ℬ.filter fun B ↦ p ∈ B).card) = n := by
      rw [show P = (range n).image pt from rfl, sum_image (fun _ _ _ _ h ↦ hpt_inj h)]
      refine (sum_congr rfl (g := fun _ ↦ 1) fun a ha ↦ ?_).trans (by simp)
      have heq : (ℬ.filter fun B ↦ pt a ∈ B) = {bx a} := by
        ext B; simp only [mem_filter, ℬ, mem_image, mem_range, mem_singleton]
        exact ⟨fun ⟨⟨b, _, hbB⟩, hmem⟩ ↦ by subst hbB; rw [(hmem_iff a b).mp hmem],
          fun h ↦ by subst h; exact ⟨⟨a, mem_range.mp ha, rfl⟩, (hmem_iff a a).mpr rfl⟩⟩
      rw [heq, card_singleton]
    have hV : Fintype.card (P ⊕ ℬ) = 2 * n := by
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, hP_card, hℬ_card]; omega
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hedge, hV]; push_cast; exact le_of_eq (by field_simp [hn_ne])

private lemma exists_replicate_slice_boxIncidenceGraph {d nk m deg₀ n : ℕ}
    (hd : 1 ≤ d) (hnk_pos : 0 < nk) (hnk_le : nk ≤ n)
    {P₀ : Finset (EuclideanSpace ℝ (Fin d))} {ℬ₀ : Finset (AxisBox d)}
    (hP₀_card : P₀.card = nk) (hℬ₀_card : ℬ₀.card = nk)
    (hP₀_cube : ∀ x ∈ P₀, 0 < x ⟨0, hd⟩ ∧ x ⟨0, hd⟩ < (m : ℝ))
    (hℬ₀_cube : ∀ A ∈ ℬ₀,
      (0 : ℝ) ≤ A.lower ⟨0, hd⟩ ∧ A.upper ⟨0, hd⟩ ≤ (m : ℝ) ∧ ∀ i : Fin d, A.lower i < A.upper i)
    (hfree₀ : (completeBipartiteGraph (Fin 2) (Fin 2)).Free (boxIncidenceGraph P₀ ℬ₀))
    (hdeg₀ : ∀ x ∈ P₀, ∀ [DecidablePred fun A : AxisBox d ↦ x ∈ A],
      (ℬ₀.filter fun A ↦ x ∈ A).card = deg₀) :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin d))) (ℬ : Finset (AxisBox d)),
      P.card = n ∧ ℬ.card = n ∧ (∀ B ∈ ℬ, ∀ i : Fin d, B.lower i < B.upper i) ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).Free (boxIncidenceGraph P ℬ) ∧
      (deg₀ : ℝ) / 2 ≤ avgDegree (boxIncidenceGraph P ℬ) := by
  classical
  let q : ℕ := n / nk; let r : ℕ := n % nk
  have hq1 : 1 ≤ q := Nat.div_pos hnk_le hnk_pos
  have hqr : q * nk + r = n := Nat.div_add_mod' n nk; have hr_lt : r < nk := Nat.mod_lt n hnk_pos
  obtain ⟨Prem, hPrem_sub, hPrem_card⟩ := exists_subset_card_eq (by omega : r ≤ P₀.card)
  obtain ⟨ℬrem, hℬrem_sub, hℬrem_card⟩ := exists_subset_card_eq (by omega : r ≤ ℬ₀.card)
  let W : ℝ := (m : ℝ) + 1; have hW_pos : 0 < W := by positivity
  let i₀ : Fin d := ⟨0, hd⟩
  let Psl (j : ℕ) := (if j < q then P₀ else Prem).image (shiftCoord0 hd ((j : ℝ) * W))
  let ℬsl (j : ℕ) := (if j < q then ℬ₀ else ℬrem).image (shiftAxisBox0 hd ((j : ℝ) * W))
  have hPsl_sub (j : ℕ) : (if j < q then P₀ else Prem) ⊆ P₀ := by split_ifs <;> simp [hPrem_sub]
  have hℬsl_sub (j : ℕ) : (if j < q then ℬ₀ else ℬrem) ⊆ ℬ₀ := by split_ifs <;> simp [hℬrem_sub]
  have hPsl_bds {j : ℕ} {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Psl j) :
      (j : ℝ) * W < y i₀ ∧ y i₀ < ((j + 1 : ℕ) : ℝ) * W := by
    rcases mem_image.mp hy with ⟨x, hx, rfl⟩; obtain ⟨hx0, hxm⟩ := hP₀_cube x (hPsl_sub j hx)
    rw [shiftCoord0_apply_zero]; push_cast; exact ⟨by linarith, by dsimp [W]; linarith⟩
  have hℬsl_bds {j : ℕ} {B : AxisBox d} (hB : B ∈ ℬsl j) :
      (j : ℝ) * W ≤ B.lower i₀ ∧ B.upper i₀ < ((j + 1 : ℕ) : ℝ) * W := by
    rcases mem_image.mp hB with ⟨A, hA, rfl⟩; obtain ⟨hA0, hAm, -⟩ := hℬ₀_cube A (hℬsl_sub j hA)
    simp only [shiftAxisBox0, i₀, ↓reduceIte]; push_cast
    exact ⟨by linarith, by dsimp [W]; linarith⟩
  have hslab {j₁ j₂ : ℕ} {z : ℝ} (hl₁ : (j₁ : ℝ) * W ≤ z) (hu₁ : z < ((j₁ + 1 : ℕ) : ℝ) * W)
      (hl₂ : (j₂ : ℝ) * W ≤ z) (hu₂ : z < ((j₂ + 1 : ℕ) : ℝ) * W) : j₁ = j₂ := by
    have := Nat.cast_lt.mp (lt_of_mul_lt_mul_right (hl₁.trans_lt hu₂) hW_pos.le)
    have := Nat.cast_lt.mp (lt_of_mul_lt_mul_right (hl₂.trans_lt hu₁) hW_pos.le); omega
  have hPsl_disj : Set.PairwiseDisjoint ↑(range (q + 1)) Psl := fun _ _ _ _ hne ↦
    disjoint_left.mpr fun _ hy₁ hy₂ ↦
      hne (hslab (hPsl_bds hy₁).1.le (hPsl_bds hy₁).2 (hPsl_bds hy₂).1.le (hPsl_bds hy₂).2)
  have hℬsl_disj : Set.PairwiseDisjoint ↑(range (q + 1)) ℬsl := fun _ _ _ _ hne ↦
    disjoint_left.mpr fun B hB₁ hB₂ ↦
      have hb := B.lower_le_upper i₀
      hne (hslab (hℬsl_bds hB₁).1 (hb.trans_lt (hℬsl_bds hB₁).2)
        (hℬsl_bds hB₂).1 (hb.trans_lt (hℬsl_bds hB₂).2))
  let Pmain := (range q).biUnion Psl
  let P := (range (q + 1)).biUnion Psl; let ℬ := (range (q + 1)).biUnion ℬsl
  have hPmain_sum : (∑ j ∈ range q, (Psl j).card) = q * nk :=
    (sum_congr rfl (g := fun _ ↦ nk) fun j hj ↦ by
      simp only [Psl, mem_range.mp hj, ↓reduceIte,
        card_image_of_injective _ (shiftCoord0_injective hd _), hP₀_card]).trans (by simp)
  have hP_card : P.card = n := by
    rw [card_biUnion hPsl_disj, sum_range_succ, hPmain_sum]
    simp only [Psl, lt_irrefl, ↓reduceIte,
      card_image_of_injective _ (shiftCoord0_injective hd _), hPrem_card, hqr]
  have hℬ_card : ℬ.card = n := by
    have hmain : (∑ j ∈ range q, (ℬsl j).card) = q * nk :=
      (sum_congr rfl (g := fun _ ↦ nk) fun j hj ↦ by
        simp only [ℬsl, mem_range.mp hj, ↓reduceIte,
          card_image_of_injective _ (shiftAxisBox0_injective hd _), hℬ₀_card]).trans (by simp)
    rw [card_biUnion hℬsl_disj, sum_range_succ, hmain]
    simp only [ℬsl, lt_irrefl, ↓reduceIte,
      card_image_of_injective _ (shiftAxisBox0_injective hd _), hℬrem_card, hqr]
  refine ⟨P, ℬ, hP_card, hℬ_card, ?_, ?_, ?_⟩
  · intro B hB i
    rcases mem_biUnion.mp hB with ⟨j, _, hBj⟩; rcases mem_image.mp hBj with ⟨A, hA, rfl⟩
    have hAi := (hℬ₀_cube A (hℬsl_sub j hA)).2.2 i; dsimp [shiftAxisBox0]; split_ifs <;> linarith
  · rw [free_completeBipartiteGraph_two_pointSetIncidenceGraph_iff]
    intro y₁ hy₁ y₂ hy₂ hy B₁ hB₁ B₂ hB₂ hB ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
    rcases mem_biUnion.mp hy₁ with ⟨j₁, _, hy₁j⟩; rcases mem_biUnion.mp hy₂ with ⟨j₂, _, hy₂j⟩
    rcases mem_biUnion.mp hB₁ with ⟨l₁, _, hB₁l⟩; rcases mem_biUnion.mp hB₂ with ⟨l₂, _, hB₂l⟩
    have hjl {j l} {y} {B} (hyj : y ∈ Psl j) (hBl : B ∈ ℬsl l) (hmem : y ∈ B) : j = l :=
      hslab (hPsl_bds hyj).1.le (hPsl_bds hyj).2
        ((hℬsl_bds hBl).1.trans (mem_axisBox_iff.mp hmem i₀).1)
        ((mem_axisBox_iff.mp hmem i₀).2.trans_lt (hℬsl_bds hBl).2)
    have hj₁l₁ := hjl hy₁j hB₁l h₁₁; have hj₁l₂ := hjl hy₁j hB₂l h₁₂
    have hj₂l₁ := hjl hy₂j hB₁l h₂₁; subst hj₁l₁; subst hj₁l₂; subst hj₂l₁
    rcases mem_image.mp hy₁j with ⟨x₁, hx₁, rfl⟩; rcases mem_image.mp hy₂j with ⟨x₂, hx₂, rfl⟩
    rcases mem_image.mp hB₁l with ⟨A₁, hA₁, rfl⟩; rcases mem_image.mp hB₂l with ⟨A₂, hA₂, rfl⟩
    rw [mem_shiftAxisBox0_iff] at h₁₁ h₁₂ h₂₁ h₂₂
    exact free_completeBipartiteGraph_two_pointSetIncidenceGraph_iff.mp hfree₀
      x₁ (hPsl_sub _ hx₁) x₂ (hPsl_sub _ hx₂) (fun h ↦ hy (congr_arg _ h))
      A₁ (hℬsl_sub _ hA₁) A₂ (hℬsl_sub _ hA₂) (fun h ↦ hB (congr_arg _ h)) ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
  · have hrange_sub : range q ⊆ range (q + 1) := range_mono (Nat.le_succ q)
    have hPmain_sub : Pmain ⊆ P := biUnion_subset_biUnion_of_subset_left Psl hrange_sub
    have hPmain_card : Pmain.card = q * nk := by
      rw [card_biUnion (hPsl_disj.subset hrange_sub), hPmain_sum]
    have hedge_ge : q * nk * deg₀ ≤ (boxIncidenceGraph P ℬ).edgeFinset.card := by
      rw [card_edgeFinset_pointSetIncidenceGraph P ℬ]
      calc q * nk * deg₀ = ∑ _y ∈ Pmain, deg₀ := by rw [sum_const, hPmain_card, smul_eq_mul]
        _ ≤ ∑ y ∈ Pmain, (ℬ.filter fun B ↦ y ∈ B).card := sum_le_sum fun y hy ↦ by
            rcases mem_biUnion.mp hy with ⟨j, hj, hyj⟩; have hj_lt : j < q := mem_range.mp hj
            simp only [Psl, hj_lt, ↓reduceIte] at hyj; rcases mem_image.mp hyj with ⟨x, hx, rfl⟩
            have hℬj_sub : ℬ₀.image (shiftAxisBox0 hd ((j : ℝ) * W)) ⊆ ℬ :=
              by simpa [ℬsl, hj_lt] using subset_biUnion_of_mem ℬsl (hrange_sub hj)
            refine (hdeg₀ x hx).symm.trans_le ((card_bij
              (fun A _ ↦ shiftAxisBox0 hd ((j : ℝ) * W) A)
              (fun A hA ↦ mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hA).1,
                (mem_shiftAxisBox0_iff hd _).mpr (mem_filter.mp hA).2⟩)
              (fun _ _ _ _ h ↦ shiftAxisBox0_injective hd _ h) fun B hB ↦ ?_).trans_le
              (card_le_card (filter_subset_filter _ hℬj_sub)))
            rcases mem_image.mp (mem_filter.mp hB).1 with ⟨A, hA, rfl⟩
            exact ⟨A, mem_filter.mpr
              ⟨hA, (mem_shiftAxisBox0_iff hd _).mp (mem_filter.mp hB).2⟩, rfl⟩
        _ ≤ ∑ y ∈ P, (ℬ.filter fun B ↦ y ∈ B).card :=
            sum_le_sum_of_subset_of_nonneg hPmain_sub fun _ _ _ ↦ Nat.zero_le _
    have hV_card : Fintype.card (P ⊕ ℬ) = 2 * n := by
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, hP_card, hℬ_card]; omega
    have h2qnk : n ≤ 2 * (q * nk) := by
      have := hr_lt.trans_le (Nat.le_mul_of_pos_left nk hq1); omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnum : (n : ℝ) * (deg₀ : ℝ) ≤ 2 * ((boxIncidenceGraph P ℬ).edgeFinset.card : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right _ h2qnk).trans
        ((by ring : (2 * (q * nk)) * deg₀ = 2 * (q * nk * deg₀)).trans_le
          (Nat.mul_le_mul_left 2 hedge_ge))
    rw [avgDegree_def, hV_card, div_le_div_iff₀ (by norm_num) (by push_cast; positivity)]
    push_cast; linarith

private lemma exists_chazelle_box_strict {d : ℕ} (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ (P : Finset (EuclideanSpace ℝ (Fin d))) (ℬ : Finset (AxisBox d)),
        P.card = n ∧ ℬ.card = n ∧ (∀ B ∈ ℬ, ∀ i : Fin d, B.lower i < B.upper i) ∧
        (completeBipartiteGraph (Fin 2) (Fin 2)).Free (boxIncidenceGraph P ℬ) ∧
        c * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 1) ≤
          avgDegree (boxIncidenceGraph P ℬ) := by
  by_cases hd1 : d = 1
  · refine ⟨1, zero_lt_one, 3, le_rfl, fun n hn ↦ ?_⟩
    obtain ⟨P, ℬ, hPc, hℬc, hpos, hfree, havg⟩ := exists_chazelle_box_one hd1 n (by omega)
    exact ⟨P, ℬ, hPc, hℬc, hpos, hfree, by simpa [hd1] using havg⟩
  have hd2 : 2 ≤ d := by omega
  classical
  obtain ⟨c_k, hc_k, n₀, hn₀3, hparams⟩ := exists_zarankiewicz_params hd2
  let c : ℝ := c_k ^ (d - 1) / (2 * (Nat.factorial (d - 1) : ℝ))
  refine ⟨c, by dsimp [c]; positivity, n₀, hn₀3, fun n hn ↦ ?_⟩
  obtain ⟨k, hk2, hnk_le, hk_lb⟩ := hparams n hn
  obtain ⟨s, hs_def⟩ : ∃ s : ℕ, s = 100 * k ^ (2 * d) := ⟨_, rfl⟩
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = s ^ k := ⟨_, rfl⟩
  have hs2 : 2 ≤ s := by have := Nat.one_le_pow (2 * d) k (by omega); omega
  have hm1 : 1 ≤ m := hm_def ▸ Nat.one_le_pow k s (by omega)
  have hnk_eq : zarankiewiczGridCount d k = m ^ (d - 1) * (tupleSumFinset d k).card := by
    rw [zarankiewiczGridCount_apply, hm_def, hs_def, ← pow_mul]
  have hnk_pos : 0 < zarankiewiczGridCount d k :=
    hnk_eq ▸ Nat.mul_pos (Nat.pow_pos hm1) (card_tupleSumFinset_pos hd)
  obtain ⟨P₀, hP₀_card, hP₀_gen, hP₀_sub, -⟩ :=
    exists_pointset_blocks hd2 hk2 hs_def.symm.le hm_def hnk_eq
  have hℬ₀_card : (blockFamily d s k).card = zarankiewiczGridCount d k := by
    rw [card_blockFamily hd hs2 hm_def, hnk_eq, mul_comm]
  obtain ⟨P, ℬ, hPc, hℬc, hpos, hfree, havg_ge⟩ :=
    exists_replicate_slice_boxIncidenceGraph hd hnk_pos hnk_le hP₀_card hℬ₀_card
      (fun x hx ↦ ⟨(isGenericCubePoint_iff.mp (hP₀_gen x hx) ⟨0, hd⟩).1,
        (isGenericCubePoint_iff.mp (hP₀_gen x hx) ⟨0, hd⟩).2.1⟩)
      (fun A hA ↦ ⟨(lower_nonneg_upper_le_of_mem_blockFamily (by omega) hm_def hA ⟨0, hd⟩).1,
        (lower_nonneg_upper_le_of_mem_blockFamily (by omega) hm_def hA ⟨0, hd⟩).2.1,
        fun i ↦ (lower_nonneg_upper_le_of_mem_blockFamily (by omega) hm_def hA i).2.2⟩)
      (free_K22_boxIncidenceGraph_of_subBlock_le_one hd hs2 (by omega) hm_def hP₀_gen hP₀_sub)
      (fun x hx _ ↦ card_filter_mem_blockFamily_eq hs2 hm_def (hP₀_gen x hx))
  refine ⟨P, ℬ, hPc, hℬc, hpos, hfree, ?_⟩
  have hTk_lb := pow_div_factorial_le_card_tupleSumFinset (k := k) hd
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₀3.trans hn
  have hratio_nn : 0 ≤ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) :=
    div_nonneg (by linarith [one_lt_log_of_three_le hn3])
      (Real.log_pos (one_lt_log_of_three_le hn3)).le
  have hpow_lb : c_k ^ (d - 1) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 1) ≤
      (k : ℝ) ^ (d - 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg hc_k.le hratio_nn) hk_lb (d - 1)
  have hfac_pos : (0 : ℝ) < (Nat.factorial (d - 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  calc c * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 1)
      = (c_k ^ (d - 1) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 1)) /
          (2 * (Nat.factorial (d - 1) : ℝ)) := by dsimp [c]; ring
    _ ≤ (k : ℝ) ^ (d - 1) / (2 * (Nat.factorial (d - 1) : ℝ)) := by gcongr
    _ = ((k : ℝ) ^ (d - 1) / (Nat.factorial (d - 1) : ℝ)) / 2 := by field_simp [hfac_pos.ne']
    _ ≤ ((tupleSumFinset d k).card : ℝ) / 2 := by gcongr
    _ ≤ avgDegree (boxIncidenceGraph P ℬ) := havg_ge

/-- Chazelle's Zarankiewicz construction for boxes: for every `d ≥ 1`, there exist `c > 0` and
`n₀` such that for all `n ≥ n₀`, there exist `n` points `P` and `n` closed axis-parallel boxes `ℬ`
in `ℝᵈ` whose incidence graph `boxIncidenceGraph P ℬ` is `K_{2,2}`-free of average degree at least
`c * (log n / log (log n)) ^ (d - 1)`. -/
theorem chazelle_box_zarankiewicz {d : ℕ} (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ (P : Finset (EuclideanSpace ℝ (Fin d))) (ℬ : Finset (AxisBox d)),
        P.card = n ∧ ℬ.card = n ∧
        (completeBipartiteGraph (Fin 2) (Fin 2)).Free (boxIncidenceGraph P ℬ) ∧
        c * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 1) ≤
          avgDegree (boxIncidenceGraph P ℬ) := by
  obtain ⟨c, hc, n₀, _, h⟩ := exists_chazelle_box_strict hd
  exact ⟨c, hc, n₀, fun n hn ↦
    let ⟨P, ℬ, hPc, hℬc, _, hfree, havg⟩ := h n hn; ⟨P, ℬ, hPc, hℬc, hfree, havg⟩⟩

/-! ### 4. Separation-Dimension Bridge and Lower-Bound Graphs -/

private lemma separationDimension_boxIncidenceGraph_le_two_mul_of_lt {d : ℕ} (hd : 1 ≤ d)
    {P : Finset (EuclideanSpace ℝ (Fin d))} {ℬ : Finset (AxisBox d)}
    (hpos : ∀ B ∈ ℬ, ∀ i : Fin d, B.lower i < B.upper i)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin 2)).Free (boxIncidenceGraph P ℬ)) :
    separationDimension (boxIncidenceGraph P ℬ) ≤ 2 * d := by
  rw [separationDimension_le_iff (by omega : 1 ≤ 2 * d), hasBoxSeparatingEmbedding_def]
  let inlIdx (i : Fin d) : Fin (2 * d) := ⟨i.val, by omega⟩
  let inrIdx (i : Fin d) : Fin (2 * d) := ⟨i.val + d, by omega⟩
  let φFun : P ⊕ ℬ → Fin (2 * d) → ℝ
    | .inl p, j => if hj : j.val < d then p.1 ⟨j.val, hj⟩ else -p.1 ⟨j.val - d, by omega⟩
    | .inr B, j => if hj : j.val < d then B.1.upper ⟨j.val, hj⟩
        else -B.1.lower ⟨j.val - d, by omega⟩
  have hφ_inl_L (p : P) (i : Fin d) : φFun (.inl p) (inlIdx i) = p.1 i := by
    simp [φFun, inlIdx, i.isLt]
  have hφ_inl_R (p : P) (i : Fin d) : φFun (.inl p) (inrIdx i) = -p.1 i := by simp [φFun, inrIdx]
  have hφ_inr_L (B : ℬ) (i : Fin d) : φFun (.inr B) (inlIdx i) = B.1.upper i := by
    simp [φFun, inlIdx, i.isLt]
  have hφ_inr_R (B : ℬ) (i : Fin d) : φFun (.inr B) (inrIdx i) = -B.1.lower i := by
    simp [φFun, inrIdx]
  have hno_eq (p : P) (B : ℬ)
      (heq : (WithLp.toLp 2 (φFun (.inl p)) : EuclideanSpace ℝ (Fin (2 * d))) =
        WithLp.toLp 2 (φFun (.inr B))) : False := by
    let i₀ : Fin d := ⟨0, hd⟩
    have hL : φFun (.inl p) (inlIdx i₀) = φFun (.inr B) (inlIdx i₀) :=
      congr_arg (fun z : EuclideanSpace ℝ (Fin (2 * d)) ↦ z (inlIdx i₀)) heq
    have hR : φFun (.inl p) (inrIdx i₀) = φFun (.inr B) (inrIdx i₀) :=
      congr_arg (fun z : EuclideanSpace ℝ (Fin (2 * d)) ↦ z (inrIdx i₀)) heq
    rw [hφ_inl_L, hφ_inr_L] at hL; rw [hφ_inl_R, hφ_inr_R] at hR; linarith [hpos B.1 B.2 i₀]
  let φ : (P ⊕ ℬ) ↪ EuclideanSpace ℝ (Fin (2 * d)) :=
    { toFun v := WithLp.toLp 2 (φFun v)
      inj' := by
        rintro (p₁ | B₁) (p₂ | B₂) heq
        · congr 1; apply Subtype.ext; ext i
          simpa [hφ_inl_L] using
            congr_arg (fun z : EuclideanSpace ℝ (Fin (2 * d)) ↦ z (inlIdx i)) heq
        · exact False.elim (hno_eq p₁ B₂ heq)
        · exact False.elim (hno_eq p₂ B₁ heq.symm)
        · congr 1; apply Subtype.ext; ext i
          · have hR : φFun (.inr B₁) (inrIdx i) = φFun (.inr B₂) (inrIdx i) :=
              congr_arg (fun z : EuclideanSpace ℝ (Fin (2 * d)) ↦ z (inrIdx i)) heq
            rw [hφ_inr_R, hφ_inr_R] at hR; linarith
          · simpa [hφ_inr_L] using
              congr_arg (fun z : EuclideanSpace ℝ (Fin (2 * d)) ↦ z (inlIdx i)) heq }
  have hle_of_mem {p : P} {B : ℬ} (hpB : p.1 ∈ B.1) (j : Fin (2 * d)) :
      φ (.inl p) j ≤ φ (.inr B) j := by
    change φFun (.inl p) j ≤ φFun (.inr B) j
    by_cases hj : j.val < d
    · simp only [φFun, hj, ↓reduceDIte]; exact (mem_axisBox_iff.mp hpB ⟨j.val, hj⟩).2
    · simp only [φFun, hj, ↓reduceDIte, neg_le_neg_iff]
      exact (mem_axisBox_iff.mp hpB ⟨j.val - d, by omega⟩).1
  have hspan_bds {p : P} {B : ℬ} (hpB : p.1 ∈ B.1) {z : EuclideanSpace ℝ (Fin (2 * d))}
      (hz : z ∈ AxisBox.span (φ (.inl p)) (φ (.inr B))) (j : Fin (2 * d)) :
      φ (.inl p) j ≤ z j ∧ z j ≤ φ (.inr B) j := by
    obtain ⟨h1, h2⟩ := AxisBox.mem_span_iff.mp hz j; have hle := hle_of_mem hpB j
    exact ⟨(min_eq_left hle) ▸ h1, (max_eq_right hle) ▸ h2⟩
  have hcross {p p' : P} {B B' : ℬ} {z : EuclideanSpace ℝ (Fin (2 * d))}
      (hpB : p.1 ∈ B.1) (hp'B' : p'.1 ∈ B'.1)
      (hz : z ∈ AxisBox.span (φ (.inl p)) (φ (.inr B)))
      (hz' : z ∈ AxisBox.span (φ (.inl p')) (φ (.inr B'))) : p.1 ∈ B'.1 := by
    rw [mem_axisBox_iff]; intro i
    have hL : φFun (.inl p) (inlIdx i) ≤ φFun (.inr B') (inlIdx i) :=
      (hspan_bds hpB hz (inlIdx i)).1.trans (hspan_bds hp'B' hz' (inlIdx i)).2
    have hR : φFun (.inl p) (inrIdx i) ≤ φFun (.inr B') (inrIdx i) :=
      (hspan_bds hpB hz (inrIdx i)).1.trans (hspan_bds hp'B' hz' (inrIdx i)).2
    rw [hφ_inl_L, hφ_inr_L] at hL; rw [hφ_inl_R, hφ_inr_R, neg_le_neg_iff] at hR; exact ⟨hR, hL⟩
  refine ⟨φ, fun x y x' y' hxy hx'y' hdisj ↦ ?_⟩
  have hedge_norm {u v : P ⊕ ℬ} (huv : (boxIncidenceGraph P ℬ).Adj u v) :
      ∃ (p : P) (B : ℬ), p.1 ∈ B.1 ∧ ({u, v} : Set (P ⊕ ℬ)) = {.inl p, .inr B} ∧
        AxisBox.span (φ u) (φ v) = AxisBox.span (φ (.inl p)) (φ (.inr B)) := by
    rcases u with p | B <;> rcases v with q | A
    · exact False.elim (pointSetIncidenceGraph_not_adj_inl_inl p q huv)
    · exact ⟨p, A, (pointSetIncidenceGraph_adj_inl_inr p A).mp huv, rfl, rfl⟩
    · exact ⟨q, B, (pointSetIncidenceGraph_adj_inr_inl B q).mp huv,
        Set.pair_comm _ _, AxisBox.span_comm _ _⟩
    · exact False.elim (pointSetIncidenceGraph_not_adj_inr_inr B A huv)
  obtain ⟨p, B, hpB, hset1, hspan1⟩ := hedge_norm hxy
  obtain ⟨p', B', hp'B', hset2, hspan2⟩ := hedge_norm hx'y'
  rw [hset1, hset2] at hdisj; rw [hspan1, hspan2]
  exact Set.disjoint_left.mpr fun z hz hz' ↦
    free_completeBipartiteGraph_two_pointSetIncidenceGraph_iff.mp hfree
      p.1 p.2 p'.1 p'.2 (fun h ↦ Set.disjoint_left.mp hdisj
        (Or.inl rfl) (Or.inl (congr_arg Sum.inl (Subtype.ext h))))
      B.1 B.2 B'.1 B'.2 (fun h ↦ Set.disjoint_left.mp hdisj
        (Or.inr rfl) (Or.inr (congr_arg Sum.inr (Subtype.ext h))))
      ⟨hpB, hcross hpB hp'B' hz hz', hcross hp'B' hpB hz' hz, hp'B'⟩

/-- For `1 ≤ d`, every `K_{2,2}`-free point–box incidence graph `boxIncidenceGraph P ℬ` in `ℝᵈ`
has `separationDimension (boxIncidenceGraph P ℬ) ≤ 2 * d` via `ε`-inflation and the Tomon–Zakharov
embedding `p ↦ (p, -p)`, `B ↦ (B.upper, -B.lower)` into `ℝ²ᵈ`. -/
theorem separationDimension_boxIncidenceGraph_le_two_mul {d : ℕ} (hd : 1 ≤ d)
    {P : Finset (EuclideanSpace ℝ (Fin d))} {ℬ : Finset (AxisBox d)}
    (hfree : (completeBipartiteGraph (Fin 2) (Fin 2)).Free (boxIncidenceGraph P ℬ)) :
    separationDimension (boxIncidenceGraph P ℬ) ≤ 2 * d := by
  classical
  let triples := P ×ˢ ℬ ×ˢ (univ : Finset (Fin d))
  let gaps : Finset ℝ :=
    (triples.image fun x ↦ x.2.1.lower x.2.2 - x.1 x.2.2) ∪
    (triples.image fun x ↦ x.1 x.2.2 - x.2.1.upper x.2.2)
  let posGaps : Finset ℝ := gaps.filter (0 < ·)
  let ε : ℝ := if h : posGaps.Nonempty then posGaps.min' h / 2 else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    split_ifs with h
    · exact half_pos (mem_filter.mp (min'_mem posGaps h)).2
    · norm_num
  have hε_lt : ∀ x ∈ gaps, 0 < x → ε < x := fun x hx hxpos ↦ by
    have hmem : x ∈ posGaps := mem_filter.mpr ⟨hx, hxpos⟩
    have hne : posGaps.Nonempty := ⟨x, hmem⟩
    have hmin : posGaps.min' hne ≤ x := min'_le posGaps x hmem
    have hmin_pos : 0 < posGaps.min' hne := (mem_filter.mp (min'_mem posGaps hne)).2
    simp only [ε, hne, ↓reduceDIte]; linarith
  let inflate : AxisBox d → AxisBox d := fun B ↦
    ⟨fun i ↦ B.lower i - ε, fun i ↦ B.upper i + ε, fun i ↦ by linarith [B.lower_le_upper i]⟩
  have hinflate_inj : Function.Injective inflate := fun B₁ B₂ h ↦ by
    ext i
    · have := congr_arg (fun B : AxisBox d ↦ B.lower i) h; dsimp [inflate] at this; linarith
    · have := congr_arg (fun B : AxisBox d ↦ B.upper i) h; dsimp [inflate] at this; linarith
  have hinflate_mem {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ P) {B : AxisBox d} (hB : B ∈ ℬ) :
      p ∈ inflate B ↔ p ∈ B := by
    rw [mem_axisBox_iff, mem_axisBox_iff]
    refine ⟨fun h i ↦ ?_, fun h i ↦ ⟨by linarith [(h i).1], by linarith [(h i).2]⟩⟩
    obtain ⟨hlo, hhi⟩ := h i
    dsimp [inflate] at hlo hhi
    have htri : (p, B, i) ∈ triples := mem_product.mpr ⟨hp, mem_product.mpr ⟨hB, mem_univ i⟩⟩
    constructor
    · by_contra! hlt
      have hg : B.lower i - p i ∈ gaps := mem_union_left _ (mem_image.mpr ⟨(p, B, i), htri, rfl⟩)
      linarith [hε_lt _ hg (by linarith)]
    · by_contra! hlt
      have hg : p i - B.upper i ∈ gaps := mem_union_right _ (mem_image.mpr ⟨(p, B, i), htri, rfl⟩)
      linarith [hε_lt _ hg (by linarith)]
  let ℬ' : Finset (AxisBox d) := ℬ.image inflate
  let eB : ℬ ≃ ℬ' := Equiv.ofBijective
    (fun B : ℬ ↦ ⟨inflate B.1, mem_image_of_mem inflate B.2⟩)
    ⟨fun B₁ B₂ h ↦ Subtype.ext (hinflate_inj (congr_arg Subtype.val h)),
     fun ⟨B', hB'⟩ ↦ let ⟨B, hB, hEq⟩ := mem_image.mp hB'; ⟨⟨B, hB⟩, Subtype.ext hEq⟩⟩
  let e : boxIncidenceGraph P ℬ ≃g boxIncidenceGraph P ℬ' :=
    { toEquiv := Equiv.sumCongr (Equiv.refl P) eB
      map_rel_iff' := by
        rintro (p₁ | B₁) (p₂ | B₂)
        · simp [pointSetIncidenceGraph_not_adj_inl_inl]
        · rw [Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, Equiv.sumCongr_apply,
            Sum.map_inr, pointSetIncidenceGraph_adj_inl_inr, pointSetIncidenceGraph_adj_inl_inr]
          exact hinflate_mem p₁.2 B₂.2
        · rw [Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCongr_apply, Sum.map_inl,
            Equiv.refl_apply, pointSetIncidenceGraph_adj_inr_inl,
            pointSetIncidenceGraph_adj_inr_inl]
          exact hinflate_mem p₂.2 B₁.2
        · simp [pointSetIncidenceGraph_not_adj_inr_inr] }
  have hpos' : ∀ B' ∈ ℬ', ∀ i : Fin d, B'.lower i < B'.upper i := fun B' hB' i ↦ by
    rcases mem_image.mp hB' with ⟨B, _, rfl⟩
    dsimp [inflate]; linarith [B.lower_le_upper i]
  have hfree' : (completeBipartiteGraph (Fin 2) (Fin 2)).Free (boxIncidenceGraph P ℬ') :=
    fun ⟨f⟩ ↦ hfree ⟨e.symm.toCopy.comp f⟩
  rw [separationDimension_congr e]
  exact separationDimension_boxIncidenceGraph_le_two_mul_of_lt hd hpos' hfree'

private lemma hasBoxSeparatingEmbedding_sum_bot_unit {V : Type*} [Finite V]
    {G : SimpleGraph V} {D : ℕ} (hD : 1 ≤ D) (hG : HasBoxSeparatingEmbedding G D) :
    HasBoxSeparatingEmbedding (G ⊕g (⊥ : SimpleGraph Unit)) D := by
  cases nonempty_fintype V
  rw [hasBoxSeparatingEmbedding_def] at hG ⊢; rcases hG with ⟨φ₀, hφ₀⟩
  let i₀ : Fin D := ⟨0, hD⟩; let R : ℝ := 1 + ∑ v : V, |φ₀ v i₀|
  have hlt_R (v : V) : φ₀ v i₀ < R := by
    have hle := single_le_sum (fun w _ ↦ abs_nonneg (φ₀ w i₀)) (mem_univ v)
    have hv := le_abs_self (φ₀ v i₀); dsimp [R]; linarith
  let φ : V ⊕ Unit ↪ EuclideanSpace ℝ (Fin D) :=
    { toFun | .inl v => φ₀ v | .inr () => WithLp.toLp 2 fun _ ↦ R
      inj' := by
        rintro (u | ⟨⟩) (v | ⟨⟩) heq
        · exact congr_arg Sum.inl (φ₀.injective heq)
        · exact False.elim
            ((hlt_R u).ne (congr_arg (fun z : EuclideanSpace ℝ (Fin D) ↦ z i₀) heq))
        · exact False.elim
            ((hlt_R v).ne (congr_arg (fun z : EuclideanSpace ℝ (Fin D) ↦ z i₀) heq).symm)
        · rfl }
  refine ⟨φ, fun x y x' y' hxy hx'y' hdisj ↦ ?_⟩
  rcases x with x | ⟨⟩ <;> rcases y with y | ⟨⟩
  · rcases x' with x' | ⟨⟩ <;> rcases y' with y' | ⟨⟩
    · rw [SimpleGraph.sum_adj_inl] at hxy hx'y'
      exact hφ₀ hxy hx'y' (Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ Set.disjoint_left.mp hdisj
        (hz₁.imp (congr_arg Sum.inl) (congr_arg Sum.inl))
        (hz₂.imp (congr_arg Sum.inl) (congr_arg Sum.inl)))
    all_goals first
      | exact False.elim (SimpleGraph.not_adj_sum_inl_inr _ _ hx'y')
      | exact False.elim (SimpleGraph.not_adj_sum_inl_inr _ _ hx'y'.symm)
      | exact False.elim (SimpleGraph.sum_adj_inr.mp hx'y')
  all_goals first
    | exact False.elim (SimpleGraph.not_adj_sum_inl_inr _ _ hxy)
    | exact False.elim (SimpleGraph.not_adj_sum_inl_inr _ _ hxy.symm)
    | exact False.elim (SimpleGraph.sum_adj_inr.mp hxy)

private lemma card_edgeFinset_sum_bot_unit {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] [Fintype (G ⊕g (⊥ : SimpleGraph Unit)).edgeSet] :
    (G ⊕g (⊥ : SimpleGraph Unit)).edgeFinset.card = G.edgeFinset.card := by
  symm; refine card_bij (fun e _ ↦ e.map Sum.inl) ?_
    (fun _ _ _ _ h ↦ Sym2.map.injective Sum.inl_injective h) ?_
  · intro e he; refine Sym2.ind (fun u v huv ↦ ?_) e he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at huv
    simp [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, huv]
  · intro e' he'; refine Sym2.ind (fun x y hxy ↦ ?_) e' he'
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hxy
    rcases x with u | ⟨⟩ <;> rcases y with v | ⟨⟩
    · exact ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.sum_adj_inl.mp hxy), rfl⟩
    all_goals first
      | exact False.elim (SimpleGraph.not_adj_sum_inl_inr _ _ hxy)
      | exact False.elim (SimpleGraph.not_adj_sum_inl_inr _ _ hxy.symm)
      | exact False.elim (SimpleGraph.sum_adj_inr.mp hxy)

/-- Separation-dimension lower bound on average degree: for every `d ≥ 1`, there exist `c > 0`
and `n₀` such that for all `n ≥ n₀`, there exists an `n`-vertex simple graph `G` with
`separationDimension G ≤ 2 * d` and average degree at least
`c * (log n / log (log n)) ^ (d - 1)`. -/
theorem exists_graph_separationDimension_le_two_mul_avgDegree_ge {d : ℕ} (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        Fintype.card V = n ∧ separationDimension G ≤ 2 * d ∧
        c * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 1) ≤ avgDegree G := by
  classical
  obtain ⟨c₀, hc₀, m₀, hbox⟩ := chazelle_box_zarankiewicz hd
  let c : ℝ := (2 / 3) * c₀ * (1 / 2 : ℝ) ^ (d - 1)
  refine ⟨c, by dsimp [c]; positivity, max (2 * m₀) 6, fun n hn ↦ ?_⟩
  let m' : ℕ := n / 2
  have hm'_m₀ : m₀ ≤ m' := by have := (le_max_left (2 * m₀) 6).trans hn; omega
  have hm'3 : 3 ≤ m' := by have := (le_max_right (2 * m₀) 6).trans hn; omega
  obtain ⟨P, ℬ, hPc, hℬc, hfree, havg₀⟩ := hbox m' hm'_m₀
  let G₀ : SimpleGraph (P ⊕ ℬ) := boxIncidenceGraph P ℬ
  have hcard₀ : Fintype.card (P ⊕ ℬ) = 2 * m' := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, hPc, hℬc]; omega
  have hsep₀ := separationDimension_boxIncidenceGraph_le_two_mul hd hfree
  have hlog_cmp : (1 / 2 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
      Real.log (m' : ℝ) / Real.log (Real.log (m' : ℝ)) := by
    have hm'_real : (3 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'3
    have hmn : (m' : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n 2
    have hn_sq : (n : ℝ) ≤ (m' : ℝ) ^ 2 := by
      have hn_le : n ≤ 2 * m' + 1 := by omega
      exact_mod_cast (show n ≤ m' ^ 2 by rw [sq]; nlinarith)
    have hLm' : 1 < Real.log (m' : ℝ) := one_lt_log_of_three_le hm'_real
    have hL_le : Real.log (m' : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by linarith) hmn
    have hhalf_L : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log (m' : ℝ) := by
      linarith [(Real.log_le_log (by linarith) hn_sq).trans_eq
        (by simp : Real.log ((m' : ℝ) ^ 2) = 2 * Real.log (m' : ℝ))]
    exact ((by ring : (1 / 2 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) =
        ((1 / 2 : ℝ) * Real.log (n : ℝ)) / Real.log (Real.log (n : ℝ))).trans_le
      (div_le_div_of_nonneg_right hhalf_L
        (by linarith [Real.log_pos hLm', Real.log_le_log (by linarith) hL_le]))).trans
      (div_le_div_of_nonneg_left (by linarith) (Real.log_pos hLm')
        (Real.log_le_log (by linarith) hL_le))
  have hc_le_two_thirds : c * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 1) ≤
      (2 / 3 : ℝ) * avgDegree G₀ := by
    have hn6 : (3 : ℝ) ≤ (n : ℝ) := by
      have := (le_max_right (2 * m₀) 6).trans hn; exact_mod_cast (by omega : 3 ≤ n)
    have hnn : 0 ≤ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) :=
      div_nonneg (by linarith [one_lt_log_of_three_le hn6])
        (Real.log_pos (one_lt_log_of_three_le hn6)).le
    have hpow : (1 / 2 : ℝ) ^ (d - 1) *
        (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 1) ≤
          (Real.log (m' : ℝ) / Real.log (Real.log (m' : ℝ))) ^ (d - 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hlog_cmp (d - 1)
    calc c * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 1)
        = (2 / 3 : ℝ) * c₀ * ((1 / 2 : ℝ) ^ (d - 1) *
            (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (d - 1)) := by dsimp [c]; ring
      _ ≤ (2 / 3 : ℝ) * c₀ *
            (Real.log (m' : ℝ) / Real.log (Real.log (m' : ℝ))) ^ (d - 1) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ (2 / 3 : ℝ) * avgDegree G₀ := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left havg₀ (by positivity)
  by_cases heven : n = 2 * m'
  · exact ⟨P ⊕ ℬ, inferInstance, G₀, hcard₀.trans heven.symm, hsep₀,
      hc_le_two_thirds.trans (by linarith [avgDegree_nonneg G₀])⟩
  · have hodd : n = 2 * m' + 1 := by omega
    let G₁ : SimpleGraph ((P ⊕ ℬ) ⊕ Unit) := G₀ ⊕g (⊥ : SimpleGraph Unit)
    have hcard₁ : Fintype.card ((P ⊕ ℬ) ⊕ Unit) = n := by
      rw [Fintype.card_sum, hcard₀, Fintype.card_unit, hodd]
    have hsep₁ : separationDimension G₁ ≤ 2 * d := by
      rw [separationDimension_le_iff (by omega : 1 ≤ 2 * d)] at hsep₀ ⊢
      exact hasBoxSeparatingEmbedding_sum_bot_unit (by omega) hsep₀
    have havg₁ : (2 / 3 : ℝ) * avgDegree G₀ ≤ avgDegree G₁ := by
      rw [avgDegree_def G₀, avgDegree_def G₁, card_edgeFinset_sum_bot_unit G₀, hcard₀, hcard₁,
        hodd]
      have hm'_ge1 : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast (by omega : 1 ≤ m')
      have hden1 : (0 : ℝ) < (2 * m' : ℕ) := by positivity
      have hden2 : (0 : ℝ) < (2 * m' + 1 : ℕ) := by positivity
      rw [show ((2 / 3 : ℝ) * ((2 * (G₀.edgeFinset.card : ℝ)) / ((2 * m' : ℕ) : ℝ))) =
          (4 * (G₀.edgeFinset.card : ℝ)) / (3 * ((2 * m' : ℕ) : ℝ)) by ring,
        div_le_div_iff₀ (by positivity) hden2]; push_cast
      have hE_nn : (0 : ℝ) ≤ (G₀.edgeFinset.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact ⟨(P ⊕ ℬ) ⊕ Unit, inferInstance, G₁, hcard₁, hsep₁, hc_le_two_thirds.trans havg₁⟩

end Papers.arxiv_2301_10129

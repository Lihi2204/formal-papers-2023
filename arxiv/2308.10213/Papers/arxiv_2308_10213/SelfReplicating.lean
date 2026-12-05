module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woojin Choi, Hyosang Kang, Jeonghoon Rhee,
   Youchan Oh, "The boundary of Rauzy fractal and discrete tilings", arXiv:2308.10213 (v1),
   https://arxiv.org/abs/2308.10213v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10213.Basic

import PaperLib.LinearAlgebra.Matrix.Substochastic

/-!
# Self-Replicating Words, B-Type Domains, and Disproof of the Section 5 Tiling Conjecture

Formalization of Section 5 ("Self-replicating words and discrete tilings") of Choi–Kang–Rhee–Oh,
*The boundary of Rauzy fractal and discrete tilings* (`arXiv:2308.10213v1`).

## Main declarations

* `Papers.arxiv_2308_10213.replicatePart`, `Papers.arxiv_2308_10213.replicateWord`,
  `Papers.arxiv_2308_10213.replicateWord_zero`: recursive trimmed word replication and base case.
* `Papers.arxiv_2308_10213.IsSelfReplicating`, `Papers.arxiv_2308_10213.repMatrix`,
  `Papers.arxiv_2308_10213.isSelfReplicating_of_isPrimitive`: Perron–Frobenius convergence of
  normalized replicate word vectors for primitive replication matrices, together with concrete
  Table 2 witnesses (`word0120`, `word0102`, `word0201`, `word0102010`, `word1201`, `word2010`).
* `Papers.arxiv_2308_10213.selfRepS`, `Papers.arxiv_2308_10213.selfRepLayer`,
  `Papers.arxiv_2308_10213.selfRepDomain`, `Papers.arxiv_2308_10213.tilingVec01`,
  `Papers.arxiv_2308_10213.tilingVec12`, `Papers.arxiv_2308_10213.tilingVec02`,
  `Papers.arxiv_2308_10213.tilingTranslate`:
  B-type layers and domain `W` for a self-replicating word, tiling vectors, and integer translates.
* `Papers.arxiv_2308_10213.SelfReplicatingDiscreteTilingConjecture`,
  `Papers.arxiv_2308_10213.tilingTranslate_one_one_zero_eq_zero_zero_one`,
  `Papers.arxiv_2308_10213.closure_tilingTranslate_one_one_zero_eq_zero_zero_one`,
  `Papers.arxiv_2308_10213.countable_selfRepDomain`,
  `Papers.arxiv_2308_10213.iUnion_tilingTranslate_word0120_ne_univ`,
  `Papers.arxiv_2308_10213.exists_tiling_obstruction_word0120`,
  `Papers.arxiv_2308_10213.not_selfReplicatingDiscreteTilingConjecture`: faithful statement of
  the Section 5 discrete tiling conjecture and its disproof via two independent obstructions
  (overlapping translates from `u_{01} + u_{12} = u_{02}`, persisting under closure, and
  countability of `⋃ c, W_c`), witnessed concretely on `word0120`.

## Source correspondence

* `\label{sec_discrete_tiling_plane}` (Equations (53)–(55) and Definition):
  `replicatePart`, `replicateWord`, `replicateWord_zero`, `IsSelfReplicating`.
* Equations (56)–(59):
  `uVecOf` (from `Basic`), `selfRepS`, `selfRepLayer`, `selfRepDomain`.
* Table 2:
  `word0120`, `word0102`, `word0201`, `word0102010`, `word1201`, `word2010`,
  `isPrimitive_repMatrix_word0120`–`isPrimitive_repMatrix_word2010`,
  `isSelfReplicating_word0120`–`isSelfReplicating_word2010`.
* Equation (60) and `\begin{conj*}`:
  `tilingVec01`, `tilingVec12`, `tilingVec02`, `tilingTranslate`,
  `SelfReplicatingDiscreteTilingConjecture`, `tilingVec01_add_tilingVec12`,
  `tilingTranslate_one_one_zero_eq_zero_zero_one`,
  `not_disjoint_tilingTranslate_one_one_zero_zero_zero_one`,
  `closure_tilingTranslate_one_one_zero_eq_zero_zero_one`,
  `not_disjoint_closure_tilingTranslate_one_one_zero_zero_zero_one`,
  `countable_selfRepDomain`, `countable_iUnion_tilingTranslate`,
  `iUnion_tilingTranslate_ne_univ`, `iUnion_tilingTranslate_word0120_ne_univ`,
  `exists_tiling_obstruction_word0120`, `not_selfReplicatingDiscreteTilingConjecture`.

## Formalization Notes

* In Equations (56)–(57), the source prints `n` where the alphabet size `d`
  is intended.
* In Equation (58), the source prints typographical indices `\mathbf{u}_j` and
  `a_j` where `\mathbf{u}_{w_j}` and `w_j` are intended; `selfRepS` uses the intended indices
  `w.get j`.
* The Section 5 discrete tiling conjecture (`\begin{conj*}`) is false as stated: for any word `w`
  and limit `vInf`, the translates `W_{(1,1,0)}` and `W_{(0,0,1)}` coincide because
  `u_{01} + u_{12} = u_{02}` (persisting under topological closure), and the countable union
  `⋃ c : ℤ³, W_c` cannot cover the uncountable plane `ℝ²`.
-/

@[expose] public section

open Filter Matrix
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2308_10213

/-! ### 1. Replicate words -/

section ReplicateWords

/-- The `n`-th replicate subword `[w_n^(i)]` associated to index `i : Fin w.length` of `w`.
Each recursive step concatenates the `(n - 1)`-th subwords over indices `k : Fin w.length`
satisfying `(k : ℕ) + (w.get i : ℕ) + 1 ≤ w.length` (agreeing with `k ≤ (w.length - 1) - w.get i`
when `w.get i + 1 ≤ w.length` and cleanly giving `[]` otherwise). -/
def replicatePart {d : ℕ} (w : List (Fin d)) : ℕ → Fin w.length → List (Fin d)
  | 0, i => [w.get i]
  | n + 1, i =>
    ((List.finRange w.length).filter
      (fun k : Fin w.length ↦ decide ((k : ℕ) + (w.get i : ℕ) + 1 ≤ w.length))).flatMap
      (replicatePart w n)

@[simp, grind =]
theorem replicatePart_zero {d : ℕ} (w : List (Fin d)) (i : Fin w.length) :
    replicatePart w 0 i = [w.get i] := rfl

/-- Recursive step for `replicatePart`. -/
theorem replicatePart_succ {d : ℕ} (w : List (Fin d)) (n : ℕ) (i : Fin w.length) :
    replicatePart w (n + 1) i =
      ((List.finRange w.length).filter
        (fun k : Fin w.length ↦ decide ((k : ℕ) + (w.get i : ℕ) + 1 ≤ w.length))).flatMap
        (replicatePart w n) := rfl

/-- The `n`-th replicate word `[w_n]` of `w : List (Fin d)`. -/
def replicateWord {d : ℕ} (w : List (Fin d)) (n : ℕ) : List (Fin d) :=
  (List.finRange w.length).flatMap (replicatePart w n)

/-- Definitional expansion of `replicateWord`. -/
theorem replicateWord_def {d : ℕ} (w : List (Fin d)) (n : ℕ) :
    replicateWord w n = (List.finRange w.length).flatMap (replicatePart w n) := rfl

@[simp, grind =]
theorem replicateWord_zero {d : ℕ} (w : List (Fin d)) : replicateWord w 0 = w := by
  rw [replicateWord_def]
  have h : ((List.finRange w.length).flatMap (replicatePart w 0)) =
      (List.finRange w.length).map w.get := by
    induction List.finRange w.length with
    | nil => rfl
    | cons a l ih => simp [ih]
  rw [h, ← List.ofFn_eq_map, List.ofFn_get]

end ReplicateWords

/-! ### 2. Self-replicating words, replication matrix, and Table 2 witnesses -/

section SelfReplicatingWords

/-- A finite word `w : List (Fin d)` is *self-replicating* if the normalized real word vectors of
its replicates `replicateWord w n` converge to a unit vector `vInf : EuclideanSpace ℝ (Fin d)`. -/
def IsSelfReplicating {d : ℕ} (w : List (Fin d)) : Prop :=
  ∃ vInf : EuclideanSpace ℝ (Fin d), ‖vInf‖ = 1 ∧
    Tendsto
      (fun n ↦ (‖wordVecReal (replicateWord w n)‖)⁻¹ • wordVecReal (replicateWord w n))
      atTop (𝓝 vInf)

/-- Definitional expansion of `IsSelfReplicating`. -/
theorem isSelfReplicating_def {d : ℕ} (w : List (Fin d)) :
    IsSelfReplicating w =
      ∃ vInf : EuclideanSpace ℝ (Fin d), ‖vInf‖ = 1 ∧
        Tendsto
          (fun n ↦ (‖wordVecReal (replicateWord w n)‖)⁻¹ • wordVecReal (replicateWord w n))
          atTop (𝓝 vInf) := rfl

@[simp, grind =]
theorem isSelfReplicating_iff {d : ℕ} {w : List (Fin d)} :
    IsSelfReplicating w ↔
      ∃ vInf : EuclideanSpace ℝ (Fin d), ‖vInf‖ = 1 ∧
        Tendsto
          (fun n ↦ (‖wordVecReal (replicateWord w n)‖)⁻¹ • wordVecReal (replicateWord w n))
          atTop (𝓝 vInf) := Iff.rfl

/-- The `w.length × w.length` replication incidence matrix of `w : List (Fin d)`. Its `(j, k)`
entry is `1` when `(k : ℕ) + (w.get j : ℕ) + 1 ≤ w.length`, and `0` otherwise. -/
noncomputable def repMatrix {d : ℕ} (w : List (Fin d)) :
    Matrix (Fin w.length) (Fin w.length) ℝ :=
  Matrix.of fun j k : Fin w.length ↦
    if (k : ℕ) + (w.get j : ℕ) + 1 ≤ w.length then 1 else 0

/-- Definitional expansion of `repMatrix`. -/
theorem repMatrix_def {d : ℕ} (w : List (Fin d)) :
    repMatrix w =
      Matrix.of fun j k : Fin w.length ↦
        if (k : ℕ) + (w.get j : ℕ) + 1 ≤ w.length then 1 else 0 := rfl

@[simp, grind =]
theorem repMatrix_apply {d : ℕ} (w : List (Fin d)) (j k : Fin w.length) :
    repMatrix w j k = if (k : ℕ) + (w.get j : ℕ) + 1 ≤ w.length then 1 else 0 := rfl

/-- Every entry of `repMatrix w` is nonnegative. -/
theorem repMatrix_nonneg {d : ℕ} (w : List (Fin d)) (j k : Fin w.length) :
    0 ≤ repMatrix w j k := by
  rw [repMatrix_apply]
  split_ifs <;> norm_num

private lemma count_flatMap_eq_sum {α β : Type*} [BEq α] (l : List β) (g : β → List α) (c : α) :
    (l.flatMap g).count c = (l.map fun x ↦ (g x).count c).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.count_append, ih]

private lemma sum_map_finRange_filter {m : ℕ} (p : Fin m → Prop) [DecidablePred p]
    (f : Fin m → ℝ) :
    (((List.finRange m).filter (fun k : Fin m ↦ decide (p k))).map f).sum =
      ∑ k : Fin m, if p k then f k else 0 := by
  have h : ∀ l : List (Fin m), l.Nodup →
      ((l.filter (fun k : Fin m ↦ decide (p k))).map f).sum =
        ∑ k ∈ l.toFinset, if p k then f k else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      have hnd : a ∉ t ∧ t.Nodup := List.nodup_cons.mp hl
      have hat : a ∉ t.toFinset := by simpa using hnd.1
      rw [List.filter_cons, List.toFinset_cons, Finset.sum_insert hat]
      by_cases ha : p a
      · simp [ha, ih hnd.2]
      · simp [ha, ih hnd.2]
  rw [h (List.finRange m) (List.nodup_finRange m)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp

private lemma sum_map_finRange_real {m : ℕ} (f : Fin m → ℝ) :
    ((List.finRange m).map f).sum = ∑ k : Fin m, f k := by
  have h := sum_map_finRange_filter (m := m) (fun _ ↦ True) f
  simpa using h

private lemma count_replicatePart_succ_real {d : ℕ} (w : List (Fin d)) (n : ℕ)
    (c : Fin d) (j : Fin w.length) :
    ((replicatePart w (n + 1) j).count c : ℝ) =
      (repMatrix w *ᵥ fun k : Fin w.length ↦ ((replicatePart w n k).count c : ℝ)) j := by
  rw [replicatePart_succ, count_flatMap_eq_sum]
  push_cast
  rw [List.map_map]
  change ((List.map (fun k : Fin w.length ↦ ((replicatePart w n k).count c : ℝ))
    ((List.finRange w.length).filter
      (fun k : Fin w.length ↦ decide ((k : ℕ) + (w.get j : ℕ) + 1 ≤ w.length)))).sum) = _
  rw [sum_map_finRange_filter]
  simp only [mulVec, dotProduct, repMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

private lemma count_replicatePart_eq_pow_mulVec {d : ℕ} (w : List (Fin d)) (n : ℕ)
    (c : Fin d) :
    (fun j : Fin w.length ↦ ((replicatePart w n j).count c : ℝ)) =
      (repMatrix w ^ n) *ᵥ (fun k : Fin w.length ↦ if w.get k = c then 1 else 0) := by
  induction n with
  | zero =>
    ext j
    simp only [replicatePart_zero, pow_zero, one_mulVec, List.count_singleton]
    by_cases h : w.get j = c <;> simp
  | succ n ih =>
    ext j
    rw [count_replicatePart_succ_real, ih, pow_succ', mulVec_mulVec]

private lemma wordVecReal_replicateWord_apply {d : ℕ} (w : List (Fin d)) (n : ℕ) (c : Fin d) :
    wordVecReal (replicateWord w n) c =
      (fun _ : Fin w.length ↦ (1 : ℝ)) ⬝ᵥ
        ((repMatrix w ^ n) *ᵥ (fun k : Fin w.length ↦ if w.get k = c then 1 else 0)) := by
  rw [wordVecReal_apply, replicateWord_def, count_flatMap_eq_sum]
  push_cast
  rw [List.map_map]
  have hfun : (Nat.cast (R := ℝ) ∘ fun x ↦ (replicatePart w n x).count c) =
      fun x ↦ ((replicatePart w n x).count c : ℝ) := rfl
  rw [hfun, sum_map_finRange_real]
  simp only [dotProduct, one_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact congr_fun (count_replicatePart_eq_pow_mulVec w n c) j

/-- If `0 < d`, `w ≠ []`, every letter of `Fin d` appears in `w`, and `repMatrix w` is primitive,
then the normalized replicate word vectors of `w` converge to a strictly positive unit vector
`vInf : EuclideanSpace ℝ (Fin d)`. -/
theorem exists_pos_selfReplicatingLimit_of_isPrimitive {d : ℕ} (hd : 0 < d) (w : List (Fin d))
    (hw : w ≠ []) (hcov : ∀ c : Fin d, c ∈ w) (hprim : (repMatrix w).IsPrimitive) :
    ∃ vInf : EuclideanSpace ℝ (Fin d), ‖vInf‖ = 1 ∧ (∀ c : Fin d, 0 < vInf c) ∧
      Tendsto
        (fun n ↦ (‖wordVecReal (replicateWord w n)‖)⁻¹ • wordVecReal (replicateWord w n))
        atTop (𝓝 vInf) := by
  have _ : Nonempty (Fin w.length) := ⟨⟨0, List.length_pos_of_ne_nil hw⟩⟩
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let M := repMatrix w
  obtain ⟨hirr, hper⟩ := Matrix.isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one.mp hprim
  obtain ⟨u, v, hr_pos, hu_pos, hv_pos, _, _, _, hPow⟩ :=
    Matrix.exists_perronProjection_of_isIrreducible_of_matrixPeriod_eq_one hirr hper
  let r : ℝ := M.perronRoot
  let P : Matrix (Fin w.length) (Fin w.length) ℝ := Matrix.vecMulVec u v
  let eOf : Fin d → (Fin w.length → ℝ) := fun c k ↦ if w.get k = c then 1 else 0
  let pVec : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun c ↦ (1 : Fin w.length → ℝ) ⬝ᵥ (P *ᵥ eOf c))
  have hpVec_pos : ∀ c : Fin d, 0 < pVec c := fun c ↦ by
    obtain ⟨j₀, hj₀⟩ := List.mem_iff_get.mp (hcov c)
    have hsum_u : 0 < ∑ i : Fin w.length, u i :=
      Finset.sum_pos (fun i _ ↦ hu_pos i) Finset.univ_nonempty
    have hve : 0 < v ⬝ᵥ eOf c := by
      have hle : v j₀ * eOf c j₀ ≤ ∑ k : Fin w.length, v k * eOf c k :=
        Finset.single_le_sum (f := fun k : Fin w.length ↦ v k * eOf c k) (fun k _ ↦ by
          change 0 ≤ v k * (if w.get k = c then 1 else 0)
          split_ifs
          · simpa using (hv_pos k).le
          · simp) (Finset.mem_univ j₀)
      have hpos : 0 < v j₀ * eOf c j₀ := by
        change 0 < v j₀ * (if w.get j₀ = c then 1 else 0)
        rw [hj₀]
        simp [hv_pos j₀]
      exact lt_of_lt_of_le hpos hle
    have hpe : (1 : Fin w.length → ℝ) ⬝ᵥ (P *ᵥ eOf c) =
        (∑ i : Fin w.length, u i) * (v ⬝ᵥ eOf c) := by
      calc
        (1 : Fin w.length → ℝ) ⬝ᵥ (P *ᵥ eOf c)
            = ∑ i : Fin w.length, ∑ k : Fin w.length, (u i * v k) * eOf c k := by
              simp only [dotProduct, Pi.one_apply, one_mul, mulVec, P, Matrix.vecMulVec_apply]
        _ = ∑ i : Fin w.length, u i * ∑ k : Fin w.length, v k * eOf c k := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              ring
        _ = (∑ i : Fin w.length, u i) * ∑ k : Fin w.length, v k * eOf c k :=
            (Finset.sum_mul _ _ _).symm
    change 0 < (1 : Fin w.length → ℝ) ⬝ᵥ (P *ᵥ eOf c)
    rw [hpe]
    exact mul_pos hsum_u hve
  have hpVec_ne : pVec ≠ 0 := by
    intro h
    have hc := congr_arg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) h
    simp only [PiLp.zero_apply] at hc
    exact (hpVec_pos ⟨0, hd⟩).ne' hc
  let vInf : EuclideanSpace ℝ (Fin d) := (‖pVec‖)⁻¹ • pVec
  have hvInf_norm : ‖vInf‖ = 1 := norm_smul_inv_norm hpVec_ne
  have hvInf_pos : ∀ c : Fin d, 0 < vInf c := fun c ↦
    mul_pos (inv_pos.mpr (norm_pos_iff.mpr hpVec_ne)) (hpVec_pos c)
  let seq : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun n ↦ (r⁻¹ ^ n) • wordVecReal (replicateWord w n)
  have hseq_tendsto : Tendsto seq atTop (𝓝 pVec) := by
    have hpi : Tendsto (fun n c ↦ seq n c) atTop (𝓝 fun c ↦ pVec c) := by
      rw [tendsto_pi_nhds]
      intro c
      have hcoord : (fun n : ℕ ↦ seq n c) =
          fun n ↦ (1 : Fin w.length → ℝ) ⬝ᵥ (((r⁻¹ ^ n) • (M ^ n)) *ᵥ eOf c) := by
        ext n
        simp only [seq, PiLp.smul_apply, smul_eq_mul, wordVecReal_replicateWord_apply]
        simp only [dotProduct, Pi.one_apply, one_mul, mulVec, Matrix.smul_apply, smul_eq_mul, M,
          eOf]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hcoord]
      have hmap : Continuous (fun A : Matrix (Fin w.length) (Fin w.length) ℝ ↦
          (1 : Fin w.length → ℝ) ⬝ᵥ (A *ᵥ eOf c)) := by
        simp only [dotProduct, Pi.one_apply, one_mul, mulVec]
        fun_prop
      exact (hmap.tendsto P).comp hPow
    exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.tendsto _).comp hpi
  have hnorm_inv_cont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (‖y‖)⁻¹ • y) pVec :=
    (ContinuousAt.inv₀ continuous_norm.continuousAt (norm_ne_zero_iff.mpr hpVec_ne)).smul
      continuous_id.continuousAt
  have hnorm_tendsto : Tendsto (fun n ↦ (‖seq n‖)⁻¹ • seq n) atTop (𝓝 vInf) :=
    hnorm_inv_cont.tendsto.comp hseq_tendsto
  have hseq_eq : ∀ n : ℕ,
      (‖seq n‖)⁻¹ • seq n =
        (‖wordVecReal (replicateWord w n)‖)⁻¹ • wordVecReal (replicateWord w n) := fun n ↦ by
    have hc : 0 < r⁻¹ ^ n := pow_pos (inv_pos.mpr hr_pos) n
    change (‖(r⁻¹ ^ n) • wordVecReal (replicateWord w n)‖)⁻¹ •
        ((r⁻¹ ^ n) • wordVecReal (replicateWord w n)) = _
    rw [norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul, mul_assoc,
      mul_comm ‖wordVecReal (replicateWord w n)‖⁻¹ _, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  exact ⟨vInf, hvInf_norm, hvInf_pos, hnorm_tendsto.congr hseq_eq⟩

/-- If `0 < d`, `w ≠ []`, every letter of `Fin d` appears in `w`, and `repMatrix w` is primitive,
then `w` is self-replicating (`IsSelfReplicating w`). -/
theorem isSelfReplicating_of_isPrimitive {d : ℕ} (hd : 0 < d) (w : List (Fin d))
    (hw : w ≠ []) (hcov : ∀ c : Fin d, c ∈ w) (hprim : (repMatrix w).IsPrimitive) :
    IsSelfReplicating w := by
  obtain ⟨vInf, hv_norm, _, hv_lim⟩ :=
    exists_pos_selfReplicatingLimit_of_isPrimitive hd w hw hcov hprim
  exact ⟨vInf, hv_norm, hv_lim⟩

/-- Every limit `vInf` of the normalized replicate word vectors of `w` under the hypotheses of
`exists_pos_selfReplicatingLimit_of_isPrimitive` has strictly positive coordinates. -/
theorem forall_pos_of_tendsto_replicateWord_of_isPrimitive {d : ℕ} (hd : 0 < d)
    (w : List (Fin d)) (hw : w ≠ []) (hcov : ∀ c : Fin d, c ∈ w)
    (hprim : (repMatrix w).IsPrimitive) {vInf : EuclideanSpace ℝ (Fin d)}
    (hv_lim : Tendsto
      (fun n ↦ (‖wordVecReal (replicateWord w n)‖)⁻¹ • wordVecReal (replicateWord w n))
      atTop (𝓝 vInf)) :
    ∀ c : Fin d, 0 < vInf c := by
  obtain ⟨v₀, _, hv₀_pos, hv₀_lim⟩ :=
    exists_pos_selfReplicatingLimit_of_isPrimitive hd w hw hcov hprim
  have heq : vInf = v₀ := tendsto_nhds_unique hv_lim hv₀_lim
  rw [heq]
  exact hv₀_pos

private lemma isPrimitive_repMatrix_of_exists_zero_le {w : List (Fin 3)}
    (hlen : 3 ≤ w.length) (hzero : ∃ j : Fin w.length, (j : ℕ) ≤ w.length - 3 ∧ w.get j = 0) :
    (repMatrix w).IsPrimitive := by
  obtain ⟨j, hj_le, hj_zero⟩ := hzero
  refine ⟨repMatrix_nonneg w, 2, by decide, fun i k ↦ ?_⟩
  have hij : repMatrix w i j = 1 := by
    rw [repMatrix_apply]
    split_ifs with h
    · rfl
    · exfalso
      apply h
      have hwi : (w.get i : ℕ) ≤ 2 := Nat.le_of_lt_succ (w.get i).isLt
      omega
  have hjk : repMatrix w j k = 1 := by
    rw [repMatrix_apply]
    split_ifs with h
    · rfl
    · exfalso
      apply h
      have hkj : (k : ℕ) < w.length := k.isLt
      have hj0 : (w.get j : ℕ) = 0 := congr_arg Fin.val hj_zero
      omega
  rw [pow_two, Matrix.mul_apply]
  have hterm : repMatrix w i j * repMatrix w j k ≤
      ∑ m : Fin w.length, repMatrix w i m * repMatrix w m k :=
    Finset.single_le_sum (fun m _ ↦ mul_nonneg (repMatrix_nonneg w i m) (repMatrix_nonneg w m k))
      (Finset.mem_univ j)
  rw [hij, hjk, mul_one] at hterm
  linarith

/-- Concrete self-replicating word `0120` ("The Fish"). -/
def word0120 : List (Fin 3) := [0, 1, 2, 0]

/-- Concrete self-replicating word `0102`. -/
def word0102 : List (Fin 3) := [0, 1, 0, 2]

/-- Concrete self-replicating word `0201`. -/
def word0201 : List (Fin 3) := [0, 2, 0, 1]

/-- Concrete self-replicating word `0102010`. -/
def word0102010 : List (Fin 3) := [0, 1, 0, 2, 0, 1, 0]

/-- Concrete self-replicating word `1201` ("The Runner"). -/
def word1201 : List (Fin 3) := [1, 2, 0, 1]

/-- Concrete self-replicating word `2010`. -/
def word2010 : List (Fin 3) := [2, 0, 1, 0]

/-- The replication matrix of `word0120` is primitive. -/
theorem isPrimitive_repMatrix_word0120 : (repMatrix word0120).IsPrimitive :=
  isPrimitive_repMatrix_of_exists_zero_le (by decide) ⟨⟨0, by decide⟩, by decide, by decide⟩

/-- The replication matrix of `word0102` is primitive. -/
theorem isPrimitive_repMatrix_word0102 : (repMatrix word0102).IsPrimitive :=
  isPrimitive_repMatrix_of_exists_zero_le (by decide) ⟨⟨0, by decide⟩, by decide, by decide⟩

/-- The replication matrix of `word0201` is primitive. -/
theorem isPrimitive_repMatrix_word0201 : (repMatrix word0201).IsPrimitive :=
  isPrimitive_repMatrix_of_exists_zero_le (by decide) ⟨⟨0, by decide⟩, by decide, by decide⟩

/-- The replication matrix of `word0102010` is primitive. -/
theorem isPrimitive_repMatrix_word0102010 : (repMatrix word0102010).IsPrimitive :=
  isPrimitive_repMatrix_of_exists_zero_le (by decide) ⟨⟨0, by decide⟩, by decide, by decide⟩

/-- The replication matrix of `word1201` is primitive (`(repMatrix word1201) ^ 3` is strictly
positive). -/
theorem isPrimitive_repMatrix_word1201 : (repMatrix word1201).IsPrimitive := by
  let idx0 : Fin word1201.length := ⟨0, by decide⟩
  let idx2 : Fin word1201.length := ⟨2, by decide⟩
  refine ⟨repMatrix_nonneg word1201, 3, by decide, fun i k ↦ ?_⟩
  have hi0 : repMatrix word1201 i idx0 = 1 := by
    rw [repMatrix_apply]
    split_ifs with h
    · rfl
    · exfalso
      apply h
      have hwi : (word1201.get i : ℕ) ≤ 2 := Nat.le_of_lt_succ (word1201.get i).isLt
      have hlen : word1201.length = 4 := rfl
      have h0 : (idx0 : ℕ) = 0 := rfl
      omega
  have h02 : repMatrix word1201 idx0 idx2 = 1 := by
    rw [repMatrix_apply]
    split_ifs with h
    · rfl
    · exfalso
      apply h
      decide
  have h2k : repMatrix word1201 idx2 k = 1 := by
    rw [repMatrix_apply]
    split_ifs with h
    · rfl
    · exfalso
      apply h
      have h2 : (word1201.get idx2 : ℕ) = 0 := by decide
      have hlen : word1201.length = 4 := rfl
      have hk : (k : ℕ) < 4 := k.isLt
      omega
  have h2_i2 : 1 ≤ (repMatrix word1201 ^ 2) i idx2 := by
    rw [pow_two, Matrix.mul_apply]
    have hterm : repMatrix word1201 i idx0 * repMatrix word1201 idx0 idx2 ≤
        ∑ m : Fin word1201.length, repMatrix word1201 i m * repMatrix word1201 m idx2 :=
      Finset.single_le_sum
        (fun m _ ↦ mul_nonneg (repMatrix_nonneg word1201 i m) (repMatrix_nonneg word1201 m idx2))
        (Finset.mem_univ idx0)
    rw [hi0, h02, mul_one] at hterm
    exact hterm
  rw [pow_succ, Matrix.mul_apply]
  have hterm : (repMatrix word1201 ^ 2) i idx2 * repMatrix word1201 idx2 k ≤
      ∑ m : Fin word1201.length, (repMatrix word1201 ^ 2) i m * repMatrix word1201 m k :=
    Finset.single_le_sum
      (fun m _ ↦ mul_nonneg (Matrix.pow_apply_nonneg (repMatrix_nonneg word1201) 2 i m)
        (repMatrix_nonneg word1201 m k))
      (Finset.mem_univ idx2)
  rw [h2k, mul_one] at hterm
  linarith

/-- The replication matrix of `word2010` is primitive. -/
theorem isPrimitive_repMatrix_word2010 : (repMatrix word2010).IsPrimitive :=
  isPrimitive_repMatrix_of_exists_zero_le (by decide) ⟨⟨1, by decide⟩, by decide, by decide⟩

/-- `word0120` is self-replicating. -/
theorem isSelfReplicating_word0120 : IsSelfReplicating word0120 :=
  isSelfReplicating_of_isPrimitive (by decide) word0120 (by decide)
    (fun c ↦ by fin_cases c <;> decide) isPrimitive_repMatrix_word0120

/-- `word0102` is self-replicating. -/
theorem isSelfReplicating_word0102 : IsSelfReplicating word0102 :=
  isSelfReplicating_of_isPrimitive (by decide) word0102 (by decide)
    (fun c ↦ by fin_cases c <;> decide) isPrimitive_repMatrix_word0102

/-- `word0201` is self-replicating. -/
theorem isSelfReplicating_word0201 : IsSelfReplicating word0201 :=
  isSelfReplicating_of_isPrimitive (by decide) word0201 (by decide)
    (fun c ↦ by fin_cases c <;> decide) isPrimitive_repMatrix_word0201

/-- `word0102010` is self-replicating. -/
theorem isSelfReplicating_word0102010 : IsSelfReplicating word0102010 :=
  isSelfReplicating_of_isPrimitive (by decide) word0102010 (by decide)
    (fun c ↦ by fin_cases c <;> decide) isPrimitive_repMatrix_word0102010

/-- `word1201` is self-replicating. -/
theorem isSelfReplicating_word1201 : IsSelfReplicating word1201 :=
  isSelfReplicating_of_isPrimitive (by decide) word1201 (by decide)
    (fun c ↦ by fin_cases c <;> decide) isPrimitive_repMatrix_word1201

/-- `word2010` is self-replicating. -/
theorem isSelfReplicating_word2010 : IsSelfReplicating word2010 :=
  isSelfReplicating_of_isPrimitive (by decide) word2010 (by decide)
    (fun c ↦ by fin_cases c <;> decide) isPrimitive_repMatrix_word2010

/-- Concrete strictly positive unit limit `vInf` for `word0120`. -/
theorem exists_pos_limit_word0120 :
    ∃ vInf : EuclideanSpace ℝ (Fin 3), ‖vInf‖ = 1 ∧ (∀ c : Fin 3, 0 < vInf c) ∧
      Tendsto
        (fun n ↦ (‖wordVecReal (replicateWord word0120 n)‖)⁻¹ •
          wordVecReal (replicateWord word0120 n))
        atTop (𝓝 vInf) :=
  exists_pos_selfReplicatingLimit_of_isPrimitive (by decide) word0120 (by decide)
    (fun c ↦ by fin_cases c <;> decide) isPrimitive_repMatrix_word0120

end SelfReplicatingWords

/-! ### 3. Self-replicating domain `W` and tiling vectors -/

section SelfReplicatingDomain

/-- The B-type generating vectors `s_i^(j)` for a word `w : List (Fin 3)` and limit direction
`vInf`. The recursive sum runs over indices `k : Fin w.length` satisfying
`(k : ℕ) + (w.get j : ℕ) + 1 ≤ w.length` (agreeing with `k ≤ (w.length - 1) - w.get j` when
`w.get j + 1 ≤ w.length` and giving `0` otherwise), initialized at `uVecOf vInf hv2 (w.get j)`. -/
noncomputable def selfRepS (w : List (Fin 3)) (vInf : EuclideanSpace ℝ (Fin 3))
    (hv2 : vInf 2 ≠ 0) : ℕ → Fin w.length → EuclideanSpace ℝ (Fin 2)
  | 0, j => uVecOf vInf hv2 (w.get j)
  | i + 1, j =>
    ∑ k : Fin w.length,
      if (k : ℕ) + (w.get j : ℕ) + 1 ≤ w.length then selfRepS w vInf hv2 i k else 0

@[simp, grind =]
theorem selfRepS_zero (w : List (Fin 3)) (vInf : EuclideanSpace ℝ (Fin 3)) (hv2 : vInf 2 ≠ 0)
    (j : Fin w.length) :
    selfRepS w vInf hv2 0 j = uVecOf vInf hv2 (w.get j) := rfl

/-- Recursive step for `selfRepS`. -/
theorem selfRepS_succ (w : List (Fin 3)) (vInf : EuclideanSpace ℝ (Fin 3)) (hv2 : vInf 2 ≠ 0)
    (i : ℕ) (j : Fin w.length) :
    selfRepS w vInf hv2 (i + 1) j =
      ∑ k : Fin w.length,
        if (k : ℕ) + (w.get j : ℕ) + 1 ≤ w.length then selfRepS w vInf hv2 i k else 0 := rfl

/-- Natural-number indexed B-type layer helper (`0` corresponds to `W_{-1} = {0}`, and `n + 1`
corresponds to `W_n` for `n : ℕ`). -/
noncomputable def selfRepLayerNat (w : List (Fin 3)) (vInf : EuclideanSpace ℝ (Fin 3))
    (hv2 : vInf 2 ≠ 0) : ℕ → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {0}
  | n + 1 =>
    { y | ∃ x ∈ ⋃ k : Fin (n + 1), selfRepLayerNat w vInf hv2 k.1, ∃ j : Fin w.length,
        y = x + ∑ k : Fin w.length, if k ≤ j then selfRepS w vInf hv2 n k else 0 }

/-- The B-type layer `W_i` at integer level `i : ℤ`: `W_{-1} = {0}`, `W_i = ∅` for `i < -1`, and
for `i ≥ 0`, `W_i` consists of `x + ∑ k ≤ j, s_i^(k)` for `x ∈ ⋃_{k = -1}^{i - 1} W_k` and
`j : Fin w.length`. -/
noncomputable def selfRepLayer (w : List (Fin 3)) (vInf : EuclideanSpace ℝ (Fin 3))
    (hv2 : vInf 2 ≠ 0) (i : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  if i < -1 then ∅ else selfRepLayerNat w vInf hv2 (i + 1).toNat

@[simp]
theorem selfRepLayer_neg_one (w : List (Fin 3)) (vInf : EuclideanSpace ℝ (Fin 3))
    (hv2 : vInf 2 ≠ 0) :
    selfRepLayer w vInf hv2 (-1) = {0} := by
  simp [selfRepLayer, selfRepLayerNat]

/-- Evaluation of `selfRepLayer` at a nonnegative integer `(n : ℤ)`. -/
theorem selfRepLayer_ofNat (w : List (Fin 3)) (vInf : EuclideanSpace ℝ (Fin 3))
    (hv2 : vInf 2 ≠ 0) (n : ℕ) :
    selfRepLayer w vInf hv2 (n : ℤ) = selfRepLayerNat w vInf hv2 (n + 1) := by
  rw [selfRepLayer, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  rfl

/-- Layers below `-1` are empty. -/
theorem selfRepLayer_lt_neg_one (w : List (Fin 3)) (vInf : EuclideanSpace ℝ (Fin 3))
    (hv2 : vInf 2 ≠ 0) {i : ℤ} (hi : i < -1) :
    selfRepLayer w vInf hv2 i = ∅ := by
  rw [selfRepLayer, ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]

private lemma iUnion_Ico_selfRepLayer_eq (w : List (Fin 3)) (vInf : EuclideanSpace ℝ (Fin 3))
    (hv2 : vInf 2 ≠ 0) (n : ℕ) :
    (⋃ k ∈ Set.Ico (-1 : ℤ) (n : ℤ), selfRepLayer w vInf hv2 k) =
      ⋃ k : Fin (n + 1), selfRepLayerNat w vInf hv2 k.1 := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_Ico]
  constructor
  · rintro ⟨k, ⟨hk1, hkn⟩, hy⟩
    rcases eq_or_lt_of_le hk1 with rfl | hk0
    · rw [selfRepLayer_neg_one] at hy
      exact ⟨⟨0, Nat.succ_pos n⟩, by simpa [selfRepLayerNat] using hy⟩
    · have hk_nonneg : 0 ≤ k := by omega
      lift k to ℕ using hk_nonneg
      rw [selfRepLayer_ofNat] at hy
      exact ⟨⟨k + 1, by omega⟩, hy⟩
  · rintro ⟨⟨m, hm⟩, hy⟩
    cases m with
    | zero =>
      refine ⟨-1, ⟨le_rfl, by omega⟩, ?_⟩
      simpa [selfRepLayer_neg_one, selfRepLayerNat] using hy
    | succ m' =>
      refine ⟨(m' : ℤ), ⟨by omega, by omega⟩, ?_⟩
      rwa [selfRepLayer_ofNat]

/-- Characterization of `selfRepLayer` at nonnegative integer levels `i ≥ 0`. -/
theorem selfRepLayer_nonneg (w : List (Fin 3)) (vInf : EuclideanSpace ℝ (Fin 3))
    (hv2 : vInf 2 ≠ 0) {i : ℤ} (hi : 0 ≤ i) :
    selfRepLayer w vInf hv2 i =
      { y | ∃ x ∈ ⋃ k ∈ Set.Ico (-1 : ℤ) i, selfRepLayer w vInf hv2 k,
          ∃ j : Fin w.length,
            y = x + ∑ k : Fin w.length, if k ≤ j then selfRepS w vInf hv2 i.toNat k else 0 } := by
  lift i to ℕ using hi
  rw [selfRepLayer_ofNat, selfRepLayerNat, iUnion_Ico_selfRepLayer_eq, Int.toNat_natCast]

/-- The self-replicating domain `W = ⋃ i : ℤ, W_i` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def selfRepDomain (w : List (Fin 3)) (vInf : EuclideanSpace ℝ (Fin 3))
    (hv2 : vInf 2 ≠ 0) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ i : ℤ, selfRepLayer w vInf hv2 i

/-- Definitional expansion of `selfRepDomain`. -/
theorem selfRepDomain_def (w : List (Fin 3)) (vInf : EuclideanSpace ℝ (Fin 3))
    (hv2 : vInf 2 ≠ 0) :
    selfRepDomain w vInf hv2 = ⋃ i : ℤ, selfRepLayer w vInf hv2 i := rfl

@[simp, grind =]
theorem mem_selfRepDomain_iff {w : List (Fin 3)} {vInf : EuclideanSpace ℝ (Fin 3)}
    {hv2 : vInf 2 ≠ 0} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ selfRepDomain w vInf hv2 ↔ ∃ i : ℤ, x ∈ selfRepLayer w vInf hv2 i :=
  Set.mem_iUnion

/-- Zero belongs to `selfRepDomain w vInf hv2` (via the `-1`-st layer `W_{-1} = {0}`). -/
theorem zero_mem_selfRepDomain (w : List (Fin 3)) (vInf : EuclideanSpace ℝ (Fin 3))
    (hv2 : vInf 2 ≠ 0) : (0 : EuclideanSpace ℝ (Fin 2)) ∈ selfRepDomain w vInf hv2 :=
  mem_selfRepDomain_iff.mpr ⟨-1, by simp⟩

/-- Every self-replicating domain `selfRepDomain w vInf hv2` is nonempty. -/
theorem nonempty_selfRepDomain (w : List (Fin 3)) (vInf : EuclideanSpace ℝ (Fin 3))
    (hv2 : vInf 2 ≠ 0) : (selfRepDomain w vInf hv2).Nonempty :=
  ⟨0, zero_mem_selfRepDomain w vInf hv2⟩

/-- First tiling vector `u_{01} = u_0 - u_1`. -/
noncomputable def tilingVec01 (vInf : EuclideanSpace ℝ (Fin 3)) (hv2 : vInf 2 ≠ 0) :
    EuclideanSpace ℝ (Fin 2) :=
  uVecOf vInf hv2 0 - uVecOf vInf hv2 1

/-- Definitional expansion of `tilingVec01`. -/
theorem tilingVec01_def (vInf : EuclideanSpace ℝ (Fin 3)) (hv2 : vInf 2 ≠ 0) :
    tilingVec01 vInf hv2 = uVecOf vInf hv2 0 - uVecOf vInf hv2 1 := rfl

/-- Second tiling vector `u_{12} = u_1 - u_2`. -/
noncomputable def tilingVec12 (vInf : EuclideanSpace ℝ (Fin 3)) (hv2 : vInf 2 ≠ 0) :
    EuclideanSpace ℝ (Fin 2) :=
  uVecOf vInf hv2 1 - uVecOf vInf hv2 2

/-- Definitional expansion of `tilingVec12`. -/
theorem tilingVec12_def (vInf : EuclideanSpace ℝ (Fin 3)) (hv2 : vInf 2 ≠ 0) :
    tilingVec12 vInf hv2 = uVecOf vInf hv2 1 - uVecOf vInf hv2 2 := rfl

/-- Third tiling vector `u_{02} = u_0 - u_2`. -/
noncomputable def tilingVec02 (vInf : EuclideanSpace ℝ (Fin 3)) (hv2 : vInf 2 ≠ 0) :
    EuclideanSpace ℝ (Fin 2) :=
  uVecOf vInf hv2 0 - uVecOf vInf hv2 2

/-- Definitional expansion of `tilingVec02`. -/
theorem tilingVec02_def (vInf : EuclideanSpace ℝ (Fin 3)) (hv2 : vInf 2 ≠ 0) :
    tilingVec02 vInf hv2 = uVecOf vInf hv2 0 - uVecOf vInf hv2 2 := rfl

/-- The integer translate `W_c = W + c₀ u_{01} + c₁ u_{12} + c₂ u_{02}` for `c : Fin 3 → ℤ`. -/
noncomputable def tilingTranslate (vInf : EuclideanSpace ℝ (Fin 3)) (hv2 : vInf 2 ≠ 0)
    (W : Set (EuclideanSpace ℝ (Fin 2))) (c : Fin 3 → ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun x ↦ x + ((c 0 : ℝ) • tilingVec01 vInf hv2 + (c 1 : ℝ) • tilingVec12 vInf hv2 +
    (c 2 : ℝ) • tilingVec02 vInf hv2)) '' W

/-- Definitional expansion of `tilingTranslate`. -/
theorem tilingTranslate_def (vInf : EuclideanSpace ℝ (Fin 3)) (hv2 : vInf 2 ≠ 0)
    (W : Set (EuclideanSpace ℝ (Fin 2))) (c : Fin 3 → ℤ) :
    tilingTranslate vInf hv2 W c =
      (fun x ↦ x + ((c 0 : ℝ) • tilingVec01 vInf hv2 + (c 1 : ℝ) • tilingVec12 vInf hv2 +
        (c 2 : ℝ) • tilingVec02 vInf hv2)) '' W := rfl

@[simp, grind =]
theorem mem_tilingTranslate_iff {vInf : EuclideanSpace ℝ (Fin 3)} {hv2 : vInf 2 ≠ 0}
    {W : Set (EuclideanSpace ℝ (Fin 2))} {c : Fin 3 → ℤ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ tilingTranslate vInf hv2 W c ↔
      ∃ x ∈ W, x + ((c 0 : ℝ) • tilingVec01 vInf hv2 + (c 1 : ℝ) • tilingVec12 vInf hv2 +
        (c 2 : ℝ) • tilingVec02 vInf hv2) = y :=
  Set.mem_image _ _ _

end SelfReplicatingDomain

/-! ### 4. Section 5 Conjecture and its disproof -/

section Disproof

/-- The discrete tiling conjecture for self-replicating words on three letters:
for every nonempty three-letter self-replicating word `w` with limit `vInf` (`‖vInf‖ = 1`,
`vInf 2 ≠ 0`), the integer translates `W_c = tilingTranslate vInf hv2 (selfRepDomain w vInf hv2) c`
are pairwise disjoint for distinct `c₁ ≠ c₂ : Fin 3 → ℤ` and cover `EuclideanSpace ℝ (Fin 2)`. -/
def SelfReplicatingDiscreteTilingConjecture : Prop :=
  ∀ (w : List (Fin 3)) (_hw : w ≠ []) (vInf : EuclideanSpace ℝ (Fin 3))
    (_hv_norm : ‖vInf‖ = 1)
    (_hv_lim : Tendsto
      (fun n ↦ (‖wordVecReal (replicateWord w n)‖)⁻¹ • wordVecReal (replicateWord w n))
      atTop (𝓝 vInf))
    (hv2 : vInf 2 ≠ 0),
    let W := selfRepDomain w vInf hv2
    (∀ c₁ c₂ : Fin 3 → ℤ, c₁ ≠ c₂ →
      Disjoint (tilingTranslate vInf hv2 W c₁) (tilingTranslate vInf hv2 W c₂)) ∧
    (⋃ c : Fin 3 → ℤ, tilingTranslate vInf hv2 W c) = Set.univ

/-- Definitional expansion of `SelfReplicatingDiscreteTilingConjecture`. -/
theorem selfReplicatingDiscreteTilingConjecture_def :
    SelfReplicatingDiscreteTilingConjecture =
      ∀ (w : List (Fin 3)) (_hw : w ≠ []) (vInf : EuclideanSpace ℝ (Fin 3))
        (_hv_norm : ‖vInf‖ = 1)
        (_hv_lim : Tendsto
          (fun n ↦ (‖wordVecReal (replicateWord w n)‖)⁻¹ • wordVecReal (replicateWord w n))
          atTop (𝓝 vInf))
        (hv2 : vInf 2 ≠ 0),
        let W := selfRepDomain w vInf hv2
        (∀ c₁ c₂ : Fin 3 → ℤ, c₁ ≠ c₂ →
          Disjoint (tilingTranslate vInf hv2 W c₁) (tilingTranslate vInf hv2 W c₂)) ∧
        (⋃ c : Fin 3 → ℤ, tilingTranslate vInf hv2 W c) = Set.univ := rfl

/-- Linear dependence among the three tiling vectors: `u_{01} + u_{12} = u_{02}`. -/
theorem tilingVec01_add_tilingVec12 (vInf : EuclideanSpace ℝ (Fin 3)) (hv2 : vInf 2 ≠ 0) :
    tilingVec01 vInf hv2 + tilingVec12 vInf hv2 = tilingVec02 vInf hv2 := by
  rw [tilingVec01_def, tilingVec12_def, tilingVec02_def]
  abel

/-- For every set `W`, the translates indexed by `![1, 1, 0]` and `![0, 0, 1]` are equal. -/
theorem tilingTranslate_one_one_zero_eq_zero_zero_one (vInf : EuclideanSpace ℝ (Fin 3))
    (hv2 : vInf 2 ≠ 0) (W : Set (EuclideanSpace ℝ (Fin 2))) :
    tilingTranslate vInf hv2 W ![1, 1, 0] = tilingTranslate vInf hv2 W ![0, 0, 1] := by
  simp only [tilingTranslate_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  congr 1
  ext x
  simp only [Int.cast_one, one_smul, Int.cast_zero, zero_smul, add_zero, zero_add,
    tilingVec01_add_tilingVec12]

/-- Whenever `W` is nonempty, `tilingTranslate vInf hv2 W ![1, 1, 0]` and
`tilingTranslate vInf hv2 W ![0, 0, 1]` are not disjoint. -/
theorem not_disjoint_tilingTranslate_one_one_zero_zero_zero_one (vInf : EuclideanSpace ℝ (Fin 3))
    (hv2 : vInf 2 ≠ 0) {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : W.Nonempty) :
    ¬ Disjoint (tilingTranslate vInf hv2 W ![1, 1, 0])
      (tilingTranslate vInf hv2 W ![0, 0, 1]) := by
  rw [tilingTranslate_one_one_zero_eq_zero_zero_one, disjoint_self, Set.bot_eq_empty]
  obtain ⟨x, hx⟩ := hW
  exact Set.Nonempty.ne_empty
    ⟨_, mem_tilingTranslate_iff.mpr ⟨x, hx, rfl⟩⟩

/-- Even after taking topological closures, the translates indexed by `![1, 1, 0]` and
`![0, 0, 1]` coincide. -/
theorem closure_tilingTranslate_one_one_zero_eq_zero_zero_one (vInf : EuclideanSpace ℝ (Fin 3))
    (hv2 : vInf 2 ≠ 0) (W : Set (EuclideanSpace ℝ (Fin 2))) :
    closure (tilingTranslate vInf hv2 W ![1, 1, 0]) =
      closure (tilingTranslate vInf hv2 W ![0, 0, 1]) := by
  rw [tilingTranslate_one_one_zero_eq_zero_zero_one]

/-- Whenever `W` is nonempty, the topological closures of `tilingTranslate vInf hv2 W ![1, 1, 0]`
and `tilingTranslate vInf hv2 W ![0, 0, 1]` are not disjoint. -/
theorem not_disjoint_closure_tilingTranslate_one_one_zero_zero_zero_one
    (vInf : EuclideanSpace ℝ (Fin 3)) (hv2 : vInf 2 ≠ 0)
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : W.Nonempty) :
    ¬ Disjoint (closure (tilingTranslate vInf hv2 W ![1, 1, 0]))
      (closure (tilingTranslate vInf hv2 W ![0, 0, 1])) := by
  rw [closure_tilingTranslate_one_one_zero_eq_zero_zero_one, disjoint_self, Set.bot_eq_empty]
  obtain ⟨x, hx⟩ := hW
  exact Set.Nonempty.ne_empty
    ⟨_, subset_closure (mem_tilingTranslate_iff.mpr ⟨x, hx, rfl⟩)⟩

private lemma countable_selfRepLayerNat (w : List (Fin 3)) (vInf : EuclideanSpace ℝ (Fin 3))
    (hv2 : vInf 2 ≠ 0) (n : ℕ) : (selfRepLayerNat w vInf hv2 n).Countable := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [selfRepLayerNat]
      exact Set.countable_singleton 0
    | succ m =>
      let prev : Set (EuclideanSpace ℝ (Fin 2)) :=
        ⋃ k : Fin (m + 1), selfRepLayerNat w vInf hv2 k.1
      have hprev : prev.Countable := Set.countable_iUnion fun k ↦ ih k.1 k.2
      let step : EuclideanSpace ℝ (Fin 2) × Fin w.length → EuclideanSpace ℝ (Fin 2) :=
        fun p ↦ p.1 + ∑ k : Fin w.length, if k ≤ p.2 then selfRepS w vInf hv2 m k else 0
      have hEq : selfRepLayerNat w vInf hv2 (m + 1) =
          step '' (prev ×ˢ (Set.univ : Set (Fin w.length))) := by
        ext y
        simp only [selfRepLayerNat, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_univ,
          and_true, Prod.exists, step, prev]
        constructor
        · rintro ⟨x, hx, j, rfl⟩
          exact ⟨x, j, hx, rfl⟩
        · rintro ⟨x, j, hx, rfl⟩
          exact ⟨x, hx, j, rfl⟩
      rw [hEq]
      exact (hprev.prod (Set.to_countable _)).image step

/-- Every self-replicating domain `selfRepDomain w vInf hv2` is countable. -/
theorem countable_selfRepDomain (w : List (Fin 3)) (vInf : EuclideanSpace ℝ (Fin 3))
    (hv2 : vInf 2 ≠ 0) : (selfRepDomain w vInf hv2).Countable := by
  rw [selfRepDomain_def]
  refine Set.countable_iUnion fun i ↦ ?_
  by_cases hi : i < -1
  · rw [selfRepLayer_lt_neg_one w vInf hv2 hi]
    exact Set.countable_empty
  · rw [selfRepLayer, ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
    exact countable_selfRepLayerNat w vInf hv2 (i + 1).toNat

/-- For any countable set `W`, the countable union `⋃ c : Fin 3 → ℤ, tilingTranslate vInf hv2 W c`
is countable. -/
theorem countable_iUnion_tilingTranslate (vInf : EuclideanSpace ℝ (Fin 3)) (hv2 : vInf 2 ≠ 0)
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : W.Countable) :
    (⋃ c : Fin 3 → ℤ, tilingTranslate vInf hv2 W c).Countable :=
  Set.countable_iUnion fun _ ↦ hW.image _

/-- The translates of `selfRepDomain w vInf hv2` cannot cover `EuclideanSpace ℝ (Fin 2)`. -/
theorem iUnion_tilingTranslate_ne_univ (w : List (Fin 3)) (vInf : EuclideanSpace ℝ (Fin 3))
    (hv2 : vInf 2 ≠ 0) :
    (⋃ c : Fin 3 → ℤ, tilingTranslate vInf hv2 (selfRepDomain w vInf hv2) c) ≠ Set.univ := by
  intro huniv
  have hc_univ : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))).Countable := by
    rw [← huniv]
    exact countable_iUnion_tilingTranslate vInf hv2 (countable_selfRepDomain w vInf hv2)
  have _ : Countable (EuclideanSpace ℝ (Fin 2)) := Set.countable_univ_iff.mp hc_univ
  have hinj : Function.Injective
      (fun x : ℝ ↦ (WithLp.toLp 2 ![x, 0] : EuclideanSpace ℝ (Fin 2))) :=
    fun x y h ↦ by simpa using congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  exact (Uncountable.not_countable (α := ℝ)) hinj.countable

/-- Concrete covering obstruction for `word0120`: for any vector `vInf` with `vInf 2 ≠ 0`,
the integer translates of `selfRepDomain word0120 vInf hv2` cannot cover
`EuclideanSpace ℝ (Fin 2)`. -/
theorem iUnion_tilingTranslate_word0120_ne_univ (vInf : EuclideanSpace ℝ (Fin 3))
    (hv2 : vInf 2 ≠ 0) :
    (⋃ c : Fin 3 → ℤ, tilingTranslate vInf hv2 (selfRepDomain word0120 vInf hv2) c) ≠
      Set.univ :=
  iUnion_tilingTranslate_ne_univ word0120 vInf hv2

/-- Concrete obstruction on `word0120`: there exists a strictly positive unit limit `vInf` of the
normalized replicate vectors of `word0120` (with `vInf 2 ≠ 0`) for which
`W = selfRepDomain word0120 vInf hv2` violates both the disjointness condition (even after taking
topological closures) and the covering condition of `SelfReplicatingDiscreteTilingConjecture`. -/
theorem exists_tiling_obstruction_word0120 :
    ∃ (vInf : EuclideanSpace ℝ (Fin 3)) (hv2 : vInf 2 ≠ 0),
      ‖vInf‖ = 1 ∧ (∀ c : Fin 3, 0 < vInf c) ∧
      Tendsto
        (fun n ↦ (‖wordVecReal (replicateWord word0120 n)‖)⁻¹ •
          wordVecReal (replicateWord word0120 n))
        atTop (𝓝 vInf) ∧
      ¬ Disjoint
          (tilingTranslate vInf hv2 (selfRepDomain word0120 vInf hv2) ![1, 1, 0])
          (tilingTranslate vInf hv2 (selfRepDomain word0120 vInf hv2) ![0, 0, 1]) ∧
      ¬ Disjoint
          (closure (tilingTranslate vInf hv2 (selfRepDomain word0120 vInf hv2) ![1, 1, 0]))
          (closure (tilingTranslate vInf hv2 (selfRepDomain word0120 vInf hv2) ![0, 0, 1])) ∧
      (⋃ c : Fin 3 → ℤ, tilingTranslate vInf hv2 (selfRepDomain word0120 vInf hv2) c) ≠
        Set.univ := by
  obtain ⟨vInf, hv_norm, hv_pos, hv_lim⟩ := exists_pos_limit_word0120
  have hv2 : vInf 2 ≠ 0 := (hv_pos 2).ne'
  refine ⟨vInf, hv2, hv_norm, hv_pos, hv_lim, ?_, ?_,
    iUnion_tilingTranslate_word0120_ne_univ vInf hv2⟩
  · exact not_disjoint_tilingTranslate_one_one_zero_zero_zero_one vInf hv2
      (nonempty_selfRepDomain word0120 vInf hv2)
  · exact not_disjoint_closure_tilingTranslate_one_one_zero_zero_zero_one vInf hv2
      (nonempty_selfRepDomain word0120 vInf hv2)

/-- Disproof of the discrete tiling conjecture `SelfReplicatingDiscreteTilingConjecture`,
witnessed concretely on `word0120`: both the disjointness condition (via
`tilingTranslate ... ![1, 1, 0] = tilingTranslate ... ![0, 0, 1]`, persisting under closure) and
the covering condition (via `iUnion_tilingTranslate_word0120_ne_univ`) fail. -/
theorem not_selfReplicatingDiscreteTilingConjecture :
    ¬ SelfReplicatingDiscreteTilingConjecture := by
  intro hconj
  obtain ⟨vInf, hv2, hv_norm, _, hv_lim, hnotdisj, _, _⟩ := exists_tiling_obstruction_word0120
  obtain ⟨hdisj, _⟩ := hconj word0120 (by decide) vInf hv_norm hv_lim hv2
  have hne : (![1, 1, 0] : Fin 3 → ℤ) ≠ ![0, 0, 1] := by
    intro h
    have h0 := congr_fun h 0
    norm_num at h0
  exact hnotdisj (hdisj ![1, 1, 0] ![0, 0, 1] hne)

end Disproof

end Papers.arxiv_2308_10213

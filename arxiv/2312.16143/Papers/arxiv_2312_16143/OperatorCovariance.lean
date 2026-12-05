module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierfrancesco Beneventano, "On the
   Trajectories of SGD Without Replacement", arXiv:2312.16143 (v1),
   https://arxiv.org/abs/2312.16143. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2312_16143.Defs
public import Papers.arxiv_2312_16143.WithoutReplacement
public import Papers.arxiv_2312_16143.ChainExpectation
public import Papers.arxiv_2312_16143.CovarianceExpansion
public import Papers.arxiv_2312_16143.UniversalMobius

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic

/-!
# Hilbert-Space Non-Commutative Operator Covariance Expansion

This module proves the quantitative `O(1 / (n - k)^2)` without-replacement covariance expansion
for non-commutative continuous linear map products applied to random vectors (`clmVecProd`) in
arbitrary real Banach/Hilbert spaces `E` (without `[FiniteDimensional]`):

- `wrTupleExpectation_clmVecProd_approx_cov_mul`: quantitative expansion with separate operator
  bound `M_A` and vector bound `M_v`, yielding an error linear in `M_v`,
- `wrTupleExpectation_clmVecProd_approx_cov`: single-bound specialization with `M_A = M_v = M`.

All declarations live strictly in `namespace Papers.arxiv_2312_16143`.
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators

namespace Papers.arxiv_2312_16143

/-! ### Quantitative non-commutative CLM-vector covariance expansion -/

section OperatorCovariance

variable {Z : Type*}

private theorem sum_clmVecProd_part_eq_zero_of_singleton {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ} {S : Finset (Fin (r + 1))}
    (P : Finpartition S) {B₀ : Finset (Fin (r + 1))} (hB₀ : B₀ ∈ P.parts) (hcard : B₀.card = 1)
    {D : Finset Z} (hD : D.Nonempty) (d₀ : Z)
    (A₀ : Fin r → (E →L[ℝ] E)) (A₁ : Fin r → Z → (E →L[ℝ] E))
    (v₀ : E) (v₁ : Z → E)
    (hA : ∀ j, empAvg D (A₁ j) = 0) (hv : empAvg D v₁ = 0) :
    (∑ x : P.parts → D,
      let z : Fin (r + 1) → Z := fun i =>
        if hi : i ∈ S then (x ⟨P.part i, P.part_mem.mpr hi⟩).1 else d₀
      clmVecProd (fun j : Fin r => if j.castSucc ∈ S then A₁ j (z j.castSucc) else A₀ j)
        (if Fin.last r ∈ S then v₁ (z (Fin.last r)) else v₀)) = 0 := by
  classical
  obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hcard
  let B_part : P.parts := ⟨{i₀}, hB₀⟩
  have hi₀S : i₀ ∈ S := P.le hB₀ (Finset.mem_singleton_self i₀)
  have hne_i₀ : ∀ i, ∀ hi : i ∈ S, i ≠ i₀ →
      (⟨P.part i, P.part_mem.mpr hi⟩ : P.parts) ≠ B_part := fun i hi hne heq => by
    have hp : P.part i = {i₀} := congrArg Subtype.val heq
    exact hne (Finset.mem_singleton.mp (hp ▸ P.mem_part hi))
  let Rest := {p : P.parts // p ≠ B_part} → D
  let hbij : (P.parts → D) ≃ (D × Rest) :=
    { toFun := fun x => (x B_part, fun p => x p.1)
      invFun := fun ⟨d, y⟩ p => if h : p = B_part then d else y ⟨p, h⟩
      left_inv := fun x => funext fun p => by dsimp only; split_ifs with h <;> simp [h]
      right_inv := fun ⟨d, y⟩ => Prod.ext (by simp) (funext fun p => by simp [p.2]) }
  have hreidx : (∑ x : P.parts → D,
      let z : Fin (r + 1) → Z := fun i =>
        if hi : i ∈ S then (x ⟨P.part i, P.part_mem.mpr hi⟩).1 else d₀
      clmVecProd (fun j : Fin r => if j.castSucc ∈ S then A₁ j (z j.castSucc) else A₀ j)
        (if Fin.last r ∈ S then v₁ (z (Fin.last r)) else v₀)) =
      ∑ p : D × Rest,
        let z : Fin (r + 1) → Z := fun i =>
          if hi : i ∈ S then (hbij.symm p ⟨P.part i, P.part_mem.mpr hi⟩).1 else d₀
        clmVecProd (fun j : Fin r => if j.castSucc ∈ S then A₁ j (z j.castSucc) else A₀ j)
          (if Fin.last r ∈ S then v₁ (z (Fin.last r)) else v₀) :=
    (Fintype.sum_equiv hbij.symm _ _ fun _ => rfl).symm
  rw [hreidx, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun y _ => ?_
  have hD_sum : ∀ f : Z → E, (∑ d ∈ D.attach, f d.1) = ∑ d ∈ D, f d := fun f =>
    Finset.sum_attach D f
  have hsum_A : ∀ j : Fin r, ∑ d ∈ D, A₁ j d = 0 := fun j => by
    have := congrArg ((D.card : ℝ) • ·) (hA j)
    rw [empAvg_def, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hD.card_ne_zero),
      one_smul, smul_zero] at this
    exact this
  have hsum_v : ∑ d ∈ D, v₁ d = 0 := by
    have := congrArg ((D.card : ℝ) • ·) hv
    rw [empAvg_def, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hD.card_ne_zero),
      one_smul, smul_zero] at this
    exact this
  have hprod_lin : ∀ (l₁ : List (E →L[ℝ] E)) (T : Z → (E →L[ℝ] E)) (l₂ : List (E →L[ℝ] E))
      (w : E), ∑ d ∈ D, (l₁ ++ T d :: l₂).prod w = (l₁ ++ (∑ d ∈ D, T d) :: l₂).prod w := by
    intro l₁ T l₂ w
    simp only [List.prod_append, List.prod_cons]
    change ∑ d ∈ D, l₁.prod ((T d) (l₂.prod w)) = l₁.prod ((∑ d ∈ D, T d) (l₂.prod w))
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply]
  have hgoal_simp : ∀ (d : D),
      (let z : Fin (r + 1) → Z := fun i =>
         if hi : i ∈ S then (hbij.symm (d, y) ⟨P.part i, P.part_mem.mpr hi⟩).1 else d₀
       clmVecProd (fun j : Fin r => if j.castSucc ∈ S then A₁ j (z j.castSucc) else A₀ j)
         (if Fin.last r ∈ S then v₁ (z (Fin.last r)) else v₀)) =
      clmVecProd (fun j : Fin r => if hj : j.castSucc ∈ S then
        A₁ j ((hbij.symm (d, y) ⟨P.part j.castSucc, P.part_mem.mpr hj⟩).1) else A₀ j)
        (if hk : Fin.last r ∈ S then
          v₁ ((hbij.symm (d, y) ⟨P.part (Fin.last r), P.part_mem.mpr hk⟩).1) else v₀) := by
    intro d; simp only [clmVecProd_def]; congr 1
    · exact congrArg List.prod (congrArg List.ofFn (funext fun j => by
        by_cases hj : j.castSucc ∈ S <;> simp [hj]))
    · by_cases hk : Fin.last r ∈ S <;> simp [hk]
  simp_rw [hgoal_simp]
  have hi₀_cases : i₀ = Fin.last r ∨ ∃ j : Fin r, i₀ = j.castSucc :=
    Fin.lastCases (motive := fun i => i = Fin.last r ∨ ∃ j : Fin r, i = j.castSucc)
      (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i₀
  rcases hi₀_cases with hi₀_last | ⟨j₀, rfl⟩
  · have hno_j : ∀ j : Fin r, j.castSucc ≠ i₀ := fun j h =>
      (Fin.castSucc_lt_last j).ne (h.trans hi₀_last)
    have hl : (Fin.last r : Fin (r + 1)) = i₀ := hi₀_last.symm
    have hwrap : ∑ d : D,
          clmVecProd (fun j : Fin r => if hj : j.castSucc ∈ S then
            A₁ j ((hbij.symm (d, y) ⟨P.part j.castSucc, P.part_mem.mpr hj⟩).1) else A₀ j)
            (if hk : Fin.last r ∈ S then
              v₁ ((hbij.symm (d, y) ⟨P.part (Fin.last r), P.part_mem.mpr hk⟩).1) else v₀) =
        (List.ofFn fun j : Fin r => if hj : j.castSucc ∈ S then
          A₁ j (y ⟨⟨P.part j.castSucc, P.part_mem.mpr hj⟩, hne_i₀ j.castSucc hj (hno_j j)⟩).1
          else A₀ j).prod (∑ d : D, v₁ d.1) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [clmVecProd_def]
      have hkS : Fin.last r ∈ S := hl ▸ hi₀S
      have hp_last : (⟨P.part (Fin.last r), P.part_mem.mpr hkS⟩ : P.parts) = B_part :=
        Subtype.ext (P.part_eq_of_mem hB₀ (hl ▸ Finset.mem_singleton_self i₀))
      have hd : (if hk : Fin.last r ∈ S then
          v₁ ((hbij.symm (d, y) ⟨P.part (Fin.last r), P.part_mem.mpr hk⟩).1) else v₀) =
          v₁ d.1 := by
        simp only [hkS, ↓reduceDIte, hbij, Equiv.coe_fn_symm_mk]
        split_ifs with h
        · rfl
        · exact absurd hp_last h
      rw [hd]
      refine congrArg (fun f : Fin r → (E →L[ℝ] E) => (List.ofFn f).prod (v₁ d.1))
        (funext fun j => ?_)
      by_cases hj : j.castSucc ∈ S
      · have hp := hne_i₀ j.castSucc hj (hno_j j)
        simp only [hj, ↓reduceDIte, hbij, Equiv.coe_fn_symm_mk]
        split_ifs with h
        · exact absurd h hp
        · rfl
      · simp only [hj, ↓reduceDIte]
    rw [hwrap, Finset.sum_coe_sort_eq_attach D (fun d => v₁ d), hD_sum, hsum_v, map_zero]
  · have hno_last : Fin.last r ≠ j₀.castSucc := (Fin.castSucc_lt_last j₀).ne'
    have hj₀S : j₀.castSucc ∈ S := hi₀S
    let v_fixed : E := if hk : Fin.last r ∈ S then
      v₁ (y ⟨⟨P.part (Fin.last r), P.part_mem.mpr hk⟩,
        hne_i₀ (Fin.last r) hk hno_last⟩).1 else v₀
    let A_fixed : Fin r → (E →L[ℝ] E) := fun j =>
      if hjj : j = j₀ then 0 else if hj : j.castSucc ∈ S then
        A₁ j (y ⟨⟨P.part j.castSucc, P.part_mem.mpr hj⟩,
          hne_i₀ j.castSucc hj (fun h => hjj (Fin.castSucc_inj.mp h))⟩).1
      else A₀ j
    have hA_eq : ∀ (d : D) (j : Fin r), j ≠ j₀ →
        (if hj : j.castSucc ∈ S then
          A₁ j ((hbij.symm (d, y) ⟨P.part j.castSucc, P.part_mem.mpr hj⟩).1) else A₀ j) =
        A_fixed j := fun d j hne => by
      dsimp only [A_fixed]
      simp only [hne, ↓reduceDIte]
      by_cases hj : j.castSucc ∈ S
      · have hp := hne_i₀ j.castSucc hj (fun h => hne (Fin.castSucc_inj.mp h))
        simp only [hj, ↓reduceDIte, hbij, Equiv.coe_fn_symm_mk]
        split_ifs with h
        · exact absurd h hp
        · rfl
      · simp only [hj, ↓reduceDIte]
    have hA_j₀ : ∀ d : D,
        (if hj : j₀.castSucc ∈ S then
          A₁ j₀ ((hbij.symm (d, y) ⟨P.part j₀.castSucc, P.part_mem.mpr hj⟩).1) else A₀ j₀) =
        A₁ j₀ d.1 := fun d => by
      have hp : (⟨P.part j₀.castSucc, P.part_mem.mpr hj₀S⟩ : P.parts) = B_part :=
        Subtype.ext (P.part_eq_of_mem hB₀ (Finset.mem_singleton_self j₀.castSucc))
      simp only [hj₀S, ↓reduceDIte, hbij, Equiv.coe_fn_symm_mk]
      split_ifs with h
      · rfl
      · exact absurd hp h
    have hsplit_list : ∀ d : D,
        (List.ofFn fun j : Fin r => if hj : j.castSucc ∈ S then
          A₁ j ((hbij.symm (d, y) ⟨P.part j.castSucc, P.part_mem.mpr hj⟩).1) else A₀ j) =
        (List.ofFn fun k : Fin j₀.1 => A_fixed ⟨k.1, Nat.lt_trans k.isLt j₀.isLt⟩) ++
          A₁ j₀ d.1 :: List.ofFn fun k : Fin (r - (j₀.1 + 1)) =>
            A_fixed ⟨j₀.1 + 1 + k.1, by omega⟩ := fun d => by
      refine List.ext_getElem? fun idx => ?_
      simp only [List.getElem?_ofFn, List.getElem?_append, List.length_ofFn, List.getElem?_cons]
      by_cases h1 : idx < j₀.1
      · have hlt : idx < r := Nat.lt_trans h1 j₀.isLt
        simp only [h1, ↓reduceIte, hlt, ↓reduceDIte]
        exact congrArg some (hA_eq d ⟨idx, hlt⟩ (Fin.ne_of_lt h1))
      · by_cases h2 : idx = j₀.1
        · subst h2
          simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, j₀.isLt, ↓reduceDIte]
          exact congrArg some (hA_j₀ d)
        · have hgt : j₀.1 < idx := by omega
          have hsub : idx - j₀.1 = (idx - (j₀.1 + 1)) + 1 := by omega
          simp only [h1, ↓reduceIte, hsub, Nat.add_one_ne_zero, Nat.add_sub_cancel]
          by_cases hlt : idx < r
          · have hlt' : idx - (j₀.1 + 1) < r - (j₀.1 + 1) := by omega
            simp only [hlt, hlt', ↓reduceDIte]
            have hidx : (⟨j₀.1 + 1 + (idx - (j₀.1 + 1)), by omega⟩ : Fin r) = ⟨idx, hlt⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx]
            exact congrArg some (hA_eq d ⟨idx, hlt⟩ (Fin.ne_of_gt hgt))
          · have hlt' : ¬ idx - (j₀.1 + 1) < r - (j₀.1 + 1) := by omega
            simp only [hlt, hlt', ↓reduceDIte]
    have hv_eq : ∀ d : D, (if hk : Fin.last r ∈ S then
        v₁ ((hbij.symm (d, y) ⟨P.part (Fin.last r), P.part_mem.mpr hk⟩).1) else v₀) = v_fixed :=
      fun d => by
        by_cases hk : Fin.last r ∈ S
        · have hp := hne_i₀ (Fin.last r) hk hno_last
          simp only [hk, ↓reduceDIte, v_fixed, hbij, Equiv.coe_fn_symm_mk]
          split_ifs with h
          · exact absurd h hp
          · rfl
        · simp only [hk, ↓reduceDIte, v_fixed]
    have hwrap : ∑ d : D,
          clmVecProd (fun j : Fin r => if hj : j.castSucc ∈ S then
            A₁ j ((hbij.symm (d, y) ⟨P.part j.castSucc, P.part_mem.mpr hj⟩).1) else A₀ j)
            (if hk : Fin.last r ∈ S then
              v₁ ((hbij.symm (d, y) ⟨P.part (Fin.last r), P.part_mem.mpr hk⟩).1) else v₀) =
        ∑ d ∈ D, ((List.ofFn fun k : Fin j₀.1 => A_fixed ⟨k.1, Nat.lt_trans k.isLt j₀.isLt⟩) ++
          A₁ j₀ d :: List.ofFn fun k : Fin (r - (j₀.1 + 1)) =>
            A_fixed ⟨j₀.1 + 1 + k.1, by omega⟩).prod v_fixed := by
      rw [Finset.sum_coe_sort_eq_attach D]
      refine (Finset.sum_congr rfl fun d _ => by
        rw [clmVecProd_def, hsplit_list d, hv_eq d]).trans (Finset.sum_attach D _)
    rw [hwrap, hprod_lin, hsum_A j₀]
    simp

private theorem opCov_norm_empAvg_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : Finset Z) (f : Z → F) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ z ∈ B, ‖f z‖ ≤ M) :
    ‖empAvg B f‖ ≤ M := by
  rw [empAvg_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  by_cases hBe : B = ∅
  · subst hBe; simp [hM]
  · have hpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hBe).card_pos
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hf))
      (inv_nonneg.mpr hpos.le)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- Quantitative `O(1 / (n - k)^2)` covariance approximation for `wrTupleExpectation` of a
non-commutative CLM-vector product `(A 0 (z 0) ∘ ... ∘ A (r - 1) (z (r - 1))) (v (z r))` in any
real Banach/Hilbert space `E`, with separate operator norm bound `M_A` and vector norm bound `M_v`.
The error scales linearly in `M_v`. -/
theorem wrTupleExpectation_clmVecProd_approx_cov_mul [DecidableEq Z] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Finset Z} {r k : ℕ} (hrk : r + 1 ≤ k) (hkD : k < D.card)
    (A : Fin r → Z → (E →L[ℝ] E)) (v : Z → E) {M_A M_v : ℝ}
    (hMA : 0 ≤ M_A) (hMv : 0 ≤ M_v)
    (hA : ∀ j : Fin r, ∀ x ∈ D, ‖A j x‖ ≤ M_A) (hv : ∀ x ∈ D, ‖v x‖ ≤ M_v) :
    let Abar : Fin r → (E →L[ℝ] E) := fun j => empAvg D (A j)
    let vbar : E := empAvg D v
    let dA : Fin r → Z → (E →L[ℝ] E) := fun j x => A j x - Abar j
    let dv : Z → E := fun x => v x - vbar
    let pairTerm : Fin (r + 1) → Fin (r + 1) → E := fun i j =>
      empAvg D fun x =>
        clmVecProd (fun q : Fin r =>
          if q.castSucc = i ∨ q.castSucc = j then dA q x else Abar q)
          (if Fin.last r = i ∨ Fin.last r = j then dv x else vbar)
    ‖wrTupleExpectation D (r + 1)
          (fun z => clmVecProd (fun j => A j (z j.castSucc)) (v (z (Fin.last r)))) -
        (clmVecProd Abar vbar -
          ((D.card : ℝ) - 1)⁻¹ •
            ∑ i : Fin (r + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j), pairTerm i j)‖ ≤
      ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k *
        (((r + 1).factorial : ℝ) * (3 * M_A) ^ r * (3 * M_v)) / ((D.card : ℝ) - k) ^ 2 := by
  classical
  dsimp only
  have hD_pos : (0 : ℝ) < D.card := Nat.cast_pos.mpr (by omega)
  have hD_ne : (D.card : ℝ) ≠ 0 := hD_pos.ne'
  have hD_nonempty : D.Nonempty := Finset.card_pos.mp (by omega)
  have hrD : r + 1 ≤ D.card := hrk.trans hkD.le
  have hk_pos : (0 : ℝ) < (D.card : ℝ) - k := by
    have : (k + 1 : ℝ) ≤ D.card := by exact_mod_cast hkD
    linarith
  let Abar : Fin r → (E →L[ℝ] E) := fun j => empAvg D (A j)
  let vbar : E := empAvg D v
  let dA : Fin r → Z → (E →L[ℝ] E) := fun j x => A j x - Abar j
  let dv : Z → E := fun x => v x - vbar
  have hdA_zero : ∀ j, empAvg D (dA j) = 0 := fun j => empAvg_sub_empAvg D hD_nonempty (A j)
  have hdv_zero : empAvg D dv = 0 := empAvg_sub_empAvg D hD_nonempty v
  let partFill : ∀ (S : Finset (Fin (r + 1))) (P : Finpartition S),
      (P.parts → D) → (S → Z) :=
    fun _ P x i => (x ⟨P.part i.1, P.part_mem.mpr i.2⟩).1
  let term : Finset (Fin (r + 1)) → E := fun S =>
    (∏ i ∈ Finset.range S.card, (D.card : ℝ) / ((D.card : ℝ) - i)) •
      ∑ P ∈ (Finset.univ : Finset (Finpartition S)).filter
          (fun P => ∀ B ∈ P.parts, 2 ≤ B.card),
        (∏ B ∈ P.parts, (-(D.card : ℝ)⁻¹) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ)) •
          empAvg (Finset.univ : Finset (P.parts → D)) fun x =>
            clmVecProd (fun j : Fin r =>
              if hj : j.castSucc ∈ S then
                dA j (x ⟨P.part j.castSucc, P.part_mem.mpr hj⟩).1
              else Abar j)
              (if hk : Fin.last r ∈ S then
                dv (x ⟨P.part (Fin.last r), P.part_mem.mpr hk⟩).1
              else vbar)
  have hexpand_S : ∀ S : Finset (Fin (r + 1)),
      wrTupleExpectation D (r + 1) (fun z =>
        clmVecProd (fun j : Fin r => if j.castSucc ∈ S then dA j (z j.castSucc) else Abar j)
          (if Fin.last r ∈ S then dv (z (Fin.last r)) else vbar)) = term S := fun S => by
    have hS_le : S.card ≤ r + 1 := by simpa using Finset.card_le_univ S
    let rem : Finset (Fin (r + 1)) := Finset.univ \ S
    let c : ℕ := ∏ i ∈ Finset.range (r + 1 - S.card), (D.card - S.card - i)
    let res : (Fin (r + 1) → Z) → (S → Z) := fun z i => z i.1
    have hmaps : ∀ z ∈ withoutReplacementTuples D (r + 1), res z ∈ injTuples S D := fun z hz => by
      rw [mem_withoutReplacementTuples] at hz
      exact mem_injTuples.mpr ⟨fun i => hz.1 i.1, fun _ _ hij => Subtype.ext (hz.2 hij)⟩
    let G_S : (S → Z) → E := fun z' =>
      clmVecProd (fun j : Fin r =>
        if hj : j.castSucc ∈ S then dA j (z' ⟨j.castSucc, hj⟩) else Abar j)
        (if hk : Fin.last r ∈ S then dv (z' ⟨Fin.last r, hk⟩) else vbar)
    have hsplit : ∑ z ∈ withoutReplacementTuples D (r + 1),
          clmVecProd (fun j : Fin r => if j.castSucc ∈ S then dA j (z j.castSucc) else Abar j)
            (if Fin.last r ∈ S then dv (z (Fin.last r)) else vbar) =
        (c : ℝ) • ∑ z' ∈ injTuples S D, G_S z' := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.smul_sum]
      refine Finset.sum_congr rfl fun z' hz' => ?_
      have hz'_m := mem_injTuples.mp hz'
      have hbij : ((withoutReplacementTuples D (r + 1)).filter (fun z => res z = z')).card =
          (injTuples rem (D \ Finset.univ.image z')).card :=
        Finset.card_bij (fun z _ i => z i.1)
          (fun z hz => by
            have hz_m := mem_withoutReplacementTuples.mp (Finset.mem_filter.mp hz).1
            have hz_r := (Finset.mem_filter.mp hz).2
            refine mem_injTuples.mpr ⟨fun i => Finset.mem_sdiff.mpr ⟨hz_m.1 _, ?_⟩,
              fun _ _ hij => Subtype.ext (hz_m.2 hij)⟩
            rw [Finset.mem_image]; rintro ⟨j, _, hj⟩
            exact (Finset.mem_sdiff.mp i.2).2 ((hz_m.2 ((congrFun hz_r j).trans hj)) ▸ j.2))
          (fun z₁ h1 z₂ h2 heq => by
            ext i; by_cases hi : i ∈ S
            · exact (congrFun (Finset.mem_filter.mp h1).2 ⟨i, hi⟩).trans
                (congrFun (Finset.mem_filter.mp h2).2 ⟨i, hi⟩).symm
            · exact congrFun heq ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩)
          (fun z'' hz'' => by
            rw [mem_injTuples] at hz''
            let z : Fin (r + 1) → Z := fun i => if hi : i ∈ S then z' ⟨i, hi⟩
              else z'' ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩
            refine ⟨z, Finset.mem_filter.mpr ⟨mem_withoutReplacementTuples.mpr ⟨fun i => ?_,
                fun i j hij => ?_⟩, by ext ⟨i, hi⟩; simp [res, z, hi]⟩,
              by ext ⟨i, hi⟩; simp [z, (Finset.mem_sdiff.mp hi).2]⟩
            · dsimp only [z]; split_ifs
              · exact hz'_m.1 _
              · exact (Finset.mem_sdiff.mp (hz''.1 _)).1
            · dsimp only [z] at hij; by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
              · simp only [hi, hj, ↓reduceDIte] at hij; exact Subtype.mk.inj (hz'_m.2 hij)
              · simp only [hi, hj, ↓reduceDIte] at hij
                exact ((Finset.mem_sdiff.mp (hz''.1
                    ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩)).2
                  (hij ▸ Finset.mem_image_of_mem z' (Finset.mem_univ (⟨i, hi⟩ : S)))).elim
              · simp only [hi, hj, ↓reduceDIte] at hij
                exact ((Finset.mem_sdiff.mp (hz''.1
                    ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩)).2
                  (hij.symm ▸ Finset.mem_image_of_mem z' (Finset.mem_univ (⟨j, hj⟩ : S)))).elim
              · simp only [hi, hj, ↓reduceDIte] at hij; exact Subtype.mk.inj (hz''.2 hij))
      have him : (D \ Finset.univ.image z').card = D.card - S.card := by
        have hsub : Finset.univ.image z' ⊆ D := fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hz'_m.1 i
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ hz'_m.2,
          Finset.card_univ, Fintype.card_coe]
      have hrem : rem.card = r + 1 - S.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_fin]
      have hconst : ∀ z ∈ (withoutReplacementTuples D (r + 1)).filter (fun z => res z = z'),
          clmVecProd (fun j : Fin r => if j.castSucc ∈ S then dA j (z j.castSucc) else Abar j)
            (if Fin.last r ∈ S then dv (z (Fin.last r)) else vbar) = G_S z' := fun z hz => by
        dsimp only [G_S]
        congr 1
        · ext1 j; by_cases hj : j.castSucc ∈ S
          · simp only [hj, ↓reduceIte, ↓reduceDIte]
            exact congrArg (dA j) (congrFun (Finset.mem_filter.mp hz).2 ⟨j.castSucc, hj⟩)
          · simp [hj]
        · by_cases hk : Fin.last r ∈ S
          · simp only [hk, ↓reduceIte, ↓reduceDIte]
            exact congrArg dv (congrFun (Finset.mem_filter.mp hz).2 ⟨Fin.last r, hk⟩)
          · simp [hk]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hbij,
        injTuples_card, hrem, him]
    have hprod_split : (∏ i ∈ Finset.range (r + 1), ((D.card : ℝ) - i)) =
        (∏ i ∈ Finset.range S.card, ((D.card : ℝ) - i)) * (c : ℝ) := by
      have hcast : (c : ℝ) =
          ∏ i ∈ Finset.range (r + 1 - S.card), ((D.card : ℝ) - ((S.card + i : ℕ) : ℝ)) := by
        rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun i hi => by
          rw [Finset.mem_range] at hi
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add]; ring
      conv_lhs => rw [show Finset.range (r + 1) = Finset.range (S.card + (r + 1 - S.card)) from
        congrArg Finset.range (Nat.add_sub_of_le hS_le).symm, Finset.prod_range_add]
      rw [hcast]
    have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i hi => by
      rw [Finset.mem_range] at hi; omega)
    have hmob := sum_injTuples_eq_sum_finpartition S D G_S
    rw [wrTupleExpectation_eq_falling_factorial_inv_mul_sum, hsplit, hprod_split, mul_inv,
      smul_smul, mul_assoc _ (c : ℝ)⁻¹ (c : ℝ), inv_mul_cancel₀ hc_ne, mul_one, hmob]
    have hfilt_zero : ∑ P ∈ (Finset.univ : Finset (Finpartition S)).filter
          (fun P => ¬ ∀ B ∈ P.parts, 2 ≤ B.card),
        (∏ B ∈ P.parts, (-1 : ℝ) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ)) •
          ∑ x : P.parts → D, G_S (partFill S P x) = 0 := by
      refine Finset.sum_eq_zero fun P hP => ?_
      rw [Finset.mem_filter] at hP; push Not at hP; obtain ⟨B₀, hB₀, hlt⟩ := hP.2
      have h1 : 1 ≤ B₀.card := (P.nonempty_of_mem_parts hB₀).card_pos
      have hsum0 := sum_clmVecProd_part_eq_zero_of_singleton P hB₀ (by omega) hD_nonempty
        hD_nonempty.choose Abar dA vbar dv hdA_zero hdv_zero
      have hcongr : (∑ x : P.parts → D, G_S (partFill S P x)) = 0 := by
        convert hsum0 using 2 with x
        dsimp only [G_S, partFill]
        congr 1
        · ext1 j; by_cases hj : j.castSucc ∈ S <;> simp [hj]
        · by_cases hk : Fin.last r ∈ S <;> simp [hk]
      rw [hcongr, smul_zero]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun P : Finpartition S => ∀ B ∈ P.parts, 2 ≤ B.card), hfilt_zero, add_zero, Finset.smul_sum]
    by_cases hS0 : S = ∅
    · subst hS0
      have hf0 : (Finset.univ : Finset (Finpartition (∅ : Finset (Fin (r + 1))))).filter
          (fun P => ∀ B ∈ P.parts, 2 ≤ B.card) = {Finpartition.empty _} := by
        ext P; simp [finpartition_empty_eq P]
      simp only [term, hf0, Finset.sum_singleton, Finset.card_empty, Finset.range_zero,
        Finset.prod_empty, inv_one, one_smul, Finpartition.empty_parts,
        empAvg_def, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
        pow_zero, Nat.cast_one, Finset.notMem_empty, ↓reduceDIte]
      have hemp : ∀ i : (Finpartition.empty (Finset (Fin (r + 1)))).parts, False := fun i =>
        Finset.notMem_empty i.1
          (by rw [← Finpartition.empty_parts (Finset (Fin (r + 1)))]; exact i.2)
      let x₀ : (Finpartition.empty (Finset (Fin (r + 1)))).parts → D := fun i => (hemp i).elim
      rw [Finset.sum_eq_single x₀
        (fun x _ hx => (hx (funext fun i => (hemp i).elim)).elim)
        (fun h => (h (Finset.mem_univ _)).elim)]
      simp [G_S, clmVecProd_def]
    · have hpref : ∏ i ∈ Finset.range S.card, (D.card : ℝ) / ((D.card : ℝ) - i) =
          (D.card : ℝ) ^ S.card * (∏ i ∈ Finset.range S.card, ((D.card : ℝ) - i))⁻¹ := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, div_eq_mul_inv]
      dsimp only [term]
      rw [hpref, Finset.smul_sum]
      refine Finset.sum_congr rfl fun P _ => ?_
      have hcard_fun : ((Finset.univ : Finset (P.parts → D)).card : ℝ) =
          (D.card : ℝ) ^ P.parts.card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Nat.cast_pow]
      have hsum_sub : ∑ B ∈ P.parts, (B.card - 1) = S.card - P.parts.card := by
        have h1 := Finset.sum_add_distrib (s := P.parts) (f := fun B => B.card - 1)
          (g := fun _ => 1)
        have hadd : ∑ B ∈ P.parts, (B.card - 1 + 1) = S.card :=
          (Finset.sum_congr rfl fun B hB =>
            Nat.sub_add_cancel (P.nonempty_of_mem_parts hB).card_pos).trans P.sum_card_parts
        rw [hadd, Finset.sum_const, smul_eq_mul, mul_one] at h1; omega
      have hple : P.parts.card ≤ S.card := by
        have := P.sum_card_parts
        have hpos : P.parts.card ≤ ∑ B ∈ P.parts, B.card := by
          simpa using Finset.sum_le_sum fun B hB =>
            Nat.succ_le_of_lt (P.nonempty_of_mem_parts hB).card_pos
        omega
      have hsign_eq : (∏ B ∈ P.parts,
          (-(D.card : ℝ)⁻¹) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ)) =
          (D.card : ℝ)⁻¹ ^ (S.card - P.parts.card) *
            ∏ B ∈ P.parts, (-1 : ℝ) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ) := by
        calc
          ∏ B ∈ P.parts, (-(D.card : ℝ)⁻¹) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ)
              = ∏ B ∈ P.parts, (D.card : ℝ)⁻¹ ^ (B.card - 1) *
                  ((-1 : ℝ) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ)) :=
                Finset.prod_congr rfl fun B _ => by
                  rw [show -(D.card : ℝ)⁻¹ = (D.card : ℝ)⁻¹ * (-1 : ℝ) by ring, mul_pow]; ring
          _ = (D.card : ℝ)⁻¹ ^ (S.card - P.parts.card) *
                ∏ B ∈ P.parts, (-1 : ℝ) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ) := by
              rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_sub]
      rw [empAvg_def, hcard_fun, hsign_eq, smul_smul, smul_smul, smul_smul]
      congr 1
      have hpow_eq : (D.card : ℝ) ^ S.card * ((D.card : ℝ)⁻¹ ^ (S.card - P.parts.card) *
          (D.card : ℝ)⁻¹ ^ P.parts.card) = 1 := by
        rw [← pow_add, Nat.sub_add_cancel hple, ← mul_pow, mul_inv_cancel₀ hD_ne, one_pow]
      calc
        (∏ i ∈ Finset.range S.card, ((D.card : ℝ) - i))⁻¹ *
            ∏ B ∈ P.parts, (-1 : ℝ) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ)
            = (D.card : ℝ) ^ S.card *
                ((D.card : ℝ)⁻¹ ^ (S.card - P.parts.card) * (D.card : ℝ)⁻¹ ^ P.parts.card) *
                ((∏ i ∈ Finset.range S.card, ((D.card : ℝ) - i))⁻¹ *
                  ∏ B ∈ P.parts, (-1 : ℝ) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ)) := by
              rw [hpow_eq, one_mul]
        _ = _ := by ring
  have hfull : wrTupleExpectation D (r + 1)
        (fun z => clmVecProd (fun j => A j (z j.castSucc)) (v (z (Fin.last r)))) =
      ∑ S : Finset (Fin (r + 1)), term S := by
    have hsplit_z : ∀ z : Fin (r + 1) → Z,
        clmVecProd (fun j => A j (z j.castSucc)) (v (z (Fin.last r))) =
          ∑ S : Finset (Fin (r + 1)),
            clmVecProd (fun j : Fin r => if j.castSucc ∈ S then dA j (z j.castSucc) else Abar j)
              (if Fin.last r ∈ S then dv (z (Fin.last r)) else vbar) := fun z => by
      have hrew := clmVecProd_add Abar (fun j => dA j (z j.castSucc)) vbar (dv (z (Fin.last r)))
      have hA_eq : (fun j : Fin r => Abar j + dA j (z j.castSucc)) =
          fun j => A j (z j.castSucc) := funext fun j => add_sub_cancel _ _
      have hv_eq : vbar + dv (z (Fin.last r)) = v (z (Fin.last r)) := add_sub_cancel _ _
      rwa [hA_eq, hv_eq] at hrew
    simp_rw [hsplit_z, wrTupleExpectation_def, empAvg_def]
    rw [Finset.sum_comm, Finset.smul_sum]
    exact Finset.sum_congr rfl fun S _ => by rw [← empAvg_def, ← wrTupleExpectation_def, hexpand_S]
  have h0 : term ∅ = clmVecProd Abar vbar := by
    have h := (hexpand_S ∅).symm
    simp only [Finset.notMem_empty, ↓reduceIte] at h
    exact h.trans (wrTupleExpectation_const (D := D) hrD (clmVecProd Abar vbar))
  have h1 : ∀ S : Finset (Fin (r + 1)), S.card = 1 → term S = 0 := fun S hS => by
    have hf1 : (Finset.univ : Finset (Finpartition S)).filter
        (fun P => ∀ B ∈ P.parts, 2 ≤ B.card) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun P _ hP => by
        obtain ⟨B, hB⟩ := P.parts_nonempty (Finset.card_pos.mp (by omega : 0 < S.card)).ne_empty
        have := hP B hB; have := Finset.card_le_card (P.le hB); omega
    simp [term, hf1]
  have h2_term : ∀ S : Finset (Fin (r + 1)), S.card = 2 →
      term S = -((D.card : ℝ) - 1)⁻¹ •
        empAvg D fun x =>
          clmVecProd (fun q : Fin r => if q.castSucc ∈ S then dA q x else Abar q)
            (if Fin.last r ∈ S then dv x else vbar) := fun S hS => by
    have hne : S ≠ ∅ := (Finset.card_pos.mp (by omega : 0 < S.card)).ne_empty
    let P₀ : Finpartition S := Finpartition.indiscrete hne
    have hf2 : (Finset.univ : Finset (Finpartition S)).filter
        (fun P => ∀ B ∈ P.parts, 2 ≤ B.card) = {P₀} := by
      ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hP => ?_, fun h B hB => by
        rw [h] at hB; simp only [P₀, Finpartition.indiscrete_parts, Finset.mem_singleton] at hB
        rw [hB, hS]⟩
      have hcard : 2 * P.parts.card ≤ 2 := by
        simpa [Finset.sum_const, mul_comm] using
          (Finset.sum_le_sum hP).trans_eq (P.sum_card_parts.trans hS)
      have hP1 : P.parts.card = 1 := by have := (P.parts_nonempty hne).card_pos; omega
      obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hP1
      have hBA : B = S := by have := P.sup_parts; rwa [hB, Finset.sup_singleton, id_eq] at this
      ext p; simp [P₀, hB, hBA]
    have hpref : ∏ i ∈ Finset.range 2, (D.card : ℝ) / ((D.card : ℝ) - i) =
        (D.card : ℝ) / ((D.card : ℝ) - 1) := by
      rw [Finset.prod_range_succ, Finset.prod_range_one]; simp [div_self hD_ne]
    have hc : ((D.card : ℝ) / ((D.card : ℝ) - 1)) * (-((D.card : ℝ)⁻¹)) =
        -((D.card : ℝ) - 1)⁻¹ := by
      have hDm1 : (D.card : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ D.card := by exact_mod_cast (by omega : 2 ≤ D.card)
        linarith
      field_simp
    let hbij_D : (P₀.parts → D) ≃ D :=
      { toFun := fun x => x ⟨S, by simp [P₀]⟩
        invFun := fun d _ => d
        left_inv := fun x => funext fun ⟨B, hB⟩ => by
          have hBS : B = S := by simpa [P₀] using hB
          subst hBS; rfl
        right_inv := fun _ => rfl }
    have havg_eq : empAvg (Finset.univ : Finset (P₀.parts → D)) (fun x =>
          clmVecProd (fun j : Fin r =>
            if hj : j.castSucc ∈ S then dA j (x ⟨P₀.part j.castSucc, P₀.part_mem.mpr hj⟩).1
            else Abar j)
            (if hk : Fin.last r ∈ S then dv (x ⟨P₀.part (Fin.last r), P₀.part_mem.mpr hk⟩).1
            else vbar)) =
        empAvg D fun x =>
          clmVecProd (fun q : Fin r => if q.castSucc ∈ S then dA q x else Abar q)
            (if Fin.last r ∈ S then dv x else vbar) := by
      have hcard_p : (Finset.univ : Finset (P₀.parts → D)).card = D.card := by
        simpa using Fintype.card_congr hbij_D
      rw [empAvg_def, empAvg_def, hcard_p]
      congr 1
      rw [← Finset.sum_coe_sort D (fun d =>
        clmVecProd (fun q : Fin r => if q.castSucc ∈ S then dA q d else Abar q)
          (if Fin.last r ∈ S then dv d else vbar))]
      exact Fintype.sum_equiv hbij_D _ _ fun x => by
        congr 1
        · ext1 j; by_cases hj : j.castSucc ∈ S
          · simp only [hj, ↓reduceIte, ↓reduceDIte]
            have hpj : (⟨P₀.part j.castSucc, P₀.part_mem.mpr hj⟩ : P₀.parts) = ⟨S, by simp [P₀]⟩ :=
              Subtype.ext (P₀.part_eq_of_mem (by simp [P₀]) hj)
            rw [hpj]; rfl
          · simp [hj]
        · by_cases hk : Fin.last r ∈ S
          · simp only [hk, ↓reduceIte, ↓reduceDIte]
            have hpk : (⟨P₀.part (Fin.last r), P₀.part_mem.mpr hk⟩ : P₀.parts) =
                ⟨S, by simp [P₀]⟩ :=
              Subtype.ext (P₀.part_eq_of_mem (by simp [P₀]) hk)
            rw [hpk]; rfl
          · simp [hk]
    dsimp only [term]
    rw [hf2, Finset.sum_singleton, hS, hpref, havg_eq]
    simp only [P₀, Finpartition.indiscrete_parts, Finset.prod_singleton, hS]
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.factorial_one, Nat.cast_one, mul_one,
      smul_smul, hc]
  have h2_sum :
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin (r + 1)))).filter (fun S => S.card = 2), term S =
        -((D.card : ℝ) - 1)⁻¹ •
          ∑ i : Fin (r + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
            empAvg D fun x =>
              clmVecProd (fun q : Fin r =>
                if q.castSucc = i ∨ q.castSucc = j then dA q x else Abar q)
                (if Fin.last r = i ∨ Fin.last r = j then dv x else vbar) := by
    have hpair :
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin (r + 1)))).filter (fun S => S.card = 2), term S =
          ∑ i : Fin (r + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
            term ({i, j} : Finset (Fin (r + 1))) := by
      rw [← Finset.sum_sigma (Finset.univ : Finset (Fin (r + 1)))
        (fun i => Finset.univ.filter (fun j => i < j)) (fun p => term {p.1, p.2})]; symm
      refine Finset.sum_bij (fun p _ => ({p.1, p.2} : Finset (Fin (r + 1))))
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.card_pair (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.ne⟩)
        (fun ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ heq => by
          have hij₁ : i₁ < j₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2
          have hij₂ : i₂ < j₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2
          have hm : ∀ x, x = i₁ ∨ x = j₁ ↔ x = i₂ ∨ x = j₂ := fun x => by
            simpa using Finset.ext_iff.mp heq x
          rcases (hm i₁).mp (Or.inl rfl) with rfl | rfl
          · rcases (hm j₁).mp (Or.inr rfl) with rfl | rfl
            · exact (hij₁.ne rfl).elim
            · rfl
          · rcases (hm i₂).mpr (Or.inl rfl) with rfl | rfl
            · exact (hij₂.ne rfl).elim
            · exact (lt_asymm hij₁ hij₂).elim)
        (fun S hS => by
          obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hS).2
          rcases lt_or_gt_of_ne hxy with hlt | hlt
          · exact ⟨⟨x, y⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩, rfl⟩
          · exact ⟨⟨y, x⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩, Finset.pair_comm y x⟩)
        (fun _ _ => rfl)
    have hcov : ∀ i : Fin (r + 1), ∀ j ∈ Finset.univ.filter (fun j => i < j),
        term ({i, j} : Finset (Fin (r + 1))) = -((D.card : ℝ) - 1)⁻¹ •
          empAvg D fun x =>
            clmVecProd (fun q : Fin r =>
              if q.castSucc = i ∨ q.castSucc = j then dA q x else Abar q)
              (if Fin.last r = i ∨ Fin.last r = j then dv x else vbar) := fun i j hj => by
      have hij : i < j := (Finset.mem_filter.mp hj).2
      rw [h2_term ({i, j}) (Finset.card_pair hij.ne)]
      simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [hpair]
    simp_rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (hcov i)), ← Finset.smul_sum]
  have hdiff_eq :
      wrTupleExpectation D (r + 1)
          (fun z => clmVecProd (fun j => A j (z j.castSucc)) (v (z (Fin.last r)))) -
        (clmVecProd Abar vbar -
          ((D.card : ℝ) - 1)⁻¹ • ∑ i : Fin (r + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
            empAvg D fun x =>
              clmVecProd (fun q : Fin r =>
                if q.castSucc = i ∨ q.castSucc = j then dA q x else Abar q)
                (if Fin.last r = i ∨ Fin.last r = j then dv x else vbar)) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin (r + 1)))).filter (fun S => 3 ≤ S.card),
        term S := by
    rw [hfull]
    have hsplit3 := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun S : Finset (Fin (r + 1)) => 3 ≤ S.card) term).symm
    have hlt3 : (Finset.univ : Finset (Finset (Fin (r + 1)))).filter (fun S => ¬ 3 ≤ S.card) =
        (Finset.univ : Finset (Finset (Fin (r + 1)))).filter (fun S => S.card = 2) ∪
          (Finset.univ : Finset (Finset (Fin (r + 1)))).filter (fun S => S.card ≤ 1) := by
      ext S; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hdisj2 : Disjoint
        ((Finset.univ : Finset (Finset (Fin (r + 1)))).filter (fun S => S.card = 2))
        ((Finset.univ : Finset (Finset (Fin (r + 1)))).filter (fun S => S.card ≤ 1)) :=
      Finset.disjoint_left.mpr fun S h2 h1' => by simp only [Finset.mem_filter] at h2 h1'; omega
    have hle1 : ∑ S ∈ (Finset.univ : Finset (Finset (Fin (r + 1)))).filter (fun S => S.card ≤ 1),
        term S = term ∅ := by
      let S1 : Finset (Finset (Fin (r + 1))) :=
        (Finset.univ : Finset (Finset (Fin (r + 1)))).filter (fun S => S.card ≤ 1)
      have hmem0 : (∅ : Finset (Fin (r + 1))) ∈ S1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      have hrem : ∑ S ∈ S1.erase ∅, term S = 0 := Finset.sum_eq_zero fun S hS => by
        rw [Finset.mem_erase, Finset.mem_filter] at hS
        have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS.1)
        exact h1 S (by omega)
      change ∑ S ∈ S1, term S = term ∅
      rw [← Finset.add_sum_erase S1 term hmem0, hrem, add_zero]
    rw [hsplit3, hlt3, Finset.sum_union hdisj2, hle1, h0, h2_sum]
    module
  rw [hdiff_eq]
  have hAbar_le : ∀ j : Fin r, ‖Abar j‖ ≤ M_A :=
    fun j => opCov_norm_empAvg_le D (A j) hMA (hA j)
  have hvbar_le : ‖vbar‖ ≤ M_v := opCov_norm_empAvg_le D v hMv hv
  have hdA_le : ∀ j : Fin r, ∀ x ∈ D, ‖dA j x‖ ≤ 2 * M_A := fun j x hx =>
    (norm_sub_le _ _).trans ((add_le_add (hA j x hx) (hAbar_le j)).trans_eq (by ring))
  have hdv_le : ∀ x ∈ D, ‖dv x‖ ≤ 2 * M_v := fun x hx =>
    (norm_sub_le _ _).trans ((add_le_add (hv x hx) hvbar_le).trans_eq (by ring))
  let gB : Fin (r + 1) → ℝ := fun q => if q = Fin.last r then 2 * M_v else 2 * M_A
  let fB : Fin (r + 1) → ℝ := fun q => if q = Fin.last r then M_v else M_A
  let wProd : Finset (Fin (r + 1)) → ℝ := fun S =>
    (∏ q ∈ S, gB q) * ∏ q ∈ Finset.univ \ S, fB q
  have hwProd_nn : ∀ S, 0 ≤ wProd S := fun S =>
    mul_nonneg (Finset.prod_nonneg fun q _ => by dsimp only [gB]; split_ifs <;> positivity)
      (Finset.prod_nonneg fun q _ => by dsimp only [fB]; split_ifs <;> positivity)
  have hterm_le :
      ∀ S ∈ (Finset.univ : Finset (Finset (Fin (r + 1)))).filter (fun S => 3 ≤ S.card),
      ‖term S‖ ≤ ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k * ((D.card : ℝ) - k)⁻¹ ^ 2 *
        (((r + 1).factorial : ℝ) * wProd S) := fun S hS => by
    have hS3 : 3 ≤ S.card := (Finset.mem_filter.mp hS).2
    have hSk : S.card ≤ r + 1 := by simpa using Finset.card_le_univ S
    let filt := (Finset.univ : Finset (Finpartition S)).filter
      (fun P => ∀ B ∈ P.parts, 2 ≤ B.card)
    have hpref_nn : 0 ≤ ∏ i ∈ Finset.range S.card, (D.card : ℝ) / ((D.card : ℝ) - i) :=
      Finset.prod_nonneg fun i hi => by
        have : (i : ℝ) < D.card := by
          have := Finset.mem_range.mp hi; exact_mod_cast (this.trans_le (hSk.trans hrD))
        exact div_nonneg hD_pos.le (by linarith)
    have hP_le : ∀ P ∈ filt,
        ‖(∏ B ∈ P.parts, (-(D.card : ℝ)⁻¹) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ)) •
            empAvg (Finset.univ : Finset (P.parts → D)) fun x =>
              clmVecProd (fun j : Fin r =>
                if hj : j.castSucc ∈ S then
                  dA j (x ⟨P.part j.castSucc, P.part_mem.mpr hj⟩).1
                else Abar j)
                (if hk : Fin.last r ∈ S then
                  dv (x ⟨P.part (Fin.last r), P.part_mem.mpr hk⟩).1
                else vbar)‖ *
          (∏ i ∈ Finset.range S.card, (D.card : ℝ) / ((D.card : ℝ) - i)) ≤
        ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k * ((D.card : ℝ) - k)⁻¹ ^ 2 *
          (wProd S * ∏ B ∈ P.parts, ((B.card - 1).factorial : ℝ)) := fun P hP => by
      have hP2 : ∀ B ∈ P.parts, 2 ≤ B.card := (Finset.mem_filter.mp hP).2
      have hp_2le : 2 * P.parts.card ≤ S.card := by
        simpa [Finset.sum_const, mul_comm] using (Finset.sum_le_sum hP2).trans_eq P.sum_card_parts
      have hsum_sub : ∑ B ∈ P.parts, (B.card - 1) = S.card - P.parts.card := by
        have hsum1 := Finset.sum_add_distrib (s := P.parts) (f := fun B => B.card - 1)
          (g := fun _ => 1)
        have hadd : ∑ B ∈ P.parts, (B.card - 1 + 1) = S.card :=
          (Finset.sum_congr rfl fun B hB => Nat.sub_add_cancel (by have := hP2 B hB; omega)).trans
            P.sum_card_parts
        rw [hadd, Finset.sum_const, smul_eq_mul, mul_one] at hsum1; omega
      have havg_le : ∀ x : P.parts → D,
          ‖clmVecProd (fun j : Fin r =>
              if hj : j.castSucc ∈ S then
                dA j (x ⟨P.part j.castSucc, P.part_mem.mpr hj⟩).1
              else Abar j)
              (if hk : Fin.last r ∈ S then
                dv (x ⟨P.part (Fin.last r), P.part_mem.mpr hk⟩).1
              else vbar)‖ ≤ wProd S := fun x => by
        let A_x : Fin r → (E →L[ℝ] E) := fun j =>
          if hj : j.castSucc ∈ S then dA j (x ⟨P.part j.castSucc, P.part_mem.mpr hj⟩).1
          else Abar j
        let v_x : E :=
          if hk : Fin.last r ∈ S then dv (x ⟨P.part (Fin.last r), P.part_mem.mpr hk⟩).1 else vbar
        let bq : Fin (r + 1) → ℝ := fun q => if q ∈ S then gB q else fB q
        have hprod_le : ∀ (T : Fin r → (E →L[ℝ] E)) (w : E) (h0 : ∀ q, 0 ≤ bq q)
            (hT : ∀ j : Fin r, ‖T j‖ ≤ bq j.castSucc) (hw : ‖w‖ ≤ bq (Fin.last r)),
            ‖clmVecProd T w‖ ≤ ∏ q : Fin (r + 1), bq q := fun T w h0 hT hw => by
          have hgen : ∀ (m : ℕ) (U : Fin m → (E →L[ℝ] E)) (g : Fin m → ℝ),
              (∀ j, 0 ≤ g j) → (∀ j, ‖U j‖ ≤ g j) →
              ‖(List.ofFn U).prod‖ ≤ ∏ j : Fin m, g j := fun m U g hg0 hU => by
            induction m with
            | zero => simp only [List.ofFn_zero, List.prod_nil]
                      exact ContinuousLinearMap.norm_id_le
            | succ m ih =>
              rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
              exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul (hU 0) (ih (fun j => U j.succ) (fun j => g j.succ)
                  (fun j => hg0 j.succ) (fun j => hU j.succ))
                  (norm_nonneg _) (hg0 0))
          rw [Fin.prod_univ_castSucc]
          exact ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hgen r T (fun j => bq j.castSucc) (fun j => h0 j.castSucc) hT) hw
              (norm_nonneg _) (Finset.prod_nonneg fun j _ => h0 j.castSucc)))
        have hle := hprod_le A_x v_x
          (fun q => by dsimp only [bq, gB, fB]; split_ifs <;> positivity)
          (fun j => by
            dsimp only [A_x, bq, gB, fB]
            have hne : j.castSucc ≠ Fin.last r := (Fin.castSucc_lt_last j).ne
            simp only [hne, ↓reduceIte]
            by_cases hj : j.castSucc ∈ S
            · simp only [hj, ↓reduceIte, ↓reduceDIte]
              exact hdA_le j _ (x ⟨P.part j.castSucc, P.part_mem.mpr hj⟩).2
            · simp only [hj, ↓reduceIte, ↓reduceDIte]
              exact hAbar_le j)
          (by
            dsimp only [v_x, bq, gB, fB]
            simp only [↓reduceIte]
            by_cases hk : Fin.last r ∈ S
            · simp only [hk, ↓reduceIte, ↓reduceDIte]
              exact hdv_le _ (x ⟨P.part (Fin.last r), P.part_mem.mpr hk⟩).2
            · simp only [hk, ↓reduceIte, ↓reduceDIte]
              exact hvbar_le)
        refine hle.trans_eq ?_
        dsimp only [wProd]
        rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
        congr 1
        · exact Finset.prod_congr rfl fun q hq => by simp [bq, hq]
        · exact Finset.prod_congr rfl fun q hq => by simp [bq, (Finset.mem_sdiff.mp hq).2]
      have havg_all : ‖empAvg (Finset.univ : Finset (P.parts → D)) fun x =>
            clmVecProd (fun j : Fin r =>
              if hj : j.castSucc ∈ S then
                dA j (x ⟨P.part j.castSucc, P.part_mem.mpr hj⟩).1
              else Abar j)
              (if hk : Fin.last r ∈ S then
                dv (x ⟨P.part (Fin.last r), P.part_mem.mpr hk⟩).1
              else vbar)‖ ≤ wProd S :=
        opCov_norm_empAvg_le _ _ (hwProd_nn S) fun x _ => havg_le x
      have hwt :
          |∏ B ∈ P.parts, (-(D.card : ℝ)⁻¹) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ)| =
          (D.card : ℝ)⁻¹ ^ (S.card - P.parts.card) *
            ∏ B ∈ P.parts, ((B.card - 1).factorial : ℝ) := by
        rw [Finset.abs_prod]
        calc
          ∏ B ∈ P.parts, |(-(D.card : ℝ)⁻¹) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ)|
              = ∏ B ∈ P.parts, (D.card : ℝ)⁻¹ ^ (B.card - 1) * ((B.card - 1).factorial : ℝ) :=
                Finset.prod_congr rfl fun B _ => by
                  rw [abs_mul, abs_pow, abs_neg, abs_inv, Nat.abs_cast, Nat.abs_cast]
          _ = (D.card : ℝ)⁻¹ ^ (S.card - P.parts.card) *
                ∏ B ∈ P.parts, ((B.card - 1).factorial : ℝ) := by
              rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_sub]
      have hcoeff := centered_coeff_le hkD (hSk.trans hrk) (by omega : P.parts.card ≤ S.card)
        (by omega)
      rw [norm_smul, Real.norm_eq_abs, hwt]
      calc
        ((D.card : ℝ)⁻¹ ^ (S.card - P.parts.card) * ∏ B ∈ P.parts, ((B.card - 1).factorial : ℝ)) *
            ‖empAvg (Finset.univ : Finset (P.parts → D)) _‖ *
            (∏ i ∈ Finset.range S.card, (D.card : ℝ) / ((D.card : ℝ) - i))
            ≤ ((D.card : ℝ)⁻¹ ^ (S.card - P.parts.card) *
                  ∏ B ∈ P.parts, ((B.card - 1).factorial : ℝ)) * wProd S *
                (∏ i ∈ Finset.range S.card, (D.card : ℝ) / ((D.card : ℝ) - i)) := by gcongr
        _ = ((D.card : ℝ)⁻¹ ^ (S.card - P.parts.card) *
              (∏ i ∈ Finset.range S.card, (D.card : ℝ) / ((D.card : ℝ) - i))) *
            (wProd S * ∏ B ∈ P.parts, ((B.card - 1).factorial : ℝ)) := by ring
        _ ≤ _ := by gcongr
    have hsum_fac :
        (∑ P ∈ filt, ∏ B ∈ P.parts, ((B.card - 1).factorial : ℝ)) ≤ ((r + 1).factorial : ℝ) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _).trans ?_
      have hcast : (∑ P : Finpartition S, ∏ B ∈ P.parts, ((B.card - 1).factorial : ℝ)) =
          (S.card.factorial : ℝ) := by exact_mod_cast sum_finpartition_factorial S
      rw [hcast]; exact_mod_cast Nat.factorial_le hSk
    dsimp only [term]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpref_nn, mul_comm]
    calc
      ‖∑ P ∈ filt, _‖ * (∏ i ∈ Finset.range S.card, (D.card : ℝ) / ((D.card : ℝ) - i))
          ≤ (∑ P ∈ filt, ‖_‖) *
              (∏ i ∈ Finset.range S.card, (D.card : ℝ) / ((D.card : ℝ) - i)) :=
            mul_le_mul_of_nonneg_right (norm_sum_le _ _) hpref_nn
      _ = ∑ P ∈ filt, ‖_‖ * (∏ i ∈ Finset.range S.card, (D.card : ℝ) / ((D.card : ℝ) - i)) :=
            Finset.sum_mul _ _ _
      _ ≤ ∑ P ∈ filt, ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k * ((D.card : ℝ) - k)⁻¹ ^ 2 *
            (wProd S * ∏ B ∈ P.parts, ((B.card - 1).factorial : ℝ)) := Finset.sum_le_sum hP_le
      _ = ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k * ((D.card : ℝ) - k)⁻¹ ^ 2 *
            (wProd S * ∑ P ∈ filt, ∏ B ∈ P.parts, ((B.card - 1).factorial : ℝ)) := by
            simp_rw [← Finset.mul_sum]
      _ ≤ _ := by
            rw [mul_comm (wProd S)]
            gcongr
  have hbinom : (∑ S : Finset (Fin (r + 1)), wProd S) = (3 * M_A) ^ r * (3 * M_v) := by
    calc (∑ S : Finset (Fin (r + 1)), (∏ q ∈ S, gB q) * ∏ q ∈ Finset.univ \ S, fB q)
        = ∏ q : Fin (r + 1), (gB q + fB q) := (Finset.prod_add gB fB Finset.univ).symm
      _ = (∏ j : Fin r, (gB j.castSucc + fB j.castSucc)) * (gB (Fin.last r) + fB (Fin.last r)) :=
          Fin.prod_univ_castSucc _
      _ = (3 * M_A) ^ r * (3 * M_v) := by
          have h1 : ∀ j : Fin r, gB j.castSucc + fB j.castSucc = 3 * M_A := fun j => by
            have hne := (Fin.castSucc_lt_last j).ne
            dsimp only [gB, fB]; simp only [hne, ↓reduceIte]; ring
          have h2 : gB (Fin.last r) + fB (Fin.last r) = 3 * M_v := by
            dsimp only [gB, fB]; simp only [↓reduceIte]; ring
          rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_const, Finset.card_fin, h2]
  calc
    ‖∑ S ∈ (Finset.univ : Finset (Finset (Fin (r + 1)))).filter (fun S => 3 ≤ S.card),
        term S‖
        ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin (r + 1)))).filter (fun S => 3 ≤ S.card),
            ‖term S‖ := norm_sum_le _ _
    _ ≤ ∑ S : Finset (Fin (r + 1)),
          ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k * ((D.card : ℝ) - k)⁻¹ ^ 2 *
            (((r + 1).factorial : ℝ) * wProd S) :=
        (Finset.sum_le_sum hterm_le).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun S _ _ => mul_nonneg (by positivity)
            (mul_nonneg (Nat.cast_nonneg _) (hwProd_nn S)))
    _ = ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k * ((D.card : ℝ) - k)⁻¹ ^ 2 *
          (((r + 1).factorial : ℝ) * ∑ S : Finset (Fin (r + 1)), wProd S) := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
    _ = _ := by rw [hbinom, div_eq_mul_inv, inv_pow]; ring

/-- Single-bound specialization of `wrTupleExpectation_clmVecProd_approx_cov_mul` where both
operators and vectors are bounded by `M`. -/
theorem wrTupleExpectation_clmVecProd_approx_cov [DecidableEq Z] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Finset Z} {r k : ℕ} (hrk : r + 1 ≤ k) (hkD : k < D.card)
    (A : Fin r → Z → (E →L[ℝ] E)) (v : Z → E) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ j : Fin r, ∀ x ∈ D, ‖A j x‖ ≤ M) (hv : ∀ x ∈ D, ‖v x‖ ≤ M) :
    let Abar : Fin r → (E →L[ℝ] E) := fun j => empAvg D (A j)
    let vbar : E := empAvg D v
    let dA : Fin r → Z → (E →L[ℝ] E) := fun j x => A j x - Abar j
    let dv : Z → E := fun x => v x - vbar
    let pairTerm : Fin (r + 1) → Fin (r + 1) → E := fun i j =>
      empAvg D fun x =>
        clmVecProd (fun q : Fin r =>
          if q.castSucc = i ∨ q.castSucc = j then dA q x else Abar q)
          (if Fin.last r = i ∨ Fin.last r = j then dv x else vbar)
    ‖wrTupleExpectation D (r + 1)
          (fun z => clmVecProd (fun j => A j (z j.castSucc)) (v (z (Fin.last r)))) -
        (clmVecProd Abar vbar -
          ((D.card : ℝ) - 1)⁻¹ •
            ∑ i : Fin (r + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j), pairTerm i j)‖ ≤
      ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k *
        (((r + 1).factorial : ℝ) * (3 * M) ^ (r + 1)) / ((D.card : ℝ) - k) ^ 2 := by
  exact (wrTupleExpectation_clmVecProd_approx_cov_mul hrk hkD A v hM hM hA hv).trans_eq
    (by ring)

end OperatorCovariance

end Papers.arxiv_2312_16143

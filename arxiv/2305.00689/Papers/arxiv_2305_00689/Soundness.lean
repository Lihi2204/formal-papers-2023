module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Wills, Ting-Chun Lin, Min-Hsiu Hsieh,
   "General Distance Balancing for Quantum Locally Testable Codes", arXiv:2305.00689,
   https://arxiv.org/abs/2305.00689. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00689.DistanceBalancingParams
public import Papers.arxiv_2305_00689.QuantumLTC

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of Distance Balancing: Lemmas 3.1 and 3.2

This file proves the two main classical soundness lower bounds for the distance-balanced chain
complex `distanceBalanced C H` (Section 3.1 of arXiv:2305.00689) and combines them via Lemma 2.1
into the explicit quantum LTC soundness bound for `distanceBalanced C H`:

* **Lemma 3.1** (`kerd2tSoundness`, `main.tex:337-477`): if `C.hZ` has
  classical soundness `ρZ` and `H` has independent checks, then `dbHZ C H` ($\partial_2^T$) has
  classical soundness at least
  `(1 / (|E| + 1)) * min (|C_Z| * ρZ / |Q|) 1 * (n' / n_Z')`, where `n' = |Q| * |V| + |C_X| * |E|`
  and `n_Z' = |C_Z| * |V| + |Q| * |E|`.
* **Lemma 3.2** (`kerd1Soundness`, `main.tex:479-636`): if `C.hX` has
  classical soundness `ρX` and `H` has independent checks, then `dbHX C H` ($\partial_1$) has
  classical soundness at least
  `(1 / |V|) * min (|C_X| * ρX / |Q|) 1 * ((|Q| * |V| + |C_X| * |E|) / (|C_X| * |V|))`.
* **Combined quantum soundness** (`distanceBalanced_isQuantumLTC`): combining Lemma 2.1
  (forward), Lemmas 3.1 and 3.2, and the sharp repaired converse of Lemma 2.1 gives an explicit
  quantum soundness lower bound scaling as `Ω(ρ / |V|)` that preserves the upper-bound hypothesis
  `ρ' ≤ min (2 n' / n_X') (2 n' / n_Z')` for iterated application in Corollary 1.1.

## Main results

* `Papers.arxiv_2305_00689.kerd2tSoundness`
* `Papers.arxiv_2305_00689.kerd1Soundness`
* `Papers.arxiv_2305_00689.distanceBalanced_isQuantumLTC`
* `Papers.arxiv_2305_00689.distanceBalanced_soundness_le_cap`
-/

public section

noncomputable section

open Finset Matrix QuantumCoding TauCeti
open scoped BigOperators

namespace Papers.arxiv_2305_00689

/-! ### 1. Lemma 3.1: Soundness of $\partial_2^T$ (`dbHZ C H`) -/

section Lemma31

/-- **Lemma 3.1** (`\label{kerd2tSoundness}`, `main.tex:337-477`): if `C` is a commuting CSS code
whose `Z`-check matrix `C.hZ` has classical soundness `ρZ`, and `H : Matrix E V (ZMod 2)` has
independent checks, then the distance-balanced `Z`-check matrix `dbHZ C H` ($\partial_2^T$) has
classical soundness at least
`(1 / (|E| + 1)) * min (|C_Z| * ρZ / |Q|) 1 * (n' / n_Z')`, where `n' = |Q| * |V| + |C_X| * |E|`
and `n_Z' = |C_Z| * |V| + |Q| * |E|`. -/
theorem kerd2tSoundness {Q C_X C_Z E V : Type*}
    [Fintype Q] [Fintype C_X] [Fintype C_Z] [Fintype E] [Fintype V]
    [DecidableEq Q] [DecidableEq E] [DecidableEq V]
    [Nonempty Q] [Nonempty C_Z] [Nonempty V]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes)
    {H : Matrix E V (ZMod 2)} (hH : HasIndependentChecks H)
    {ρZ : ℝ} (hZ : IsClassicalLTC C.hZ ρZ) :
    IsClassicalLTC (dbHZ C H)
      ((1 / ((Fintype.card E : ℝ) + 1)) *
        min ((Fintype.card C_Z : ℝ) * ρZ / (Fintype.card Q : ℝ)) 1 *
        (((Fintype.card Q : ℝ) * (Fintype.card V : ℝ) +
            (Fintype.card C_X : ℝ) * (Fintype.card E : ℝ)) /
          ((Fintype.card C_Z : ℝ) * (Fintype.card V : ℝ) +
            (Fintype.card Q : ℝ) * (Fintype.card E : ℝ)))) := by
  classical
  set n : ℝ := (Fintype.card Q : ℝ)
  set nX : ℝ := (Fintype.card C_X : ℝ)
  set nZ : ℝ := (Fintype.card C_Z : ℝ)
  set t : ℝ := (Fintype.card V : ℝ)
  set s : ℝ := (Fintype.card E : ℝ)
  set m : ℝ := min (nZ * ρZ / n) 1
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hnZ_pos : 0 < nZ := Nat.cast_pos.mpr Fintype.card_pos
  have ht_pos : 0 < t := Nat.cast_pos.mpr Fintype.card_pos
  have hs_nn : 0 ≤ s := Nat.cast_nonneg _
  have hnX_nn : 0 ≤ nX := Nat.cast_nonneg _
  have hQ'_pos : 0 < n * t + nX * s := by positivity
  have hZ'_pos : 0 < nZ * t + n * s := by positivity
  have hs1_pos : 0 < s + 1 := by linarith
  by_cases hm : m ≤ 0
  · apply isClassicalLTC_of_nonpos
    have h1 : (1 / (s + 1)) * m ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hm
    exact mul_nonpos_of_nonpos_of_nonneg h1 (by positivity)
  push Not at hm
  have hm_le_one : m ≤ 1 := min_le_right _ _
  have hm_le_Z : m ≤ nZ * ρZ / n := min_le_left _ _
  obtain ⟨P⟩ := exists_pivotData hH
  have hC' : (distanceBalanced C H).Commutes := distanceBalanced_commutes hC H
  rw [isClassicalLTC_iff]
  intro x
  -- Step 1 (`main.tex:354`): add a 1-coboundary `(dbHX C H)ᵀ *ᵥ c` to kill the right block.
  let α₀ : Q × V → ZMod 2 := x ∘ Sum.inl
  let β₀ : C_X × E → ZMod 2 := x ∘ Sum.inr
  have hx_eq : x = Sum.elim α₀ β₀ := by ext (p | p) <;> rfl
  let c : C_X × V → ZMod 2 := fun p ↦ P.liftS (fun e ↦ β₀ (p.1, e)) p.2
  let cob : (Q × V) ⊕ (C_X × E) → ZMod 2 := (dbHX C H)ᵀ *ᵥ c
  have hcob_ker : cob ∈ (dbHZ C H).checkedBy := by
    rw [Matrix.mem_checkedBy_iff]
    have hmul : dbHZ C H * (dbHX C H)ᵀ = 0 := by
      simpa only [distanceBalanced_hX, distanceBalanced_hZ] using hC'.hZ_mul_hX_transpose
    rw [show cob = (dbHX C H)ᵀ *ᵥ c from rfl, Matrix.mulVec_mulVec, hmul, Matrix.zero_mulVec]
  let α₁ : Q × V → ZMod 2 := fun p ↦ α₀ p + (C.hXᵀ *ᵥ fun j ↦ c (j, p.2)) p.1
  have hx1_eq : x + cob = Sum.elim α₁ 0 := by
    ext (⟨q, v⟩ | ⟨j, e⟩)
    · simp only [Pi.add_apply, Sum.elim_inl, α₁, α₀, cob, dbHX_transpose_mulVec_inl]
      rfl
    · simp only [Pi.add_apply, Sum.elim_inr, Pi.zero_apply, cob, dbHX_transpose_mulVec_inr]
      have hlift : (H *ᵥ fun v ↦ c (j, v)) e = β₀ (j, e) :=
        congrFun (P.mulVec_liftS (fun e' ↦ β₀ (j, e'))) e
      change β₀ (j, e) + (H *ᵥ fun v ↦ c (j, v)) e = 0
      rw [hlift, zmod2_add_self]
  -- Step 2 (`main.tex:393`): reduce each non-pivot column `u ∉ P.S` by a closest `z_u ∈ ker H_Z`.
  have hz_exists : ∀ u : V, ∃ z ∈ C.hZ.checkedBy,
      hammingNorm ((fun q ↦ α₁ (q, u)) + z) =
        hammingDistInf (fun q ↦ α₁ (q, u)) (C.hZ.checkedBy : Set (Q → ZMod 2)) :=
    fun u ↦ exists_mem_checkedBy_hammingNorm_add_eq C.hZ (fun q ↦ α₁ (q, u))
  choose z hz_ker hz_dist using hz_exists
  let shiftα : Q × V → ZMod 2 := fun p ↦ ∑ u ∈ P.Sᶜ, z u p.1 * P.pivotKerVec u p.2
  let shift : (Q × V) ⊕ (C_X × E) → ZMod 2 := Sum.elim shiftα 0
  have hshift_ker : shift ∈ (dbHZ C H).checkedBy := by
    rw [Matrix.mem_checkedBy_iff]
    ext (⟨k, v⟩ | ⟨q, e⟩)
    · rw [dbHZ_mulVec_inl]
      simp only [Matrix.mulVec, dotProduct, shiftα, Pi.zero_apply]
      calc ∑ q : Q, C.hZ k q * ∑ u ∈ P.Sᶜ, z u q * P.pivotKerVec u v
          = ∑ q : Q, ∑ u ∈ P.Sᶜ, P.pivotKerVec u v * (C.hZ k q * z u q) := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ ↦ by ring
        _ = ∑ u ∈ P.Sᶜ, P.pivotKerVec u v * (C.hZ *ᵥ z u) k := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
        _ = 0 := Finset.sum_eq_zero fun u _ ↦ by
              rw [Matrix.mem_checkedBy_iff.mp (hz_ker u)]; simp
    · rw [dbHZ_mulVec_inr]
      have h0 : (C.hXᵀ *ᵥ (0 : C_X → ZMod 2)) q = 0 := by simp
      change (H *ᵥ fun v ↦ shiftα (q, v)) e + (C.hXᵀ *ᵥ (0 : C_X → ZMod 2)) q = 0
      rw [h0, add_zero]
      simp only [Matrix.mulVec, dotProduct, shiftα]
      calc ∑ v : V, H e v * ∑ u ∈ P.Sᶜ, z u q * P.pivotKerVec u v
          = ∑ v : V, ∑ u ∈ P.Sᶜ, z u q * (H e v * P.pivotKerVec u v) := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ ↦ by ring
        _ = ∑ u ∈ P.Sᶜ, z u q * (H *ᵥ P.pivotKerVec u) e := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
        _ = 0 := Finset.sum_eq_zero fun u _ ↦ by
              rw [Matrix.mem_checkedBy_iff.mp (P.pivotKerVec_mem_checkedBy u)]; simp
  let α : Q × V → ZMod 2 := fun p ↦ α₁ p + shiftα p
  let x₂ : (Q × V) ⊕ (C_X × E) → ZMod 2 := Sum.elim α 0
  have hx2_eq : x₂ = x + (cob + shift) := by
    rw [← add_assoc, hx1_eq]
    ext (⟨q, v⟩ | ⟨j, e⟩) <;> simp [x₂, α, shift]
  have hker_tot : cob + shift ∈ (dbHZ C H).checkedBy :=
    Submodule.add_mem _ hcob_ker hshift_ker
  have hsyn_eq : dbHZ C H *ᵥ x = dbHZ C H *ᵥ x₂ := by
    rw [hx2_eq, Matrix.mulVec_add, Matrix.mem_checkedBy_iff.mp hker_tot, add_zero]
  have hdist_le_α :
      hammingDistInf x ((dbHZ C H).checkedBy : Set ((Q × V) ⊕ (C_X × E) → ZMod 2)) ≤
        hammingNorm α := by
    calc hammingDistInf x ((dbHZ C H).checkedBy : Set _)
        = hammingDistInf x₂ ((dbHZ C H).checkedBy : Set _) := by
            rw [hx2_eq, hammingDistInf_checkedBy_add (dbHZ C H) x hker_tot]
      _ ≤ hammingNorm x₂ := hammingDistInf_checkedBy_le_hammingNorm (dbHZ C H) x₂
      _ = hammingNorm α := by simp [x₂, hammingNorm_sum_elim]
  -- On non-pivot columns `u ∈ P.Sᶜ`, `α (·, u) = α₁ (·, u) + z u` attains distance to `ker H_Z`.
  have hα_nonpivot : ∀ u ∈ P.Sᶜ,
      hammingNorm (fun q ↦ α (q, u)) =
        hammingDistInf (fun q ↦ α (q, u)) (C.hZ.checkedBy : Set (Q → ZMod 2)) := by
    intro u hu
    have hu_not : u ∉ P.S := Finset.mem_compl.mp hu
    have hcol : (fun q ↦ α (q, u)) = (fun q ↦ α₁ (q, u)) + z u := by
      ext q
      simp only [α, shiftα, Pi.add_apply]
      congr 1
      rw [Finset.sum_eq_single u]
      · simp [P.pivotKerVec_of_notMem _ hu_not]
      · intro v _ hvu; simp [P.pivotKerVec_of_notMem _ hu_not, Ne.symm hvu]
      · intro h; exact absurd hu h
    rw [hcol, hammingDistInf_checkedBy_add C.hZ _ (hz_ker u)]
    exact hz_dist u
  -- Decompose `|dbHZ C H *ᵥ x₂| = W_L + W_R`.
  let WL : ℕ := ∑ v : V, hammingNorm (C.hZ *ᵥ fun q ↦ α (q, v))
  let WR : ℕ := ∑ e : E, hammingNorm (fun q ↦ (H *ᵥ fun v ↦ α (q, v)) e)
  have hsyn_split : hammingNorm (dbHZ C H *ᵥ x₂) = WL + WR := by
    rw [hammingNorm_sum_type]
    congr 1
    · rw [hammingNorm_prod_right]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      congr 1; ext k
      exact dbHZ_mulVec_inl C H α 0 k v
    · rw [hammingNorm_prod_right]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      congr 1; ext q
      have h0 : (C.hXᵀ *ᵥ (0 : C_X → ZMod 2)) q = 0 := by simp
      change (dbHZ C H *ᵥ Sum.elim α 0) (.inr (q, e)) = (H *ᵥ fun v ↦ α (q, v)) e
      rw [dbHZ_mulVec_inr]
      change (H *ᵥ fun v ↦ α (q, v)) e + (C.hXᵀ *ᵥ (0 : C_X → ZMod 2)) q = _
      rw [h0, add_zero]
  -- Left weight bound (`main.tex:404-407`): `WL ≥ m * ∑ u ∈ P.Sᶜ, |α_{:, u}|`.
  have hWL_ge : m * ((∑ u ∈ P.Sᶜ, hammingNorm (fun q ↦ α (q, u)) : ℕ) : ℝ) ≤ (WL : ℝ) := by
    have hsub : ∑ u ∈ P.Sᶜ, hammingNorm (C.hZ *ᵥ fun q ↦ α (q, u)) ≤ WL :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hZ_col : ∀ u ∈ P.Sᶜ,
        m * (hammingNorm (fun q ↦ α (q, u)) : ℝ) ≤
          (hammingNorm (C.hZ *ᵥ fun q ↦ α (q, u)) : ℝ) := by
      intro u hu
      have hltc := hZ.mul_le_hammingNorm (fun q ↦ α (q, u))
      rw [← hα_nonpivot u hu] at hltc
      calc m * (hammingNorm (fun q ↦ α (q, u)) : ℝ)
          ≤ (nZ * ρZ / n) * (hammingNorm (fun q ↦ α (q, u)) : ℝ) :=
            mul_le_mul_of_nonneg_right hm_le_Z (Nat.cast_nonneg _)
        _ ≤ (hammingNorm (C.hZ *ᵥ fun q ↦ α (q, u)) : ℝ) := hltc
    calc m * ((∑ u ∈ P.Sᶜ, hammingNorm (fun q ↦ α (q, u)) : ℕ) : ℝ)
        = ∑ u ∈ P.Sᶜ, m * (hammingNorm (fun q ↦ α (q, u)) : ℝ) := by
            rw [Nat.cast_sum, Finset.mul_sum]
      _ ≤ ∑ u ∈ P.Sᶜ, (hammingNorm (C.hZ *ᵥ fun q ↦ α (q, u)) : ℝ) :=
            Finset.sum_le_sum fun u hu ↦ hZ_col u hu
      _ ≤ (WL : ℝ) := by rw [← Nat.cast_sum]; exact_mod_cast hsub
  -- Right weight bound (`main.tex:428-463`): for each pivot `e : E`,
  -- `|α_{:, eS e}| ≤ WR + ∑ u ∈ P.Sᶜ, |α_{:, u}|`.
  have hpivot_le : ∀ e : E,
      hammingNorm (fun q ↦ α (q, P.eS e)) ≤
        WR + ∑ u ∈ P.Sᶜ, hammingNorm (fun q ↦ α (q, u)) := by
    intro e
    let pe : Q → ZMod 2 := fun q ↦ ∑ u ∈ P.Sᶜ, P.pivotRowVec e u * α (q, u)
    have hpe_le : hammingNorm pe ≤ ∑ u ∈ P.Sᶜ, hammingNorm (fun q ↦ α (q, u)) := by
      calc hammingNorm pe
          = hammingNorm (∑ u ∈ P.Sᶜ, fun q : Q ↦ P.pivotRowVec e u * α (q, u)) := by
              congr 1; ext q; simp [pe]
        _ ≤ ∑ u ∈ P.Sᶜ, hammingNorm (fun q : Q ↦ P.pivotRowVec e u * α (q, u)) :=
              hammingNorm_sum_le P.Sᶜ _
        _ ≤ ∑ u ∈ P.Sᶜ, hammingNorm (fun q : Q ↦ α (q, u)) :=
              Finset.sum_le_sum fun u _ ↦ hammingNorm_smul_le _ _
    have hcomb_eq : (fun q ↦ α (q, P.eS e) + pe q) =
        ∑ e' : E, fun q ↦ P.Hinv e e' * (H *ᵥ fun v ↦ α (q, v)) e' := by
      ext q
      have hsplit : ∑ v : V, P.pivotRowVec e v * α (q, v) =
          (∑ v ∈ P.S, P.pivotRowVec e v * α (q, v)) +
          (∑ v ∈ P.Sᶜ, P.pivotRowVec e v * α (q, v)) := by
        rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      have hS_part : ∑ v ∈ P.S, P.pivotRowVec e v * α (q, v) = α (q, P.eS e) := by
        rw [← Finset.sum_coe_sort P.S (fun v ↦ P.pivotRowVec e v * α (q, v))]
        rw [← Fintype.sum_equiv P.eS
          (fun e' ↦ P.pivotRowVec e (P.eS e') * α (q, P.eS e'))
          (fun v ↦ P.pivotRowVec e v.1 * α (q, v.1)) (fun _ ↦ rfl)]
        rw [Finset.sum_eq_single e]
        · simp [P.pivotRowVec_pivot]
        · intro e' _ he'; simp [P.pivotRowVec_pivot, Ne.symm he']
        · intro h; exact absurd (Finset.mem_univ e) h
      have hLHS : α (q, P.eS e) + pe q = ∑ v : V, P.pivotRowVec e v * α (q, v) := by
        rw [hsplit, hS_part]
      rw [hLHS]
      simp_rw [P.pivotRowVec_apply]
      simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.col_apply]
      calc ∑ v : V, (∑ e' : E, P.Hinv e e' * H e' v) * α (q, v)
          = ∑ v : V, ∑ e' : E, P.Hinv e e' * (H e' v * α (q, v)) := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun e' _ ↦ by ring
        _ = ∑ e' : E, P.Hinv e e' * ∑ v : V, H e' v * α (q, v) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun e' _ ↦ (Finset.mul_sum _ _ _).symm
    have hcomb_le : hammingNorm (fun q ↦ α (q, P.eS e) + pe q) ≤ WR := by
      rw [hcomb_eq]
      calc hammingNorm (∑ e' : E, fun q ↦ P.Hinv e e' * (H *ᵥ fun v ↦ α (q, v)) e')
          ≤ ∑ e' : E, hammingNorm (fun q ↦ P.Hinv e e' * (H *ᵥ fun v ↦ α (q, v)) e') :=
            hammingNorm_sum_le Finset.univ _
        _ ≤ ∑ e' : E, hammingNorm (fun q ↦ (H *ᵥ fun v ↦ α (q, v)) e') :=
            Finset.sum_le_sum fun e' _ ↦ hammingNorm_smul_le _ _
    have htri : hammingNorm (fun q ↦ α (q, P.eS e)) ≤
        hammingNorm (fun q ↦ α (q, P.eS e) + pe q) + hammingNorm pe :=
      hammingNorm_le_add_right _ pe
    exact htri.trans (Nat.add_le_add hcomb_le hpe_le)
  -- Sum over pivot columns and combine with `hWL_ge`.
  have hα_split : hammingNorm α =
      (∑ e : E, hammingNorm (fun q ↦ α (q, P.eS e))) +
      (∑ u ∈ P.Sᶜ, hammingNorm (fun q ↦ α (q, u))) := by
    rw [hammingNorm_prod_right]
    have h1 : ∑ v : V, hammingNorm (fun q ↦ α (q, v)) =
        (∑ v ∈ P.S, hammingNorm (fun q ↦ α (q, v))) +
        (∑ u ∈ P.Sᶜ, hammingNorm (fun q ↦ α (q, u))) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    rw [h1]
    congr 1
    rw [← Finset.sum_coe_sort P.S (fun v ↦ hammingNorm (fun q ↦ α (q, v)))]
    exact (Fintype.sum_equiv P.eS
      (fun e ↦ hammingNorm (fun q ↦ α (q, P.eS e)))
      (fun v ↦ hammingNorm (fun q ↦ α (q, v.1))) (fun _ ↦ rfl)).symm
  have hsum_pivot : ∑ e : E, hammingNorm (fun q ↦ α (q, P.eS e)) ≤
      Fintype.card E * WR + Fintype.card E * ∑ u ∈ P.Sᶜ, hammingNorm (fun q ↦ α (q, u)) := by
    calc ∑ e : E, hammingNorm (fun q ↦ α (q, P.eS e))
        ≤ ∑ _e : E, (WR + ∑ u ∈ P.Sᶜ, hammingNorm (fun q ↦ α (q, u))) :=
          Finset.sum_le_sum fun e _ ↦ hpivot_le e
      _ = Fintype.card E * (WR + ∑ u ∈ P.Sᶜ, hammingNorm (fun q ↦ α (q, u))) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = Fintype.card E * WR + Fintype.card E * ∑ u ∈ P.Sᶜ, hammingNorm (fun q ↦ α (q, u)) :=
          Nat.mul_add _ _ _
  have hmain_real : m * (hammingNorm α : ℝ) ≤ (s + 1) * ((WL + WR : ℕ) : ℝ) := by
    have hα_real : (hammingNorm α : ℝ) ≤
        s * (WR : ℝ) + (s + 1) * ((∑ u ∈ P.Sᶜ, hammingNorm (fun q ↦ α (q, u)) : ℕ) : ℝ) := by
      have hnat : hammingNorm α ≤
          Fintype.card E * WR +
            (Fintype.card E + 1) * ∑ u ∈ P.Sᶜ, hammingNorm (fun q ↦ α (q, u)) := by
        rw [hα_split]
        linarith [hsum_pivot]
      dsimp only [s]
      exact_mod_cast hnat
    have hmWR : m * (s * (WR : ℝ)) ≤ (s + 1) * (WR : ℝ) := by
      have h1 : m * (s * (WR : ℝ)) ≤ 1 * (s * (WR : ℝ)) :=
        mul_le_mul_of_nonneg_right hm_le_one (by positivity)
      have h2 : s * (WR : ℝ) ≤ (s + 1) * (WR : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) WR]
      linarith
    have hmWL : (s + 1) * (m * ((∑ u ∈ P.Sᶜ, hammingNorm (fun q ↦ α (q, u)) : ℕ) : ℝ)) ≤
        (s + 1) * (WL : ℝ) :=
      mul_le_mul_of_nonneg_left hWL_ge hs1_pos.le
    rw [Nat.cast_add]
    calc m * (hammingNorm α : ℝ)
        ≤ m * (s * (WR : ℝ) +
            (s + 1) * ((∑ u ∈ P.Sᶜ, hammingNorm (fun q ↦ α (q, u)) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hα_real hm.le
      _ = m * (s * (WR : ℝ)) +
            (s + 1) * (m * ((∑ u ∈ P.Sᶜ, hammingNorm (fun q ↦ α (q, u)) : ℕ) : ℝ)) := by ring
      _ ≤ (s + 1) * (WR : ℝ) + (s + 1) * (WL : ℝ) := add_le_add hmWR hmWL
      _ = (s + 1) * ((WL : ℝ) + (WR : ℝ)) := by ring
  -- Conclude the classical LTC inequality for `dbHZ C H`.
  have hcard_Q' : (Fintype.card ((Q × V) ⊕ (C_X × E)) : ℝ) = n * t + nX * s := by
    simp only [Fintype.card_sum, Fintype.card_prod, Nat.cast_add, Nat.cast_mul, n, t, nX, s]
  have hcard_Z' : (Fintype.card ((C_Z × V) ⊕ (Q × E)) : ℝ) = nZ * t + n * s := by
    simp only [Fintype.card_sum, Fintype.card_prod, Nat.cast_add, Nat.cast_mul, nZ, t, n, s]
  rw [hsyn_eq, hsyn_split, hcard_Q', hcard_Z']
  have hdist_real :
      (hammingDistInf x ((dbHZ C H).checkedBy : Set _) : ℝ) ≤ (hammingNorm α : ℝ) := by
    exact_mod_cast hdist_le_α
  have hstep : m * (hammingDistInf x ((dbHZ C H).checkedBy : Set _) : ℝ) ≤
      (s + 1) * ((WL + WR : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left hdist_real hm.le).trans hmain_real
  have hlhs :
      (1 / (s + 1)) * m * ((n * t + nX * s) / (nZ * t + n * s)) *
        ((hammingDistInf x ((dbHZ C H).checkedBy : Set _) : ℝ) / (n * t + nX * s)) =
      (m * (hammingDistInf x ((dbHZ C H).checkedBy : Set _) : ℝ)) /
        ((s + 1) * (nZ * t + n * s)) := by
    field_simp [hQ'_pos.ne', hZ'_pos.ne', hs1_pos.ne']
  rw [hlhs, div_le_div_iff₀ (mul_pos hs1_pos hZ'_pos) hZ'_pos]
  nlinarith

end Lemma31

/-! ### 2. Lemma 3.2: Soundness of $\partial_1$ (`dbHX C H`) -/

section Lemma32

/-- **Lemma 3.2** (`\label{kerd1Soundness}`, `main.tex:479-636`): if `C` is a commuting CSS code
whose `X`-check matrix `C.hX` has classical soundness `ρX`, and `H : Matrix E V (ZMod 2)` has
independent checks, then the distance-balanced `X`-check matrix `dbHX C H` ($\partial_1$) has
classical soundness at least
`(1 / |V|) * min (|C_X| * ρX / |Q|) 1 * ((|Q| * |V| + |C_X| * |E|) / (|C_X| * |V|))`. -/
theorem kerd1Soundness {Q C_X C_Z E V : Type*}
    [Fintype Q] [Fintype C_X] [Finite C_Z] [Fintype E] [Fintype V]
    [DecidableEq C_X] [DecidableEq V]
    [Nonempty Q] [Nonempty C_X] [Nonempty V]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes)
    {H : Matrix E V (ZMod 2)} (hH : HasIndependentChecks H)
    {ρX : ℝ} (hX : IsClassicalLTC C.hX ρX) :
    IsClassicalLTC (dbHX C H)
      ((1 / (Fintype.card V : ℝ)) *
        min ((Fintype.card C_X : ℝ) * ρX / (Fintype.card Q : ℝ)) 1 *
        (((Fintype.card Q : ℝ) * (Fintype.card V : ℝ) +
            (Fintype.card C_X : ℝ) * (Fintype.card E : ℝ)) /
          ((Fintype.card C_X : ℝ) * (Fintype.card V : ℝ)))) := by
  classical
  let _ := Fintype.ofFinite C_Z
  set n : ℝ := (Fintype.card Q : ℝ)
  set nX : ℝ := (Fintype.card C_X : ℝ)
  set t : ℝ := (Fintype.card V : ℝ)
  set s : ℝ := (Fintype.card E : ℝ)
  set m : ℝ := min (nX * ρX / n) 1
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hnX_pos : 0 < nX := Nat.cast_pos.mpr Fintype.card_pos
  have ht_pos : 0 < t := Nat.cast_pos.mpr Fintype.card_pos
  have hs_nn : 0 ≤ s := Nat.cast_nonneg _
  have hQ'_pos : 0 < n * t + nX * s := by positivity
  have hX'_pos : 0 < nX * t := by positivity
  by_cases hm : m ≤ 0
  · apply isClassicalLTC_of_nonpos
    have h1 : (1 / t) * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hm
    exact mul_nonpos_of_nonpos_of_nonneg h1 (by positivity)
  push Not at hm
  have hm_le_one : m ≤ 1 := min_le_right _ _
  have hm_le_X : m ≤ nX * ρX / n := min_le_left _ _
  obtain ⟨P⟩ := exists_pivotData hH
  have hC' : (distanceBalanced C H).Commutes := distanceBalanced_commutes hC H
  rw [isClassicalLTC_iff]
  intro x
  -- Step 1 (`main.tex:532-537`): add a 1-boundary `(dbHZ C H)ᵀ *ᵥ Sum.elim 0 b` killing `α` on `S`.
  let α₀ : Q × V → ZMod 2 := x ∘ Sum.inl
  let β₀ : C_X × E → ZMod 2 := x ∘ Sum.inr
  let b : Q × E → ZMod 2 := fun p ↦ ((fun e' ↦ α₀ (p.1, P.eS e')) ᵥ* P.Hinv) p.2
  let bdy : (Q × V) ⊕ (C_X × E) → ZMod 2 := (dbHZ C H)ᵀ *ᵥ Sum.elim 0 b
  have hbdy_ker : bdy ∈ (dbHX C H).checkedBy := by
    rw [Matrix.mem_checkedBy_iff]
    have hmul : dbHX C H * (dbHZ C H)ᵀ = 0 := by
      simpa only [distanceBalanced_hX, distanceBalanced_hZ] using (CSSCode.commutes_iff _).mp hC'
    rw [show bdy = (dbHZ C H)ᵀ *ᵥ Sum.elim 0 b from rfl, Matrix.mulVec_mulVec, hmul,
      Matrix.zero_mulVec]
  let α₁ : Q × V → ZMod 2 := fun p ↦ α₀ p + (Hᵀ *ᵥ fun e ↦ b (p.1, e)) p.2
  let β : C_X × E → ZMod 2 := fun p ↦ β₀ p + (C.hX *ᵥ fun q ↦ b (q, p.2)) p.1
  have hx1_eq : x + bdy = Sum.elim α₁ β := by
    ext (⟨q, v⟩ | ⟨j, e⟩)
    · simp only [Pi.add_apply, Sum.elim_inl, α₁, α₀, bdy, dbHZ_transpose_mulVec_inl]
      have h0 : (C.hZᵀ *ᵥ (0 : C_Z → ZMod 2)) q = 0 := by simp
      change α₀ (q, v) + ((C.hZᵀ *ᵥ (0 : C_Z → ZMod 2)) q + (Hᵀ *ᵥ fun e ↦ b (q, e)) v) = _
      rw [h0, zero_add]
    · simp only [Pi.add_apply, Sum.elim_inr, β, β₀, bdy, dbHZ_transpose_mulVec_inr]
      rfl
  have hα₁_pivot : ∀ q : Q, ∀ v ∈ P.S, α₁ (q, v) = 0 := by
    intro q v hv
    obtain ⟨e₀, he₀⟩ := P.eS.surjective ⟨v, hv⟩
    have hv_eq : v = (P.eS e₀).1 := by rw [he₀]
    rw [hv_eq]
    have hkill : (Hᵀ *ᵥ fun e ↦ b (q, e)) (P.eS e₀) = α₀ (q, P.eS e₀) := by
      rw [Matrix.mulVec_transpose]
      have h1 : (fun e ↦ b (q, e)) = (fun e' ↦ α₀ (q, P.eS e')) ᵥ* P.Hinv := rfl
      rw [h1]
      have h2 : (((fun e' ↦ α₀ (q, P.eS e')) ᵥ* P.Hinv) ᵥ* H) (P.eS e₀) =
          (((fun e' ↦ α₀ (q, P.eS e')) ᵥ* P.Hinv) ᵥ* P.subH) e₀ := by
        simp [Matrix.vecMul, dotProduct]
      rw [h2, Matrix.vecMul_vecMul, P.Hinv_mul, Matrix.vecMul_one]
    simp only [α₁, hkill, zmod2_add_self]
  -- Step 2 (`main.tex:537`): reduce each non-pivot column `u ∉ P.S` by a closest `z_u ∈ ker H_X`.
  have hz_exists : ∀ u : V, ∃ z ∈ C.hX.checkedBy,
      hammingNorm ((fun q ↦ α₁ (q, u)) + z) =
        hammingDistInf (fun q ↦ α₁ (q, u)) (C.hX.checkedBy : Set (Q → ZMod 2)) :=
    fun u ↦ exists_mem_checkedBy_hammingNorm_add_eq C.hX (fun q ↦ α₁ (q, u))
  choose z hz_ker hz_dist using hz_exists
  let shiftα : Q × V → ZMod 2 := fun p ↦ if p.2 ∈ P.S then 0 else z p.2 p.1
  let shift : (Q × V) ⊕ (C_X × E) → ZMod 2 := Sum.elim shiftα 0
  have hshift_ker : shift ∈ (dbHX C H).checkedBy := by
    rw [Matrix.mem_checkedBy_iff]
    ext ⟨j, v⟩
    rw [dbHX_mulVec_apply]
    have h0 : (Hᵀ *ᵥ (0 : E → ZMod 2)) v = 0 := by simp
    change (C.hX *ᵥ fun q ↦ shiftα (q, v)) j + (Hᵀ *ᵥ (0 : E → ZMod 2)) v = 0
    rw [h0, add_zero]
    by_cases hv : v ∈ P.S
    · have hc0 : (fun q ↦ shiftα (q, v)) = 0 := by ext q; simp [shiftα, hv]
      rw [hc0, Matrix.mulVec_zero, Pi.zero_apply]
    · have hcz : (fun q ↦ shiftα (q, v)) = z v := by ext q; simp [shiftα, hv]
      rw [hcz, Matrix.mem_checkedBy_iff.mp (hz_ker v), Pi.zero_apply]
  let α : Q × V → ZMod 2 := fun p ↦ α₁ p + shiftα p
  let x₂ : (Q × V) ⊕ (C_X × E) → ZMod 2 := Sum.elim α β
  have hx2_eq : x₂ = x + (bdy + shift) := by
    rw [← add_assoc, hx1_eq]
    ext (⟨q, v⟩ | ⟨j, e⟩) <;> simp [x₂, α, shift]
  have hker_tot : bdy + shift ∈ (dbHX C H).checkedBy :=
    Submodule.add_mem _ hbdy_ker hshift_ker
  have hsyn_eq : dbHX C H *ᵥ x = dbHX C H *ᵥ x₂ := by
    rw [hx2_eq, Matrix.mulVec_add, Matrix.mem_checkedBy_iff.mp hker_tot, add_zero]
  have hα_pivot : ∀ q : Q, ∀ v ∈ P.S, α (q, v) = 0 := by
    intro q v hv
    simp [α, shiftα, hv, hα₁_pivot q v hv]
  have hα_nonpivot : ∀ u ∈ P.Sᶜ,
      hammingNorm (fun q ↦ α (q, u)) =
        hammingDistInf (fun q ↦ α (q, u)) (C.hX.checkedBy : Set (Q → ZMod 2)) := by
    intro u hu
    have hu_not : u ∉ P.S := Finset.mem_compl.mp hu
    have hcol : (fun q ↦ α (q, u)) = (fun q ↦ α₁ (q, u)) + z u := by
      ext q; simp [α, shiftα, hu_not]
    rw [hcol, hammingDistInf_checkedBy_add C.hX _ (hz_ker u)]
    exact hz_dist u
  have hdist_le_x2 :
      hammingDistInf x ((dbHX C H).checkedBy : Set ((Q × V) ⊕ (C_X × E) → ZMod 2)) ≤
        (∑ u ∈ P.Sᶜ, hammingNorm (fun q ↦ α (q, u))) + hammingNorm β := by
    have hα_wt : hammingNorm α = ∑ u ∈ P.Sᶜ, hammingNorm (fun q ↦ α (q, u)) := by
      rw [hammingNorm_prod_right]
      have hsplit : ∑ v : V, hammingNorm (fun q ↦ α (q, v)) =
          (∑ v ∈ P.S, hammingNorm (fun q ↦ α (q, v))) +
          (∑ u ∈ P.Sᶜ, hammingNorm (fun q ↦ α (q, u))) := by
        rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      have hS0 : ∑ v ∈ P.S, hammingNorm (fun q ↦ α (q, v)) = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by
          have h0 : (fun q ↦ α (q, v)) = 0 := by ext q; exact hα_pivot q v hv
          rw [h0, hammingNorm_zero]
      rw [hsplit, hS0, zero_add]
    calc hammingDistInf x ((dbHX C H).checkedBy : Set _)
        = hammingDistInf x₂ ((dbHX C H).checkedBy : Set _) := by
            rw [hx2_eq, hammingDistInf_checkedBy_add (dbHX C H) x hker_tot]
      _ ≤ hammingNorm x₂ := hammingDistInf_checkedBy_le_hammingNorm (dbHX C H) x₂
      _ = hammingNorm α + hammingNorm β := hammingNorm_sum_elim α β
      _ = (∑ u ∈ P.Sᶜ, hammingNorm (fun q ↦ α (q, u))) + hammingNorm β := by rw [hα_wt]
  -- Step 3 (`main.tex:550-569`): decompose `|dbHX C H *ᵥ x₂| = WS + WSc`.
  let y' : V → C_X → ZMod 2 := fun v j ↦ (Hᵀ *ᵥ fun e ↦ β (j, e)) v
  let WS : ℕ := ∑ e : E, hammingNorm (y' (P.eS e))
  let WSc : ℕ := ∑ u ∈ P.Sᶜ, hammingNorm ((C.hX *ᵥ fun q ↦ α (q, u)) + y' u)
  have hsyn_split : hammingNorm (dbHX C H *ᵥ x₂) = WS + WSc := by
    rw [hammingNorm_prod_right]
    have hsplit : ∑ v : V, hammingNorm (fun j ↦ (dbHX C H *ᵥ x₂) (j, v)) =
        (∑ v ∈ P.S, hammingNorm (fun j ↦ (dbHX C H *ᵥ x₂) (j, v))) +
        (∑ u ∈ P.Sᶜ, hammingNorm (fun j ↦ (dbHX C H *ᵥ x₂) (j, u))) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    rw [hsplit]
    congr 1
    · rw [← Finset.sum_coe_sort P.S (fun v ↦ hammingNorm (fun j ↦ (dbHX C H *ᵥ x₂) (j, v)))]
      refine (Fintype.sum_equiv P.eS (fun e ↦ hammingNorm (y' (P.eS e)))
        (fun v ↦ hammingNorm (fun j ↦ (dbHX C H *ᵥ x₂) (j, v.1))) fun e ↦ ?_).symm
      congr 1; ext j
      rw [show x₂ = Sum.elim α β from rfl, dbHX_mulVec_apply]
      have h0 : (fun q ↦ α (q, P.eS e)) = 0 := by ext q; exact hα_pivot q _ (P.eS e).2
      rw [h0, Matrix.mulVec_zero, Pi.zero_apply, zero_add]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      congr 1; ext j
      rw [show x₂ = Sum.elim α β from rfl, dbHX_mulVec_apply]
      rfl
  -- Bound 1 (`main.tex:593-599`): `|β| ≤ s * WS`.
  have hβ_le : hammingNorm β ≤ Fintype.card E * WS := by
    have he_le : ∀ e : E, hammingNorm (fun j ↦ β (j, e)) ≤ WS := by
      intro e
      have hrec : (fun j ↦ β (j, e)) = ∑ e' : E, fun j ↦ P.Hinv e' e * y' (P.eS e') j := by
        ext j
        have h1 := congrFun (P.vecMul_Hinv_recover (fun e₁ ↦ β (j, e₁))) e
        simp only [Finset.sum_apply, Matrix.vecMul, dotProduct, y', Matrix.mulVec_transpose] at h1 ⊢
        rw [← h1]
        refine Finset.sum_congr rfl fun e' _ ↦ mul_comm _ _
      rw [hrec]
      calc hammingNorm (∑ e' : E, fun j ↦ P.Hinv e' e * y' (P.eS e') j)
          ≤ ∑ e' : E, hammingNorm (fun j ↦ P.Hinv e' e * y' (P.eS e') j) :=
            hammingNorm_sum_le Finset.univ _
        _ ≤ ∑ e' : E, hammingNorm (y' (P.eS e')) :=
            Finset.sum_le_sum fun e' _ ↦ hammingNorm_smul_le _ _
    rw [hammingNorm_prod_right]
    calc ∑ e : E, hammingNorm (fun j ↦ β (j, e))
        ≤ ∑ _e : E, WS := Finset.sum_le_sum fun e _ ↦ he_le e
      _ = Fintype.card E * WS := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  -- Bound 2 (`main.tex:603-612`): `∑ u ∈ P.Sᶜ, |H_X α_{:, u}| ≤ WSc + (t - s) * WS`.
  have hHX_le :
      ∑ u ∈ P.Sᶜ, hammingNorm (C.hX *ᵥ fun q ↦ α (q, u)) ≤
        WSc + (Fintype.card V - Fintype.card E) * WS := by
    have hy''_le : ∀ u ∈ P.Sᶜ, hammingNorm (y' u) ≤ WS := by
      intro u _
      have hexp : y' u = ∑ e : E, fun j ↦ P.pivotRowVec e u * y' (P.eS e) j := by
        ext j
        have h1 := congrFun (P.vecMul_eq_sum_pivotRowVec (fun e₁ ↦ β (j, e₁))) u
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, y',
          Matrix.mulVec_transpose] at h1 ⊢
        rw [h1]
        refine Finset.sum_congr rfl fun e _ ↦ mul_comm _ _
      rw [hexp]
      calc hammingNorm (∑ e : E, fun j ↦ P.pivotRowVec e u * y' (P.eS e) j)
          ≤ ∑ e : E, hammingNorm (fun j ↦ P.pivotRowVec e u * y' (P.eS e) j) :=
            hammingNorm_sum_le Finset.univ _
        _ ≤ ∑ e : E, hammingNorm (y' (P.eS e)) :=
            Finset.sum_le_sum fun e _ ↦ hammingNorm_smul_le _ _
    have htri : ∀ u ∈ P.Sᶜ,
        hammingNorm (C.hX *ᵥ fun q ↦ α (q, u)) ≤
          hammingNorm ((C.hX *ᵥ fun q ↦ α (q, u)) + y' u) + WS := fun u hu ↦
      (hammingNorm_le_add_right _ (y' u)).trans (Nat.add_le_add_left (hy''_le u hu) _)
    calc ∑ u ∈ P.Sᶜ, hammingNorm (C.hX *ᵥ fun q ↦ α (q, u))
        ≤ ∑ u ∈ P.Sᶜ, (hammingNorm ((C.hX *ᵥ fun q ↦ α (q, u)) + y' u) + WS) :=
          Finset.sum_le_sum fun u hu ↦ htri u hu
      _ = WSc + P.Sᶜ.card * WS := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ = WSc + (Fintype.card V - Fintype.card E) * WS := by rw [P.card_compl_S]
  -- Combine Bounds 1 and 2: `|β| + ∑ u ∈ P.Sᶜ, |H_X α_{:, u}| ≤ t * (WS + WSc)`.
  have htot_nat :
      hammingNorm β + ∑ u ∈ P.Sᶜ, hammingNorm (C.hX *ᵥ fun q ↦ α (q, u)) ≤
        Fintype.card V * (WS + WSc) := by
    have hs_le_t : Fintype.card E ≤ Fintype.card V := hH.card_le
    have ht_ge1 : 1 ≤ Fintype.card V := Fintype.card_pos
    have hsum_card : Fintype.card E * WS + (Fintype.card V - Fintype.card E) * WS =
        Fintype.card V * WS := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hs_le_t]
    have hWSc_le : WSc ≤ Fintype.card V * WSc := Nat.le_mul_of_pos_left WSc ht_ge1
    calc hammingNorm β + ∑ u ∈ P.Sᶜ, hammingNorm (C.hX *ᵥ fun q ↦ α (q, u))
        ≤ Fintype.card E * WS + (WSc + (Fintype.card V - Fintype.card E) * WS) :=
          Nat.add_le_add hβ_le hHX_le
      _ = (Fintype.card E * WS + (Fintype.card V - Fintype.card E) * WS) + WSc := by ring
      _ = Fintype.card V * WS + WSc := by rw [hsum_card]
      _ ≤ Fintype.card V * WS + Fintype.card V * WSc := Nat.add_le_add_left hWSc_le _
      _ = Fintype.card V * (WS + WSc) := (Nat.mul_add _ _ _).symm
  -- Apply soundness of `C.hX` on each non-pivot column `u ∈ P.Sᶜ`.
  have hmain_real :
      m * (((∑ u ∈ P.Sᶜ, hammingNorm (fun q ↦ α (q, u))) + hammingNorm β : ℕ) : ℝ) ≤
        t * ((WS + WSc : ℕ) : ℝ) := by
    have hX_col : ∀ u ∈ P.Sᶜ,
        m * (hammingNorm (fun q ↦ α (q, u)) : ℝ) ≤
          (hammingNorm (C.hX *ᵥ fun q ↦ α (q, u)) : ℝ) := by
      intro u hu
      have hltc := hX.mul_le_hammingNorm (fun q ↦ α (q, u))
      rw [← hα_nonpivot u hu] at hltc
      calc m * (hammingNorm (fun q ↦ α (q, u)) : ℝ)
          ≤ (nX * ρX / n) * (hammingNorm (fun q ↦ α (q, u)) : ℝ) :=
            mul_le_mul_of_nonneg_right hm_le_X (Nat.cast_nonneg _)
        _ ≤ (hammingNorm (C.hX *ᵥ fun q ↦ α (q, u)) : ℝ) := hltc
    have hsum_X : m * ((∑ u ∈ P.Sᶜ, hammingNorm (fun q ↦ α (q, u)) : ℕ) : ℝ) ≤
        ((∑ u ∈ P.Sᶜ, hammingNorm (C.hX *ᵥ fun q ↦ α (q, u)) : ℕ) : ℝ) := by
      rw [Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun u hu ↦ hX_col u hu
    have hβ_m : m * (hammingNorm β : ℝ) ≤ (hammingNorm β : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right hm_le_one (Nat.cast_nonneg (α := ℝ) (hammingNorm β))
    have htot_real :
        (hammingNorm β : ℝ) + ((∑ u ∈ P.Sᶜ, hammingNorm (C.hX *ᵥ fun q ↦ α (q, u)) : ℕ) : ℝ) ≤
          t * ((WS + WSc : ℕ) : ℝ) := by
      dsimp only [t]
      exact_mod_cast htot_nat
    rw [Nat.cast_add, mul_add]
    linarith
  -- Conclude the classical LTC inequality for `dbHX C H`.
  have hcard_Q' : (Fintype.card ((Q × V) ⊕ (C_X × E)) : ℝ) = n * t + nX * s := by
    simp only [Fintype.card_sum, Fintype.card_prod, Nat.cast_add, Nat.cast_mul, n, t, nX, s]
  have hcard_X' : (Fintype.card (C_X × V) : ℝ) = nX * t := by
    simp only [Fintype.card_prod, Nat.cast_mul, nX, t]
  rw [hsyn_eq, hsyn_split, hcard_Q', hcard_X']
  have hdist_real :
      (hammingDistInf x ((dbHX C H).checkedBy : Set _) : ℝ) ≤
        (((∑ u ∈ P.Sᶜ, hammingNorm (fun q ↦ α (q, u))) + hammingNorm β : ℕ) : ℝ) := by
    exact_mod_cast hdist_le_x2
  have hstep : m * (hammingDistInf x ((dbHX C H).checkedBy : Set _) : ℝ) ≤
      t * ((WS + WSc : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left hdist_real hm.le).trans hmain_real
  have hlhs :
      (1 / t) * m * ((n * t + nX * s) / (nX * t)) *
        ((hammingDistInf x ((dbHX C H).checkedBy : Set _) : ℝ) / (n * t + nX * s)) =
      (m * (hammingDistInf x ((dbHX C H).checkedBy : Set _) : ℝ)) / (t * (nX * t)) := by
    field_simp [hQ'_pos.ne', hX'_pos.ne', ht_pos.ne']
  rw [hlhs, div_le_div_iff₀ (mul_pos ht_pos hX'_pos) hX'_pos]
  nlinarith

end Lemma32

/-! ### 3. Combined Quantum Soundness of `distanceBalanced C H` -/

section CombinedQuantumSoundness

/-- Explicit quantum LTC soundness bound for `distanceBalanced C H`: combining Lemma 2.1 (forward),
Lemma 3.1 (`kerd2tSoundness`), Lemma 3.2 (`kerd1Soundness`), and the sharp repaired converse of
Lemma 2.1 (`componentSoundness_converse_repaired`), under the paper's cap
`0 ≤ ρ ≤ min (2 |Q| / |C_X|) (2 |Q| / |C_Z|)`. -/
theorem distanceBalanced_isQuantumLTC {Q C_X C_Z E V : Type*}
    [Fintype Q] [Fintype C_X] [Fintype C_Z] [Fintype E] [Fintype V]
    [DecidableEq Q] [DecidableEq C_X] [DecidableEq E] [DecidableEq V]
    [Nonempty Q] [Nonempty C_X] [Nonempty C_Z] [Nonempty V]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes)
    {H : Matrix E V (ZMod 2)} (hH : HasIndependentChecks H)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ_cap : ρ ≤ min (2 * (Fintype.card Q : ℝ) / (Fintype.card C_X : ℝ))
                      (2 * (Fintype.card Q : ℝ) / (Fintype.card C_Z : ℝ)))
    (hQ : IsQuantumLTC C ρ) :
    IsQuantumLTC (distanceBalanced C H)
      ((min (Fintype.card C_X : ℝ) (Fintype.card C_Z : ℝ) / (4 * (Fintype.card Q : ℝ))) *
        (((Fintype.card Q : ℝ) * (Fintype.card V : ℝ) +
            (Fintype.card C_X : ℝ) * (Fintype.card E : ℝ)) /
          (((Fintype.card C_X : ℝ) + (Fintype.card C_Z : ℝ)) * (Fintype.card V : ℝ) +
            (Fintype.card Q : ℝ) * (Fintype.card E : ℝ))) *
        (ρ / (Fintype.card V : ℝ))) := by
  set n : ℝ := (Fintype.card Q : ℝ)
  set nX : ℝ := (Fintype.card C_X : ℝ)
  set nZ : ℝ := (Fintype.card C_Z : ℝ)
  set t : ℝ := (Fintype.card V : ℝ)
  set s : ℝ := (Fintype.card E : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hnX_pos : 0 < nX := Nat.cast_pos.mpr Fintype.card_pos
  have hnZ_pos : 0 < nZ := Nat.cast_pos.mpr Fintype.card_pos
  have ht_pos : 0 < t := Nat.cast_pos.mpr Fintype.card_pos
  have hs_nn : 0 ≤ s := Nat.cast_nonneg _
  have hs_le_t : s ≤ t := by dsimp only [s, t]; exact_mod_cast hH.card_le
  have ht_ge1 : (1 : ℝ) ≤ t := by
    dsimp only [t]
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card V))
  have hs1_le_2t : s + 1 ≤ 2 * t := by linarith
  have hC' : (distanceBalanced C H).Commutes := distanceBalanced_commutes hC H
  obtain ⟨hX, hZ⟩ := componentSoundness_forward hC hQ
  have hρX_le1 : nX * (ρ / 2) / n ≤ 1 := by
    have h1 : ρ ≤ 2 * n / nX := hρ_cap.trans (min_le_left _ _)
    rw [div_le_one hn_pos]
    have h2 : nX * ρ ≤ 2 * n := by
      have := mul_le_mul_of_nonneg_left h1 hnX_pos.le
      rwa [mul_div_cancel₀ _ hnX_pos.ne'] at this
    linarith
  have hρZ_le1 : nZ * (ρ / 2) / n ≤ 1 := by
    have h1 : ρ ≤ 2 * n / nZ := hρ_cap.trans (min_le_right _ _)
    rw [div_le_one hn_pos]
    have h2 : nZ * ρ ≤ 2 * n := by
      have := mul_le_mul_of_nonneg_left h1 hnZ_pos.le
      rwa [mul_div_cancel₀ _ hnZ_pos.ne'] at this
    linarith
  have hdbX := kerd1Soundness hC hH hX
  have hdbZ := kerd2tSoundness hC hH hZ
  rw [min_eq_left hρX_le1, ← distanceBalanced_hX] at hdbX
  rw [min_eq_left hρZ_le1, ← distanceBalanced_hZ] at hdbZ
  have hcomb := componentSoundness_converse_repaired hC' hdbX hdbZ
  have hcard_X' : (Fintype.card (C_X × V) : ℝ) = nX * t := by
    simp only [Fintype.card_prod, Nat.cast_mul, nX, t]
  have hcard_Z' : (Fintype.card ((C_Z × V) ⊕ (Q × E)) : ℝ) = nZ * t + n * s := by
    simp only [Fintype.card_sum, Fintype.card_prod, Nat.cast_add, Nat.cast_mul, nZ, t, n, s]
  have hcard_sum : ((Fintype.card (C_X × V) + Fintype.card ((C_Z × V) ⊕ (Q × E)) : ℕ) : ℝ) =
      (nX + nZ) * t + n * s := by
    rw [Nat.cast_add, hcard_X', hcard_Z']; ring
  have hX'_pos : 0 < nX * t := by positivity
  have hZ'_pos : 0 < nZ * t + n * s := by positivity
  have hM'_pos : 0 < (nX + nZ) * t + n * s := by positivity
  have hs1_pos : 0 < s + 1 := by linarith
  have hQ'_nn : 0 ≤ n * t + nX * s := by positivity
  have hleft_ge :
      (min nX nZ / (4 * n)) * (n * t + nX * s) * (ρ / t) ≤
        (Fintype.card (C_X × V) : ℝ) *
          ((1 / t) * (nX * (ρ / 2) / n) * ((n * t + nX * s) / (nX * t))) := by
    rw [hcard_X']
    have hsimp : (nX * t) * ((1 / t) * (nX * (ρ / 2) / n) * ((n * t + nX * s) / (nX * t))) =
        (nX / (2 * n)) * (n * t + nX * s) * (ρ / t) := by
      field_simp [hn_pos.ne', hnX_pos.ne', ht_pos.ne']
    rw [hsimp]
    have hcoeff : min nX nZ / (4 * n) ≤ nX / (2 * n) := by
      have hmin : min nX nZ ≤ nX := min_le_left _ _
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoeff hQ'_nn) (div_nonneg hρ0 ht_pos.le)
  have hright_ge :
      (min nX nZ / (4 * n)) * (n * t + nX * s) * (ρ / t) ≤
        (Fintype.card ((C_Z × V) ⊕ (Q × E)) : ℝ) *
          ((1 / (s + 1)) * (nZ * (ρ / 2) / n) * ((n * t + nX * s) / (nZ * t + n * s))) := by
    rw [hcard_Z']
    have hsimp :
        (nZ * t + n * s) *
            ((1 / (s + 1)) * (nZ * (ρ / 2) / n) * ((n * t + nX * s) / (nZ * t + n * s))) =
          (nZ / (2 * n)) * (n * t + nX * s) * (ρ / (s + 1)) := by
      field_simp [hn_pos.ne', hZ'_pos.ne', hs1_pos.ne']
    rw [hsimp]
    have h1 : (min nX nZ / (4 * n)) * (ρ / t) ≤ (nZ / (2 * n)) * (ρ / (s + 1)) := by
      have hinv : 1 / (2 * t) ≤ 1 / (s + 1) :=
        one_div_le_one_div_of_le hs1_pos hs1_le_2t
      have hmin : min nX nZ ≤ nZ := min_le_right _ _
      calc (min nX nZ / (4 * n)) * (ρ / t)
          = (min nX nZ / (2 * n)) * ρ * (1 / (2 * t)) := by ring
        _ ≤ (nZ / (2 * n)) * ρ * (1 / (s + 1)) := by
            have hA : min nX nZ / (2 * n) * ρ ≤ nZ / (2 * n) * ρ := by
              gcongr
            exact mul_le_mul hA hinv (by positivity) (by positivity)
        _ = (nZ / (2 * n)) * (ρ / (s + 1)) := by ring
    calc (min nX nZ / (4 * n)) * (n * t + nX * s) * (ρ / t)
        = (n * t + nX * s) * ((min nX nZ / (4 * n)) * (ρ / t)) := by ring
      _ ≤ (n * t + nX * s) * ((nZ / (2 * n)) * (ρ / (s + 1))) :=
          mul_le_mul_of_nonneg_left h1 hQ'_nn
      _ = (nZ / (2 * n)) * (n * t + nX * s) * (ρ / (s + 1)) := by ring
  have hle_min :
      (min nX nZ / (4 * n)) * ((n * t + nX * s) / ((nX + nZ) * t + n * s)) * (ρ / t) ≤
        min ((Fintype.card (C_X × V) : ℝ) *
              ((1 / t) * (nX * (ρ / 2) / n) * ((n * t + nX * s) / (nX * t))))
            ((Fintype.card ((C_Z × V) ⊕ (Q × E)) : ℝ) *
              ((1 / (s + 1)) * (nZ * (ρ / 2) / n) * ((n * t + nX * s) / (nZ * t + n * s)))) /
          ((Fintype.card (C_X × V) + Fintype.card ((C_Z × V) ⊕ (Q × E)) : ℕ) : ℝ) := by
    rw [hcard_sum]
    have hrew :
        (min nX nZ / (4 * n)) * ((n * t + nX * s) / ((nX + nZ) * t + n * s)) * (ρ / t) =
        ((min nX nZ / (4 * n)) * (n * t + nX * s) * (ρ / t)) / ((nX + nZ) * t + n * s) := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (le_min hleft_ge hright_ge) hM'_pos.le
  exact hcomb.anti hC' hle_min

/-- The explicit soundness bound from `distanceBalanced_isQuantumLTC` automatically satisfies the
upper-bound cap `ρ' ≤ min (2 |Q'| / |C_X'|) (2 |Q'| / |C_Z'|)` required to iterate distance
balancing in Corollary 1.1. -/
theorem distanceBalanced_soundness_le_cap {n nX nZ t s ρ : ℝ}
    (hn : 0 < n) (hnX : 0 < nX) (hnZ : 0 < nZ) (ht1 : 1 ≤ t) (hs : 0 ≤ s)
    (hρ0 : 0 ≤ ρ) (hρ_cap : ρ ≤ min (2 * n / nX) (2 * n / nZ)) :
    (min nX nZ / (4 * n)) * ((n * t + nX * s) / ((nX + nZ) * t + n * s)) * (ρ / t) ≤
      min (2 * (n * t + nX * s) / (nX * t)) (2 * (n * t + nX * s) / (nZ * t + n * s)) := by
  have ht_pos : 0 < t := by linarith
  have hQ'_pos : 0 < n * t + nX * s := by positivity
  have hX'_pos : 0 < nX * t := by positivity
  have hZ'_pos : 0 < nZ * t + n * s := by positivity
  have hM'_pos : 0 < (nX + nZ) * t + n * s := by positivity
  have hmin_rho : (min nX nZ / (4 * n)) * (ρ / t) ≤ 1 / 2 := by
    have hρX : ρ ≤ 2 * n / nX := hρ_cap.trans (min_le_left _ _)
    have h1 : min nX nZ * ρ ≤ 2 * n := by
      calc min nX nZ * ρ ≤ nX * ρ := mul_le_mul_of_nonneg_right (min_le_left _ _) hρ0
        _ ≤ nX * (2 * n / nX) := mul_le_mul_of_nonneg_left hρX hnX.le
        _ = 2 * n := mul_div_cancel₀ _ hnX.ne'
    have h2 : min nX nZ / (4 * n) * ρ ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc (min nX nZ / (4 * n)) * (ρ / t)
        = (min nX nZ / (4 * n) * ρ) / t := by ring
      _ ≤ (1 / 2) / t := div_le_div_of_nonneg_right h2 ht_pos.le
      _ ≤ (1 / 2) / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one ht1
      _ = 1 / 2 := div_one _
  have hbound :
      (min nX nZ / (4 * n)) * ((n * t + nX * s) / ((nX + nZ) * t + n * s)) * (ρ / t) ≤
        2 * (n * t + nX * s) / ((nX + nZ) * t + n * s) := by
    calc (min nX nZ / (4 * n)) * ((n * t + nX * s) / ((nX + nZ) * t + n * s)) * (ρ / t)
        = ((min nX nZ / (4 * n)) * (ρ / t)) * ((n * t + nX * s) / ((nX + nZ) * t + n * s)) := by
          ring
      _ ≤ (1 / 2) * ((n * t + nX * s) / ((nX + nZ) * t + n * s)) :=
          mul_le_mul_of_nonneg_right hmin_rho (by positivity)
      _ ≤ 2 * ((n * t + nX * s) / ((nX + nZ) * t + n * s)) := by
          have : 0 ≤ (n * t + nX * s) / ((nX + nZ) * t + n * s) := by positivity
          linarith
      _ = 2 * (n * t + nX * s) / ((nX + nZ) * t + n * s) := by ring
  refine le_min ?_ ?_
  · refine hbound.trans ?_
    exact div_le_div_of_nonneg_left (by positivity) hX'_pos (by nlinarith)
  · refine hbound.trans ?_
    exact div_le_div_of_nonneg_left (by positivity) hZ'_pos (by nlinarith)

end CombinedQuantumSoundness

end Papers.arxiv_2305_00689

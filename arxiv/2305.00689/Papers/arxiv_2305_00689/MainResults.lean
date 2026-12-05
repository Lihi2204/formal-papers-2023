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

public import Papers.arxiv_2305_00689.Soundness
public import Papers.arxiv_2305_00689.Witness

import CslibFrontier.Foundations.Combinatorics.Expander.BipartiteTanner
import CslibFrontier.Foundations.Combinatorics.Expander.Existence
import CslibFrontier.Foundations.Combinatorics.Expander.Power
import CslibFrontier.Foundations.Data.Code.Varshamov
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.EuclideanDual

/-!
# Good Classical LDPC Codes, Theorem 1.1, and Corollary 1.1

This file completes the main results of arXiv:2305.00689 (*General Distance Balancing for Quantum
Locally Testable Codes* by Adam Wills, Ting-Chun Lin, and Min-Hsiu Hsieh):

* **Good classical LDPC family with independent checks** (`exists_good_ldpc_independent_checks`):
  constructed unconditionally under standard Lean axioms from the explicit constant-degree
  expanders, graph powers, bipartite Tanner codes, and Varshamov local codes in `CslibFrontier`,
  followed by row-basis extraction to enforce `HasIndependentChecks`.
* **Theorem 1.1** (`genDBthm`, `main.tex:67-70`): general distance balancing
  mapping an `[[n, K, d_X, d_Z]]` quantum LTC with linear check scaling, locality `w`, and
  soundness `0 ≤ ρ ≤ min (2 n / n_Z) (2 n / n_X)` to an `[[\Theta(t n), \Theta(t K), \Theta(t d_X),
  d_Z]]` quantum LTC with locality `\Theta(w)` (in fact `w ≤ w' ≤ w + w₀`) and soundness
  `\Omega(ρ / t)` for every `t ≥ 1`.
* **Corollary 1.1** (`cor_iterated_distance_balancing`, `main.tex:128-130`):
  iterating distance balancing twice via `coComplex` maps an `[[n, K, D]]` quantum LTC to an
  `[[\Theta(n t^2), \Theta(K t^2), \Theta(D t)]]` quantum LTC with locality `\Theta(w)` and
  soundness `\Omega(ρ / t^2)` for every `t ≥ 1`.
* **Joint non-vacuity witness** (`nonvacuity_genDBthm_and_cor`): instantiates all hypotheses of
  Theorem 1.1 and Corollary 1.1 on the concrete `[[4, 2, 2]]` CSS code `fourTwoTwoCSS`.

## Main results

* `Papers.arxiv_2305_00689.exists_good_ldpc_independent_checks`
* `Papers.arxiv_2305_00689.genDBthm`
* `Papers.arxiv_2305_00689.cor_iterated_distance_balancing`
* `Papers.arxiv_2305_00689.nonvacuity_genDBthm_and_cor`
-/

public section

noncomputable section

open Finset Matrix QuantumCoding TauCeti
open scoped BigOperators

namespace Papers.arxiv_2305_00689

/-! ### 1. Good Classical LDPC Codes with Independent Checks -/

section GoodLDPC

/-- Helper: Hamming weight is invariant under precomposition by an equivalence. -/
private lemma hammingNorm_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ZMod 2) :
    hammingNorm (f ∘ e) = hammingNorm f := by
  classical
  simp only [hammingNorm, Finset.card_filter]
  exact Fintype.sum_equiv e (fun a ↦ if f (e a) ≠ 0 then 1 else 0)
    (fun b ↦ if f b ≠ 0 then 1 else 0) fun _ ↦ rfl

/-- Helper: precomposing by an injection cannot increase Hamming weight. -/
private lemma hammingNorm_comp_inj {α β : Type*} [Fintype α] [Fintype β]
    {g : α → β} (hg : Function.Injective g) (f : β → ZMod 2) :
    hammingNorm (f ∘ g) ≤ hammingNorm f := by
  classical
  rw [hammingNorm, hammingNorm]
  refine Finset.card_le_card_of_injOn g ?_ ?_
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply] at ha ⊢
    exact ha
  · intro a₁ _ a₂ _ h; exact hg h

/-- Column weight of `Cslib.BipartiteTanner.checkMatrix B HL HR` is at most `|ιL| + |ιR|`. -/
private lemma hammingNorm_bipartiteTanner_col_le {L R D ιL ιR : Type*}
    [Fintype L] [Fintype R] [Fintype ιL] [Fintype ιR]
    [DecidableEq L] [DecidableEq R]
    (B : Cslib.BipartiteRotationMap L R D)
    (HL : Matrix ιL D (ZMod 2)) (HR : Matrix ιR D (ZMod 2)) (p : L × D) :
    hammingNorm ((Cslib.BipartiteTanner.checkMatrix B HL HR).col p) ≤
      Fintype.card ιL + Fintype.card ιR := by
  classical
  rw [hammingNorm_sum_type]
  apply Nat.add_le_add
  · rw [hammingNorm_prod_left]
    rw [Finset.sum_eq_single p.1]
    · exact hammingNorm_le_card_fintype
    · intro u _ hu
      have h0 : (fun i : ιL ↦
          ((Cslib.BipartiteTanner.checkMatrix B HL HR).col p ∘ Sum.inl) (u, i)) = 0 := by
        ext i; simp [Cslib.BipartiteTanner.checkMatrix, Ne.symm hu]
      rw [h0, hammingNorm_zero]
    · intro h; exact absurd (Finset.mem_univ p.1) h
  · rw [hammingNorm_prod_left]
    rw [Finset.sum_eq_single (B.toRight p).1]
    · exact hammingNorm_le_card_fintype
    · intro v _ hv
      have h0 : (fun i : ιR ↦
          ((Cslib.BipartiteTanner.checkMatrix B HL HR).col p ∘ Sum.inr) (v, i)) = 0 := by
        ext i; simp [Cslib.BipartiteTanner.checkMatrix, Ne.symm hv]
      rw [h0, hammingNorm_zero]
    · intro h; exact absurd (Finset.mem_univ (B.toRight p).1) h

/-- Extracting a row basis from any binary matrix `H` produces a full-row-rank matrix `H'` with
the exact same kernel (`checkedBy`) and locality bounded by `classicalLocality H`. -/
private lemma exists_independent_submatrix {E V : Type*} [Fintype E] [Fintype V]
    (H : Matrix E V (ZMod 2)) :
    ∃ (s : ℕ) (H' : Matrix (Fin s) V (ZMod 2)),
      HasIndependentChecks H' ∧
      H'.checkedBy = H.checkedBy ∧
      classicalLocality H' ≤ classicalLocality H := by
  classical
  obtain ⟨κ, a, ha_inj, hspan, hli⟩ := exists_linearIndependent' (K := ZMod 2) H.row
  have _ : Finite κ := Finite.of_injective a ha_inj
  let _ : Fintype κ := Fintype.ofFinite κ
  let s : ℕ := Fintype.card κ
  let eκ : Fin s ≃ κ := (Fintype.equivFin κ).symm
  let H' : Matrix (Fin s) V (ZMod 2) := H.submatrix (a ∘ eκ) id
  have hrow' : H'.row = (H.row ∘ a) ∘ eκ := by ext i v; rfl
  have hind : HasIndependentChecks H' := by
    rw [hasIndependentChecks_iff_injective_vecMul]
    have hli' : LinearIndependent (ZMod 2) H'.row := by
      rw [hrow']; exact hli.comp eκ eκ.injective
    intro c₁ c₂ hEq
    have hEq' : c₁ ᵥ* H' = c₂ ᵥ* H' := hEq
    have hdiff : (c₁ - c₂) ᵥ* H' = 0 := by rw [Matrix.sub_vecMul, hEq', sub_self]
    have hsum : ∑ i : Fin s, (c₁ - c₂) i • H'.row i = 0 := by
      ext v; simpa [Matrix.vecMul, dotProduct, Matrix.row_apply] using congrFun hdiff v
    ext i
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli' (c₁ - c₂) hsum i)
  have hker : H'.checkedBy = H.checkedBy := by
    ext x
    rw [Matrix.mem_checkedBy_iff, Matrix.mem_checkedBy_iff]
    have hgen_eq : Submodule.span (ZMod 2) (Set.range H'.row) =
        Submodule.span (ZMod 2) (Set.range H.row) := by
      rw [hrow', Set.range_comp, eκ.range_eq_univ, Set.image_univ, hspan]
    have h1 : H' *ᵥ x = 0 ↔
        x ∈ Submodule.euclideanDual (Submodule.span (ZMod 2) (Set.range H'.row)) := by
      rw [Submodule.mem_euclideanDual_span]
      constructor
      · intro h y hy
        obtain ⟨i, rfl⟩ := hy
        have hi := congrFun h i
        simpa [Matrix.mulVec, dotProduct, Matrix.row_apply] using hi
      · intro h
        ext i
        have hi := h ⟨i, rfl⟩
        simpa [Matrix.mulVec, dotProduct, Matrix.row_apply] using hi
    have h2 : H *ᵥ x = 0 ↔
        x ∈ Submodule.euclideanDual (Submodule.span (ZMod 2) (Set.range H.row)) := by
      rw [Submodule.mem_euclideanDual_span]
      constructor
      · intro h y hy
        obtain ⟨i, rfl⟩ := hy
        have hi := congrFun h i
        simpa [Matrix.mulVec, dotProduct, Matrix.row_apply] using hi
      · intro h
        ext i
        have hi := h ⟨i, rfl⟩
        simpa [Matrix.mulVec, dotProduct, Matrix.row_apply] using hi
    rw [h1, h2, hgen_eq]
  have hloc : classicalLocality H' ≤ classicalLocality H := by
    rw [classicalLocality_le_iff]
    refine ⟨fun i ↦ ?_, fun v ↦ ?_⟩
    · have hri : H'.row i = H.row (a (eκ i)) := rfl
      rw [hri]
      exact hammingNorm_row_le_classicalLocality H (a (eκ i))
    · have hcv : H'.col v = H.col v ∘ (a ∘ eκ) := rfl
      rw [hcv]
      exact (hammingNorm_comp_inj (ha_inj.comp eκ.injective) (H.col v)).trans
        (hammingNorm_col_le_classicalLocality H v)
  exact ⟨s, H', hind, hker, hloc⟩

/-- **Existence of a family of good classical LDPC codes with independent checks**:
there exist fixed constants `d₀ ≥ 1`, `R₀ > 0`, `δ₀ > 0`, and `w₀` such that for every `t ≥ 1`,
there is a parity-check matrix `H : Matrix (Fin s) (Fin (t * d₀)) (ZMod 2)` with linearly
independent rows (`HasIndependentChecks H`), dimension `≥ R₀ * (t * d₀)`, minimum distance
`≥ δ₀ * (t * d₀)`, and locality `≤ w₀`. -/
theorem exists_good_ldpc_independent_checks :
    ∃ (d₀ : ℕ) (R₀ δ₀ : ℝ) (w₀ : ℕ),
      1 ≤ d₀ ∧ 0 < R₀ ∧ 0 < δ₀ ∧
      ∀ t : ℕ, 1 ≤ t →
        ∃ (s : ℕ) (H : Matrix (Fin s) (Fin (t * d₀)) (ZMod 2)),
          HasIndependentChecks H ∧
          R₀ * ((t * d₀ : ℕ) : ℝ) ≤ (Module.finrank (ZMod 2) H.checkedBy : ℝ) ∧
          δ₀ * ((t * d₀ : ℕ) : ℝ) ≤
            ((H.checkedBy : Set (Fin (t * d₀) → ZMod 2)).hammingMinDist : ℝ) ∧
          classicalLocality H ≤ w₀ := by
  classical
  -- Step 1: pick `δ_loc ∈ (0, 1/4]` with `binEntropy δ_loc / log 2 ≤ 1/4` using continuity at 0.
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcont0 : ContinuousAt Real.binEntropy 0 := Real.binEntropy_continuous.continuousAt
  obtain ⟨ε, hε_pos, hε⟩ := Metric.continuousAt_iff.mp hcont0 (Real.log 2 / 4) (by positivity)
  let δ_loc : ℝ := min (ε / 2) (1 / 4)
  have hδ_pos : 0 < δ_loc := lt_min (by positivity) (by norm_num)
  have hδ_le_quarter : δ_loc ≤ 1 / 4 := min_le_right _ _
  have hδ_le_half : δ_loc ≤ 1 / 2 := hδ_le_quarter.trans (by norm_num)
  have hδ_ent : Real.binEntropy δ_loc / Real.log 2 ≤ 1 / 4 := by
    have hdist : dist δ_loc 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hlt := hε hdist
    rw [Real.binEntropy_zero, Real.dist_eq, sub_zero,
      abs_of_nonneg (Real.binEntropy_nonneg hδ_pos.le (by linarith))] at hlt
    rw [div_le_iff₀ hlog2_pos]
    linarith
  -- Step 2: pick expander power `p ≥ 1` such that `(1 - 1/360000)^p ≤ δ_loc / 2`.
  have hbase_nn : (0 : ℝ) ≤ 1 - 1 / 360000 := by norm_num
  have hbase_lt1 : (1 - 1 / 360000 : ℝ) < 1 := by norm_num
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nn hbase_lt1
  have hmem : Set.Iio (δ_loc / 2) ∈ nhds (0 : ℝ) := Iio_mem_nhds (by positivity)
  obtain ⟨p₀, hp₀⟩ := Filter.eventually_atTop.mp (htend.eventually hmem)
  let p : ℕ := max p₀ 1
  have hp_ge1 : 1 ≤ p := le_max_right _ _
  have hp_bound : (1 - 1 / 360000 : ℝ) ^ p ≤ δ_loc / 2 := (hp₀ p (le_max_left _ _)).le
  -- Step 3: construct local binary linear code `H₀ : Matrix (Fin c₀) D (ZMod 2)` on `D`.
  let D := Fin p → Fin 120
  let d₀ : ℕ := Fintype.card D
  have hd₀_eq : d₀ = 120 ^ p := by simp [d₀, D]
  have hd₀_ge120 : 120 ≤ d₀ := by
    rw [hd₀_eq]
    calc 120 = 120 ^ 1 := (pow_one 120).symm
      _ ≤ 120 ^ p := Nat.pow_le_pow_right (by norm_num) hp_ge1
  have hd₀_ge1 : 1 ≤ d₀ := by omega
  let n₀ : ℕ := ⌊(3 / 4 : ℝ) * (d₀ : ℝ)⌋₊
  let c₀ : ℕ := d₀ - n₀
  have hn₀_le_rate : (n₀ : ℝ) ≤ (d₀ : ℝ) * (1 - Real.binEntropy δ_loc / Real.log 2) := by
    have hfl : (n₀ : ℝ) ≤ (3 / 4 : ℝ) * (d₀ : ℝ) := Nat.floor_le (by positivity)
    have h1 : (3 / 4 : ℝ) ≤ 1 - Real.binEntropy δ_loc / Real.log 2 := by linarith
    calc (n₀ : ℝ) ≤ (3 / 4 : ℝ) * (d₀ : ℝ) := hfl
      _ = (d₀ : ℝ) * (3 / 4 : ℝ) := mul_comm _ _
      _ ≤ (d₀ : ℝ) * (1 - Real.binEntropy δ_loc / Real.log 2) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have hn₀_le_d₀ : n₀ ≤ d₀ := by
    have hfl : (n₀ : ℝ) ≤ (3 / 4 : ℝ) * (d₀ : ℝ) := Nat.floor_le (by positivity)
    have : (n₀ : ℝ) ≤ (d₀ : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d₀]
    exact_mod_cast this
  have h2c₀_le : 2 * c₀ ≤ d₀ - d₀ / 3 := by
    have hlt : (3 / 4 : ℝ) * (d₀ : ℝ) - 1 < (n₀ : ℝ) := by
      have := Nat.lt_floor_add_one ((3 / 4 : ℝ) * (d₀ : ℝ))
      linarith
    have hnat : 3 * d₀ ≤ 4 * n₀ + 4 := by
      have h4 : (3 : ℝ) * (d₀ : ℝ) < 4 * (n₀ : ℝ) + 4 := by linarith
      have : (3 * d₀ : ℕ) < 4 * n₀ + 4 := by exact_mod_cast h4
      omega
    omega
  obtain ⟨E_enc, hE_inj, hE_dist⟩ := Cslib.Code.exists_linearMap_injective_and_le_hammingDist
    hδ_pos.le hδ_le_half hn₀_le_rate
  let C₀ : Submodule (ZMod 2) (Fin d₀ → ZMod 2) := LinearMap.range E_enc
  have hfin_C₀ : Module.finrank (ZMod 2) C₀ = n₀ := by
    rw [LinearMap.finrank_range_of_inj hE_inj, Module.finrank_pi, Fintype.card_fin]
  have hfin_dual : Module.finrank (ZMod 2) C₀.euclideanDual = c₀ := by
    have hadd := Submodule.finrank_add_finrank_euclideanDual C₀
    rw [hfin_C₀, Fintype.card_fin] at hadd
    omega
  let eD : D ≃ Fin d₀ := Fintype.equivFin D
  let bDual : Module.Basis (Fin c₀) (ZMod 2) C₀.euclideanDual :=
    (Module.finBasis (ZMod 2) C₀.euclideanDual).reindex (finCongr hfin_dual)
  let H₀ : Matrix (Fin c₀) D (ZMod 2) := Matrix.of fun i d ↦ (bDual i).1 (eD d)
  have hH₀_ker_iff : ∀ w : D → ZMod 2,
      w ∈ Cslib.Code.parityCheckCode H₀ ↔ (w ∘ eD.symm) ∈ C₀ := by
    intro w
    rw [Cslib.Code.mem_parityCheckCode, ← Submodule.euclideanDual_euclideanDual C₀,
      Submodule.mem_euclideanDual]
    constructor
    · intro hHw u hu
      have hu_exp : u = ∑ i : Fin c₀, bDual.repr ⟨u, hu⟩ i • (bDual i).1 := by
        have hval := congrArg Subtype.val (bDual.sum_repr ⟨u, hu⟩)
        rw [Submodule.coe_sum] at hval
        exact hval.symm
      rw [hu_exp, sum_dotProduct]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [smul_dotProduct]
      have hi : (bDual i).1 ⬝ᵥ (w ∘ eD.symm) = (H₀ *ᵥ w) i := by
        simp only [dotProduct, Matrix.mulVec, H₀, Matrix.of_apply, Function.comp_apply]
        exact (Fintype.sum_equiv eD (fun d ↦ (bDual i).1 (eD d) * w d)
          (fun k ↦ (bDual i).1 k * w (eD.symm k)) fun d ↦ by simp).symm
      rw [hi, hHw, Pi.zero_apply, smul_zero]
    · intro hdual
      ext i
      have hi := hdual (bDual i).1 (bDual i).2
      have heq : (H₀ *ᵥ w) i = (bDual i).1 ⬝ᵥ (w ∘ eD.symm) := by
        simp only [dotProduct, Matrix.mulVec, H₀, Matrix.of_apply, Function.comp_apply]
        exact Fintype.sum_equiv eD (fun d ↦ (bDual i).1 (eD d) * w d)
          (fun k ↦ (bDual i).1 k * w (eD.symm k)) fun d ↦ by simp
      rw [heq, hi]
      rfl
  have hH₀_dist : ∀ w ∈ Cslib.Code.parityCheckCode H₀, w ≠ 0 →
      δ_loc * (Fintype.card D : ℝ) ≤ (hammingNorm w : ℝ) := by
    intro w hw hw0
    have hwC₀ : (w ∘ eD.symm) ∈ C₀ := (hH₀_ker_iff w).mp hw
    obtain ⟨m, hm⟩ := hwC₀
    have hm0 : m ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hm
      apply hw0
      ext d
      have := congrFun hm (eD d)
      simpa using this.symm
    have hdist := hE_dist m 0 hm0
    rw [map_zero, hammingDist_zero_right, hm] at hdist
    rwa [hammingNorm_comp_equiv eD.symm w] at hdist
  -- Step 4: assemble the family for every `t ≥ 1`.
  refine ⟨d₀, 1 / 3, δ_loc * (δ_loc / 2), d₀, hd₀_ge1, by norm_num, by positivity, ?_⟩
  intro t ht
  have _ : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
  have _ : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  let G := (Cslib.RotationMap.expander (Fin t)).pow p
  have hG_exp : G.spectralExpansion ≤ δ_loc / 2 := by
    have h1 := Cslib.RotationMap.spectralExpansion_pow_le (Cslib.RotationMap.expander (Fin t)) p
    have h2 := Cslib.RotationMap.spectralExpansion_expander_le (V := Fin t)
    have hnn := Cslib.RotationMap.spectralExpansion_nonneg (Cslib.RotationMap.expander (Fin t))
    exact h1.trans ((pow_le_pow_left₀ hnn h2 p).trans hp_bound)
  let B := G.doubleCover
  have hB_sv : B.nontrivialSingularValue ≤ δ_loc / 2 := by
    rw [Cslib.BipartiteRotationMap.nontrivialSingularValue_doubleCover]
    exact hG_exp
  let H_raw := Cslib.BipartiteTanner.checkMatrix B H₀ H₀
  -- Bound locality of `H_raw` by `d₀`.
  have hloc_raw : classicalLocality H_raw ≤ d₀ := by
    rw [classicalLocality_le_iff]
    refine ⟨fun r ↦ ?_, fun p' ↦ ?_⟩
    · exact Cslib.BipartiteTanner.hammingNorm_checkMatrix_row_le B H₀ H₀ r
    · have hcol := hammingNorm_bipartiteTanner_col_le B H₀ H₀ p'
      simp only [Fintype.card_fin] at hcol
      dsimp only [H_raw]
      omega
  -- Lower bound dimension of `H_raw.checkedBy`.
  have hdim_raw : (1 / 3 : ℝ) * ((t * d₀ : ℕ) : ℝ) ≤
      (Module.finrank (ZMod 2) H_raw.checkedBy : ℝ) := by
    have hrank_le : H_raw.rank ≤ Fintype.card (Fin t × Fin c₀ ⊕ Fin t × Fin c₀) :=
      Matrix.rank_le_card_height H_raw
    have hcard_E : Fintype.card (Fin t × Fin c₀ ⊕ Fin t × Fin c₀) = 2 * t * c₀ := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
    have hcard_V : Fintype.card (Fin t × D) = t * d₀ := by
      simp only [Fintype.card_prod, Fintype.card_fin]; rfl
    have hfin : Module.finrank (ZMod 2) H_raw.checkedBy = t * d₀ - H_raw.rank := by
      rw [Matrix.finrank_checkedBy, hcard_V]
    have hnat_ge : t * (d₀ / 3) ≤ Module.finrank (ZMod 2) H_raw.checkedBy := by
      rw [hcard_E] at hrank_le
      have h1 : 2 * t * c₀ = t * (2 * c₀) := by ring
      rw [h1] at hrank_le
      have h2 : t * (2 * c₀) ≤ t * (d₀ - d₀ / 3) := Nat.mul_le_mul_left t h2c₀_le
      have h3 : t * (d₀ / 3) + t * (d₀ - d₀ / 3) = t * d₀ := by
        rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.div_le_self d₀ 3)]
      rw [hfin]
      omega
    have h3 : 3 * (t * (d₀ / 3)) + 2 * t ≥ t * d₀ := by
      have := Nat.div_add_mod d₀ 3
      have hmod : d₀ % 3 ≤ 2 := by omega
      nlinarith
    -- Actually `d₀ = 120 ^ p` is divisible by 3 since `p ≥ 1`!
    have hdiv3 : 3 ∣ d₀ := by
      rw [hd₀_eq]
      exact dvd_pow (by decide : 3 ∣ 120) (by omega)
    have hmul3 : 3 * (d₀ / 3) = d₀ := Nat.mul_div_cancel' hdiv3
    have hnat_exact : t * d₀ ≤ 3 * Module.finrank (ZMod 2) H_raw.checkedBy := by
      calc t * d₀ = t * (3 * (d₀ / 3)) := by rw [hmul3]
        _ = 3 * (t * (d₀ / 3)) := by ring
        _ ≤ 3 * Module.finrank (ZMod 2) H_raw.checkedBy := Nat.mul_le_mul_left 3 hnat_ge
    have hreal : ((t * d₀ : ℕ) : ℝ) ≤ 3 * (Module.finrank (ZMod 2) H_raw.checkedBy : ℝ) := by
      exact_mod_cast hnat_exact
    linarith
  -- Lower bound minimum distance of `H_raw.checkedBy`.
  have hdist_raw : ∀ x ∈ H_raw.checkedBy, x ≠ 0 →
      δ_loc * (δ_loc / 2) * ((t * d₀ : ℕ) : ℝ) ≤ (hammingNorm x : ℝ) := by
    intro x hx hx0
    have hx_sub : x ∈ Cslib.BipartiteTanner.submodule B
        (Cslib.Code.parityCheckCode H₀) (Cslib.Code.parityCheckCode H₀) := by
      rw [← Cslib.BipartiteTanner.parityCheckCode_checkMatrix, Cslib.Code.mem_parityCheckCode]
      exact Matrix.mem_checkedBy_iff.mp hx
    have hbd := Cslib.BipartiteTanner.relDist_mul_sub_le_hammingNorm_of_submodule
      B hδ_pos.le hH₀_dist hH₀_dist hB_sv hx_sub hx0
    have hcard : (Fintype.card (Fin t × D) : ℝ) = ((t * d₀ : ℕ) : ℝ) := by
      simp [d₀]
    rw [hcard] at hbd
    have hsub : δ_loc - δ_loc / 2 = δ_loc / 2 := by ring
    rwa [hsub] at hbd
  -- Step 5: extract independent rows and reindex columns from `Fin t × D` to `Fin (t * d₀)`.
  obtain ⟨s, H_ind, hH_ind, hker_ind, hloc_ind⟩ := exists_independent_submatrix H_raw
  let eCol : Fin (t * d₀) ≃ Fin t × D :=
    (finProdFinEquiv (m := t) (n := d₀)).symm.trans (Equiv.prodCongr (Equiv.refl (Fin t)) eD.symm)
  let H : Matrix (Fin s) (Fin (t * d₀)) (ZMod 2) := H_ind.submatrix id eCol
  have hH_check : HasIndependentChecks H := by
    rw [hasIndependentChecks_iff_injective_vecMul]
    intro a₁ a₂ hEq
    apply (hasIndependentChecks_iff_injective_vecMul H_ind).mp hH_ind
    ext p'
    have h1 := congrFun hEq (eCol.symm p')
    simpa [H, Matrix.vecMul, dotProduct] using h1
  have hker_equiv : ∀ x : Fin (t * d₀) → ZMod 2,
      x ∈ H.checkedBy ↔ (x ∘ eCol.symm) ∈ H_raw.checkedBy := by
    intro x
    rw [← hker_ind, Matrix.mem_checkedBy_iff, Matrix.mem_checkedBy_iff]
    constructor
    · intro h
      ext i
      have hi := congrFun h i
      simp only [H, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
        Pi.zero_apply, Function.comp_apply] at hi ⊢
      have heq := Fintype.sum_equiv eCol
        (fun k ↦ H_ind i (eCol k) * x k)
        (fun p' ↦ H_ind i p' * x (eCol.symm p'))
        fun k ↦ by simp
      rwa [← heq]
    · intro h
      ext i
      have hi := congrFun h i
      simp only [H, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
        Pi.zero_apply, Function.comp_apply] at hi ⊢
      have heq := Fintype.sum_equiv eCol
        (fun k ↦ H_ind i (eCol k) * x k)
        (fun p' ↦ H_ind i p' * x (eCol.symm p'))
        fun k ↦ by simp
      rwa [heq]
  let kerIso : H.checkedBy ≃ₗ[ZMod 2] H_raw.checkedBy :=
    LinearEquiv.ofLinearMap
      { toFun := fun x ↦ ⟨x.1 ∘ eCol.symm, (hker_equiv x.1).mp x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      { toFun := fun y ↦ ⟨y.1 ∘ eCol, (hker_equiv (y.1 ∘ eCol)).mpr (by
          have : (y.1 ∘ eCol) ∘ eCol.symm = y.1 := by ext p'; simp
          rw [this]; exact y.2)⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (by ext y p'; simp)
      (by ext x k; simp)
  have hH_dim : (1 / 3 : ℝ) * ((t * d₀ : ℕ) : ℝ) ≤
      (Module.finrank (ZMod 2) H.checkedBy : ℝ) := by
    rw [kerIso.finrank_eq]
    exact hdim_raw
  have hH_dim_pos : 0 < Module.finrank (ZMod 2) H.checkedBy := by
    have hpos : (0 : ℝ) < (Module.finrank (ZMod 2) H.checkedBy : ℝ) :=
      lt_of_lt_of_le (by positivity) hH_dim
    exact_mod_cast hpos
  have hH_dist : δ_loc * (δ_loc / 2) * ((t * d₀ : ℕ) : ℝ) ≤
      ((H.checkedBy : Set (Fin (t * d₀) → ZMod 2)).hammingMinDist : ℝ) := by
    have hnt : (H.checkedBy : Set (Fin (t * d₀) → ZMod 2)).Nontrivial := by
      have hne : H.checkedBy ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hH_dim_pos; exact lt_irrefl 0 hH_dim_pos
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨w, hw, 0, Submodule.zero_mem _, hw0⟩
    let S_d : Set ℕ := {d | ∃ x ∈ (H.checkedBy : Set (Fin (t * d₀) → ZMod 2)),
      ∃ y ∈ (H.checkedBy : Set (Fin (t * d₀) → ZMod 2)), x ≠ y ∧ hammingDist x y = d}
    have hS_ne : S_d.Nonempty := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hnt
      exact ⟨hammingDist x y, x, hx, y, hy, hxy, rfl⟩
    obtain ⟨x, hx, y, hy, hxy, hdist_eq⟩ := Nat.sInf_mem hS_ne
    have hmin_eq : (H.checkedBy : Set (Fin (t * d₀) → ZMod 2)).hammingMinDist =
        hammingNorm (x + y) := by
      rw [Set.hammingMinDist_def, ← hdist_eq, hammingDist_eq_hammingNorm_add]
    have hxy_ne : x + y ≠ 0 := by
      intro h0; apply hxy
      calc x = (x + y) + y := by rw [add_assoc, fun_zmod2_add_self, add_zero]
        _ = y := by rw [h0, zero_add]
    have hxy_mem : (x + y) ∘ eCol.symm ∈ H_raw.checkedBy :=
      (hker_equiv (x + y)).mp (H.checkedBy.add_mem hx hy)
    have hxy_ne' : (x + y) ∘ eCol.symm ≠ 0 := fun h0 ↦ hxy_ne (by
      ext k; simpa using congrFun h0 (eCol k))
    have hbd := hdist_raw _ hxy_mem hxy_ne'
    rw [hammingNorm_comp_equiv eCol.symm (x + y)] at hbd
    rwa [hmin_eq]
  have hH_loc : classicalLocality H ≤ d₀ := by
    have hle_ind : classicalLocality H ≤ classicalLocality H_ind := by
      rw [classicalLocality_le_iff]
      refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
      · have hr : H.row i = H_ind.row i ∘ eCol := rfl
        rw [hr, hammingNorm_comp_equiv eCol]
        exact hammingNorm_row_le_classicalLocality H_ind i
      · have hc : H.col k = H_ind.col (eCol k) := rfl
        rw [hc]
        exact hammingNorm_col_le_classicalLocality H_ind (eCol k)
    exact hle_ind.trans (hloc_ind.trans hloc_raw)
  exact ⟨s, H, hH_check, hH_dim, hH_dist, hH_loc⟩

end GoodLDPC

/-! ### 2. Theorem 1.1 and Corollary 1.1 -/

section MainTheorems

/-- Single-step distance-balancing theorem with explicit check-scaling propagation, used to prove
both Theorem 1.1 (`genDBthm`) and Corollary 1.1 (`cor_iterated_distance_balancing`). -/
private theorem genDBthm_with_check_scaling.{u} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ (aN_lo aN_hi aK_lo aK_hi aDX_lo aDX_hi aRho c₁' c₂' : ℝ) (w₀ : ℕ),
      0 < aN_lo ∧ aN_lo ≤ aN_hi ∧
      0 < aK_lo ∧ aK_lo ≤ aK_hi ∧
      0 < aDX_lo ∧ aDX_lo ≤ aDX_hi ∧
      0 < aRho ∧ 0 < c₁' ∧ c₁' ≤ c₂' ∧
      ∀ (Q C_X C_Z : Type u)
        [Fintype Q] [Fintype C_X] [Fintype C_Z]
        [DecidableEq Q] [DecidableEq C_X]
        [Nonempty Q] [Nonempty C_X] [Nonempty C_Z]
        (C : CSSCode Q C_X C_Z) (ρ : ℝ) (t : ℕ),
        C.Commutes →
        c₁ * (Fintype.card Q : ℝ) ≤ (Fintype.card C_X : ℝ) →
        (Fintype.card C_X : ℝ) ≤ c₂ * (Fintype.card Q : ℝ) →
        c₁ * (Fintype.card Q : ℝ) ≤ (Fintype.card C_Z : ℝ) →
        (Fintype.card C_Z : ℝ) ≤ c₂ * (Fintype.card Q : ℝ) →
        0 ≤ ρ →
        ρ ≤ min (2 * (Fintype.card Q : ℝ) / (Fintype.card C_Z : ℝ))
                (2 * (Fintype.card Q : ℝ) / (Fintype.card C_X : ℝ)) →
        IsQuantumLTC C ρ →
        1 ≤ t →
        ∃ (Q' C_X' C_Z' : Type u)
          (_ : Fintype Q') (_ : Fintype C_X') (_ : Fintype C_Z')
          (_ : DecidableEq Q') (_ : DecidableEq C_X')
          (_ : Nonempty Q') (_ : Nonempty C_X') (_ : Nonempty C_Z')
          (C' : CSSCode Q' C_X' C_Z'),
          C'.Commutes ∧
          aN_lo * ((t : ℝ) * (Fintype.card Q : ℝ)) ≤ (Fintype.card Q' : ℝ) ∧
          (Fintype.card Q' : ℝ) ≤ aN_hi * ((t : ℝ) * (Fintype.card Q : ℝ)) ∧
          aK_lo * ((t : ℝ) * (C.logicalDim : ℝ)) ≤ (C'.logicalDim : ℝ) ∧
          (C'.logicalDim : ℝ) ≤ aK_hi * ((t : ℝ) * (C.logicalDim : ℝ)) ∧
          aDX_lo * ((t : ℝ) * (C.xDist : ℝ)) ≤ (C'.xDist : ℝ) ∧
          (C'.xDist : ℝ) ≤ aDX_hi * ((t : ℝ) * (C.xDist : ℝ)) ∧
          C'.zDist = C.zDist ∧
          cssLocality C ≤ cssLocality C' ∧
          cssLocality C' ≤ cssLocality C + w₀ ∧
          c₁' * (Fintype.card Q' : ℝ) ≤ (Fintype.card C_X' : ℝ) ∧
          (Fintype.card C_X' : ℝ) ≤ c₂' * (Fintype.card Q' : ℝ) ∧
          c₁' * (Fintype.card Q' : ℝ) ≤ (Fintype.card C_Z' : ℝ) ∧
          (Fintype.card C_Z' : ℝ) ≤ c₂' * (Fintype.card Q' : ℝ) ∧
          aRho * (ρ / (t : ℝ)) ≤
            min (2 * (Fintype.card Q' : ℝ) / (Fintype.card C_Z' : ℝ))
                (2 * (Fintype.card Q' : ℝ) / (Fintype.card C_X' : ℝ)) ∧
          IsQuantumLTC C' (aRho * (ρ / (t : ℝ))) := by
  obtain ⟨d₀, R₀, δ₀, w₀, hd₀1, hR₀, hδ₀, hfam⟩ := exists_good_ldpc_independent_checks
  have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast (by omega : 0 < d₀)
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  let R₁ : ℝ := min R₀ 1
  let δ₁ : ℝ := min δ₀ 1
  have hR₁_pos : 0 < R₁ := lt_min hR₀ zero_lt_one
  have hR₁_le1 : R₁ ≤ 1 := min_le_right _ _
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀ zero_lt_one
  have hδ₁_le1 : δ₁ ≤ 1 := min_le_right _ _
  let aN_lo : ℝ := (d₀ : ℝ)
  let aN_hi : ℝ := (1 + c₂) * (d₀ : ℝ)
  let aK_lo : ℝ := R₁ * (d₀ : ℝ)
  let aK_hi : ℝ := (d₀ : ℝ)
  let aDX_lo : ℝ := δ₁ * (d₀ : ℝ)
  let aDX_hi : ℝ := (d₀ : ℝ)
  let aRho : ℝ := c₁ / (4 * (2 * c₂ + 1) * (d₀ : ℝ))
  let c₁' : ℝ := c₁ / (1 + c₂)
  let c₂' : ℝ := c₂ + 1
  have hc₁'_pos : 0 < c₁' := by positivity
  have hc₁'_le_c₂' : c₁' ≤ c₂' := by
    have h1 : c₁ / (1 + c₂) ≤ c₁ := div_le_self hc₁.le (by linarith)
    linarith
  refine ⟨aN_lo, aN_hi, aK_lo, aK_hi, aDX_lo, aDX_hi, aRho, c₁', c₂', w₀,
    hd₀_pos, by nlinarith, by positivity, by nlinarith, by positivity, by nlinarith,
    by positivity, hc₁'_pos, hc₁'_le_c₂', ?_⟩
  intro Q C_X C_Z _ _ _ _ _ _ _ _ C ρ t hC hnX_lo hnX_hi hnZ_lo hnZ_hi hρ0 hρ_cap hQ ht1
  obtain ⟨s, H, hH_ind, hH_dim, hH_dist, hH_loc⟩ := hfam t ht1
  have _ : Nonempty (Fin (t * d₀)) := ⟨⟨0, Nat.mul_pos (by omega) (by omega)⟩⟩
  let Q' : Type u := (Q × Fin (t * d₀)) ⊕ (C_X × Fin s)
  let C_X' : Type u := C_X × Fin (t * d₀)
  let C_Z' : Type u := (C_Z × Fin (t * d₀)) ⊕ (Q × Fin s)
  let C' : CSSCode Q' C_X' C_Z' := distanceBalanced C H
  refine ⟨Q', C_X', C_Z', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, C', ?_⟩
  set n : ℝ := (Fintype.card Q : ℝ)
  set nX : ℝ := (Fintype.card C_X : ℝ)
  set nZ : ℝ := (Fintype.card C_Z : ℝ)
  set tR : ℝ := (t : ℝ)
  set d₀R : ℝ := (d₀ : ℝ)
  set sR : ℝ := (s : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hnX_pos : 0 < nX := Nat.cast_pos.mpr Fintype.card_pos
  have hnZ_pos : 0 < nZ := Nat.cast_pos.mpr Fintype.card_pos
  have htR_pos : 0 < tR := by dsimp only [tR]; exact_mod_cast (by omega : 0 < t)
  have hs_le_td : s ≤ t * d₀ := by simpa using hH_ind.card_le
  have hsR_nn : 0 ≤ sR := Nat.cast_nonneg _
  have hsR_le : sR ≤ tR * d₀R := by
    have : (s : ℝ) ≤ ((t * d₀ : ℕ) : ℝ) := by exact_mod_cast hs_le_td
    simpa [sR, tR, d₀R, Nat.cast_mul] using this
  have hcard_Q' : (Fintype.card Q' : ℝ) = n * (tR * d₀R) + nX * sR := by
    simp [Q', Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, n, nX, tR, d₀R, sR]
  have hcard_X' : (Fintype.card C_X' : ℝ) = nX * (tR * d₀R) := by
    simp [C_X', Fintype.card_prod, Fintype.card_fin, nX, tR, d₀R]
  have hcard_Z' : (Fintype.card C_Z' : ℝ) = nZ * (tR * d₀R) + n * sR := by
    simp [C_Z', Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, nZ, n, tR, d₀R, sR]
  have hQ'_lo : aN_lo * (tR * n) ≤ (Fintype.card Q' : ℝ) := by
    rw [hcard_Q']
    have hnonneg : 0 ≤ nX * sR := by positivity
    dsimp only [aN_lo]
    nlinarith
  have hQ'_hi : (Fintype.card Q' : ℝ) ≤ aN_hi * (tR * n) := by
    rw [hcard_Q']
    have h1 : nX * sR ≤ (c₂ * n) * (tR * d₀R) :=
      mul_le_mul hnX_hi hsR_le hsR_nn (by positivity)
    dsimp only [aN_hi]
    nlinarith
  have hH_dim_pos : 0 < Module.finrank (ZMod 2) H.checkedBy := by
    have hpos : (0 : ℝ) < (Module.finrank (ZMod 2) H.checkedBy : ℝ) :=
      lt_of_lt_of_le (by positivity) hH_dim
    exact_mod_cast hpos
  have hH_dim_le : Module.finrank (ZMod 2) H.checkedBy ≤ t * d₀ := by
    rw [hH_ind.finrank_checkedBy, Fintype.card_fin, Fintype.card_fin]
    exact Nat.sub_le _ _
  have hH_dist_le : (H.checkedBy : Set (Fin (t * d₀) → ZMod 2)).hammingMinDist ≤ t * d₀ := by
    simpa [Fintype.card_fin] using
      Set.hammingMinDist_le_card (C := (H.checkedBy : Set (Fin (t * d₀) → ZMod 2)))
  have hK_lo : aK_lo * (tR * (C.logicalDim : ℝ)) ≤ (C'.logicalDim : ℝ) := by
    rw [logicalDim_distanceBalanced hC hH_ind, Nat.cast_mul]
    have h1 : R₁ * (tR * d₀R) ≤ (Module.finrank (ZMod 2) H.checkedBy : ℝ) := by
      have hmin : R₁ * ((t * d₀ : ℕ) : ℝ) ≤ R₀ * ((t * d₀ : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
      have := hmin.trans hH_dim
      simpa [tR, d₀R, Nat.cast_mul] using this
    calc aK_lo * (tR * (C.logicalDim : ℝ))
        = (C.logicalDim : ℝ) * (R₁ * (tR * d₀R)) := by dsimp only [aK_lo]; ring
      _ ≤ (C.logicalDim : ℝ) * (Module.finrank (ZMod 2) H.checkedBy : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have hK_hi : (C'.logicalDim : ℝ) ≤ aK_hi * (tR * (C.logicalDim : ℝ)) := by
    rw [logicalDim_distanceBalanced hC hH_ind, Nat.cast_mul]
    have h1 : (Module.finrank (ZMod 2) H.checkedBy : ℝ) ≤ tR * d₀R := by
      have : (Module.finrank (ZMod 2) H.checkedBy : ℝ) ≤ ((t * d₀ : ℕ) : ℝ) := by
        exact_mod_cast hH_dim_le
      simpa [tR, d₀R, Nat.cast_mul] using this
    calc (C.logicalDim : ℝ) * (Module.finrank (ZMod 2) H.checkedBy : ℝ)
        ≤ (C.logicalDim : ℝ) * (tR * d₀R) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = aK_hi * (tR * (C.logicalDim : ℝ)) := by dsimp only [aK_hi]; ring
  have hDX_lo : aDX_lo * (tR * (C.xDist : ℝ)) ≤ (C'.xDist : ℝ) := by
    rw [xDist_distanceBalanced hC hH_ind, Nat.cast_mul]
    have h1 : δ₁ * (tR * d₀R) ≤
        ((H.checkedBy : Set (Fin (t * d₀) → ZMod 2)).hammingMinDist : ℝ) := by
      have hmin : δ₁ * ((t * d₀ : ℕ) : ℝ) ≤ δ₀ * ((t * d₀ : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
      have := hmin.trans hH_dist
      simpa [tR, d₀R, Nat.cast_mul] using this
    calc aDX_lo * (tR * (C.xDist : ℝ))
        = (C.xDist : ℝ) * (δ₁ * (tR * d₀R)) := by dsimp only [aDX_lo]; ring
      _ ≤ (C.xDist : ℝ) * ((H.checkedBy : Set (Fin (t * d₀) → ZMod 2)).hammingMinDist : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have hDX_hi : (C'.xDist : ℝ) ≤ aDX_hi * (tR * (C.xDist : ℝ)) := by
    rw [xDist_distanceBalanced hC hH_ind, Nat.cast_mul]
    have h1 : ((H.checkedBy : Set (Fin (t * d₀) → ZMod 2)).hammingMinDist : ℝ) ≤ tR * d₀R := by
      have : ((H.checkedBy : Set (Fin (t * d₀) → ZMod 2)).hammingMinDist : ℝ) ≤
          ((t * d₀ : ℕ) : ℝ) := by exact_mod_cast hH_dist_le
      simpa [tR, d₀R, Nat.cast_mul] using this
    calc (C.xDist : ℝ) * ((H.checkedBy : Set (Fin (t * d₀) → ZMod 2)).hammingMinDist : ℝ)
        ≤ (C.xDist : ℝ) * (tR * d₀R) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = aDX_hi * (tR * (C.xDist : ℝ)) := by dsimp only [aDX_hi]; ring
  -- Linear check scaling for `C'`.
  have hX'_lo : c₁' * (Fintype.card Q' : ℝ) ≤ (Fintype.card C_X' : ℝ) := by
    rw [hcard_X']
    calc c₁' * (Fintype.card Q' : ℝ)
        ≤ c₁' * (aN_hi * (tR * n)) := mul_le_mul_of_nonneg_left hQ'_hi hc₁'_pos.le
      _ = (c₁ * n) * (tR * d₀R) := by
          dsimp only [c₁', aN_hi, d₀R]
          field_simp [(by linarith : (1 : ℝ) + c₂ ≠ 0)]
      _ ≤ nX * (tR * d₀R) := mul_le_mul_of_nonneg_right hnX_lo (by positivity)
  have hX'_hi : (Fintype.card C_X' : ℝ) ≤ c₂' * (Fintype.card Q' : ℝ) := by
    rw [hcard_X', hcard_Q']
    have h1 : nX * (tR * d₀R) ≤ c₂ * (n * (tR * d₀R)) := by
      have := mul_le_mul_of_nonneg_right hnX_hi (by positivity : 0 ≤ tR * d₀R)
      linarith
    have hnonneg : 0 ≤ nX * sR := by positivity
    have hntd_nn : 0 ≤ n * (tR * d₀R) := by positivity
    calc nX * (tR * d₀R)
        ≤ (c₂ + 1) * (n * (tR * d₀R)) := by linarith
      _ ≤ (c₂ + 1) * (n * (tR * d₀R) + nX * sR) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hZ'_lo : c₁' * (Fintype.card Q' : ℝ) ≤ (Fintype.card C_Z' : ℝ) := by
    rw [hcard_Z']
    calc c₁' * (Fintype.card Q' : ℝ)
        ≤ c₁' * (aN_hi * (tR * n)) := mul_le_mul_of_nonneg_left hQ'_hi hc₁'_pos.le
      _ = (c₁ * n) * (tR * d₀R) := by
          dsimp only [c₁', aN_hi, d₀R]
          field_simp [(by linarith : (1 : ℝ) + c₂ ≠ 0)]
      _ ≤ nZ * (tR * d₀R) := mul_le_mul_of_nonneg_right hnZ_lo (by positivity)
      _ ≤ nZ * (tR * d₀R) + n * sR := by linarith [mul_nonneg hn_pos.le hsR_nn]
  have hZ'_hi : (Fintype.card C_Z' : ℝ) ≤ c₂' * (Fintype.card Q' : ℝ) := by
    rw [hcard_Z', hcard_Q']
    have h1 : nZ * (tR * d₀R) ≤ c₂ * (n * (tR * d₀R)) := by
      have := mul_le_mul_of_nonneg_right hnZ_hi (by positivity : 0 ≤ tR * d₀R)
      linarith
    have h2 : n * sR ≤ n * (tR * d₀R) := mul_le_mul_of_nonneg_left hsR_le hn_pos.le
    have hnonneg : 0 ≤ nX * sR := by positivity
    calc nZ * (tR * d₀R) + n * sR
        ≤ (c₂ + 1) * (n * (tR * d₀R)) := by linarith
      _ ≤ (c₂ + 1) * (n * (tR * d₀R) + nX * sR) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  -- Soundness of `C'` via `distanceBalanced_isQuantumLTC` and `distanceBalanced_soundness_le_cap`.
  have hρ_cap' : ρ ≤ min (2 * n / nX) (2 * n / nZ) := by
    rw [min_comm]; exact hρ_cap
  have hQ_raw := distanceBalanced_isQuantumLTC hC hH_ind hρ0 hρ_cap' hQ
  set ρ_raw : ℝ :=
    (min nX nZ / (4 * n)) *
      ((n * (Fintype.card (Fin (t * d₀)) : ℝ) + nX * (Fintype.card (Fin s) : ℝ)) /
        ((nX + nZ) * (Fintype.card (Fin (t * d₀)) : ℝ) + n * (Fintype.card (Fin s) : ℝ))) *
      (ρ / (Fintype.card (Fin (t * d₀)) : ℝ))
  have htd_eq : (Fintype.card (Fin (t * d₀)) : ℝ) = tR * d₀R := by
    simp [tR, d₀R]
  have hs_eq : (Fintype.card (Fin s) : ℝ) = sR := by simp [sR]
  have hρ_ge : aRho * (ρ / tR) ≤ ρ_raw := by
    simp only [ρ_raw, htd_eq, hs_eq]
    have hmin_ge : c₁ / 4 ≤ min nX nZ / (4 * n) := by
      have hmin : c₁ * n ≤ min nX nZ := le_min hnX_lo hnZ_lo
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hdenom_pos : 0 < (nX + nZ) * (tR * d₀R) + n * sR := by positivity
    have hdenom_le : (nX + nZ) * (tR * d₀R) + n * sR ≤ (2 * c₂ + 1) * (n * (tR * d₀R)) := by
      have h1 : (nX + nZ) * (tR * d₀R) ≤ (2 * c₂ * n) * (tR * d₀R) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : n * sR ≤ n * (tR * d₀R) := mul_le_mul_of_nonneg_left hsR_le hn_pos.le
      linarith
    have hratio_ge : 1 / (2 * c₂ + 1) ≤
        (n * (tR * d₀R) + nX * sR) / ((nX + nZ) * (tR * d₀R) + n * sR) := by
      rw [div_le_div_iff₀ (by positivity) hdenom_pos]
      have hnonneg : 0 ≤ nX * sR := by positivity
      calc 1 * ((nX + nZ) * (tR * d₀R) + n * sR)
          = (nX + nZ) * (tR * d₀R) + n * sR := one_mul _
        _ ≤ (2 * c₂ + 1) * (n * (tR * d₀R)) := hdenom_le
        _ ≤ (2 * c₂ + 1) * (n * (tR * d₀R) + nX * sR) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = (n * (tR * d₀R) + nX * sR) * (2 * c₂ + 1) := mul_comm _ _
    have hprod : (c₁ / 4) * (1 / (2 * c₂ + 1)) ≤
        (min nX nZ / (4 * n)) *
          ((n * (tR * d₀R) + nX * sR) / ((nX + nZ) * (tR * d₀R) + n * sR)) :=
      mul_le_mul hmin_ge hratio_ge (by positivity) (by positivity)
    calc aRho * (ρ / tR)
        = ((c₁ / 4) * (1 / (2 * c₂ + 1))) * (ρ / (tR * d₀R)) := by
            dsimp only [aRho, d₀R]; simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ ((min nX nZ / (4 * n)) *
            ((n * (tR * d₀R) + nX * sR) / ((nX + nZ) * (tR * d₀R) + n * sR))) *
            (ρ / (tR * d₀R)) :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
  have hC'_comm : C'.Commutes := distanceBalanced_commutes hC H
  have hQ_C' : IsQuantumLTC C' (aRho * (ρ / tR)) := hQ_raw.anti hC'_comm hρ_ge
  have hcap_C' : aRho * (ρ / tR) ≤
      min (2 * (Fintype.card Q' : ℝ) / (Fintype.card C_Z' : ℝ))
          (2 * (Fintype.card Q' : ℝ) / (Fintype.card C_X' : ℝ)) := by
    have htd1 : (1 : ℝ) ≤ (Fintype.card (Fin (t * d₀)) : ℝ) := by
      rw [htd_eq]
      have h1 : (1 : ℝ) ≤ tR := by dsimp only [tR]; exact_mod_cast ht1
      have h2 : (1 : ℝ) ≤ d₀R := by dsimp only [d₀R]; exact_mod_cast hd₀1
      exact one_le_mul_of_one_le_of_one_le h1 h2
    have hcap := distanceBalanced_soundness_le_cap hn_pos hnX_pos hnZ_pos htd1
      (Nat.cast_nonneg (Fintype.card (Fin s))) hρ0 hρ_cap'
    have hcap' : ρ_raw ≤ min (2 * (Fintype.card Q' : ℝ) / (Fintype.card C_Z' : ℝ))
        (2 * (Fintype.card Q' : ℝ) / (Fintype.card C_X' : ℝ)) := by
      rw [min_comm, hcard_Q', hcard_X', hcard_Z']
      simpa only [ρ_raw, htd_eq, hs_eq] using hcap
    exact hρ_ge.trans hcap'
  exact ⟨hC'_comm, hQ'_lo, hQ'_hi, hK_lo, hK_hi, hDX_lo, hDX_hi,
    zDist_distanceBalanced hC hH_ind hH_dim_pos,
    cssLocality_le_distanceBalanced C H,
    (cssLocality_distanceBalanced_le C H).trans (Nat.add_le_add_left hH_loc _),
    hX'_lo, hX'_hi, hZ'_lo, hZ'_hi, hcap_C', hQ_C'⟩

/-- **Theorem 1.1** (`\label{genDBthm}`, `main.tex:67-70`):
Let `C` be an `[[n, K, d_X, d_Z]]` commuting CSS quantum code with `n_X` and `n_Z` checks scaling
linearly with `n` (`c₁ n ≤ n_X, n_Z ≤ c₂ n`), locality `w`, and quantum soundness
`0 ≤ ρ ≤ min (2 n / n_Z) (2 n / n_X)`. Then for every `t ≥ 1` there exists a commuting CSS code
`C'` with parameters `[[\Theta(t n), \Theta(t K), \Theta(t d_X), d_Z]]`, locality `\Theta(w)` (in
fact `w ≤ w' ≤ w + w₀`), and quantum soundness `\Omega(ρ / t)`, with universal positive constants
depending only on `(c₁, c₂)`. -/
theorem genDBthm.{u} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ (aN_lo aN_hi aK_lo aK_hi aDX_lo aDX_hi aRho : ℝ) (w₀ : ℕ),
      0 < aN_lo ∧ aN_lo ≤ aN_hi ∧
      0 < aK_lo ∧ aK_lo ≤ aK_hi ∧
      0 < aDX_lo ∧ aDX_lo ≤ aDX_hi ∧
      0 < aRho ∧
      ∀ (Q C_X C_Z : Type u)
        [Fintype Q] [Fintype C_X] [Fintype C_Z]
        [DecidableEq Q] [DecidableEq C_X]
        [Nonempty Q] [Nonempty C_X] [Nonempty C_Z]
        (C : CSSCode Q C_X C_Z) (ρ : ℝ) (t : ℕ),
        C.Commutes →
        c₁ * (Fintype.card Q : ℝ) ≤ (Fintype.card C_X : ℝ) →
        (Fintype.card C_X : ℝ) ≤ c₂ * (Fintype.card Q : ℝ) →
        c₁ * (Fintype.card Q : ℝ) ≤ (Fintype.card C_Z : ℝ) →
        (Fintype.card C_Z : ℝ) ≤ c₂ * (Fintype.card Q : ℝ) →
        0 ≤ ρ →
        ρ ≤ min (2 * (Fintype.card Q : ℝ) / (Fintype.card C_Z : ℝ))
                (2 * (Fintype.card Q : ℝ) / (Fintype.card C_X : ℝ)) →
        IsQuantumLTC C ρ →
        1 ≤ t →
        ∃ (Q' C_X' C_Z' : Type u)
          (_ : Fintype Q') (_ : Fintype C_X') (_ : Fintype C_Z')
          (_ : DecidableEq Q') (_ : DecidableEq C_X')
          (_ : Nonempty Q') (_ : Nonempty C_X') (_ : Nonempty C_Z')
          (C' : CSSCode Q' C_X' C_Z'),
          C'.Commutes ∧
          aN_lo * ((t : ℝ) * (Fintype.card Q : ℝ)) ≤ (Fintype.card Q' : ℝ) ∧
          (Fintype.card Q' : ℝ) ≤ aN_hi * ((t : ℝ) * (Fintype.card Q : ℝ)) ∧
          aK_lo * ((t : ℝ) * (C.logicalDim : ℝ)) ≤ (C'.logicalDim : ℝ) ∧
          (C'.logicalDim : ℝ) ≤ aK_hi * ((t : ℝ) * (C.logicalDim : ℝ)) ∧
          aDX_lo * ((t : ℝ) * (C.xDist : ℝ)) ≤ (C'.xDist : ℝ) ∧
          (C'.xDist : ℝ) ≤ aDX_hi * ((t : ℝ) * (C.xDist : ℝ)) ∧
          C'.zDist = C.zDist ∧
          cssLocality C ≤ cssLocality C' ∧
          cssLocality C' ≤ cssLocality C + w₀ ∧
          IsQuantumLTC C' (aRho * (ρ / (t : ℝ))) := by
  obtain ⟨aN_lo, aN_hi, aK_lo, aK_hi, aDX_lo, aDX_hi, aRho, _, _, w₀,
    h1, h2, h3, h4, h5, h6, h7, _, _, hstep⟩ := genDBthm_with_check_scaling.{u} hc₁ hc₁₂
  refine ⟨aN_lo, aN_hi, aK_lo, aK_hi, aDX_lo, aDX_hi, aRho, w₀, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  intro Q C_X C_Z _ _ _ _ _ _ _ _ C ρ t hC hnX_lo hnX_hi hnZ_lo hnZ_hi hρ0 hρ_cap hQ ht1
  obtain ⟨Q', C_X', C_Z', i1, i2, i3, i4, i5, i6, i7, i8, C',
    hc, hn1, hn2, hk1, hk2, hx1, hx2, hz, hw1, hw2, _, _, _, _, _, hq⟩ :=
    hstep Q C_X C_Z C ρ t hC hnX_lo hnX_hi hnZ_lo hnZ_hi hρ0 hρ_cap hQ ht1
  exact ⟨Q', C_X', C_Z', i1, i2, i3, i4, i5, i6, i7, i8, C',
    hc, hn1, hn2, hk1, hk2, hx1, hx2, hz, hw1, hw2, hq⟩

/-- **Corollary 1.1** (`\label{cor}`, `main.tex:128-130`):
Applying Theorem 1.1 twice (swapping `X` and `Z` via `coComplex` in between) transforms any
`[[n, K, D]]` commuting CSS quantum LTC with linear check scaling (`c₁ n ≤ n_X, n_Z ≤ c₂ n`),
locality `w`, and soundness `0 ≤ ρ ≤ min (2 n / n_X) (2 n / n_Z)` into a commuting CSS quantum LTC
`C''` with parameters `[[\Theta(n t^2), \Theta(K t^2), \Theta(D t)]]`, locality `\Theta(w)` (in
fact `w ≤ w'' ≤ w + w₁`), and quantum soundness `\Omega(ρ / t^2)` for every `t ≥ 1`. -/
theorem cor_iterated_distance_balancing.{u} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ (bN_lo bN_hi bK_lo bK_hi bD_lo bD_hi bRho : ℝ) (w₁ : ℕ),
      0 < bN_lo ∧ bN_lo ≤ bN_hi ∧
      0 < bK_lo ∧ bK_lo ≤ bK_hi ∧
      0 < bD_lo ∧ bD_lo ≤ bD_hi ∧
      0 < bRho ∧
      ∀ (Q C_X C_Z : Type u)
        [Fintype Q] [Fintype C_X] [Fintype C_Z]
        [DecidableEq Q] [DecidableEq C_X]
        [Nonempty Q] [Nonempty C_X] [Nonempty C_Z]
        (C : CSSCode Q C_X C_Z) (ρ : ℝ) (t : ℕ),
        C.Commutes →
        c₁ * (Fintype.card Q : ℝ) ≤ (Fintype.card C_X : ℝ) →
        (Fintype.card C_X : ℝ) ≤ c₂ * (Fintype.card Q : ℝ) →
        c₁ * (Fintype.card Q : ℝ) ≤ (Fintype.card C_Z : ℝ) →
        (Fintype.card C_Z : ℝ) ≤ c₂ * (Fintype.card Q : ℝ) →
        0 ≤ ρ →
        ρ ≤ min (2 * (Fintype.card Q : ℝ) / (Fintype.card C_X : ℝ))
                (2 * (Fintype.card Q : ℝ) / (Fintype.card C_Z : ℝ)) →
        IsQuantumLTC C ρ →
        1 ≤ t →
        ∃ (Q'' C_X'' C_Z'' : Type u)
          (_ : Fintype Q'') (_ : Fintype C_X'') (_ : Fintype C_Z'')
          (_ : DecidableEq Q'') (_ : DecidableEq C_X'')
          (_ : Nonempty Q'') (_ : Nonempty C_X'') (_ : Nonempty C_Z'')
          (C'' : CSSCode Q'' C_X'' C_Z''),
          C''.Commutes ∧
          bN_lo * ((Fintype.card Q : ℝ) * (t : ℝ) ^ 2) ≤ (Fintype.card Q'' : ℝ) ∧
          (Fintype.card Q'' : ℝ) ≤ bN_hi * ((Fintype.card Q : ℝ) * (t : ℝ) ^ 2) ∧
          bK_lo * ((C.logicalDim : ℝ) * (t : ℝ) ^ 2) ≤ (C''.logicalDim : ℝ) ∧
          (C''.logicalDim : ℝ) ≤ bK_hi * ((C.logicalDim : ℝ) * (t : ℝ) ^ 2) ∧
          bD_lo * ((C.dist : ℝ) * (t : ℝ)) ≤ (C''.dist : ℝ) ∧
          (C''.dist : ℝ) ≤ bD_hi * ((C.dist : ℝ) * (t : ℝ)) ∧
          cssLocality C ≤ cssLocality C'' ∧
          cssLocality C'' ≤ cssLocality C + w₁ ∧
          IsQuantumLTC C'' (bRho * (ρ / (t : ℝ) ^ 2)) := by
  obtain ⟨aN1_lo, aN1_hi, aK1_lo, aK1_hi, aDX1_lo, aDX1_hi, aRho1, c₁', c₂', w₀,
    haN1_pos, haN1_le, haK1_pos, haK1_le, haDX1_pos, haDX1_le, haRho1_pos,
    hc₁'_pos, hc₁'_le, hstep1⟩ := genDBthm_with_check_scaling.{u} hc₁ hc₁₂
  obtain ⟨aN2_lo, aN2_hi, aK2_lo, aK2_hi, aDX2_lo, aDX2_hi, aRho2, _, _, w₂,
    haN2_pos, haN2_le, haK2_pos, haK2_le, haDX2_pos, haDX2_le, haRho2_pos,
    _, _, hstep2⟩ := genDBthm_with_check_scaling.{u} hc₁'_pos hc₁'_le
  let bN_lo : ℝ := aN2_lo * aN1_lo
  let bN_hi : ℝ := aN2_hi * aN1_hi
  let bK_lo : ℝ := aK2_lo * aK1_lo
  let bK_hi : ℝ := aK2_hi * aK1_hi
  let bD_lo : ℝ := min aDX1_lo aDX2_lo
  let bD_hi : ℝ := max aDX1_hi aDX2_hi
  let bRho : ℝ := aRho2 * aRho1
  have hbD_lo_pos : 0 < bD_lo := lt_min haDX1_pos haDX2_pos
  have hbD_le : bD_lo ≤ bD_hi := (min_le_left _ _).trans (haDX1_le.trans (le_max_left _ _))
  refine ⟨bN_lo, bN_hi, bK_lo, bK_hi, bD_lo, bD_hi, bRho, w₀ + w₂,
    mul_pos haN2_pos haN1_pos, mul_le_mul haN2_le haN1_le haN1_pos.le (by linarith),
    mul_pos haK2_pos haK1_pos, mul_le_mul haK2_le haK1_le haK1_pos.le (by linarith),
    hbD_lo_pos, hbD_le, mul_pos haRho2_pos haRho1_pos, ?_⟩
  intro Q C_X C_Z _ _ _ _ _ _ _ _ C ρ t hC hnX_lo hnX_hi hnZ_lo hnZ_hi hρ0 hρ_cap hQ ht1
  have hρ_cap1 : ρ ≤ min (2 * (Fintype.card Q : ℝ) / (Fintype.card C_Z : ℝ))
      (2 * (Fintype.card Q : ℝ) / (Fintype.card C_X : ℝ)) := by
    rw [min_comm]; exact hρ_cap
  -- First distance balancing step: `C ↦ C'`.
  obtain ⟨Q', C_X', C_Z', i1, i2, i3, i4, i5, i6, i7, i8, C',
    hC', hN1_lo, hN1_hi, hK1_lo, hK1_hi, hDX1_lo, hDX1_hi, hDZ1, hw1_lo, hw1_hi,
    hX'_lo, hX'_hi, hZ'_lo, hZ'_hi, hcap1, hQ1⟩ :=
    hstep1 Q C_X C_Z C ρ t hC hnX_lo hnX_hi hnZ_lo hnZ_hi hρ0 hρ_cap1 hQ ht1
  -- Take co-complex `coComplex C'` (swapping `X` and `Z`).
  let _ : DecidableEq C_Z' := Classical.decEq C_Z'
  have hco1_comm : (coComplex C').Commutes := coComplex_commutes hC'
  have hco1_Q : IsQuantumLTC (coComplex C') (aRho1 * (ρ / (t : ℝ))) :=
    (isQuantumLTC_coComplex_iff hC' _).mpr hQ1
  have hρ1_nn : 0 ≤ aRho1 * (ρ / (t : ℝ)) := by positivity
  have hco1_cap : aRho1 * (ρ / (t : ℝ)) ≤
      min (2 * (Fintype.card Q' : ℝ) / (Fintype.card C_X' : ℝ))
          (2 * (Fintype.card Q' : ℝ) / (Fintype.card C_Z' : ℝ)) := by
    rw [min_comm]; exact hcap1
  -- Second distance balancing step: `coComplex C' ↦ C₂`, then take `C'' = coComplex C₂`.
  obtain ⟨Q'', C_Z'', C_X'', j1, j2, j3, j4, j5, j6, j7, j8, C₂,
    hC₂, hN2_lo, hN2_hi, hK2_lo, hK2_hi, hDX2_lo, hDX2_hi, hDZ2, hw2_lo, hw2_hi,
    _, _, _, _, _, hQ2⟩ :=
    hstep2 Q' C_Z' C_X' (coComplex C') (aRho1 * (ρ / (t : ℝ))) t
      hco1_comm hZ'_lo hZ'_hi hX'_lo hX'_hi hρ1_nn hco1_cap hco1_Q ht1
  let _ : DecidableEq C_X'' := Classical.decEq C_X''
  let C'' : CSSCode Q'' C_X'' C_Z'' := coComplex C₂
  refine ⟨Q'', C_X'', C_Z'', j1, j3, j2, j4, inferInstance, j6, j8, j7, C'', ?_⟩
  have htR_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hN_lo : bN_lo * ((Fintype.card Q : ℝ) * (t : ℝ) ^ 2) ≤ (Fintype.card Q'' : ℝ) := by
    calc bN_lo * ((Fintype.card Q : ℝ) * (t : ℝ) ^ 2)
        = aN2_lo * ((t : ℝ) * (aN1_lo * ((t : ℝ) * (Fintype.card Q : ℝ)))) := by
            dsimp only [bN_lo]; ring
      _ ≤ aN2_lo * ((t : ℝ) * (Fintype.card Q' : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN1_lo htR_nn) haN2_pos.le
      _ ≤ (Fintype.card Q'' : ℝ) := hN2_lo
  have hN_hi : (Fintype.card Q'' : ℝ) ≤ bN_hi * ((Fintype.card Q : ℝ) * (t : ℝ) ^ 2) := by
    calc (Fintype.card Q'' : ℝ)
        ≤ aN2_hi * ((t : ℝ) * (Fintype.card Q' : ℝ)) := hN2_hi
      _ ≤ aN2_hi * ((t : ℝ) * (aN1_hi * ((t : ℝ) * (Fintype.card Q : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN1_hi htR_nn) (by linarith)
      _ = bN_hi * ((Fintype.card Q : ℝ) * (t : ℝ) ^ 2) := by dsimp only [bN_hi]; ring
  have hK_lo : bK_lo * ((C.logicalDim : ℝ) * (t : ℝ) ^ 2) ≤ (C''.logicalDim : ℝ) := by
    rw [logicalDim_coComplex]
    rw [logicalDim_coComplex] at hK2_lo
    calc bK_lo * ((C.logicalDim : ℝ) * (t : ℝ) ^ 2)
        = aK2_lo * ((t : ℝ) * (aK1_lo * ((t : ℝ) * (C.logicalDim : ℝ)))) := by
            dsimp only [bK_lo]; ring
      _ ≤ aK2_lo * ((t : ℝ) * (C'.logicalDim : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK1_lo htR_nn) haK2_pos.le
      _ ≤ (C₂.logicalDim : ℝ) := hK2_lo
  have hK_hi : (C''.logicalDim : ℝ) ≤ bK_hi * ((C.logicalDim : ℝ) * (t : ℝ) ^ 2) := by
    rw [logicalDim_coComplex]
    rw [logicalDim_coComplex] at hK2_hi
    calc (C₂.logicalDim : ℝ)
        ≤ aK2_hi * ((t : ℝ) * (C'.logicalDim : ℝ)) := hK2_hi
      _ ≤ aK2_hi * ((t : ℝ) * (aK1_hi * ((t : ℝ) * (C.logicalDim : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK1_hi htR_nn) (by linarith)
      _ = bK_hi * ((C.logicalDim : ℝ) * (t : ℝ) ^ 2) := by dsimp only [bK_hi]; ring
  -- Distance scaling: `C''.xDist = C'.xDist = Θ(t * C.xDist)` and `C''.zDist = Θ(t * C.zDist)`.
  have hX''_eq : C''.xDist = C'.xDist := by
    change (coComplex C₂).xDist = C'.xDist
    rw [xDist_coComplex, hDZ2, zDist_coComplex]
  have hZ''_eq : C''.zDist = C₂.xDist := by
    change (coComplex C₂).zDist = C₂.xDist
    rw [zDist_coComplex]
  rw [xDist_coComplex, hDZ1] at hDX2_lo hDX2_hi
  have hdist_C : (C.dist : ℝ) = min (C.xDist : ℝ) (C.zDist : ℝ) := by
    rw [CSSCode.dist_def, Nat.cast_min]
  have hdist_C'' : (C''.dist : ℝ) = min (C''.xDist : ℝ) (C''.zDist : ℝ) := by
    rw [CSSCode.dist_def, Nat.cast_min]
  have hD_lo : bD_lo * ((C.dist : ℝ) * (t : ℝ)) ≤ (C''.dist : ℝ) := by
    rw [hdist_C, hdist_C'', hX''_eq, hZ''_eq]
    refine le_min ?_ ?_
    · calc bD_lo * (min (C.xDist : ℝ) (C.zDist : ℝ) * (t : ℝ))
          ≤ aDX1_lo * ((t : ℝ) * (C.xDist : ℝ)) := by
              have h1 : min (C.xDist : ℝ) (C.zDist : ℝ) * (t : ℝ) ≤ (t : ℝ) * (C.xDist : ℝ) := by
                rw [mul_comm (t : ℝ)]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) htR_nn
              exact mul_le_mul (min_le_left _ _) h1 (by positivity) haDX1_pos.le
        _ ≤ (C'.xDist : ℝ) := hDX1_lo
    · calc bD_lo * (min (C.xDist : ℝ) (C.zDist : ℝ) * (t : ℝ))
          ≤ aDX2_lo * ((t : ℝ) * (C.zDist : ℝ)) := by
              have h1 : min (C.xDist : ℝ) (C.zDist : ℝ) * (t : ℝ) ≤ (t : ℝ) * (C.zDist : ℝ) := by
                rw [mul_comm (t : ℝ)]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) htR_nn
              exact mul_le_mul (min_le_right _ _) h1 (by positivity) haDX2_pos.le
        _ ≤ (C₂.xDist : ℝ) := hDX2_lo
  have hD_hi : (C''.dist : ℝ) ≤ bD_hi * ((C.dist : ℝ) * (t : ℝ)) := by
    rw [hdist_C, hdist_C'', hX''_eq, hZ''_eq]
    rcases le_total (C.xDist : ℝ) (C.zDist : ℝ) with hxz | hzx
    · rw [min_eq_left hxz]
      calc min (C'.xDist : ℝ) (C₂.xDist : ℝ)
          ≤ (C'.xDist : ℝ) := min_le_left _ _
        _ ≤ aDX1_hi * ((t : ℝ) * (C.xDist : ℝ)) := hDX1_hi
        _ ≤ bD_hi * ((C.xDist : ℝ) * (t : ℝ)) := by
            rw [mul_comm (t : ℝ)]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · rw [min_eq_right hzx]
      calc min (C'.xDist : ℝ) (C₂.xDist : ℝ)
          ≤ (C₂.xDist : ℝ) := min_le_right _ _
        _ ≤ aDX2_hi * ((t : ℝ) * (C.zDist : ℝ)) := hDX2_hi
        _ ≤ bD_hi * ((C.zDist : ℝ) * (t : ℝ)) := by
            rw [mul_comm (t : ℝ)]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hw_lo : cssLocality C ≤ cssLocality C'' := by
    rw [cssLocality_coComplex]
    rw [cssLocality_coComplex] at hw2_lo
    exact hw1_lo.trans hw2_lo
  have hw_hi : cssLocality C'' ≤ cssLocality C + (w₀ + w₂) := by
    rw [cssLocality_coComplex]
    rw [cssLocality_coComplex] at hw2_hi
    omega
  have hQ'' : IsQuantumLTC C'' (bRho * (ρ / (t : ℝ) ^ 2)) := by
    have hrew : aRho2 * (aRho1 * (ρ / (t : ℝ)) / (t : ℝ)) = bRho * (ρ / (t : ℝ) ^ 2) := by
      dsimp only [bRho]; ring
    rw [← hrew]
    exact (isQuantumLTC_coComplex_iff hC₂ _).mpr hQ2
  exact ⟨coComplex_commutes hC₂, hN_lo, hN_hi, hK_lo, hK_hi, hD_lo, hD_hi, hw_lo, hw_hi, hQ''⟩

end MainTheorems

/-! ### 3. Concrete Non-Degenerate Joint Non-Vacuity Witness -/

section NonVacuity

/-- **Joint non-vacuity witness for Theorem 1.1 (`genDBthm`) and Corollary 1.1
(`cor_iterated_distance_balancing`)**: the `[[4, 2, 2]]` CSS code `fourTwoTwoCSS` (with
`|Q| = 4`, `|C_X| = |C_Z| = 1`, `K = 2`, `d_X = d_Z = D = 2`, `w = 4`, `ρ = 2`) jointly satisfies
every hypothesis of both main theorems at `c₁ = 1 / 4`, `c₂ = 1`, and `t = 2`, yielding concrete
nontrivial balanced codes `C'` and `C''` with strictly positive parameters and soundness. -/
theorem nonvacuity_genDBthm_and_cor :
    (∃ (Q' C_X' C_Z' : Type)
        (_ : Fintype Q') (_ : Fintype C_X') (_ : Fintype C_Z')
        (_ : DecidableEq Q') (_ : DecidableEq C_X')
        (C' : CSSCode Q' C_X' C_Z') (ρ' : ℝ),
        C'.Commutes ∧ 0 < Fintype.card Q' ∧ 0 < C'.logicalDim ∧
        0 < C'.xDist ∧ C'.zDist = 2 ∧ 0 < ρ' ∧ IsQuantumLTC C' ρ') ∧
    (∃ (Q'' C_X'' C_Z'' : Type)
        (_ : Fintype Q'') (_ : Fintype C_X'') (_ : Fintype C_Z'')
        (_ : DecidableEq Q'') (_ : DecidableEq C_X'')
        (C'' : CSSCode Q'' C_X'' C_Z'') (ρ'' : ℝ),
        C''.Commutes ∧ 0 < Fintype.card Q'' ∧ 0 < C''.logicalDim ∧
        0 < C''.dist ∧ 0 < ρ'' ∧ IsQuantumLTC C'' ρ'') := by
  have hc₁ : (0 : ℝ) < 1 / 4 := by norm_num
  have hc₁₂ : (1 / 4 : ℝ) ≤ 1 := by norm_num
  have hX_lo : (1 / 4 : ℝ) * (Fintype.card (Fin 4) : ℝ) ≤ (Fintype.card (Fin 1) : ℝ) := by
    norm_num
  have hX_hi : (Fintype.card (Fin 1) : ℝ) ≤ (1 : ℝ) * (Fintype.card (Fin 4) : ℝ) := by
    norm_num
  have hρ0 : (0 : ℝ) ≤ 2 := by norm_num
  have hρ_cap : (2 : ℝ) ≤
      min (2 * (Fintype.card (Fin 4) : ℝ) / (Fintype.card (Fin 1) : ℝ))
          (2 * (Fintype.card (Fin 4) : ℝ) / (Fintype.card (Fin 1) : ℝ)) := by
    norm_num
  constructor
  · obtain ⟨aN_lo, _, aK_lo, _, aDX_lo, _, aRho, _, haN, _, haK, _, haDX, _, haRho, hthm⟩ :=
      genDBthm.{0} hc₁ hc₁₂
    obtain ⟨Q', C_X', C_Z', i1, i2, i3, i4, i5, _, _, _, C',
      hC', hN_lo, _, hK_lo, _, hDX_lo, _, hDZ, _, _, hQ'⟩ :=
      hthm (Fin 4) (Fin 1) (Fin 1) fourTwoTwoCSS 2 2
        fourTwoTwoCSS_commutes hX_lo hX_hi hX_lo hX_hi hρ0 hρ_cap
        isQuantumLTC_fourTwoTwoCSS_two (by decide)
    have hN_pos : 0 < Fintype.card Q' := by
      have : (0 : ℝ) < (Fintype.card Q' : ℝ) :=
        lt_of_lt_of_le (by positivity) hN_lo
      exact_mod_cast this
    have hK_pos : 0 < C'.logicalDim := by
      rw [logicalDim_fourTwoTwoCSS] at hK_lo
      have : (0 : ℝ) < (C'.logicalDim : ℝ) :=
        lt_of_lt_of_le (by positivity) hK_lo
      exact_mod_cast this
    have hDX_pos : 0 < C'.xDist := by
      rw [dist_fourTwoTwoCSS.1] at hDX_lo
      have : (0 : ℝ) < (C'.xDist : ℝ) :=
        lt_of_lt_of_le (by positivity) hDX_lo
      exact_mod_cast this
    rw [dist_fourTwoTwoCSS.2] at hDZ
    exact ⟨Q', C_X', C_Z', i1, i2, i3, i4, i5, C', aRho * (2 / (2 : ℕ)),
      hC', hN_pos, hK_pos, hDX_pos, hDZ, by positivity, hQ'⟩
  · obtain ⟨bN_lo, _, bK_lo, _, bD_lo, _, bRho, _, hbN, _, hbK, _, hbD, _, hbRho, hcor⟩ :=
      cor_iterated_distance_balancing.{0} hc₁ hc₁₂
    obtain ⟨Q'', C_X'', C_Z'', j1, j2, j3, j4, j5, _, _, _, C'',
      hC'', hN_lo, _, hK_lo, _, hD_lo, _, _, _, hQ''⟩ :=
      hcor (Fin 4) (Fin 1) (Fin 1) fourTwoTwoCSS 2 2
        fourTwoTwoCSS_commutes hX_lo hX_hi hX_lo hX_hi hρ0 hρ_cap
        isQuantumLTC_fourTwoTwoCSS_two (by decide)
    have hN_pos : 0 < Fintype.card Q'' := by
      have : (0 : ℝ) < (Fintype.card Q'' : ℝ) :=
        lt_of_lt_of_le (by positivity) hN_lo
      exact_mod_cast this
    have hK_pos : 0 < C''.logicalDim := by
      rw [logicalDim_fourTwoTwoCSS] at hK_lo
      have : (0 : ℝ) < (C''.logicalDim : ℝ) :=
        lt_of_lt_of_le (by positivity) hK_lo
      exact_mod_cast this
    have hdist4 : fourTwoTwoCSS.dist = 2 := by
      rw [CSSCode.dist_def, dist_fourTwoTwoCSS.1, dist_fourTwoTwoCSS.2, min_self]
    have hD_pos : 0 < C''.dist := by
      rw [hdist4] at hD_lo
      have : (0 : ℝ) < (C''.dist : ℝ) :=
        lt_of_lt_of_le (by positivity) hD_lo
      exact_mod_cast this
    exact ⟨Q'', C_X'', C_Z'', j1, j2, j3, j4, j5, C'', bRho * (2 / ((2 : ℕ) : ℝ) ^ 2),
      hC'', hN_pos, hK_pos, hD_pos, by positivity, hQ''⟩

end NonVacuity

end Papers.arxiv_2305_00689

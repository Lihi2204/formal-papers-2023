module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Wang, Huishuai Zhang, Zhi-Ming Ma,
   Wei Chen, "Convergence of AdaGrad for Non-convex Objectives: Simple Proofs and Relaxed
   Assumptions", arXiv:2305.18471 (v1), https://arxiv.org/abs/2305.18471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18471.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2305_18471.DivergenceNormGrid

/-!
# Certified AdaGrad-Norm Divergence Counterexample (Theorem 5)

Constructs the certified 2D `C²` glide-symmetric exponential objective satisfying
`IsLowerBoundedBy 0` and `IsL0L1Smooth 0 1` on `ℝ²` along the AdaGrad-Norm trajectory
(`r = 29 / 11`, `η₀ = 9 * √5 / 2`, direction `(3 / 5, 4 / 5)`), and lifts it to arbitrary
dimension `d ≥ 2`, smoothness parameters `L₀ ≥ 0`, `L₁ > 0`, learning rate
`η > 9 * √5 / (2 * L₁)`, and arbitrary positive initial conditioner `ν₀ > 0`.
-/

public section

namespace Papers.arxiv_2305_18471

open Filter
open scoped BigOperators

private noncomputable def normEta0 : ℝ := 9 * Real.sqrt 5 / 2
private noncomputable def normR : ℝ := 29 / 11
private noncomputable def normCth : ℝ := 3 / 5
private noncomputable def normSth : ℝ := 4 / 5
private noncomputable def normA : ℝ := 270 / 29
private noncomputable def normS : ℝ := 162 / 29
private noncomputable def normT0 : ℝ := 108 / 29
private noncomputable def normHs : ℝ := 27 / 58
private noncomputable def normHt : ℝ := 3 / 4
private noncomputable def normB : ℝ := 12341 / 38400
private noncomputable def normCdrift : ℝ := Real.log (29 / 11) / (162 / 29)

private noncomputable def normVbase : Fin 12 → Fin 29 → ℝ := fun i j ↦
  (((normVint.getD i.1 #[]).getD j.1 0 : ℤ) : ℝ) / 256000

private noncomputable def normGsConst : ℝ :=
  (1 / normHs) * splineSum2D
    (glideCoeff 12 14 (normB * normHt) normVbase)
    b3d b3 0 (-normT0 / normHt)

private noncomputable def normGtBase : ℝ :=
  (1 / normHt) * splineSum2D
    (glideCoeff 12 14 (normB * normHt) normVbase)
    b3 b3d 0 (-normT0 / normHt)

private noncomputable def normDelta : ℝ :=
  ((4 / 3 : ℝ) * (normCdrift + normGsConst) - normGtBase) / (3584 / 7569 : ℝ)

private noncomputable def normVtab : Fin 12 → Fin 29 → ℝ := fun i j ↦
  normVbase i j + if i.1 = 0 ∧ j.1 = 10 then normDelta else 0

private theorem normSum4_Icc (a b : ℤ) (h : b = a + 3) (f : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc a b, f k = f a + f (a + 1) + f (a + 2) + f (a + 3) := by
  subst h
  have hset : Finset.Icc a (a + 3) = {a, a + 1, a + 2, a + 3} := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  ring

private theorem glideCoeff_normBase (i j : ℤ) (hj : |j| ≤ 14) :
    glideCoeff 12 14 (normB * normHt) normVbase i j =
      ((gcoeffInt 12 14 61705 normVint i j : ℤ) : ℝ) / 256000 := by
  rw [glideCoeff_def, gcoeffInt_eq (by decide : 0 < 12)]
  have hj' : |j| ≤ ((14 : ℕ) : ℤ) := hj
  have h12 : 0 < 12 := by decide
  simp only [hj', h12, ↓reduceDIte, ↓reduceIte]
  by_cases hE : Even (i / ((12 : ℕ) : ℤ))
  · simp [normVbase]
  · simp [normVbase]

private theorem normRow_q_sum (p v0 v1 v2 v3 : ℤ)
    (h0 : gcoeffInt 12 14 61705 normVint p (-6) = v0)
    (h1 : gcoeffInt 12 14 61705 normVint p (-5) = v1)
    (h2 : gcoeffInt 12 14 61705 normVint p (-4) = v2)
    (h3 : gcoeffInt 12 14 61705 normVint p (-3) = v3)
    (c ψ0 ψ1 ψ2 ψ3 : ℝ) (ψ : ℝ → ℝ)
    (hw0 : ψ (-normT0 / normHt - ((-6 : ℤ) : ℝ)) = ψ0)
    (hw1 : ψ (-normT0 / normHt - ((-5 : ℤ) : ℝ)) = ψ1)
    (hw2 : ψ (-normT0 / normHt - ((-4 : ℤ) : ℝ)) = ψ2)
    (hw3 : ψ (-normT0 / normHt - ((-3 : ℤ) : ℝ)) = ψ3) :
    ∑ q ∈ Finset.Icc (-6 : ℤ) (-3),
        ((gcoeffInt 12 14 61705 normVint p q : ℤ) : ℝ) / 256000 * c *
          ψ (-normT0 / normHt - q) =
      (((v0 : ℝ) * ψ0 + (v1 : ℝ) * ψ1 + (v2 : ℝ) * ψ2 + (v3 : ℝ) * ψ3) / 256000) * c := by
  rw [normSum4_Icc (-6) (-3) rfl]
  have ha0 : (-6 : ℤ) + 1 = -5 := rfl
  have ha1 : (-6 : ℤ) + 2 = -4 := rfl
  have ha2 : (-6 : ℤ) + 3 = -3 := rfl
  rw [ha0, ha1, ha2, h0, h1, h2, h3, hw0, hw1, hw2, hw3]
  ring

private theorem normBase_vals :
    normGsConst = (-317023913 / 1089936000 : ℝ) ∧
    normGtBase = (-151564399 / 968832000 : ℝ) := by
  have hb3_0 := b3_pieces_of_mem_Icc (ξ := 0) le_rfl zero_le_one
  have hb3d_0 := b3d_pieces_of_mem_Icc (ξ := 0) le_rfl zero_le_one
  have hb3_t := b3_pieces_of_mem_Icc (ξ := 1 / 29) (by norm_num) (by norm_num)
  have hb3d_t := b3d_pieces_of_mem_Icc (ξ := 1 / 29) (by norm_num) (by norm_num)
  let cB := glideCoeff 12 14 (normB * normHt) normVbase
  have hIcc1 : Finset.Icc ((0 : ℤ) - 1) (0 + 2) = Finset.Icc (-1 : ℤ) 2 := rfl
  have hIcc2 : Finset.Icc ((-5 : ℤ) - 1) (-5 + 2) = Finset.Icc (-6 : ℤ) (-3) := rfl
  have hgs_sp : splineSum2D cB b3d b3 0 (-normT0 / normHt) =
      ∑ p ∈ Finset.Icc (-1 : ℤ) 2, ∑ q ∈ Finset.Icc (-6 : ℤ) (-3),
        cB p q * b3d (0 - p) * b3 (-normT0 / normHt - q) := by
    have hs := splineSum2D_eq_cell cB (fun _ hx ↦ b3d_eq_zero_of_abs_ge_two hx)
      (fun _ hx ↦ b3_eq_zero_of_abs_ge_two hx) (ks := 0) (lt := -5)
      (x := 0) (y := -normT0 / normHt)
      (by norm_num) (by norm_num) (by dsimp [normT0, normHt]; norm_num)
      (by dsimp [normT0, normHt]; norm_num)
    rw [hs, hIcc1]; simp_rw [hIcc2]
  have hgt_sp : splineSum2D cB b3 b3d 0 (-normT0 / normHt) =
      ∑ p ∈ Finset.Icc (-1 : ℤ) 2, ∑ q ∈ Finset.Icc (-6 : ℤ) (-3),
        cB p q * b3 (0 - p) * b3d (-normT0 / normHt - q) := by
    have hs := splineSum2D_eq_cell cB (fun _ hx ↦ b3_eq_zero_of_abs_ge_two hx)
      (fun _ hx ↦ b3d_eq_zero_of_abs_ge_two hx) (ks := 0) (lt := -5)
      (x := 0) (y := -normT0 / normHt)
      (by norm_num) (by norm_num) (by dsimp [normT0, normHt]; norm_num)
      (by dsimp [normT0, normHt]; norm_num)
    rw [hs, hIcc1]; simp_rw [hIcc2]
  have hcongr1 :
      ∑ p ∈ Finset.Icc (-1 : ℤ) 2, ∑ q ∈ Finset.Icc (-6 : ℤ) (-3),
        cB p q * b3d (0 - p) * b3 (-normT0 / normHt - q) =
      ∑ p ∈ Finset.Icc (-1 : ℤ) 2, ∑ q ∈ Finset.Icc (-6 : ℤ) (-3),
        ((gcoeffInt 12 14 61705 normVint p q : ℤ) : ℝ) / 256000 * b3d (0 - p) *
          b3 (-normT0 / normHt - q) := by
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_Icc] at hq
    dsimp only [cB]
    rw [glideCoeff_normBase p q (abs_le.mpr ⟨by omega, by omega⟩)]
  have hcongr2 :
      ∑ p ∈ Finset.Icc (-1 : ℤ) 2, ∑ q ∈ Finset.Icc (-6 : ℤ) (-3),
        cB p q * b3 (0 - p) * b3d (-normT0 / normHt - q) =
      ∑ p ∈ Finset.Icc (-1 : ℤ) 2, ∑ q ∈ Finset.Icc (-6 : ℤ) (-3),
        ((gcoeffInt 12 14 61705 normVint p q : ℤ) : ℝ) / 256000 * b3 (0 - p) *
          b3d (-normT0 / normHt - q) := by
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_Icc] at hq
    dsimp only [cB]
    rw [glideCoeff_normBase p q (abs_le.mpr ⟨by omega, by omega⟩)]
  have hb3t0 : b3 (-normT0 / normHt - ((-6 : ℤ) : ℝ)) = (1 - 1 / 29) ^ 3 / 6 := by
    rw [show -normT0 / normHt - ((-6 : ℤ) : ℝ) = 1 / 29 + 1 by
      dsimp [normT0, normHt]; norm_num]
    exact hb3_t.1
  have hb3t1 : b3 (-normT0 / normHt - ((-5 : ℤ) : ℝ)) =
      (4 - 6 * (1 / 29) ^ 2 + 3 * (1 / 29) ^ 3) / 6 := by
    rw [show -normT0 / normHt - ((-5 : ℤ) : ℝ) = 1 / 29 by
      dsimp [normT0, normHt]; norm_num]
    exact hb3_t.2.1
  have hb3t2 : b3 (-normT0 / normHt - ((-4 : ℤ) : ℝ)) =
      (1 + 3 * (1 / 29) + 3 * (1 / 29) ^ 2 - 3 * (1 / 29) ^ 3) / 6 := by
    rw [show -normT0 / normHt - ((-4 : ℤ) : ℝ) = 1 / 29 - 1 by
      dsimp [normT0, normHt]; norm_num]
    exact hb3_t.2.2.1
  have hb3t3 : b3 (-normT0 / normHt - ((-3 : ℤ) : ℝ)) = (1 / 29) ^ 3 / 6 := by
    rw [show -normT0 / normHt - ((-3 : ℤ) : ℝ) = 1 / 29 - 2 by
      dsimp [normT0, normHt]; norm_num]
    exact hb3_t.2.2.2
  have hb3dt0 : b3d (-normT0 / normHt - ((-6 : ℤ) : ℝ)) = -(1 - 1 / 29) ^ 2 / 2 := by
    rw [show -normT0 / normHt - ((-6 : ℤ) : ℝ) = 1 / 29 + 1 by
      dsimp [normT0, normHt]; norm_num]
    exact hb3d_t.1
  have hb3dt1 : b3d (-normT0 / normHt - ((-5 : ℤ) : ℝ)) =
      (-4 * (1 / 29) + 3 * (1 / 29) ^ 2) / 2 := by
    rw [show -normT0 / normHt - ((-5 : ℤ) : ℝ) = 1 / 29 by
      dsimp [normT0, normHt]; norm_num]
    exact hb3d_t.2.1
  have hb3dt2 : b3d (-normT0 / normHt - ((-4 : ℤ) : ℝ)) =
      (1 + 2 * (1 / 29) - 3 * (1 / 29) ^ 2) / 2 := by
    rw [show -normT0 / normHt - ((-4 : ℤ) : ℝ) = 1 / 29 - 1 by
      dsimp [normT0, normHt]; norm_num]
    exact hb3d_t.2.2.1
  have hb3dt3 : b3d (-normT0 / normHt - ((-3 : ℤ) : ℝ)) = (1 / 29) ^ 2 / 2 := by
    rw [show -normT0 / normHt - ((-3 : ℤ) : ℝ) = 1 / 29 - 2 by
      dsimp [normT0, normHt]; norm_num]
    exact hb3d_t.2.2.2
  have hs_m1 : b3d (0 - ((-1 : ℤ) : ℝ)) = -1 / 2 := by
    rw [show (0 : ℝ) - ((-1 : ℤ) : ℝ) = 0 + 1 by norm_num]; linarith [hb3d_0.1]
  have hs_0 : b3d (0 - ((0 : ℤ) : ℝ)) = 0 := by
    rw [show (0 : ℝ) - ((0 : ℤ) : ℝ) = 0 by norm_num]; linarith [hb3d_0.2.1]
  have hs_1 : b3d (0 - ((1 : ℤ) : ℝ)) = 1 / 2 := by
    rw [show (0 : ℝ) - ((1 : ℤ) : ℝ) = 0 - 1 by norm_num]; linarith [hb3d_0.2.2.1]
  have hs_2 : b3d (0 - ((2 : ℤ) : ℝ)) = 0 := by
    rw [show (0 : ℝ) - ((2 : ℤ) : ℝ) = 0 - 2 by norm_num, hb3d_0.2.2.2]; norm_num
  have ht_m1 : b3 (0 - ((-1 : ℤ) : ℝ)) = 1 / 6 := by
    rw [show (0 : ℝ) - ((-1 : ℤ) : ℝ) = 0 + 1 by norm_num]; linarith [hb3_0.1]
  have ht_0 : b3 (0 - ((0 : ℤ) : ℝ)) = 2 / 3 := by
    rw [show (0 : ℝ) - ((0 : ℤ) : ℝ) = 0 by norm_num]; linarith [hb3_0.2.1]
  have ht_1 : b3 (0 - ((1 : ℤ) : ℝ)) = 1 / 6 := by
    rw [show (0 : ℝ) - ((1 : ℤ) : ℝ) = 0 - 1 by norm_num]; linarith [hb3_0.2.2.1]
  have ht_2 : b3 (0 - ((2 : ℤ) : ℝ)) = 0 := by
    rw [show (0 : ℝ) - ((2 : ℤ) : ℝ) = 0 - 2 by norm_num, hb3_0.2.2.2]; norm_num
  constructor
  · dsimp only [normGsConst]
    change (1 / normHs) * splineSum2D cB b3d b3 0 (-normT0 / normHt) = _
    rw [hgs_sp, hcongr1, normSum4_Icc (-1) 2 rfl]
    have r_m1 := normRow_q_sum (-1) 257863 228390 188233 127156 rfl rfl rfl rfl
      (b3d (0 - ((-1 : ℤ) : ℝ))) _ _ _ _ b3 hb3t0 hb3t1 hb3t2 hb3t3
    have r_0 := normRow_q_sum 0 217503 190217 158610 109001 rfl rfl rfl rfl
      (b3d (0 - ((0 : ℤ) : ℝ))) _ _ _ _ b3 hb3t0 hb3t1 hb3t2 hb3t3
    have r_1 := normRow_q_sum 1 183666 156965 130438 91929 rfl rfl rfl rfl
      (b3d (0 - ((1 : ℤ) : ℝ))) _ _ _ _ b3 hb3t0 hb3t1 hb3t2 hb3t3
    have r_2 := normRow_q_sum 2 156385 128663 105699 76263 rfl rfl rfl rfl
      (b3d (0 - ((2 : ℤ) : ℝ))) _ _ _ _ b3 hb3t0 hb3t1 hb3t2 hb3t3
    have h0' : (-1 : ℤ) + 1 = 0 := rfl
    have h1' : (-1 : ℤ) + 2 = 1 := rfl
    have h2' : (-1 : ℤ) + 3 = 2 := rfl
    rw [h0', h1', h2', r_m1, r_0, r_1, r_2, hs_m1, hs_0, hs_1, hs_2]
    dsimp [normHs]; norm_num
  · dsimp only [normGtBase]
    change (1 / normHt) * splineSum2D cB b3 b3d 0 (-normT0 / normHt) = _
    rw [hgt_sp, hcongr2, normSum4_Icc (-1) 2 rfl]
    have r_m1 := normRow_q_sum (-1) 257863 228390 188233 127156 rfl rfl rfl rfl
      (b3 (0 - ((-1 : ℤ) : ℝ))) _ _ _ _ b3d hb3dt0 hb3dt1 hb3dt2 hb3dt3
    have r_0 := normRow_q_sum 0 217503 190217 158610 109001 rfl rfl rfl rfl
      (b3 (0 - ((0 : ℤ) : ℝ))) _ _ _ _ b3d hb3dt0 hb3dt1 hb3dt2 hb3dt3
    have r_1 := normRow_q_sum 1 183666 156965 130438 91929 rfl rfl rfl rfl
      (b3 (0 - ((1 : ℤ) : ℝ))) _ _ _ _ b3d hb3dt0 hb3dt1 hb3dt2 hb3dt3
    have r_2 := normRow_q_sum 2 156385 128663 105699 76263 rfl rfl rfl rfl
      (b3 (0 - ((2 : ℤ) : ℝ))) _ _ _ _ b3d hb3dt0 hb3dt1 hb3dt2 hb3dt3
    have h0' : (-1 : ℤ) + 1 = 0 := rfl
    have h1' : (-1 : ℤ) + 2 = 1 := rfl
    have h2' : (-1 : ℤ) + 3 = 2 := rfl
    rw [h0', h1', h2', r_m1, r_0, r_1, r_2, ht_m1, ht_0, ht_1, ht_2]
    dsimp [normHt]; norm_num

private theorem norm_delta_abs_le : |normDelta * 256000| ≤ 1 := by
  have hlog := abs_le.mp abs_log_29_div_11_sub_le
  have hbase := normBase_vals
  dsimp only [normDelta, normCdrift]
  rw [hbase.1, hbase.2, abs_le]
  constructor <;> linarith

private theorem normInit_vals :
    glideUs 12 14 normHs normHt normCdrift normB normVtab 0 (-normT0) =
      normCdrift + normGsConst ∧
    glideUt 12 14 normHs normHt normB normVtab 0 (-normT0) =
      (4 / 3 : ℝ) * (normCdrift + normGsConst) ∧
    normCdrift + normGsConst < 0 := by
  have hb3_0 := b3_pieces_of_mem_Icc (ξ := 0) le_rfl zero_le_one
  have hb3d_0 := b3d_pieces_of_mem_Icc (ξ := 0) le_rfl zero_le_one
  have hb3d_t := b3d_pieces_of_mem_Icc (ξ := 1 / 29) (by norm_num) (by norm_num)
  have hcoeff : ∀ p ∈ Finset.Icc (-1 : ℤ) 2, ∀ q ∈ Finset.Icc (-6 : ℤ) (-3),
      glideCoeff 12 14 (normB * normHt) normVtab p q =
        glideCoeff 12 14 (normB * normHt) normVbase p q +
          if p = 0 ∧ q = -4 then normDelta else 0 := by
    intro p hp q hq
    rw [Finset.mem_Icc] at hp hq
    have hq_le : |q| ≤ ((14 : ℕ) : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have h12 : 0 < 12 := by decide
    rw [glideCoeff_def, glideCoeff_def]
    simp only [hq_le, h12, ↓reduceDIte]
    dsimp only [normVtab]
    have hcond : ((p % ((12 : ℕ) : ℤ)).toNat = 0 ∧
        ((if Even (p / ((12 : ℕ) : ℤ)) then q else -q) + ((14 : ℕ) : ℤ)).toNat = 10) ↔
        (p = 0 ∧ q = -4) := by
      have hp_cases : p = -1 ∨ p = 0 ∨ p = 1 ∨ p = 2 := by omega
      rcases hp_cases with rfl | rfl | rfl | rfl
      · constructor
        · intro ⟨h1, _⟩; exact absurd h1 (by decide)
        · intro ⟨h1, _⟩; omega
      · have hE : Even ((0 : ℤ) / ((12 : ℕ) : ℤ)) := by decide
        have hm : ((0 : ℤ) % ((12 : ℕ) : ℤ)).toNat = 0 := by decide
        simp only [hE, ↓reduceIte, hm, true_and]
        constructor <;> intro h <;> omega
      · constructor
        · intro ⟨h1, _⟩; exact absurd h1 (by decide)
        · intro ⟨h1, _⟩; omega
      · constructor
        · intro ⟨h1, _⟩; exact absurd h1 (by decide)
        · intro ⟨h1, _⟩; omega
    simp only [hcond]
  have hIcc1 : Finset.Icc ((0 : ℤ) - 1) (0 + 2) = Finset.Icc (-1 : ℤ) 2 := rfl
  have hIcc2 : Finset.Icc ((-5 : ℤ) - 1) (-5 + 2) = Finset.Icc (-6 : ℤ) (-3) := rfl
  have hgs : glideUs 12 14 normHs normHt normCdrift normB normVtab 0 (-normT0) =
      normCdrift + normGsConst := by
    rw [glideUs_def, normGsConst, zero_div]
    let cT := glideCoeff 12 14 (normB * normHt) normVtab
    let cB := glideCoeff 12 14 (normB * normHt) normVbase
    have hsT := splineSum2D_eq_cell cT (fun _ hx ↦ b3d_eq_zero_of_abs_ge_two hx)
      (fun _ hx ↦ b3_eq_zero_of_abs_ge_two hx) (ks := 0) (lt := -5)
      (x := 0) (y := -normT0 / normHt)
      (by norm_num) (by norm_num) (by dsimp [normT0, normHt]; norm_num)
      (by dsimp [normT0, normHt]; norm_num)
    have hsB := splineSum2D_eq_cell cB (fun _ hx ↦ b3d_eq_zero_of_abs_ge_two hx)
      (fun _ hx ↦ b3_eq_zero_of_abs_ge_two hx) (ks := 0) (lt := -5)
      (x := 0) (y := -normT0 / normHt)
      (by norm_num) (by norm_num) (by dsimp [normT0, normHt]; norm_num)
      (by dsimp [normT0, normHt]; norm_num)
    change normCdrift + 1 / normHs * splineSum2D cT b3d b3 0 (-normT0 / normHt) =
      normCdrift + 1 / normHs * splineSum2D cB b3d b3 0 (-normT0 / normHt)
    rw [hsT, hsB, hIcc1]; simp_rw [hIcc2]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
    dsimp only [cT, cB]
    rw [hcoeff p hp q hq]
    by_cases hp0 : p = 0
    · subst hp0
      have hb0 : b3d (0 - ((0 : ℤ) : ℝ)) = 0 := by
        rw [show (0 : ℝ) - ((0 : ℤ) : ℝ) = 0 by norm_num]; linarith [hb3d_0.2.1]
      rw [hb0, mul_zero, zero_mul, mul_zero, zero_mul]
    · simp [hp0]
  have hgt : glideUt 12 14 normHs normHt normB normVtab 0 (-normT0) =
      (4 / 3 : ℝ) * (normCdrift + normGsConst) := by
    rw [glideUt_def, zero_div]
    let cT := glideCoeff 12 14 (normB * normHt) normVtab
    let cB := glideCoeff 12 14 (normB * normHt) normVbase
    have hsT := splineSum2D_eq_cell cT (fun _ hx ↦ b3_eq_zero_of_abs_ge_two hx)
      (fun _ hx ↦ b3d_eq_zero_of_abs_ge_two hx) (ks := 0) (lt := -5)
      (x := 0) (y := -normT0 / normHt)
      (by norm_num) (by norm_num) (by dsimp [normT0, normHt]; norm_num)
      (by dsimp [normT0, normHt]; norm_num)
    change 1 / normHt * splineSum2D cT b3 b3d 0 (-normT0 / normHt) = _
    rw [hsT, hIcc1]; simp_rw [hIcc2]
    have hsp_split :
        ∑ p ∈ Finset.Icc (-1 : ℤ) 2, ∑ q ∈ Finset.Icc (-6 : ℤ) (-3),
          cT p q * b3 (0 - p) * b3d (-normT0 / normHt - q) =
        (∑ p ∈ Finset.Icc (-1 : ℤ) 2, ∑ q ∈ Finset.Icc (-6 : ℤ) (-3),
          cB p q * b3 (0 - p) * b3d (-normT0 / normHt - q)) +
        normDelta * b3 (0 - ((0 : ℤ) : ℝ)) *
          b3d (-normT0 / normHt - ((-4 : ℤ) : ℝ)) := by
      have hcon :
          ∑ p ∈ Finset.Icc (-1 : ℤ) 2, ∑ q ∈ Finset.Icc (-6 : ℤ) (-3),
            cT p q * b3 (0 - p) * b3d (-normT0 / normHt - q) =
          ∑ p ∈ Finset.Icc (-1 : ℤ) 2, ∑ q ∈ Finset.Icc (-6 : ℤ) (-3),
            (cB p q * b3 (0 - p) * b3d (-normT0 / normHt - q) +
              (if p = 0 ∧ q = -4 then normDelta else 0) * b3 (0 - p) *
                b3d (-normT0 / normHt - q)) := by
        refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
        dsimp only [cT, cB]; rw [hcoeff p hp q hq]; ring
      rw [hcon]
      simp_rw [Finset.sum_add_distrib]
      have hzero_p : ∀ p ∈ Finset.Icc (-1 : ℤ) 2, p ≠ 0 →
          ∑ q ∈ Finset.Icc (-6 : ℤ) (-3),
            (if p = 0 ∧ q = -4 then normDelta else 0) * b3 (0 - p) *
              b3d (-normT0 / normHt - q) = 0 := by
        intro p _ hp0
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        simp [hp0]
      have hsum_d :
          ∑ p ∈ Finset.Icc (-1 : ℤ) 2, ∑ q ∈ Finset.Icc (-6 : ℤ) (-3),
            (if p = 0 ∧ q = -4 then normDelta else 0) * b3 (0 - p) *
              b3d (-normT0 / normHt - q) =
          normDelta * b3 (0 - ((0 : ℤ) : ℝ)) *
            b3d (-normT0 / normHt - ((-4 : ℤ) : ℝ)) := by
        rw [Finset.sum_eq_single (0 : ℤ) (fun p hp hp0 ↦ hzero_p p hp hp0)
          (fun h0 ↦ absurd (by decide : (0 : ℤ) ∈ Finset.Icc (-1 : ℤ) 2) h0)]
        rw [Finset.sum_eq_single (-4 : ℤ) (fun q _ hq4 ↦ by simp [hq4])
          (fun h4 ↦ absurd (by decide : (-4 : ℤ) ∈ Finset.Icc (-6 : ℤ) (-3)) h4)]
        simp
      rw [hsum_d]
    have hbase_sp : (1 / normHt) *
        (∑ p ∈ Finset.Icc (-1 : ℤ) 2, ∑ q ∈ Finset.Icc (-6 : ℤ) (-3),
          cB p q * b3 (0 - p) * b3d (-normT0 / normHt - q)) = normGtBase := by
      dsimp only [normGtBase]
      have hsB := splineSum2D_eq_cell cB (fun _ hx ↦ b3_eq_zero_of_abs_ge_two hx)
        (fun _ hx ↦ b3d_eq_zero_of_abs_ge_two hx) (ks := 0) (lt := -5)
        (x := 0) (y := -normT0 / normHt)
        (by norm_num) (by norm_num) (by dsimp [normT0, normHt]; norm_num)
        (by dsimp [normT0, normHt]; norm_num)
      change _ = 1 / normHt * splineSum2D cB b3 b3d 0 (-normT0 / normHt)
      rw [hsB, hIcc1]; simp_rw [hIcc2]
    have hw04 : (1 / normHt) * (b3 (0 - ((0 : ℤ) : ℝ)) *
        b3d (-normT0 / normHt - ((-4 : ℤ) : ℝ))) = (3584 / 7569 : ℝ) := by
      have hb0 : b3 (0 - ((0 : ℤ) : ℝ)) = 2 / 3 := by
        rw [show (0 : ℝ) - ((0 : ℤ) : ℝ) = 0 by norm_num]; linarith [hb3_0.2.1]
      have hbt : b3d (-normT0 / normHt - ((-4 : ℤ) : ℝ)) =
          (1 + 2 * (1 / 29 : ℝ) - 3 * (1 / 29 : ℝ) ^ 2) / 2 := by
        rw [show -normT0 / normHt - ((-4 : ℤ) : ℝ) = 1 / 29 - 1 by
          dsimp [normT0, normHt]; norm_num]
        exact hb3d_t.2.2.1
      rw [hb0, hbt]
      dsimp [normHt]; norm_num
    rw [hsp_split, mul_add, hbase_sp]
    have hterm : (1 / normHt) * (normDelta * b3 (0 - ((0 : ℤ) : ℝ)) *
        b3d (-normT0 / normHt - ((-4 : ℤ) : ℝ))) =
        normDelta * ((3584 / 7569 : ℝ)) := by
      rw [← hw04]; ring
    rw [hterm]
    dsimp [normDelta]; ring
  have hneg : normCdrift + normGsConst < 0 := by
    have hlog := abs_le.mp abs_log_29_div_11_sub_le
    rw [normBase_vals.1]
    dsimp [normCdrift]
    linarith
  exact ⟨hgs, hgt, hneg⟩

private theorem normBase_counterexample :
    let P₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -normT0]
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsLowerBoundedBy 0 f ∧ IsL0L1Smooth 0 1 f ∧
        DivergesGradNorm f (detAdaGradNormIter f normEta0 P₁ 1) := by
  intro P₁
  obtain ⟨hgs0, hgt0, hneg0⟩ := normInit_vals
  set a : ℝ := -(normCdrift + normGsConst) / (3 / 5 : ℝ)
  have ha : 0 < a := by dsimp [a]; linarith
  have hinit_g : glideUs 12 14 normHs normHt normCdrift normB normVtab 0 (-normT0) =
      -a * normCth ∧
      glideUt 12 14 normHs normHt normB normVtab 0 (-normT0) = -a * normSth := by
    rw [hgs0, hgt0]; dsimp [a, normCth, normSth]
    constructor <;> ring
  have hc2s2 : normCth ^ 2 + normSth ^ 2 = 1 := by
    dsimp [normCth, normSth]; norm_num
  have hsq : Real.sqrt (normR ^ 2 - 1) = 12 * Real.sqrt 5 / 11 := by
    have hid : normR ^ 2 - 1 = (12 * Real.sqrt 5 / 11) ^ 2 := by
      dsimp [normR]
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hid, Real.sqrt_sq (by positivity)]
  have hA : normEta0 * Real.sqrt (normR ^ 2 - 1) / normR = 270 / 29 := by
    rw [hsq]
    calc normEta0 * (12 * Real.sqrt 5 / 11) / normR
        = (9 * (Real.sqrt 5 ^ 2) * 12) / (2 * 11 * (29 / 11)) := by
          dsimp [normEta0, normR]; ring
      _ = 270 / 29 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hS : normS = (normEta0 * Real.sqrt (normR ^ 2 - 1) / normR) * normCth := by
    rw [hA]; dsimp [normS, normCth]; norm_num
  have ht0 : 2 * normT0 = (normEta0 * Real.sqrt (normR ^ 2 - 1) / normR) * normSth := by
    rw [hA]; dsimp [normT0, normSth]; norm_num
  have hglide : ∀ s t,
      glideU 12 14 normHs normHt normCdrift normB normVtab (s + normS) (-t) =
        glideU 12 14 normHs normHt normCdrift normB normVtab s t + Real.log normR :=
    fun s t ↦ glideU_glide (Mh := 12) (N0 := 14) (by decide) (hs := normHs) (ht := normHt)
      (by dsimp [normHs]; norm_num) (S := normS)
      (by dsimp [normS, normHs]; norm_num)
      (by dsimp [normCdrift, normS, normR]; norm_num) normVtab s t
  have hdiv := divergesGradNorm_glide_norm (r := normR) (η₀ := normEta0) (S := normS)
    (t₀ := normT0) (a := a) (c_th := normCth) (s_th := normSth)
    (by dsimp [normR]; norm_num) (by dsimp [normEta0]; positivity) ha hc2s2 hS ht0
    (hasGradientAt_glideU 12 14 (by dsimp [normHs]; norm_num) (by dsimp [normHt]; norm_num)
      normVtab)
    hglide hinit_g
  dsimp only at hdiv
  set C : ℝ := Real.sqrt (normR ^ 2 - 1) /
    (a * Real.exp (glideU 12 14 normHs normHt normCdrift normB normVtab 0 (-normT0)))
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦
    C * Real.exp (glideU 12 14 normHs normHt normCdrift normB normVtab (w.ofLp 0) (w.ofLp 1))
  have hC : 0 ≤ C := by
    dsimp [C]
    have hr2 : 0 < normR ^ 2 - 1 := by dsimp [normR]; norm_num
    positivity
  let g := fun z : EuclideanSpace ℝ (Fin 2) ↦
    (C * Real.exp (glideU 12 14 normHs normHt normCdrift normB normVtab (z.ofLp 0) (z.ofLp 1))) •
      WithLp.toLp 2
        ![glideUs 12 14 normHs normHt normCdrift normB normVtab (z.ofLp 0) (z.ofLp 1),
          glideUt 12 14 normHs normHt normB normVtab (z.ofLp 0) (z.ofLp 1)]
  have hderiv : ∀ w, HasGradientAt f (g w) w ∧
      HasFDerivAt g (glideExpHessian 12 14 normHs normHt normCdrift normB C normVtab w) w :=
    fun w ↦ hasFDerivAt_exp_glideGrad 12 14 (by dsimp [normHs]; norm_num)
      (by dsimp [normHt]; norm_num) normVtab w
  have hSV : normSpec.S_V = 256000 := rfl
  have hDg : normSpec.D_geom = 729 := rfl
  have hks_v : normSpec.k_s = 1566 := rfl
  have hkt_v : normSpec.k_t = 972 := rfl
  have hkss_v : normSpec.k_ss = 3364 := rfl
  have hkst_v : normSpec.k_st = 2088 := rfl
  have hktt_v : normSpec.k_tt = 1296 := rfl
  have hBht_v : normSpec.Bht_int = 61705 := rfl
  have hcdi_v : normSpec.cd_int = 1165886469 := rfl
  have hcde_v : normSpec.cd_err = 1204 := rfl
  have hverr_v : normSpec.v_err = 1 := rfl
  have hM2n_v : normSpec.M2_num = 12 := rfl
  have hM2d_v : normSpec.M2_den = 25 := rfl
  have hV_err : ∀ (i : Fin 12) (j : Fin (2 * (normSpec.Nh - 2) + 1)),
      |normVtab i j * (normSpec.S_V : ℝ) - ((normVint.getD i.1 #[]).getD j.1 0 : ℝ)| ≤
        (normSpec.v_err : ℝ) := by
    intro i j
    rw [hSV, hverr_v]
    dsimp only [normVtab, normVbase]
    split_ifs
    · have hid : ((((normVint.getD i.1 #[]).getD j.1 0 : ℤ) : ℝ) / 256000 + normDelta) *
            ((256000 : ℕ) : ℝ) -
          ((normVint.getD i.1 #[]).getD j.1 0 : ℝ) = normDelta * 256000 := by
        push_cast; ring
      rw [hid]
      exact_mod_cast norm_delta_abs_le
    · rw [add_zero]
      have hid : ((((normVint.getD i.1 #[]).getD j.1 0 : ℤ) : ℝ) / 256000) *
            ((256000 : ℕ) : ℝ) -
          ((normVint.getD i.1 #[]).getD j.1 0 : ℝ) = 0 := by
        push_cast; ring
      rw [hid, abs_zero]
      norm_num
  have hcd_err : |normCdrift * (36 * (normSpec.S_V : ℝ) * (normSpec.D_geom : ℝ)) -
      (normSpec.cd_int : ℝ)| ≤ (normSpec.cd_err : ℝ) := by
    have hlog := abs_le.mp abs_log_29_div_11_sub_le
    rw [hSV, hDg, hcdi_v, hcde_v]
    dsimp only [normCdrift]
    rw [abs_le]
    constructor <;> norm_num <;> linarith
  have htail : normCdrift ^ 2 + normB ^ 2 ≤ (693 / 1000 : ℝ) ^ 2 := by
    have hlog := abs_le.mp abs_log_29_div_11_sub_le
    dsimp only [normCdrift, normB]
    have hc_bd : |Real.log (29 / 11) / (162 / 29)| ≤ 18 / 100 := by
      rw [abs_le]; constructor <;> linarith
    have hc2 : (Real.log (29 / 11) / (162 / 29)) ^ 2 ≤ (18 / 100 : ℝ) ^ 2 := by
      rw [← sq_abs (Real.log (29 / 11) / (162 / 29))]
      exact sq_le_sq' (by linarith [abs_nonneg (Real.log (29 / 11) / (162 / 29))]) hc_bd
    linarith [show (18 / 100 : ℝ) ^ 2 + (12341 / 38400 : ℝ) ^ 2 ≤ (693 / 1000 : ℝ) ^ 2 by
      norm_num]
  have hbound := norm_glideExpHessian_le_of_checkCertGridAff 1048576 (by decide) normSpec
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (hs := normHs) (ht := normHt) (c_drift := normCdrift) (B := normB) (C := C)
    (M := 693 / 1000) (by dsimp [normHs]; norm_num) (by dsimp [normHt]; norm_num) hC
    (by norm_num)
    (by rw [hks_v, hDg]; dsimp [normHs]; norm_num)
    (by rw [hkt_v, hDg]; dsimp [normHt]; norm_num)
    (by rw [hkss_v, hDg]; dsimp [normHs]; norm_num)
    (by rw [hkst_v, hDg]; dsimp [normHs, normHt]; norm_num)
    (by rw [hktt_v, hDg]; dsimp [normHt]; norm_num)
    (by rw [hSV, hBht_v]; dsimp [normB, normHt]; norm_num)
    normVtab normVint hV_err hcd_err
    (by rw [hM2n_v, hM2d_v]; norm_num) htail normTrees norm_checkCertGridAff
  have hM_log2 : (693 / 1000 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hsmooth := isL0L1Smooth_of_hasFDerivAt_gradient_le
    (fun w ↦ (hderiv w).1) (fun w ↦ (hderiv w).2) (by norm_num) hM_log2 hbound
  exact ⟨f, hdiv.1, hsmooth, hdiv.2.2⟩

private theorem detAdaGradNormIter_const_mul {c η : ℝ} (hc : 0 < c)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Differentiable ℝ f)
    (w₁ : EuclideanSpace ℝ (Fin 2)) :
    ∀ t : ℕ,
      detAdaGradNormIter (fun w ↦ Real.sqrt c * f w) η w₁ c (t + 1) =
        detAdaGradNormIter f η w₁ 1 (t + 1) ∧
      detAdaGradNormCond (fun w ↦ Real.sqrt c * f w) η w₁ c t =
        c * detAdaGradNormCond f η w₁ 1 t := by
  intro t
  have hgrad_at (x : EuclideanSpace ℝ (Fin 2)) :
      gradient (fun w ↦ Real.sqrt c * f w) x = Real.sqrt c • gradient f x := by
    have hg : HasGradientAt (fun w ↦ Real.sqrt c * f w) (Real.sqrt c • gradient f x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hf1 := (hf x).hasGradientAt.hasFDerivAt.const_mul (Real.sqrt c)
      convert hf1 using 1
      ext v
      simp
    exact hg.gradient
  induction t with
  | zero => simp
  | succ k ih =>
      obtain ⟨ih_it, ih_cd⟩ := ih
      have hg : gradient (fun w ↦ Real.sqrt c * f w)
          (detAdaGradNormIter (fun w ↦ Real.sqrt c * f w) η w₁ c (k + 1)) =
          Real.sqrt c • gradient f (detAdaGradNormIter f η w₁ 1 (k + 1)) := by
        rw [ih_it, hgrad_at]
      have hcd : detAdaGradNormCond (fun w ↦ Real.sqrt c * f w) η w₁ c (k + 1) =
          c * detAdaGradNormCond f η w₁ 1 (k + 1) := by
        rw [detAdaGradNormCond_succ, detAdaGradNormCond_succ, ih_cd, hg, norm_smul,
          Real.norm_of_nonneg (Real.sqrt_nonneg c), mul_pow, Real.sq_sqrt hc.le]
        ring
      refine ⟨?_, hcd⟩
      rw [detAdaGradNormIter_succ_of_pos (t := k + 1) _ _ _ _ (by omega),
        detAdaGradNormIter_succ_of_pos (t := k + 1) f _ _ _ (by omega), ih_it, hcd, hgrad_at,
        Real.sqrt_mul hc.le, smul_smul]
      have hsc_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
      have hcoef : (η / (Real.sqrt c * Real.sqrt (detAdaGradNormCond f η w₁ 1 (k + 1)))) *
          Real.sqrt c = η / Real.sqrt (detAdaGradNormCond f η w₁ 1 (k + 1)) := by
        field_simp [hsc_ne]
      rw [hcoef]

private theorem scale_const_diverges_norm {c η₀ : ℝ} (hc : 0 < c)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {w₁ : EuclideanSpace ℝ (Fin 2)}
    (hlb : IsLowerBoundedBy 0 f) (hsmooth : IsL0L1Smooth 0 1 f)
    (hdiv : DivergesGradNorm f (detAdaGradNormIter f η₀ w₁ 1)) :
    let f' : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ Real.sqrt c * f w
    IsLowerBoundedBy 0 f' ∧ IsL0L1Smooth 0 1 f' ∧
      DivergesGradNorm f' (detAdaGradNormIter f' η₀ w₁ c) := by
  intro f'
  have hsc_nn : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  rw [isLowerBoundedBy_iff] at hlb
  have hflb : IsLowerBoundedBy 0 f' := by
    rw [isLowerBoundedBy_iff]
    intro w; exact mul_nonneg hsc_nn (hlb w)
  rw [isL0L1Smooth_iff] at hsmooth
  rcases hsmooth with ⟨_, _, hf_diff, hf_lip⟩
  have hf'_diff : Differentiable ℝ f' := fun w ↦ (hf_diff w).const_mul (Real.sqrt c)
  have hgrad_at (x : EuclideanSpace ℝ (Fin 2)) :
      gradient f' x = Real.sqrt c • gradient f x := by
    have hg : HasGradientAt f' (Real.sqrt c • gradient f x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hf1 := (hf_diff x).hasGradientAt.hasFDerivAt.const_mul (Real.sqrt c)
      convert hf1 using 1
      ext v
      simp
    exact hg.gradient
  have hf'_smooth : IsL0L1Smooth 0 1 f' := by
    rw [isL0L1Smooth_iff]
    refine ⟨le_rfl, one_pos, hf'_diff, fun w₁ w₂ hw ↦ ?_⟩
    rw [hgrad_at w₁, hgrad_at w₂, ← smul_sub, norm_smul, norm_smul,
      Real.norm_of_nonneg hsc_nn]
    have hlip := hf_lip w₁ w₂ hw
    rw [one_mul, add_zero] at hlip ⊢
    calc Real.sqrt c * ‖gradient f w₁ - gradient f w₂‖
        ≤ Real.sqrt c * (‖gradient f w₁‖ * ‖w₁ - w₂‖) :=
          mul_le_mul_of_nonneg_left hlip hsc_nn
      _ = (Real.sqrt c * ‖gradient f w₁‖) * ‖w₁ - w₂‖ := by ring
  rw [divergesGradNorm_iff] at hdiv ⊢
  have hev : ∀ t ≥ 1, ‖gradient f' (detAdaGradNormIter f' η₀ w₁ c t)‖ =
      Real.sqrt c * ‖gradient f (detAdaGradNormIter f η₀ w₁ 1 t)‖ := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [(detAdaGradNormIter_const_mul hc hf_diff w₁ k).1, hgrad_at, norm_smul,
      Real.norm_of_nonneg hsc_nn]
  have htend : Tendsto
      (fun t ↦ Real.sqrt c * ‖gradient f (detAdaGradNormIter f η₀ w₁ 1 t)‖) atTop atTop :=
    hdiv.const_mul_atTop hsc_pos
  exact ⟨hflb, hf'_smooth,
    htend.congr' ((eventually_ge_atTop 1).mono fun t ht ↦ (hev t ht).symm)⟩

/-- AdaGrad-Norm divergence for arbitrary dimension `d ≥ 2`, `L₀ ≥ 0`, `L₁ > 0`,
`η > 9 * √5 / (2 * L₁)`, and any positive initial conditioner `ν₀ > 0`. -/
theorem exists_adaGradNorm_diverges_of_pos_gt {d : ℕ} (hd : 2 ≤ d) {L₀ L₁ η : ℝ}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁) (hη : 9 * Real.sqrt 5 / (2 * L₁) < η)
    (ν₀ : ℝ) (hν₀ : 0 < ν₀) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (w₁ : EuclideanSpace ℝ (Fin d)),
      IsLowerBoundedBy 0 f ∧ IsL0L1Smooth L₀ L₁ f ∧
        DivergesGradNorm f (detAdaGradNormIter f η w₁ ν₀) := by
  obtain ⟨f2, hlb2, hs2, hdiv2⟩ := normBase_counterexample
  obtain ⟨hlb_c, hs_c, hdiv_c⟩ := scale_const_diverges_norm hν₀ hlb2 hs2 hdiv2
  set α : ℝ := η / normEta0
  have hη₀_pos : 0 < normEta0 := by dsimp [normEta0]; positivity
  have hη_div : normEta0 / L₁ < η := by
    have heq : normEta0 / L₁ = 9 * Real.sqrt 5 / (2 * L₁) := by dsimp [normEta0]; ring
    rwa [heq]
  have hη_pos : 0 < η := lt_trans (div_pos hη₀_pos hL₁) hη_div
  have hα_nn : 0 ≤ α := (div_pos hη_pos hη₀_pos).le
  have hf_diff : Differentiable ℝ (fun w ↦ Real.sqrt ν₀ * f2 w) := by
    rw [isL0L1Smooth_iff] at hs_c; exact hs_c.2.2.1
  refine ⟨scaleLiftObj d hd α (fun w ↦ Real.sqrt ν₀ * f2 w),
    α • lift2 d hd (WithLp.toLp 2 ![0, -normT0]),
    isLowerBoundedBy_scaleLiftObj hd hα_nn hlb_c,
    isL0L1Smooth_scaleLiftObj hd hL₀ hL₁ hη₀_pos hη_div hs_c,
    divergesGradNorm_scaleLiftObj_norm hd hη₀_pos hη_pos hf_diff hdiv_c⟩

/-- Theorem 5 (`Main_Results.tex:422–425`, `Appendix.tex:635–680`) for AdaGrad-Norm with unit
initial conditioner `ν₀ = 1`: for any `d ≥ 2`, `L₀ ≥ 0`, `L₁ > 0`, and `η > 9 * √5 / (2 * L₁)`,
there exist a lower-bounded `(L₀, L₁)`-smooth objective `f` and initialization `w₁` on which
AdaGrad-Norm diverges. -/
theorem exists_adaGradNorm_diverges_one_of_gt {d : ℕ} (hd : 2 ≤ d) {L₀ L₁ η : ℝ}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁) (hη : 9 * Real.sqrt 5 / (2 * L₁) < η) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (w₁ : EuclideanSpace ℝ (Fin d)),
      IsLowerBoundedBy 0 f ∧ IsL0L1Smooth L₀ L₁ f ∧
        DivergesGradNorm f (detAdaGradNormIter f η w₁ 1) :=
  exists_adaGradNorm_diverges_of_pos_gt hd hL₀ hL₁ hη 1 zero_lt_one

/-- Exact Theorem 5 (`Main_Results.tex:422–425`, `Appendix.tex:635–680`) for AdaGrad-Norm: for
every `d ≥ 2`, `L₀ ≥ 0`, `L₁ > 0`, and learning rate `η > 9 * √5 / (2 * L₁)`, there exist a
lower-bounded `(L₀, L₁)`-smooth objective `f`, initialization `w₁`, and positive initial conditioner
`ν₀ > 0` on which AdaGrad-Norm diverges. -/
theorem exists_adaGradNorm_diverges_of_gt {d : ℕ} (hd : 2 ≤ d) {L₀ L₁ η : ℝ}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁) (hη : 9 * Real.sqrt 5 / (2 * L₁) < η) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) (ν₀ : ℝ),
      0 < ν₀ ∧ IsLowerBoundedBy 0 f ∧ IsL0L1Smooth L₀ L₁ f ∧
        DivergesGradNorm f (detAdaGradNormIter f η w₁ ν₀) := by
  obtain ⟨f, w₁, hlb, hsm, hdiv⟩ := exists_adaGradNorm_diverges_one_of_gt hd hL₀ hL₁ hη
  exact ⟨f, w₁, 1, zero_lt_one, hlb, hsm, hdiv⟩

end Papers.arxiv_2305_18471

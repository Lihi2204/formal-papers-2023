module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Marris, Ian Gemp, Georgios Piliouras,
   "Equilibrium-Invariant Embedding, Metric Space, and Fundamental Set of $2\times2$ Normal-Form
   Games", arXiv:2304.09978 (v1), https://arxiv.org/abs/2304.09978. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09978.FundamentalSet

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Equilibrium Classification of the 15 Fundamental 2x2 Games

Pure Nash, mixed Nash, and correlated equilibrium characterizations and supports for all 15
classes in Table 3 (`arXiv:2304.09978v1` lines 1096–1124, 1299–1330), and Figure 14 (line 1802)
$D_4$-orbit realization of all 15 nonempty CE supports.
-/

@[expose] public section

namespace Papers.arxiv_2304_09978

open Convexity GameTheory

/-! ### 1. Support Predicates and 2x2 Equilibrium Solvers -/

/-- Support indicator mask on the $2\times 2$ joint strategy grid `Fin 2 × Fin 2`. -/
def SupportMask : Type := Fin 2 × Fin 2 → Bool
/-- Construct a `SupportMask` from `(00, 01, 10, 11)` Boolean entries. -/
def mkSupportMask (b00 b01 b10 b11 : Bool) : Fin 2 × Fin 2 → Bool :=
  fun (i, j) ↦ if i = 0 then (if j = 0 then b00 else b01) else (if j = 0 then b10 else b11)
@[simp] theorem mkSupportMask_zero_zero (b00 b01 b10 b11 : Bool) :
    mkSupportMask b00 b01 b10 b11 (0, 0) = b00 := rfl
@[simp] theorem mkSupportMask_zero_one (b00 b01 b10 b11 : Bool) :
    mkSupportMask b00 b01 b10 b11 (0, 1) = b01 := rfl
@[simp] theorem mkSupportMask_one_zero (b00 b01 b10 b11 : Bool) :
    mkSupportMask b00 b01 b10 b11 (1, 0) = b10 := rfl
@[simp] theorem mkSupportMask_one_one (b00 b01 b10 b11 : Bool) :
    mkSupportMask b00 b01 b10 b11 (1, 1) = b11 := rfl
/-- Exact support predicate on `Fin 2 → Fin 2` simplex distributions. -/
def HasJointSupport (σ : StdSimplex ℝ (Fin 2 → Fin 2)) (m : Fin 2 × Fin 2 → Bool) : Prop :=
  ∀ i j : Fin 2, 0 < σ.weights ![i, j] ↔ m (i, j) = true
/-- Support upper-bound predicate on `Fin 2 → Fin 2` simplex distributions. -/
def InSupportSet (σ : StdSimplex ℝ (Fin 2 → Fin 2)) (m : Fin 2 × Fin 2 → Bool) : Prop :=
  ∀ i j : Fin 2, 0 < σ.weights ![i, j] → m (i, j) = true
/-- Exact support predicate on independent $2\times 2$ mixed-strategy profiles. -/
def IsMixedSupport (μ : Fin 2 → StdSimplex ℝ (Fin 2)) (m : Fin 2 × Fin 2 → Bool) : Prop :=
  HasJointSupport (productStdSimplex μ) m
/-- `m` is the union of supports of all exact correlated equilibria of `G`, realized by some CE. -/
def IsCESupportUnion (G : Game2x2) (m : Fin 2 × Fin 2 → Bool) : Prop :=
  (∀ σ, IsCorrelatedEquilibrium G σ → InSupportSet σ m) ∧
    ∃ σ, IsCorrelatedEquilibrium G σ ∧ HasJointSupport σ m

private theorem fin2_eq (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
private theorem vec_eta (a : Fin 2 → Fin 2) : ![a 0, a 1] = a := by ext k; fin_cases k <;> rfl
private theorem upd_vec (i j x : Fin 2) :
    Function.update ![i, j] 0 x = ![x, j] ∧ Function.update ![i, j] 1 x = ![i, x] :=
  ⟨by ext k; fin_cases k <;> rfl, by ext k; fin_cases k <;> rfl⟩
private theorem sum_profiles2x2_vec (f : (Fin 2 → Fin 2) → ℝ) :
    (∑ a, f a) = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [← (Equiv.mk (fun p : Fin 2 × Fin 2 ↦ ![p.1, p.2]) (fun a ↦ (a 0, a 1))
    (fun ⟨_, _⟩ ↦ rfl) vec_eta).sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.coe_fn_mk, Fin.sum_univ_two]; ring

/-- Construct a joint $2\times 2$ simplex distribution from four weights summing to `1`. -/
noncomputable def mkSimplex2x2 (w00 w01 w10 w11 : ℝ) (h00 : 0 ≤ w00) (h01 : 0 ≤ w01)
    (h10 : 0 ≤ w10) (h11 : 0 ≤ w11) (htot : w00 + w01 + w10 + w11 = 1) :
    StdSimplex ℝ (Fin 2 → Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm fun a ↦
    if a 0 = 0 then (if a 1 = 0 then w00 else w01) else (if a 1 = 0 then w10 else w11)
  nonneg a := by dsimp; split_ifs <;> assumption
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), sum_profiles2x2_vec]; simpa [Fin.isValue] using htot
@[simp] theorem mkSimplex2x2_weights (w00 w01 w10 w11 : ℝ) (h00 : 0 ≤ w00) (h01 : 0 ≤ w01)
    (h10 : 0 ≤ w10) (h11 : 0 ≤ w11) (htot : w00 + w01 + w10 + w11 = 1) (i j : Fin 2) :
    (mkSimplex2x2 w00 w01 w10 w11 h00 h01 h10 h11 htot).weights ![i, j] =
      if i = 0 then (if j = 0 then w00 else w01) else (if j = 0 then w10 else w11) := by
  simp [mkSimplex2x2]
/-- Construct a binary mixed strategy on `Fin 2` placing weight `p` on strategy `0`. -/
noncomputable def mkMarginal2 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦ if i = 0 then p else 1 - p
  nonneg i := by dsimp; split_ifs <;> linarith
  total := by rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]; simp
@[simp] theorem mkMarginal2_weights_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (mkMarginal2 p hp0 hp1).weights 0 = p := by simp [mkMarginal2]
@[simp] theorem mkMarginal2_weights_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (mkMarginal2 p hp0 hp1).weights 1 = 1 - p := by simp [mkMarginal2]

private theorem simplex2x2_sum (σ : StdSimplex ℝ (Fin 2 → Fin 2)) :
    σ.weights ![0, 0] + σ.weights ![0, 1] + σ.weights ![1, 0] + σ.weights ![1, 1] = 1 := by
  rw [← sum_profiles2x2_vec, σ.total_of_fintype]
private theorem marginal2_eq_iff (w v : StdSimplex ℝ (Fin 2)) : w = v ↔ w.weights 0 = v.weights 0 :=
  ⟨fun h ↦ by rw [h], fun h ↦ by
    have := w.total_fin_two; have := v.total_fin_two
    ext i; rcases fin2_eq i with rfl | rfl <;> [exact h; linarith]⟩
private theorem marginal2_eq_single_zero_iff (w : StdSimplex ℝ (Fin 2)) :
    w = StdSimplex.single 0 ↔ w.weights 0 = 1 := by
  rw [marginal2_eq_iff]; simp [StdSimplex.weights_single]
private theorem marginal2_eq_single_one_iff (w : StdSimplex ℝ (Fin 2)) :
    w = StdSimplex.single 1 ↔ w.weights 0 = 0 := by
  rw [marginal2_eq_iff]; simp [StdSimplex.weights_single]
private theorem marginal2_eq_barycenter_iff (w : StdSimplex ℝ (Fin 2)) :
    w = StdSimplex.barycenter ↔ w.weights 0 = 1 / 2 := by
  rw [marginal2_eq_iff, StdSimplex.weights_barycenter_apply]; norm_num
private theorem simplex2x2_eq_single_zero_iff (σ : StdSimplex ℝ (Fin 2 → Fin 2)) :
    σ = StdSimplex.single ![0, 0] ↔
      σ.weights ![0, 1] = 0 ∧ σ.weights ![1, 0] = 0 ∧ σ.weights ![1, 1] = 0 := by
  refine ⟨fun h ↦ by subst h; simp [StdSimplex.weights_single], fun ⟨h01, h10, h11⟩ ↦ ?_⟩
  have h00 : σ.weights ![0, 0] = 1 := by linarith [simplex2x2_sum σ]
  ext a; rw [← vec_eta a]; generalize a 0 = i, a 1 = j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11, StdSimplex.weights_single]
private theorem simplex2x2_eq_barycenter_iff (σ : StdSimplex ℝ (Fin 2 → Fin 2)) :
    σ = StdSimplex.barycenter ↔ σ.weights ![0, 0] = 1 / 4 ∧ σ.weights ![0, 1] = 1 / 4 ∧
      σ.weights ![1, 0] = 1 / 4 ∧ σ.weights ![1, 1] = 1 / 4 := by
  have hb (a) : (StdSimplex.barycenter : StdSimplex ℝ (Fin 2 → Fin 2)).weights a = 1 / 4 := by
    rw [StdSimplex.weights_barycenter_apply]; norm_num
  refine ⟨fun h ↦ by simp [h, hb], fun ⟨h00, h01, h10, h11⟩ ↦ ?_⟩
  ext a; rw [← vec_eta a]; generalize a 0 = i, a 1 = j
  fin_cases i <;> fin_cases j <;> simp only [hb] <;> assumption

/-- Closed-form pure Nash equilibrium condition for `G : Game2x2` at `![i, j]`. -/
theorem isNashEquilibrium_2x2_iff (G : Game2x2) (i j : Fin 2) :
    IsNashEquilibrium G ![i, j] ↔
      G 0 ![1 - i, j] ≤ G 0 ![i, j] ∧ G 1 ![i, 1 - j] ≤ G 1 ![i, j] := by
  rw [isNashEquilibrium_iff]
  have hs0 : (1 : Fin 2) - 0 = 1 := rfl; have hs1 : (1 : Fin 2) - 1 = 0 := rfl
  refine ⟨fun h ↦ ⟨by simpa [upd_vec] using h 0 (1 - i), by simpa [upd_vec] using h 1 (1 - j)⟩,
    fun ⟨h0, h1⟩ p y ↦ ?_⟩
  rcases fin2_eq p with rfl | rfl <;> rcases fin2_eq y with rfl | rfl <;>
    [rcases fin2_eq i with rfl | rfl; rcases fin2_eq i with rfl | rfl;
     rcases fin2_eq j with rfl | rfl; rcases fin2_eq j with rfl | rfl] <;>
    simp only [upd_vec]
  all_goals
    try rw [hs0] at h0 h1
    try rw [hs1] at h0 h1
    first | exact le_rfl | exact h0 | exact h1

private theorem diff_vals (G : Game2x2) :
    diff1A G = G 0 ![0, 0] - G 0 ![1, 0] ∧ diff1B G = G 0 ![0, 1] - G 0 ![1, 1] ∧
    diff2A G = G 1 ![0, 0] - G 1 ![0, 1] ∧ diff2B G = G 1 ![1, 0] - G 1 ![1, 1] :=
  ⟨rfl, rfl, rfl, rfl⟩
private theorem ce_sum_eval (G : Game2x2) (σ : StdSimplex ℝ (Fin 2 → Fin 2)) (p a' a'' : Fin 2) :
    (∑ a : (Fin 2 → Fin 2) with a p = a'', σ.weights a * wsceGain G p a' a'' a) =
      if p = 0 then (if a'' = 0 then σ.weights ![0, 0] * (G 0 ![a', 0] - G 0 ![0, 0]) +
          σ.weights ![0, 1] * (G 0 ![a', 1] - G 0 ![0, 1]) else σ.weights ![1, 0] *
          (G 0 ![a', 0] - G 0 ![1, 0]) + σ.weights ![1, 1] * (G 0 ![a', 1] - G 0 ![1, 1]))
      else (if a'' = 0 then σ.weights ![0, 0] * (G 1 ![0, a'] - G 1 ![0, 0]) +
          σ.weights ![1, 0] * (G 1 ![1, a'] - G 1 ![1, 0]) else σ.weights ![0, 1] *
          (G 1 ![0, a'] - G 1 ![0, 1]) + σ.weights ![1, 1] * (G 1 ![1, a'] - G 1 ![1, 1])) := by
  rw [Finset.sum_filter, sum_profiles2x2_vec]
  fin_cases p <;> fin_cases a'' <;> simp [wsceGain_apply, upd_vec]

/-- Closed-form correlated equilibrium inequalities for `G : Game2x2` in terms of `diff1A`,
`diff1B`, `diff2A`, `diff2B`. -/
theorem isCorrelatedEquilibrium_2x2_iff (G : Game2x2) (σ : StdSimplex ℝ (Fin 2 → Fin 2)) :
    IsCorrelatedEquilibrium G σ ↔
      (0 ≤ σ.weights ![0, 0] * diff1A G + σ.weights ![0, 1] * diff1B G) ∧
      (σ.weights ![1, 0] * diff1A G + σ.weights ![1, 1] * diff1B G ≤ 0) ∧
      (0 ≤ σ.weights ![0, 0] * diff2A G + σ.weights ![1, 0] * diff2B G) ∧
      (σ.weights ![0, 1] * diff2A G + σ.weights ![1, 1] * diff2B G ≤ 0) := by
  rw [← isEpsCE_zero_iff_isCorrelatedEquilibrium, isEpsCE_iff_filter]; simp_rw [ce_sum_eval]
  obtain ⟨d1, d2, d3, d4⟩ := diff_vals G; rw [d1, d2, d3, d4]
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1, h2, h3⟩ p a' a'' hne ↦ ?_⟩
  · have t0 := h 0 1 0 (by decide); have t1 := h 0 0 1 (by decide)
    have t2 := h 1 1 0 (by decide); have t3 := h 1 0 1 (by decide)
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, mul_sub] at t0 t1 t2 t3 ⊢
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · simp only [mul_sub] at h0 h1 h2 h3
    rcases fin2_eq p with rfl | rfl <;> rcases fin2_eq a' with rfl | rfl <;>
      rcases fin2_eq a'' with rfl | rfl <;> simp only [↓reduceIte, one_ne_zero, mul_sub] <;>
      first | exact absurd rfl hne | linarith

/-- Closed-form mixed Nash equilibrium inequalities for `G : Game2x2` in terms of
`p = (μ 0).weights 0` and `q = (μ 1).weights 0`. -/
theorem isMixedNashEquilibrium_2x2_iff (G : Game2x2) (μ : Fin 2 → StdSimplex ℝ (Fin 2)) :
    IsMixedNashEquilibrium G μ ↔
      (0 < (μ 0).weights 0 →
        0 ≤ (μ 1).weights 0 * diff1A G + (1 - (μ 1).weights 0) * diff1B G) ∧
      ((μ 0).weights 0 < 1 →
        (μ 1).weights 0 * diff1A G + (1 - (μ 1).weights 0) * diff1B G ≤ 0) ∧
      (0 < (μ 1).weights 0 →
        0 ≤ (μ 0).weights 0 * diff2A G + (1 - (μ 0).weights 0) * diff2B G) ∧
      ((μ 1).weights 0 < 1 →
        (μ 0).weights 0 * diff2A G + (1 - (μ 0).weights 0) * diff2B G ≤ 0) := by
  rw [← isEpsNE_zero_iff_isMixedNashEquilibrium, isEpsNE_iff_isEpsCE,
    isEpsCE_zero_iff_isCorrelatedEquilibrium, isCorrelatedEquilibrium_2x2_iff]
  have hp0 := (μ 0).weights_nonneg 0; have hp1 := (μ 0).weights_apply_le_one 0
  have hq0 := (μ 1).weights_nonneg 0; have hq1 := (μ 1).weights_apply_le_one 0
  have hp1e : (μ 0).weights 1 = 1 - (μ 0).weights 0 := by linarith [(μ 0).total_fin_two]
  have hq1e : (μ 1).weights 1 = 1 - (μ 1).weights 0 := by linarith [(μ 1).total_fin_two]
  have hw (i j : Fin 2) : (productStdSimplex μ).weights ![i, j] =
      (μ 0).weights i * (μ 1).weights j := by
    rw [weights_productStdSimplex_apply, Fin.prod_univ_two]; rfl
  have f1 (a b : ℝ) : a * b * diff1A G + a * (1 - b) * diff1B G =
      a * (b * diff1A G + (1 - b) * diff1B G) := by ring
  have f2 (a b : ℝ) : a * b * diff2A G + (1 - a) * b * diff2B G =
      b * (a * diff2A G + (1 - a) * diff2B G) := by ring
  simp only [hw, hp1e, hq1e, f1, f2]
  have sgn {a b : ℝ} (ha : 0 ≤ a) :
      ((0 ≤ a * b) ↔ (0 < a → 0 ≤ b)) ∧ ((a * b ≤ 0) ↔ (0 < a → b ≤ 0)) :=
    (eq_or_lt_of_le ha).elim (fun h ↦ by simp [← h]) fun hp ↦
      ⟨⟨fun h _ ↦ nonneg_of_mul_nonneg_right h hp, fun h ↦ mul_nonneg hp.le (h hp)⟩,
       ⟨fun h _ ↦ nonpos_of_mul_nonpos_right h hp,
        fun h ↦ mul_nonpos_of_nonneg_of_nonpos hp.le (h hp)⟩⟩
  rw [(sgn hp0).1, (sgn (sub_nonneg.mpr hp1)).2, (sgn hq0).1, (sgn (sub_nonneg.mpr hq1)).2,
    sub_pos, sub_pos]

private theorem ternaryPayoff_vals (t : Ternary2x2) :
    ternaryPayoff t 0 ![0, 0] = t.1 ∧ ternaryPayoff t 0 ![1, 0] = -t.1 ∧
    ternaryPayoff t 0 ![0, 1] = t.2.1 ∧ ternaryPayoff t 0 ![1, 1] = -t.2.1 ∧
    ternaryPayoff t 1 ![0, 0] = t.2.2.1 ∧ ternaryPayoff t 1 ![0, 1] = -t.2.2.1 ∧
    ternaryPayoff t 1 ![1, 0] = t.2.2.2 ∧ ternaryPayoff t 1 ![1, 1] = -t.2.2.2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem diff_ternaryPayoff (t : Ternary2x2) :
    diff1A (ternaryPayoff t) = 2 * (t.1 : ℝ) ∧ diff1B (ternaryPayoff t) = 2 * (t.2.1 : ℝ) ∧
    diff2A (ternaryPayoff t) = 2 * (t.2.2.1 : ℝ) ∧ diff2B (ternaryPayoff t) = 2 * (t.2.2.2 : ℝ) :=
  let hd := diff_vals (ternaryPayoff t); let ht := ternaryPayoff_vals t
  ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem isNashEquilibrium_ternary_iff (t : Ternary2x2) (i j : Fin 2) :
    IsNashEquilibrium (ternaryPayoff t) ![i, j] ↔
      (i = 0 → 0 ≤ (if j = 0 then (t.1 : ℝ) else (t.2.1 : ℝ))) ∧
      (i = 1 → (if j = 0 then (t.1 : ℝ) else (t.2.1 : ℝ)) ≤ 0) ∧
      (j = 0 → 0 ≤ (if i = 0 then (t.2.2.1 : ℝ) else (t.2.2.2 : ℝ))) ∧
      (j = 1 → (if i = 0 then (t.2.2.1 : ℝ) else (t.2.2.2 : ℝ)) ≤ 0) := by
  rw [isNashEquilibrium_2x2_iff]; obtain ⟨_, _, _, _, _, _, _, _⟩ := ternaryPayoff_vals t
  have hs0 : (1 : Fin 2) - 0 = 1 := rfl; have hs1 : (1 : Fin 2) - 1 = 0 := rfl
  rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
    simp only [hs0, hs1, ↓reduceIte, one_ne_zero, zero_ne_one, IsEmpty.forall_iff,
      forall_const, true_and, and_true] <;>
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
private theorem isCorrelatedEquilibrium_ternary_iff (t : Ternary2x2)
    (σ : StdSimplex ℝ (Fin 2 → Fin 2)) : IsCorrelatedEquilibrium (ternaryPayoff t) σ ↔
      (0 ≤ σ.weights ![0, 0] * (t.1 : ℝ) + σ.weights ![0, 1] * (t.2.1 : ℝ)) ∧
      (σ.weights ![1, 0] * (t.1 : ℝ) + σ.weights ![1, 1] * (t.2.1 : ℝ) ≤ 0) ∧
      (0 ≤ σ.weights ![0, 0] * (t.2.2.1 : ℝ) + σ.weights ![1, 0] * (t.2.2.2 : ℝ)) ∧
      (σ.weights ![0, 1] * (t.2.2.1 : ℝ) + σ.weights ![1, 1] * (t.2.2.2 : ℝ) ≤ 0) := by
  obtain ⟨d1, d2, d3, d4⟩ := diff_ternaryPayoff t
  rw [isCorrelatedEquilibrium_2x2_iff, d1, d2, d3, d4]
  exact ⟨fun ⟨_, _, _, _⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨_, _, _, _⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-! ### 2. Exact Equilibria and Supports of the 15 Fundamental Classes (Table 3 & Figure 14) -/

private theorem fundamentalGame_eq_ternaryPayoff (c : FundamentalClass) :
    fundamentalGame c = ternaryPayoff (canonicalTernary c) := rfl
private theorem canonicalTernary_eq (c : FundamentalClass) :
    canonicalTernary c = match c with
      | .dominant => (1, 1, 1, 1) | .coordination => (1, -1, 1, -1) | .cycle => (1, -1, -1, 1)
      | .samaritan => (1, -1, 1, 1) | .hazard => (1, -1, 0, 1) | .safety => (1, -1, 1, 0)
      | .aidos => (1, 1, 0, 1) | .picnic => (1, 0, 1, 1) | .daredevil => (0, 1, 0, 1)
      | .fossick => (1, 0, 1, 0) | .heist => (1, 0, 0, 1) | .ignorance => (1, 1, 0, 0)
      | .horseplay => (1, -1, 0, 0) | .dress => (1, 0, 0, 0) | .null => (0, 0, 0, 0) := by
  cases c <;> rfl

/-- Table 3 pure Nash equilibrium indicator mask for each of the 15 fundamental classes. -/
def tablePNSupport : FundamentalClass → Fin 2 × Fin 2 → Bool
  | .dominant | .samaritan | .hazard | .picnic => mkSupportMask true false false false
  | .coordination | .safety | .fossick | .horseplay => mkSupportMask true false false true
  | .cycle => mkSupportMask false false false false
  | .aidos | .heist | .ignorance => mkSupportMask true true false false
  | .daredevil => mkSupportMask true true true false
  | .dress => mkSupportMask true true false true
  | .null => mkSupportMask true true true true
/-- Table 3 pure Nash equilibrium classification across all 15 fundamental classes. -/
theorem isNashEquilibrium_fundamentalGame_iff (c : FundamentalClass) (i j : Fin 2) :
    IsNashEquilibrium (fundamentalGame c) ![i, j] ↔ tablePNSupport c (i, j) = true := by
  rw [fundamentalGame_eq_ternaryPayoff, canonicalTernary_eq, isNashEquilibrium_ternary_iff]
  cases c <;> fin_cases i <;> fin_cases j <;> simp [tablePNSupport]
/-- Table 3 correlated equilibrium union support mask for each of the 15 fundamental classes. -/
def tableCESupport : FundamentalClass → Fin 2 × Fin 2 → Bool
  | .dominant | .samaritan | .picnic => mkSupportMask true false false false
  | .coordination | .cycle | .horseplay | .null => mkSupportMask true true true true
  | .hazard | .aidos | .heist | .ignorance => mkSupportMask true true false false
  | .safety => mkSupportMask true false true true
  | .daredevil => mkSupportMask true true true false
  | .fossick => mkSupportMask true false false true
  | .dress => mkSupportMask true true false true

private abbrev HasSigns (c : FundamentalClass) (a b d e : ℝ) : Prop :=
  ((canonicalTernary c).1 : ℝ) = a ∧ ((canonicalTernary c).2.1 : ℝ) = b ∧
  ((canonicalTernary c).2.2.1 : ℝ) = d ∧ ((canonicalTernary c).2.2.2 : ℝ) = e

private theorem ce_fg_of (c : FundamentalClass) (a b d e : ℝ) (σ : StdSimplex ℝ (Fin 2 → Fin 2))
    (ht : HasSigns c a b d e := by simp [HasSigns, canonicalTernary]) :
    IsCorrelatedEquilibrium (fundamentalGame c) σ ↔
      (0 ≤ σ.weights ![0, 0] * a + σ.weights ![0, 1] * b) ∧
      (σ.weights ![1, 0] * a + σ.weights ![1, 1] * b ≤ 0) ∧
      (0 ≤ σ.weights ![0, 0] * d + σ.weights ![1, 0] * e) ∧
      (σ.weights ![0, 1] * d + σ.weights ![1, 1] * e ≤ 0) := by
  rw [fundamentalGame_eq_ternaryPayoff, isCorrelatedEquilibrium_ternary_iff,
    ht.1, ht.2.1, ht.2.2.1, ht.2.2.2]
private theorem mn_fg_of (c : FundamentalClass) (a b d e : ℝ) (μ : Fin 2 → StdSimplex ℝ (Fin 2))
    (ht : HasSigns c a b d e := by simp [HasSigns, canonicalTernary]) :
    IsMixedNashEquilibrium (fundamentalGame c) μ ↔
      (0 < (μ 0).weights 0 → 0 ≤ (μ 1).weights 0 * a + (1 - (μ 1).weights 0) * b) ∧
      ((μ 0).weights 0 < 1 → (μ 1).weights 0 * a + (1 - (μ 1).weights 0) * b ≤ 0) ∧
      (0 < (μ 1).weights 0 → 0 ≤ (μ 0).weights 0 * d + (1 - (μ 0).weights 0) * e) ∧
      ((μ 1).weights 0 < 1 → (μ 0).weights 0 * d + (1 - (μ 0).weights 0) * e ≤ 0) := by
  obtain ⟨d1, d2, d3, d4⟩ := diff_ternaryPayoff (canonicalTernary c)
  rw [fundamentalGame_eq_ternaryPayoff, isMixedNashEquilibrium_2x2_iff,
    d1, d2, d3, d4, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2]
  have s {x y u v : ℝ} : (0 ≤ x * (2 * u) + y * (2 * v) ↔ 0 ≤ x * u + y * v) ∧
      (x * (2 * u) + y * (2 * v) ≤ 0 ↔ x * u + y * v ≤ 0) :=
    ⟨⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩, ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩⟩
  simp only [s]
private theorem ce_single00_of (c : FundamentalClass) (b : ℝ) (σ : StdSimplex ℝ (Fin 2 → Fin 2))
    (ht : HasSigns c 1 b 1 1 := by simp [HasSigns, canonicalTernary]) :
    IsCorrelatedEquilibrium (fundamentalGame c) σ ↔ σ = StdSimplex.single ![0, 0] := by
  rw [ce_fg_of c 1 b 1 1 σ ht, simplex2x2_eq_single_zero_iff]; have hw := σ.weights_nonneg
  refine ⟨fun ⟨_, h2, _, h4⟩ ↦ ?_, fun ⟨h01, h10, h11⟩ ↦ by simp [h01, h10, h11, hw ![0, 0]]⟩
  have h01 : σ.weights ![0, 1] = 0 := by linarith [hw ![0, 1], hw ![1, 1]]
  have h11 : σ.weights ![1, 1] = 0 := by linarith [hw ![0, 1], hw ![1, 1]]
  rw [h11, zero_mul, add_zero] at h2; exact ⟨h01, by linarith [hw ![1, 0]], h11⟩
private theorem mn_single00_of (c : FundamentalClass) (b : ℝ) (μ : Fin 2 → StdSimplex ℝ (Fin 2))
    (ht : HasSigns c 1 b 1 1 := by simp [HasSigns, canonicalTernary]) :
    IsMixedNashEquilibrium (fundamentalGame c) μ ↔
      μ 0 = StdSimplex.single 0 ∧ μ 1 = StdSimplex.single 0 := by
  rw [mn_fg_of c 1 b 1 1 μ ht, marginal2_eq_single_zero_iff, marginal2_eq_single_zero_iff]
  have hp1 := (μ 0).weights_apply_le_one 0; have hq1 := (μ 1).weights_apply_le_one 0
  refine ⟨fun ⟨_, h2, _, h4⟩ ↦ ?_, fun ⟨hp, hq⟩ ↦ by simp [hp, hq]⟩
  have hq : (μ 1).weights 0 = 1 := by by_contra h; linarith [h4 (lt_of_le_of_ne hq1 h)]
  rw [hq] at h2; exact ⟨by by_contra h; linarith [h2 (lt_of_le_of_ne hp1 h)], hq⟩
private theorem ce_toprow_of (c : FundamentalClass) (b e : ℝ) (σ : StdSimplex ℝ (Fin 2 → Fin 2))
    (hb : 0 ≤ b := by norm_num) (hpos : 0 < b + e := by norm_num)
    (ht : HasSigns c 1 b 0 e := by simp [HasSigns, canonicalTernary]) :
    IsCorrelatedEquilibrium (fundamentalGame c) σ ↔
      σ.weights ![1, 0] = 0 ∧ σ.weights ![1, 1] = 0 := by
  rw [ce_fg_of c 1 b 0 e σ ht]; have hw := σ.weights_nonneg
  refine ⟨fun ⟨_, h2, _, h4⟩ ↦ ⟨by linarith [hw ![1, 0], mul_nonneg (hw ![1, 1]) hb],
      le_antisymm (nonpos_of_mul_nonpos_left (by linarith [hw ![1, 0]]) hpos) (hw ![1, 1])⟩,
    fun ⟨h10, h11⟩ ↦ ⟨by linarith [hw ![0, 0], mul_nonneg (hw ![0, 1]) hb],
      by simp [h10, h11], by simp [h10], by simp [h11]⟩⟩
private theorem mn_toprow_of (c : FundamentalClass) (b e : ℝ) (μ : Fin 2 → StdSimplex ℝ (Fin 2))
    (hb : 0 ≤ b := by norm_num) (hpos : 0 < b + e := by norm_num)
    (ht : HasSigns c 1 b 0 e := by simp [HasSigns, canonicalTernary]) :
    IsMixedNashEquilibrium (fundamentalGame c) μ ↔ μ 0 = StdSimplex.single 0 := by
  rw [mn_fg_of c 1 b 0 e μ ht, marginal2_eq_single_zero_iff]
  have hp1 := (μ 0).weights_apply_le_one 0; have hq0 := (μ 1).weights_nonneg 0
  have hq1 := (μ 1).weights_apply_le_one 0
  refine ⟨fun ⟨_, h2, _, h4⟩ ↦ by_contra fun hne ↦ ?_, fun hp ↦ by
    simp [hp]; linarith [hq0, mul_nonneg (sub_nonneg.mpr hq1) hb]⟩
  have hplt := lt_of_le_of_ne hp1 hne
  have hqz : (μ 1).weights 0 = 0 :=
    le_antisymm (by linarith [h2 hplt, mul_nonneg (sub_nonneg.mpr hq1) hb]) hq0
  have h2' := h2 hplt; rw [hqz] at h2'
  nlinarith [h4 (by linarith), sub_pos.mpr hplt]

/-- Exact correlated equilibria of `dominant`: unique point mass `![0, 0]`. -/
theorem isCorrelatedEquilibrium_dominant_iff (σ : StdSimplex ℝ (Fin 2 → Fin 2)) :
    IsCorrelatedEquilibrium (fundamentalGame .dominant) σ ↔ σ = StdSimplex.single ![0, 0] :=
  ce_single00_of .dominant 1 σ
/-- Exact mixed Nash equilibria of `dominant`: unique pure profile `(single 0, single 0)`. -/
theorem isMixedNashEquilibrium_dominant_iff (μ : Fin 2 → StdSimplex ℝ (Fin 2)) :
    IsMixedNashEquilibrium (fundamentalGame .dominant) μ ↔
      μ 0 = StdSimplex.single 0 ∧ μ 1 = StdSimplex.single 0 :=
  mn_single00_of .dominant 1 μ
/-- Exact correlated equilibria of `coordination`. -/
theorem isCorrelatedEquilibrium_coordination_iff (σ : StdSimplex ℝ (Fin 2 → Fin 2)) :
    IsCorrelatedEquilibrium (fundamentalGame .coordination) σ ↔
      σ.weights ![0, 1] ≤ σ.weights ![0, 0] ∧ σ.weights ![0, 1] ≤ σ.weights ![1, 1] ∧
      σ.weights ![1, 0] ≤ σ.weights ![0, 0] ∧ σ.weights ![1, 0] ≤ σ.weights ![1, 1] := by
  rw [ce_fg_of .coordination 1 (-1) 1 (-1) σ]
  exact ⟨fun ⟨_, _, _, _⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨_, _, _, _⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
/-- Exact mixed Nash equilibria of `coordination`: two pure profiles and `(barycenter,
barycenter)`. -/
theorem isMixedNashEquilibrium_coordination_iff (μ : Fin 2 → StdSimplex ℝ (Fin 2)) :
    IsMixedNashEquilibrium (fundamentalGame .coordination) μ ↔
      (μ 0 = StdSimplex.single 0 ∧ μ 1 = StdSimplex.single 0) ∨
      (μ 0 = StdSimplex.single 1 ∧ μ 1 = StdSimplex.single 1) ∨
      (μ 0 = StdSimplex.barycenter ∧ μ 1 = StdSimplex.barycenter) := by
  rw [mn_fg_of .coordination 1 (-1) 1 (-1) μ, marginal2_eq_single_zero_iff,
    marginal2_eq_single_zero_iff, marginal2_eq_single_one_iff, marginal2_eq_single_one_iff,
    marginal2_eq_barycenter_iff, marginal2_eq_barycenter_iff]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hp0 := (μ 0).weights_nonneg 0; have hp1 := (μ 0).weights_apply_le_one 0
    have hq0 := (μ 1).weights_nonneg 0; have hq1 := (μ 1).weights_apply_le_one 0
    rcases eq_or_lt_of_le hp0 with hpz | hppos
    · exact (eq_or_lt_of_le hq0).elim (fun hqz ↦ .inr (.inl ⟨hpz.symm, hqz.symm⟩))
        (fun hqpos ↦ by linarith [h3 hqpos])
    · rcases eq_or_lt_of_le hp1 with hpo | hplt
      · exact (eq_or_lt_of_le hq1).elim (fun hqo ↦ .inl ⟨hpo, hqo⟩)
          (fun hqlt ↦ by linarith [h1 hppos, h4 hqlt])
      · have : (μ 1).weights 0 = 1 / 2 := by linarith [h1 hppos, h2 hplt]
        exact .inr (.inr ⟨by linarith [h3 (by linarith), h4 (by linarith)], this⟩)
  · rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
      [simp [hp, hq]; simp [hp, hq]; norm_num [hp, hq]]
/-- `cycle` admits no pure Nash equilibrium. -/
theorem not_isNashEquilibrium_cycle (a : Fin 2 → Fin 2) :
    ¬ IsNashEquilibrium (fundamentalGame .cycle) a := by
  rw [← vec_eta a, isNashEquilibrium_fundamentalGame_iff]
  generalize a 0 = i, a 1 = j; fin_cases i <;> fin_cases j <;> decide
/-- Exact correlated equilibria of `cycle`: unique uniform joint distribution `barycenter`. -/
theorem isCorrelatedEquilibrium_cycle_iff (σ : StdSimplex ℝ (Fin 2 → Fin 2)) :
    IsCorrelatedEquilibrium (fundamentalGame .cycle) σ ↔ σ = StdSimplex.barycenter := by
  rw [ce_fg_of .cycle 1 (-1) (-1) 1 σ, simplex2x2_eq_barycenter_iff]; have hs := simplex2x2_sum σ
  exact ⟨fun ⟨_, _, _, _⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨_, _, _, _⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
/-- Exact mixed Nash equilibria of `cycle`: unique uniform profile `(barycenter, barycenter)`. -/
theorem isMixedNashEquilibrium_cycle_iff (μ : Fin 2 → StdSimplex ℝ (Fin 2)) :
    IsMixedNashEquilibrium (fundamentalGame .cycle) μ ↔ μ = fun _ ↦ StdSimplex.barycenter := by
  rw [mn_fg_of .cycle 1 (-1) (-1) 1 μ]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hp0 := (μ 0).weights_nonneg 0; have hp1 := (μ 0).weights_apply_le_one 0
    have hp_pos : 0 < (μ 0).weights 0 := by
      by_contra h0; linarith [h4 (by linarith [h2 (by linarith)])]
    have hp_lt : (μ 0).weights 0 < 1 := by
      by_contra h1'; linarith [h3 (by linarith [h1 (by linarith)])]
    have hqh : (μ 1).weights 0 = 1 / 2 := by linarith [h1 hp_pos, h2 hp_lt]
    have hph : (μ 0).weights 0 = 1 / 2 := by linarith [h3 (by linarith), h4 (by linarith)]
    exact funext fun i ↦ by
      rcases fin2_eq i with rfl | rfl <;> rw [marginal2_eq_barycenter_iff] <;> assumption
  · subst h; simp [StdSimplex.weights_barycenter_apply]; norm_num
/-- Exact correlated equilibria of `samaritan`: unique point mass `![0, 0]`. -/
theorem isCorrelatedEquilibrium_samaritan_iff (σ : StdSimplex ℝ (Fin 2 → Fin 2)) :
    IsCorrelatedEquilibrium (fundamentalGame .samaritan) σ ↔ σ = StdSimplex.single ![0, 0] :=
  ce_single00_of .samaritan (-1) σ
/-- Exact mixed Nash equilibria of `samaritan`: unique pure profile `(single 0, single 0)`. -/
theorem isMixedNashEquilibrium_samaritan_iff (μ : Fin 2 → StdSimplex ℝ (Fin 2)) :
    IsMixedNashEquilibrium (fundamentalGame .samaritan) μ ↔
      μ 0 = StdSimplex.single 0 ∧ μ 1 = StdSimplex.single 0 :=
  mn_single00_of .samaritan (-1) μ
/-- Exact correlated equilibria of `hazard`: `p10 = 0 ∧ p11 = 0 ∧ p01 ≤ p00`. -/
theorem isCorrelatedEquilibrium_hazard_iff (σ : StdSimplex ℝ (Fin 2 → Fin 2)) :
    IsCorrelatedEquilibrium (fundamentalGame .hazard) σ ↔
      σ.weights ![1, 0] = 0 ∧ σ.weights ![1, 1] = 0 ∧ σ.weights ![0, 1] ≤ σ.weights ![0, 0] := by
  rw [ce_fg_of .hazard 1 (-1) 0 1 σ]; have hw := σ.weights_nonneg
  exact ⟨fun ⟨_, _, _, _⟩ ↦ ⟨by linarith [hw ![1, 0], hw ![1, 1]], by linarith [hw ![1, 1]],
    by linarith⟩, fun ⟨_, _, _⟩ ↦ ⟨by linarith, by linarith, by linarith [hw ![1, 0]], by linarith⟩⟩
/-- Exact mixed Nash equilibria of `hazard`: `μ 0 = single 0 ∧ 1 / 2 ≤ (μ 1).weights 0`. -/
theorem isMixedNashEquilibrium_hazard_iff (μ : Fin 2 → StdSimplex ℝ (Fin 2)) :
    IsMixedNashEquilibrium (fundamentalGame .hazard) μ ↔
      μ 0 = StdSimplex.single 0 ∧ 1 / 2 ≤ (μ 1).weights 0 := by
  rw [mn_fg_of .hazard 1 (-1) 0 1 μ, marginal2_eq_single_zero_iff]
  have hp1 := (μ 0).weights_apply_le_one 0
  refine ⟨fun ⟨h1, h2, _, h4⟩ ↦ ?_, fun ⟨hp, hq⟩ ↦ by simp [hp]; linarith⟩
  have hp : (μ 0).weights 0 = 1 := by
    by_contra h; have hlt := lt_of_le_of_ne hp1 h; linarith [h2 hlt, h4 (by linarith [h2 hlt])]
  exact ⟨hp, by linarith [h1 (by linarith)]⟩
/-- Exact correlated equilibria of `safety`: `p01 = 0 ∧ p10 ≤ p11`. -/
theorem isCorrelatedEquilibrium_safety_iff (σ : StdSimplex ℝ (Fin 2 → Fin 2)) :
    IsCorrelatedEquilibrium (fundamentalGame .safety) σ ↔
      σ.weights ![0, 1] = 0 ∧ σ.weights ![1, 0] ≤ σ.weights ![1, 1] := by
  rw [ce_fg_of .safety 1 (-1) 1 0 σ]; have hw := σ.weights_nonneg
  exact ⟨fun ⟨_, _, _, _⟩ ↦ ⟨by linarith [hw ![0, 1]], by linarith⟩,
    fun ⟨_, _⟩ ↦ ⟨by linarith [hw ![0, 0]], by linarith, by linarith [hw ![0, 0]], by linarith⟩⟩
/-- Exact mixed Nash equilibria of `safety`: `(single 0, single 0)` or `μ 0 = single 1` with
`(μ 1).weights 0 ≤ 1 / 2` (correcting Table 3's `1010` entry to `0011`). -/
theorem isMixedNashEquilibrium_safety_iff (μ : Fin 2 → StdSimplex ℝ (Fin 2)) :
    IsMixedNashEquilibrium (fundamentalGame .safety) μ ↔
      (μ 0 = StdSimplex.single 0 ∧ μ 1 = StdSimplex.single 0) ∨
      (μ 0 = StdSimplex.single 1 ∧ (μ 1).weights 0 ≤ 1 / 2) := by
  rw [mn_fg_of .safety 1 (-1) 1 0 μ, marginal2_eq_single_zero_iff,
    marginal2_eq_single_zero_iff, marginal2_eq_single_one_iff]
  have hp0 := (μ 0).weights_nonneg 0; have hp1 := (μ 0).weights_apply_le_one 0
  have hq1 := (μ 1).weights_apply_le_one 0
  refine ⟨fun ⟨_, h2, _, h4⟩ ↦ ?_,
    by rintro (⟨hp, hq⟩ | ⟨hp, hq⟩) <;> [simp [hp, hq]; (simp [hp]; linarith)]⟩
  rcases eq_or_lt_of_le hp0 with hpz | hppos
  · exact Or.inr ⟨hpz.symm, by linarith [h2 (by linarith)]⟩
  · have hqo : (μ 1).weights 0 = 1 := by by_contra h; linarith [h4 (lt_of_le_of_ne hq1 h)]
    exact Or.inl ⟨by by_contra h; linarith [h2 (lt_of_le_of_ne hp1 h)], hqo⟩
/-- Disproves Table 3 (line 1103) listing mixed Nash support `1010` for `safety`. -/
theorem not_safety_mixedNE_support_1010 : ¬ ∃ μ : Fin 2 → StdSimplex ℝ (Fin 2),
    IsMixedNashEquilibrium (fundamentalGame .safety) μ ∧
      IsMixedSupport μ (mkSupportMask true false true false) := by
  rintro ⟨μ, hne, hsupp⟩
  have h00 : 0 < (productStdSimplex μ).weights ![0, 0] := (hsupp 0 0).mpr rfl
  have h10 : 0 < (productStdSimplex μ).weights ![1, 0] := (hsupp 1 0).mpr rfl
  rw [weights_productStdSimplex_apply, Fin.prod_univ_two] at h00 h10
  rcases (isMixedNashEquilibrium_safety_iff μ).mp hne with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
    simp [h0] at h00 h10
/-- Exact correlated equilibria of `aidos`: `p10 = 0 ∧ p11 = 0`. -/
theorem isCorrelatedEquilibrium_aidos_iff (σ : StdSimplex ℝ (Fin 2 → Fin 2)) :
    IsCorrelatedEquilibrium (fundamentalGame .aidos) σ ↔
      σ.weights ![1, 0] = 0 ∧ σ.weights ![1, 1] = 0 := ce_toprow_of .aidos 1 1 σ
/-- Exact mixed Nash equilibria of `aidos`: `μ 0 = single 0`. -/
theorem isMixedNashEquilibrium_aidos_iff (μ : Fin 2 → StdSimplex ℝ (Fin 2)) :
    IsMixedNashEquilibrium (fundamentalGame .aidos) μ ↔ μ 0 = StdSimplex.single 0 :=
  mn_toprow_of .aidos 1 1 μ
/-- Exact correlated equilibria of `picnic`: unique point mass `![0, 0]`. -/
theorem isCorrelatedEquilibrium_picnic_iff (σ : StdSimplex ℝ (Fin 2 → Fin 2)) :
    IsCorrelatedEquilibrium (fundamentalGame .picnic) σ ↔ σ = StdSimplex.single ![0, 0] :=
  ce_single00_of .picnic 0 σ
/-- Exact mixed Nash equilibria of `picnic`: unique pure profile `(single 0, single 0)`. -/
theorem isMixedNashEquilibrium_picnic_iff (μ : Fin 2 → StdSimplex ℝ (Fin 2)) :
    IsMixedNashEquilibrium (fundamentalGame .picnic) μ ↔
      μ 0 = StdSimplex.single 0 ∧ μ 1 = StdSimplex.single 0 :=
  mn_single00_of .picnic 0 μ
/-- Exact correlated equilibria of `daredevil`: `p11 = 0`. -/
theorem isCorrelatedEquilibrium_daredevil_iff (σ : StdSimplex ℝ (Fin 2 → Fin 2)) :
    IsCorrelatedEquilibrium (fundamentalGame .daredevil) σ ↔ σ.weights ![1, 1] = 0 := by
  rw [ce_fg_of .daredevil 0 1 0 1 σ]; have hw := σ.weights_nonneg
  exact ⟨fun ⟨_, _, _, _⟩ ↦ by linarith [hw ![1, 1]],
    fun _ ↦ ⟨by linarith [hw ![0, 1]], by linarith, by linarith [hw ![1, 0]], by linarith⟩⟩
/-- Exact mixed Nash equilibria of `daredevil`: `μ 0 = single 0 ∨ μ 1 = single 0`. -/
theorem isMixedNashEquilibrium_daredevil_iff (μ : Fin 2 → StdSimplex ℝ (Fin 2)) :
    IsMixedNashEquilibrium (fundamentalGame .daredevil) μ ↔
      μ 0 = StdSimplex.single 0 ∨ μ 1 = StdSimplex.single 0 := by
  rw [mn_fg_of .daredevil 0 1 0 1 μ, marginal2_eq_single_zero_iff, marginal2_eq_single_zero_iff]
  have hp1 := (μ 0).weights_apply_le_one 0; have hq1 := (μ 1).weights_apply_le_one 0
  refine ⟨fun ⟨_, h2, _, _⟩ ↦ ?_, by rintro (h | h) <;> simp [h]⟩
  by_cases hp : (μ 0).weights 0 = 1; · exact Or.inl hp
  exact Or.inr (le_antisymm hq1 (by linarith [h2 (lt_of_le_of_ne hp1 hp)]))
/-- Exact correlated equilibria of `fossick`: `p01 = 0 ∧ p10 = 0`. -/
theorem isCorrelatedEquilibrium_fossick_iff (σ : StdSimplex ℝ (Fin 2 → Fin 2)) :
    IsCorrelatedEquilibrium (fundamentalGame .fossick) σ ↔
      σ.weights ![0, 1] = 0 ∧ σ.weights ![1, 0] = 0 := by
  rw [ce_fg_of .fossick 1 0 1 0 σ]; have hw := σ.weights_nonneg
  exact ⟨fun ⟨_, _, _, _⟩ ↦ ⟨by linarith [hw ![0, 1]], by linarith [hw ![1, 0]]⟩,
    fun ⟨_, _⟩ ↦ ⟨by linarith [hw ![0, 0]], by linarith, by linarith [hw ![0, 0]], by linarith⟩⟩
/-- Exact mixed Nash equilibria of `fossick`: pure diagonal profiles only. -/
theorem isMixedNashEquilibrium_fossick_iff (μ : Fin 2 → StdSimplex ℝ (Fin 2)) :
    IsMixedNashEquilibrium (fundamentalGame .fossick) μ ↔
      (μ 0 = StdSimplex.single 0 ∧ μ 1 = StdSimplex.single 0) ∨
      (μ 0 = StdSimplex.single 1 ∧ μ 1 = StdSimplex.single 1) := by
  rw [mn_fg_of .fossick 1 0 1 0 μ, marginal2_eq_single_zero_iff, marginal2_eq_single_zero_iff,
    marginal2_eq_single_one_iff, marginal2_eq_single_one_iff]
  have hp0 := (μ 0).weights_nonneg 0; have hp1 := (μ 0).weights_apply_le_one 0
  have hq0 := (μ 1).weights_nonneg 0; have hq1 := (μ 1).weights_apply_le_one 0
  refine ⟨fun ⟨_, h2, _, h4⟩ ↦ ?_, by rintro (⟨hp, hq⟩ | ⟨hp, hq⟩) <;> simp [hp, hq]⟩
  rcases eq_or_lt_of_le hp0 with hpz | hppos
  · exact Or.inr ⟨hpz.symm, le_antisymm (by linarith [h2 (by linarith)]) hq0⟩
  · have hqo : (μ 1).weights 0 = 1 := by by_contra h; linarith [h4 (lt_of_le_of_ne hq1 h)]
    exact Or.inl ⟨by by_contra h; linarith [h2 (lt_of_le_of_ne hp1 h)], hqo⟩
/-- Exact correlated equilibria of `heist`: `p10 = 0 ∧ p11 = 0`. -/
theorem isCorrelatedEquilibrium_heist_iff (σ : StdSimplex ℝ (Fin 2 → Fin 2)) :
    IsCorrelatedEquilibrium (fundamentalGame .heist) σ ↔
      σ.weights ![1, 0] = 0 ∧ σ.weights ![1, 1] = 0 := ce_toprow_of .heist 0 1 σ
/-- Exact mixed Nash equilibria of `heist`: `μ 0 = single 0`. -/
theorem isMixedNashEquilibrium_heist_iff (μ : Fin 2 → StdSimplex ℝ (Fin 2)) :
    IsMixedNashEquilibrium (fundamentalGame .heist) μ ↔ μ 0 = StdSimplex.single 0 :=
  mn_toprow_of .heist 0 1 μ
/-- Exact correlated equilibria of `ignorance`: `p10 = 0 ∧ p11 = 0`. -/
theorem isCorrelatedEquilibrium_ignorance_iff (σ : StdSimplex ℝ (Fin 2 → Fin 2)) :
    IsCorrelatedEquilibrium (fundamentalGame .ignorance) σ ↔
      σ.weights ![1, 0] = 0 ∧ σ.weights ![1, 1] = 0 := ce_toprow_of .ignorance 1 0 σ
/-- Exact mixed Nash equilibria of `ignorance`: `μ 0 = single 0`. -/
theorem isMixedNashEquilibrium_ignorance_iff (μ : Fin 2 → StdSimplex ℝ (Fin 2)) :
    IsMixedNashEquilibrium (fundamentalGame .ignorance) μ ↔ μ 0 = StdSimplex.single 0 :=
  mn_toprow_of .ignorance 1 0 μ
/-- Exact correlated equilibria of `horseplay`: `p01 ≤ p00 ∧ p10 ≤ p11`. -/
theorem isCorrelatedEquilibrium_horseplay_iff (σ : StdSimplex ℝ (Fin 2 → Fin 2)) :
    IsCorrelatedEquilibrium (fundamentalGame .horseplay) σ ↔
      σ.weights ![0, 1] ≤ σ.weights ![0, 0] ∧ σ.weights ![1, 0] ≤ σ.weights ![1, 1] := by
  rw [ce_fg_of .horseplay 1 (-1) 0 0 σ]
  exact ⟨fun ⟨_, _, _, _⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith, by simp, by simp⟩⟩
/-- Exact mixed Nash equilibria of `horseplay`. -/
theorem isMixedNashEquilibrium_horseplay_iff (μ : Fin 2 → StdSimplex ℝ (Fin 2)) :
    IsMixedNashEquilibrium (fundamentalGame .horseplay) μ ↔
      (μ 0 = StdSimplex.single 0 ∧ 1 / 2 ≤ (μ 1).weights 0) ∨
      (μ 0 = StdSimplex.single 1 ∧ (μ 1).weights 0 ≤ 1 / 2) ∨ (μ 1).weights 0 = 1 / 2 := by
  rw [mn_fg_of .horseplay 1 (-1) 0 0 μ, marginal2_eq_single_zero_iff, marginal2_eq_single_one_iff]
  have hp0 := (μ 0).weights_nonneg 0; have hp1 := (μ 0).weights_apply_le_one 0
  refine ⟨fun ⟨h1, h2, _, _⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_lt_of_le hp0 with hpz | hppos
    · exact Or.inr (Or.inl ⟨hpz.symm, by linarith [h2 (by linarith)]⟩)
    · rcases eq_or_lt_of_le hp1 with hpo | hplt
      · exact Or.inl ⟨hpo, by linarith [h1 hppos]⟩
      · exact Or.inr (Or.inr (by linarith [h1 hppos, h2 hplt]))
  · rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩ | hq <;>
      [(simp [hp]; linarith); (simp [hp]; linarith); (simp [hq]; norm_num)]
/-- Exact correlated equilibria of `dress`: `p10 = 0`. -/
theorem isCorrelatedEquilibrium_dress_iff (σ : StdSimplex ℝ (Fin 2 → Fin 2)) :
    IsCorrelatedEquilibrium (fundamentalGame .dress) σ ↔ σ.weights ![1, 0] = 0 := by
  rw [ce_fg_of .dress 1 0 0 0 σ]; have hw := σ.weights_nonneg
  exact ⟨fun ⟨_, _, _, _⟩ ↦ by linarith [hw ![1, 0]],
    fun _ ↦ ⟨by linarith [hw ![0, 0]], by linarith, by simp, by simp⟩⟩
/-- Exact mixed Nash equilibria of `dress`: `μ 0 = single 0 ∨ μ 1 = single 1`. -/
theorem isMixedNashEquilibrium_dress_iff (μ : Fin 2 → StdSimplex ℝ (Fin 2)) :
    IsMixedNashEquilibrium (fundamentalGame .dress) μ ↔
      μ 0 = StdSimplex.single 0 ∨ μ 1 = StdSimplex.single 1 := by
  rw [mn_fg_of .dress 1 0 0 0 μ, marginal2_eq_single_zero_iff, marginal2_eq_single_one_iff]
  have hp1 := (μ 0).weights_apply_le_one 0; have hq0 := (μ 1).weights_nonneg 0
  refine ⟨fun ⟨_, h2, _, _⟩ ↦ ?_, by rintro (h | h) <;> simp [h]⟩
  by_cases hp : (μ 0).weights 0 = 1; · exact Or.inl hp
  exact Or.inr (le_antisymm (by linarith [h2 (lt_of_le_of_ne hp1 hp)]) hq0)
/-- Every joint distribution and every mixed profile is an equilibrium of `null`. -/
theorem isEquilibrium_null (σ : StdSimplex ℝ (Fin 2 → Fin 2))
    (μ : Fin 2 → StdSimplex ℝ (Fin 2)) :
    IsCorrelatedEquilibrium (fundamentalGame .null) σ ∧
      IsMixedNashEquilibrium (fundamentalGame .null) μ :=
  ⟨by rw [ce_fg_of .null 0 0 0 0 σ]; simp, by rw [mn_fg_of .null 0 0 0 0 μ]; simp⟩

private theorem mixedSupport_of {G : Game2x2} (p q : ℝ) {b00 b01 b10 b11 : Bool}
    (hp0 : 0 ≤ p := by norm_num) (hp1 : p ≤ 1 := by norm_num)
    (hq0 : 0 ≤ q := by norm_num) (hq1 : q ≤ 1 := by norm_num)
    (hne : IsMixedNashEquilibrium G ![mkMarginal2 p hp0 hp1, mkMarginal2 q hq0 hq1])
    (h00 : 0 < p * q ↔ b00 = true := by norm_num)
    (h01 : 0 < p * (1 - q) ↔ b01 = true := by norm_num)
    (h10 : 0 < (1 - p) * q ↔ b10 = true := by norm_num)
    (h11 : 0 < (1 - p) * (1 - q) ↔ b11 = true := by norm_num) :
    ∃ μ, IsMixedNashEquilibrium G μ ∧ IsMixedSupport μ (mkSupportMask b00 b01 b10 b11) :=
  ⟨_, hne, fun i j ↦ by
    rw [weights_productStdSimplex_apply, Fin.prod_univ_two]
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;> simpa⟩
private theorem mkMarginal2_one : mkMarginal2 1 zero_le_one le_rfl = StdSimplex.single 0 :=
  (marginal2_eq_single_zero_iff _).mpr (by simp)
private theorem mkMarginal2_zero : mkMarginal2 0 le_rfl zero_le_one = StdSimplex.single 1 :=
  (marginal2_eq_single_one_iff _).mpr (by simp)

/-- Non-pure mixed Nash equilibrium support witnesses matching Table 3 (with `0011` for
`safety`). -/
theorem exists_mixedNE_supports :
    (∃ μ, IsMixedNashEquilibrium (fundamentalGame .hazard) μ ∧
      IsMixedSupport μ (mkSupportMask true true false false)) ∧
    (∃ μ, IsMixedNashEquilibrium (fundamentalGame .safety) μ ∧
      IsMixedSupport μ (mkSupportMask false false true true)) ∧
    (∃ μ, IsMixedNashEquilibrium (fundamentalGame .daredevil) μ ∧
      IsMixedSupport μ (mkSupportMask true true false false)) ∧
    (∃ μ, IsMixedNashEquilibrium (fundamentalGame .daredevil) μ ∧
      IsMixedSupport μ (mkSupportMask true false true false)) ∧
    (∃ μ, IsMixedNashEquilibrium (fundamentalGame .horseplay) μ ∧
      IsMixedSupport μ (mkSupportMask true true false false)) ∧
    (∃ μ, IsMixedNashEquilibrium (fundamentalGame .horseplay) μ ∧
      IsMixedSupport μ (mkSupportMask false false true true)) ∧
    (∃ μ, IsMixedNashEquilibrium (fundamentalGame .horseplay) μ ∧
      IsMixedSupport μ (mkSupportMask true true true true)) ∧
    (∃ μ, IsMixedNashEquilibrium (fundamentalGame .dress) μ ∧
      IsMixedSupport μ (mkSupportMask true true false false)) ∧
    (∃ μ, IsMixedNashEquilibrium (fundamentalGame .dress) μ ∧
      IsMixedSupport μ (mkSupportMask false true false true)) := by
  let m1 := mkMarginal2_one; let m0 := mkMarginal2_zero
  let hsf := isMixedNashEquilibrium_safety_iff; let hhp := isMixedNashEquilibrium_horseplay_iff
  exact ⟨mixedSupport_of 1 (1/2) (hne := (isMixedNashEquilibrium_hazard_iff _).mpr ⟨m1, by simp⟩),
    mixedSupport_of 0 (1/2) (hne := (hsf _).mpr (.inr ⟨m0, by simp⟩)),
    mixedSupport_of 1 (1/2) (hne := (isMixedNashEquilibrium_daredevil_iff _).mpr (.inl m1)),
    mixedSupport_of (1/2) 1 (hne := (isMixedNashEquilibrium_daredevil_iff _).mpr (.inr m1)),
    mixedSupport_of 1 (1/2) (hne := (hhp _).mpr (.inl ⟨m1, by simp⟩)),
    mixedSupport_of 0 (1/2) (hne := (hhp _).mpr (.inr (.inl ⟨m0, by simp⟩))),
    mixedSupport_of (1/2) (1/2) (hne := (hhp _).mpr (.inr (.inr (by simp)))),
    mixedSupport_of 1 (1/2) (hne := (isMixedNashEquilibrium_dress_iff _).mpr (.inl m1)),
    mixedSupport_of (1/2) 0 (hne := (isMixedNashEquilibrium_dress_iff _).mpr (.inr m0))⟩

private def ceMaskCount (c : FundamentalClass) : ℝ :=
  (if tableCESupport c (0, 0) then 1 else 0) + (if tableCESupport c (0, 1) then 1 else 0) +
  (if tableCESupport c (1, 0) then 1 else 0) + (if tableCESupport c (1, 1) then 1 else 0)
private theorem ceMaskCount_pos (c : FundamentalClass) : 0 < ceMaskCount c := by
  cases c <;> norm_num [ceMaskCount, tableCESupport]
private noncomputable def ceWitness (c : FundamentalClass) : StdSimplex ℝ (Fin 2 → Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm fun a ↦
    if tableCESupport c (a 0, a 1) then 1 / ceMaskCount c else 0
  nonneg _ := by dsimp; split_ifs <;> [exact (div_pos one_pos (ceMaskCount_pos c)).le; rfl]
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), sum_profiles2x2_vec]
    cases c <;> norm_num [ceMaskCount, tableCESupport]
private theorem ceWitness_weights (c : FundamentalClass) (i j : Fin 2) :
    (ceWitness c).weights ![i, j] =
      if tableCESupport c (i, j) then 1 / ceMaskCount c else 0 := by
  simp [ceWitness]

/-- Master Table 3 theorem: every fundamental class `c` realizes `tableCESupport c` as its exact
correlated-equilibrium support union. -/
theorem isCESupportUnion_fundamentalGame (c : FundamentalClass) :
    IsCESupportUnion (fundamentalGame c) (tableCESupport c) := by
  refine ⟨fun σ hσ i j hij ↦ Bool.eq_true_of_not_eq_false fun hf ↦ ?_,
    ceWitness c, ?_, fun i j ↦ ?_⟩
  · rw [fundamentalGame_eq_ternaryPayoff, canonicalTernary_eq,
      isCorrelatedEquilibrium_ternary_iff] at hσ
    have h00 := σ.weights_nonneg ![0, 0]; have h01 := σ.weights_nonneg ![0, 1]
    have h10 := σ.weights_nonneg ![1, 0]; have h11 := σ.weights_nonneg ![1, 1]
    cases c <;> simp at hσ <;>
      rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
      simp [tableCESupport, mkSupportMask] at hf <;> linarith
  · rw [fundamentalGame_eq_ternaryPayoff, canonicalTernary_eq, isCorrelatedEquilibrium_ternary_iff]
    cases c <;> simp [ceWitness_weights, ceMaskCount, tableCESupport]
    all_goals norm_num
  · rw [ceWitness_weights]; split_ifs with h
    · simpa [h] using div_pos one_pos (ceMaskCount_pos c)
    · simp [h]

private theorem permTernaryVertexEquiv_val (k : Fin 8) (i j : Fin 2) :
    permTernaryVertexEquiv k (i, j) = match k with
      | 0 => (i, j) | 1 => (1 - i, j) | 2 => (i, 1 - j) | 3 => (1 - i, 1 - j)
      | 4 => (j, i) | 5 => (j, 1 - i) | 6 => (1 - j, i) | 7 => (1 - j, 1 - i) := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl
private theorem permTernaryVertexEquiv_symm_val (k : Fin 8) (i j : Fin 2) :
    (permTernaryVertexEquiv k).symm (i, j) = match k with
      | 0 => (i, j) | 1 => (1 - i, j) | 2 => (i, 1 - j) | 3 => (1 - i, 1 - j)
      | 4 => (j, i) | 5 => (1 - j, i) | 6 => (j, 1 - i) | 7 => (1 - j, 1 - i) := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl
private theorem permTernary_val (k : Fin 8) (t : Ternary2x2) : permTernary k t = match k with
    | 0 => t | 1 => (-t.1, -t.2.1, t.2.2.2, t.2.2.1)
    | 2 => (t.2.1, t.1, -t.2.2.1, -t.2.2.2) | 3 => (-t.2.1, -t.1, -t.2.2.2, -t.2.2.1)
    | 4 => (t.2.2.1, t.2.2.2, t.1, t.2.1) | 5 => (t.2.2.2, t.2.2.1, -t.1, -t.2.1)
    | 6 => (-t.2.2.1, -t.2.2.2, t.2.1, t.1) | 7 => (-t.2.2.2, -t.2.2.1, -t.2.1, -t.1) := by
  fin_cases k <;> rfl

private noncomputable def mapDist2x2 (e : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2)
    (σ : StdSimplex ℝ (Fin 2 → Fin 2)) : StdSimplex ℝ (Fin 2 → Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm fun a ↦
    let p := e (a 0, a 1); σ.weights ![p.1, p.2]
  nonneg _ := σ.weights_nonneg _
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), sum_profiles2x2_vec]
    have h := e.sum_comp (fun uv : Fin 2 × Fin 2 ↦ σ.weights ![uv.1, uv.2])
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at h
    simp; linarith [simplex2x2_sum σ]
private theorem mapDist2x2_weights (e : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2)
    (σ : StdSimplex ℝ (Fin 2 → Fin 2)) (i j : Fin 2) :
    (mapDist2x2 e σ).weights ![i, j] = σ.weights ![(e (i, j)).1, (e (i, j)).2] := by
  simp [mapDist2x2]
private theorem mapDist2x2_symm (e : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2)
    (τ : StdSimplex ℝ (Fin 2 → Fin 2)) : mapDist2x2 e (mapDist2x2 e.symm τ) = τ := by
  ext a; rw [← vec_eta a, mapDist2x2_weights, mapDist2x2_weights]; simp [Prod.mk.eta, vec_eta]

private theorem isCorrelatedEquilibrium_permTernary_iff (k : Fin 8) (t : Ternary2x2)
    (σ : StdSimplex ℝ (Fin 2 → Fin 2)) :
    IsCorrelatedEquilibrium (ternaryPayoff (permTernary k t)) σ ↔
      IsCorrelatedEquilibrium (ternaryPayoff t) (mapDist2x2 (permTernaryVertexEquiv k) σ) := by
  rw [isCorrelatedEquilibrium_ternary_iff, isCorrelatedEquilibrium_ternary_iff]
  have hs0 : (1 : Fin 2) - 0 = 1 := rfl; have hs1 : (1 : Fin 2) - 1 = 0 := rfl
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 from by
      fin_cases k <;> simp) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mapDist2x2_weights, permTernary_val, permTernaryVertexEquiv_val,
      SignType.coe_neg, hs0, hs1] <;>
    exact ⟨fun ⟨_, _, _, _⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
      fun ⟨_, _, _, _⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

private theorem isCESupportUnion_permTernary {c : FundamentalClass}
    (h : IsCESupportUnion (fundamentalGame c) (tableCESupport c)) (k : Fin 8) :
    IsCESupportUnion (ternaryPayoff (permTernary k (canonicalTernary c)))
      (fun uv ↦ tableCESupport c ((permTernaryVertexEquiv k).symm uv)) := by
  let e := permTernaryVertexEquiv k
  have inv_eq (i j : Fin 2) (σ : StdSimplex ℝ (Fin 2 → Fin 2)) :
      (mapDist2x2 e σ).weights ![(e.symm (i, j)).1, (e.symm (i, j)).2] = σ.weights ![i, j] := by
    rw [mapDist2x2_weights]; simp
  refine ⟨fun σ hσ i j hij ↦ ?_, ?_⟩
  · simpa using h.1 (mapDist2x2 e σ) ((isCorrelatedEquilibrium_permTernary_iff k _ σ).mp hσ)
      (e.symm (i, j)).1 (e.symm (i, j)).2 (by rw [inv_eq]; exact hij)
  · obtain ⟨τ, hτ, hsupp⟩ := h.2; have hpi := mapDist2x2_symm e τ
    refine ⟨mapDist2x2 e.symm τ, (isCorrelatedEquilibrium_permTernary_iff k _ _).mpr
      (by rw [hpi]; exact hτ), fun i j ↦ ?_⟩
    rw [← inv_eq i j _, hpi]; simpa using hsupp (e.symm (i, j)).1 (e.symm (i, j)).2

private def realizeMask : Bool → Bool → Bool → Bool → FundamentalClass × Fin 8
  | false, false, false, true => (.dominant, 3) | false, false, true, false => (.dominant, 1)
  | false, false, true, true => (.hazard, 1) | false, true, false, false => (.dominant, 2)
  | false, true, false, true => (.hazard, 5) | false, true, true, false => (.fossick, 1)
  | false, true, true, true => (.daredevil, 3) | true, false, false, false => (.dominant, 0)
  | true, false, false, true => (.fossick, 0) | true, false, true, false => (.hazard, 4)
  | true, false, true, true => (.daredevil, 1) | true, true, false, false => (.hazard, 0)
  | true, true, false, true => (.daredevil, 2) | true, true, true, false => (.daredevil, 0)
  | true, true, true, true => (.coordination, 0) | false, false, false, false => (.null, 0)

private theorem realizeMask_spec (b00 b01 b10 b11 : Bool)
    (hne : b00 = true ∨ b01 = true ∨ b10 = true ∨ b11 = true) (i j : Fin 2) :
    let p := realizeMask b00 b01 b10 b11
    tableCESupport p.1 ((permTernaryVertexEquiv p.2).symm (i, j)) =
      mkSupportMask b00 b01 b10 b11 (i, j) := by
  cases b00 <;> cases b01 <;> cases b10 <;> cases b11 <;> fin_cases i <;> fin_cases j <;>
    simp_all [realizeMask, tableCESupport, permTernaryVertexEquiv_symm_val]

/-- Figure 14 (`\label{fig:equilibrium_support}`, line 1802): every one of the 15 nonempty subsets
of the $2\times 2$ strategy grid is realized as the exact correlated-equilibrium support union of
some $2\times 2$ game. -/
theorem exists_game2x2_isCESupportUnion_of_nonempty (m : Fin 2 × Fin 2 → Bool)
    (hne : ∃ ij, m ij = true) : ∃ G : Game2x2, IsCESupportUnion G m := by
  rcases hne with ⟨⟨i₀, j₀⟩, hij⟩
  have hor : m (0, 0) = true ∨ m (0, 1) = true ∨ m (1, 0) = true ∨ m (1, 1) = true := by
    fin_cases i₀ <;> fin_cases j₀ <;> simp_all
  let p := realizeMask (m (0, 0)) (m (0, 1)) (m (1, 0)) (m (1, 1))
  refine ⟨ternaryPayoff (permTernary p.2 (canonicalTernary p.1)), ?_⟩
  have hm : m = fun uv ↦ tableCESupport p.1 ((permTernaryVertexEquiv p.2).symm uv) := by
    funext ⟨i, j⟩; rw [realizeMask_spec _ _ _ _ hor i j]; fin_cases i <;> fin_cases j <;> rfl
  rw [hm]; exact isCESupportUnion_permTernary (isCESupportUnion_fundamentalGame p.1) p.2

end Papers.arxiv_2304_09978

end

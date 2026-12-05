module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niall F. Robertson, Albert Akhriev, Jiri
   Vala, Sergiy Zhuk, "Approximate Quantum Compiling for Quantum Simulation: A Tensor Network
   based approach", arXiv:2301.08609, https://arxiv.org/abs/2301.08609, DOI:
   https://doi.org/10.1145/3731251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08609.Defs
public import Papers.arxiv_2301_08609.CostFunction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Barren-plateau and truncated local cost gradient variance (App. A, Eq. (15)–(17))

This module formalizes the gradient-variance analysis of Appendix A (`main.tex:303–322`) of
Robertson, Akhriev, Vala, and Zhuk (`arXiv:2301.08609`) on the product X-rotation ansatz
`V(θ) = ⨂_{m=0}^{n-1} R_x(θ_m)` (`rxProductAnsatz`) targeting `|0⋯0⟩` under i.i.d. uniform angles
`θ_m ~ Unif([0, 2π])`.

## Main definitions

* `weightDiff`: weight-difference coefficients `c_r = α_r - α_{r+1}` (`α_0 = 1`, `α_{k+1} = 0`)
  governing `∂/∂θ_j C_L^{(k)}(α)`.
* `gradTruncatedLocalCost`, `gradHilbertSchmidtCost`, `gradLocalHilbertSchmidtCost`,
  `gradMarginalizedCost`: exact closed-form partial derivatives with respect to `θ_j`.
* `uniformAngleMeasure`, `uniformAnglesMeasure`: canonical normalized uniform probability measure
  on `[0, 2π]` and `[0, 2π]^n` (`Measure.pi`).

## Main results

* **Exact overlaps and derivatives (Eq. (15)–(16))**: `rxProductAnsatz_apply`,
  `bitFlipOverlapSq_rxProductAnsatz`, `localHilbertSchmidtCost_rxProductAnsatz`,
  `marginalizedCost_rxProductAnsatz`, `hasDerivAt_truncatedLocalCost_rxProduct`,
  `hasDerivAt_hilbertSchmidtStateCost_rxProduct`, `hasDerivAt_localHilbertSchmidtCost_rxProduct`,
  and `hasDerivAt_marginalizedCost_rxProduct`.
* **Zero mean & exact closed-form gradient variances**: `mean_grad_truncatedLocalCost_eq_zero`,
  `var_grad_truncatedLocalCost`, `var_grad_hilbertSchmidtStateCost` (`(1/8) (3/8)^{n-1}`,
  Eq. (15)–(17)), `var_grad_localHilbertSchmidtCost` (`1 / (8 n²)`, polynomial escape),
  `var_grad_truncatedLocalCost1` (exact `k = 1` formula), `var_grad_truncatedLocalCost1_gt_hs`
  (strict improvement over `C_hs` for `n ≥ 4, α > 0`), and `var_grad_marginalizedCost`
  (`(1/8) (3/8)^{n - k - 1}`, exact `8/3` factor per increment in `var_grad_marginalizedCost_succ`).
* **Exact counterexamples to constant `8/3` scaling for symmetric `C_L^{(k)}(α)` (Eq. (17),
  `main.tex:315–319`)**: `truncatedLocalCost_var_not_const_factor_three` and
  `truncatedLocalCost_var_not_const_factor_four`.
-/

public section

namespace Papers.arxiv_2301_08609

open Matrix Finset Cslib.Quantum MeasureTheory

/-! ### Exact overlaps of the product X-rotation ansatz `V(θ) = ⨂ R_x(θ_m)` (Eq. (15)) -/

private theorem place_rotXGate_eq_siteOp (n : ℕ) (j : Fin n) (t : ℝ) :
    (place (singleWire j) (rotXGate t) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      siteOp n j (rotXMatrix t) := by
  ext y x
  rw [place_apply, siteOp_apply]
  have hiff : (∀ k, (¬∃ i : Fin 1, singleWire j i = k) → y k = x k) ↔
      (∀ k, k ≠ j → y k = x k) := by
    constructor
    · intro h k hkj; exact h k fun ⟨i, hi⟩ => hkj (by simpa [singleWire_apply] using hi.symm)
    · intro h k hk; exact h k fun heq => hk ⟨0, by simpa [singleWire_apply] using heq.symm⟩
  by_cases hc : ∀ k, k ≠ j → y k = x k
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc, rotXGate_apply]
    simp [Function.comp_apply, singleWire_apply]
  · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]

/-- Entrywise product formula for `rxProductAnsatz n θ`:
`(V(θ))_{y, x} = ∏_{m=0}^{n-1} (R_x(θ_m))_{y_m, x_m}` (Eq. (15), `main.tex:305–307`). -/
theorem rxProductAnsatz_apply (n : ℕ) (θ : Fin n → ℝ) (y x : Fin n → Bool) :
    (rxProductAnsatz n θ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      ∏ m : Fin n, rotXMatrix (θ m) (y m) (x m) := by
  have hlist : ∀ (l : List (Fin n)), l.Nodup → ∀ y x : Fin n → Bool,
      (Circuit.matrix (l.map fun j => (⟨1, rotXGate (θ j), singleWire j⟩ : PlacedGate n)) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
        if ∀ k, k ∉ l → y k = x k then ∏ m ∈ l.toFinset, rotXMatrix (θ m) (y m) (x m) else 0 := by
    intro l hl
    induction l with
    | nil =>
      intro y x
      simp only [List.map_nil, Circuit.matrix_nil, Submonoid.coe_one, Matrix.one_apply,
        List.not_mem_nil, not_false_eq_true, forall_const, List.toFinset_nil, Finset.prod_empty]
      have hiff : (y = x) ↔ (∀ k : Fin n, y k = x k) := funext_iff
      exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
    | cons a tl ih =>
      rw [List.nodup_cons] at hl
      intro y x
      simp only [List.map_cons, Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply]
      have hpa : ((⟨1, rotXGate (θ a), singleWire a⟩ : PlacedGate n).matrix :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = siteOp n a (rotXMatrix (θ a)) :=
        place_rotXGate_eq_siteOp n a (θ a)
      rw [hpa]
      let z0 : Fin n → Bool := Function.update x a (y a)
      rw [Finset.sum_eq_single z0]
      · rw [ih hl.2 y z0, siteOp_apply]
        have hzx : ∀ j : Fin n, j ≠ a → z0 j = x j := fun j hj => by simp [z0, hj]
        rw [ite_eq_left hzx]
        have hiff : (∀ k, k ∉ tl → y k = z0 k) ↔ (∀ k, k ∉ a :: tl → y k = x k) := by
          constructor
          · intro h k hk
            simp only [List.mem_cons, not_or] at hk
            have := h k hk.2
            simpa [z0, hk.1] using this
          · intro h k hk
            by_cases hka : k = a
            · subst hka; simp [z0]
            · simp only [z0, Function.update_of_ne hka]
              exact h k (by simp [hka, hk])
        by_cases hc : ∀ k, k ∉ a :: tl → y k = x k
        · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc, List.toFinset_cons,
            Finset.prod_insert (by simpa using hl.1)]
          have hza : z0 a = y a := Function.update_self a (y a) x
          have hprod : ∏ m ∈ tl.toFinset, rotXMatrix (θ m) (y m) (z0 m) =
              ∏ m ∈ tl.toFinset, rotXMatrix (θ m) (y m) (x m) :=
            Finset.prod_congr rfl fun m hm => by
              have hma : m ≠ a := fun h => hl.1 (h ▸ List.mem_toFinset.mp hm)
              rw [hzx m hma]
          rw [hza, hprod, mul_comm]
        · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc, zero_mul]
      · intro z _ hz
        by_cases hzx : ∀ j : Fin n, j ≠ a → z j = x j
        · have hne_a : z a ≠ y a := by
            intro heq
            apply hz
            funext k
            by_cases hka : k = a
            · subst hka; simp [z0, heq]
            · simp [z0, hka, hzx k hka]
          rw [ih hl.2 y z]
          have hnot : ¬(∀ k, k ∉ tl → y k = z k) := fun h => hne_a (h a hl.1).symm
          rw [ite_eq_right hnot, zero_mul]
        · rw [siteOp_apply, ite_eq_right hzx, mul_zero]
      · intro h; exact absurd (Finset.mem_univ z0) h
  rw [rxProductAnsatz_eq, hlist (List.finRange n) (List.nodup_finRange n) y x]
  have hall : ∀ k : Fin n, k ∉ List.finRange n → y k = x k := fun k hk =>
    absurd (List.mem_finRange k) hk
  rw [ite_eq_left hall]
  have hfin : (List.finRange n).toFinset = Finset.univ := by ext m; simp
  rw [hfin]

/-- Exact bit-flip overlap probability for `rxProductAnsatz n θ` targeting `|0⋯0⟩`:
`|⟨0| (∏_{j ∈ S} X_j) V(θ)† |0⟩|² = ∏_{m ∈ S} sin²(θ_m / 2) · ∏_{m ∉ S} cos²(θ_m / 2)`. -/
theorem bitFlipOverlapSq_rxProductAnsatz (n : ℕ) (S : Finset (Fin n)) (θ : Fin n → ℝ) :
    bitFlipOverlapSq S (rxProductAnsatz n θ) (zeroState n) =
      ∏ m : Fin n, if m ∈ S then (Real.sin (θ m / 2)) ^ 2 else (Real.cos (θ m / 2)) ^ 2 := by
  rw [bitFlipOverlapSq_eq_norm_sq_apply]
  have hentry :
      (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
        (rxProductAnsatz n θ : Matrix _ _ ℂ)ᴴ (zeroState n)).ofLp (fun j => decide (j ∈ S)) =
      ∏ m : Fin n, star (rotXMatrix (θ m) false (decide (m ∈ S))) := by
    change (((rxProductAnsatz n θ : Matrix _ _ ℂ)ᴴ *ᵥ (zeroState n).ofLp)
      (fun j => decide (j ∈ S))) = _
    rw [mulVec, dotProduct, zeroState_eq]
    rw [Finset.sum_eq_single (fun _ : Fin n => false)]
    · rw [ket_apply, ite_eq_left rfl, mul_one, conjTranspose_apply, rxProductAnsatz_apply,
        star_prod]
    · intro z _ hz
      rw [ket_apply, ite_eq_right hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hentry, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [norm_star, rotXMatrix_apply]
  by_cases hm : m ∈ S
  · simp only [hm, decide_true, Bool.false_eq_true, ↓reduceIte, norm_mul, norm_neg,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · simp only [hm, decide_false, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem sum_powerset_prod_ite {α : Type*} [DecidableEq α] (s : Finset α)
    (p q : α → ℝ) :
    ∑ T ∈ s.powerset, ∏ m ∈ s, (if m ∈ T then q m else p m) = ∏ m ∈ s, (p m + q m) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.prod_insert ha, Finset.sum_image]
      · have h1 : ∑ T ∈ s.powerset, ∏ m ∈ insert a s, (if m ∈ T then q m else p m) =
            p a * ∑ T ∈ s.powerset, ∏ m ∈ s, (if m ∈ T then q m else p m) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T hT => ?_
          have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
          rw [Finset.prod_insert ha, ite_eq_right haT]
        have h2 : ∑ T ∈ s.powerset, ∏ m ∈ insert a s, (if m ∈ insert a T then q m else p m) =
            q a * ∑ T ∈ s.powerset, ∏ m ∈ s, (if m ∈ T then q m else p m) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T hT => ?_
          rw [Finset.prod_insert ha, ite_eq_left (Finset.mem_insert_self a T)]
          congr 1
          refine Finset.prod_congr rfl fun m hm => ?_
          have hma : m ≠ a := fun heq => ha (heq ▸ hm)
          simp [hma]
        rw [h1, h2, ih]
        ring
      · intro T₁ hT₁ T₂ hT₂ heq
        have ha1 : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
        have ha2 : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
        ext x
        have hx := Finset.ext_iff.mp heq x
        by_cases hxa : x = a
        · subst hxa; simp [ha1, ha2]
        · simpa [hxa] using hx
    · rw [Finset.disjoint_left]
      intro T hT hT'
      rcases Finset.mem_image.mp hT' with ⟨U, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a U))

/-- Exact closed form of `localHilbertSchmidtCost` on `rxProductAnsatz n θ`:
`C_lhs^state(V(θ), |0⟩) = (1 / n) ∑_{m=0}^{n-1} sin²(θ_m / 2)`. -/
theorem localHilbertSchmidtCost_rxProductAnsatz {n : ℕ} (hn : 1 ≤ n) (θ : Fin n → ℝ) :
    localHilbertSchmidtCost (rxProductAnsatz n θ) (zeroState n) =
      (1 / (n : ℝ)) * ∑ m : Fin n, (Real.sin (θ m / 2)) ^ 2 := by
  have h0norm : ‖zeroState n‖ = 1 := by rw [zeroState_eq]; exact norm_ket _
  rw [localHilbertSchmidtCost_eq_weighted_sum hn _ _ h0norm]
  congr 1
  simp_rw [bitFlipOverlapSq_rxProductAnsatz]
  let p : Fin n → ℝ := fun m => (Real.cos (θ m / 2)) ^ 2
  let q : Fin n → ℝ := fun m => (Real.sin (θ m / 2)) ^ 2
  have hpq : ∀ m : Fin n, p m + q m = 1 := fun m => Real.cos_sq_add_sin_sq (θ m / 2)
  have hcard : ∀ S : Finset (Fin n),
      (S.card : ℝ) * ∏ m : Fin n, (if m ∈ S then q m else p m) =
        ∑ j : Fin n, if j ∈ S then ∏ m : Fin n, (if m ∈ S then q m else p m) else 0 := by
    intro S
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : Finset.univ.filter (fun j : Fin n => j ∈ S) = S := by ext j; simp
    rw [hfilt]
  calc ∑ S : Finset (Fin n), (S.card : ℝ) * ∏ m : Fin n, (if m ∈ S then q m else p m)
      = ∑ S : Finset (Fin n),
          ∑ j : Fin n, if j ∈ S then ∏ m : Fin n, (if m ∈ S then q m else p m) else 0 :=
        Finset.sum_congr rfl fun S _ => hcard S
    _ = ∑ j : Fin n,
          ∑ S : Finset (Fin n),
            if j ∈ S then ∏ m : Fin n, (if m ∈ S then q m else p m) else 0 :=
        Finset.sum_comm
    _ = ∑ j : Fin n, q j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_filter]
        have hbij :
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S),
              ∏ m : Fin n, (if m ∈ S then q m else p m) =
            ∑ T ∈ (Finset.univ.erase j).powerset,
              q j * ∏ m ∈ Finset.univ.erase j, (if m ∈ T then q m else p m) := by
          refine Finset.sum_nbij (fun S => S.erase j) ?_ ?_ ?_ ?_
          · intro S _; simp [Finset.mem_powerset, Finset.erase_subset_erase]
          · intro S₁ hS₁ S₂ hS₂ heq
            dsimp only at heq
            have hj1 : j ∈ S₁ := (Finset.mem_filter.mp hS₁).2
            have hj2 : j ∈ S₂ := (Finset.mem_filter.mp hS₂).2
            rw [← Finset.insert_erase hj1, ← Finset.insert_erase hj2, heq]
          · intro T hT
            have hTsub : T ⊆ Finset.univ.erase j := Finset.mem_powerset.mp hT
            have hjT : j ∉ T := fun h => (Finset.mem_erase.mp (hTsub h)).1 rfl
            exact ⟨insert j T, by simp, Finset.erase_insert hjT⟩
          · intro S hS
            have hjS : j ∈ S := (Finset.mem_filter.mp hS).2
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left hjS]
            congr 1
            refine Finset.prod_congr rfl fun m hm => ?_
            have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
            simp [hmj]
        rw [hbij, ← Finset.mul_sum, sum_powerset_prod_ite]
        simp [hpq]

/-- Exact closed form of `marginalizedCost k` on `rxProductAnsatz n θ`:
`C_marg^{(k)}(V(θ), |0⟩) = 1 - ∏_{m ≥ k} cos²(θ_m / 2)`. -/
theorem marginalizedCost_rxProductAnsatz (n k : ℕ) (θ : Fin n → ℝ) :
    marginalizedCost k (rxProductAnsatz n θ) (zeroState n) =
      1 - ∏ m : Fin n, if m.1 < k then 1 else (Real.cos (θ m / 2)) ^ 2 := by
  rw [marginalizedCost_eq]
  congr 1
  simp_rw [bitFlipOverlapSq_rxProductAnsatz]
  let A : Finset (Fin n) := Finset.univ.filter fun j : Fin n => j.1 < k
  let B : Finset (Fin n) := Finset.univ.filter fun j : Fin n => ¬(j.1 < k)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hx; simp only [A, B, Finset.mem_filter] at hx ⊢; tauto
  have hunion : A ∪ B = Finset.univ := by
    ext x; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hsplit : ∀ S ∈ A.powerset,
      ∏ m : Fin n, (if m ∈ S then (Real.sin (θ m / 2)) ^ 2 else (Real.cos (θ m / 2)) ^ 2) =
        (∏ m ∈ A, (if m ∈ S then (Real.sin (θ m / 2)) ^ 2 else (Real.cos (θ m / 2)) ^ 2)) *
          (∏ m ∈ B, (Real.cos (θ m / 2)) ^ 2) := by
    intro S hS
    rw [← hunion, Finset.prod_union hdisj]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    have hmA : m ∉ A := Finset.disjoint_right.mp hdisj hm
    have hmS : m ∉ S := fun h => hmA (Finset.mem_powerset.mp hS h)
    rw [ite_eq_right hmS]
  rw [Finset.sum_congr rfl hsplit, ← Finset.sum_mul, sum_powerset_prod_ite]
  have hA1 : ∏ m ∈ A, ((Real.cos (θ m / 2)) ^ 2 + (Real.sin (θ m / 2)) ^ 2) = 1 := by
    refine Finset.prod_eq_one fun m _ => Real.cos_sq_add_sin_sq (θ m / 2)
  rw [hA1, one_mul, ← hunion, Finset.prod_union hdisj]
  have hA1' : ∏ m ∈ A, (if m.1 < k then (1 : ℝ) else (Real.cos (θ m / 2)) ^ 2) = 1 := by
    refine Finset.prod_eq_one fun m hm => by rw [ite_eq_left (Finset.mem_filter.mp hm).2]
  rw [hA1', one_mul]
  refine Finset.prod_congr rfl fun m hm => ?_
  rw [ite_eq_right (Finset.mem_filter.mp hm).2]

/-! ### Exact partial derivatives `∂/∂θ_j` of the cost functions (App. A, Eq. (15)–(16)) -/

/-- Weight-difference coefficient `c_r = α_r - α_{r+1}` (with `α_0 = 1` and `α_{r} = 0` for `r > k`)
governing the exact gradient `∂/∂θ_j C_L^{(k)}(α)`. -/
def weightDiff (k : ℕ) (α : ℕ → ℝ) (r : ℕ) : ℝ :=
  (if r = 0 then 1 else if r ≤ k then α r else 0) -
    (if r + 1 ≤ k then α (r + 1) else 0)

theorem weightDiff_eq (k : ℕ) (α : ℕ → ℝ) (r : ℕ) :
    weightDiff k α r =
      (if r = 0 then 1 else if r ≤ k then α r else 0) -
        (if r + 1 ≤ k then α (r + 1) else 0) := by
  rfl

/-- Exact partial derivative `∂/∂θ_j C_L^{(k)}(α)(V(θ), |0⟩)` on `rxProductAnsatz`. -/
noncomputable def gradTruncatedLocalCost {n : ℕ} (k : ℕ) (α : ℕ → ℝ) (j : Fin n)
    (θ : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.sin (θ j) *
    ∑ r ∈ Finset.range (k + 1),
      weightDiff k α r *
        ∑ T ∈ (Finset.univ.erase j).powersetCard r,
          ∏ m ∈ Finset.univ.erase j,
            if m ∈ T then (Real.sin (θ m / 2)) ^ 2 else (Real.cos (θ m / 2)) ^ 2

theorem gradTruncatedLocalCost_eq {n : ℕ} (k : ℕ) (α : ℕ → ℝ) (j : Fin n) (θ : Fin n → ℝ) :
    gradTruncatedLocalCost k α j θ =
      (1 / 2 : ℝ) * Real.sin (θ j) *
        ∑ r ∈ Finset.range (k + 1),
          weightDiff k α r *
            ∑ T ∈ (Finset.univ.erase j).powersetCard r,
              ∏ m ∈ Finset.univ.erase j,
                if m ∈ T then (Real.sin (θ m / 2)) ^ 2 else (Real.cos (θ m / 2)) ^ 2 := by
  rfl

/-- Exact partial derivative `∂/∂θ_j C_hs^state(V(θ), |0⟩)` (Eq. (15)–(16), `main.tex:305–313`). -/
noncomputable def gradHilbertSchmidtCost {n : ℕ} (j : Fin n) (θ : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.sin (θ j) *
    ∏ m ∈ Finset.univ.erase j, (Real.cos (θ m / 2)) ^ 2

theorem gradHilbertSchmidtCost_eq {n : ℕ} (j : Fin n) (θ : Fin n → ℝ) :
    gradHilbertSchmidtCost j θ =
      (1 / 2 : ℝ) * Real.sin (θ j) *
        ∏ m ∈ Finset.univ.erase j, (Real.cos (θ m / 2)) ^ 2 := by
  rfl

/-- Exact partial derivative `∂/∂θ_j C_lhs^state(V(θ), |0⟩) = (1 / (2n)) sin(θ_j)`. -/
noncomputable def gradLocalHilbertSchmidtCost {n : ℕ} (j : Fin n) (θ : Fin n → ℝ) : ℝ :=
  (1 / (2 * (n : ℝ))) * Real.sin (θ j)

theorem gradLocalHilbertSchmidtCost_eq {n : ℕ} (j : Fin n) (θ : Fin n → ℝ) :
    gradLocalHilbertSchmidtCost j θ = (1 / (2 * (n : ℝ))) * Real.sin (θ j) := by
  rfl

/-- Exact partial derivative `∂/∂θ_j C_marg^{(k)}(V(θ), |0⟩)` for `j ≥ k`. -/
noncomputable def gradMarginalizedCost {n : ℕ} (k : ℕ) (j : Fin n) (θ : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.sin (θ j) *
    ∏ m ∈ Finset.univ.erase j, if m.1 < k then 1 else (Real.cos (θ m / 2)) ^ 2

theorem gradMarginalizedCost_eq {n : ℕ} (k : ℕ) (j : Fin n) (θ : Fin n → ℝ) :
    gradMarginalizedCost k j θ =
      (1 / 2 : ℝ) * Real.sin (θ j) *
        ∏ m ∈ Finset.univ.erase j, if m.1 < k then 1 else (Real.cos (θ m / 2)) ^ 2 := by
  rfl

private theorem hasDerivAt_cos_half_sq (t : ℝ) :
    HasDerivAt (fun x : ℝ => (Real.cos (x / 2)) ^ 2) (-(1 / 2 : ℝ) * Real.sin t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2 : ℝ) t := by
    simpa using (hasDerivAt_id t).div_const (2 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => Real.cos (x / 2)) (-(Real.sin (t / 2)) * (1 / 2)) t :=
    h1.cos
  have h3 := h2.mul h2
  have hfn : ((fun x : ℝ => Real.cos (x / 2)) * (fun x : ℝ => Real.cos (x / 2))) =
      fun x : ℝ => (Real.cos (x / 2)) ^ 2 := funext fun x => (sq _).symm
  have htrig : (-(Real.sin (t / 2)) * (1 / 2)) * Real.cos (t / 2) +
      Real.cos (t / 2) * (-(Real.sin (t / 2)) * (1 / 2)) = -(1 / 2 : ℝ) * Real.sin t := by
    have hs := Real.sin_two_mul (t / 2)
    have h2t : 2 * (t / 2) = t := by ring
    rw [h2t] at hs
    linarith
  rwa [hfn, htrig] at h3

private theorem hasDerivAt_sin_half_sq (t : ℝ) :
    HasDerivAt (fun x : ℝ => (Real.sin (x / 2)) ^ 2) ((1 / 2 : ℝ) * Real.sin t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2 : ℝ) t := by
    simpa using (hasDerivAt_id t).div_const (2 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => Real.sin (x / 2)) (Real.cos (t / 2) * (1 / 2)) t :=
    h1.sin
  have h3 := h2.mul h2
  have hfn : ((fun x : ℝ => Real.sin (x / 2)) * (fun x : ℝ => Real.sin (x / 2))) =
      fun x : ℝ => (Real.sin (x / 2)) ^ 2 := funext fun x => (sq _).symm
  have htrig : (Real.cos (t / 2) * (1 / 2)) * Real.sin (t / 2) +
      Real.sin (t / 2) * (Real.cos (t / 2) * (1 / 2)) = (1 / 2 : ℝ) * Real.sin t := by
    have hs := Real.sin_two_mul (t / 2)
    have h2t : 2 * (t / 2) = t := by ring
    rw [h2t] at hs
    linarith
  rwa [hfn, htrig] at h3

private theorem hasDerivAt_bitFlipOverlapSq_rxProduct {n : ℕ} (S : Finset (Fin n))
    (j : Fin n) (θ : Fin n → ℝ) :
    HasDerivAt
      (fun t => bitFlipOverlapSq S (rxProductAnsatz n (Function.update θ j t)) (zeroState n))
      ((if j ∈ S then (1 / 2 : ℝ) * Real.sin (θ j) else -(1 / 2 : ℝ) * Real.sin (θ j)) *
        ∏ m ∈ Finset.univ.erase j,
          if m ∈ S then (Real.sin (θ m / 2)) ^ 2 else (Real.cos (θ m / 2)) ^ 2)
      (θ j) := by
  set C : ℝ := ∏ m ∈ Finset.univ.erase j,
    if m ∈ S then (Real.sin (θ m / 2)) ^ 2 else (Real.cos (θ m / 2)) ^ 2
  have hfun : (fun t => bitFlipOverlapSq S (rxProductAnsatz n (Function.update θ j t))
      (zeroState n)) =
      fun t => (if j ∈ S then (Real.sin (t / 2)) ^ 2 else (Real.cos (t / 2)) ^ 2) * C := by
    funext t
    rw [bitFlipOverlapSq_rxProductAnsatz, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
    simp [hmj]
  rw [hfun]
  by_cases hj : j ∈ S
  · simp only [hj, ↓reduceIte]
    exact (hasDerivAt_sin_half_sq (θ j)).mul_const C
  · simp only [hj, ↓reduceIte]
    exact (hasDerivAt_cos_half_sq (θ j)).mul_const C

/-- **Exact partial derivative of `C_L^{(k)}(α)`** on the product X-rotation ansatz. -/
theorem hasDerivAt_truncatedLocalCost_rxProduct {n : ℕ} (k : ℕ) (α : ℕ → ℝ)
    (j : Fin n) (θ : Fin n → ℝ) :
    HasDerivAt
      (fun t => truncatedLocalCost k α (rxProductAnsatz n (Function.update θ j t)) (zeroState n))
      (gradTruncatedLocalCost k α j θ) (θ j) := by
  let w : ℕ → ℝ := fun r => if r = 0 then 1 else α r
  have hcost : ∀ t : ℝ,
      truncatedLocalCost k α (rxProductAnsatz n (Function.update θ j t)) (zeroState n) =
        1 - ∑ r ∈ Finset.range (k + 1),
          w r * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            bitFlipOverlapSq S (rxProductAnsatz n (Function.update θ j t)) (zeroState n) := by
    intro t
    rw [truncatedLocalCost_eq]
    have hsplit : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.powersetCard_zero, Finset.sum_singleton]
    have h1 : w 0 = 1 := by simp [w]
    rw [h1, one_mul]
    have h2 : ∑ r ∈ Finset.Icc 1 k,
        w r * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          bitFlipOverlapSq S (rxProductAnsatz n (Function.update θ j t)) (zeroState n) =
      ∑ r ∈ Finset.Icc 1 k,
        α r * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          bitFlipOverlapSq S (rxProductAnsatz n (Function.update θ j t)) (zeroState n) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr0 : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; omega
      simp [w, hr0]
    rw [h2]; ring
  rw [show (fun t => truncatedLocalCost k α (rxProductAnsatz n (Function.update θ j t))
      (zeroState n)) = _ from funext hcost]
  let P : Finset (Fin n) → ℝ := fun T =>
    ∏ m ∈ Finset.univ.erase j,
      if m ∈ T then (Real.sin (θ m / 2)) ^ 2 else (Real.cos (θ m / 2)) ^ 2
  have hterm : ∀ r ∈ Finset.range (k + 1),
      HasDerivAt
        (fun t => w r * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          bitFlipOverlapSq S (rxProductAnsatz n (Function.update θ j t)) (zeroState n))
        (w r * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          (if j ∈ S then (1 / 2 : ℝ) * Real.sin (θ j) else -(1 / 2 : ℝ) * Real.sin (θ j)) * P S)
        (θ j) := by
    intro r _
    refine HasDerivAt.const_mul (w r) ?_
    exact HasDerivAt.fun_sum fun S _ => hasDerivAt_bitFlipOverlapSq_rxProduct S j θ
  have hsum := (hasDerivAt_const (θ j) (1 : ℝ)).sub (HasDerivAt.fun_sum hterm)
  rw [zero_sub] at hsum
  suffices hval :
      -(∑ r ∈ Finset.range (k + 1),
          w r * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            (if j ∈ S then (1 / 2 : ℝ) * Real.sin (θ j) else -(1 / 2 : ℝ) * Real.sin (θ j)) * P S) =
      gradTruncatedLocalCost k α j θ by
    rwa [hval] at hsum
  -- Split each powersetCard r into subsets containing j vs. not containing j
  have hsplit_r : ∀ r : ℕ,
      -(∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          (if j ∈ S then (1 / 2 : ℝ) * Real.sin (θ j) else -(1 / 2 : ℝ) * Real.sin (θ j)) * P S) =
      (1 / 2 : ℝ) * Real.sin (θ j) *
        ((∑ T ∈ (Finset.univ.erase j).powersetCard r, P T) -
          (if r = 0 then 0 else ∑ T ∈ (Finset.univ.erase j).powersetCard (r - 1), P T)) := by
    intro r
    let C := (Finset.univ : Finset (Fin n)).powersetCard r
    rw [← Finset.sum_filter_add_sum_filter_not C (fun S => j ∈ S)]
    have hnot : ∑ S ∈ C.filter (fun S => j ∉ S),
        (if j ∈ S then (1 / 2 : ℝ) * Real.sin (θ j) else -(1 / 2 : ℝ) * Real.sin (θ j)) * P S =
        -((1 / 2 : ℝ) * Real.sin (θ j) * ∑ T ∈ (Finset.univ.erase j).powersetCard r, P T) := by
      have hset : C.filter (fun S => j ∉ S) = (Finset.univ.erase j).powersetCard r := by
        ext S
        simp only [C, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.subset_erase, and_comm]
      rw [hset, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hjT : j ∉ T := (Finset.subset_erase.mp (Finset.mem_powersetCard.mp hT).1).2
      rw [ite_eq_right hjT]; ring
    have hmem : ∑ S ∈ C.filter (fun S => j ∈ S),
        (if j ∈ S then (1 / 2 : ℝ) * Real.sin (θ j) else -(1 / 2 : ℝ) * Real.sin (θ j)) * P S =
        (1 / 2 : ℝ) * Real.sin (θ j) *
          (if r = 0 then 0 else ∑ T ∈ (Finset.univ.erase j).powersetCard (r - 1), P T) := by
      cases r with
      | zero =>
        simp only [↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun S hS => ?_
        have hcard0 : S.card = 0 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
        have hjS : j ∈ S := (Finset.mem_filter.mp hS).2
        exact absurd (Finset.card_eq_zero.mp hcard0 ▸ hjS) (Finset.notMem_empty j)
      | succ r =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Finset.mul_sum]
        refine Finset.sum_nbij (fun S => S.erase j) ?_ ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSC, hjS⟩
          have hcard : S.card = r + 1 := (Finset.mem_powersetCard.mp hSC).2
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.erase_subset_erase j (Finset.subset_univ S), by
            rw [Finset.card_erase_of_mem hjS, hcard]; simp⟩
        · intro S₁ hS₁ S₂ hS₂ heq
          dsimp only at heq
          have hj1 : j ∈ S₁ := (Finset.mem_filter.mp hS₁).2
          have hj2 : j ∈ S₂ := (Finset.mem_filter.mp hS₂).2
          rw [← Finset.insert_erase hj1, ← Finset.insert_erase hj2, heq]
        · intro T hT
          rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
          have hjT : j ∉ T := (Finset.subset_erase.mp hTsub).2
          refine ⟨insert j T, ?_, Finset.erase_insert hjT⟩
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self j T⟩
          rw [Finset.card_insert_of_notMem hjT, hTcard]
        · intro S hS
          have hjS : j ∈ S := (Finset.mem_filter.mp hS).2
          rw [ite_eq_left hjS]
          congr 1
          refine Finset.prod_congr rfl fun m hm => ?_
          have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
          simp [hmj]
    rw [hnot, hmem]; ring
  let A : ℕ → ℝ := fun r => ∑ T ∈ (Finset.univ.erase j).powersetCard r, P T
  have h1 :
      -(∑ r ∈ Finset.range (k + 1),
          w r * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            (if j ∈ S then (1 / 2 : ℝ) * Real.sin (θ j) else -(1 / 2 : ℝ) * Real.sin (θ j)) * P S) =
      (1 / 2 : ℝ) * Real.sin (θ j) *
        ∑ r ∈ Finset.range (k + 1),
          w r * (A r - if r = 0 then 0 else A (r - 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_neg, hsplit_r r]; ring
  rw [h1, gradTruncatedLocalCost_eq]
  congr 1
  -- Summation by parts: `∑_{r=0}^k w_r (A_r - A_{r-1}) = ∑_{r=0}^k (w_r - w_{r+1}) A_r`
  have hsbp : ∑ r ∈ Finset.range (k + 1), w r * (A r - if r = 0 then 0 else A (r - 1)) =
      ∑ r ∈ Finset.range (k + 1), weightDiff k α r * A r := by
    have hsplit_sum :
        ∑ r ∈ Finset.range (k + 1), w r * (A r - if r = 0 then 0 else A (r - 1)) =
          (∑ r ∈ Finset.range (k + 1), w r * A r) -
            ∑ r ∈ Finset.range (k + 1), w r * (if r = 0 then 0 else A (r - 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hsplit_sum, Finset.sum_range_succ' (fun r => w r * (if r = 0 then 0 else A (r - 1))) k]
    simp only [↓reduceIte, mul_zero, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
    have hshift :
        ∑ r ∈ Finset.range k, w (r + 1) * A r =
          ∑ r ∈ Finset.range (k + 1), (if r + 1 ≤ k then α (r + 1) else 0) * A r := by
      rw [Finset.sum_range_succ]
      have hlast : (if k + 1 ≤ k then α (k + 1) else 0) = 0 := ite_eq_right (by omega)
      rw [hlast, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hle : r + 1 ≤ k := by have := Finset.mem_range.mp hr; omega
      simp [w, hle]
    rw [hshift, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrk : r ≤ k := by have := Finset.mem_range.mp hr; omega
    rw [weightDiff_eq]
    by_cases hr0 : r = 0
    · simp only [w, hr0, ↓reduceIte, zero_add]; split_ifs <;> ring
    · simp only [w, hr0, hrk, ↓reduceIte]; split_ifs <;> ring
  exact hsbp

/-- Exact partial derivative of `C_hs^state` on `rxProductAnsatz`
(Eq. (15)–(16), `main.tex:305–313`). -/
theorem hasDerivAt_hilbertSchmidtStateCost_rxProduct {n : ℕ} (j : Fin n) (θ : Fin n → ℝ) :
    HasDerivAt
      (fun t => hilbertSchmidtStateCost (rxProductAnsatz n (Function.update θ j t)) (zeroState n))
      (gradHilbertSchmidtCost j θ) (θ j) := by
  have h := hasDerivAt_truncatedLocalCost_rxProduct 0 (fun _ => 0) j θ
  have hfn : (fun t => truncatedLocalCost 0 (fun _ => 0)
      (rxProductAnsatz n (Function.update θ j t)) (zeroState n)) =
      fun t => hilbertSchmidtStateCost (rxProductAnsatz n (Function.update θ j t)) (zeroState n) :=
    funext fun t => truncatedLocalCost_zero_eq_hs (fun _ => 0) _ _
  have hval : gradTruncatedLocalCost 0 (fun _ => 0) j θ = gradHilbertSchmidtCost j θ := by
    rw [gradTruncatedLocalCost_eq, gradHilbertSchmidtCost_eq]
    simp [weightDiff_eq]
  rwa [hfn, hval] at h

/-- Exact partial derivative of `C_lhs^state` on `rxProductAnsatz`:
`∂/∂θ_j C_lhs^state = (1 / (2n)) sin(θ_j)`. -/
theorem hasDerivAt_localHilbertSchmidtCost_rxProduct {n : ℕ} (hn : 1 ≤ n)
    (j : Fin n) (θ : Fin n → ℝ) :
    HasDerivAt
      (fun t => localHilbertSchmidtCost (rxProductAnsatz n (Function.update θ j t)) (zeroState n))
      (gradLocalHilbertSchmidtCost j θ) (θ j) := by
  have hfn : (fun t => localHilbertSchmidtCost (rxProductAnsatz n (Function.update θ j t))
      (zeroState n)) =
      fun t => (1 / (n : ℝ)) * ((Real.sin (t / 2)) ^ 2 +
        ∑ m ∈ Finset.univ.erase j, (Real.sin (θ m / 2)) ^ 2) := by
    funext t
    rw [localHilbertSchmidtCost_rxProductAnsatz hn,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 2
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
    simp [hmj]
  rw [hfn, gradLocalHilbertSchmidtCost_eq]
  have hd := ((hasDerivAt_sin_half_sq (θ j)).add_const
    (∑ m ∈ Finset.univ.erase j, (Real.sin (θ m / 2)) ^ 2)).const_mul (1 / (n : ℝ))
  have hcoeff : (1 / (n : ℝ)) * ((1 / 2 : ℝ) * Real.sin (θ j)) =
      (1 / (2 * (n : ℝ))) * Real.sin (θ j) := by ring
  rwa [hcoeff] at hd

/-- `gradTruncatedLocalCost (n - 1)` with canonical weights `(n - r) / n` equals
`gradLocalHilbertSchmidtCost`. -/
theorem gradTruncatedLocalCost_full_eq_lhs {n : ℕ} (hn : 1 ≤ n) (j : Fin n) (θ : Fin n → ℝ) :
    gradTruncatedLocalCost (n - 1) (fun r => ((n - r : ℕ) : ℝ) / (n : ℝ)) j θ =
      gradLocalHilbertSchmidtCost j θ := by
  have h1 := hasDerivAt_truncatedLocalCost_rxProduct (n - 1)
    (fun r => ((n - r : ℕ) : ℝ) / (n : ℝ)) j θ
  have h2 := hasDerivAt_localHilbertSchmidtCost_rxProduct hn j θ
  have hfn : (fun t => truncatedLocalCost (n - 1) (fun r => ((n - r : ℕ) : ℝ) / (n : ℝ))
      (rxProductAnsatz n (Function.update θ j t)) (zeroState n)) =
      fun t => localHilbertSchmidtCost (rxProductAnsatz n (Function.update θ j t)) (zeroState n) :=
    funext fun t => truncatedLocalCost_full_eq_lhs hn _ _
  rw [hfn] at h1
  exact h1.unique h2

/-- Exact partial derivative of `marginalizedCost k` on `rxProductAnsatz` for `j ≥ k`. -/
theorem hasDerivAt_marginalizedCost_rxProduct {n k : ℕ} (j : Fin n) (hjk : k ≤ j.1)
    (θ : Fin n → ℝ) :
    HasDerivAt
      (fun t => marginalizedCost k (rxProductAnsatz n (Function.update θ j t)) (zeroState n))
      (gradMarginalizedCost k j θ) (θ j) := by
  set C : ℝ := ∏ m ∈ Finset.univ.erase j, if m.1 < k then 1 else (Real.cos (θ m / 2)) ^ 2
  have hfn : (fun t => marginalizedCost k (rxProductAnsatz n (Function.update θ j t))
      (zeroState n)) =
      fun t => 1 - (Real.cos (t / 2)) ^ 2 * C := by
    funext t
    rw [marginalizedCost_rxProductAnsatz, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ite_eq_right (by omega : ¬(j.1 < k)), Function.update_self]
    congr 2
    refine Finset.prod_congr rfl fun m hm => ?_
    have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
    simp [hmj]
  rw [hfn, gradMarginalizedCost_eq]
  have hd := (hasDerivAt_const (θ j) (1 : ℝ)).sub ((hasDerivAt_cos_half_sq (θ j)).mul_const C)
  have hval : 0 - -(1 / 2 : ℝ) * Real.sin (θ j) * C = (1 / 2 : ℝ) * Real.sin (θ j) * C := by ring
  rwa [hval] at hd

/-! ### Uniform angle measure on `[0, 2π]^n` and 1D trigonometric moments -/

/-- Normalized uniform probability measure on `(0, 2π]` (`(2π)⁻¹ · volume|_{Ioc 0 (2π)}`). -/
noncomputable def uniformAngleMeasure : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))

/-- I.i.d. uniform product probability measure on `(0, 2π]^n` (`Measure.pi`). -/
noncomputable def uniformAnglesMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => uniformAngleMeasure

theorem uniformAngleMeasure_eq :
    uniformAngleMeasure =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi)) := by
  rfl

theorem uniformAnglesMeasure_eq (n : ℕ) :
    uniformAnglesMeasure n = Measure.pi fun _ : Fin n => uniformAngleMeasure := by
  rfl

/-- `uniformAngleMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_uniformAngleMeasure :
    IsProbabilityMeasure uniformAngleMeasure := by
  constructor
  rw [uniformAngleMeasure_eq, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero]
  exact ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top

/-- `uniformAnglesMeasure n` is a probability measure on `Fin n → ℝ`. -/
theorem isProbabilityMeasure_uniformAnglesMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformAnglesMeasure n) := by
  have : IsProbabilityMeasure uniformAngleMeasure := isProbabilityMeasure_uniformAngleMeasure
  rw [uniformAnglesMeasure_eq]
  infer_instance

private theorem integral_uniformAngleMeasure (f : ℝ → ℝ) :
    ∫ t, f t ∂uniformAngleMeasure = (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), f t := by
  rw [uniformAngleMeasure_eq, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi), smul_eq_mul,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

private theorem integral_uniformAngle_one : ∫ _t, (1 : ℝ) ∂uniformAngleMeasure = 1 := by
  have : IsProbabilityMeasure uniformAngleMeasure := isProbabilityMeasure_uniformAngleMeasure
  simp

private theorem integral_uniformAngle_sin : ∫ t, Real.sin t ∂uniformAngleMeasure = 0 := by
  rw [integral_uniformAngleMeasure]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x => -Real.cos x) (Real.sin t) t := by
    intro t _
    have hfn : ((fun _ : ℝ => (0 : ℝ)) - Real.cos) = fun x => -Real.cos x := by
      funext x; simp
    have hd0 := (hasDerivAt_const t (0 : ℝ)).sub (Real.hasDerivAt_cos t)
    rw [hfn, zero_sub, neg_neg] at hd0
    exact hd0
  have hi : IntervalIntegrable Real.sin volume 0 (2 * Real.pi) :=
    Real.continuous_sin.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [Real.cos_two_pi, Real.cos_zero]

private theorem integral_uniformAngle_half_sin_sq :
    ∫ t, ((1 / 2 : ℝ) * Real.sin t) ^ 2 ∂uniformAngleMeasure = 1 / 8 := by
  rw [integral_uniformAngleMeasure]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x => x / 8 - Real.sin (2 * x) / 16) (((1 / 2 : ℝ) * Real.sin t) ^ 2) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x / 8) (1 / 8 : ℝ) t := by
      simpa using (hasDerivAt_id t).div_const (8 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (2 * x) / 16)
        (Real.cos (2 * t) * 2 / 16) t := by
      have ha : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      exact (ha.sin).div_const (16 : ℝ)
    have hsub := h1.sub h2
    have htrig : (1 / 8 : ℝ) - Real.cos (2 * t) * 2 / 16 = ((1 / 2 : ℝ) * Real.sin t) ^ 2 := by
      have hcs := Real.cos_sq_add_sin_sq t
      rw [Real.cos_two_mul']
      linarith
    rwa [htrig] at hsub
  have hcont : Continuous fun t : ℝ => ((1 / 2 : ℝ) * Real.sin t) ^ 2 :=
    (continuous_const.mul Real.continuous_sin).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  have h4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
    have : 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi := by ring
    rw [this, Real.sin_add_two_pi, Real.sin_two_pi]
  rw [h4pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [zero_div, mul_zero, Real.sin_zero, sub_zero]
  field_simp [hpi]

private theorem integral_uniformAngle_cos_half_pow_four :
    ∫ t, (Real.cos (t / 2)) ^ 4 ∂uniformAngleMeasure = 3 / 8 := by
  rw [integral_uniformAngleMeasure]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x => (3 / 8 : ℝ) * x + (1 / 2 : ℝ) * Real.sin x +
          (1 / 16 : ℝ) * Real.sin (2 * x)) ((Real.cos (t / 2)) ^ 4) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => (3 / 8 : ℝ) * x) (3 / 8 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (3 / 8 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.sin x)
        ((1 / 2 : ℝ) * Real.cos t) t :=
      (Real.hasDerivAt_sin t).const_mul (1 / 2 : ℝ)
    have h3 : HasDerivAt (fun x : ℝ => (1 / 16 : ℝ) * Real.sin (2 * x))
        ((1 / 16 : ℝ) * (Real.cos (2 * t) * 2)) t := by
      have ha : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      exact (ha.sin).const_mul (1 / 16 : ℝ)
    have hsum := (h1.add h2).add h3
    have htrig : (3 / 8 : ℝ) + (1 / 2 : ℝ) * Real.cos t +
        (1 / 16 : ℝ) * (Real.cos (2 * t) * 2) = (Real.cos (t / 2)) ^ 4 := by
      have hc1 : Real.cos t = 2 * (Real.cos (t / 2)) ^ 2 - 1 := by
        have := Real.cos_two_mul (t / 2)
        have h2t : 2 * (t / 2) = t := by ring
        rwa [h2t] at this
      rw [Real.cos_two_mul, hc1]
      ring
    rwa [htrig] at hsum
  have hcont : Continuous fun t : ℝ => (Real.cos (t / 2)) ^ 4 :=
    (Real.continuous_cos.comp (continuous_id.div_const 2)).pow 4
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  have h4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
    have : 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi := by ring
    rw [this, Real.sin_add_two_pi, Real.sin_two_pi]
  rw [h4pi, Real.sin_two_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [mul_zero, add_zero, Real.sin_zero, sub_zero]
  field_simp [hpi]

private theorem integral_uniformAngle_sin_half_pow_four :
    ∫ t, (Real.sin (t / 2)) ^ 4 ∂uniformAngleMeasure = 3 / 8 := by
  rw [integral_uniformAngleMeasure]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x => (3 / 8 : ℝ) * x - (1 / 2 : ℝ) * Real.sin x +
          (1 / 16 : ℝ) * Real.sin (2 * x)) ((Real.sin (t / 2)) ^ 4) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => (3 / 8 : ℝ) * x) (3 / 8 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (3 / 8 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.sin x)
        ((1 / 2 : ℝ) * Real.cos t) t :=
      (Real.hasDerivAt_sin t).const_mul (1 / 2 : ℝ)
    have h3 : HasDerivAt (fun x : ℝ => (1 / 16 : ℝ) * Real.sin (2 * x))
        ((1 / 16 : ℝ) * (Real.cos (2 * t) * 2)) t := by
      have ha : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      exact (ha.sin).const_mul (1 / 16 : ℝ)
    have hsum := (h1.sub h2).add h3
    have htrig : (3 / 8 : ℝ) - (1 / 2 : ℝ) * Real.cos t +
        (1 / 16 : ℝ) * (Real.cos (2 * t) * 2) = (Real.sin (t / 2)) ^ 4 := by
      have hc1 : Real.cos t = 1 - 2 * (Real.sin (t / 2)) ^ 2 := by
        have hcos := Real.cos_two_mul' (t / 2)
        have h2t : 2 * (t / 2) = t := by ring
        rw [h2t] at hcos
        have hcs := Real.cos_sq_add_sin_sq (t / 2)
        linarith
      rw [Real.cos_two_mul, hc1]
      ring
    rwa [htrig] at hsum
  have hcont : Continuous fun t : ℝ => (Real.sin (t / 2)) ^ 4 :=
    (Real.continuous_sin.comp (continuous_id.div_const 2)).pow 4
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  have h4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
    have : 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi := by ring
    rw [this, Real.sin_add_two_pi, Real.sin_two_pi]
  rw [h4pi, Real.sin_two_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [mul_zero, sub_zero, add_zero, Real.sin_zero]
  field_simp [hpi]

private theorem integral_uniformAngle_cos_sq_mul_sin_sq :
    ∫ t, (Real.cos (t / 2)) ^ 2 * (Real.sin (t / 2)) ^ 2 ∂uniformAngleMeasure = 1 / 8 := by
  have heq : (fun t : ℝ => (Real.cos (t / 2)) ^ 2 * (Real.sin (t / 2)) ^ 2) =
      fun t : ℝ => ((1 / 2 : ℝ) * Real.sin t) ^ 2 := by
    funext t
    have hs := Real.sin_two_mul (t / 2)
    have h2t : 2 * (t / 2) = t := by ring
    rw [h2t] at hs
    rw [hs]
    ring
  rw [heq]
  exact integral_uniformAngle_half_sin_sq

private theorem integrable_prod_trig {n : ℕ} (f : Fin n → ℝ → ℝ)
    (hcont : ∀ m, Continuous (f m)) (hbdd : ∀ m t, ‖f m t‖ ≤ 1) :
    Integrable (fun θ : Fin n → ℝ => ∏ m : Fin n, f m (θ m)) (uniformAnglesMeasure n) := by
  have : IsProbabilityMeasure (uniformAnglesMeasure n) :=
    isProbabilityMeasure_uniformAnglesMeasure n
  have hcf : Continuous fun θ : Fin n → ℝ => ∏ m : Fin n, f m (θ m) :=
    continuous_finsetProd Finset.univ fun m _ => (hcont m).comp (continuous_apply m)
  refine Integrable.of_bound hcf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun θ => ?_)
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun m _ => norm_nonneg _) (fun m _ => hbdd m (θ m))

/-! ### Zero mean and exact closed-form gradient variances (App. A, Eq. (15)–(17)) -/

/-- Zero mean of the gradient `∂/∂θ_j C_L^{(k)}(α)` under i.i.d. `Unif([0, 2π])` angles. -/
theorem mean_grad_truncatedLocalCost_eq_zero {n : ℕ} (k : ℕ) (α : ℕ → ℝ) (j : Fin n) :
    ∫ θ, gradTruncatedLocalCost k α j θ ∂(uniformAnglesMeasure n) = 0 := by
  have : IsProbabilityMeasure uniformAngleMeasure := isProbabilityMeasure_uniformAngleMeasure
  let φ : Finset (Fin n) → Fin n → ℝ → ℝ := fun T m t =>
    if m = j then (1 / 2 : ℝ) * Real.sin t
    else if m ∈ T then (Real.sin (t / 2)) ^ 2
    else (Real.cos (t / 2)) ^ 2
  let fT : Finset (Fin n) → (Fin n → ℝ) → ℝ := fun T θ => ∏ m : Fin n, φ T m (θ m)
  have hfT_eq : ∀ θ : Fin n → ℝ,
      gradTruncatedLocalCost k α j θ =
        ∑ r ∈ Finset.range (k + 1),
          weightDiff k α r * ∑ T ∈ (Finset.univ.erase j).powersetCard r, fT T θ := by
    intro θ
    rw [gradTruncatedLocalCost_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_assoc, mul_comm ((1 / 2 : ℝ) * Real.sin (θ j)), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [fT, φ]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left rfl]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    rw [ite_eq_right (Finset.mem_erase.mp hm).1]
  have hfT_int : ∀ T : Finset (Fin n), Integrable (fT T) (uniformAnglesMeasure n) := by
    intro T
    refine integrable_prod_trig (φ T) (fun m => ?_) (fun m t => ?_)
    · dsimp only [φ]
      split_ifs
      · exact continuous_const.mul Real.continuous_sin
      · exact (Real.continuous_sin.comp (continuous_id.div_const 2)).pow 2
      · exact (Real.continuous_cos.comp (continuous_id.div_const 2)).pow 2
    · dsimp only [φ]
      split_ifs
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
        have := Real.abs_sin_le_one t; linarith
      · rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
      · rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
  have hfT_zero : ∀ T : Finset (Fin n), ∫ θ, fT T θ ∂(uniformAnglesMeasure n) = 0 := by
    intro T
    dsimp only [fT]
    rw [uniformAnglesMeasure_eq, integral_fintype_prod_eq_prod (f := φ T)]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp only [φ, ↓reduceIte, integral_const_mul, integral_uniformAngle_sin, mul_zero]
  rw [show (fun θ => gradTruncatedLocalCost k α j θ) = _ from funext hfT_eq]
  rw [integral_finsetSum _ fun r _ =>
    (integrable_finsetSum _ fun T _ => hfT_int T).const_mul _]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun T _ => hfT_int T]
  simp [hfT_zero]

/-- **Exact closed-form gradient variance of `C_L^{(k)}(α)`** on the product X-rotation ansatz
under i.i.d. `θ_m ~ Unif([0, 2π])`:
`Var[∂_j C_L^{(k)}(α)] = (1/8) (3/8)^{n-1} ∑_{r₁,r₂=0}^k c_{r₁} c_{r₂} ∑_{|T₁|=r₁, |T₂|=r₂}
(1/3)^{|T₁ △ T₂|}`. -/
theorem var_grad_truncatedLocalCost {n : ℕ} (k : ℕ) (α : ℕ → ℝ) (j : Fin n) :
    ∫ θ, (gradTruncatedLocalCost k α j θ) ^ 2 ∂(uniformAnglesMeasure n) =
      (1 / 8 : ℝ) * (3 / 8 : ℝ) ^ (n - 1) *
        ∑ r₁ ∈ Finset.range (k + 1), ∑ r₂ ∈ Finset.range (k + 1),
          weightDiff k α r₁ * weightDiff k α r₂ *
            ∑ T₁ ∈ (Finset.univ.erase j).powersetCard r₁,
              ∑ T₂ ∈ (Finset.univ.erase j).powersetCard r₂,
                (1 / 3 : ℝ) ^ (symmDiff T₁ T₂).card := by
  have : IsProbabilityMeasure uniformAngleMeasure := isProbabilityMeasure_uniformAngleMeasure
  let ψ : Finset (Fin n) → Finset (Fin n) → Fin n → ℝ → ℝ := fun T₁ T₂ m t =>
    if m = j then ((1 / 2 : ℝ) * Real.sin t) ^ 2
    else if m ∈ T₁ ∧ m ∈ T₂ then (Real.sin (t / 2)) ^ 4
    else if m ∉ T₁ ∧ m ∉ T₂ then (Real.cos (t / 2)) ^ 4
    else (Real.cos (t / 2)) ^ 2 * (Real.sin (t / 2)) ^ 2
  let gPair : Finset (Fin n) → Finset (Fin n) → (Fin n → ℝ) → ℝ := fun T₁ T₂ θ =>
    ∏ m : Fin n, ψ T₁ T₂ m (θ m)
  have hsq : ∀ θ : Fin n → ℝ,
      (gradTruncatedLocalCost k α j θ) ^ 2 =
        ∑ r₁ ∈ Finset.range (k + 1), ∑ r₂ ∈ Finset.range (k + 1),
          weightDiff k α r₁ * weightDiff k α r₂ *
            ∑ T₁ ∈ (Finset.univ.erase j).powersetCard r₁,
              ∑ T₂ ∈ (Finset.univ.erase j).powersetCard r₂, gPair T₁ T₂ θ := by
    intro θ
    rw [gradTruncatedLocalCost_eq, mul_pow,
      sq (∑ r ∈ Finset.range (k + 1),
        weightDiff k α r * ∑ T ∈ (Finset.univ.erase j).powersetCard r,
          ∏ m ∈ Finset.univ.erase j,
            if m ∈ T then (Real.sin (θ m / 2)) ^ 2 else (Real.cos (θ m / 2)) ^ 2),
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    have hcoeff :
        ((1 / 2 : ℝ) * Real.sin (θ j)) ^ 2 *
          (weightDiff k α r₁ *
            (∑ T₁ ∈ (Finset.univ.erase j).powersetCard r₁,
              ∏ m ∈ Finset.univ.erase j,
                if m ∈ T₁ then (Real.sin (θ m / 2)) ^ 2 else (Real.cos (θ m / 2)) ^ 2) *
            (weightDiff k α r₂ *
              ∑ T₂ ∈ (Finset.univ.erase j).powersetCard r₂,
                ∏ m ∈ Finset.univ.erase j,
                  if m ∈ T₂ then (Real.sin (θ m / 2)) ^ 2 else (Real.cos (θ m / 2)) ^ 2)) =
        weightDiff k α r₁ * weightDiff k α r₂ *
          ∑ T₁ ∈ (Finset.univ.erase j).powersetCard r₁,
            ∑ T₂ ∈ (Finset.univ.erase j).powersetCard r₂,
              ((1 / 2 : ℝ) * Real.sin (θ j)) ^ 2 *
                ((∏ m ∈ Finset.univ.erase j,
                    if m ∈ T₁ then (Real.sin (θ m / 2)) ^ 2 else (Real.cos (θ m / 2)) ^ 2) *
                  (∏ m ∈ Finset.univ.erase j,
                    if m ∈ T₂ then (Real.sin (θ m / 2)) ^ 2 else (Real.cos (θ m / 2)) ^ 2)) := by
      have hprod_sum :
          (∑ T₁ ∈ (Finset.univ.erase j).powersetCard r₁,
              ∏ m ∈ Finset.univ.erase j,
                if m ∈ T₁ then (Real.sin (θ m / 2)) ^ 2 else (Real.cos (θ m / 2)) ^ 2) *
            (∑ T₂ ∈ (Finset.univ.erase j).powersetCard r₂,
              ∏ m ∈ Finset.univ.erase j,
                if m ∈ T₂ then (Real.sin (θ m / 2)) ^ 2 else (Real.cos (θ m / 2)) ^ 2) =
          ∑ T₁ ∈ (Finset.univ.erase j).powersetCard r₁,
            ∑ T₂ ∈ (Finset.univ.erase j).powersetCard r₂,
              (∏ m ∈ Finset.univ.erase j,
                  if m ∈ T₁ then (Real.sin (θ m / 2)) ^ 2 else (Real.cos (θ m / 2)) ^ 2) *
                (∏ m ∈ Finset.univ.erase j,
                  if m ∈ T₂ then (Real.sin (θ m / 2)) ^ 2 else (Real.cos (θ m / 2)) ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun T₁ _ => Finset.mul_sum _ _ _
      have hl :
          ((1 / 2 : ℝ) * Real.sin (θ j)) ^ 2 *
            (weightDiff k α r₁ *
              (∑ T₁ ∈ (Finset.univ.erase j).powersetCard r₁,
                ∏ m ∈ Finset.univ.erase j,
                  if m ∈ T₁ then (Real.sin (θ m / 2)) ^ 2 else (Real.cos (θ m / 2)) ^ 2) *
              (weightDiff k α r₂ *
                ∑ T₂ ∈ (Finset.univ.erase j).powersetCard r₂,
                  ∏ m ∈ Finset.univ.erase j,
                    if m ∈ T₂ then (Real.sin (θ m / 2)) ^ 2 else (Real.cos (θ m / 2)) ^ 2)) =
          weightDiff k α r₁ * weightDiff k α r₂ *
            (((1 / 2 : ℝ) * Real.sin (θ j)) ^ 2 *
              ((∑ T₁ ∈ (Finset.univ.erase j).powersetCard r₁,
                  ∏ m ∈ Finset.univ.erase j,
                    if m ∈ T₁ then (Real.sin (θ m / 2)) ^ 2 else (Real.cos (θ m / 2)) ^ 2) *
                (∑ T₂ ∈ (Finset.univ.erase j).powersetCard r₂,
                  ∏ m ∈ Finset.univ.erase j,
                    if m ∈ T₂ then (Real.sin (θ m / 2)) ^ 2 else (Real.cos (θ m / 2)) ^ 2))) := by
        ring
      rw [hl, hprod_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun T₁ _ => Finset.mul_sum _ _ _
    rw [hcoeff]
    congr 1
    refine Finset.sum_congr rfl fun T₁ _ => Finset.sum_congr rfl fun T₂ _ => ?_
    simp only [gPair, ψ]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left rfl, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    rw [ite_eq_right (Finset.mem_erase.mp hm).1]
    by_cases h1 : m ∈ T₁ <;> by_cases h2 : m ∈ T₂ <;> simp [h1, h2] <;> ring
  have hg_int : ∀ T₁ T₂ : Finset (Fin n), Integrable (gPair T₁ T₂) (uniformAnglesMeasure n) := by
    intro T₁ T₂
    refine integrable_prod_trig (ψ T₁ T₂) (fun m => ?_) (fun m t => ?_)
    · dsimp only [ψ]
      split_ifs
      · exact (continuous_const.mul Real.continuous_sin).pow 2
      · exact (Real.continuous_sin.comp (continuous_id.div_const 2)).pow 4
      · exact (Real.continuous_cos.comp (continuous_id.div_const 2)).pow 4
      · exact ((Real.continuous_cos.comp (continuous_id.div_const 2)).pow 2).mul
          ((Real.continuous_sin.comp (continuous_id.div_const 2)).pow 2)
    · dsimp only [ψ]
      split_ifs
      · rw [Real.norm_eq_abs, abs_pow, abs_mul, abs_of_nonneg (by norm_num)]
        have := Real.abs_sin_le_one t
        have hle : (1 / 2 : ℝ) * |Real.sin t| ≤ 1 := by linarith
        exact pow_le_one₀ (by positivity) hle
      · rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
      · rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
        have h1 : |Real.cos (t / 2)| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
        have h2 : |Real.sin (t / 2)| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
        nlinarith [pow_nonneg (abs_nonneg (Real.cos (t / 2))) 2,
          pow_nonneg (abs_nonneg (Real.sin (t / 2))) 2]
  have hg_eval : ∀ T₁ T₂ : Finset (Fin n),
      T₁ ⊆ Finset.univ.erase j → T₂ ⊆ Finset.univ.erase j →
      ∫ θ, gPair T₁ T₂ θ ∂(uniformAnglesMeasure n) =
        (1 / 8 : ℝ) * (3 / 8 : ℝ) ^ (n - 1) * (1 / 3 : ℝ) ^ (symmDiff T₁ T₂).card := by
    intro T₁ T₂ hT₁ hT₂
    dsimp only [gPair]
    rw [uniformAnglesMeasure_eq, integral_fintype_prod_eq_prod (f := ψ T₁ T₂),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [ψ, ↓reduceIte, integral_uniformAngle_half_sin_sq]
    have hprod_eval :
        ∏ m ∈ Finset.univ.erase j,
          ∫ t, (if m = j then ((1 / 2 : ℝ) * Real.sin t) ^ 2
            else if m ∈ T₁ ∧ m ∈ T₂ then (Real.sin (t / 2)) ^ 4
            else if m ∉ T₁ ∧ m ∉ T₂ then (Real.cos (t / 2)) ^ 4
            else (Real.cos (t / 2)) ^ 2 * (Real.sin (t / 2)) ^ 2) ∂uniformAngleMeasure =
        ∏ m ∈ Finset.univ.erase j,
          ((3 / 8 : ℝ) * if m ∈ symmDiff T₁ T₂ then (1 / 3 : ℝ) else 1) := by
      refine Finset.prod_congr rfl fun m hm => ?_
      simp_rw [ite_eq_right (Finset.mem_erase.mp hm).1]
      by_cases h1 : m ∈ T₁ <;> by_cases h2 : m ∈ T₂
      · have hnot : m ∉ symmDiff T₁ T₂ := by simp [Finset.mem_symmDiff, h1, h2]
        simp [h1, h2, hnot, integral_uniformAngle_sin_half_pow_four]
      · have hmem : m ∈ symmDiff T₁ T₂ := by simp [Finset.mem_symmDiff, h1, h2]
        simp only [h1, h2, and_false, ↓reduceIte, not_true_eq_false, false_and, hmem,
          integral_uniformAngle_cos_sq_mul_sin_sq]
        norm_num
      · have hmem : m ∈ symmDiff T₁ T₂ := by simp [Finset.mem_symmDiff, h1, h2]
        simp only [h1, h2, false_and, ↓reduceIte, not_true_eq_false, and_false, hmem,
          integral_uniformAngle_cos_sq_mul_sin_sq]
        norm_num
      · have hnot : m ∉ symmDiff T₁ T₂ := by simp [Finset.mem_symmDiff, h1, h2]
        simp [h1, h2, hnot, integral_uniformAngle_cos_half_pow_four]
    rw [hprod_eval, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
    have hsub : symmDiff T₁ T₂ ⊆ Finset.univ.erase j := by
      intro m hm
      rw [Finset.mem_symmDiff] at hm
      rcases hm with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hT₁ h1
      · exact hT₂ h2
    have hsd : ∏ m ∈ Finset.univ.erase j, (if m ∈ symmDiff T₁ T₂ then (1 / 3 : ℝ) else 1) =
        (1 / 3 : ℝ) ^ (symmDiff T₁ T₂).card := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have hfilt : (Finset.univ.erase j).filter (fun m => m ∈ symmDiff T₁ T₂) = symmDiff T₁ T₂ := by
        ext m; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
      rw [hfilt]
    rw [hsd]
    ring
  rw [show (fun θ => (gradTruncatedLocalCost k α j θ) ^ 2) = _ from funext hsq]
  rw [integral_finsetSum _ fun r₁ _ =>
    integrable_finsetSum _ fun r₂ _ =>
      (integrable_finsetSum _ fun T₁ _ =>
        integrable_finsetSum _ fun T₂ _ => hg_int T₁ T₂).const_mul _]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [integral_finsetSum _ fun r₂ _ =>
    (integrable_finsetSum _ fun T₁ _ =>
      integrable_finsetSum _ fun T₂ _ => hg_int T₁ T₂).const_mul _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  rw [integral_const_mul,
    integral_finsetSum _ fun T₁ _ => integrable_finsetSum _ fun T₂ _ => hg_int T₁ T₂]
  have hinner :
      ∑ T₁ ∈ (Finset.univ.erase j).powersetCard r₁,
        ∫ θ, ∑ T₂ ∈ (Finset.univ.erase j).powersetCard r₂, gPair T₁ T₂ θ
          ∂(uniformAnglesMeasure n) =
      (1 / 8 : ℝ) * (3 / 8 : ℝ) ^ (n - 1) *
        ∑ T₁ ∈ (Finset.univ.erase j).powersetCard r₁,
          ∑ T₂ ∈ (Finset.univ.erase j).powersetCard r₂,
            (1 / 3 : ℝ) ^ (symmDiff T₁ T₂).card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T₁ hT₁ => ?_
    rw [integral_finsetSum _ fun T₂ _ => hg_int T₁ T₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T₂ hT₂ => ?_
    exact hg_eval T₁ T₂ (Finset.mem_powersetCard.mp hT₁).1 (Finset.mem_powersetCard.mp hT₂).1
  rw [hinner]
  ring

/-- **Exponential barren plateau for global `C_hs^state`**
(App. A, Eq. (15)–(17), `main.tex:305–319`):
`Var[∂/∂θ_j C_hs^state] = (1/8) · (3/8)^{n-1}`. -/
theorem var_grad_hilbertSchmidtStateCost {n : ℕ} (j : Fin n) :
    ∫ θ, (gradHilbertSchmidtCost j θ) ^ 2 ∂(uniformAnglesMeasure n) =
      (1 / 8 : ℝ) * (3 / 8 : ℝ) ^ (n - 1) := by
  have heq : (fun θ => (gradHilbertSchmidtCost j θ) ^ 2) =
      fun θ => (gradTruncatedLocalCost 0 (fun _ => 0) j θ) ^ 2 := by
    funext θ
    congr 1
    rw [gradTruncatedLocalCost_eq, gradHilbertSchmidtCost_eq]
    simp [weightDiff_eq]
  rw [heq, var_grad_truncatedLocalCost 0 (fun _ => 0) j]
  simp [weightDiff_eq]

/-- **Polynomial gradient variance (no barren plateau) for full local `C_lhs^state`**
(App. A, Eq. (13), `main.tex:288–294`):
for `1 ≤ n`, `Var[∂/∂θ_j C_lhs^state] = 1 / (8 n²)`. -/
theorem var_grad_localHilbertSchmidtCost {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    ∫ θ, (gradLocalHilbertSchmidtCost j θ) ^ 2 ∂(uniformAnglesMeasure n) =
      1 / (8 * (n : ℝ) ^ 2) := by
  have : IsProbabilityMeasure uniformAngleMeasure := isProbabilityMeasure_uniformAngleMeasure
  let φ : Fin n → ℝ → ℝ := fun m t =>
    if m = j then ((1 / 2 : ℝ) * Real.sin t) ^ 2 else 1
  have hprod : ∀ θ : Fin n → ℝ,
      (gradLocalHilbertSchmidtCost j θ) ^ 2 =
        ((1 / (n : ℝ)) ^ 2) * ∏ m : Fin n, φ m (θ m) := by
    intro θ
    simp only [φ]
    rw [gradLocalHilbertSchmidtCost_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ite_eq_left rfl]
    have h1 : ∏ m ∈ Finset.univ.erase j,
        (if m = j then ((1 / 2 : ℝ) * Real.sin (θ m)) ^ 2 else (1 : ℝ)) = 1 :=
      Finset.prod_eq_one fun m hm => ite_eq_right (Finset.mem_erase.mp hm).1
    rw [h1, mul_one]
    ring
  rw [show (fun θ => (gradLocalHilbertSchmidtCost j θ) ^ 2) = _ from funext hprod,
    integral_const_mul, uniformAnglesMeasure_eq, integral_fintype_prod_eq_prod (f := φ),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [φ, ↓reduceIte, integral_uniformAngle_half_sin_sq]
  have h1 : ∏ m ∈ Finset.univ.erase j,
      ∫ t, (if m = j then ((1 / 2 : ℝ) * Real.sin t) ^ 2 else (1 : ℝ)) ∂uniformAngleMeasure = 1 :=
    Finset.prod_eq_one fun m hm => by
      simp_rw [ite_eq_right (Finset.mem_erase.mp hm).1]
      exact integral_uniformAngle_one
  rw [h1, mul_one]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

/-- **Exact closed-form gradient variance of `C_L^{(1)}(α)`** (Eq. (8), `main.tex:204–207, 315`):
`Var[∂_j C_L^{(1)}(α)] = (1/8) (3/8)^{n-1} ((1 - α)² + (2/3)(n - 1) α (1 - α) + (n - 1) α² +
((n - 1)(n - 2) / 9) α²)`. -/
theorem var_grad_truncatedLocalCost1 {n : ℕ} (α : ℝ) (j : Fin n) :
    ∫ θ, (gradTruncatedLocalCost 1 (fun _ => α) j θ) ^ 2 ∂(uniformAnglesMeasure n) =
      (1 / 8 : ℝ) * (3 / 8 : ℝ) ^ (n - 1) *
        ((1 - α) ^ 2 + (2 / 3 : ℝ) * ((n - 1 : ℕ) : ℝ) * α * (1 - α) +
          ((n - 1 : ℕ) : ℝ) * α ^ 2 +
          (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) / 9) * α ^ 2) := by
  rw [var_grad_truncatedLocalCost 1 (fun _ => α) j]
  congr 1
  set E : Finset (Fin n) := Finset.univ.erase j
  have hEcard : E.card = n - 1 := by
    simp [E, Finset.card_erase_of_mem (Finset.mem_univ j)]
  have hw0 : weightDiff 1 (fun _ => α) 0 = 1 - α := by simp [weightDiff_eq]
  have hw1 : weightDiff 1 (fun _ => α) 1 = α := by simp [weightDiff_eq]
  have hpow1 : E.powersetCard 1 = E.image (fun s => ({s} : Finset (Fin n))) := by
    ext S
    simp only [Finset.mem_powersetCard, Finset.mem_image, Finset.card_eq_one]
    constructor
    · rintro ⟨hSE, ⟨s, rfl⟩⟩
      exact ⟨s, hSE (Finset.mem_singleton_self s), rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨Finset.singleton_subset_iff.mpr hs, ⟨s, rfl⟩⟩
  have hs01 : ∑ T ∈ E.powersetCard 1, (1 / 3 : ℝ) ^ (symmDiff ∅ T).card =
      ((n - 1 : ℕ) : ℝ) / 3 := by
    rw [hpow1, Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
    have hterm : ∀ s ∈ E, (1 / 3 : ℝ) ^ (symmDiff (∅ : Finset (Fin n)) {s}).card = 1 / 3 := by
      intro s _
      have hsd : symmDiff (∅ : Finset (Fin n)) {s} = {s} := by ext x; simp [Finset.mem_symmDiff]
      rw [hsd]; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hEcard]
    ring
  have hs10 : ∑ T ∈ E.powersetCard 1, (1 / 3 : ℝ) ^ (symmDiff T ∅).card =
      ((n - 1 : ℕ) : ℝ) / 3 := by
    rw [hpow1, Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
    have hterm : ∀ s ∈ E, (1 / 3 : ℝ) ^ (symmDiff ({s} : Finset (Fin n)) ∅).card = 1 / 3 := by
      intro s _
      have hsd : symmDiff ({s} : Finset (Fin n)) ∅ = {s} := by ext x; simp [Finset.mem_symmDiff]
      rw [hsd]; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hEcard]
    ring
  have hs11 : ∑ T₁ ∈ E.powersetCard 1, ∑ T₂ ∈ E.powersetCard 1,
      (1 / 3 : ℝ) ^ (symmDiff T₁ T₂).card =
      ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) / 9 := by
    rw [hpow1, Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
    have hinner : ∀ s₁ ∈ E,
        ∑ T₂ ∈ E.image (fun s => ({s} : Finset (Fin n))),
          (1 / 3 : ℝ) ^ (symmDiff {s₁} T₂).card =
        1 + ((n - 2 : ℕ) : ℝ) / 9 := by
      intro s₁ hs₁
      rw [Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h),
        ← Finset.add_sum_erase _ _ hs₁]
      have hdiag : (1 / 3 : ℝ) ^ (symmDiff ({s₁} : Finset (Fin n)) {s₁}).card = 1 := by simp
      rw [hdiag]
      congr 1
      have hoff : ∀ s₂ ∈ E.erase s₁,
          (1 / 3 : ℝ) ^ (symmDiff ({s₁} : Finset (Fin n)) {s₂}).card = 1 / 9 := by
        intro s₂ hs₂
        have hne : s₁ ≠ s₂ := (Finset.mem_erase.mp hs₂).1.symm
        have hsd : symmDiff ({s₁} : Finset (Fin n)) {s₂} = {s₁, s₂} := by
          ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
          constructor
          · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp
          · rintro (rfl | rfl)
            · left; exact ⟨rfl, hne⟩
            · right; exact ⟨rfl, hne.symm⟩
        rw [hsd, Finset.card_pair hne]
        norm_num
      rw [Finset.sum_congr rfl hoff, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hs₁, hEcard]
      have hsub : n - 1 - 1 = n - 2 := by omega
      rw [hsub]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hEcard]
    ring
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hw0, hw1,
    Finset.powersetCard_zero, Finset.sum_singleton, symmDiff_self, Finset.bot_eq_empty,
    Finset.card_empty, pow_zero, hs01, hs10, hs11]
  ring

/-- **Strict variance boost of `C_L^{(1)}(α)` over global `C_hs^state`** (`main.tex:204–209, 315`):
for every `n ≥ 4` and every `α > 0`, `Var[∂_j C_L^{(1)}(α)] > Var[∂_j C_hs^state]`. -/
theorem var_grad_truncatedLocalCost1_gt_hs {n : ℕ} (hn : 4 ≤ n) {α : ℝ} (hα : 0 < α) (j : Fin n) :
    ∫ θ, (gradHilbertSchmidtCost j θ) ^ 2 ∂(uniformAnglesMeasure n) <
      ∫ θ, (gradTruncatedLocalCost 1 (fun _ => α) j θ) ^ 2 ∂(uniformAnglesMeasure n) := by
  rw [var_grad_hilbertSchmidtStateCost j, var_grad_truncatedLocalCost1 α j]
  have hpre : (0 : ℝ) < (1 / 8 : ℝ) * (3 / 8 : ℝ) ^ (n - 1) := by positivity
  have hn1 : (3 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    have : 3 ≤ n - 1 := by omega
    exact_mod_cast this
  have hn2 : (2 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by
    have : 2 ≤ n - 2 := by omega
    exact_mod_cast this
  have hfac : 1 < (1 - α) ^ 2 + (2 / 3 : ℝ) * ((n - 1 : ℕ) : ℝ) * α * (1 - α) +
      ((n - 1 : ℕ) : ℝ) * α ^ 2 +
      (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) / 9) * α ^ 2 := by
    have hrew : (1 - α) ^ 2 + (2 / 3 : ℝ) * ((n - 1 : ℕ) : ℝ) * α * (1 - α) +
        ((n - 1 : ℕ) : ℝ) * α ^ 2 +
        (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) / 9) * α ^ 2 =
        1 + (2 / 3 : ℝ) * (((n - 1 : ℕ) : ℝ) - 3) * α +
          (1 + ((n - 1 : ℕ) : ℝ) / 3 + ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) / 9) * α ^ 2 := by
      ring
    rw [hrew]
    have hlin : 0 ≤ (2 / 3 : ℝ) * (((n - 1 : ℕ) : ℝ) - 3) * α := by nlinarith
    have hquad : 0 < (1 + ((n - 1 : ℕ) : ℝ) / 3 +
        ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) / 9) * α ^ 2 := by positivity
    linarith
  nlinarith

/-- **Exact gradient variance of the `k`-qubit marginalized cost** (comparing with Eq. (17),
`main.tex:318`): for `k < n` and `k ≤ j`,
`Var[∂/∂θ_j C_marg^{(k)}] = (1/8) · (3/8)^{n - k - 1}`. -/
theorem var_grad_marginalizedCost {n k : ℕ} (j : Fin n) (hjk : k ≤ j.1) :
    ∫ θ, (gradMarginalizedCost k j θ) ^ 2 ∂(uniformAnglesMeasure n) =
      (1 / 8 : ℝ) * (3 / 8 : ℝ) ^ (n - k - 1) := by
  have : IsProbabilityMeasure uniformAngleMeasure := isProbabilityMeasure_uniformAngleMeasure
  let φ : Fin n → ℝ → ℝ := fun m t =>
    if m = j then ((1 / 2 : ℝ) * Real.sin t) ^ 2
    else if m.1 < k then 1
    else (Real.cos (t / 2)) ^ 4
  have hsq : ∀ θ : Fin n → ℝ,
      (gradMarginalizedCost k j θ) ^ 2 = ∏ m : Fin n, φ m (θ m) := by
    intro θ
    simp only [φ]
    rw [gradMarginalizedCost_eq, mul_pow, ← Finset.prod_pow,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left rfl]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    rw [ite_eq_right (Finset.mem_erase.mp hm).1]
    split_ifs <;> ring
  rw [show (fun θ => (gradMarginalizedCost k j θ) ^ 2) = _ from funext hsq,
    uniformAnglesMeasure_eq, integral_fintype_prod_eq_prod (f := φ),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [φ, ↓reduceIte, integral_uniformAngle_half_sin_sq]
  congr 1
  have hval :
      ∏ m ∈ Finset.univ.erase j,
        ∫ t, (if m = j then ((1 / 2 : ℝ) * Real.sin t) ^ 2
          else if m.1 < k then 1 else (Real.cos (t / 2)) ^ 4) ∂uniformAngleMeasure =
      ∏ m ∈ Finset.univ.erase j, if m.1 < k then (1 : ℝ) else (3 / 8 : ℝ) := by
    refine Finset.prod_congr rfl fun m hm => ?_
    simp_rw [ite_eq_right (Finset.mem_erase.mp hm).1]
    split_ifs
    · exact integral_uniformAngle_one
    · exact integral_uniformAngle_cos_half_pow_four
  rw [hval, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have hcard : ((Finset.univ.erase j).filter fun m : Fin n => ¬(m.1 < k)).card = n - k - 1 := by
    have hfilt : (Finset.univ.erase j).filter (fun m : Fin n => ¬(m.1 < k)) =
        (Finset.univ.filter fun m : Fin n => ¬(m.1 < k)).erase j := by
      ext m; simp [and_comm]
    rw [hfilt, Finset.card_erase_of_mem (by simp [hjk])]
    have hge : (Finset.univ.filter fun m : Fin n => ¬(m.1 < k)).card = n - k := by
      have hdisj : Disjoint (Finset.univ.filter fun m : Fin n => m.1 < k)
          (Finset.univ.filter fun m : Fin n => ¬(m.1 < k)) := by
        rw [Finset.disjoint_left]; intro x hx; simp only [Finset.mem_filter] at hx ⊢; tauto
      have hunion : (Finset.univ.filter fun m : Fin n => m.1 < k) ∪
          (Finset.univ.filter fun m : Fin n => ¬(m.1 < k)) = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hcomp : (Finset.univ.filter fun m : Fin n => m.1 < k).card +
          (Finset.univ.filter fun m : Fin n => ¬(m.1 < k)).card = n := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
      have hlt : (Finset.univ.filter fun m : Fin n => m.1 < k).card = k := by
        have hkn : k ≤ n := by omega
        refine Finset.card_eq_of_bijective
          (fun i hi => ⟨i, by omega⟩) ?_ ?_ ?_
        · intro m hm
          have hmk : m.1 < k := (Finset.mem_filter.mp hm).2
          exact ⟨m.1, hmk, Fin.ext rfl⟩
        · intro i hi; simp [hi]
        · intro i₁ i₂ _ _ h; exact congr_arg Fin.val h
      rw [hlt] at hcomp
      omega
    rw [hge]
  exact hcard

/-- Exact `8/3` constant-factor variance growth per increment of `k` for `marginalizedCost k`
(explaining the `(3/8)^{n - k - 1}` formula in Eq. (17), `main.tex:318`). -/
theorem var_grad_marginalizedCost_succ {n k : ℕ} (j : Fin n) (hjk : k + 1 ≤ j.1) :
    ∫ θ, (gradMarginalizedCost (k + 1) j θ) ^ 2 ∂(uniformAnglesMeasure n) =
      (8 / 3 : ℝ) * ∫ θ, (gradMarginalizedCost k j θ) ^ 2 ∂(uniformAnglesMeasure n) := by
  rw [var_grad_marginalizedCost j hjk, var_grad_marginalizedCost j (by omega)]
  have hexp : n - k - 1 = (n - (k + 1) - 1) + 1 := by omega
  rw [hexp, pow_succ]
  ring

/-! ### Exact counterexamples to constant `8/3` scaling for symmetric `C_L^{(k)}(α)` (Eq. (17)) -/

/-- **Counterexample at `n = 3` to constant `8/3`-factor variance growth for symmetric
`C_L^{(k)}(α)` in Eq. (17) (`main.tex:315–319`)**:
for `n = 3` qubits and canonical weights `α_r = (3 - r) / 3`,
- `Var[∂_j C_L^{(0)}] = 9 / 512`,
- `Var[∂_j C_L^{(1)}] = 113 / 4608` (`≠ (8 / 3) * (9 / 512) = 216 / 4608`),
- `Var[∂_j C_L^{(2)}] = 1 / 72 = 64 / 4608 < 113 / 4608 = Var[∂_j C_L^{(1)}]`
(so the variance of symmetric `C_L^{(k)}(α)` neither grows by a constant factor `8 / 3` nor
increases monotonically with `k`). -/
theorem truncatedLocalCost_var_not_const_factor_three :
    let α : ℕ → ℝ := fun r => ((3 - r : ℕ) : ℝ) / 3
    let j : Fin 3 := ⟨0, by omega⟩
    ∫ θ, (gradTruncatedLocalCost 0 α j θ) ^ 2 ∂(uniformAnglesMeasure 3) = 9 / 512 ∧
    ∫ θ, (gradTruncatedLocalCost 1 α j θ) ^ 2 ∂(uniformAnglesMeasure 3) = 113 / 4608 ∧
    ∫ θ, (gradTruncatedLocalCost 2 α j θ) ^ 2 ∂(uniformAnglesMeasure 3) = 1 / 72 ∧
    ∫ θ, (gradTruncatedLocalCost 1 α j θ) ^ 2 ∂(uniformAnglesMeasure 3) ≠
      (8 / 3 : ℝ) * ∫ θ, (gradTruncatedLocalCost 0 α j θ) ^ 2 ∂(uniformAnglesMeasure 3) ∧
    ∫ θ, (gradTruncatedLocalCost 2 α j θ) ^ 2 ∂(uniformAnglesMeasure 3) <
      ∫ θ, (gradTruncatedLocalCost 1 α j θ) ^ 2 ∂(uniformAnglesMeasure 3) := by
  intro α j
  have hv0 : ∫ θ, (gradTruncatedLocalCost 0 α j θ) ^ 2 ∂(uniformAnglesMeasure 3) = 9 / 512 := by
    have heq : (fun θ => (gradTruncatedLocalCost 0 α j θ) ^ 2) =
        fun θ => (gradHilbertSchmidtCost j θ) ^ 2 := by
      funext θ; congr 1; rw [gradTruncatedLocalCost_eq, gradHilbertSchmidtCost_eq]
      simp [weightDiff_eq]
    rw [heq, var_grad_hilbertSchmidtStateCost j]
    norm_num
  have hv1 : ∫ θ, (gradTruncatedLocalCost 1 α j θ) ^ 2 ∂(uniformAnglesMeasure 3) = 113 / 4608 := by
    have heq : (fun θ => (gradTruncatedLocalCost 1 α j θ) ^ 2) =
        fun θ => (gradTruncatedLocalCost 1 (fun _ => (2 / 3 : ℝ)) j θ) ^ 2 := by
      funext θ
      apply congrArg (· ^ 2)
      simp only [gradTruncatedLocalCost_eq, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, weightDiff_eq]
      have hα1 : α 1 = 2 / 3 := by norm_num [α]
      simp [hα1]
    rw [heq, var_grad_truncatedLocalCost1 (2 / 3) j]
    norm_num
  have hv2 : ∫ θ, (gradTruncatedLocalCost 2 α j θ) ^ 2 ∂(uniformAnglesMeasure 3) = 1 / 72 := by
    have heq : (fun θ => (gradTruncatedLocalCost 2 α j θ) ^ 2) =
        fun θ => (gradLocalHilbertSchmidtCost j θ) ^ 2 := by
      funext θ; congr 1
      exact gradTruncatedLocalCost_full_eq_lhs (n := 3) (by omega) j θ
    rw [heq, var_grad_localHilbertSchmidtCost (n := 3) (by omega) j]
    norm_num
  refine ⟨hv0, hv1, hv2, ?_, ?_⟩
  · rw [hv0, hv1]; norm_num
  · rw [hv1, hv2]; norm_num

/-- **Counterexample at `n = 4`** with canonical weights `α_r = (4 - r) / 4`:
`Var[∂_j C_L^{(0)}] = 27 / 4096`, `Var[∂_j C_L^{(1)}] = 135 / 8192` (`≠ (8/3) * 27/4096`),
and `Var[∂_j C_L^{(3)}] = 1 / 128 < 135 / 8192 = Var[∂_j C_L^{(1)}]`. -/
theorem truncatedLocalCost_var_not_const_factor_four :
    let α : ℕ → ℝ := fun r => ((4 - r : ℕ) : ℝ) / 4
    let j : Fin 4 := ⟨0, by omega⟩
    ∫ θ, (gradTruncatedLocalCost 0 α j θ) ^ 2 ∂(uniformAnglesMeasure 4) = 27 / 4096 ∧
    ∫ θ, (gradTruncatedLocalCost 1 α j θ) ^ 2 ∂(uniformAnglesMeasure 4) = 135 / 8192 ∧
    ∫ θ, (gradTruncatedLocalCost 3 α j θ) ^ 2 ∂(uniformAnglesMeasure 4) = 1 / 128 ∧
    ∫ θ, (gradTruncatedLocalCost 1 α j θ) ^ 2 ∂(uniformAnglesMeasure 4) ≠
      (8 / 3 : ℝ) * ∫ θ, (gradTruncatedLocalCost 0 α j θ) ^ 2 ∂(uniformAnglesMeasure 4) ∧
    ∫ θ, (gradTruncatedLocalCost 3 α j θ) ^ 2 ∂(uniformAnglesMeasure 4) <
      ∫ θ, (gradTruncatedLocalCost 1 α j θ) ^ 2 ∂(uniformAnglesMeasure 4) := by
  intro α j
  have hv0 : ∫ θ, (gradTruncatedLocalCost 0 α j θ) ^ 2 ∂(uniformAnglesMeasure 4) = 27 / 4096 := by
    have heq : (fun θ => (gradTruncatedLocalCost 0 α j θ) ^ 2) =
        fun θ => (gradHilbertSchmidtCost j θ) ^ 2 := by
      funext θ; congr 1; rw [gradTruncatedLocalCost_eq, gradHilbertSchmidtCost_eq]
      simp [weightDiff_eq]
    rw [heq, var_grad_hilbertSchmidtStateCost j]
    norm_num
  have hv1 : ∫ θ, (gradTruncatedLocalCost 1 α j θ) ^ 2 ∂(uniformAnglesMeasure 4) = 135 / 8192 := by
    have heq : (fun θ => (gradTruncatedLocalCost 1 α j θ) ^ 2) =
        fun θ => (gradTruncatedLocalCost 1 (fun _ => (3 / 4 : ℝ)) j θ) ^ 2 := by
      funext θ
      apply congrArg (· ^ 2)
      simp only [gradTruncatedLocalCost_eq, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, weightDiff_eq]
      have hα1 : α 1 = 3 / 4 := by norm_num [α]
      simp [hα1]
    rw [heq, var_grad_truncatedLocalCost1 (3 / 4) j]
    norm_num
  have hv3 : ∫ θ, (gradTruncatedLocalCost 3 α j θ) ^ 2 ∂(uniformAnglesMeasure 4) = 1 / 128 := by
    have heq : (fun θ => (gradTruncatedLocalCost 3 α j θ) ^ 2) =
        fun θ => (gradLocalHilbertSchmidtCost j θ) ^ 2 := by
      funext θ; congr 1
      exact gradTruncatedLocalCost_full_eq_lhs (n := 4) (by omega) j θ
    rw [heq, var_grad_localHilbertSchmidtCost (n := 4) (by omega) j]
    norm_num
  refine ⟨hv0, hv1, hv3, ?_, ?_⟩
  · rw [hv0, hv1]; norm_num
  · rw [hv1, hv3]; norm_num

end Papers.arxiv_2301_08609

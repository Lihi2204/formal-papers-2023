module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Tight Bounds on List-Decodable and List-Recoverable Zero-Rate Codes", arXiv:2309.01800 (v1),
   https://arxiv.org/abs/2309.01800. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01800.ListDecProps

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Bernstein Convexity and Schur-Convexity for `f(P, U_L)`

First half of the Schur-convexity and extremal-distribution analysis in Section 3.2
(`list-dec-function-props.tex`) of
`arXiv:2309.01800v1`:

1. `bernstein_symm_convexOn`: convexity on `[0, 1]` of Bernstein polynomials with discrete-convex
   weights (`2 * ψ (k + 1) ≤ ψ k + ψ (k + 2)`).
2. `plur_comp_equiv`, `fLD_uniformDist_eq`: permutation invariance of `plur` and the explicit
   expression for `fLD P (uniformDist L)`.
3. `isSchurConvexOn_sum_plur`, `fLD_le_fLD_Pqp`: Schur-convexity of expected plurality on the
   nonnegative orthant and extremal reduction to `Pqp q (max_a P a)`.

## Formalization Notes

None (see `ListDecConcavity.lean` for `\label{thm:concave}`).
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2309_01800

private lemma card_fin_filter_lt (q m : ℕ) (hm : m ≤ q) :
    (Finset.univ.filter fun i : Fin q ↦ i.1 < m).card = m := by
  have h : (Finset.univ.filter fun i : Fin q ↦ i.1 < m).card = (Finset.range m).card :=
    Finset.card_bij (fun i _ ↦ i.1)
      (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun j hj ↦
        ⟨⟨j, (Finset.mem_range.mp hj).trans_le hm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩
  rwa [Finset.card_range] at h

/-! ### 1. Bernstein Polynomial Convexity -/

section BernsteinConvexity

private noncomputable def bernsteinPoly (m : ℕ) (ψ : ℕ → ℝ) (α : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * α ^ k * (1 - α) ^ (m - k) * ψ k

private lemma bernsteinPoly_reflect (m : ℕ) (ψ : ℕ → ℝ) (α : ℝ) :
    bernsteinPoly m ψ (1 - α) = bernsteinPoly m (fun k ↦ ψ (m - k)) α := by
  simp only [bernsteinPoly]
  rw [← Finset.sum_range_reflect _ (m + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show m + 1 - 1 - k = m - k by omega, Nat.choose_symm hkm, Nat.sub_sub_self hkm,
    sub_sub_cancel]; ring

private lemma bernsteinPoly_succ (m : ℕ) (ψ : ℕ → ℝ) (α : ℝ) :
    bernsteinPoly (m + 1) ψ α =
      (1 - α) * bernsteinPoly m ψ α + α * bernsteinPoly m (fun k ↦ ψ (k + 1)) α := by
  simp only [bernsteinPoly]
  rw [Finset.sum_range_succ']
  have h1 : ∑ k ∈ Finset.range (m + 1),
      (Nat.choose (m + 1) (k + 1) : ℝ) * α ^ (k + 1) * (1 - α) ^ (m + 1 - (k + 1)) * ψ (k + 1) =
      α * (∑ k ∈ Finset.range (m + 1),
        (Nat.choose m k : ℝ) * α ^ k * (1 - α) ^ (m - k) * ψ (k + 1)) +
      ∑ k ∈ Finset.range (m + 1),
        (Nat.choose m (k + 1) : ℝ) * α ^ (k + 1) * (1 - α) ^ (m - k) * ψ (k + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.choose_succ_succ m k, Nat.cast_add, show m + 1 - (k + 1) = m - k by omega, pow_succ]
    ring
  have h2 : (1 - α) * ∑ k ∈ Finset.range (m + 1),
      (Nat.choose m k : ℝ) * α ^ k * (1 - α) ^ (m - k) * ψ k =
      (∑ k ∈ Finset.range (m + 1),
        (Nat.choose m (k + 1) : ℝ) * α ^ (k + 1) * (1 - α) ^ (m - k) * ψ (k + 1)) +
      (Nat.choose (m + 1) 0 : ℝ) * α ^ 0 * (1 - α) ^ (m + 1 - 0) * ψ 0 := by
    rw [Finset.sum_range_succ (f := fun k ↦
        (Nat.choose m (k + 1) : ℝ) * α ^ (k + 1) * (1 - α) ^ (m - k) * ψ (k + 1)),
      Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, zero_mul, add_zero,
      Finset.sum_range_succ' (f := fun k ↦
        (Nat.choose m k : ℝ) * α ^ k * (1 - α) ^ (m - k) * ψ k), mul_add, Finset.mul_sum]
    have htail : ∑ k ∈ Finset.range m, (1 - α) * ((Nat.choose m (k + 1) : ℝ) * α ^ (k + 1) *
        (1 - α) ^ (m - (k + 1)) * ψ (k + 1)) =
        ∑ k ∈ Finset.range m,
          (Nat.choose m (k + 1) : ℝ) * α ^ (k + 1) * (1 - α) ^ (m - k) * ψ (k + 1) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hkm : k < m := Finset.mem_range.mp hk
        rw [show m - k = m - (k + 1) + 1 by omega, pow_succ]; ring
    rw [htail]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul, pow_succ]
    ring
  rw [h1, h2]; ring

private lemma hasDerivAt_bernsteinPoly (m : ℕ) (ψ : ℕ → ℝ) (α : ℝ) :
    HasDerivAt (bernsteinPoly m ψ)
      (match m with
      | 0 => 0
      | n + 1 => ((n + 1 : ℕ) : ℝ) * bernsteinPoly n (fun k ↦ ψ (k + 1) - ψ k) α) α := by
  induction m generalizing ψ with
  | zero =>
    have hc : bernsteinPoly 0 ψ = fun _ ↦ ψ 0 := funext fun _ ↦ by simp [bernsteinPoly]
    rw [hc]; exact hasDerivAt_const α (ψ 0)
  | succ m ih =>
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) α := by
      simpa using (hasDerivAt_id α).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ t) 1 α := hasDerivAt_id α
    have hcomb := (h1.fun_mul (ih ψ)).fun_add (h2.fun_mul (ih (fun k ↦ ψ (k + 1))))
    have hfun : (fun t ↦ (1 - t) * bernsteinPoly m ψ t +
        t * bernsteinPoly m (fun k ↦ ψ (k + 1)) t) = bernsteinPoly (m + 1) ψ :=
      funext fun t ↦ (bernsteinPoly_succ m ψ t).symm
    rw [hfun] at hcomb
    cases m with
    | zero => convert hcomb using 1; simp [bernsteinPoly]; ring
    | succ n =>
      convert hcomb using 1
      have hdiff : bernsteinPoly (n + 1) (fun k ↦ ψ (k + 1)) α - bernsteinPoly (n + 1) ψ α =
          bernsteinPoly (n + 1) (fun k ↦ ψ (k + 1) - ψ k) α := by
        simp only [bernsteinPoly, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hrec := bernsteinPoly_succ n (fun k ↦ ψ (k + 1) - ψ k) α
      change ((n + 2 : ℕ) : ℝ) * bernsteinPoly (n + 1) (fun k ↦ ψ (k + 1) - ψ k) α = _
      rw [show ((n + 2 : ℕ) : ℝ) = 1 + ((n + 1 : ℕ) : ℝ) by push_cast; ring, add_mul, one_mul]
      nth_rw 1 [← hdiff]
      rw [hrec]; dsimp; ring

/-- Convexity on `[0, 1]` of Bernstein polynomials with discrete-convex weights
(`2 * ψ (k + 1) ≤ ψ k + ψ (k + 2)`). -/
theorem bernstein_symm_convexOn (m : ℕ) (ψ : ℕ → ℝ)
    (hψ : ∀ k, k + 2 ≤ m → 2 * ψ (k + 1) ≤ ψ k + ψ (k + 2)) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun α ↦ ∑ k ∈ Finset.range (m + 1),
      (Nat.choose m k : ℝ) * α ^ k * (1 - α) ^ (m - k) * ψ k) := by
  change ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (bernsteinPoly m ψ)
  have hcont : Continuous (bernsteinPoly m ψ) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_bernsteinPoly m ψ x).continuousAt
  rcases m with _ | _ | n
  · have hc : bernsteinPoly 0 ψ = fun _ ↦ ψ 0 := funext fun _ ↦ by simp [bernsteinPoly]
    rw [hc]; exact convexOn_const (ψ 0) (convex_Icc 0 1)
  · refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) hcont.continuousOn
      (f' := fun _ ↦ ψ 1 - ψ 0) (f'' := fun _ ↦ 0)
      (fun x _ ↦ by simpa [bernsteinPoly] using (hasDerivAt_bernsteinPoly 1 ψ x).hasDerivWithinAt)
      (fun x _ ↦ (hasDerivAt_const x (ψ 1 - ψ 0)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
  · refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) hcont.continuousOn
      (f' := fun α ↦ ((n + 2 : ℕ) : ℝ) * bernsteinPoly (n + 1) (fun k ↦ ψ (k + 1) - ψ k) α)
      (f'' := fun α ↦ ((n + 2 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) *
        bernsteinPoly n (fun k ↦ (ψ (k + 2) - ψ (k + 1)) - (ψ (k + 1) - ψ k)) α))
      (fun x _ ↦ (hasDerivAt_bernsteinPoly (n + 2) ψ x).hasDerivWithinAt)
      (fun x _ ↦ ((hasDerivAt_bernsteinPoly (n + 1) (fun k ↦ ψ (k + 1) - ψ k) x).const_mul
        ((n + 2 : ℕ) : ℝ)).hasDerivWithinAt)
      (fun x hx ↦ ?_)
    rw [interior_Icc] at hx
    refine mul_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk ↦ ?_))
    have hkm : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h2 := hψ k (by omega)
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1.le _))
      (pow_nonneg (sub_nonneg.mpr hx.2.le) _)) (by linarith)

private lemma bernstein_symm_pinch (m : ℕ) (ψ : ℕ → ℝ)
    (hψ_conv : ∀ k, k + 2 ≤ m → 2 * ψ (k + 1) ≤ ψ k + ψ (k + 2))
    (hψ_symm : ∀ k ≤ m, ψ (m - k) = ψ k)
    {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ k ∈ Finset.range (m + 1),
      (Nat.choose m k : ℝ) * ((1 - t) * x + t * y) ^ k * (t * x + (1 - t) * y) ^ (m - k) * ψ k ≤
    ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * x ^ k * y ^ (m - k) * ψ k := by
  by_cases hs : x + y = 0
  · rw [show x = 0 by linarith, show y = 0 by linarith]; simp
  · have hs_pos : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hs)
    let α : ℝ := x / (x + y)
    have hα0 : 0 ≤ α := div_nonneg hx hs_pos.le
    have hα1 : α ≤ 1 := (div_le_one hs_pos).mpr (by linarith)
    have hx_eq : x = (x + y) * α := by dsimp only [α]; field_simp [hs_pos.ne']
    have hy_eq : y = (x + y) * (1 - α) := by dsimp only [α]; field_simp [hs_pos.ne']; ring
    have hxp : (1 - t) * x + t * y = (x + y) * ((1 - t) * α + t * (1 - α)) := by
      dsimp only [α]; field_simp [hs_pos.ne']; ring
    have hyp : t * x + (1 - t) * y = (x + y) * (1 - ((1 - t) * α + t * (1 - α))) := by
      dsimp only [α]; field_simp [hs_pos.ne']; ring
    have hscale : ∀ β : ℝ,
        ∑ k ∈ Finset.range (m + 1),
          (Nat.choose m k : ℝ) * ((x + y) * β) ^ k * ((x + y) * (1 - β)) ^ (m - k) * ψ k =
        (x + y) ^ m * bernsteinPoly m ψ β := fun β ↦ by
      dsimp only [bernsteinPoly]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_pow, mul_pow]
      calc (Nat.choose m k : ℝ) * ((x + y) ^ k * β ^ k) *
              ((x + y) ^ (m - k) * (1 - β) ^ (m - k)) * ψ k
          = ((x + y) ^ k * (x + y) ^ (m - k)) *
              ((Nat.choose m k : ℝ) * β ^ k * (1 - β) ^ (m - k) * ψ k) := by ring
        _ = (x + y) ^ m * ((Nat.choose m k : ℝ) * β ^ k * (1 - β) ^ (m - k) * ψ k) := by
            rw [← pow_add, Nat.add_sub_of_le hkm]
    rw [hxp, hyp, hscale ((1 - t) * α + t * (1 - α)),
      show (∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * x ^ k * y ^ (m - k) * ψ k) =
        (x + y) ^ m * bernsteinPoly m ψ α by
          rw [← hscale α]; exact Finset.sum_congr rfl fun k _ ↦ by rw [← hx_eq, ← hy_eq]]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs_pos.le m)
    have hconv := (bernstein_symm_convexOn m ψ hψ_conv).2 ⟨hα0, hα1⟩
      ⟨sub_nonneg.mpr hα1, by linarith⟩ (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    change bernsteinPoly m ψ ((1 - t) • α + t • (1 - α)) ≤
      (1 - t) • bernsteinPoly m ψ α + t • bernsteinPoly m ψ (1 - α) at hconv
    have hsymm : bernsteinPoly m ψ (1 - α) = bernsteinPoly m ψ α := by
      rw [bernsteinPoly_reflect]
      exact Finset.sum_congr rfl fun k hk ↦ by
        dsimp only; rw [hψ_symm k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    simpa only [smul_eq_mul, hsymm, ← add_mul, sub_add_cancel, one_mul] using hconv

end BernsteinConvexity

/-! ### 2. Schur-Convexity of Expected Plurality and Reduction to `P_{q,p}` -/

section SchurConvexityAndPqp

/-- Plurality is invariant under relabeling the alphabet `[q]`. -/
theorem plur_comp_equiv {q L : ℕ} (σ : Equiv.Perm (Fin q)) (x : Fin L → Fin q) :
    plur (σ ∘ x) = plur x := by
  rw [plur_def, plur_def]
  have hcard : ∀ a : Fin q, (Finset.univ.filter fun i : Fin L ↦ (σ ∘ x) i = a).card =
      (Finset.univ.filter fun i : Fin L ↦ x i = σ.symm a).card := fun a ↦ by
    congr 1; ext i; simp [Function.comp_apply, Equiv.eq_symm_apply]
  refine le_antisymm (Finset.sup_le fun a _ ↦ ?_) (Finset.sup_le fun a _ ↦ ?_)
  · rw [hcard a]
    exact Finset.le_sup (f := fun b : Fin q ↦ (Finset.univ.filter fun i : Fin L ↦ x i = b).card)
      (Finset.mem_univ (σ.symm a))
  · have ha : (Finset.univ.filter fun i : Fin L ↦ x i = a).card =
        (Finset.univ.filter fun i : Fin L ↦ (σ ∘ x) i = σ a).card := by
      rw [hcard (σ a), Equiv.symm_apply_apply]
    rw [ha]
    exact Finset.le_sup
      (f := fun b : Fin q ↦ (Finset.univ.filter fun i : Fin L ↦ (σ ∘ x) i = b).card)
      (Finset.mem_univ (σ a))

private lemma sum_powerset_eq_bernstein {L : ℕ} (I : Finset (Fin L)) (p₁ p₂ : ℝ) (ψ : ℕ → ℝ) :
    ∑ S ∈ I.powerset, p₁ ^ S.card * p₂ ^ (I.card - S.card) * ψ S.card =
      ∑ k ∈ Finset.range (I.card + 1),
        (Nat.choose I.card k : ℝ) * p₁ ^ k * p₂ ^ (I.card - k) * ψ k := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := I.powerset) (t := Finset.range (I.card + 1))
    (g := Finset.card) (fun S hS ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hS))))
    (fun S ↦ p₁ ^ S.card * p₂ ^ (I.card - S.card) * ψ S.card)
  rw [← hfib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfilt : I.powerset.filter (fun S ↦ S.card = k) = I.powersetCard k := by
    ext S; simp [Finset.mem_powersetCard, Finset.mem_powerset]
  rw [hfilt, Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]),
    Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]; ring

private lemma sum_plur_pinch_step {q L : ℕ} (P : Fin q → ℝ) (hP : ∀ i, 0 ≤ P i)
    {a b : Fin q} (hab : a ≠ b) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let P' := Function.update (Function.update P a ((1 - t) * P a + t * P b)) b
      (t * P a + (1 - t) * P b)
    (∑ x : Fin L → Fin q, (∏ i : Fin L, P' (x i)) * (plur x : ℝ)) ≤
      ∑ x : Fin L → Fin q, (∏ i : Fin L, P (x i)) * (plur x : ℝ) := by
  classical
  intro P'
  let mask : (Fin L → Fin q) → (Fin L → Option (Fin q)) :=
    fun x i ↦ if x i = a ∨ x i = b then none else some (x i)
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin L → Fin q)) mask
      (fun x ↦ (∏ i : Fin L, P' (x i)) * (plur x : ℝ)),
    ← Finset.sum_fiberwise (Finset.univ : Finset (Fin L → Fin q)) mask
      (fun x ↦ (∏ i : Fin L, P (x i)) * (plur x : ℝ))]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  by_cases hz : ∃ i : Fin L, z i = some a ∨ z i = some b
  · have hemp : Finset.univ.filter (fun x : Fin L → Fin q ↦ mask x = z) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hmask; obtain ⟨i, hi⟩ := hz; have hmi := congrFun hmask i
      dsimp only [mask] at hmi; split_ifs at hmi with hx
      · rcases hi with h | h <;> simp [h] at hmi
      · rcases hi with h1 | h2
        · rw [h1] at hmi; exact hx (Or.inl (Option.some.inj hmi))
        · rw [h2] at hmi; exact hx (Or.inr (Option.some.inj hmi))
    simp [hemp]
  · push Not at hz
    let I : Finset (Fin L) := Finset.univ.filter fun i : Fin L ↦ z i = none
    let M : ℕ := (Finset.univ.filter fun c : Fin q ↦ c ≠ a ∧ c ≠ b).sup
      fun c ↦ (Finset.univ.filter fun i : Fin L ↦ z i = some c).card
    let ψ : ℕ → ℝ := fun k ↦ (max M (max k (I.card - k)) : ℝ)
    let W : ℝ := ∏ i ∈ Finset.univ \ I, P (Option.getD (z i) a)
    have eval_fiber (Q : Fin q → ℝ)
        (hQ_out : ∀ i ∉ I, Q (Option.getD (z i) a) = P (Option.getD (z i) a)) :
        (∑ x ∈ Finset.univ.filter (fun x : Fin L → Fin q ↦ mask x = z),
          (∏ i : Fin L, Q (x i)) * (plur x : ℝ)) =
        W * ∑ k ∈ Finset.range (I.card + 1),
          (Nat.choose I.card k : ℝ) * Q a ^ k * Q b ^ (I.card - k) * ψ k := by
      let mkX : Finset (Fin L) → (Fin L → Fin q) := fun S i ↦
        Option.getD (z i) (if i ∈ S then a else b)
      have hbij : (∑ x ∈ Finset.univ.filter (fun x : Fin L → Fin q ↦ mask x = z),
          (∏ i : Fin L, Q (x i)) * (plur x : ℝ)) =
          ∑ S ∈ I.powerset, (∏ i : Fin L, Q (mkX S i)) * (plur (mkX S) : ℝ) := by
        refine (Finset.sum_bij (fun S _ ↦ mkX S) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
        · intro S _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦ ?_⟩
          rcases Option.eq_none_or_eq_some (z i) with hzi | ⟨c, hzi⟩
          · by_cases hiS : i ∈ S <;> simp [mask, mkX, hzi, hiS]
          · have hc := hz i
            have hca : c ≠ a := fun h ↦ hc.1 (hzi.trans (congrArg some h))
            have hcb : c ≠ b := fun h ↦ hc.2 (hzi.trans (congrArg some h))
            simp [mask, mkX, hzi, hca, hcb]
        · intro S₁ hS₁ S₂ hS₂ heq; ext i
          have hget : ∀ {S}, S ⊆ I → i ∈ S → z i = none := fun hS hi ↦
            (Finset.mem_filter.mp (hS hi)).2
          refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
          · have hval := congrFun heq i
            simp only [mkX, hget (Finset.mem_powerset.mp hS₁) hi, Option.getD_none, hi,
              ↓reduceIte] at hval
            split_ifs at hval with hi2
            · exact hi2
            · exact absurd hval hab
          · have hval := congrFun heq i
            simp only [mkX, hget (Finset.mem_powerset.mp hS₂) hi, Option.getD_none, hi,
              ↓reduceIte] at hval
            split_ifs at hval with hi1
            · exact hi1
            · exact absurd hval.symm hab
        · intro x hx
          refine ⟨I.filter (fun i ↦ x i = a), Finset.mem_powerset.mpr (Finset.filter_subset _ _),
            funext fun i ↦ ?_⟩
          have hmi := congrFun (Finset.mem_filter.mp hx).2 i
          rcases Option.eq_none_or_eq_some (z i) with hzi | ⟨c, hzi⟩
          · have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzi⟩
            simp only [mkX, hzi, Option.getD_none, Finset.mem_filter, hiI, true_and]
            simp only [mask, hzi] at hmi
            by_cases hxa : x i = a
            · simp [hxa]
            · by_cases hxb : x i = b
              · simp [hxb, hab.symm]
              · simp [hxa, hxb] at hmi
          · simp only [mkX, hzi, Option.getD_some]
            simp only [mask, hzi] at hmi
            by_cases hxab : x i = a ∨ x i = b
            · simp [hxab] at hmi
            · simp only [hxab, ↓reduceIte, Option.some.injEq] at hmi; exact hmi.symm
      rw [hbij]
      have hterm : ∀ S ∈ I.powerset,
          (∏ i : Fin L, Q (mkX S i)) * (plur (mkX S) : ℝ) =
            W * (Q a ^ S.card * Q b ^ (I.card - S.card) * ψ S.card) := by
        intro S hS
        have hSI : S ⊆ I := Finset.mem_powerset.mp hS
        have hprod : ∏ i : Fin L, Q (mkX S i) = W * (Q a ^ S.card * Q b ^ (I.card - S.card)) := by
          rw [← Finset.prod_sdiff (Finset.subset_univ I)]
          have h1 : ∏ i ∈ Finset.univ \ I, Q (mkX S i) = W :=
            Finset.prod_congr rfl fun i hi ↦ by
              have hiI : i ∉ I := (Finset.mem_sdiff.mp hi).2
              rcases Option.eq_none_or_eq_some (z i) with hzi | ⟨c, hzi⟩
              · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩) hiI
              · simpa [mkX, hzi] using hQ_out i hiI
          have h2 : ∏ i ∈ I, Q (mkX S i) = Q a ^ S.card * Q b ^ (I.card - S.card) := by
            rw [← Finset.prod_sdiff hSI]
            have hS' : ∏ i ∈ S, Q (mkX S i) = Q a ^ S.card := by
              rw [Finset.prod_congr rfl (fun i hi ↦ show Q (mkX S i) = Q a by
                  simp [mkX, (Finset.mem_filter.mp (hSI hi)).2, hi]),
                Finset.prod_const]
            have hIS : ∏ i ∈ I \ S, Q (mkX S i) = Q b ^ (I.card - S.card) := by
              rw [Finset.prod_congr rfl (fun i hi ↦ show Q (mkX S i) = Q b by
                  simp [mkX, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2,
                    (Finset.mem_sdiff.mp hi).2]),
                Finset.prod_const, Finset.card_sdiff_of_subset hSI]
            rw [hIS, hS', mul_comm]
          rw [h1, h2]
        have hplur : plur (mkX S) = max M (max S.card (I.card - S.card)) := by
          rw [plur_def]
          have hca : (Finset.univ.filter fun i : Fin L ↦ mkX S i = a) = S := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkX]
            rcases Option.eq_none_or_eq_some (z i) with hzi | ⟨c, hzi⟩
            · rw [hzi, Option.getD_none]; split_ifs with hiS <;> simp [hiS, hab.symm]
            · have hne : c ≠ a := fun h ↦ (hz i).1 (hzi.trans (congrArg some h))
              rw [hzi, Option.getD_some]
              exact ⟨fun h ↦ absurd h hne, fun h ↦ absurd (hSI h) (by simp [I, hzi])⟩
          have hcb : (Finset.univ.filter fun i : Fin L ↦ mkX S i = b) = I \ S := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, mkX]
            rcases Option.eq_none_or_eq_some (z i) with hzi | ⟨c, hzi⟩
            · have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzi⟩
              rw [hzi, Option.getD_none]; split_ifs with hiS <;> simp [hiS, hab, hiI]
            · have hne : c ≠ b := fun h ↦ (hz i).2 (hzi.trans (congrArg some h))
              rw [hzi, Option.getD_some]
              exact ⟨fun h ↦ absurd h hne, fun h ↦ absurd h.1 (by simp [I, hzi])⟩
          have hcc : ∀ c : Fin q, c ≠ a → c ≠ b →
              (Finset.univ.filter fun i : Fin L ↦ mkX S i = c) =
                Finset.univ.filter fun i : Fin L ↦ z i = some c := fun c hca' hcb' ↦ by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkX]
            rcases Option.eq_none_or_eq_some (z i) with hzi | ⟨d, hzi⟩
            · rw [hzi, Option.getD_none]; split_ifs <;> simp [hca'.symm, hcb'.symm]
            · rw [hzi, Option.getD_some]; simp
          let f := fun c : Fin q ↦ (Finset.univ.filter fun i : Fin L ↦ mkX S i = c).card
          refine le_antisymm (Finset.sup_le fun c _ ↦ ?_) (max_le ?_ (max_le ?_ ?_))
          · by_cases hca' : c = a
            · subst hca'; rw [hca]; exact le_max_of_le_right (le_max_left _ _)
            · by_cases hcb' : c = b
              · subst hcb'; rw [hcb, Finset.card_sdiff_of_subset hSI]
                exact le_max_of_le_right (le_max_right _ _)
              · rw [hcc c hca' hcb']
                exact le_max_of_le_left (Finset.le_sup
                  (f := fun c : Fin q ↦ (Finset.univ.filter fun i : Fin L ↦ z i = some c).card)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca', hcb'⟩))
          · refine Finset.sup_le fun c hc ↦ ?_
            have hc' := (Finset.mem_filter.mp hc).2
            rw [← hcc c hc'.1 hc'.2]; exact Finset.le_sup (f := f) (Finset.mem_univ c)
          · nth_rw 1 [← hca]; exact Finset.le_sup (f := f) (Finset.mem_univ a)
          · rw [← Finset.card_sdiff_of_subset hSI]; nth_rw 1 [← hcb]
            exact Finset.le_sup (f := f) (Finset.mem_univ b)
        have hcast : ((max M (max S.card (I.card - S.card)) : ℕ) : ℝ) = ψ S.card := by
          simp only [ψ]; push_cast [Finset.card_le_card hSI]; rfl
        rw [hprod, hplur, hcast, mul_assoc]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_powerset_eq_bernstein]
    rw [eval_fiber P' (fun i hiI ↦ by
      rcases Option.eq_none_or_eq_some (z i) with hzi | ⟨c, hzi⟩
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩) hiI
      · have hc := hz i; rw [hzi] at hc
        simp [P', hzi, Function.update_of_ne (fun h ↦ hc.2 (congrArg some h)),
          Function.update_of_ne (fun h ↦ hc.1 (congrArg some h))]),
      eval_fiber P (fun _ _ ↦ rfl),
      show P' a = (1 - t) * P a + t * P b by simp [P', Function.update_of_ne hab],
      show P' b = t * P a + (1 - t) * P b by simp [P', Function.update_self]]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦ hP _)
    refine bernstein_symm_pinch I.card ψ (fun k hk ↦ ?_) (fun k hk ↦ ?_) (hP a) (hP b) ht0 ht1
    · have hnat : 2 * max M (max (k + 1) (I.card - (k + 1))) ≤
          max M (max k (I.card - k)) + max M (max (k + 2) (I.card - (k + 2))) := by omega
      have hcast : ∀ j ≤ I.card, ψ j = (max M (max j (I.card - j)) : ℕ) := fun j hj ↦ by
        simp only [ψ]; push_cast [hj]; rfl
      rw [hcast k (by omega), hcast (k + 1) (by omega), hcast (k + 2) (by omega)]
      exact_mod_cast hnat
    · dsimp only [ψ]
      rw [Nat.cast_sub hk, sub_sub_cancel, max_comm ((I.card : ℝ) - k) k]

/-- `P ↦ ∑ x, (∏ i, P (x i)) * (plur x : ℝ)` is Schur-convex on the nonnegative orthant
(`list-dec-function-props.tex`). -/
theorem isSchurConvexOn_sum_plur (q L : ℕ) :
    TauCeti.IsSchurConvexOn {P : Fin q → ℝ | ∀ i, 0 ≤ P i}
      (fun P ↦ ∑ x : Fin L → Fin q, (∏ i : Fin L, P (x i)) * (plur x : ℝ)) := by
  refine TauCeti.isSchurConvexOn_pi_of_pinch (convex_Ici 0) ?_ ?_
  · rw [TauCeti.isPermInvariantOn_def]; intro P _ σ
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ σ) _ _ fun x ↦ ?_
    have h1 : (Equiv.piCongrRight fun _ : Fin L ↦ σ) x = σ ∘ x := rfl
    rw [h1, plur_comp_equiv]; rfl
  · exact fun P hP a b hab t ht ↦ sum_plur_pinch_step P hP hab ht.1 ht.2

/-- Explicit expression for `fLD P (uniformDist L)` in terms of expected plurality. -/
theorem fLD_uniformDist_eq {q L : ℕ} (hq : 0 < q) (hL : 0 < L) (P : Fin q → ℝ) :
    fLD P (uniformDist L) =
      1 - (L : ℝ)⁻¹ * ∑ x : Fin L → Fin q, (∏ i : Fin L, P (x i)) * (plur x : ℝ) := by
  have hL_nn : (0 : ℝ) ≤ (L : ℝ)⁻¹ := (inv_pos.mpr (Nat.cast_pos.mpr hL)).le
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hmax : ∀ x : Fin L → Fin q,
      maxOmega (uniformDist L) x = (L : ℝ)⁻¹ * (plur x : ℝ) := fun x ↦ by
    rw [maxOmega_def]; simp only [hq, dite_true, plur_def]
    have hterm : ∀ a : Fin q, (∑ i : Fin L, if x i = a then uniformDist L i else 0) =
        (L : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin L ↦ x i = a).card : ℝ) := fun a ↦ by
      rw [← Finset.sum_filter,
        Finset.sum_congr rfl (fun i _ ↦ uniformDist_apply L i), Finset.sum_const, nsmul_eq_mul,
        mul_comm]
    simp_rw [hterm]
    refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (Finset.le_sup (f := fun a : Fin q ↦ (Finset.univ.filter fun i : Fin L ↦ x i = a).card)
        (Finset.mem_univ a))) hL_nn) ?_
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a : Fin q ↦ (Finset.univ.filter fun i : Fin L ↦ x i = a).card)
    rw [← Finset.sup'_eq_sup Finset.univ_nonempty, ha₀]
    exact Finset.le_sup' (fun a : Fin q ↦
      (L : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin L ↦ x i = a).card : ℝ)) (Finset.mem_univ a₀)
  rw [fLD_def]; congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [hmax x]; ring

private lemma decSort_Pqp {q : ℕ} (hq : 2 ≤ q) {p : ℝ} (hp : (1 - p) / ((q : ℝ) - 1) ≤ p) :
    TauCeti.decSort (Pqp q p) = Pqp q p ∘ Equiv.swap ⟨0, by omega⟩ ⟨q - 1, by omega⟩ := by
  let q0 : Fin q := ⟨0, by omega⟩
  let qLast : Fin q := ⟨q - 1, by omega⟩
  have hsw_iff : ∀ k : Fin q, Equiv.swap q0 qLast k = qLast ↔ k = q0 := fun k ↦ by
    rw [← Equiv.swap_apply_left q0 qLast]; exact (Equiv.swap q0 qLast).injective.eq_iff
  have hval : ∀ k : Fin q, Pqp q p (Equiv.swap q0 qLast k) =
      if k = q0 then p else (1 - p) / ((q : ℝ) - 1) := fun k ↦ by
    rw [Pqp_apply]
    have hq_iff : (Equiv.swap q0 qLast k).1 + 1 = q ↔ k = q0 := by
      rw [← hsw_iff k, Fin.ext_iff]; dsimp only [qLast]; omega
    simp [hq_iff]
  have hanti : Antitone (Pqp q p ∘ Equiv.swap q0 qLast) := fun i j hij ↦ by
    dsimp only [Function.comp_apply]; rw [hval i, hval j]
    by_cases hi0 : i = q0 <;> by_cases hj0 : j = q0
    · simp [hi0, hj0]
    · simp only [hi0, hj0, ↓reduceIte]; exact hp
    · exact absurd (Fin.ext (by
        have h1 : i.1 ≤ j.1 := hij; have h2 : j.1 = 0 := congrArg Fin.val hj0
        change i.1 = 0; omega)) hi0
    · simp [hi0, hj0]
  rw [← TauCeti.decSort_comp_perm (Pqp q p) (Equiv.swap q0 qLast)]
  exact TauCeti.decSort_eq_self_of_antitone hanti

/-- Extremal reduction of `fLD P (uniformDist L)` to `P_{q,p}` with `p = max_a P a`
(`list-dec-function-props.tex`). -/
theorem fLD_le_fLD_Pqp {q L : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ L) {P : Fin q → ℝ}
    (hP : P ∈ Optimization.piStdSimplex (Fin q)) :
    fLD P (uniformDist L) ≤
      fLD (Pqp q (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ P)) (uniformDist L) := by
  let q0 : Fin q := ⟨0, by omega⟩
  let qLast : Fin q := ⟨q - 1, by omega⟩
  let p : ℝ := Finset.univ.sup' ⟨q0, Finset.mem_univ q0⟩ P
  have hP_prob := Optimization.mem_piStdSimplex_iff.mp hP
  have hP_nn : ∀ a, 0 ≤ P a := hP_prob.nonneg
  have hp0 : 0 ≤ p := (hP_nn q0).trans (Finset.le_sup' P (Finset.mem_univ q0))
  have hp1 : p ≤ 1 := Finset.sup'_le _ _ fun a _ ↦ hP_prob.le_one a
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  have hqp : (1 - p) / ((q : ℝ) - 1) ≤ p := by
    have hsum_le : (1 : ℝ) ≤ (q : ℝ) * p :=
      calc (1 : ℝ) = ∑ a : Fin q, P a := hP_prob.sum_eq_one.symm
        _ ≤ ∑ _a : Fin q, p := Finset.sum_le_sum fun a _ ↦ Finset.le_sup' P (Finset.mem_univ a)
        _ = (q : ℝ) * p := by simp
    rw [div_le_iff₀ hq1_pos]; linarith
  have hPqp_prob := isProbDist_Pqp hq hp0 hp1
  have hPqp_nn : ∀ a, 0 ≤ Pqp q p a := hPqp_prob.nonneg
  have hmaj : TauCeti.MajorizedBy (Pqp q p) P := by
    rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
    refine ⟨?_, by rw [hPqp_prob.sum_eq_one, hP_prob.sum_eq_one]⟩
    rw [TauCeti.weaklySubmajorizedBy_def]; intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · by_cases hkq : q ≤ k
      · rw [TauCeti.prefixSum_of_le hkq, TauCeti.prefixSum_of_le hkq,
          TauCeti.sum_decSort, TauCeti.sum_decSort, hPqp_prob.sum_eq_one, hP_prob.sum_eq_one]
      · have hk_lt : k < q := lt_of_not_ge hkq
        have hk_ge1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hq0_mem : q0 ∈ Finset.univ.filter fun i : Fin q ↦ i.1 < k :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, show q0.1 < k from hk_ge1⟩
        have hdec0 : TauCeti.decSort P q0 = p :=
          le_antisymm (by rw [TauCeti.decSort_eq_comp_sortDesc]
                          exact Finset.le_sup' P (Finset.mem_univ _))
            (Finset.sup'_le _ _ fun a _ ↦ TauCeti.le_decSort_zero P (by omega) a)
        have hdec_Pqp := decSort_Pqp hq hqp
        have hprefix_eq : ∀ x : Fin q → ℝ, TauCeti.prefixSum k x = x q0 +
            ∑ i ∈ (Finset.univ.filter fun i : Fin q ↦ i.1 < k).erase q0, x i := fun x ↦ by
          rw [TauCeti.prefixSum_def, ← Finset.add_sum_erase _ x hq0_mem]
        rw [hprefix_eq (TauCeti.decSort (Pqp q p)), hprefix_eq (TauCeti.decSort P), hdec0,
          show TauCeti.decSort (Pqp q p) q0 = p by
            rw [hdec_Pqp]; simp [q0, Pqp_apply, Nat.sub_add_cancel (by omega : 1 ≤ q)]]
        refine add_le_add le_rfl ?_
        let A : Finset (Fin q) := (Finset.univ.filter fun i : Fin q ↦ i.1 < k).erase q0
        let C : Finset (Fin q) := Finset.univ \ (Finset.univ.filter fun i : Fin q ↦ i.1 < k)
        have hAcard : A.card = k - 1 := by
          rw [Finset.card_erase_of_mem hq0_mem, card_fin_filter_lt q k hk_lt.le]
        have hCcard : C.card = q - k := by
          rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
            Fintype.card_fin, card_fin_filter_lt q k hk_lt.le]
        have hPqpA : ∑ i ∈ A, TauCeti.decSort (Pqp q p) i =
            ((k : ℝ) - 1) * ((1 - p) / ((q : ℝ) - 1)) := by
          have hc : ∑ i ∈ A, TauCeti.decSort (Pqp q p) i =
              ∑ _i ∈ A, (1 - p) / ((q : ℝ) - 1) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hsw : Equiv.swap q0 qLast i ≠ qLast := fun h ↦
              (Finset.mem_erase.mp hi).1
                ((Equiv.swap q0 qLast).injective (h.trans (Equiv.swap_apply_left q0 qLast).symm))
            rw [hdec_Pqp, Function.comp_apply, Pqp_apply]
            have hif : ¬ ((Equiv.swap q0 qLast i).1 + 1 = q) := fun h ↦
              hsw (Fin.ext (show (Equiv.swap q0 qLast i).1 = q - 1 by omega))
            split_ifs with h'
            · exact absurd h' hif
            · rfl
          rw [hc, Finset.sum_const, hAcard, nsmul_eq_mul, Nat.cast_sub hk_ge1, Nat.cast_one]
        rw [hPqpA]
        rcases eq_or_ne k 1 with rfl | hk1
        · have hA0 : (Finset.univ.filter fun i : Fin q ↦ i.1 < 1).erase q0 = ∅ :=
            Finset.card_eq_zero.mp hAcard
          rw [hA0, Finset.sum_empty]; simp
        · let km : Fin q := ⟨k - 1, by omega⟩
          have hA_lo : ∀ i ∈ A, TauCeti.decSort P km ≤ TauCeti.decSort P i := fun i hi ↦
            TauCeti.decSort_antitone P (Fin.le_def.mpr (by
              have := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
              dsimp only [km]; omega))
          have hC_hi : ∀ j ∈ C, TauCeti.decSort P j ≤ TauCeti.decSort P km := fun j hj ↦
            TauCeti.decSort_antitone P (Fin.le_def.mpr (by
              have := (Finset.mem_sdiff.mp hj).2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
              dsimp only [km]; omega))
          have hsumAC : ∑ i ∈ A, TauCeti.decSort P i + ∑ j ∈ C, TauCeti.decSort P j = 1 - p := by
            have hdisj : Disjoint A C := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
              (Finset.mem_sdiff.mp hi2).2 (Finset.mem_erase.mp hi1).2
            have hun : A ∪ C = Finset.univ.erase q0 := by
              ext i
              simp only [A, C, Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff,
                Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hik : i.1 < k <;> by_cases hiq : i = q0
              · subst hiq; simp [show q0.1 < k from hk_ge1]
              · simp [hik, hiq]
              · subst hiq; exact absurd hk_ge1 (by simpa [q0] using hik)
              · simp [hik, hiq]
            rw [← Finset.sum_union hdisj, hun]
            have htot := Finset.add_sum_erase Finset.univ (TauCeti.decSort P) (Finset.mem_univ q0)
            rw [TauCeti.sum_decSort, hP_prob.sum_eq_one, hdec0] at htot; linarith
          have hAC1 : ((q : ℝ) - k) * (TauCeti.decSort P km * ((k : ℝ) - 1)) ≤
              ((q : ℝ) - k) * ∑ i ∈ A, TauCeti.decSort P i := by
            have hc := Finset.card_nsmul_le_sum A _ (TauCeti.decSort P km) hA_lo
            rw [hAcard, nsmul_eq_mul, Nat.cast_sub hk_ge1, Nat.cast_one] at hc
            exact mul_le_mul_of_nonneg_left (by linarith)
              (sub_nonneg.mpr (Nat.cast_le.mpr hk_lt.le))
          have hAC2 : ((k : ℝ) - 1) * ∑ j ∈ C, TauCeti.decSort P j ≤
              ((k : ℝ) - 1) * (TauCeti.decSort P km * ((q : ℝ) - k)) := by
            have hc := Finset.sum_le_card_nsmul C _ (TauCeti.decSort P km) hC_hi
            rw [hCcard, nsmul_eq_mul, Nat.cast_sub hk_lt.le] at hc
            exact mul_le_mul_of_nonneg_left (by linarith)
              (sub_nonneg.mpr (by exact_mod_cast hk_ge1))
          have hcross : ((k : ℝ) - 1) * (1 - p) ≤ ((q : ℝ) - 1) * ∑ i ∈ A, TauCeti.decSort P i := by
            nlinarith
          rw [mul_div_assoc', div_le_iff₀ hq1_pos]; linarith
  have hschur := TauCeti.isSchurConvexOn_iff.mp (isSchurConvexOn_sum_plur q L) hPqp_nn hP_nn hmaj
  rw [fLD_uniformDist_eq (by omega) hL P, fLD_uniformDist_eq (by omega) hL (Pqp q p)]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hschur (by positivity)) 1

end SchurConvexityAndPqp

end Papers.arxiv_2309_01800

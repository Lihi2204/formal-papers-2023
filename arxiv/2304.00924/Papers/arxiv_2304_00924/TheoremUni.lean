module

/- Source paper attribution (adapted work):
   Adapted from: Wlodzimierz Bryc and Yizao Wang, "Limit theorems for random Motzkin paths near
   boundary", arXiv:2304.00924 (https://arxiv.org/abs/2304.00924), Bernoulli (2024),
   DOI: https://doi.org/10.3150/23-bej1669. Copyright (c) 2023 Wlodzimierz Bryc and Yizao Wang.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2304_00924.Viennot
public import Papers.arxiv_2304_00924.MarkovMatrix
public import PaperLib.Probability.GeneratingFunction.MultivariateConvergence
public import PaperLib.Probability.Process.DiscreteWeakConvergence
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Boundary Universality for Random Motzkin Paths with Finite First Moments

Formalization of Theorem 1.1 (`\label{Thm-uni}`) and Remark 1.2 (failure of asymptotic
independence at `σ = 0`) from Bryc and Wang, *Limit theorems for random Motzkin paths near
boundary* (`arXiv:2304.00924`), proved under standard Lean axioms.

## Main declarations

- `isProbabilityMeasure_motzkinConstPathMeasure`: probability-measure criterion for
  constant-weight Motzkin paths of length `L ≥ |m₀ - n₀|`.
- `tendstoInDistribution_motzkinBoundary_of_finiteFirstMoment_subtype`,
  `tendstoInDistribution_motzkinBoundary_of_finiteFirstMoment`: **Theorem 1.1** (`\label{Thm-uni}`),
  joint convergence in distribution of `(γ^{(L)}, γ_{L-·}^{(L)})` to two independent discrete
  3-dimensional Bessel Markov chains with size-biased initial laws when `σ > 0` and both boundary
  measures have finite first moments.
- `tendstoInDistribution_motzkinBoundary_shifted_of_finiteFirstMoment_subtype`: corollary for the
  shifted reversed process `(γ^{(L)}, \tilde{γ}^{(L)})`, converging to `(X, X' - X'_0)`.
- `tendsto_endpoint_prob_sigma_zero_even`: **Remark 1.2**, exact limiting endpoint probability
  `lim_{N → ∞} Pr_{2N}(γ_{2N}^{(2N)} = 1) = 4 α_1 β_1 / (α_0 β_0 + 4 α_1 β_1)` at `σ = 0` when
  `α_n = β_n = 0` for `n ≥ 2`, showing failure of asymptotic independence.

## Source correspondence (`arXiv:2304.00924v3`)

- Section 1.2, Theorem 1.1 (`\label{Thm-uni}`) & Section 3:
  `tendstoInDistribution_motzkinBoundary_of_finiteFirstMoment_subtype`,
  `tendstoInDistribution_motzkinBoundary_of_finiteFirstMoment`,
  `tendstoInDistribution_motzkinBoundary_shifted_of_finiteFirstMoment_subtype`.
- Section 1.2, Remark 1.2: `tendsto_endpoint_prob_sigma_zero_even`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Combinatorics
open scoped ENNReal Topology

namespace Papers.arxiv_2304_00924

/-! ### Probability measure criterion and telescoping PGF identities -/

private lemma summable_of_nat_mul {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n)
    (hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n)) : Summable α := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun n : ℕ ↦ hα (n + 1)) (fun n : ℕ ↦ ?_)
    ((summable_nat_add_iff 1).mpr hs)
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hαn : 0 ≤ α (n + 1) := hα (n + 1)
  nlinarith

private lemma summable_mul_add_one' {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n)
    (hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n)) :
    Summable (fun n : ℕ ↦ α n * ((n : ℝ) + 1)) := by
  have hsum : (fun n : ℕ ↦ α n * ((n : ℝ) + 1)) = fun n : ℕ ↦ (n : ℝ) * α n + α n :=
    funext fun n : ℕ ↦ by ring
  rw [hsum]
  exact hs.add (summable_of_nat_mul hα hs)

/-- For `σ > 0`, nonnegative endpoint weights with finite first moments, and `L ≥ |m₀ - n₀|`
where `α_{m₀} > 0` and `β_{n₀} > 0`, `motzkinPathMeasure` is a probability measure. -/
theorem isProbabilityMeasure_motzkinConstPathMeasure
    {σ : ℝ} (hσ : 0 < σ) {α β : ℕ → ℝ}
    (hα : ∀ n, 0 ≤ α n) (hβ : ∀ n, 0 ≤ β n)
    (hsα : Summable (fun n : ℕ ↦ (n : ℝ) * α n))
    (hsβ : Summable (fun n : ℕ ↦ (n : ℝ) * β n))
    {L m₀ n₀ : ℕ} (hα0 : 0 < α m₀) (hβ0 : 0 < β n₀)
    (hle : Int.natAbs ((m₀ : ℤ) - n₀) ≤ L) :
    IsProbabilityMeasure (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L) := by
  have hs_pair := summable_motzkinNormConst_of_const hσ.le hα hβ
    (summable_of_nat_mul hα hsα) (summable_of_nat_mul hβ hsβ) L
  have hpos : 0 < motzkinNormConst (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L :=
    motzkinConstNormConst_pos_of_pos hσ hα hβ hs_pair hα0 hβ0 hle
  have hnn : ∀ γ : MotzkinPathSpace L,
      0 ≤ α γ.1 * motzkinPathWeight₃ (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) γ.2.2 * β γ.2.1 :=
    fun γ ↦ mul_nonneg (mul_nonneg (hα γ.1)
      (motzkinPathWeight₃_nonneg (fun _ ↦ zero_le_one) (fun _ ↦ hσ.le)
        (fun _ ↦ zero_le_one) γ.2.2)) (hβ γ.2.1)
  have hs_path := summable_motzkinPathSpace_weight_of_nonneg (fun _ ↦ zero_le_one) (fun _ ↦ hσ.le)
    (fun _ ↦ zero_le_one) hα hβ (by simpa only [motzkinWeightSum₃_const_eq] using hs_pair)
  exact isProbabilityMeasure_motzkinPathMeasure hnn hpos hs_path

private lemma prod_zpow_eq_telescoping :
    ∀ (K' : ℕ) (v : Fin (K' + 1) → ℝ), (∀ j, 0 < v j) → ∀ (a : ℕ → ℤ),
      ∏ j : Fin (K' + 1), v j ^ (a j.1) =
        (∏ j : Fin (K' + 1), v j) ^ (a 0) *
          ∏ r : Fin K',
            (∏ j ∈ Finset.univ.filter (fun j : Fin (K' + 1) ↦ r.1 < j.1), v j) ^
              (a (r.1 + 1) - a r.1)
  | 0, v, _, a => by simp
  | K' + 1, v, hv, a => by
    let v' : Fin (K' + 1) → ℝ := fun i ↦ v i.succ
    let t₀ : ℝ := ∏ j ∈ Finset.univ.filter (fun j : Fin (K' + 2) ↦ 0 < j.1), v j
    have ht₀_eq : t₀ = ∏ i : Fin (K' + 1), v' i := by
      dsimp only [t₀, v']
      refine Finset.prod_nbij' (fun j : Fin (K' + 2) ↦ ⟨j.1 - 1, by omega⟩) Fin.succ
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i _ ↦ by simp)
        (fun j hj ↦ ?_)
        (fun i _ ↦ Fin.ext (Nat.succ_sub_one i.1))
        (fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          congr 1; ext; dsimp; omega)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Fin.ext (by dsimp; omega)
    have ht₀_pos : 0 < t₀ := by
      rw [ht₀_eq]
      exact Finset.prod_pos fun i _ ↦ hv i.succ
    have hz_eq : (∏ j : Fin (K' + 2), v j) = v 0 * t₀ := by
      rw [Fin.prod_univ_succ, ht₀_eq]
    have hfilter_succ : ∀ r : Fin K',
        (∏ j ∈ Finset.univ.filter (fun j : Fin (K' + 2) ↦ r.1 + 1 < j.1), v j) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin (K' + 1) ↦ r.1 < i.1), v' i := by
      intro r
      dsimp only [v']
      refine Finset.prod_nbij' (fun j : Fin (K' + 2) ↦ ⟨j.1 - 1, by omega⟩) Fin.succ
        (fun j hj ↦ ?_) (fun i hi ↦ ?_) (fun j hj ↦ ?_)
        (fun i _ ↦ Fin.ext (Nat.succ_sub_one i.1))
        (fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          congr 1; ext; dsimp; omega)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hi ⊢; omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Fin.ext (by dsimp; omega)
    have ih := prod_zpow_eq_telescoping K' v' (fun i ↦ hv i.succ) (fun k ↦ a (k + 1))
    rw [Fin.prod_univ_succ (f := fun j : Fin (K' + 2) ↦ v j ^ (a j.1)),
      Fin.prod_univ_succ (f := fun r : Fin (K' + 1) ↦
        (∏ j ∈ Finset.univ.filter (fun j : Fin (K' + 2) ↦ r.1 < j.1), v j) ^
          (a (r.1 + 1) - a r.1))]
    change v 0 ^ (a 0) * ∏ i : Fin (K' + 1), v' i ^ (a (i.1 + 1)) =
      (∏ j : Fin (K' + 2), v j) ^ (a 0) *
        (t₀ ^ (a 1 - a 0) *
          ∏ r : Fin K',
            (∏ j ∈ Finset.univ.filter (fun j : Fin (K' + 2) ↦ r.1 + 1 < j.1), v j) ^
              (a (r.1 + 1 + 1) - a (r.1 + 1)))
    rw [ih, hz_eq, ← ht₀_eq, mul_zpow]
    simp_rw [hfilter_succ]
    calc v 0 ^ (a 0) * (t₀ ^ (a 1) *
            ∏ r : Fin K',
              (∏ i ∈ Finset.univ.filter (fun i : Fin (K' + 1) ↦ r.1 < i.1), v' i) ^
                (a (r.1 + 1 + 1) - a (r.1 + 1)))
        = v 0 ^ (a 0) * (t₀ ^ (a 0 + (a 1 - a 0))) *
            ∏ r : Fin K',
              (∏ i ∈ Finset.univ.filter (fun i : Fin (K' + 1) ↦ r.1 < i.1), v' i) ^
                (a (r.1 + 1 + 1) - a (r.1 + 1)) := by
          rw [add_sub_cancel, mul_assoc]
      _ = v 0 ^ (a 0) * t₀ ^ (a 0) *
            (t₀ ^ (a 1 - a 0) *
              ∏ r : Fin K',
                (∏ i ∈ Finset.univ.filter (fun i : Fin (K' + 1) ↦ r.1 < i.1), v' i) ^
                  (a (r.1 + 1 + 1) - a (r.1 + 1))) := by
          rw [zpow_add₀ ht₀_pos.ne']
          ring

private lemma prod_pow_eq_telescoping (K' : ℕ) {v : Fin (K' + 1) → ℝ} (hv : ∀ j, 0 < v j)
    (a : ℕ → ℕ) :
    ∏ j : Fin (K' + 1), v j ^ (a j.1) =
      (∏ j : Fin (K' + 1), v j) ^ (a 0) *
        ∏ r : Fin K',
          (∏ j ∈ Finset.univ.filter (fun j : Fin (K' + 1) ↦ r.1 < j.1), v j) ^
            ((a (r.1 + 1) : ℤ) - (a r.1 : ℤ)) := by
  simpa only [zpow_natCast] using prod_zpow_eq_telescoping K' v hv (fun k ↦ (a k : ℤ))

private lemma finset_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs1 := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    nlinarith [Finset.prod_nonneg (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))]

private lemma prod_telescoping_mem_Ioc {K' : ℕ} {v : Fin (K' + 1) → ℝ}
    (hv : ∀ j, v j ∈ Set.Ioo 0 1) :
    (∏ j : Fin (K' + 1), v j) ∈ Set.Ioc 0 1 ∧
      ∀ r : Fin K',
        (∏ j ∈ Finset.univ.filter (fun j : Fin (K' + 1) ↦ r.1 < j.1), v j) ∈ Set.Ioc 0 1 := by
  refine ⟨⟨Finset.prod_pos fun j _ ↦ (Set.mem_Ioo.mp (hv j)).1,
    finset_prod_le_one Finset.univ v (fun j _ ↦ (Set.mem_Ioo.mp (hv j)).1.le)
      (fun j _ ↦ (Set.mem_Ioo.mp (hv j)).2.le)⟩, fun r ↦ ?_⟩
  exact ⟨Finset.prod_pos fun j _ ↦ (Set.mem_Ioo.mp (hv j)).1,
    finset_prod_le_one (Finset.univ.filter (fun j : Fin (K' + 1) ↦ r.1 < j.1)) v
      (fun j _ ↦ (Set.mem_Ioo.mp (hv j)).1.le)
      (fun j _ ↦ (Set.mem_Ioo.mp (hv j)).2.le)⟩

/-! ### Tridiagonal transpose and semicircle integral representation -/

private lemma summable_tridiagOp_mul_add_one {σ r : ℝ} {v : ℕ → ℝ}
    (hv : Summable (fun n : ℕ ↦ |v n| * ((n : ℝ) + 1))) :
    Summable (fun n : ℕ ↦ |(tridiagOp σ r⁻¹ v) n| * ((n : ℝ) + 1)) := by
  have h1 : Summable (fun n : ℕ ↦
      (if n = 0 then 0 else |r| * |v (n - 1)|) * ((n : ℝ) + 1)) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n : ℕ ↦ ?_)
      (hv.mul_left (2 * |r|))
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_tsub_cancel_right]
    have h2 : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by push_cast; linarith
    calc |r| * |v n| * (((n + 1 : ℕ) : ℝ) + 1)
        ≤ |r| * |v n| * (2 * ((n : ℝ) + 1)) := by gcongr
      _ = (2 * |r|) * (|v n| * ((n : ℝ) + 1)) := by ring
  have h2 : Summable (fun n : ℕ ↦ |σ| * |v n| * ((n : ℝ) + 1)) := by
    simpa only [mul_assoc] using hv.mul_left |σ|
  have h3 : Summable (fun n : ℕ ↦ |r⁻¹| * |v (n + 1)| * ((n : ℝ) + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n : ℕ ↦ ?_)
      (((summable_nat_add_iff 1).mpr hv).mul_left |r⁻¹|)
    have hle : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    calc |r⁻¹| * |v (n + 1)| * ((n : ℝ) + 1)
        ≤ |r⁻¹| * |v (n + 1)| * (((n + 1 : ℕ) : ℝ) + 1) := by gcongr
      _ = |r⁻¹| * (|v (n + 1)| * (((n + 1 : ℕ) : ℝ) + 1)) := by ring
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n : ℕ ↦ ?_) ((h1.add h2).add h3)
  have hstep := abs_tridiagOp_apply_le σ r⁻¹ v n
  rw [inv_inv] at hstep
  have hmul := mul_le_mul_of_nonneg_right hstep (by positivity : 0 ≤ (n : ℝ) + 1)
  linarith [show ((if n = 0 then 0 else |r| * |v (n - 1)|) + |σ| * |v n| +
      |r⁻¹| * |v (n + 1)|) * ((n : ℝ) + 1) =
    (if n = 0 then 0 else |r| * |v (n - 1)|) * ((n : ℝ) + 1) +
      |σ| * |v n| * ((n : ℝ) + 1) + |r⁻¹| * |v (n + 1)| * ((n : ℝ) + 1) by ring]

private lemma summable_listFoldl_tridiagOp_mul_add_one (σ : ℝ) :
    ∀ (ls : List ℝ) {v : ℕ → ℝ},
      Summable (fun n : ℕ ↦ |v n| * ((n : ℝ) + 1)) →
      Summable (fun n : ℕ ↦ |(ls.foldl (fun w r ↦ tridiagOp σ r⁻¹ w) v) n| * ((n : ℝ) + 1))
  | [], _, hv => hv
  | _ :: rs, _, hv =>
    summable_listFoldl_tridiagOp_mul_add_one σ rs (summable_tridiagOp_mul_add_one hv)

private lemma tridiagOp_listFoldl_adjoint_tsum (σ : ℝ) :
    ∀ (ls : List ℝ), (∀ r ∈ ls, r ≠ 0) →
      ∀ (u v : ℕ → ℝ), (∃ Cu ≥ 0, ∀ n, |u n| ≤ Cu * ((n : ℝ) + 1)) →
        Summable (fun n : ℕ ↦ |v n| * ((n : ℝ) + 1)) →
        ∑' n : ℕ, u n * ((ls.foldl (fun w r ↦ tridiagOp σ r⁻¹ w) v) n) =
          ∑' n : ℕ, ((ls.foldr (fun r w ↦ tridiagOp σ r w) u) n) * v n
  | [], _, _, _, _, _ => by simp
  | r :: rs, hrs, u, v, ⟨Cu, hCu, hu⟩, hv => by
    have hrs' : ∀ x ∈ rs, x ≠ 0 := fun x hx ↦ hrs x (List.mem_cons_of_mem _ hx)
    have hv' : Summable (fun n : ℕ ↦ |(tridiagOp σ r⁻¹ v) n| * ((n : ℝ) + 1)) :=
      summable_tridiagOp_mul_add_one hv
    have ih := tridiagOp_listFoldl_adjoint_tsum σ rs hrs' u (tridiagOp σ r⁻¹ v)
      ⟨Cu, hCu, hu⟩ hv'
    let u' : ℕ → ℝ := rs.foldr (fun x w ↦ tridiagOp σ x w) u
    have hu'_bd : ∃ Cu' ≥ 0, ∀ n, |u' n| ≤ Cu' * ((n : ℝ) + 1) := by
      refine ⟨(rs.map (fun x ↦ |x⁻¹| + |σ| + 2 * |x| * 1)).prod * Cu, ?_, fun n ↦ ?_⟩
      · exact mul_nonneg
          (List.prod_nonneg fun x hx ↦ by rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)
          hCu
      · simpa only [one_pow, mul_one] using
          abs_listFoldr_tridiagOp_le (σ := σ) (ρ := 1) hCu le_rfl
            (fun k ↦ by simpa only [one_pow, mul_one] using hu k) rs n
    rcases hu'_bd with ⟨Cu', hCu', hu'⟩
    have h0 : Summable (fun n : ℕ ↦ |u' n| * |v n|) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun n ↦ (mul_le_mul_of_nonneg_right (hu' n) (abs_nonneg _)).trans
          (le_of_eq (by ring))) (hv.mul_left Cu')
    have h1 : Summable (fun n : ℕ ↦ |u' n| * |v (n + 1)|) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
        have hle : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
        calc |u' n| * |v (n + 1)|
            ≤ Cu' * ((n : ℝ) + 1) * |v (n + 1)| :=
              mul_le_mul_of_nonneg_right (hu' n) (abs_nonneg _)
          _ ≤ Cu' * (((n + 1 : ℕ) : ℝ) + 1) * |v (n + 1)| := by gcongr
          _ = Cu' * (|v (n + 1)| * (((n + 1 : ℕ) : ℝ) + 1)) := by ring)
        (((summable_nat_add_iff 1).mpr hv).mul_left Cu')
    have h2 : Summable (fun n : ℕ ↦ |u' (n + 1)| * |v n|) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
        have h2 : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by push_cast; linarith
        calc |u' (n + 1)| * |v n|
            ≤ Cu' * (((n + 1 : ℕ) : ℝ) + 1) * |v n| :=
              mul_le_mul_of_nonneg_right (hu' (n + 1)) (abs_nonneg _)
          _ ≤ Cu' * (2 * ((n : ℝ) + 1)) * |v n| := by gcongr
          _ = (2 * Cu') * (|v n| * ((n : ℝ) + 1)) := by ring)
        (hv.mul_left (2 * Cu'))
    simp only [List.foldl_cons, List.foldr_cons]
    rw [ih]
    change ∑' n : ℕ, u' n * tridiagOp σ r⁻¹ v n = ∑' n : ℕ, tridiagOp σ r u' n * v n
    rw [tridiagOp_adjoint_tsum σ r⁻¹ u' v h1 h2 h0, inv_inv]

private lemma continuous_listFoldr_tridiagOp_chebyshev (σ : ℝ) :
    ∀ (ls : List ℝ) (m : ℕ),
      Continuous (fun x : ℝ ↦
        (ls.foldr (fun r w ↦ tridiagOp σ r w)
          (fun n ↦ (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x)) m)
  | [], m => by
    simp only [List.foldr_nil]
    exact Polynomial.continuous _
  | r :: rs, m => by
    simp only [List.foldr_cons, tridiagOp_apply]
    have ih0 := continuous_listFoldr_tridiagOp_chebyshev σ rs (m - 1)
    have ih1 := continuous_listFoldr_tridiagOp_chebyshev σ rs m
    have ih2 := continuous_listFoldr_tridiagOp_chebyshev σ rs (m + 1)
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte, zero_add]
      rw [hm] at ih1 ih2
      simpa only [Pi.add_def, Pi.mul_def] using
        ((continuous_const (y := σ)).mul ih1).add ((continuous_const (y := r)).mul ih2)
    · simp only [hm, ↓reduceIte]
      simpa only [Pi.add_def, Pi.mul_def] using
        (((continuous_const (y := r⁻¹)).mul ih0).add
          ((continuous_const (y := σ)).mul ih1)).add ((continuous_const (y := r)).mul ih2)

private lemma integrable_semicircleReal_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-2) 2)) :
    Integrable f (TauCeti.Probability.semicircleReal 0 1) := by
  have hsupp : (TauCeti.Probability.semicircleReal 0 1).support ⊆ Set.Icc (-2) 2 := by
    simp [TauCeti.Probability.support_semicircleReal]
  have hae : ∀ᵐ x ∂(TauCeti.Probability.semicircleReal 0 1), x ∈ Set.Icc (-2) 2 :=
    (ae_iff.mpr Measure.measure_compl_support).mono fun _ hx ↦ hsupp hx
  rw [← Measure.restrict_eq_self_of_ae_mem hae]
  exact hf.integrableOn_Icc

private lemma listFoldr_tridiagOp_integral_semicircleReal (σ : ℝ) (M : ℕ) {G : ℝ → ℝ}
    (hG : ContinuousOn G (Set.Icc (-2) 2)) :
    ∀ (ls : List ℝ) (m : ℕ),
      (ls.foldr (fun r w ↦ tridiagOp σ r w)
        (fun a ↦ ∫ x, (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x * G x * (x + σ) ^ M
          ∂(TauCeti.Probability.semicircleReal 0 1))) m =
        ∫ x, (ls.foldr (fun r w ↦ tridiagOp σ r w)
            (fun n ↦ (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x)) m * G x * (x + σ) ^ M
          ∂(TauCeti.Probability.semicircleReal 0 1)
  | [], m => by simp
  | r :: rs, m => by
    let μ := TauCeti.Probability.semicircleReal 0 1
    let U : ℝ → ℕ → ℝ := fun x n ↦ (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x
    have hint : ∀ k : ℕ, Integrable
        (fun x ↦ (rs.foldr (fun t w ↦ tridiagOp σ t w) (U x)) k * G x * (x + σ) ^ M) μ :=
      fun k ↦ integrable_semicircleReal_of_continuousOn
        (((continuous_listFoldr_tridiagOp_chebyshev σ rs k).continuousOn.mul hG).mul
          (((continuous_id.add continuous_const).pow M).continuousOn))
    have ih0 := listFoldr_tridiagOp_integral_semicircleReal σ M hG rs (m - 1)
    have ih1 := listFoldr_tridiagOp_integral_semicircleReal σ M hG rs m
    have ih2 := listFoldr_tridiagOp_integral_semicircleReal σ M hG rs (m + 1)
    simp only [List.foldr_cons, tridiagOp_apply]
    change (if m = 0 then 0 else r⁻¹ * _) + σ * _ + r * _ =
      ∫ x, ((if m = 0 then 0 else
          r⁻¹ * (rs.foldr (fun t w ↦ tridiagOp σ t w) (U x)) (m - 1)) +
        σ * (rs.foldr (fun t w ↦ tridiagOp σ t w) (U x)) m +
        r * (rs.foldr (fun t w ↦ tridiagOp σ t w) (U x)) (m + 1)) * G x * (x + σ) ^ M ∂μ
    rw [ih0, ih1, ih2]
    dsimp only [U, μ] at hint ⊢
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte, zero_add]
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hint 0).const_mul σ) ((hint 1).const_mul r)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      ring
    · simp only [hm, ↓reduceIte]
      have h01 := integral_add ((hint (m - 1)).const_mul r⁻¹) ((hint m).const_mul σ)
      have h012 := integral_add (((hint (m - 1)).const_mul r⁻¹).add ((hint m).const_mul σ))
        ((hint (m + 1)).const_mul r)
      dsimp only [Pi.add_apply] at h012
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← h01, ← h012]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      ring

private lemma continuousOn_tsum_listFoldr_chebyshev {σ z₀ : ℝ} {α : ℕ → ℝ}
    (hα : ∀ n, 0 ≤ α n) (hsα : Summable (fun n : ℕ ↦ (n : ℝ) * α n))
    (hz₀ : 0 ≤ z₀) (hz₁ : z₀ ≤ 1) (ls : List ℝ) :
    ContinuousOn (fun x : ℝ ↦ ∑' n : ℕ, (z₀ ^ n * α n) *
      ((ls.foldr (fun r w ↦ tridiagOp σ r w)
        (fun k ↦ (Polynomial.Chebyshev.S ℝ (k : ℤ)).eval x)) n)) (Set.Icc (-2) 2) := by
  let C : ℝ := (ls.map (fun r ↦ |r⁻¹| + |σ| + 2 * |r|)).prod
  have hC : 0 ≤ C :=
    List.prod_nonneg fun x hx ↦ by rcases List.mem_map.mp hx with ⟨r, _, rfl⟩; positivity
  refine continuousOn_tsum (u := fun n : ℕ ↦ C * (α n * ((n : ℝ) + 1)))
    (fun n ↦ continuousOn_const.mul (continuous_listFoldr_tridiagOp_chebyshev σ ls n).continuousOn)
    ((summable_mul_add_one' hα hsα).mul_left C) fun n x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hz₀ n) (hα n))]
  have hfold := abs_listFoldr_tridiagOp_le (σ := σ) (ρ := 1) zero_le_one le_rfl
    (fun k ↦ by simpa only [one_pow, one_mul, mul_one] using abs_chebyshev_S_eval_le hx k) ls n
  simp only [one_pow, mul_one] at hfold
  calc z₀ ^ n * α n *
        |(ls.foldr (fun r w ↦ tridiagOp σ r w)
          (fun k ↦ (Polynomial.Chebyshev.S ℝ (k : ℤ)).eval x)) n|
      ≤ (1 * α n) * (C * ((n : ℝ) + 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_one₀ hz₀ hz₁) (hα n)) hfold
          (abs_nonneg _) (mul_nonneg zero_le_one (hα n))
    _ = C * (α n * ((n : ℝ) + 1)) := by ring

private lemma split_numerator_eq_integral_semicircleReal
    {σ z₀ z₁ : ℝ} (hσ : 0 ≤ σ) {α β : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n) (hβ : ∀ n, 0 ≤ β n)
    (hsα : Summable (fun n : ℕ ↦ (n : ℝ) * α n))
    (hsβ : Summable (fun n : ℕ ↦ (n : ℝ) * β n))
    (hz₀ : 0 < z₀) (hz₁ : z₀ ≤ 1) (hz₂ : 0 < z₁) (hz₃ : z₁ ≤ 1)
    {K' : ℕ} (t s : Fin K' → ℝ)
    (hs : ∀ j, 0 < s j) {L : ℕ} (hL : 2 * K' ≤ L) :
    (∑' m : ℕ, (z₀ ^ m * α m) * ((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w)
      (fun a ↦ ∑' b : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K' - K') a b *
          ((List.ofFn s).foldl (fun w r ↦ tridiagOp σ r⁻¹ w) (fun n ↦ z₁ ^ n * β n) b))) m) =
      ∫ x,
        ((∑' m : ℕ, (z₀ ^ m * α m) * ((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w)
          (fun k ↦ (Polynomial.Chebyshev.S ℝ (k : ℤ)).eval x)) m) *
        (∑' n : ℕ, (z₁ ^ n * β n) * ((List.ofFn s).foldr (fun r w ↦ tridiagOp σ r w)
          (fun k ↦ (Polynomial.Chebyshev.S ℝ (k : ℤ)).eval x)) n)) *
        (x + σ) ^ (L - 2 * K') ∂(TauCeti.Probability.semicircleReal 0 1) := by
  let μ := TauCeti.Probability.semicircleReal 0 1
  let U : ℝ → ℕ → ℝ := fun x n ↦ (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x
  let G : ℝ → ℝ := fun x ↦ ∑' b : ℕ,
    (z₁ ^ b * β b) * ((List.ofFn s).foldr (fun r w ↦ tridiagOp σ r w) (U x)) b
  let H : ℝ → ℝ := fun x ↦ ∑' m : ℕ, (z₀ ^ m * α m) *
    ((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w) (U x)) m
  have hG_cont : ContinuousOn G (Set.Icc (-2) 2) :=
    continuousOn_tsum_listFoldr_chebyshev hβ hsβ hz₂.le hz₃ (List.ofFn s)
  have hs_ne : ∀ r ∈ List.ofFn s, r ≠ 0 := by
    intro r hr; rcases List.mem_ofFn.mp hr with ⟨j, rfl⟩; exact (hs j).ne'
  let v₀ : ℕ → ℝ := fun n ↦ z₁ ^ n * β n
  have hv_sum : Summable (fun n : ℕ ↦ |v₀ n| * ((n : ℝ) + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (summable_mul_add_one' hβ hsβ)
    dsimp [v₀]
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg hz₂.le n) (hβ n))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (hβ n) (pow_le_one₀ hz₂.le hz₃)) (by positivity)
  let w : ℕ → ℝ := (List.ofFn s).foldl (fun w r ↦ tridiagOp σ r⁻¹ w) v₀
  have hw_sum : Summable (fun b : ℕ ↦ |w b| * ((b : ℝ) + 1)) :=
    summable_listFoldl_tridiagOp_mul_add_one σ (List.ofFn s) hv_sum
  have hae_Icc : ∀ᵐ x ∂μ, x ∈ Set.Icc (-2 : ℝ) 2 := by
    filter_upwards [TauCeti.Probability.ae_mem_Icc_semicircleReal 0 1] with x hx
    norm_num at hx; exact hx
  have hinner : ∀ a : ℕ,
      (∑' b : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K' - K') a b * w b) =
      ∫ x, U x a * G x * (x + σ) ^ (L - 2 * K') ∂μ := by
    intro a
    rw [show L - K' - K' = L - 2 * K' by omega]
    let Fb : ℕ → ℝ → ℝ := fun b x ↦ U x a * (U x b * w b) * (x + σ) ^ (L - 2 * K')
    have hFb_int : ∀ b : ℕ, Integrable (Fb b) μ := fun b ↦
      integrable_semicircleReal_of_continuousOn
        ((((Polynomial.continuous _).mul ((Polynomial.continuous _).mul continuous_const)).mul
          ((continuous_id.add continuous_const).pow _)).continuousOn)
    let Mb : ℝ := ((a : ℝ) + 1) * (2 + σ) ^ (L - 2 * K') * (∑' b : ℕ, |w b| * ((b : ℝ) + 1))
    have hFb_lt : ∑' b : ℕ, ∫⁻ x, ‖Fb b x‖ₑ ∂μ < ∞ := by
      rw [← lintegral_tsum (fun b ↦ (hFb_int b).1.eNorm)]
      have hae_bd : ∀ᵐ x ∂μ, ∑' b : ℕ, ‖Fb b x‖ₑ ≤ ENNReal.ofReal Mb := by
        filter_upwards [hae_Icc] with x hx
        simp_rw [Real.eNorm_eq_ofReal_abs]
        have hterm : ∀ b : ℕ, |Fb b x| ≤
            ((a : ℝ) + 1) * (2 + σ) ^ (L - 2 * K') * (|w b| * ((b : ℝ) + 1)) := fun b ↦ by
          dsimp [Fb]; simp only [abs_mul, abs_pow]
          have hxσ : |x + σ| ≤ 2 + σ := by
            rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hσ]
          calc |U x a| * (|U x b| * |w b|) * |x + σ| ^ (L - 2 * K')
              ≤ ((a : ℝ) + 1) * (((b : ℝ) + 1) * |w b|) * (2 + σ) ^ (L - 2 * K') := by
                gcongr
                · exact abs_chebyshev_S_eval_le hx a
                · exact abs_chebyshev_S_eval_le hx b
            _ = ((a : ℝ) + 1) * (2 + σ) ^ (L - 2 * K') * (|w b| * ((b : ℝ) + 1)) := by ring
        have habs_s : Summable (fun b : ℕ ↦ |Fb b x|) :=
          Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm (hw_sum.mul_left _)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) habs_s]
        refine ENNReal.ofReal_le_ofReal
          ((habs_s.tsum_le_tsum hterm (hw_sum.mul_left _)).trans_eq ?_)
        rw [tsum_mul_left]
      exact (lintegral_mono_ae hae_bd).trans_lt (by simp)
    have hae_eq_b : ∀ᵐ x ∂μ, U x a * G x * (x + σ) ^ (L - 2 * K') = ∑' b : ℕ, Fb b x := by
      filter_upwards [hae_Icc] with x hx
      have hadj := tridiagOp_listFoldl_adjoint_tsum σ (List.ofFn s) hs_ne (U x) v₀
        ⟨1, zero_le_one, fun k ↦ by rw [one_mul]; exact abs_chebyshev_S_eval_le hx k⟩ hv_sum
      have hG_swap : G x = ∑' b : ℕ, ((List.ofFn s).foldr (fun r w ↦ tridiagOp σ r w) (U x)) b *
          v₀ b := by
        dsimp [G, v₀]; exact tsum_congr fun b ↦ by ring
      dsimp [Fb, w]
      rw [hG_swap, ← hadj, ← tsum_mul_left, ← tsum_mul_right]
    rw [integral_congr_ae hae_eq_b, integral_tsum (fun b ↦ (hFb_int b).1) hFb_lt.ne]
    refine tsum_congr fun b ↦ ?_
    have hpull : ∫ x, Fb b x ∂μ =
        (∫ x, U x a * U x b * (x + σ) ^ (L - 2 * K') ∂μ) * w b := by
      rw [← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp [Fb]; ring
    rw [hpull, integral_chebyshev_S_mul_add_pow_semicircleReal]
  have hinner_fn :
      (fun a ↦ ∑' b : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K' - K') a b * w b) =
      (fun a ↦ ∫ x, U x a * G x * (x + σ) ^ (L - 2 * K') ∂μ) := funext hinner
  have houter : ∀ m : ℕ,
      ((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w)
        (fun a ↦ ∫ x, U x a * G x * (x + σ) ^ (L - 2 * K') ∂μ)) m =
      ∫ x, ((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w) (U x)) m *
        G x * (x + σ) ^ (L - 2 * K') ∂μ :=
    listFoldr_tridiagOp_integral_semicircleReal σ (L - 2 * K') hG_cont (List.ofFn t)
  change (∑' m : ℕ, (z₀ ^ m * α m) * ((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w)
      (fun a ↦ ∑' b : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K' - K') a b * w b)) m) =
    ∫ x, H x * G x * (x + σ) ^ (L - 2 * K') ∂μ
  rw [hinner_fn, tsum_congr fun m ↦ by rw [houter m]]
  obtain ⟨CG, hCG⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_cont
  let Ct : ℝ := ((List.ofFn t).map (fun r ↦ |r⁻¹| + |σ| + 2 * |r|)).prod
  have hCt : 0 ≤ Ct :=
    List.prod_nonneg fun x hx ↦ by rcases List.mem_map.mp hx with ⟨r, _, rfl⟩; positivity
  let Fm : ℕ → ℝ → ℝ := fun m x ↦ (z₀ ^ m * α m) *
    (((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w) (U x)) m * G x * (x + σ) ^ (L - 2 * K'))
  have hFm_int : ∀ m : ℕ, Integrable (Fm m) μ := fun m ↦
    integrable_semicircleReal_of_continuousOn
      (continuousOn_const.mul
        (((continuous_listFoldr_tridiagOp_chebyshev σ (List.ofFn t) m).continuousOn.mul hG_cont).mul
          (((continuous_id.add continuous_const).pow _).continuousOn)))
  let Mm : ℝ := (Ct * max CG 0 * (2 + σ) ^ (L - 2 * K')) * (∑' m : ℕ, α m * ((m : ℝ) + 1))
  have hFm_lt : ∑' m : ℕ, ∫⁻ x, ‖Fm m x‖ₑ ∂μ < ∞ := by
    rw [← lintegral_tsum (fun m ↦ (hFm_int m).1.eNorm)]
    have hae_bd : ∀ᵐ x ∂μ, ∑' m : ℕ, ‖Fm m x‖ₑ ≤ ENNReal.ofReal Mm := by
      filter_upwards [hae_Icc] with x hx
      simp_rw [Real.eNorm_eq_ofReal_abs]
      have hterm : ∀ m : ℕ, |Fm m x| ≤
          (Ct * max CG 0 * (2 + σ) ^ (L - 2 * K')) * (α m * ((m : ℝ) + 1)) := fun m ↦ by
        dsimp [Fm]
        simp only [abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hz₀.le m) (hα m)), abs_pow]
        have hxσ : |x + σ| ≤ 2 + σ := by
          rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hσ]
        have hfold := abs_listFoldr_tridiagOp_le (σ := σ) (ρ := 1) zero_le_one le_rfl
          (fun k ↦ by simpa only [one_pow, one_mul, mul_one] using abs_chebyshev_S_eval_le hx k)
          (List.ofFn t) m
        simp only [one_pow, mul_one] at hfold
        have hGx : |G x| ≤ max CG 0 := (Real.norm_eq_abs _ ▸ hCG x hx).trans (le_max_left _ _)
        have h1 : z₀ ^ m * α m ≤ 1 * α m :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hz₀.le hz₁) (hα m)
        have h2 : |((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w) (U x)) m| * |G x| ≤
            (Ct * ((m : ℝ) + 1)) * max CG 0 :=
          mul_le_mul hfold hGx (abs_nonneg _) (mul_nonneg hCt (by positivity))
        have h3 : |((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w) (U x)) m| * |G x| *
            |x + σ| ^ (L - 2 * K') ≤
            ((Ct * ((m : ℝ) + 1)) * max CG 0) * (2 + σ) ^ (L - 2 * K') :=
          mul_le_mul h2 (pow_le_pow_left₀ (abs_nonneg _) hxσ _) (by positivity)
            (mul_nonneg (mul_nonneg hCt (by positivity)) (le_max_right _ _))
        exact (mul_le_mul h1 h3 (by positivity) (mul_nonneg zero_le_one (hα m))).trans_eq
          (by ring)
      have habs_s : Summable (fun m : ℕ ↦ |Fm m x|) :=
        Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm
          ((summable_mul_add_one' hα hsα).mul_left _)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) habs_s]
      refine ENNReal.ofReal_le_ofReal
        ((habs_s.tsum_le_tsum hterm ((summable_mul_add_one' hα hsα).mul_left _)).trans_eq ?_)
      rw [tsum_mul_left]
    exact (lintegral_mono_ae hae_bd).trans_lt (by simp)
  have hae_eq_m : ∀ᵐ x ∂μ, H x * G x * (x + σ) ^ (L - 2 * K') = ∑' m : ℕ, Fm m x := by
    filter_upwards [hae_Icc] with _ _
    dsimp [H, Fm]
    rw [← tsum_mul_right, ← tsum_mul_right]
    exact tsum_congr fun m ↦ by ring
  rw [integral_congr_ae hae_eq_m, integral_tsum (fun m ↦ (hFm_int m).1) hFm_lt.ne]
  exact tsum_congr fun m ↦ (integral_const_mul _ _).symm

/-! ### Theorem 1.1 (`\label{Thm-uni}`): Boundary universality -/

private lemma tendsto_prefix_pgf_motzkinBoundary
    {σ : ℝ} (hσ : 0 < σ) {α β : ℕ → ℝ}
    (hα : ∀ n, 0 ≤ α n) (hβ : ∀ n, 0 ≤ β n)
    (hm₀ : ∃ m₀, 0 < α m₀) (hn₀ : ∃ n₀, 0 < β n₀)
    (hsα : Summable (fun n : ℕ ↦ (n : ℝ) * α n))
    (hsβ : Summable (fun n : ℕ ↦ (n : ℝ) * β n))
    (L₀ : ℕ)
    (hL₀ : ∀ L ≥ L₀,
      IsProbabilityMeasure (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L))
    (K' : ℕ) (v w : Fin (K' + 1) → ℝ)
    (hv : ∀ j, v j ∈ Set.Ioo 0 1) (hw : ∀ j, w j ∈ Set.Ioo 0 1) :
    Tendsto (fun L : {L : ℕ // L₀ ≤ L} ↦
        ∫ γ, (∏ j : Fin (K' + 1), v j ^ (motzkinForwardPath L.1 γ j.1)) *
            (∏ j : Fin (K' + 1), w j ^ (motzkinReversedPath L.1 γ j.1))
          ∂(motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L.1))
      atTop
      (𝓝 (∫ p : (ℕ → ℕ) × (ℕ → ℕ),
        (∏ j : Fin (K' + 1), v j ^ (p.1 j.1)) * (∏ j : Fin (K' + 1), w j ^ (p.2 j.1))
          ∂((motzkinBesselChainLaw σ α).prod (motzkinBesselChainLaw σ β)))) := by
  let _ : ∀ L : {L : ℕ // L₀ ≤ L},
      IsProbabilityMeasure (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L.1) :=
    fun L ↦ hL₀ L.1 L.2
  rcases hm₀, hn₀ with ⟨⟨m₀, hα0⟩, ⟨n₀, hβ0⟩⟩
  let z₀ : ℝ := ∏ j : Fin (K' + 1), v j
  let z₁ : ℝ := ∏ j : Fin (K' + 1), w j
  let t : Fin K' → ℝ := fun r ↦ ∏ j ∈ Finset.univ.filter (fun j : Fin (K' + 1) ↦ r.1 < j.1), v j
  let s : Fin K' → ℝ := fun r ↦ ∏ j ∈ Finset.univ.filter (fun j : Fin (K' + 1) ↦ r.1 < j.1), w j
  obtain ⟨⟨hz₀_pos, hz₀_le⟩, ht_mem⟩ := prod_telescoping_mem_Ioc hv
  obtain ⟨⟨hz₁_pos, hz₁_le⟩, hs_mem⟩ := prod_telescoping_mem_Ioc hw
  have hsα₀ := summable_of_nat_mul hα hsα
  have hsβ₀ := summable_of_nat_mul hβ hsβ
  let μ := TauCeti.Probability.semicircleReal 0 1
  let F_den : ℝ → ℝ := fun x ↦
    chebyshevGeneratingPhi α 1 x * chebyshevGeneratingPhi β 1 x * (x + σ) ^ (2 * K')
  have hphi_cont : ∀ (γw : ℕ → ℝ), (∀ n, 0 ≤ γw n) →
      Summable (fun n : ℕ ↦ (n : ℝ) * γw n) →
      ContinuousOn (fun x : ℝ ↦ chebyshevGeneratingPhi γw 1 x) (Set.Icc (-2) 2) := by
    intro γw hγw hsγw
    refine continuousOn_tsum (u := fun n : ℕ ↦ γw n * ((n : ℝ) + 1))
      (fun n ↦ (continuousOn_const.mul (Polynomial.continuous _).continuousOn))
      (summable_mul_add_one' hγw hsγw) fun n x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hγw n), one_pow, abs_one, mul_one]
    exact mul_le_mul_of_nonneg_left (abs_chebyshev_S_eval_le hx n) (hγw n)
  have hF_den_cont : ContinuousOn F_den (Set.Icc (-2) 2) :=
    ((hphi_cont α hα hsα).mul (hphi_cont β hβ hsβ)).mul
      (((continuous_id.add continuous_const).pow (2 * K')).continuousOn)
  have hphi2 : ∀ γw : ℕ → ℝ,
      chebyshevGeneratingPhi γw 1 2 = motzkinInitAlphaRhoNormConst γw 1 := fun γw ↦ by
    rw [chebyshevGeneratingPhi_def, motzkinInitAlphaRhoNormConst_one]
    exact tsum_congr fun n ↦ by norm_num
  have hCα_pos : 0 < motzkinInitAlphaRhoNormConst α 1 :=
    motzkinInitAlphaRhoNormConst_pos hα ⟨m₀, hα0⟩ one_pos
      (summable_motzkinInitAlphaRhoNormConst hα le_rfl (by simpa using hsα))
  have hCβ_pos : 0 < motzkinInitAlphaRhoNormConst β 1 :=
    motzkinInitAlphaRhoNormConst_pos hβ ⟨n₀, hβ0⟩ one_pos
      (summable_motzkinInitAlphaRhoNormConst hβ le_rfl (by simpa using hsβ))
  have hF_den_2 : F_den 2 =
      (motzkinInitAlphaRhoNormConst α 1 * (2 + σ) ^ K') *
      (motzkinInitAlphaRhoNormConst β 1 * (2 + σ) ^ K') := by
    dsimp [F_den]; rw [hphi2, hphi2, show 2 * K' = K' + K' by omega, pow_add]; ring
  have hF_den_2_ne : F_den 2 ≠ 0 := by rw [hF_den_2]; positivity
  let L₁ : ℕ := max L₀ (max (2 * K') (Int.natAbs ((m₀ : ℤ) - n₀)))
  let F_num : ℝ → ℝ := fun x ↦
    (∑' m : ℕ, (z₀ ^ m * α m) * ((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w)
      (fun k ↦ (Polynomial.Chebyshev.S ℝ (k : ℤ)).eval x)) m) *
    (∑' n : ℕ, (z₁ ^ n * β n) * ((List.ofFn s).foldr (fun r w ↦ tridiagOp σ r w)
      (fun k ↦ (Polynomial.Chebyshev.S ℝ (k : ℤ)).eval x)) n)
  have hF_num_cont : ContinuousOn F_num (Set.Icc (-2) 2) :=
    (continuousOn_tsum_listFoldr_chebyshev hα hsα hz₀_pos.le hz₀_le (List.ofFn t)).mul
      (continuousOn_tsum_listFoldr_chebyshev hβ hsβ hz₁_pos.le hz₁_le (List.ofFn s))
  have hsub_tend : Tendsto (fun L : {L : ℕ // L₀ ≤ L} ↦ L.1 - 2 * K') atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    rw [Filter.eventually_atTop]
    refine ⟨⟨max L₀ (b + 2 * K'), le_max_left _ _⟩, fun L hL ↦ ?_⟩
    have hL' : max L₀ (b + 2 * K') ≤ L.1 := hL
    omega
  have hlim_num := (tendsto_integral_div_integral_semicircleReal hσ hF_num_cont).comp hsub_tend
  have hlim_den := (tendsto_integral_div_integral_semicircleReal hσ hF_den_cont).comp hsub_tend
  have hlim_div := hlim_num.div hlim_den hF_den_2_ne
  have hev_eq : ∀ᶠ L : {L : ℕ // L₀ ≤ L} in atTop,
      (∫ γ, (∏ j : Fin (K' + 1), v j ^ (motzkinForwardPath L.1 γ j.1)) *
          (∏ j : Fin (K' + 1), w j ^ (motzkinReversedPath L.1 γ j.1))
        ∂(motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L.1)) =
      ((∫ x, F_num x * (x + σ) ^ (L.1 - 2 * K') ∂μ) /
        (∫ x, (x + σ) ^ (L.1 - 2 * K') ∂μ)) /
      ((∫ x, F_den x * (x + σ) ^ (L.1 - 2 * K') ∂μ) /
        (∫ x, (x + σ) ^ (L.1 - 2 * K') ∂μ)) := by
    rw [Filter.eventually_atTop]
    refine ⟨⟨L₁, le_max_left _ _⟩, fun L hL ↦ ?_⟩
    have hL1 : L₁ ≤ L.1 := hL
    have h2K : 2 * K' ≤ L.1 := (le_max_left _ _).trans ((le_max_right _ _).trans hL1)
    have hmn : Int.natAbs ((m₀ : ℤ) - n₀) ≤ L.1 :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hL1)
    have hobs : ∀ γ : MotzkinPathSpace L.1,
        (∏ j : Fin (K' + 1), v j ^ (motzkinForwardPath L.1 γ j.1)) *
          (∏ j : Fin (K' + 1), w j ^ (motzkinReversedPath L.1 γ j.1)) =
        z₀ ^ γ.1 * (∏ r : Fin K', t r ^
            ((motzkinForwardPath L.1 γ (r.1 + 1) : ℤ) - (motzkinForwardPath L.1 γ r.1 : ℤ))) *
          (∏ r : Fin K', s r ^ motzkinReversedStep L.1 γ ⟨r.1 + 1, Nat.succ_pos r.1⟩) *
          z₁ ^ γ.2.1 := fun γ ↦ by
      rw [prod_pow_eq_telescoping K' (fun j ↦ (Set.mem_Ioo.mp (hv j)).1)
          (motzkinForwardPath L.1 γ),
        prod_pow_eq_telescoping K' (fun j ↦ (Set.mem_Ioo.mp (hw j)).1)
          (motzkinReversedPath L.1 γ),
        motzkinForwardPath_zero, motzkinReversedPath_zero]
      have hrev : ∀ r : Fin K',
          ((motzkinReversedPath L.1 γ (r.1 + 1) : ℤ) - (motzkinReversedPath L.1 γ r.1 : ℤ)) =
            motzkinReversedStep L.1 γ ⟨r.1 + 1, Nat.succ_pos r.1⟩ := fun r ↦ by
        rw [motzkinReversedPath_of_le (by omega : r.1 + 1 ≤ L.1),
          motzkinReversedPath_of_le (by omega : r.1 ≤ L.1),
          motzkinReversedStep_eq_of_le (k := ⟨r.1 + 1, Nat.succ_pos r.1⟩)
            (by omega : r.1 + 1 ≤ L.1) γ, PNat.mk_coe,
          show L.1 + 1 - (r.1 + 1) = L.1 - r.1 by omega]
      simp_rw [hrev]
      dsimp only [z₀, z₁, t, s]
      ring
    simp_rw [hobs]
    have hs_pair := summable_motzkinNormConst_of_const hσ.le hα hβ hsα₀ hsβ₀ L.1
    have hc_pos : 0 < motzkinConstNormConst α β σ L.1 :=
      motzkinConstNormConst_pos_of_pos hσ hα hβ hs_pair hα0 hβ0 hmn
    have hv_bd : ∀ n, |z₁ ^ n * β n| ≤ (∑' k : ℕ, β k) * (1 : ℝ) ^ n := fun n ↦ by
      rw [one_pow, mul_one, abs_of_nonneg (mul_nonneg (pow_nonneg hz₁_pos.le n) (hβ n))]
      exact (mul_le_of_le_one_left (hβ n) (pow_le_one₀ hz₁_pos.le hz₁_le)).trans
        (Summable.le_tsum hsβ₀ n fun k _ ↦ hβ k)
    have hu_sum : Summable (fun m ↦ |z₀ ^ m * α m| * (1 : ℝ) ^ m) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ by
        rw [one_pow, mul_one, abs_of_nonneg (mul_nonneg (pow_nonneg hz₀_pos.le m) (hα m))]
        exact mul_le_of_le_one_left (hα m) (pow_le_one₀ hz₀_pos.le hz₀_le)) hsα₀
    rw [integral_motzkinPathMeasure_split_eq (by omega : K' + K' ≤ L.1) hσ.le one_pos hα hβ
      hc_pos hs_pair z₀ z₁ t s hv_bd hu_sum]
    have hnum_eq := split_numerator_eq_integral_semicircleReal hσ.le hα hβ hsα hsβ
      hz₀_pos hz₀_le hz₁_pos hz₁_le t s (fun r ↦ (hs_mem r).1) h2K
    have hden_eq : motzkinConstNormConst α β σ L.1 =
        ∫ x, F_den x * (x + σ) ^ (L.1 - 2 * K') ∂μ := by
      rw [motzkinConstNormConst_eq_motzkinGeneratingM hσ.le hα hβ hsα hsβ L.1,
        motzkinGeneratingM_eq_integral_semicircleReal]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp [F_den]
      rw [mul_assoc (chebyshevGeneratingPhi α 1 x * chebyshevGeneratingPhi β 1 x), ← pow_add,
        Nat.add_sub_of_le h2K]
    have hden_pos : 0 < ∫ x, (x + σ) ^ (L.1 - 2 * K') ∂μ :=
      integral_add_pow_semicircleReal_pos hσ (L.1 - 2 * K')
    rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hden_pos.ne']
  have hlim_val : F_num 2 / F_den 2 =
      ∫ p : (ℕ → ℕ) × (ℕ → ℕ),
        (∏ j : Fin (K' + 1), v j ^ (p.1 j.1)) * (∏ j : Fin (K' + 1), w j ^ (p.2 j.1))
          ∂((motzkinBesselChainLaw σ α).prod (motzkinBesselChainLaw σ β)) := by
    have hF2 : F_num 2 =
        (∑' m : ℕ, (z₀ ^ m * α m) *
          ((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w) (fun a ↦ (a : ℝ) + 1)) m) *
        (∑' n : ℕ, (z₁ ^ n * β n) *
          ((List.ofFn s).foldr (fun r w ↦ tridiagOp σ r w) (fun b ↦ (b : ℝ) + 1)) n) := by
      dsimp [F_num]
      have hU2 : (fun k : ℕ ↦ (Polynomial.Chebyshev.S ℝ (k : ℤ)).eval (2 : ℝ)) =
          fun k : ℕ ↦ (k : ℝ) + 1 := funext fun k ↦ by norm_num
      rw [hU2]
    rw [hF2, hF_den_2, div_eq_inv_mul, mul_inv,
      show (((motzkinInitAlphaRhoNormConst α 1 * (2 + σ) ^ K')⁻¹ *
          (motzkinInitAlphaRhoNormConst β 1 * (2 + σ) ^ K')⁻¹) *
        ((∑' m : ℕ, (z₀ ^ m * α m) *
            ((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w) (fun a ↦ (a : ℝ) + 1)) m) *
          (∑' n : ℕ, (z₁ ^ n * β n) *
            ((List.ofFn s).foldr (fun r w ↦ tridiagOp σ r w) (fun b ↦ (b : ℝ) + 1)) n))) =
        ((motzkinInitAlphaRhoNormConst α 1 * (2 + σ) ^ K')⁻¹ *
          (∑' m : ℕ, (z₀ ^ m * α m) *
            ((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w) (fun a ↦ (a : ℝ) + 1)) m)) *
        ((motzkinInitAlphaRhoNormConst β 1 * (2 + σ) ^ K')⁻¹ *
          (∑' n : ℕ, (z₁ ^ n * β n) *
            ((List.ofFn s).foldr (fun r w ↦ tridiagOp σ r w) (fun b ↦ (b : ℝ) + 1)) n)) by ring,
      tsum_alpha_zpow_listFoldr_tridiagOp_one_eq_integral_besselChainLaw
        hα ⟨m₀, hα0⟩ hsα hσ.le hz₀_pos hz₀_le t (fun r ↦ (ht_mem r).1),
      tsum_alpha_zpow_listFoldr_tridiagOp_one_eq_integral_besselChainLaw
        hβ ⟨n₀, hβ0⟩ hsβ hσ.le hz₁_pos hz₁_le s (fun r ↦ (hs_mem r).1)]
    let f₁ : (ℕ → ℕ) → ℝ := fun x ↦ ∏ j : Fin (K' + 1), v j ^ (x j.1)
    let f₂ : (ℕ → ℕ) → ℝ := fun y ↦ ∏ j : Fin (K' + 1), w j ^ (y j.1)
    have hf₁_eq : ∀ x : ℕ → ℕ,
        z₀ ^ (x 0) * (∏ r : Fin K', t r ^ ((x (r.1 + 1) : ℤ) - (x r.1 : ℤ))) = f₁ x :=
      fun x ↦ (prod_pow_eq_telescoping K' (fun j ↦ (Set.mem_Ioo.mp (hv j)).1) x).symm
    have hf₂_eq : ∀ y : ℕ → ℕ,
        z₁ ^ (y 0) * (∏ r : Fin K', s r ^ ((y (r.1 + 1) : ℤ) - (y r.1 : ℤ))) = f₂ y :=
      fun y ↦ (prod_pow_eq_telescoping K' (fun j ↦ (Set.mem_Ioo.mp (hw j)).1) y).symm
    have hI₁ : (∫ x, z₀ ^ (x 0) * (∏ r : Fin K', t r ^ ((x (r.1 + 1) : ℤ) - (x r.1 : ℤ)))
        ∂(motzkinBesselChainLaw σ α)) = ∫ x, f₁ x ∂(motzkinBesselChainLaw σ α) :=
      integral_congr_ae (ae_of_all _ hf₁_eq)
    have hI₂ : (∫ y, z₁ ^ (y 0) * (∏ r : Fin K', s r ^ ((y (r.1 + 1) : ℤ) - (y r.1 : ℤ)))
        ∂(motzkinBesselChainLaw σ β)) = ∫ y, f₂ y ∂(motzkinBesselChainLaw σ β) :=
      integral_congr_ae (ae_of_all _ hf₂_eq)
    rw [hI₁, hI₂]
    have hf₁_int : Integrable f₁ (motzkinBesselChainLaw σ α) :=
      Integrable.of_bound
        (by dsimp [f₁]; fun_prop : Continuous f₁).aemeasurable.aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by
          dsimp [f₁]; rw [Finset.abs_prod]
          exact finset_prod_le_one Finset.univ _ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
            rw [abs_pow, abs_of_pos (Set.mem_Ioo.mp (hv j)).1]
            exact pow_le_one₀ (Set.mem_Ioo.mp (hv j)).1.le (Set.mem_Ioo.mp (hv j)).2.le)
    have hf₂_int : Integrable f₂ (motzkinBesselChainLaw σ β) :=
      Integrable.of_bound
        (by dsimp [f₂]; fun_prop : Continuous f₂).aemeasurable.aestronglyMeasurable 1
        (ae_of_all _ fun y ↦ by
          dsimp [f₂]; rw [Finset.abs_prod]
          exact finset_prod_le_one Finset.univ _ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
            rw [abs_pow, abs_of_pos (Set.mem_Ioo.mp (hw j)).1]
            exact pow_le_one₀ (Set.mem_Ioo.mp (hw j)).1.le (Set.mem_Ioo.mp (hw j)).2.le)
    exact (integral_prod_mul (μ := motzkinBesselChainLaw σ α)
      (ν := motzkinBesselChainLaw σ β) f₁ f₂).symm
  rw [hlim_val] at hlim_div
  exact hlim_div.congr' (hev_eq.mono fun _ h ↦ h.symm)

private lemma tendstoInDistribution_prefix_motzkinBoundary
    {σ : ℝ} (hσ : 0 < σ) {α β : ℕ → ℝ}
    (hα : ∀ n, 0 ≤ α n) (hβ : ∀ n, 0 ≤ β n)
    (hm₀ : ∃ m₀, 0 < α m₀) (hn₀ : ∃ n₀, 0 < β n₀)
    (hsα : Summable (fun n : ℕ ↦ (n : ℝ) * α n))
    (hsβ : Summable (fun n : ℕ ↦ (n : ℝ) * β n))
    (L₀ : ℕ)
    (hL₀ : ∀ L ≥ L₀,
      IsProbabilityMeasure (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L))
    [∀ L : {L : ℕ // L₀ ≤ L},
      IsProbabilityMeasure (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L.1)]
    (K : ℕ) :
    TendstoInDistribution
      (fun (L : {L : ℕ // L₀ ≤ L}) ↦
        Prod.map (TauCeti.Probability.prefixProj ℕ K) (TauCeti.Probability.prefixProj ℕ K) ∘
          fun γ : MotzkinPathSpace L.1 ↦
            (motzkinForwardPath L.1 γ, motzkinReversedPath L.1 γ))
      atTop
      (Prod.map (TauCeti.Probability.prefixProj ℕ K) (TauCeti.Probability.prefixProj ℕ K) ∘ id)
      (fun L : {L : ℕ // L₀ ≤ L} ↦
        motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L.1)
      ((motzkinBesselChainLaw σ α).prod (motzkinBesselChainLaw σ β)) := by
  cases K with
  | zero =>
    dsimp only [Function.comp_def, id_eq]
    rw [tendstoInDistribution_iff_forall_tendsto_probReal_singleton_of_countable
      (fun _ ↦ (measurable_of_countable _).aemeasurable)
      ((TauCeti.Probability.measurable_prefixProj 0).prodMap
        (TauCeti.Probability.measurable_prefixProj 0)).aemeasurable]
    intro x
    have huniv_l : ∀ L : {L : ℕ // L₀ ≤ L},
        (fun γ : MotzkinPathSpace L.1 ↦
          Prod.map (TauCeti.Probability.prefixProj ℕ 0) (TauCeti.Probability.prefixProj ℕ 0)
            (motzkinForwardPath L.1 γ, motzkinReversedPath L.1 γ)) ⁻¹' {x} = Set.univ :=
      fun _ ↦ Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _
    have huniv_r :
        (fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦
          Prod.map (TauCeti.Probability.prefixProj ℕ 0) (TauCeti.Probability.prefixProj ℕ 0) p) ⁻¹'
            {x} = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _
    simp_rw [huniv_l, huniv_r, probReal_univ]
    exact tendsto_const_nhds
  | succ K' =>
    refine tendstoInDistribution_prod_pi_nat_of_tendsto_pgf_Ioo
      (fun _ ↦ (measurable_of_countable _).aemeasurable)
      (fun _ ↦ (measurable_of_countable _).aemeasurable)
      ((TauCeti.Probability.measurable_prefixProj (K' + 1)).comp measurable_fst).aemeasurable
      ((TauCeti.Probability.measurable_prefixProj (K' + 1)).comp measurable_snd).aemeasurable
      ⟨1, zero_lt_one, 1, zero_lt_one, fun v w hv hw ↦ ?_⟩
    simpa only [TauCeti.Probability.prefixProj_apply] using
      tendsto_prefix_pgf_motzkinBoundary hσ hα hβ hm₀ hn₀ hsα hsβ L₀ hL₀ K' v w hv hw

/-- **Theorem 1.1** (`\label{Thm-uni}`): for `σ > 0` and finite-first-moment boundary weights
`α, β`, the boundary processes `(γ^{(L)}, γ_{L-·}^{(L)})` converge in distribution as `L → ∞`
(along lengths `L ≥ L₀` for which `Pr_L` is a probability measure) to two independent discrete
3-dimensional Bessel Markov chains with size-biased initial laws. -/
theorem tendstoInDistribution_motzkinBoundary_of_finiteFirstMoment_subtype
    {σ : ℝ} (hσ : 0 < σ) {α β : ℕ → ℝ}
    (hα : ∀ n, 0 ≤ α n) (hβ : ∀ n, 0 ≤ β n)
    (hm₀ : ∃ m₀, 0 < α m₀) (hn₀ : ∃ n₀, 0 < β n₀)
    (hsα : Summable (fun n : ℕ ↦ (n : ℝ) * α n))
    (hsβ : Summable (fun n : ℕ ↦ (n : ℝ) * β n))
    (L₀ : ℕ)
    (hL₀ : ∀ L ≥ L₀,
      IsProbabilityMeasure (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L)) :
    let _ : ∀ L : {L : ℕ // L₀ ≤ L},
        IsProbabilityMeasure (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L.1) :=
      fun L ↦ hL₀ L.1 L.2
    TendstoInDistribution
      (fun (L : {L : ℕ // L₀ ≤ L}) (γ : MotzkinPathSpace L.1) ↦
        (motzkinForwardPath L.1 γ, motzkinReversedPath L.1 γ))
      atTop
      id
      (fun L : {L : ℕ // L₀ ≤ L} ↦
        motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L.1)
      ((motzkinBesselChainLaw σ α).prod (motzkinBesselChainLaw σ β)) := by
  let instProb : ∀ L : {L : ℕ // L₀ ≤ L},
      IsProbabilityMeasure (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L.1) :=
    fun L ↦ hL₀ L.1 L.2
  rw [tendstoInDistribution_prod_pi_nat_iff_prefix
    (fun _ ↦ (measurable_of_countable _).aemeasurable) aemeasurable_id]
  exact tendstoInDistribution_prefix_motzkinBoundary hσ hα hβ hm₀ hn₀ hsα hsβ L₀ hL₀

/-- **Theorem 1.1** (`\label{Thm-uni}`, existential length threshold): under `σ > 0` and finite
first moments of `α, β`, there exists `L₀ : ℕ` beyond which `Pr_L` is a probability measure and
`(γ^{(L)}, γ_{L-·}^{(L)})` converges in distribution as `L → ∞` to two independent discrete
3-dimensional Bessel Markov chains. -/
theorem tendstoInDistribution_motzkinBoundary_of_finiteFirstMoment
    {σ : ℝ} (hσ : 0 < σ) {α β : ℕ → ℝ}
    (hα : ∀ n, 0 ≤ α n) (hβ : ∀ n, 0 ≤ β n)
    (hm₀ : ∃ m₀, 0 < α m₀) (hn₀ : ∃ n₀, 0 < β n₀)
    (hsα : Summable (fun n : ℕ ↦ (n : ℝ) * α n))
    (hsβ : Summable (fun n : ℕ ↦ (n : ℝ) * β n)) :
    ∃ (L₀ : ℕ),
      (∀ L ≥ L₀,
        IsProbabilityMeasure (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L)) ∧
      ∀ (_hprob : ∀ L : {L : ℕ // L₀ ≤ L},
          IsProbabilityMeasure (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L.1)),
        TendstoInDistribution
          (fun (L : {L : ℕ // L₀ ≤ L}) (γ : MotzkinPathSpace L.1) ↦
            (motzkinForwardPath L.1 γ, motzkinReversedPath L.1 γ))
          atTop
          id
          (fun L : {L : ℕ // L₀ ≤ L} ↦
            motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L.1)
          ((motzkinBesselChainLaw σ α).prod (motzkinBesselChainLaw σ β)) := by
  rcases hm₀, hn₀ with ⟨⟨m₀, hα0⟩, ⟨n₀, hβ0⟩⟩
  refine ⟨Int.natAbs ((m₀ : ℤ) - n₀),
    fun _ hL ↦ isProbabilityMeasure_motzkinConstPathMeasure hσ hα hβ hsα hsβ hα0 hβ0 hL,
    fun _ ↦ tendstoInDistribution_motzkinBoundary_of_finiteFirstMoment_subtype
      hσ hα hβ ⟨m₀, hα0⟩ ⟨n₀, hβ0⟩ hsα hsβ _
      fun _ hL ↦ isProbabilityMeasure_motzkinConstPathMeasure hσ hα hβ hsα hsβ hα0 hβ0 hL⟩

/-- Shifted reversed boundary process corollary (`\label{Thm-uni}`): `(γ^{(L)}, \tilde{γ}^{(L)})`
converges in distribution as `L → ∞` to `(X, X' - X'_0)` under `(Bessel(σ, α) × Bessel(σ, β))`. -/
theorem tendstoInDistribution_motzkinBoundary_shifted_of_finiteFirstMoment_subtype
    {σ : ℝ} (hσ : 0 < σ) {α β : ℕ → ℝ}
    (hα : ∀ n, 0 ≤ α n) (hβ : ∀ n, 0 ≤ β n)
    (hm₀ : ∃ m₀, 0 < α m₀) (hn₀ : ∃ n₀, 0 < β n₀)
    (hsα : Summable (fun n : ℕ ↦ (n : ℝ) * α n))
    (hsβ : Summable (fun n : ℕ ↦ (n : ℝ) * β n))
    (L₀ : ℕ)
    (hL₀ : ∀ L ≥ L₀,
      IsProbabilityMeasure (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L)) :
    let _ : ∀ L : {L : ℕ // L₀ ≤ L},
        IsProbabilityMeasure (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L.1) :=
      fun L ↦ hL₀ L.1 L.2
    TendstoInDistribution
      (fun (L : {L : ℕ // L₀ ≤ L}) (γ : MotzkinPathSpace L.1) ↦
        (motzkinForwardPath L.1 γ, motzkinShiftedReversedPath L.1 γ))
      atTop
      (fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ (p.1, fun k ↦ (p.2 k : ℤ) - (p.2 0 : ℤ)))
      (fun L : {L : ℕ // L₀ ≤ L} ↦
        motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L.1)
      ((motzkinBesselChainLaw σ α).prod (motzkinBesselChainLaw σ β)) := by
  let instProb : ∀ L : {L : ℕ // L₀ ≤ L},
      IsProbabilityMeasure (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L.1) :=
    fun L ↦ hL₀ L.1 L.2
  let shiftMap : (ℕ → ℕ) × (ℕ → ℕ) → (ℕ → ℕ) × (ℕ → ℤ) :=
    fun p ↦ (p.1, fun k ↦ (p.2 k : ℤ) - (p.2 0 : ℤ))
  have hshift_meas : Measurable shiftMap :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun k ↦
      ((measurable_of_countable (f := Nat.cast)).comp
          ((measurable_pi_apply k).comp measurable_snd)).sub
        ((measurable_of_countable (f := Nat.cast)).comp
          ((measurable_pi_apply 0).comp measurable_snd)))
  rw [tendstoInDistribution_prod_pi_nat_iff_prefix
    (fun _ ↦ (measurable_of_countable _).aemeasurable) hshift_meas.aemeasurable]
  intro K
  let projShift : (ℕ → ℕ) × (ℕ → ℕ) → (Fin K → ℕ) × (Fin K → ℤ) :=
    Prod.map (TauCeti.Probability.prefixProj ℕ K) (TauCeti.Probability.prefixProj ℤ K) ∘ shiftMap
  have hproj_cont : Continuous projShift :=
    ((MeasureTheory.continuous_prefixProj ℕ K).comp continuous_fst).prodMk
      (continuous_pi fun j : Fin K ↦
        ((continuous_of_discreteTopology (α := ℕ) (β := ℤ)).comp
            ((continuous_apply j.1).comp continuous_snd)).sub
          ((continuous_of_discreteTopology (α := ℕ) (β := ℤ)).comp
            ((continuous_apply 0).comp continuous_snd)))
  have hcomp := (tendstoInDistribution_motzkinBoundary_of_finiteFirstMoment_subtype
    hσ hα hβ hm₀ hn₀ hsα hsβ L₀ hL₀).continuous_comp hproj_cont
  refine ⟨fun _ ↦ (measurable_of_countable _).aemeasurable,
    ((TauCeti.Probability.measurable_prefixProj K).prodMap
      (TauCeti.Probability.measurable_prefixProj K)).comp_aemeasurable hshift_meas.aemeasurable,
    hcomp.tendsto.congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop
    (⟨max L₀ K, le_max_left _ _⟩ : {L : ℕ // L₀ ≤ L})] with L hL
  have hKL : K ≤ L.1 := (le_max_right _ _).trans hL
  have hfun_eq : (projShift ∘ fun γ : MotzkinPathSpace L.1 ↦
      (motzkinForwardPath L.1 γ, motzkinReversedPath L.1 γ)) =
      (Prod.map (TauCeti.Probability.prefixProj ℕ K) (TauCeti.Probability.prefixProj ℤ K) ∘
        fun γ : MotzkinPathSpace L.1 ↦
          (motzkinForwardPath L.1 γ, motzkinShiftedReversedPath L.1 γ)) := by
    ext γ j
    · rfl
    · simp only [projShift, Function.comp_apply, Prod.map_apply,
        TauCeti.Probability.prefixProj_apply, shiftMap]
      rw [motzkinShiftedReversedPath_of_le (by omega : j.1 ≤ L.1),
        motzkinReversedPath_of_le (by omega : j.1 ≤ L.1), motzkinReversedPath_zero]
  exact Subtype.ext (by rw [hfun_eq])

/-! ### Remark 1.2: Sharpness counterexample at `σ = 0` -/

private lemma integral_even_pow_add_two_semicircle (N : ℕ) :
    (2 * ((N : ℝ) + 2)) * ∫ x in (-2 : ℝ)..2, x ^ (2 * N + 2) * √(4 - x ^ 2) =
      (4 * (2 * (N : ℝ) + 1)) * ∫ x in (-2 : ℝ)..2, x ^ (2 * N) * √(4 - x ^ 2) := by
  let F : ℝ → ℝ := fun x ↦ x ^ (2 * N + 1) * ((4 - x ^ 2) ^ ((3 : ℝ) / 2))
  let F' : ℝ → ℝ := fun x ↦
    ((4 * (2 * (N : ℝ) + 1)) * x ^ (2 * N) - (2 * ((N : ℝ) + 2)) * x ^ (2 * N + 2)) * √(4 - x ^ 2)
  have hcont : ContinuousOn F (Set.Icc (-2) 2) := by
    dsimp [F]; fun_prop
  have hderiv : ∀ x ∈ Set.Ioo (-2 : ℝ) 2, HasDerivAt F (F' x) x := by
    intro x hx
    have hpos : 0 < 4 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hsub : HasDerivAt (fun t : ℝ ↦ 4 - t ^ 2) (-2 * x) x :=
      ((hasDerivAt_pow 2 x).neg.const_add (4 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by dsimp; ring) |>.congr_deriv (by ring)
    have hrpow : HasDerivAt (fun t : ℝ ↦ (4 - t ^ 2) ^ ((3 : ℝ) / 2))
        (-2 * x * ((3 : ℝ) / 2) * (4 - x ^ 2) ^ (((3 : ℝ) / 2) - 1)) x :=
      hsub.rpow_const (Or.inl hpos.ne')
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (2 * N + 1))
        (((2 * N + 1 : ℕ) : ℝ) * x ^ (2 * N)) x := by
      simpa using hasDerivAt_pow (2 * N + 1) x
    have hprod := hpow.mul hrpow
    refine hprod.congr_deriv ?_
    have hexp1 : ((3 : ℝ) / 2) - 1 = (1 : ℝ) / 2 := by norm_num
    have hexp2 : (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 := by norm_num
    have hsqrt_eq : (4 - x ^ 2) ^ ((1 : ℝ) / 2) = √(4 - x ^ 2) := (Real.sqrt_eq_rpow _).symm
    have hpow32 : (4 - x ^ 2) ^ ((3 : ℝ) / 2) = (4 - x ^ 2) * √(4 - x ^ 2) := by
      rw [hexp2, Real.rpow_add hpos, Real.rpow_one, hsqrt_eq]
    dsimp [F']
    rw [hexp1, hsqrt_eq, hpow32]
    push_cast
    ring
  have hint : IntervalIntegrable F' volume (-2) 2 :=
    (by dsimp [F']; fun_prop : Continuous F').intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-2 : ℝ) ≤ 2)
    hcont hderiv hint
  have hF2 : F 2 = 0 := by
    dsimp [F]
    have : (4 : ℝ) - (2 : ℝ) ^ 2 = 0 := by norm_num
    rw [this, Real.zero_rpow (by norm_num), mul_zero]
  have hFm2 : F (-2) = 0 := by
    dsimp [F]
    have : (4 : ℝ) - (-2 : ℝ) ^ 2 = 0 := by norm_num
    rw [this, Real.zero_rpow (by norm_num), mul_zero]
  rw [hF2, hFm2, sub_zero] at hftc
  have h1 : IntervalIntegrable (fun x : ℝ ↦ (4 * (2 * (N : ℝ) + 1)) * (x ^ (2 * N) * √(4 - x ^ 2)))
      volume (-2) 2 := (by fun_prop : Continuous _).intervalIntegrable _ _
  have h2 : IntervalIntegrable
      (fun x : ℝ ↦ (2 * ((N : ℝ) + 2)) * (x ^ (2 * N + 2) * √(4 - x ^ 2)))
      volume (-2) 2 := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hsub_int : ∫ x in (-2 : ℝ)..2, F' x =
      ((4 * (2 * (N : ℝ) + 1)) * ∫ x in (-2 : ℝ)..2, x ^ (2 * N) * √(4 - x ^ 2)) -
      ((2 * ((N : ℝ) + 2)) * ∫ x in (-2 : ℝ)..2, x ^ (2 * N + 2) * √(4 - x ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp [F']; ring
  linarith

private lemma motzkinWeightSum_zero_sigma_even :
    ∀ N : ℕ,
      0 < motzkinWeightSum (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) (2 * N) 0 0 ∧
      motzkinWeightSum (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) (2 * N) 0 1 = 0 ∧
      motzkinWeightSum (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) (2 * N) 1 0 = 0 ∧
      motzkinWeightSum (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) (2 * N) 1 1 =
        (2 * (2 * (N : ℝ) + 1) / ((N : ℝ) + 2)) *
          motzkinWeightSum (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) (2 * N) 0 0
  | 0 => by
    simp only [Nat.mul_zero, motzkinWeightSum_zero, ↓reduceIte, zero_ne_one, one_ne_zero,
      Nat.cast_zero]
    refine ⟨zero_lt_one, trivial, trivial, by norm_num⟩
  | N + 1 => by
    obtain ⟨hpos0, _, _, _⟩ := motzkinWeightSum_zero_sigma_even N
    have h00_step : motzkinWeightSum (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) (2 * (N + 1)) 0 0 =
        (2 * (2 * (N : ℝ) + 1) / ((N : ℝ) + 2)) *
          motzkinWeightSum (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) (2 * N) 0 0 := by
      rw [← intervalIntegral_chebyshev_S_mul_add_pow 0 (2 * (N + 1)) 0 0,
        ← intervalIntegral_chebyshev_S_mul_add_pow 0 (2 * N) 0 0]
      simp only [Nat.cast_zero, Polynomial.Chebyshev.S_zero, Polynomial.eval_one, one_mul, add_zero]
      have hden : (N : ℝ) + 2 ≠ 0 := by positivity
      have hibp := integral_even_pow_add_two_semicircle N
      rw [show 2 * (N + 1) = 2 * N + 2 by omega]
      calc (2 * Real.pi)⁻¹ * ∫ x in (-2 : ℝ)..2, x ^ (2 * N + 2) * √(4 - x ^ 2)
          = (2 * Real.pi)⁻¹ * (((2 * ((N : ℝ) + 2)) *
              ∫ x in (-2 : ℝ)..2, x ^ (2 * N + 2) * √(4 - x ^ 2)) / (2 * ((N : ℝ) + 2))) := by
            field_simp [hden]
        _ = (2 * Real.pi)⁻¹ * (((4 * (2 * (N : ℝ) + 1)) *
              ∫ x in (-2 : ℝ)..2, x ^ (2 * N) * √(4 - x ^ 2)) / (2 * ((N : ℝ) + 2))) := by
            rw [hibp]
        _ = (2 * (2 * (N : ℝ) + 1) / ((N : ℝ) + 2)) *
              ((2 * Real.pi)⁻¹ * ∫ x in (-2 : ℝ)..2, x ^ (2 * N) * √(4 - x ^ 2)) := by
            field_simp [hden]; ring
    have hpos1 : 0 < motzkinWeightSum (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) (2 * (N + 1)) 0 0 := by
      rw [h00_step]; exact mul_pos (by positivity) hpos0
    have hodd : ∀ k : ℕ,
        ∫ x in (-2 : ℝ)..2, x ^ (2 * k + 1) * √(4 - x ^ 2) = 0 := fun k ↦ by
      have hcomp := intervalIntegral.integral_comp_neg (a := (-2 : ℝ)) (b := 2)
        (f := fun x : ℝ ↦ x ^ (2 * k + 1) * √(4 - x ^ 2))
      have hneg_fn : (fun x : ℝ ↦ (-x) ^ (2 * k + 1) * √(4 - (-x) ^ 2)) =
          fun x : ℝ ↦ -(x ^ (2 * k + 1) * √(4 - x ^ 2)) := funext fun x ↦ by
        rw [Odd.neg_pow ⟨k, rfl⟩ x]; ring
      rw [neg_neg, hneg_fn, intervalIntegral.integral_neg] at hcomp
      linarith
    have h01 : motzkinWeightSum (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) (2 * (N + 1)) 0 1 = 0 := by
      rw [← intervalIntegral_chebyshev_S_mul_add_pow 0 (2 * (N + 1)) 0 1]
      simp only [Nat.cast_zero, Nat.cast_one, Polynomial.Chebyshev.S_zero,
        Polynomial.Chebyshev.S_one, Polynomial.eval_one, Polynomial.eval_X, one_mul, add_zero]
      have heq : (fun x : ℝ ↦ x * x ^ (2 * (N + 1)) * √(4 - x ^ 2)) =
          fun x : ℝ ↦ x ^ (2 * (N + 1) + 1) * √(4 - x ^ 2) := funext fun x ↦ by ring
      rw [heq, hodd, mul_zero]
    have h10 : motzkinWeightSum (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) (2 * (N + 1)) 1 0 = 0 := by
      rw [← intervalIntegral_chebyshev_S_mul_add_pow 0 (2 * (N + 1)) 1 0]
      simp only [Nat.cast_zero, Nat.cast_one, Polynomial.Chebyshev.S_zero,
        Polynomial.Chebyshev.S_one, Polynomial.eval_one, Polynomial.eval_X, mul_one, add_zero]
      have heq : (fun x : ℝ ↦ x * x ^ (2 * (N + 1)) * √(4 - x ^ 2)) =
          fun x : ℝ ↦ x ^ (2 * (N + 1) + 1) * √(4 - x ^ 2) := funext fun x ↦ by ring
      rw [heq, hodd, mul_zero]
    have h11 : motzkinWeightSum (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) (2 * (N + 1)) 1 1 =
        (2 * (2 * ((N + 1 : ℕ) : ℝ) + 1) / (((N + 1 : ℕ) : ℝ) + 2)) *
          motzkinWeightSum (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) (2 * (N + 1)) 0 0 := by
      rw [← intervalIntegral_chebyshev_S_mul_add_pow 0 (2 * (N + 1)) 1 1,
        ← intervalIntegral_chebyshev_S_mul_add_pow 0 (2 * (N + 1)) 0 0]
      simp only [Nat.cast_zero, Nat.cast_one, Polynomial.Chebyshev.S_zero,
        Polynomial.Chebyshev.S_one, Polynomial.eval_one, Polynomial.eval_X, one_mul, add_zero]
      have hden : ((N + 1 : ℕ) : ℝ) + 2 ≠ 0 := by positivity
      have hibp := integral_even_pow_add_two_semicircle (N + 1)
      have heq : (fun x : ℝ ↦ x * x * x ^ (2 * (N + 1)) * √(4 - x ^ 2)) =
          fun x : ℝ ↦ x ^ (2 * (N + 1) + 2) * √(4 - x ^ 2) := funext fun x ↦ by ring
      rw [heq]
      calc (2 * Real.pi)⁻¹ * ∫ x in (-2 : ℝ)..2, x ^ (2 * (N + 1) + 2) * √(4 - x ^ 2)
          = (2 * Real.pi)⁻¹ * (((2 * (((N + 1 : ℕ) : ℝ) + 2)) *
              ∫ x in (-2 : ℝ)..2, x ^ (2 * (N + 1) + 2) * √(4 - x ^ 2)) /
              (2 * (((N + 1 : ℕ) : ℝ) + 2))) := by field_simp [hden]
        _ = (2 * Real.pi)⁻¹ * (((4 * (2 * ((N + 1 : ℕ) : ℝ) + 1)) *
              ∫ x in (-2 : ℝ)..2, x ^ (2 * (N + 1)) * √(4 - x ^ 2)) /
              (2 * (((N + 1 : ℕ) : ℝ) + 2))) := by rw [hibp]
        _ = (2 * (2 * ((N + 1 : ℕ) : ℝ) + 1) / (((N + 1 : ℕ) : ℝ) + 2)) *
              ((2 * Real.pi)⁻¹ * ∫ x in (-2 : ℝ)..2, x ^ (2 * (N + 1)) * √(4 - x ^ 2)) := by
            field_simp [hden]; ring
    exact ⟨hpos1, h01, h10, h11⟩

/-- **Remark 1.2**: at `σ = 0`, if `α_n = β_n = 0` for all `n ≥ 2` and `α_0 β_0 + 4 α_1 β_1 > 0`,
then along even lengths `L = 2N` we have
`lim_{N → ∞} Pr_{2N}(γ_{2N}^{(2N)} = 1) = 4 α_1 β_1 / (α_0 β_0 + 4 α_1 β_1)`, showing that
asymptotic independence fails when `σ = 0`. -/
theorem tendsto_endpoint_prob_sigma_zero_even
    {α β : ℕ → ℝ} (hα0 : 0 ≤ α 0) (hα1 : 0 ≤ α 1) (hβ0 : 0 ≤ β 0) (hβ1 : 0 ≤ β 1)
    (hpos : 0 < α 0 * β 0 + 4 * α 1 * β 1)
    (hsupp : ∀ n ≥ 2, α n = 0 ∧ β n = 0) :
    Tendsto (fun N : ℕ ↦
        (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) α β (2 * N)).real
          {γ | motzkinForwardPath (2 * N) γ (2 * N) = 1})
      atTop
      (𝓝 (4 * α 1 * β 1 / (α 0 * β 0 + 4 * α 1 * β 1))) := by
  have hα_nn : ∀ n, 0 ≤ α n := fun n ↦ by
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · interval_cases n <;> assumption
    · rw [(hsupp n hge).1]
  have hβ_nn : ∀ n, 0 ≤ β n := fun n ↦ by
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · interval_cases n <;> assumption
    · rw [(hsupp n hge).2]
  let r : ℕ → ℝ := fun N ↦ 2 * (2 * (N : ℝ) + 1) / ((N : ℝ) + 2)
  have hr_tend : Tendsto r atTop (𝓝 4) := by
    have hnum : Tendsto (fun N : ℕ ↦ (4 + 2 / (N : ℝ))) atTop (𝓝 4) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hden : Tendsto (fun N : ℕ ↦ (1 + 2 / (N : ℝ))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa only [div_one] using (hnum.div hden one_ne_zero).congr' (by
      filter_upwards [eventually_ne_atTop 0] with N hN
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
      dsimp [r]; field_simp [hN', hN2]; ring)
  have hlim : Tendsto (fun N : ℕ ↦ r N * α 1 * β 1 / (α 0 * β 0 + r N * α 1 * β 1))
      atTop (𝓝 (4 * α 1 * β 1 / (α 0 * β 0 + 4 * α 1 * β 1))) :=
    ((hr_tend.mul_const (α 1)).mul_const (β 1)).div
      (tendsto_const_nhds.add ((hr_tend.mul_const (α 1)).mul_const (β 1))) hpos.ne'
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN1
  obtain ⟨hW00_pos, hW01, hW10, hW11⟩ := motzkinWeightSum_zero_sigma_even N
  let W00 := motzkinWeightSum (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) (2 * N) 0 0
  have hrN_pos : 0 < r N := by dsimp [r]; positivity
  have hrN_ge : 2 ≤ r N := by
    dsimp [r]; rw [le_div_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    linarith
  have hC_pos_val : 0 < α 0 * β 0 + r N * α 1 * β 1 := by
    have h12 : 4 * α 1 * β 1 ≤ 2 * (r N * α 1 * β 1) := by
      have : 2 * (α 1 * β 1) ≤ r N * (α 1 * β 1) :=
        mul_le_mul_of_nonneg_right hrN_ge (mul_nonneg hα1 hβ1)
      linarith
    have h0_nn : 0 ≤ α 0 * β 0 := mul_nonneg hα0 hβ0
    linarith
  have hnorm_eq : motzkinNormConst (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) α β (2 * N) =
      (α 0 * β 0 + r N * α 1 * β 1) * W00 := by
    rw [motzkinNormConst_def]
    simp_rw [motzkinWeightSum₃_const_eq]
    rw [tsum_eq_sum (s := Finset.range 2 ×ˢ Finset.range 2) (fun p hp ↦ by
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
      rcases hp with h1 | h2
      · rw [(hsupp p.1 h1).1, zero_mul, zero_mul]
      · rw [(hsupp p.2 h2).2, mul_zero])]
    rw [Finset.sum_product, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
    change α 0 * W00 * β 0 + α 0 * motzkinWeightSum (fun _ ↦ 0) (fun _ ↦ 1) (2 * N) 0 1 * β 1 +
      (α 1 * motzkinWeightSum (fun _ ↦ 0) (fun _ ↦ 1) (2 * N) 1 0 * β 0 +
        α 1 * motzkinWeightSum (fun _ ↦ 0) (fun _ ↦ 1) (2 * N) 1 1 * β 1) = _
    rw [hW01, hW10, hW11]; ring
  have hnorm_pos : 0 < motzkinNormConst (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) α β (2 * N) := by
    rw [hnorm_eq]; exact mul_pos hC_pos_val hW00_pos
  have hs_pair : Summable (fun p : ℕ × ℕ ↦
      α p.1 * motzkinWeightSum₃ (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (2 * N) p.1 p.2 * β p.2) := by
    refine summable_of_ne_finset_zero (s := Finset.range 2 ×ˢ Finset.range 2) fun p hp ↦ ?_
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
    rcases hp with h1 | h2
    · rw [(hsupp p.1 h1).1, zero_mul, zero_mul]
    · rw [(hsupp p.2 h2).2, mul_zero]
  have hs_path := summable_motzkinPathSpace_weight_of_nonneg (fun _ ↦ zero_le_one)
    (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one) hα_nn hβ_nn hs_pair
  have hnn_path : ∀ γ : MotzkinPathSpace (2 * N),
      0 ≤ α γ.1 * motzkinPathWeight₃ (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) γ.2.2 * β γ.2.1 :=
    fun γ ↦ mul_nonneg (mul_nonneg (hα_nn γ.1)
      (motzkinPathWeight₃_nonneg (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
        (fun _ ↦ zero_le_one) γ.2.2)) (hβ_nn γ.2.1)
  have hset : {γ : MotzkinPathSpace (2 * N) | motzkinForwardPath (2 * N) γ (2 * N) = 1} =
      {γ : MotzkinPathSpace (2 * N) | γ.2.1 = 1} := by
    ext γ; simp [motzkinForwardPath_self]
  rw [hset, motzkinPathMeasure_eq_sum hnorm_pos hs_path, measureReal_def,
    Measure.sum_apply _ (MeasurableSet.of_discrete)]
  have hterm : ∀ γ : MotzkinPathSpace (2 * N),
      (ENNReal.ofReal (α γ.1 * motzkinPathWeight₃ (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) γ.2.2 *
          β γ.2.1 / motzkinNormConst (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) α β (2 * N)) •
        Measure.dirac γ) {γ' : MotzkinPathSpace (2 * N) | γ'.2.1 = 1} =
      ENNReal.ofReal (if γ.2.1 = 1 then
        α γ.1 * motzkinPathWeight₃ (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) γ.2.2 * β γ.2.1 /
          motzkinNormConst (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) α β (2 * N) else 0) := by
    intro γ
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    by_cases hγ : γ.2.1 = 1 <;> simp [hγ]
  simp_rw [hterm]
  have hs_ind : Summable (fun γ : MotzkinPathSpace (2 * N) ↦ if γ.2.1 = 1 then
      α γ.1 * motzkinPathWeight₃ (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) γ.2.2 * β γ.2.1 /
        motzkinNormConst (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) α β (2 * N) else 0) := by
    refine Summable.of_nonneg_of_le (fun γ ↦ by split_ifs <;> positivity [hnn_path γ])
      (fun γ ↦ by split_ifs <;> [exact le_rfl; exact div_nonneg (hnn_path γ) hnorm_pos.le])
      (hs_path.div_const _)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun γ ↦ by split_ifs <;> positivity [hnn_path γ]) hs_ind,
    ENNReal.toReal_ofReal (tsum_nonneg fun γ ↦ by split_ifs <;> positivity [hnn_path γ])]
  have hdiv_out : (∑' γ : MotzkinPathSpace (2 * N), if γ.2.1 = 1 then
      α γ.1 * motzkinPathWeight₃ (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) γ.2.2 * β γ.2.1 /
        motzkinNormConst (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) α β (2 * N) else 0) =
      (∑' γ : MotzkinPathSpace (2 * N), if γ.2.1 = 1 then
        α γ.1 * motzkinPathWeight₃ (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) γ.2.2 * β γ.2.1 else 0) /
        motzkinNormConst (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) α β (2 * N) := by
    rw [← tsum_div_const]
    exact tsum_congr fun γ ↦ by split_ifs <;> simp
  have hs_ind0 : Summable (fun γ : MotzkinPathSpace (2 * N) ↦ if γ.2.1 = 1 then
      α γ.1 * motzkinPathWeight₃ (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) γ.2.2 * β γ.2.1 else 0) :=
    Summable.of_nonneg_of_le (fun γ ↦ by split_ifs <;> [exact hnn_path γ; exact le_rfl])
      (fun γ ↦ by split_ifs <;> [exact le_rfl; exact hnn_path γ]) hs_path
  rw [hdiv_out, tsum_motzkinPathSpace_eq_tsum_prod hs_ind0]
  have hnum_eq : (∑' p : ℕ × ℕ, ∑ ω : MotzkinPath (2 * N) p.1 p.2, if p.2 = 1 then
      α p.1 * motzkinPathWeight₃ (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) ω * β p.2 else 0) =
      r N * α 1 * β 1 * W00 := by
    rw [tsum_eq_sum (s := Finset.range 2 ×ˢ Finset.range 2) (fun p hp ↦ by
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
      refine Finset.sum_eq_zero fun ω _ ↦ ?_
      rcases hp with h1 | h2
      · rw [(hsupp p.1 h1).1]; simp
      · rw [(hsupp p.2 h2).2]; simp)]
    rw [Finset.sum_product, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [zero_ne_one, ↓reduceIte, Finset.sum_const_zero, zero_add]
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← motzkinWeightSum₃_def,
      motzkinWeightSum₃_const_eq]
    change α 0 * motzkinWeightSum (fun _ ↦ 0) (fun _ ↦ 1) (2 * N) 0 1 * β 1 +
      α 1 * motzkinWeightSum (fun _ ↦ 0) (fun _ ↦ 1) (2 * N) 1 1 * β 1 = _
    rw [hW01, hW11]; ring
  rw [hnum_eq, hnorm_eq]
  field_simp [hC_pos_val.ne', hW00_pos.ne']
  exact (mul_div_cancel_right₀ _ hW00_pos.ne').symm

end Papers.arxiv_2304_00924

end

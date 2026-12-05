module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikun Bai, Ivan Medri, Rocio Diaz Martin,
   Rana Muhammad Shahroz Khan, Soheil Kolouri, "Linear Optimal Partial Transport Embedding",
   arXiv:2302.03232 (v5), https://arxiv.org/abs/2302.03232. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03232.Defs
public import PaperLib.MeasureTheory.OptimalTransport.OptimalSubCoupling

/-!
# Discrete Optimal Partial Transport and Barycentric Projections

This module formalizes discrete Optimal Partial Transport (OPT) matrix–measure equivalence and
optimality of the discrete OPT barycentric projection, proved under standard Lean axioms:

1. **Discrete empirical OPT matrix–measure equivalence**:
   `exists_isDiscreteSubCoupling_discreteCouplingMeasure_eq`,
   `unbalancedPlanCost_discreteCouplingMeasure_eq`,
   `isOptimalSubCoupling_discreteCouplingMeasure_iff`,
   `exists_isOptimalDiscreteSubCoupling`,
   `optCost_finiteProbMeasure_eq_discreteOPTPlanCost`,
   `optCost_le_discreteOPTPlanCost`, `optCost_eq_optPlanCost_of_isOptimalSubCoupling`.
2. **OPT barycentric projection optimality (Theorem 3.5)**:
   `optBarycentricPoint_mem_of_convex`,
   `discreteOPTPlanCost_diag_barycentric_le`, `isOptimalSubCoupling_optBarycentric`,
   `isOptimalSubCoupling_graphPlan_optBarycentric`,
   `isOptimalSubCoupling_graphPlan_discretePointMap_optBarycentric`.

## Source correspondence

Formalizes Section 3.4, Theorem 3.5, and Appendix E of Y. Bai, I. Medri, R. Diaz Martin,
R. M. S. Khan, and S. Kolouri, *Linear Optimal Partial Transport Embedding*,
`arXiv:2302.03232v5` (`arxiv.tex`):
- Section 3.4 (`\eqref{eq: OPT empirical}`): matrix–measure sub-coupling equivalence and
  minimizer attainment.
- Definition 3.4 (`\eqref{eq: opt barycentric x}`), Theorem 3.5
  (`\label{thm: opt barycentric projection}`), and Appendix E: convex domain preservation and
  barycentric optimality.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_03232

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. Discrete empirical OPT matrix–measure equivalence -/

private lemma discreteOPTPlanCost_nonneg {d N₀ Nⱼ : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) {p₀ : Fin N₀ → ℝ}
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γ : Fin N₀ → Fin Nⱼ → ℝ} (hγ : IsDiscreteSubCoupling p₀ pⱼ γ) :
    0 ≤ discreteOPTPlanCost lam x₀ p₀ xⱼ pⱼ γ := by
  rw [discreteOPTPlanCost_eq_optPlanCost lam x₀ p₀ xⱼ pⱼ hγ]
  exact optPlanCost_nonneg hlam _ _ _

private lemma finiteProbMeasure_singleton_eq_sum {N : ℕ} {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [DecidableEq X] (x : Fin N → X) {p : Fin N → ℝ}
    (hp : ∀ n, 0 ≤ p n) (a : X) :
    MeasureTheory.finiteProbMeasure x p {a} =
      ENNReal.ofReal (∑ n ∈ Finset.univ.filter (fun n ↦ x n = a), p n) := by
  rw [MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass,
    ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hp n), Finset.sum_filter]
  exact Finset.sum_congr rfl fun n _ ↦ by by_cases hn : x n = a <;> simp [hn]

/-- Every measure-theoretic sub-coupling `π` between `finiteProbMeasure x₀ p₀` and
`finiteProbMeasure xⱼ pⱼ` (with `p₀, pⱼ ≥ 0`) is realized as `discreteCouplingMeasure x₀ xⱼ γ`
for some `IsDiscreteSubCoupling p₀ pⱼ γ`, without assuming injectivity of `x₀` or `xⱼ`. -/
theorem exists_isDiscreteSubCoupling_discreteCouplingMeasure_eq {N₀ Nⱼ : ℕ} {X Y : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (x₀ : Fin N₀ → X) (xⱼ : Fin Nⱼ → Y) {p₀ : Fin N₀ → ℝ} (hp₀ : ∀ n, 0 ≤ p₀ n)
    {pⱼ : Fin Nⱼ → ℝ} (hpⱼ : ∀ m, 0 ≤ pⱼ m) {π : Measure (X × Y)}
    (hπ : MeasureTheory.IsSubCoupling π
      (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure xⱼ pⱼ)) :
    ∃ γ : Fin N₀ → Fin Nⱼ → ℝ, IsDiscreteSubCoupling p₀ pⱼ γ ∧
      MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ = π := by
  classical
  let SX : X → ℝ := fun a ↦ ∑ n ∈ Finset.univ.filter (fun n ↦ x₀ n = a), p₀ n
  let SY : Y → ℝ := fun b ↦ ∑ m ∈ Finset.univ.filter (fun m ↦ xⱼ m = b), pⱼ m
  let imgX : Finset X := Finset.univ.image x₀
  let imgY : Finset Y := Finset.univ.image xⱼ
  have hπ_fin : IsFiniteMeasure π :=
    ⟨(Measure.fst_univ.symm.trans_le (hπ.fst_le univ)).trans_lt (measure_lt_top _ univ)⟩
  have hSX_nn : ∀ a, 0 ≤ SX a := fun a ↦ Finset.sum_nonneg fun n _ ↦ hp₀ n
  have hSY_nn : ∀ b, 0 ≤ SY b := fun b ↦ Finset.sum_nonneg fun m _ ↦ hpⱼ m
  have hfst_le : ∀ a, π ({a} ×ˢ univ) ≤ ENNReal.ofReal (SX a) := fun a ↦ by
    rw [show ({a} : Set X) ×ˢ (univ : Set Y) = Prod.fst ⁻¹' {a} by ext; simp,
      ← Measure.fst_apply (measurableSet_singleton a)]
    exact (hπ.fst_le {a}).trans_eq (finiteProbMeasure_singleton_eq_sum x₀ hp₀ a)
  have hsnd_le : ∀ b, π (univ ×ˢ {b}) ≤ ENNReal.ofReal (SY b) := fun b ↦ by
    rw [show (univ : Set X) ×ˢ ({b} : Set Y) = Prod.snd ⁻¹' {b} by ext; simp,
      ← Measure.snd_apply (measurableSet_singleton b)]
    exact (hπ.snd_le {b}).trans_eq (finiteProbMeasure_singleton_eq_sum xⱼ hpⱼ b)
  have hzero_SX : ∀ a b, SX a = 0 → (π {(a, b)}).toReal = 0 := fun a b ha ↦ by
    have hle : π {(a, b)} ≤ 0 := (measure_mono fun _ hz ↦
      by simp [mem_singleton_iff.1 hz]).trans ((hfst_le a).trans_eq (by simp [ha]))
    simp [nonpos_iff_eq_zero.1 hle]
  have hzero_SY : ∀ a b, SY b = 0 → (π {(a, b)}).toReal = 0 := fun a b hb ↦ by
    have hle : π {(a, b)} ≤ 0 := (measure_mono fun _ hz ↦
      by simp [mem_singleton_iff.1 hz]).trans ((hsnd_le b).trans_eq (by simp [hb]))
    simp [nonpos_iff_eq_zero.1 hle]
  have hL : π ((imgX : Set X)ᶜ ×ˢ univ) = 0 := nonpos_iff_eq_zero.1 <| by
    rw [show (imgX : Set X)ᶜ ×ˢ (univ : Set Y) = Prod.fst ⁻¹' (imgX : Set X)ᶜ by ext; simp,
      ← Measure.fst_apply imgX.measurableSet.compl]
    exact (hπ.fst_le _).trans_eq
      (mem_ae_iff.1 (MeasureTheory.finiteProbMeasure_ae_mem_image x₀ p₀))
  have hR : π (univ ×ˢ (imgY : Set Y)ᶜ) = 0 := nonpos_iff_eq_zero.1 <| by
    rw [show (univ : Set X) ×ˢ (imgY : Set Y)ᶜ = Prod.snd ⁻¹' (imgY : Set Y)ᶜ by ext; simp,
      ← Measure.snd_apply imgY.measurableSet.compl]
    exact (hπ.snd_le _).trans_eq
      (mem_ae_iff.1 (MeasureTheory.finiteProbMeasure_ae_mem_image xⱼ pⱼ))
  have hπ_supp : ∀ᵐ z ∂π, z ∈ imgX ×ˢ imgY := by
    refine mem_ae_iff.2 (nonpos_iff_eq_zero.1 ?_)
    have hsub : ((imgX ×ˢ imgY : Finset (X × Y)) : Set (X × Y))ᶜ ⊆
        ((imgX : Set X)ᶜ ×ˢ univ) ∪ (univ ×ˢ (imgY : Set Y)ᶜ) := fun ⟨a, b⟩ hab ↦ by
      simp only [Finset.coe_product, mem_compl_iff, mem_prod, Finset.mem_coe, not_and_or] at hab ⊢
      exact hab.imp (fun ha ↦ ⟨ha, trivial⟩) (fun hb ↦ ⟨trivial, hb⟩)
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hL, hR, add_zero]))
  have hrow_mass : ∀ a : X, ∑ b ∈ imgY, (π {(a, b)}).toReal ≤ SX a := fun a ↦ by
    have hsum : ∑ b ∈ imgY, π {(a, b)} ≤ ENNReal.ofReal (SX a) := by
      rw [← measure_biUnion_finset (fun _ _ _ _ h ↦ by simp [h])
          (fun _ _ ↦ measurableSet_singleton _),
        show (⋃ b ∈ imgY, ({(a, b)} : Set (X × Y))) = {a} ×ˢ (imgY : Set Y) by
          ext ⟨_, _⟩; simp [eq_comm]]
      exact (measure_mono (prod_mono Subset.rfl (subset_univ _))).trans (hfst_le a)
    rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top π _]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum).trans_eq
      (ENNReal.toReal_ofReal (hSX_nn a))
  have hcol_mass : ∀ b : Y, ∑ a ∈ imgX, (π {(a, b)}).toReal ≤ SY b := fun b ↦ by
    have hsum : ∑ a ∈ imgX, π {(a, b)} ≤ ENNReal.ofReal (SY b) := by
      rw [← measure_biUnion_finset (fun _ _ _ _ h ↦ by simp [h])
          (fun _ _ ↦ measurableSet_singleton _),
        show (⋃ a ∈ imgX, ({(a, b)} : Set (X × Y))) = (imgX : Set X) ×ˢ {b} by
          ext ⟨_, _⟩; simp [eq_comm]]
      exact (measure_mono (prod_mono (subset_univ _) Subset.rfl)).trans (hsnd_le b)
    rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top π _]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum).trans_eq
      (ENNReal.toReal_ofReal (hSY_nn b))
  let γ : Fin N₀ → Fin Nⱼ → ℝ := fun n m ↦
    (p₀ n / SX (x₀ n)) * (pⱼ m / SY (xⱼ m)) * (π {(x₀ n, xⱼ m)}).toReal
  have hγ_nn : ∀ n m, 0 ≤ γ n m := fun n m ↦
    mul_nonneg (mul_nonneg (div_nonneg (hp₀ n) (hSX_nn _)) (div_nonneg (hpⱼ m) (hSY_nn _)))
      ENNReal.toReal_nonneg
  have hblock_real : ∀ a b,
      ∑ n ∈ Finset.univ.filter (fun n ↦ x₀ n = a),
        ∑ m ∈ Finset.univ.filter (fun m ↦ xⱼ m = b), γ n m = (π {(a, b)}).toReal := fun a b ↦ by
    have hterm : ∀ n ∈ Finset.univ.filter (fun n ↦ x₀ n = a),
        ∀ m ∈ Finset.univ.filter (fun m ↦ xⱼ m = b),
        γ n m = (p₀ n / SX a) * (pⱼ m / SY b) * (π {(a, b)}).toReal := fun n hn m hm ↦ by
      simp only [γ, (Finset.mem_filter.1 hn).2, (Finset.mem_filter.1 hm).2]
    rw [Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun m hm ↦ hterm n hn m hm]
    simp only [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]
    by_cases hSX0 : SX a = 0
    · simp [hzero_SX a b hSX0]
    · by_cases hSY0 : SY b = 0
      · simp [hzero_SY a b hSY0]
      · rw [div_self hSX0, div_self hSY0, one_mul, one_mul]
  refine ⟨γ, isDiscreteSubCoupling_iff.mpr ⟨hγ_nn, fun n ↦ ?_, fun m ↦ ?_⟩, ?_⟩
  · rw [← Finset.sum_fiberwise_of_maps_to (g := xⱼ) (t := imgY)
      (fun m _ ↦ Finset.mem_image_of_mem xⱼ (Finset.mem_univ m))]
    have hfib : ∀ b ∈ imgY, (∑ m ∈ Finset.univ.filter (fun m ↦ xⱼ m = b), γ n m) =
        (p₀ n / SX (x₀ n)) * (π {(x₀ n, b)}).toReal := fun b _ ↦ by
      have ht : ∀ m ∈ Finset.univ.filter (fun m ↦ xⱼ m = b), γ n m =
          (p₀ n / SX (x₀ n)) * ((pⱼ m / SY b) * (π {(x₀ n, b)}).toReal) := fun m hm ↦ by
        simp only [γ, (Finset.mem_filter.1 hm).2, mul_assoc]
      rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
      by_cases hSY0 : SY b = 0
      · simp [hzero_SY (x₀ n) b hSY0]
      · rw [div_self hSY0, one_mul]
    rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
    by_cases hSX0 : SX (x₀ n) = 0
    · have hp0n : p₀ n = 0 := le_antisymm (hSX0 ▸ Finset.single_le_sum (fun n' _ ↦ hp₀ n')
        (Finset.mem_filter.2 ⟨Finset.mem_univ n, rfl⟩)) (hp₀ n)
      simp [hp0n, hSX0]
    · exact (mul_le_mul_of_nonneg_left (hrow_mass (x₀ n))
        (div_nonneg (hp₀ n) (hSX_nn _))).trans_eq (div_mul_cancel₀ _ hSX0)
  · rw [← Finset.sum_fiberwise_of_maps_to (g := x₀) (t := imgX)
      (fun n _ ↦ Finset.mem_image_of_mem x₀ (Finset.mem_univ n))]
    have hfib : ∀ a ∈ imgX, (∑ n ∈ Finset.univ.filter (fun n ↦ x₀ n = a), γ n m) =
        (pⱼ m / SY (xⱼ m)) * (π {(a, xⱼ m)}).toReal := fun a _ ↦ by
      have ht : ∀ n ∈ Finset.univ.filter (fun n ↦ x₀ n = a), γ n m =
          (pⱼ m / SY (xⱼ m)) * ((p₀ n / SX a) * (π {(a, xⱼ m)}).toReal) := fun n hn ↦ by
        simp only [γ, (Finset.mem_filter.1 hn).2]; ring
      rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
      by_cases hSX0 : SX a = 0
      · simp [hzero_SX a (xⱼ m) hSX0]
      · rw [div_self hSX0, one_mul]
    rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
    by_cases hSY0 : SY (xⱼ m) = 0
    · have hpjm : pⱼ m = 0 := le_antisymm (hSY0 ▸ Finset.single_le_sum (fun m' _ ↦ hpⱼ m')
        (Finset.mem_filter.2 ⟨Finset.mem_univ m, rfl⟩)) (hpⱼ m)
      simp [hpjm, hSY0]
    · exact (mul_le_mul_of_nonneg_left (hcol_mass (xⱼ m))
        (div_nonneg (hpⱼ m) (hSY_nn _))).trans_eq (div_mul_cancel₀ _ hSY0)
  · rw [MeasureTheory.discreteCouplingMeasure_def,
      ← Finset.sum_fiberwise_of_maps_to (g := x₀) (t := imgX)
        (fun n _ ↦ Finset.mem_image_of_mem x₀ (Finset.mem_univ n))]
    have houter : (∑ a ∈ imgX, ∑ n ∈ Finset.univ.filter (fun n ↦ x₀ n = a),
        ∑ m : Fin Nⱼ, ENNReal.ofReal (γ n m) • Measure.dirac (x₀ n, xⱼ m)) =
        ∑ a ∈ imgX, ∑ b ∈ imgY, π {(a, b)} • Measure.dirac (a, b) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hinner : (∑ n ∈ Finset.univ.filter (fun n ↦ x₀ n = a),
          ∑ m : Fin Nⱼ, ENNReal.ofReal (γ n m) • Measure.dirac (x₀ n, xⱼ m)) =
          ∑ n ∈ Finset.univ.filter (fun n ↦ x₀ n = a),
            ∑ b ∈ imgY, ∑ m ∈ Finset.univ.filter (fun m ↦ xⱼ m = b),
              ENNReal.ofReal (γ n m) • Measure.dirac (a, b) :=
        Finset.sum_congr rfl fun n hn ↦ by
          rw [← Finset.sum_fiberwise_of_maps_to (g := xⱼ) (t := imgY)
            (fun m _ ↦ Finset.mem_image_of_mem xⱼ (Finset.mem_univ m))]
          exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun m hm ↦ by
            rw [(Finset.mem_filter.1 hn).2, (Finset.mem_filter.1 hm).2]
      rw [hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [← Finset.sum_smul]
      simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ hγ_nn _ m)]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ Finset.sum_nonneg fun m _ ↦ hγ_nn n m),
        hblock_real a b, ENNReal.ofReal_toReal (measure_ne_top π _)]
    exact houter.trans ((Finset.sum_product (s := imgX) (t := imgY)
      (f := fun p ↦ π {p} • Measure.dirac p)).symm.trans
      (Measure.ae_mem_finset_iff.1 hπ_supp).symm)

/-- For any discrete sub-coupling matrix `γ`, `MeasureTheory.unbalancedPlanCost` of
`discreteCouplingMeasure x₀ xⱼ γ` equals `ENNReal.ofReal (discreteOPTPlanCost lam x₀ p₀ xⱼ pⱼ γ)`
when `0 ≤ lam`. -/
theorem unbalancedPlanCost_discreteCouplingMeasure_eq {d N₀ Nⱼ : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) {p₀ : Fin N₀ → ℝ}
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γ : Fin N₀ → Fin Nⱼ → ℝ} (hγ : IsDiscreteSubCoupling p₀ pⱼ γ) :
    MeasureTheory.unbalancedPlanCost sqDistCost (ENNReal.ofReal lam)
        (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ)
        (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure xⱼ pⱼ) =
      ENNReal.ofReal (discreteOPTPlanCost lam x₀ p₀ xⱼ pⱼ γ) := by
  rw [MeasureTheory.unbalancedPlanCost_def, discreteOPTPlanCost_eq_optPlanCost lam x₀ p₀ xⱼ pⱼ hγ,
    ofReal_optPlanCost hlam (isSubCoupling_discreteCouplingMeasure x₀ xⱼ hγ)
      (MeasureTheory.integrable_discreteCouplingMeasure x₀ xⱼ γ _)]

/-- Equivalence between `MeasureTheory.IsOptimalSubCoupling` for `discreteCouplingMeasure x₀ xⱼ γ`
and matrix optimality of `γ` over `IsDiscreteSubCoupling p₀ pⱼ`, without injectivity assumptions
on `x₀` or `xⱼ`. -/
theorem isOptimalSubCoupling_discreteCouplingMeasure_iff {d N₀ Nⱼ : ℕ} {lam : ℝ}
    (hlam : 0 ≤ lam) (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (p₀ : Fin N₀ → ℝ)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) (pⱼ : Fin Nⱼ → ℝ)
    {γ : Fin N₀ → Fin Nⱼ → ℝ} (hγ : IsDiscreteSubCoupling p₀ pⱼ γ) :
    MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam)
        (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ)
        (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure xⱼ pⱼ) ↔
      ∀ γ' : Fin N₀ → Fin Nⱼ → ℝ, IsDiscreteSubCoupling p₀ pⱼ γ' →
        discreteOPTPlanCost lam x₀ p₀ xⱼ pⱼ γ ≤ discreteOPTPlanCost lam x₀ p₀ xⱼ pⱼ γ' := by
  constructor
  · intro hopt γ' hγ'
    have hle := hopt.unbalancedPlanCost_le (isSubCoupling_discreteCouplingMeasure x₀ xⱼ hγ')
    rw [unbalancedPlanCost_discreteCouplingMeasure_eq hlam x₀ xⱼ hγ,
      unbalancedPlanCost_discreteCouplingMeasure_eq hlam x₀ xⱼ hγ',
      ENNReal.ofReal_le_ofReal_iff (discreteOPTPlanCost_nonneg hlam x₀ xⱼ hγ')] at hle
    exact hle
  · intro hmin
    rw [MeasureTheory.isOptimalSubCoupling_iff]
    refine ⟨isSubCoupling_discreteCouplingMeasure x₀ xⱼ hγ, fun σ hσ ↦ ?_⟩
    obtain ⟨γ', hγ', rfl⟩ := exists_isDiscreteSubCoupling_discreteCouplingMeasure_eq
      x₀ xⱼ hγ.left_nonneg hγ.right_nonneg hσ
    rw [unbalancedPlanCost_discreteCouplingMeasure_eq hlam x₀ xⱼ hγ,
      unbalancedPlanCost_discreteCouplingMeasure_eq hlam x₀ xⱼ hγ']
    exact ENNReal.ofReal_le_ofReal (hmin γ' hγ')

/-- Existence of a discrete sub-coupling matrix `γ_star` minimizing `discreteOPTPlanCost`
and inducing an optimal sub-coupling measure between `finiteProbMeasure x₀ p₀` and
`finiteProbMeasure xⱼ pⱼ`. -/
theorem exists_isOptimalDiscreteSubCoupling {d N₀ Nⱼ : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) {p₀ : Fin N₀ → ℝ} (hp₀ : ∀ n, 0 ≤ p₀ n)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ} (hpⱼ : ∀ m, 0 ≤ pⱼ m) :
    ∃ γ_star : Fin N₀ → Fin Nⱼ → ℝ,
      IsDiscreteSubCoupling p₀ pⱼ γ_star ∧
      MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam)
        (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ_star)
        (MeasureTheory.finiteProbMeasure x₀ p₀)
        (MeasureTheory.finiteProbMeasure xⱼ pⱼ) ∧
      ∀ γ : Fin N₀ → Fin Nⱼ → ℝ, IsDiscreteSubCoupling p₀ pⱼ γ →
        discreteOPTPlanCost lam x₀ p₀ xⱼ pⱼ γ_star ≤
          discreteOPTPlanCost lam x₀ p₀ xⱼ pⱼ γ := by
  obtain ⟨π, hopt⟩ := MeasureTheory.exists_isOptimalSubCoupling
    (continuous_sqDistCost (d := d)).lowerSemicontinuous (ENNReal.ofReal lam)
    (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure xⱼ pⱼ)
  obtain ⟨γ_star, hγ_star, hπ_eq⟩ := exists_isDiscreteSubCoupling_discreteCouplingMeasure_eq
    x₀ xⱼ hp₀ hpⱼ hopt.toIsSubCoupling
  rw [← hπ_eq] at hopt
  exact ⟨γ_star, hγ_star, hopt,
    (isOptimalSubCoupling_discreteCouplingMeasure_iff hlam x₀ p₀ xⱼ pⱼ hγ_star).mp hopt⟩

/-- For an optimal discrete sub-coupling `γ`, `optCost` between the associated
`finiteProbMeasure`s equals `discreteOPTPlanCost lam x₀ p₀ xⱼ pⱼ γ`. -/
theorem optCost_finiteProbMeasure_eq_discreteOPTPlanCost {d N₀ Nⱼ : ℕ} {lam : ℝ}
    (hlam : 0 ≤ lam) (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) {p₀ : Fin N₀ → ℝ}
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γ : Fin N₀ → Fin Nⱼ → ℝ} (hγ : IsDiscreteSubCoupling p₀ pⱼ γ)
    (hopt : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam)
      (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ)
      (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure xⱼ pⱼ)) :
    optCost lam (MeasureTheory.finiteProbMeasure x₀ p₀)
        (MeasureTheory.finiteProbMeasure xⱼ pⱼ) =
      discreteOPTPlanCost lam x₀ p₀ xⱼ pⱼ γ := by
  have huc : MeasureTheory.unbalancedTransportCost sqDistCost (ENNReal.ofReal lam)
      (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure xⱼ pⱼ) =
      ENNReal.ofReal (discreteOPTPlanCost lam x₀ p₀ xⱼ pⱼ γ) := by
    rw [← hopt.cost_eq, unbalancedPlanCost_discreteCouplingMeasure_eq hlam x₀ xⱼ hγ]
  rw [optCost_apply, huc, ENNReal.toReal_ofReal (discreteOPTPlanCost_nonneg hlam x₀ xⱼ hγ)]

/-- Every discrete sub-coupling matrix upper-bounds `optCost` by its `discreteOPTPlanCost`. -/
theorem optCost_le_discreteOPTPlanCost {d N₀ Nⱼ : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) {p₀ : Fin N₀ → ℝ}
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γ : Fin N₀ → Fin Nⱼ → ℝ} (hγ : IsDiscreteSubCoupling p₀ pⱼ γ) :
    optCost lam (MeasureTheory.finiteProbMeasure x₀ p₀)
        (MeasureTheory.finiteProbMeasure xⱼ pⱼ) ≤
      discreteOPTPlanCost lam x₀ p₀ xⱼ pⱼ γ := by
  have hle : MeasureTheory.unbalancedTransportCost sqDistCost (ENNReal.ofReal lam)
      (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure xⱼ pⱼ) ≤
      ENNReal.ofReal (discreteOPTPlanCost lam x₀ p₀ xⱼ pⱼ γ) :=
    (MeasureTheory.unbalancedTransportCost_le_unbalancedPlanCost
      (isSubCoupling_discreteCouplingMeasure x₀ xⱼ hγ)).trans_eq
      (unbalancedPlanCost_discreteCouplingMeasure_eq hlam x₀ xⱼ hγ)
  rw [optCost_apply, ← ENNReal.toReal_ofReal (discreteOPTPlanCost_nonneg hlam x₀ xⱼ hγ)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- An optimal sub-coupling between finite measures attains `optCost` via `optPlanCost`. -/
theorem optCost_eq_optPlanCost_of_isOptimalSubCoupling {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀] [IsFiniteMeasure μⱼ]
    (hopt : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam) γ μ₀ μⱼ) :
    optCost lam μ₀ μⱼ = optPlanCost lam γ μ₀ μⱼ := by
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖z.1 - z.2‖ ^ 2) γ := by
    refine ⟨((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖‖z.1 - z.2‖ ^ 2‖ₑ) = sqDistCost := by
      ext z; rw [Real.eNorm_eq_ofReal (sq_nonneg _), sqDistCost_apply]
    exact heq ▸ hopt.lintegral_lt_top ENNReal.ofReal_ne_top
  have huc : MeasureTheory.unbalancedTransportCost sqDistCost (ENNReal.ofReal lam) μ₀ μⱼ =
      ENNReal.ofReal (optPlanCost lam γ μ₀ μⱼ) := by
    rw [← hopt.cost_eq, MeasureTheory.unbalancedPlanCost_def,
      ofReal_optPlanCost hlam hopt.toIsSubCoupling hint]
  rw [optCost_apply, huc, ENNReal.toReal_ofReal (optPlanCost_nonneg hlam _ _ _)]

/-! ### 2. Theorem 3.5: Optimality of the discrete OPT barycentric projection -/

/-- Any convex set `Ω` containing all source support points `x₀ n` and target support points
`xⱼ m` contains every OPT barycentric support point `optBarycentricPoint x₀ xⱼ γⱼ n` whenever
`γⱼ` has nonnegative entries. -/
theorem optBarycentricPoint_mem_of_convex {d N₀ Nⱼ : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Convex ℝ Ω)
    {x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)} (hx₀ : ∀ n, x₀ n ∈ Ω)
    {xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)} (hxⱼ : ∀ m, xⱼ m ∈ Ω)
    {γⱼ : Fin N₀ → Fin Nⱼ → ℝ} (hγⱼ : ∀ n m, 0 ≤ γⱼ n m) (n : Fin N₀) :
    optBarycentricPoint x₀ xⱼ γⱼ n ∈ Ω := by
  by_cases hpos : 0 < optBarycentricWeight γⱼ n
  · rw [optBarycentricPoint_of_pos x₀ xⱼ γⱼ hpos, optBarycentricWeight_apply]
    exact hΩ.centerMass_mem (t := Finset.univ) (fun m _ ↦ hγⱼ n m)
      (optBarycentricWeight_apply γⱼ n ▸ hpos) (fun m _ ↦ hxⱼ m)
  · rw [optBarycentricPoint_of_le_zero x₀ xⱼ γⱼ (not_lt.mp hpos)]
    exact hx₀ n

private def optPivotPlan {N₀ Nⱼ : ℕ} (γⱼ : Fin N₀ → Fin Nⱼ → ℝ)
    (γ_hat : Fin N₀ → Fin N₀ → ℝ) (k : Fin N₀) (i : Fin Nⱼ) : ℝ :=
  have := Classical.propDecidable (0 < optBarycentricWeight γⱼ k)
  ∑ k' : Fin N₀, if 0 < optBarycentricWeight γⱼ k' then
    γ_hat k k' * (γⱼ k' i / optBarycentricWeight γⱼ k') else 0

private lemma col_zero_of_weight_nonpos {N₀ : ℕ} {p₀ q : Fin N₀ → ℝ} {γ_hat : Fin N₀ → Fin N₀ → ℝ}
    (hq_nn : ∀ k', 0 ≤ q k') (hγ_hat : IsDiscreteSubCoupling p₀ q γ_hat)
    {k k' : Fin N₀} (hnot : ¬ 0 < q k') : γ_hat k k' = 0 := by
  have hle : γ_hat k k' ≤ 0 :=
    (Finset.single_le_sum (fun l _ ↦ hγ_hat.nonneg l k') (Finset.mem_univ k)).trans
      ((hγ_hat.col_sum_le k').trans (le_antisymm (not_lt.mp hnot) (hq_nn k')).le)
  exact le_antisymm hle (hγ_hat.nonneg k k')

private lemma isDiscreteSubCoupling_optPivotPlan {N₀ Nⱼ : ℕ} {p₀ : Fin N₀ → ℝ} {pⱼ : Fin Nⱼ → ℝ}
    {γⱼ : Fin N₀ → Fin Nⱼ → ℝ} (hγⱼ : IsDiscreteSubCoupling p₀ pⱼ γⱼ)
    {γ_hat : Fin N₀ → Fin N₀ → ℝ}
    (hγ_hat : IsDiscreteSubCoupling p₀ (optBarycentricWeight γⱼ) γ_hat) :
    IsDiscreteSubCoupling p₀ pⱼ (optPivotPlan γⱼ γ_hat) := by
  classical
  have hq_nn := optBarycentricWeight_nonneg hγⱼ.nonneg
  refine isDiscreteSubCoupling_iff.mpr ⟨fun k i ↦ Finset.sum_nonneg fun k' _ ↦ by
      split_ifs with hpos
      · exact mul_nonneg (hγ_hat.nonneg k k') (div_nonneg (hγⱼ.nonneg k' i) hpos.le)
      · exact le_rfl, fun k ↦ ?_, fun i ↦ ?_⟩
  · simp only [optPivotPlan]; rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun k' _ ↦ ?_).trans (hγ_hat.row_sum_le k)
    split_ifs with hpos
    · simp_rw [← Finset.mul_sum, ← Finset.sum_div]
      rw [← optBarycentricWeight_apply, div_self hpos.ne', mul_one]
    · simp [col_zero_of_weight_nonpos hq_nn hγ_hat hpos]
  · simp only [optPivotPlan]; rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun k' _ ↦ ?_).trans (hγⱼ.col_sum_le i)
    split_ifs with hpos
    · rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right (hγ_hat.col_sum_le k')
        (div_nonneg (hγⱼ.nonneg k' i) hpos.le)).trans_eq (mul_div_cancel₀ _ hpos.ne')
    · simp [hγⱼ.nonneg k' i]

private lemma sum_optPivotPlan_eq_sum {N₀ Nⱼ : ℕ} {p₀ : Fin N₀ → ℝ} {pⱼ : Fin Nⱼ → ℝ}
    {γⱼ : Fin N₀ → Fin Nⱼ → ℝ} (hγⱼ : IsDiscreteSubCoupling p₀ pⱼ γⱼ)
    {γ_hat : Fin N₀ → Fin N₀ → ℝ}
    (hγ_hat : IsDiscreteSubCoupling p₀ (optBarycentricWeight γⱼ) γ_hat) (k : Fin N₀) :
    ∑ i : Fin Nⱼ, optPivotPlan γⱼ γ_hat k i = ∑ k' : Fin N₀, γ_hat k k' := by
  classical
  simp only [optPivotPlan]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  split_ifs with hpos
  · simp_rw [← Finset.mul_sum, ← Finset.sum_div]
    rw [← optBarycentricWeight_apply, div_self hpos.ne', mul_one]
  · simp [col_zero_of_weight_nonpos (optBarycentricWeight_nonneg hγⱼ.nonneg) hγ_hat hpos]

private lemma optPivotPlan_diag {N₀ Nⱼ : ℕ} {γⱼ : Fin N₀ → Fin Nⱼ → ℝ}
    (hγⱼ : ∀ n m, 0 ≤ γⱼ n m) :
    optPivotPlan γⱼ (discreteDiagPlan (optBarycentricWeight γⱼ)) = γⱼ := by
  classical
  ext k i
  simp only [optPivotPlan]
  rw [Finset.sum_eq_single k (fun k' _ hk' ↦ by simp [discreteDiagPlan_of_ne _ hk'.symm])
    (fun hk ↦ absurd (Finset.mem_univ k) hk), discreteDiagPlan_self]
  split_ifs with hpos
  · exact mul_div_cancel₀ _ hpos.ne'
  · have hq0 := le_antisymm (not_lt.mp hpos) (optBarycentricWeight_nonneg hγⱼ k)
    have hle : γⱼ k i ≤ 0 := (Finset.single_le_sum (fun m _ ↦ hγⱼ k m)
      (Finset.mem_univ i)).trans_eq (by rw [← optBarycentricWeight_apply]; exact hq0)
    exact (le_antisymm hle (hγⱼ k i)).symm

private lemma discreteOPTPlanCost_eq_marginals_sub_two_inner {d N M : ℕ} (lam : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {p : Fin N → ℝ} (hp : ∀ n, 0 ≤ p n)
    (y : Fin M → EuclideanSpace ℝ (Fin d)) {q : Fin M → ℝ} (hq : ∀ m, 0 ≤ q m)
    {γ : Fin N → Fin M → ℝ} (hγ : ∀ n m, 0 ≤ γ n m) :
    discreteOPTPlanCost lam x p y q γ =
      (∑ n : Fin N, ‖x n‖ ^ 2 * (∑ m : Fin M, γ n m)) +
        (∑ m : Fin M, ‖y m‖ ^ 2 * (∑ n : Fin N, γ n m)) -
        2 * (∑ n : Fin N, ∑ m : Fin M, inner ℝ (x n) (y m) * γ n m) +
        lam * ((∑ n : Fin N, p n) + (∑ m : Fin M, q m) -
          2 * ∑ n : Fin N, ∑ m : Fin M, γ n m) := by
  rw [discreteOPTPlanCost_of_nonneg lam x hp y hq hγ]
  congr 1
  have hexp : ∑ n : Fin N, ∑ m : Fin M, ‖x n - y m‖ ^ 2 * γ n m =
      (∑ n : Fin N, ∑ m : Fin M, ‖x n‖ ^ 2 * γ n m) +
        (∑ n : Fin N, ∑ m : Fin M, ‖y m‖ ^ 2 * γ n m) -
        2 * ∑ n : Fin N, ∑ m : Fin M, inner ℝ (x n) (y m) * γ n m := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [norm_sub_sq_real]; ring
  rw [hexp]; congr 1; congr 1
  · exact Finset.sum_congr rfl fun n _ ↦ by rw [← Finset.mul_sum]
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.mul_sum]

private lemma sum_inner_otBarycentricPoint_eq_optPivotPlan {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) {γ_hat : Fin N₀ → Fin N₀ → ℝ}
    (hzero : ∀ k k', ¬ (0 < optBarycentricWeight γⱼ k') → γ_hat k k' = 0) :
    ∑ k : Fin N₀, ∑ k' : Fin N₀,
        inner ℝ (x₀ k) (optBarycentricPoint x₀ xⱼ γⱼ k') * γ_hat k k' =
      ∑ k : Fin N₀, ∑ i : Fin Nⱼ,
        inner ℝ (x₀ k) (xⱼ i) * optPivotPlan γⱼ γ_hat k i := by
  classical
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrow : ∑ k' : Fin N₀, inner ℝ (x₀ k) (optBarycentricPoint x₀ xⱼ γⱼ k') * γ_hat k k' =
      ∑ k' : Fin N₀, ∑ i : Fin Nⱼ, inner ℝ (x₀ k) (xⱼ i) *
        (if 0 < optBarycentricWeight γⱼ k' then
          γ_hat k k' * (γⱼ k' i / optBarycentricWeight γⱼ k') else 0) :=
    Finset.sum_congr rfl fun k' _ ↦ by
      by_cases hpos : 0 < optBarycentricWeight γⱼ k'
      · rw [optBarycentricPoint_of_pos _ _ _ hpos, inner_smul_right, inner_sum]
        simp only [hpos, ↓reduceIte, inner_smul_right, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      · simp [hzero k k' hpos, hpos]
  rw [hrow, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [optPivotPlan, Finset.mul_sum]

private lemma optBarycentricPoint_norm_sq_mul_le {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    {γⱼ : Fin N₀ → Fin Nⱼ → ℝ} (hγⱼ : ∀ n m, 0 ≤ γⱼ n m) {k' : Fin N₀}
    (hpos : 0 < optBarycentricWeight γⱼ k') :
    optBarycentricWeight γⱼ k' * ‖optBarycentricPoint x₀ xⱼ γⱼ k'‖ ^ 2 ≤
      ∑ i : Fin Nⱼ, ‖xⱼ i‖ ^ 2 * γⱼ k' i := by
  set xhat := optBarycentricPoint x₀ xⱼ γⱼ k'
  set q := optBarycentricWeight γⱼ k'
  have hnonneg : 0 ≤ ∑ i : Fin Nⱼ, γⱼ k' i * ‖xⱼ i - xhat‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hγⱼ k' i) (sq_nonneg _)
  have hsum_vec : ∑ i : Fin Nⱼ, γⱼ k' i • xⱼ i = q • xhat := by
    rw [show xhat = q⁻¹ • ∑ i : Fin Nⱼ, γⱼ k' i • xⱼ i from optBarycentricPoint_of_pos _ _ _ hpos,
      smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hid : ∑ i : Fin Nⱼ, γⱼ k' i * ‖xⱼ i - xhat‖ ^ 2 =
      (∑ i : Fin Nⱼ, ‖xⱼ i‖ ^ 2 * γⱼ k' i) - q * ‖xhat‖ ^ 2 := by
    simp_rw [norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin Nⱼ, γⱼ k' i * ‖xⱼ i‖ ^ 2) = ∑ i : Fin Nⱼ, ‖xⱼ i‖ ^ 2 * γⱼ k' i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have h2 : (∑ i : Fin Nⱼ, γⱼ k' i * (2 * inner ℝ (xⱼ i) xhat)) = 2 * q * ‖xhat‖ ^ 2 := by
      have ht : ∑ i : Fin Nⱼ, γⱼ k' i * (2 * inner ℝ (xⱼ i) xhat) =
          2 * ∑ i : Fin Nⱼ, inner ℝ (γⱼ k' i • xⱼ i) xhat := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [real_inner_smul_left]; ring
      rw [ht, ← sum_inner, hsum_vec, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_assoc]
    have h3 : (∑ i : Fin Nⱼ, γⱼ k' i * ‖xhat‖ ^ 2) = q * ‖xhat‖ ^ 2 := by
      rw [← Finset.sum_mul, ← optBarycentricWeight_apply]
    rw [h1, h2, h3]; ring
  linarith

/-- **Theorem 3.5 (matrix form)**: if `γʲ` minimizes `discreteOPTPlanCost lam x₀ p₀ xⱼ pⱼ` over
`IsDiscreteSubCoupling p₀ pⱼ`, then `discreteDiagPlan (optBarycentricWeight γʲ)` minimizes
`discreteOPTPlanCost lam x₀ p₀ (optBarycentricPoint x₀ xⱼ γʲ) (optBarycentricWeight γʲ)` over
`IsDiscreteSubCoupling p₀ (optBarycentricWeight γʲ)`. -/
theorem discreteOPTPlanCost_diag_barycentric_le {d N₀ Nⱼ : ℕ} (lam : ℝ)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) {p₀ : Fin N₀ → ℝ}
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γⱼ : Fin N₀ → Fin Nⱼ → ℝ} (hγⱼ : IsDiscreteSubCoupling p₀ pⱼ γⱼ)
    (hopt : ∀ γ : Fin N₀ → Fin Nⱼ → ℝ, IsDiscreteSubCoupling p₀ pⱼ γ →
      discreteOPTPlanCost lam x₀ p₀ xⱼ pⱼ γⱼ ≤ discreteOPTPlanCost lam x₀ p₀ xⱼ pⱼ γ)
    {γ_hat : Fin N₀ → Fin N₀ → ℝ}
    (hγ_hat : IsDiscreteSubCoupling p₀ (optBarycentricWeight γⱼ) γ_hat) :
    discreteOPTPlanCost lam x₀ p₀ (optBarycentricPoint x₀ xⱼ γⱼ) (optBarycentricWeight γⱼ)
        (discreteDiagPlan (optBarycentricWeight γⱼ)) ≤
      discreteOPTPlanCost lam x₀ p₀ (optBarycentricPoint x₀ xⱼ γⱼ) (optBarycentricWeight γⱼ)
        γ_hat := by
  classical
  let q := optBarycentricWeight γⱼ
  let xhat := optBarycentricPoint x₀ xⱼ γⱼ
  have hq_nn : ∀ k, 0 ≤ q k := optBarycentricWeight_nonneg hγⱼ.nonneg
  have hdiag : IsDiscreteSubCoupling p₀ q (discreteDiagPlan q) :=
    isDiscreteSubCoupling_discreteDiagPlan fun k ↦ ⟨hq_nn k, optBarycentricWeight_le hγⱼ k⟩
  have hpiv : IsDiscreteSubCoupling p₀ pⱼ (optPivotPlan γⱼ γ_hat) :=
    isDiscreteSubCoupling_optPivotPlan hγⱼ hγ_hat
  have hzero_diag : ∀ k k', ¬ (0 < q k') → discreteDiagPlan q k k' = 0 := fun k k' hnot ↦ by
    by_cases hkk' : k = k'
    · subst hkk'; rw [discreteDiagPlan_self]; exact le_antisymm (not_lt.mp hnot) (hq_nn k)
    · exact discreteDiagPlan_of_ne q hkk'
  have hopt_piv := hopt (optPivotPlan γⱼ γ_hat) hpiv
  rw [discreteOPTPlanCost_eq_marginals_sub_two_inner lam x₀ hγⱼ.left_nonneg xⱼ hγⱼ.right_nonneg
      hγⱼ.nonneg,
    discreteOPTPlanCost_eq_marginals_sub_two_inner lam x₀ hγⱼ.left_nonneg xⱼ hγⱼ.right_nonneg
      hpiv.nonneg] at hopt_piv
  rw [discreteOPTPlanCost_eq_marginals_sub_two_inner lam x₀ hγⱼ.left_nonneg xhat hq_nn
      hdiag.nonneg,
    discreteOPTPlanCost_eq_marginals_sub_two_inner lam x₀ hγⱼ.left_nonneg xhat hq_nn
      hγ_hat.nonneg]
  have hrow_diag : ∀ k, (∑ m, γⱼ k m) = ∑ k', discreteDiagPlan q k k' := fun k ↦ by
    rw [sum_discreteDiagPlan_right, ← optBarycentricWeight_apply]
  have hrow_piv := sum_optPivotPlan_eq_sum hγⱼ hγ_hat
  have htot_diag : (∑ k, ∑ m, γⱼ k m) = ∑ k, ∑ k', discreteDiagPlan q k k' :=
    Finset.sum_congr rfl fun k _ ↦ hrow_diag k
  have htot_piv : (∑ k, ∑ m, optPivotPlan γⱼ γ_hat k m) = ∑ k, ∑ k', γ_hat k k' :=
    Finset.sum_congr rfl fun k _ ↦ hrow_piv k
  have hinner_diag :
      (∑ k, ∑ k', inner ℝ (x₀ k) (xhat k') * discreteDiagPlan q k k') =
        ∑ k, ∑ i, inner ℝ (x₀ k) (xⱼ i) * γⱼ k i := by
    rw [sum_inner_otBarycentricPoint_eq_optPivotPlan x₀ xⱼ γⱼ hzero_diag,
      optPivotPlan_diag hγⱼ.nonneg]
  have hinner_hat :
      (∑ k, ∑ k', inner ℝ (x₀ k) (xhat k') * γ_hat k k') =
        ∑ k, ∑ i, inner ℝ (x₀ k) (xⱼ i) * optPivotPlan γⱼ γ_hat k i :=
    sum_inner_otBarycentricPoint_eq_optPivotPlan x₀ xⱼ γⱼ
      (fun _ _ hnot ↦ col_zero_of_weight_nonpos hq_nn hγ_hat hnot)
  have hjensen :
      (∑ k', ‖xhat k'‖ ^ 2 * (∑ k, discreteDiagPlan q k k')) -
          (∑ k', ‖xhat k'‖ ^ 2 * (∑ k, γ_hat k k')) ≤
        (∑ i, ‖xⱼ i‖ ^ 2 * (∑ k, γⱼ k i)) -
          (∑ i, ‖xⱼ i‖ ^ 2 * (∑ k, optPivotPlan γⱼ γ_hat k i)) := by
    have h1 : (∑ k', ‖xhat k'‖ ^ 2 * (∑ k, discreteDiagPlan q k k')) -
        (∑ k', ‖xhat k'‖ ^ 2 * (∑ k, γ_hat k k')) =
        ∑ k', (q k' - ∑ k, γ_hat k k') * ‖xhat k'‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k' _ ↦ by rw [sum_discreteDiagPlan_left]; ring
    have hpiv_col (i : Fin Nⱼ) : (∑ k, optPivotPlan γⱼ γ_hat k i) = ∑ k',
        if 0 < q k' then (∑ k, γ_hat k k') * (γⱼ k' i / q k') else 0 := by
      simp only [optPivotPlan]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k' _ ↦ by
        split_ifs with hpos
        · simp_rw [← Finset.sum_mul]; rfl
        · simp
    have h2 : (∑ i, ‖xⱼ i‖ ^ 2 * (∑ k, γⱼ k i)) -
        (∑ i, ‖xⱼ i‖ ^ 2 * (∑ k, optPivotPlan γⱼ γ_hat k i)) =
        ∑ k', ∑ i, ‖xⱼ i‖ ^ 2 * (γⱼ k' i -
          if 0 < q k' then (∑ k, γ_hat k k') * (γⱼ k' i / q k') else 0) := by
      simp_rw [hpiv_col, Finset.mul_sum, ← Finset.sum_sub_distrib]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, h2]
    refine Finset.sum_le_sum fun k' _ ↦ ?_
    by_cases hpos : 0 < q k'
    · have hterm : (∑ i, ‖xⱼ i‖ ^ 2 * (γⱼ k' i - (∑ k, γ_hat k k') * (γⱼ k' i / q k'))) =
          ((q k' - ∑ k, γ_hat k k') / q k') * (∑ i, ‖xⱼ i‖ ^ 2 * γⱼ k' i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hpos.ne']
      simp only [hpos, ↓reduceIte, hterm]
      have hmul := mul_le_mul_of_nonneg_left
        (optBarycentricPoint_norm_sq_mul_le x₀ xⱼ hγⱼ.nonneg hpos)
        (div_nonneg (sub_nonneg.mpr (hγ_hat.col_sum_le k')) hpos.le)
      have hlhs : (q k' - ∑ k, γ_hat k k') * ‖xhat k'‖ ^ 2 =
          ((q k' - ∑ k, γ_hat k k') / q k') * (q k' * ‖xhat k'‖ ^ 2) := by
        field_simp [hpos.ne']
      exact hlhs.symm ▸ hmul
    · have hq0 : q k' = 0 := le_antisymm (not_lt.mp hpos) (hq_nn k')
      have hr0 : ∑ k, γ_hat k k' = 0 :=
        le_antisymm (hq0 ▸ hγ_hat.col_sum_le k') (Finset.sum_nonneg fun k _ ↦ hγ_hat.nonneg k k')
      have hγ0 : ∀ i, γⱼ k' i = 0 := fun i ↦
        le_antisymm ((Finset.single_le_sum (fun m _ ↦ hγⱼ.nonneg k' m)
          (Finset.mem_univ i)).trans_eq (by rw [← optBarycentricWeight_apply]; exact hq0))
          (hγⱼ.nonneg k' i)
      simp [hq0, hr0, hγ0]
  have hrow_sum_diag :
      (∑ k, ‖x₀ k‖ ^ 2 * ∑ m, γⱼ k m) = ∑ k, ‖x₀ k‖ ^ 2 * ∑ k', discreteDiagPlan q k k' :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hrow_diag k]
  have hrow_sum_piv :
      (∑ k, ‖x₀ k‖ ^ 2 * ∑ m, optPivotPlan γⱼ γ_hat k m) =
        ∑ k, ‖x₀ k‖ ^ 2 * ∑ k', γ_hat k k' :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hrow_piv k]
  rw [hrow_sum_diag, hrow_sum_piv, htot_diag, htot_piv] at hopt_piv
  simp only [mul_add, mul_sub] at hopt_piv ⊢
  linarith

/-- **Theorem 3.5 (measure form)**: if `γʲ` is an optimal discrete sub-coupling between
`finiteProbMeasure x₀ p₀` and `finiteProbMeasure xⱼ pⱼ` (`0 ≤ lam`), then the diagonal plan
`discreteDiagPlan (optBarycentricWeight γʲ)` is an optimal sub-coupling between
`finiteProbMeasure x₀ p₀` and `optBarycentricMeasure x₀ xⱼ γʲ`. -/
theorem isOptimalSubCoupling_optBarycentric {d N₀ Nⱼ : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) {p₀ : Fin N₀ → ℝ}
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γⱼ : Fin N₀ → Fin Nⱼ → ℝ} (hγⱼ : IsDiscreteSubCoupling p₀ pⱼ γⱼ)
    (hopt : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam)
      (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ)
      (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure xⱼ pⱼ)) :
    MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam)
      (MeasureTheory.discreteCouplingMeasure x₀ (optBarycentricPoint x₀ xⱼ γⱼ)
        (discreteDiagPlan (optBarycentricWeight γⱼ)))
      (MeasureTheory.finiteProbMeasure x₀ p₀) (optBarycentricMeasure x₀ xⱼ γⱼ) := by
  have hdiag : IsDiscreteSubCoupling p₀ (optBarycentricWeight γⱼ)
      (discreteDiagPlan (optBarycentricWeight γⱼ)) :=
    isDiscreteSubCoupling_discreteDiagPlan fun k ↦
      ⟨optBarycentricWeight_nonneg hγⱼ.nonneg k, optBarycentricWeight_le hγⱼ k⟩
  have hmin := (isOptimalSubCoupling_discreteCouplingMeasure_iff hlam x₀ p₀ xⱼ pⱼ hγⱼ).mp hopt
  rw [optBarycentricMeasure_def]
  exact (isOptimalSubCoupling_discreteCouplingMeasure_iff hlam x₀ p₀
    (optBarycentricPoint x₀ xⱼ γⱼ) (optBarycentricWeight γⱼ) hdiag).mpr
    fun γ_hat hγ_hat ↦ discreteOPTPlanCost_diag_barycentric_le lam x₀ xⱼ hγⱼ hmin hγ_hat

/-- **Theorem 3.5 (Monge map form)**: for any Borel-measurable map `T` sending `x₀ n` to
`optBarycentricPoint x₀ xⱼ γʲ n`, the graph plan `TauCeti.graphPlan T (finiteProbMeasure x₀
(optBarycentricWeight γʲ))` is an optimal sub-coupling between `finiteProbMeasure x₀ p₀` and
`optBarycentricMeasure x₀ xⱼ γʲ` and satisfies `IsPlanInducedByMap`. -/
theorem isOptimalSubCoupling_graphPlan_optBarycentric {d N₀ Nⱼ : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) {p₀ : Fin N₀ → ℝ}
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γⱼ : Fin N₀ → Fin Nⱼ → ℝ} (hγⱼ : IsDiscreteSubCoupling p₀ pⱼ γⱼ)
    (hopt : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam)
      (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ)
      (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure xⱼ pⱼ))
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hTm : Measurable T)
    (hTx : ∀ n, T (x₀ n) = optBarycentricPoint x₀ xⱼ γⱼ n) :
    MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam)
        (TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure x₀ (optBarycentricWeight γⱼ)))
        (MeasureTheory.finiteProbMeasure x₀ p₀) (optBarycentricMeasure x₀ xⱼ γⱼ) ∧
      IsPlanInducedByMap
        (TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure x₀ (optBarycentricWeight γⱼ)))
        T := by
  have hgraph := discreteCouplingMeasure_discreteDiagPlan_eq_graphPlan x₀
    (optBarycentricPoint x₀ xⱼ γⱼ) (optBarycentricWeight γⱼ) hTm hTx
  exact ⟨hgraph ▸ isOptimalSubCoupling_optBarycentric hlam x₀ xⱼ hγⱼ hopt,
    isPlanInducedByMap_graphPlan _ hTm⟩

/-- When `x₀` is injective, `discretePointMap x₀ (optBarycentricPoint x₀ xⱼ γʲ)` induces an
optimal sub-coupling between `finiteProbMeasure x₀ p₀` and `optBarycentricMeasure x₀ xⱼ γʲ`. -/
theorem isOptimalSubCoupling_graphPlan_discretePointMap_optBarycentric {d N₀ Nⱼ : ℕ} {lam : ℝ}
    (hlam : 0 ≤ lam) {x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)} (hx₀ : Function.Injective x₀)
    {p₀ : Fin N₀ → ℝ} (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γⱼ : Fin N₀ → Fin Nⱼ → ℝ} (hγⱼ : IsDiscreteSubCoupling p₀ pⱼ γⱼ)
    (hopt : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam)
      (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ)
      (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure xⱼ pⱼ)) :
    MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam)
        (TauCeti.graphPlan (discretePointMap x₀ (optBarycentricPoint x₀ xⱼ γⱼ))
          (MeasureTheory.finiteProbMeasure x₀ (optBarycentricWeight γⱼ)))
        (MeasureTheory.finiteProbMeasure x₀ p₀) (optBarycentricMeasure x₀ xⱼ γⱼ) ∧
      IsPlanInducedByMap
        (TauCeti.graphPlan (discretePointMap x₀ (optBarycentricPoint x₀ xⱼ γⱼ))
          (MeasureTheory.finiteProbMeasure x₀ (optBarycentricWeight γⱼ)))
        (discretePointMap x₀ (optBarycentricPoint x₀ xⱼ γⱼ)) :=
  isOptimalSubCoupling_graphPlan_optBarycentric hlam x₀ xⱼ hγⱼ hopt
    (measurable_discretePointMap _ _) (discretePointMap_apply_of_injective hx₀ _)

end Papers.arxiv_2302_03232

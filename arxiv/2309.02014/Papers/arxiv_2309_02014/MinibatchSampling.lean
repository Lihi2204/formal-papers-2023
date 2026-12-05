module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Frangella, Pratik Rathore, Shipu
   Zhao, Madeleine Udell, "PROMISE: Preconditioned Stochastic Optimization Methods by
   Incorporating Scalable Curvature Estimates", arXiv:2309.02014,
   https://arxiv.org/abs/2309.02014. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Probability.Concentration.MatrixBernstein.HoeffdingComparison
public import PaperLib.Probability.StochasticApproximation.VarianceReduction
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# `b_g`-Nice Minibatch Uniform Sampling and `A`-Norm Second-Moment Identities

Formalizes `b_g`-nice uniform minibatch sampling on canonical `ProbabilityTheory.miniBatchAvg`,
permutation-to-`powersetCard` equivalence, exact unbiasedness, and Euclidean and `A`-norm /
`P⁻¹`-weighted second-moment identities for Zachary Frangella, Pratik Rathore, Shipu Zhao, and
Madeleine Udell, *PROMISE: Preconditioned Stochastic Optimization Methods by Incorporating Scalable
Curvature Estimates*, arXiv:2309.02014:

1. **Minibatch stochastic gradients**: `minibatchGrad` and `map_miniBatchAvg` on top of
   `ProbabilityTheory.miniBatchAvg`.
2. **Permutation–`powersetCard` averaging equivalence**: `permBatch`,
   `avg_permBatch_eq_avg_powersetCard`, `avg_permBatch_castLE_eq_avg_powersetCard`, and
   `integral_permBatch_eq_avg_powersetCard` under `IsUniformFintype`.
3. **Unbiasedness and Euclidean second-moment identity**: `integral_miniBatchAvg_permBatch_eq`,
   `miniBatchAvg_norm_sq_avg_eq`, and `integral_miniBatchAvg_norm_sq_permBatch_eq` derived from
   `ProbabilityTheory.miniBatchAvg_powersetCard_eq` and
   `ProbabilityTheory.inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq`.
4. **`A`-norm and `P⁻¹`-weighted second-moment identities**: `weightedNorm_eq_norm_sqrt`,
   `weightedNorm_inv_eq_norm_inv_sqrt`, `miniBatchAvg_weightedNorm_sq_avg_eq`, and
   `miniBatchAvg_weightedNorm_inv_sq_avg_eq`, together with a `Fin 2` non-vacuity witness.

## Main declarations

* `Papers.arxiv_2309_02014.minibatchGrad`, `permBatch`, `map_miniBatchAvg`
* `Papers.arxiv_2309_02014.avg_permBatch_eq_avg_powersetCard`,
  `avg_permBatch_castLE_eq_avg_powersetCard`, `integral_permBatch_eq_avg_powersetCard`
* `Papers.arxiv_2309_02014.integral_miniBatchAvg_permBatch_eq`, `miniBatchAvg_norm_sq_avg_eq`,
  `integral_miniBatchAvg_norm_sq_permBatch_eq`
* `Papers.arxiv_2309_02014.weightedNorm_eq_norm_sqrt`, `weightedNorm_inv_eq_norm_inv_sqrt`,
  `miniBatchAvg_weightedNorm_sq_avg_eq`, `miniBatchAvg_weightedNorm_inv_sq_avg_eq`,
  `minibatch_sampling_witness_fin_two`

## Source correspondence

* `introduction.tex` (compiled): unregularized uniform
  without-replacement minibatch gradient estimator (Section 1 / Section 1.2).
* `theory.tex` (compiled): `\label{prop:precond_grad_var}`.
* `proofs_appendix.tex` (compiled Appendix A, lines 517–593):
  `\label{subsec:precond_grad_var}` and `\label{thm:grad_var}` (Gower et al. 2019, Theorem 3.6 and
  Proposition 3.8).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset InnerProductSpace Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2309_02014

/-! ### 1. Minibatch Averages and Stochastic Gradients -/

section MinibatchBasic

variable {n : ℕ} {E : Type*}

/-- `ProbabilityTheory.miniBatchAvg` commutes with any `ℝ`-linear map. -/
theorem map_miniBatchAvg {α F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F]
    [Module ℝ F] (L : E →ₗ[ℝ] F) (v : α → E) (B : Finset α) :
    L (miniBatchAvg v B) = miniBatchAvg (fun i ↦ L (v i)) B := by
  rw [miniBatchAvg_def, miniBatchAvg_def, map_smul, map_sum]

/-- Minibatch stochastic gradient `miniBatchAvg (fun i ↦ g i w) B` evaluated at `w`. -/
def minibatchGrad [AddCommMonoid E] [Module ℝ E] (g : Fin n → E → E) (B : Finset (Fin n))
    (w : E) : E :=
  miniBatchAvg (fun i ↦ g i w) B

/-- Definitional unfolding of `minibatchGrad`. -/
theorem minibatchGrad_def [AddCommMonoid E] [Module ℝ E] (g : Fin n → E → E)
    (B : Finset (Fin n)) (w : E) : minibatchGrad g B w = miniBatchAvg (fun i ↦ g i w) B := rfl

@[simp] theorem minibatchGrad_empty [AddCommMonoid E] [Module ℝ E] (g : Fin n → E → E) (w : E) :
    minibatchGrad g ∅ w = 0 := by simp [minibatchGrad_def]
@[simp] theorem minibatchGrad_singleton [AddCommMonoid E] [Module ℝ E] (g : Fin n → E → E)
    (i : Fin n) (w : E) : minibatchGrad g {i} w = g i w := by simp [minibatchGrad_def]
@[simp] theorem minibatchGrad_univ [AddCommMonoid E] [Module ℝ E] (g : Fin n → E → E) (w : E) :
    minibatchGrad g Finset.univ w = (n : ℝ)⁻¹ • ∑ i : Fin n, g i w := by
  simp [minibatchGrad_def, miniBatchAvg_def]

/-- Difference of minibatch gradients at `w` and `w'` as a single `miniBatchAvg`. -/
theorem minibatchGrad_sub_apply [AddCommGroup E] [Module ℝ E] (g : Fin n → E → E)
    (B : Finset (Fin n)) (w w' : E) :
    minibatchGrad g B w - minibatchGrad g B w' = miniBatchAvg (fun i ↦ g i w - g i w') B :=
  (miniBatchAvg_sub (fun i ↦ g i w) (fun i ↦ g i w') B).symm

end MinibatchBasic

/-! ### 2. Permutation–`powersetCard` Averaging Equivalence -/

section PermBatchEquivalence

variable {n b_g : ℕ}

/-- Subset `{π (e j) | j : Fin b_g}` of cardinality `b_g` generated from an embedding
`e : Fin b_g ↪ Fin n` and a permutation `π : Equiv.Perm (Fin n)`. -/
def permBatch (e : Fin b_g ↪ Fin n) (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.map (e.trans π.toEmbedding)

/-- Definitional unfolding of `permBatch`. -/
theorem permBatch_def (e : Fin b_g ↪ Fin n) (π : Equiv.Perm (Fin n)) :
    permBatch e π = Finset.univ.map (e.trans π.toEmbedding) := rfl

@[simp] theorem mem_permBatch_iff {e : Fin b_g ↪ Fin n} {π : Equiv.Perm (Fin n)} {i : Fin n} :
    i ∈ permBatch e π ↔ ∃ j : Fin b_g, π (e j) = i := by simp [permBatch_def]
@[simp] theorem card_permBatch (e : Fin b_g ↪ Fin n) (π : Equiv.Perm (Fin n)) :
    (permBatch e π).card = b_g := by simp [permBatch_def]

/-- Every `permBatch e π` belongs to `(Finset.univ : Finset (Fin n)).powersetCard b_g`. -/
theorem permBatch_mem_powersetCard (e : Fin b_g ↪ Fin n) (π : Equiv.Perm (Fin n)) :
    permBatch e π ∈ (Finset.univ : Finset (Fin n)).powersetCard b_g :=
  Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_permBatch e π⟩

/-- `miniBatchAvg` over `permBatch e π` equals `(b_g)⁻¹ • ∑ j : Fin b_g, v (π (e j))`. -/
theorem miniBatchAvg_permBatch {E : Type*} [AddCommMonoid E] [Module ℝ E] (e : Fin b_g ↪ Fin n)
    (π : Equiv.Perm (Fin n)) (v : Fin n → E) :
    miniBatchAvg v (permBatch e π) = (b_g : ℝ)⁻¹ • ∑ j : Fin b_g, v (π (e j)) := by
  rw [miniBatchAvg_def, card_permBatch, permBatch_def, Finset.sum_map]
  rfl

/-- `minibatchGrad` over `permBatch e π` equals `(b_g)⁻¹ • ∑ j : Fin b_g, g (π (e j)) w`. -/
theorem minibatchGrad_permBatch {E : Type*} [AddCommMonoid E] [Module ℝ E] (e : Fin b_g ↪ Fin n)
    (π : Equiv.Perm (Fin n)) (g : Fin n → E → E) (w : E) :
    minibatchGrad g (permBatch e π) w = (b_g : ℝ)⁻¹ • ∑ j : Fin b_g, g (π (e j)) w :=
  miniBatchAvg_permBatch e π (fun i ↦ g i w)

private lemma permBatch_mul (e : Fin b_g ↪ Fin n) (σ τ : Equiv.Perm (Fin n)) :
    permBatch e (σ * τ) = (permBatch e τ).map σ.toEmbedding := by
  ext x; simp [permBatch_def, Equiv.eq_symm_apply]

private lemma exists_perm_map_eq_of_card_eq {B₀ B : Finset (Fin n)} (hcard : B₀.card = B.card) :
    ∃ σ : Equiv.Perm (Fin n), B₀.map σ.toEmbedding = B := by
  let e₁ : {x : Fin n // x ∈ B₀} ≃ {x : Fin n // x ∈ B} :=
    Fintype.equivOfCardEq (by simp [hcard])
  let e₂ : {x : Fin n // x ∉ B₀} ≃ {x : Fin n // x ∉ B} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, hcard])
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ B₀)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ B)))
  refine ⟨σ, Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (by rw [Finset.card_map, hcard])⟩
  rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
  have hsymm : (Equiv.sumCompl (· ∈ B₀)).symm x = Sum.inl ⟨x, hx⟩ :=
    (Equiv.symm_apply_eq _).mpr rfl
  change σ x ∈ B
  simp only [σ, Equiv.trans_apply, hsymm, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.sumCompl_apply_inl]
  exact (e₁ ⟨x, hx⟩).2

private lemma card_filter_permBatch_eq (e : Fin b_g ↪ Fin n) {B : Finset (Fin n)}
    (hB : B ∈ (Finset.univ : Finset (Fin n)).powersetCard b_g) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ permBatch e π = B).card =
      (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦
        permBatch e τ = permBatch e 1).card := by
  have hB_card : (permBatch e 1).card = B.card := by
    rw [card_permBatch, (Finset.mem_powersetCard.mp hB).2]
  obtain ⟨σ, hσ⟩ := exists_perm_map_eq_of_card_eq hB_card
  symm
  refine Finset.card_bij (fun τ _ ↦ σ * τ) (fun τ hτ ↦ ?_) (fun τ₁ _ τ₂ _ h ↦ mul_left_cancel h)
    (fun π hπ ↦ ⟨σ⁻¹ * π, ?_, mul_inv_cancel_left σ π⟩)
  · rw [Finset.mem_filter] at hτ ⊢
    exact ⟨Finset.mem_univ _, by rw [permBatch_mul, hτ.2, hσ]⟩
  · rw [Finset.mem_filter] at hπ ⊢
    refine ⟨Finset.mem_univ _, Finset.map_injective σ.toEmbedding ?_⟩
    rw [← permBatch_mul, mul_inv_cancel_left, hπ.2, hσ]

/-- **Permutation–`powersetCard` averaging equivalence**: for any embedding `e : Fin b_g ↪ Fin n`
and any function `f : Finset (Fin n) → F` into an `ℝ`-vector space, the uniform average of
`f (permBatch e π)` over `π : Equiv.Perm (Fin n)` equals the uniform average of `f B` over
`B ∈ (Finset.univ : Finset (Fin n)).powersetCard b_g`. -/
theorem avg_permBatch_eq_avg_powersetCard (e : Fin b_g ↪ Fin n) {F : Type*} [AddCommMonoid F]
    [Module ℝ F] (f : Finset (Fin n) → F) :
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ •
        ∑ π : Equiv.Perm (Fin n), f (permBatch e π) =
      (Nat.choose n b_g : ℝ)⁻¹ •
        ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard b_g, f B := by
  set P := (Finset.univ : Finset (Fin n)).powersetCard b_g
  set c := (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦ permBatch e τ = permBatch e 1).card
  have hc_pos : 0 < c := Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hpart_sum : ∑ π : Equiv.Perm (Fin n), f (permBatch e π) = (c : ℝ) • ∑ B ∈ P, f B := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := permBatch e) (t := P)
      (fun π _ ↦ permBatch_mem_powersetCard e π), Finset.smul_sum]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [Finset.sum_congr rfl (fun π hπ ↦ congrArg f (Finset.mem_filter.mp hπ).2),
      Finset.sum_const, card_filter_permBatch_eq e hB, Nat.cast_smul_eq_nsmul]
  have hpart_card : Fintype.card (Equiv.Perm (Fin n)) = Nat.choose n b_g * c := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := permBatch e)
      (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (t := P)
      (fun π _ ↦ permBatch_mem_powersetCard e π)
    rw [Finset.card_univ] at h1
    rw [h1, Finset.sum_congr rfl (fun B hB ↦ card_filter_permBatch_eq e hB), Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hpart_sum, hpart_card, Nat.cast_mul, _root_.mul_inv_rev, mul_smul,
    smul_comm (Nat.choose n b_g : ℝ)⁻¹ (c : ℝ), inv_smul_smul₀ (Nat.cast_ne_zero.mpr hc_pos.ne')]

/-- `Fin.castLEEmb` specialization of `avg_permBatch_eq_avg_powersetCard`. -/
theorem avg_permBatch_castLE_eq_avg_powersetCard (hb_le : b_g ≤ n) {F : Type*} [AddCommMonoid F]
    [Module ℝ F] (f : Finset (Fin n) → F) :
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ •
        ∑ π : Equiv.Perm (Fin n), f (permBatch (Fin.castLEEmb hb_le) π) =
      (Nat.choose n b_g : ℝ)⁻¹ •
        ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard b_g, f B :=
  avg_permBatch_eq_avg_powersetCard (Fin.castLEEmb hb_le) f

/-- **Bochner expectation equivalence under `IsUniformFintype`**: for a uniform random permutation
`π : Ω → Equiv.Perm (Fin n)` under `μ`, `∫ ω, f (permBatch e (π ω)) ∂μ` equals the uniform average
over `(Finset.univ : Finset (Fin n)).powersetCard b_g`. -/
theorem integral_permBatch_eq_avg_powersetCard (e : Fin b_g ↪ Fin n) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : Finset (Fin n) → F) :
    ∫ ω, f (permBatch e (π ω)) ∂μ =
      (Nat.choose n b_g : ℝ)⁻¹ •
        ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard b_g, f B := by
  rw [hπ.integral_comp (fun σ ↦ f (permBatch e σ)), avg_permBatch_eq_avg_powersetCard e f]

end PermBatchEquivalence

/-! ### 3. Unbiasedness and Euclidean Second-Moment Identity -/

section UnbiasedAndMoments

variable {n b_g : ℕ}

/-- **Exact unbiasedness of `miniBatchAvg` under `IsUniformFintype`**. -/
theorem integral_miniBatchAvg_permBatch_eq {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (hb_pos : 1 ≤ b_g)
    (e : Fin b_g ↪ Fin n) {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ)
    (v : Fin n → E) :
    ∫ ω, miniBatchAvg v (permBatch e (π ω)) ∂μ = (n : ℝ)⁻¹ • ∑ i : Fin n, v i := by
  have hb_le : b_g ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  have hS : (#(Finset.univ : Finset (Fin n))) = n := by simp
  rw [integral_permBatch_eq_avg_powersetCard e hπ (miniBatchAvg v)]
  simpa [miniBatchAvg_def] using
    miniBatchAvg_powersetCard_eq (S := (Finset.univ : Finset (Fin n))) hb_pos (hS.symm ▸ hb_le) v

/-- **Exact second-moment identity for `b_g`-nice minibatch sampling** on any real inner product
space `E` (`2 ≤ n`, `1 ≤ b_g ≤ n`), derived from
`ProbabilityTheory.inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq` and
`ProbabilityTheory.sum_norm_sub_miniBatchAvg_sq_eq`. -/
theorem miniBatchAvg_norm_sq_avg_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hn : 2 ≤ n) (hb_pos : 1 ≤ b_g) (hb_le : b_g ≤ n) (v : Fin n → E) :
    (Nat.choose n b_g : ℝ)⁻¹ *
        ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard b_g, ‖miniBatchAvg v B‖ ^ 2 =
      ((n : ℝ) * ((b_g : ℝ) - 1)) / ((b_g : ℝ) * ((n : ℝ) - 1)) *
          ‖(n : ℝ)⁻¹ • ∑ i : Fin n, v i‖ ^ 2 +
        ((n : ℝ) - b_g) / ((b_g : ℝ) * ((n : ℝ) - 1)) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2) := by
  set S : Finset (Fin n) := Finset.univ
  have hS : #S = n := by simp [S]
  set μ_v : E := miniBatchAvg v S
  have hμ_def : μ_v = (n : ℝ)⁻¹ • ∑ i : Fin n, v i := by simp [μ_v, miniBatchAvg_def, S]
  have hchoose_pos : 0 < Nat.choose n b_g := Nat.choose_pos hb_le
  have hchoose_ne : (Nat.choose n b_g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hchoose_pos.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb_ne : (b_g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have havg_eq : (Nat.choose n b_g : ℝ)⁻¹ • ∑ B ∈ S.powersetCard b_g, miniBatchAvg v B = μ_v := by
    have h1 := miniBatchAvg_powersetCard_eq (S := S) hb_pos (hS.symm ▸ hb_le) v
    rwa [hS] at h1
  have hmean : ∑ B ∈ S.powersetCard b_g, miniBatchAvg v B = (Nat.choose n b_g : ℝ) • μ_v := by
    have h1 := congrArg ((Nat.choose n b_g : ℝ) • ·) havg_eq
    rwa [smul_inv_smul₀ hchoose_ne] at h1
  have hexp : ∑ B ∈ S.powersetCard b_g, ‖miniBatchAvg v B - μ_v‖ ^ 2 =
      (∑ B ∈ S.powersetCard b_g, ‖miniBatchAvg v B‖ ^ 2) -
        (Nat.choose n b_g : ℝ) * ‖μ_v‖ ^ 2 := by
    have hpt (B : Finset (Fin n)) :
        ‖miniBatchAvg v B - μ_v‖ ^ 2 =
          ‖miniBatchAvg v B‖ ^ 2 - 2 * ⟪miniBatchAvg v B, μ_v⟫_ℝ + ‖μ_v‖ ^ 2 := by
      rw [norm_sub_sq_real]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← sum_inner, hmean, real_inner_smul_left, real_inner_self_eq_norm_sq, Finset.sum_const,
      Finset.card_powersetCard, hS, nsmul_eq_mul]
    ring
  have hvar := inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq (S := S)
    hb_pos (hS.symm ▸ hb_le) (hS.symm ▸ hn) v
  rw [hS, sum_norm_sub_miniBatchAvg_sq_eq S v, hS, hexp] at hvar
  have hmul : (Nat.choose n b_g : ℝ)⁻¹ * ∑ B ∈ S.powersetCard b_g, ‖miniBatchAvg v B‖ ^ 2 =
      ((Nat.choose n b_g : ℝ)⁻¹ *
        ((∑ B ∈ S.powersetCard b_g, ‖miniBatchAvg v B‖ ^ 2) -
          (Nat.choose n b_g : ℝ) * ‖μ_v‖ ^ 2)) + ‖μ_v‖ ^ 2 := by
    field_simp [hchoose_ne]; ring
  change (Nat.choose n b_g : ℝ)⁻¹ * ∑ B ∈ S.powersetCard b_g, ‖miniBatchAvg v B‖ ^ 2 = _
  rw [hmul, hvar, ← hμ_def]
  field_simp [hn_ne, hb_ne, hn1_ne]; ring

/-- **Bochner expectation second-moment identity under `IsUniformFintype`** (`2 ≤ n`, `1 ≤ b_g`). -/
theorem integral_miniBatchAvg_norm_sq_permBatch_eq {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hn : 2 ≤ n)
    (hb_pos : 1 ≤ b_g) (e : Fin b_g ↪ Fin n) {π : Ω → Equiv.Perm (Fin n)}
    (hπ : IsUniformFintype π μ) (v : Fin n → E) :
    ∫ ω, ‖miniBatchAvg v (permBatch e (π ω))‖ ^ 2 ∂μ =
      ((n : ℝ) * ((b_g : ℝ) - 1)) / ((b_g : ℝ) * ((n : ℝ) - 1)) *
          ‖(n : ℝ)⁻¹ • ∑ i : Fin n, v i‖ ^ 2 +
        ((n : ℝ) - b_g) / ((b_g : ℝ) * ((n : ℝ) - 1)) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2) := by
  have hb_le : b_g ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  simpa only [smul_eq_mul] using
    (integral_permBatch_eq_avg_powersetCard e hπ (fun B ↦ ‖miniBatchAvg v B‖ ^ 2)).trans
      (by simpa only [smul_eq_mul] using miniBatchAvg_norm_sq_avg_eq hn hb_pos hb_le v)

end UnbiasedAndMoments

/-! ### 4. `A`-Norm and `P⁻¹`-Weighted Second-Moment Identities -/

section WeightedNormVariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For positive semidefinite `A : Matrix ι ι ℝ`, `Matrix.weightedNorm A x = ‖(CFC.sqrt A) x‖`. -/
theorem weightedNorm_eq_norm_sqrt {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (x : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm A x = ‖(CFC.sqrt A).toEuclideanLin x‖ := by
  have hsymm : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  exact Matrix.weightedNorm_eq_norm_toEuclideanLin
    (by rw [hsymm, CFC.sqrt_mul_sqrt_self A hA.nonneg]) x

/-- For positive definite `P : Matrix ι ι ℝ`,
`Matrix.weightedNorm P⁻¹ x = ‖(CFC.sqrt P)⁻¹ x‖`. -/
theorem weightedNorm_inv_eq_norm_inv_sqrt {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (x : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm P⁻¹ x = ‖((CFC.sqrt P)⁻¹).toEuclideanLin x‖ := by
  have hsymm : (CFC.sqrt P)ᵀ = CFC.sqrt P := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq
  have hfac : (CFC.sqrt P)⁻¹ᵀ * (CFC.sqrt P)⁻¹ = P⁻¹ := by
    rw [transpose_nonsing_inv, hsymm, ← Matrix.mul_inv_rev,
      CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  exact Matrix.weightedNorm_eq_norm_toEuclideanLin hfac x

/-- **`A`-norm second-moment identity for `b_g`-nice minibatch sampling** for any positive
semidefinite `A : Matrix ι ι ℝ` (`2 ≤ n`, `1 ≤ b_g ≤ n`). -/
theorem miniBatchAvg_weightedNorm_sq_avg_eq {n b_g : ℕ} {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hn : 2 ≤ n) (hb_pos : 1 ≤ b_g) (hb_le : b_g ≤ n) (v : Fin n → EuclideanSpace ℝ ι) :
    (Nat.choose n b_g : ℝ)⁻¹ *
        ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard b_g,
          Matrix.weightedNorm A (miniBatchAvg v B) ^ 2 =
      ((n : ℝ) * ((b_g : ℝ) - 1)) / ((b_g : ℝ) * ((n : ℝ) - 1)) *
          Matrix.weightedNorm A ((n : ℝ)⁻¹ • ∑ i : Fin n, v i) ^ 2 +
        ((n : ℝ) - b_g) / ((b_g : ℝ) * ((n : ℝ) - 1)) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, Matrix.weightedNorm A (v i) ^ 2) := by
  simp_rw [weightedNorm_eq_norm_sqrt hA, map_miniBatchAvg (CFC.sqrt A).toEuclideanLin,
    map_smul, map_sum]
  exact miniBatchAvg_norm_sq_avg_eq hn hb_pos hb_le fun i ↦ (CFC.sqrt A).toEuclideanLin (v i)

/-- **`P⁻¹`-weighted second-moment identity for `b_g`-nice minibatch sampling** for any positive
definite `P : Matrix ι ι ℝ` (`2 ≤ n`, `1 ≤ b_g ≤ n`). -/
theorem miniBatchAvg_weightedNorm_inv_sq_avg_eq {n b_g : ℕ} {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (hn : 2 ≤ n) (hb_pos : 1 ≤ b_g) (hb_le : b_g ≤ n) (v : Fin n → EuclideanSpace ℝ ι) :
    (Nat.choose n b_g : ℝ)⁻¹ *
        ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard b_g,
          Matrix.weightedNorm P⁻¹ (miniBatchAvg v B) ^ 2 =
      ((n : ℝ) * ((b_g : ℝ) - 1)) / ((b_g : ℝ) * ((n : ℝ) - 1)) *
          Matrix.weightedNorm P⁻¹ ((n : ℝ)⁻¹ • ∑ i : Fin n, v i) ^ 2 +
        ((n : ℝ) - b_g) / ((b_g : ℝ) * ((n : ℝ) - 1)) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, Matrix.weightedNorm P⁻¹ (v i) ^ 2) :=
  miniBatchAvg_weightedNorm_sq_avg_eq hP.inv.posSemidef hn hb_pos hb_le v

end WeightedNormVariance

/-! ### 5. Concrete `Fin 2` Non-Vacuity Witness -/

section Witnesses

/-- **Concrete `Fin 2` non-vacuity witness for `P⁻¹`-weighted minibatch sampling**: anisotropic
`P = diagonal ![1, 4]` (`P ≠ 1`) and non-constant `v : Fin 3 → EuclideanSpace ℝ (Fin 2)` with
`b_g = 2` (`1 < b_g < n`), verifying `P.PosDef`, strictly positive average squared `P⁻¹`-norm, and
the exact second-moment equality from `miniBatchAvg_weightedNorm_inv_sq_avg_eq`. -/
theorem minibatch_sampling_witness_fin_two :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      P.PosDef ∧ P ≠ 1 ∧ v 0 ≠ v 1 ∧
        0 < (Nat.choose 3 2 : ℝ)⁻¹ *
          ∑ B ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2,
            Matrix.weightedNorm P⁻¹ (miniBatchAvg v B) ^ 2 ∧
        (Nat.choose 3 2 : ℝ)⁻¹ *
            ∑ B ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2,
              Matrix.weightedNorm P⁻¹ (miniBatchAvg v B) ^ 2 =
          ((3 : ℝ) * ((2 : ℝ) - 1)) / ((2 : ℝ) * ((3 : ℝ) - 1)) *
              Matrix.weightedNorm P⁻¹ ((3 : ℝ)⁻¹ • ∑ i : Fin 3, v i) ^ 2 +
            ((3 : ℝ) - 2) / ((2 : ℝ) * ((3 : ℝ) - 1)) *
              ((3 : ℝ)⁻¹ * ∑ i : Fin 3, Matrix.weightedNorm P⁻¹ (v i) ^ 2) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 2, EuclideanSpace.single 0 1]
  have hP : P.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hP_ne : P ≠ 1 := fun h ↦ by have h11 := congrFun (congrFun h 1) 1; simp [P] at h11
  have hv_ne : v 0 ≠ v 1 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [v] at h0
  have heq := miniBatchAvg_weightedNorm_inv_sq_avg_eq (b_g := 2) hP
    (by decide) (by decide) (by decide) v
  have hv0_ne : v 0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [v] at h0
  have hv0_pos : 0 < Matrix.weightedNorm P⁻¹ (v 0) ^ 2 :=
    sq_pos_iff.mpr (mt (Matrix.weightedNorm_eq_zero_iff_of_posDef hP.inv).mp hv0_ne)
  have hsum_pos : 0 < ∑ i : Fin 3, Matrix.weightedNorm P⁻¹ (v i) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨0, Finset.mem_univ 0, hv0_pos⟩
  have hpos : 0 < (Nat.choose 3 2 : ℝ)⁻¹ *
      ∑ B ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2,
        Matrix.weightedNorm P⁻¹ (miniBatchAvg v B) ^ 2 := by
    rw [heq]; linarith [show 0 ≤ ((3 : ℝ) * ((2 : ℝ) - 1)) / ((2 : ℝ) * ((3 : ℝ) - 1)) *
      Matrix.weightedNorm P⁻¹ ((3 : ℝ)⁻¹ • ∑ i : Fin 3, v i) ^ 2 by positivity,
      show 0 < ((3 : ℝ) - 2) / ((2 : ℝ) * ((3 : ℝ) - 1)) *
        ((3 : ℝ)⁻¹ * ∑ i : Fin 3, Matrix.weightedNorm P⁻¹ (v i) ^ 2) by positivity]
  exact ⟨P, v, hP, hP_ne, hv_ne, hpos, heq⟩

end Witnesses

end Papers.arxiv_2309_02014

end

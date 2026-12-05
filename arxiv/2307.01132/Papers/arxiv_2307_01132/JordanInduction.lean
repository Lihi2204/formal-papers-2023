module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2307_01132.Basic
public import Papers.arxiv_2307_01132.JordanBlock
public import PaperLib.Probability.Distributions.CramerDecomposition

/-!
# Inductive Support Reduction for Jordan Blocks at Eigenvalue `-1`

This module formalizes Step 3 of Lemma 2.5 (`lem13`) and its sharpness converse from G.M. Feldman's
paper "On a characterization theorem in the space `ℝⁿ`" (`arXiv:2307.01132`, `main.tex:318-348`):

1. **Inductive support reduction (`lem13`)**: proves by induction on `n ≥ 2` that if
   `L₂ = ξ₁ + αₙ ξ₂` has symmetric conditional distribution given `L₁ = ξ₁ + ξ₂`, then shifts
   `τ₁ = τ₂` of the laws of `ξ₁, ξ₂` are supported in `ker(I + αₙ)` and preserve conditional
   symmetry.
2. **Sharpness converse**: proves that every probability distribution supported in `ker(I + αₙ)`
   and every shift pair `t₁ + αₙ t₂ = 0` yields symmetric conditional distribution of `L₂` given
   `L₁`.

## Main declarations

* `Papers.arxiv_2307_01132.exists_shift_supported_in_ker_jordanNegOneOp`: Lemma 2.5 (`lem13`).
* `Papers.arxiv_2307_01132.jordanNegOneOp_sharpness`: sharpness converse of Lemma 2.5.

## Source correspondence

Corresponds to `main.tex`:
* `lem13`, Step 3 (`main.tex:318-342`): `exists_shift_supported_in_ker_jordanNegOneOp`.
* `main.tex:343-348`: `jordanNegOneOp_sharpness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_01132

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

private lemma charFun_zero_prob {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] :
    charFun μ 0 = 1 := by
  simp [charFun_zero]

private lemma charFun_map_neg_eq_star {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) (y : E) :
    charFun (μ.map (-id)) y = starRingEnd ℂ (charFun μ y) := by
  have hneg : (-id : E → E) = Neg.neg := funext fun _ ↦ rfl
  rw [hneg, charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_apply, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [← Complex.exp_conj]; congr 1; simp [inner_neg_left]

private lemma charFun_map_of_inner_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (μ : Measure E) {T : E → F} (hT : Measurable T) {S : F → E}
    (hinner : ∀ (x : E) (w : F), ⟪T x, w⟫ = ⟪x, S w⟫) (w : F) :
    charFun (μ.map T) w = charFun μ (S w) := by
  rw [charFun_apply, integral_map hT.aemeasurable (by fun_prop), charFun_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [hinner x w]

private noncomputable def fin2IsoPiLp :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) where
  toFun y := WithLp.toLp 2 (EuclideanSpace.single 0 (y 0), EuclideanSpace.single 0 (y 1))
  invFun w := WithLp.toLp 2 ![(WithLp.ofLp w).1 0, (WithLp.ofLp w).2 0]
  map_add' _ _ := by apply WithLp.ofLp_injective 2; ext i <;> fin_cases i <;> simp
  map_smul' _ _ := by apply WithLp.ofLp_injective 2; ext i <;> fin_cases i <;> simp
  left_inv _ := by ext i; fin_cases i <;> simp
  right_inv _ := by apply WithLp.ofLp_injective 2; ext i <;> fin_cases i <;> simp
  norm_map' y := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.norm_single]

@[simp]
private lemma fin2IsoPiLp_apply (y : EuclideanSpace ℝ (Fin 2)) :
    fin2IsoPiLp y = WithLp.toLp 2 (EuclideanSpace.single 0 (y 0), EuclideanSpace.single 0 (y 1)) :=
  rfl

@[simp]
private lemma fin2IsoPiLp_symm_apply
    (w : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :
    fin2IsoPiLp.symm w = WithLp.toLp 2 ![(WithLp.ofLp w).1 0, (WithLp.ofLp w).2 0] :=
  rfl


section InductiveSupportReduction

private noncomputable def restrictInit (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun z := WithLp.toLp 2 fun i : Fin m ↦ z i.castSucc
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

private noncomputable def extendZero (m : ℕ) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun w := WithLp.toLp 2 fun i : Fin (m + 1) ↦
    if h : (i : ℕ) < m then w ⟨(i : ℕ), h⟩ else 0
  map_add' _ _ := by ext i; dsimp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    ext i; dsimp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

private lemma restrictInit_extendZero (m : ℕ) (w : EuclideanSpace ℝ (Fin m)) :
    restrictInit m (extendZero m w) = w := by
  ext i; simp [restrictInit, extendZero]

private lemma extendZero_restrictInit_of_last_eq_zero (m : ℕ)
    (z : EuclideanSpace ℝ (Fin (m + 1))) (hz : z ⟨m, Nat.lt_succ_self m⟩ = 0) :
    extendZero m (restrictInit m z) = z := by
  ext i
  simp only [extendZero, restrictInit, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hi
  · rfl
  · have him : i = ⟨m, Nat.lt_succ_self m⟩ := by
      ext; have := i.isLt; dsimp; omega
    rw [him, hz]

private lemma inner_restrictInit_eq_inner_extendZero (m : ℕ)
    (z : EuclideanSpace ℝ (Fin (m + 1))) (w : EuclideanSpace ℝ (Fin m)) :
    ⟪restrictInit m z, w⟫ = ⟪z, extendZero m w⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_castSucc]
  have hlast : (extendZero m w) (Fin.last m) * z (Fin.last m) = 0 := by simp [extendZero]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [restrictInit, extendZero]

private lemma jordanNegOneOp_extendZero (m : ℕ) (w : EuclideanSpace ℝ (Fin m)) :
    jordanNegOneOp (m + 1) (extendZero m w) = extendZero m (jordanNegOneOp m w) := by
  ext i
  have hi : (i : ℕ) < m + 1 := i.isLt
  simp only [jordanNegOneOp_apply, extendZero, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> try { exfalso; omega }
  · rfl
  · simp
  · simp

private noncomputable def projLast2 (m : ℕ) (hm : 2 ≤ m) :
    EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) where
  toFun z := WithLp.toLp 2
    (EuclideanSpace.single 0 (z ⟨m - 1, by omega⟩),
      EuclideanSpace.single 0 (z ⟨m, by omega⟩))
  map_add' x y := by
    apply WithLp.ofLp_injective 2; ext i <;> fin_cases i <;> simp
  map_smul' r x := by
    apply WithLp.ofLp_injective 2; ext i <;> fin_cases i <;> simp

private noncomputable def embedLast2 (m : ℕ) (hm : 2 ≤ m) :
    WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) where
  toFun w :=
    have _ := hm
    EuclideanSpace.single ⟨m - 1, Nat.lt_succ_of_le (Nat.sub_le m 1)⟩ ((WithLp.ofLp w).1 0) +
      EuclideanSpace.single ⟨m, Nat.lt_succ_self m⟩ ((WithLp.ofLp w).2 0)
  map_add' x y := by
    ext i
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, PiLp.add_apply, PiLp.single_apply]
    split_ifs <;> ring
  map_smul' r x := by
    ext i
    simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, PiLp.add_apply,
      PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private lemma inner_projLast2_eq_inner_embedLast2 (m : ℕ) (hm : 2 ≤ m)
    (z : EuclideanSpace ℝ (Fin (m + 1)))
    (w : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :
    ⟪projLast2 m hm z, w⟫ = ⟪z, embedLast2 m hm w⟫ := by
  dsimp only [projLast2, embedLast2, LinearMap.coe_mk, AddHom.coe_mk]
  rw [WithLp.prod_inner_apply, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left, inner_add_right, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right]
  simp; ring

private lemma embedLast2_apply_eq (m : ℕ) (hm : 2 ≤ m) (x₁ x₂ : ℝ) (i : Fin (m + 1)) :
    (embedLast2 m hm (WithLp.toLp 2 (EuclideanSpace.single 0 x₁,
      EuclideanSpace.single 0 x₂))) i =
    (if (i : ℕ) = m - 1 then x₁ else 0) + (if (i : ℕ) = m then x₂ else 0) := by
  dsimp only [embedLast2, LinearMap.coe_mk, AddHom.coe_mk]
  simp [PiLp.single_apply, Fin.ext_iff]

private lemma embedLast2_adjoint_jordanNegOneOp (m : ℕ) (hm : 2 ≤ m) (v₁ v₂ : ℝ) :
    LinearMap.adjoint (jordanNegOneOp (m + 1))
        (embedLast2 m hm (WithLp.toLp 2 (EuclideanSpace.single 0 v₁,
          EuclideanSpace.single 0 v₂))) =
      embedLast2 m hm (WithLp.toLp 2 (EuclideanSpace.single 0 (-v₁),
        EuclideanSpace.single 0 (v₁ - v₂))) := by
  ext i
  have hi : (i : ℕ) < m + 1 := i.isLt
  simp only [adjoint_jordanNegOneOp_apply, embedLast2_apply_eq]
  split_ifs <;> try { exfalso; omega }
  all_goals ring

private lemma jordanNegOneOp_shiftLast2 (m : ℕ) (hm : 2 ≤ m) (x : ℝ) :
    (EuclideanSpace.single ⟨m - 1, by omega⟩ x + EuclideanSpace.single ⟨m, by omega⟩ (-x)) +
      jordanNegOneOp (m + 1) (EuclideanSpace.single ⟨m, by omega⟩ (-x)) = 0 := by
  ext i
  simp only [PiLp.add_apply, jordanNegOneOp_apply, PiLp.zero_apply, PiLp.single_apply]
  split_ifs with h1 h2 h3 h4 h5 <;>
    try { exfalso; simp only [Fin.ext_iff] at *; omega }
  all_goals ring

private lemma exists_shift_supported_in_ker_jordanNegOneOp_measure :
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n)))
      [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      SatisfiesHeydeEq (jordanNegOneOp n) μ₁ μ₂ →
      ∃ (t₁ t₂ : EuclideanSpace ℝ (Fin n)) (τ : Measure (EuclideanSpace ℝ (Fin n))),
        IsProbabilityMeasure τ ∧
        μ₁ ∗ Measure.dirac t₁ = τ ∧
        μ₂ ∗ Measure.dirac t₂ = τ ∧
        τ ((LinearMap.ker
          ((LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) +
            jordanNegOneOp n) : Set (EuclideanSpace ℝ (Fin n)))ᶜ) = 0 ∧
        SatisfiesHeydeEq (jordanNegOneOp n) τ τ := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
      intro μ₁ μ₂ _ _ hheyde
      let ρ₁ := μ₁.map fin2IsoPiLp; let ρ₂ := μ₂.map fin2IsoPiLp
      have _ : IsProbabilityMeasure ρ₁ := inferInstance
      have _ : IsProbabilityMeasure ρ₂ := inferInstance
      have hchar_ρ : ∀ (μ : Measure (EuclideanSpace ℝ (Fin 2)))
          (w : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))),
          charFun (μ.map fin2IsoPiLp) w = charFun μ (fin2IsoPiLp.symm w) := fun μ w ↦
        charFun_map_of_inner_eq μ (by fun_prop)
          (fun y z ↦ by rw [← fin2IsoPiLp.symm.inner_map_map, fin2IsoPiLp.symm_apply_apply]) w
      have hρ_heq : TwoVarJordanEq ρ₁ ρ₂ := by
        intro u₁ v₁ u₂ v₂
        dsimp [ρ₁, ρ₂]; rw [hchar_ρ, hchar_ρ, hchar_ρ, hchar_ρ]
        let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u₁, u₂]
        let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![v₁, v₂]
        have h1 : fin2IsoPiLp.symm (WithLp.toLp 2 (EuclideanSpace.single 0 (u₁ + v₁),
            EuclideanSpace.single 0 (u₂ + v₂))) = u + v := by ext i; fin_cases i <;> simp [u, v]
        have h2 : fin2IsoPiLp.symm (WithLp.toLp 2 (EuclideanSpace.single 0 (u₁ - v₁),
            EuclideanSpace.single 0 (u₂ + v₁ - v₂))) =
            u + LinearMap.adjoint (jordanNegOneOp 2) v := by
          ext i; fin_cases i <;>
            simp [u, v, adjoint_jordanNegOneOp_apply, sub_eq_add_neg, add_assoc]
        have h3 : fin2IsoPiLp.symm (WithLp.toLp 2 (EuclideanSpace.single 0 (u₁ - v₁),
            EuclideanSpace.single 0 (u₂ - v₂))) = u - v := by
          ext i; fin_cases i <;> simp [u, v, sub_eq_add_neg]
        have h4 : fin2IsoPiLp.symm (WithLp.toLp 2 (EuclideanSpace.single 0 (u₁ + v₁),
            EuclideanSpace.single 0 (u₂ - v₁ + v₂))) =
            u - LinearMap.adjoint (jordanNegOneOp 2) v := by
          ext i; fin_cases i <;> simp [u, v, adjoint_jordanNegOneOp_apply]; ring
        rw [h1, h2, h3, h4]; exact hheyde u v
      obtain ⟨x, hx⟩ := twoVarJordan_charFun_second_axis ρ₁ ρ₂ hρ_heq
      let t₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, -x]
      let t₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -x]
      have ht : t₁ + jordanNegOneOp 2 t₂ = 0 := by
        ext i; fin_cases i <;> simp [t₁, t₂, jordanNegOneOp_apply]
      let τ₁ := μ₁ ∗ Measure.dirac t₁; let τ₂ := μ₂ ∗ Measure.dirac t₂
      have _ : IsProbabilityMeasure τ₁ := inferInstance
      have _ : IsProbabilityMeasure τ₂ := inferInstance
      have hτ_heq : SatisfiesHeydeEq (jordanNegOneOp 2) τ₁ τ₂ :=
        (satisfiesHeydeEq_conv_dirac_iff (jordanNegOneOp 2) μ₁ μ₂ ht).mpr hheyde
      let K := LinearMap.ker
        ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) +
          jordanNegOneOp 2)
      have hK_orth_char : ∀ y ∈ Kᗮ, charFun τ₁ y = 1 ∧ charFun τ₂ y = 1 := by
        intro y hy
        have hy0 : y 0 = 0 := by
          have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ K := by
            dsimp [K]; rw [ker_one_add_jordanNegOneOp 2 (by omega)]
            exact Submodule.subset_span (Set.mem_singleton _)
          simpa [EuclideanSpace.inner_single_left] using
            Submodule.inner_right_of_mem_orthogonal hmem hy
        have hy_eq : y = fin2IsoPiLp.symm (WithLp.toLp 2 (0, EuclideanSpace.single 0 (y 1))) := by
          ext i; fin_cases i <;> simp [hy0]
        have hcf1 := (hx (y 1)).1; have hcf2 := (hx (y 1)).2
        dsimp [ρ₁, ρ₂] at hcf1 hcf2; rw [hchar_ρ, ← hy_eq] at hcf1 hcf2
        have hin1 : ⟪t₁, y⟫ = (-x) * y 1 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
          simp [t₁, hy0, mul_comm]
        have hin2 : ⟪t₂, y⟫ = (-x) * y 1 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
          simp [t₂, hy0, mul_comm]
        refine ⟨?_, ?_⟩
        · dsimp [τ₁]; rw [charFun_conv, charFun_dirac, hcf1, hin1, ← Complex.exp_add]
          convert Complex.exp_zero using 2; push_cast; ring
        · dsimp [τ₂]; rw [charFun_conv, charFun_dirac, hcf2, hin2, ← Complex.exp_add]
          convert Complex.exp_zero using 2; push_cast; ring
      have hτ₁_supp : τ₁ (K : Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 0 :=
        (MeasureTheory.measure_compl_submodule_eq_zero_iff_charFun_eq_one τ₁ K).mpr
          fun y hy ↦ (hK_orth_char y hy).1
      have hτ₂_supp : τ₂ (K : Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 0 :=
        (MeasureTheory.measure_compl_submodule_eq_zero_iff_charFun_eq_one τ₂ K).mpr
          fun y hy ↦ (hK_orth_char y hy).2
      have hτ_eq : τ₁ = τ₂ := by
        apply Measure.ext_of_charFun; ext y
        have hproj : ∀ (τ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure τ],
            τ (K : Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 0 →
            ∀ w : EuclideanSpace ℝ (Fin 2),
              charFun τ w = charFun τ (WithLp.toLp 2 ![w 0, 0]) := fun τ _ hsupp w ↦ by
          have hae : ∀ᵐ z ∂τ, z ∈ K := by rwa [ae_iff]
          rw [charFun_apply, charFun_apply]; refine integral_congr_ae ?_
          filter_upwards [hae] with z hz
          have hz1 : z 1 = 0 :=
            (mem_ker_one_add_jordanNegOneOp_iff (by omega) z).mp hz 1 (by decide)
          congr 3; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, hz1]
        have hc := hτ_heq (WithLp.toLp 2 ![y 0 / 2, 0]) (WithLp.toLp 2 ![y 0 / 2, 0])
        have h1 : WithLp.toLp 2 ![y 0 / 2, 0] + WithLp.toLp 2 ![y 0 / 2, 0] =
            WithLp.toLp 2 ![y 0, 0] := by ext i; fin_cases i <;> simp [add_halves]
        have h3 : WithLp.toLp 2 ![y 0 / 2, 0] +
            LinearMap.adjoint (jordanNegOneOp 2) (WithLp.toLp 2 ![y 0 / 2, 0]) ∈ Kᗮ := by
          rw [Submodule.mem_orthogonal]; intro z hz
          have hz1 : z 1 = 0 :=
            (mem_ker_one_add_jordanNegOneOp_iff (by omega) z).mp hz 1 (by decide)
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, hz1,
            adjoint_jordanNegOneOp_apply]
        have h4 : WithLp.toLp 2 ![y 0 / 2, 0] -
            LinearMap.adjoint (jordanNegOneOp 2) (WithLp.toLp 2 ![y 0 / 2, 0]) =
            WithLp.toLp 2 ![y 0, -(y 0 / 2)] := by
          ext i; fin_cases i <;> simp [adjoint_jordanNegOneOp_apply, add_halves]
        rw [h1, sub_self, h4, charFun_zero_prob, (hK_orth_char _ h3).2, mul_one, one_mul] at hc
        rw [hproj τ₁ hτ₁_supp y, hproj τ₂ hτ₂_supp y, hc,
          hproj τ₂ hτ₂_supp (WithLp.toLp 2 ![y 0, -(y 0 / 2)])]; rfl
      refine ⟨t₁, t₂, τ₁, inferInstance, rfl, hτ_eq.symm, hτ₁_supp, ?_⟩
      nth_rw 2 [hτ_eq]; exact hτ_heq
  | succ m hm ih =>
      intro μ₁ μ₂ _ _ hheyde
      have hmeas_proj : Measurable (projLast2 m hm) :=
        (projLast2 m hm).continuous_of_finiteDimensional.measurable
      have hmeas_res : Measurable (restrictInit m) :=
        (restrictInit m).continuous_of_finiteDimensional.measurable
      have hmeas_ext : Measurable (extendZero m) :=
        (extendZero m).continuous_of_finiteDimensional.measurable
      have hchar_last2 : ∀ (μ : Measure (EuclideanSpace ℝ (Fin (m + 1))))
          (w : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))),
          charFun (μ.map (projLast2 m hm)) w = charFun μ (embedLast2 m hm w) := fun μ w ↦
        charFun_map_of_inner_eq μ hmeas_proj (inner_projLast2_eq_inner_embedLast2 m hm) w
      have _ : IsProbabilityMeasure (μ₁.map (projLast2 m hm)) :=
        ⟨by rw [Measure.map_apply hmeas_proj MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have _ : IsProbabilityMeasure (μ₂.map (projLast2 m hm)) :=
        ⟨by rw [Measure.map_apply hmeas_proj MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have hlast2_heq : TwoVarJordanEq (μ₁.map (projLast2 m hm)) (μ₂.map (projLast2 m hm)) := by
        intro u₁ v₁ u₂ v₂
        rw [hchar_last2, hchar_last2, hchar_last2, hchar_last2]
        let u := embedLast2 m hm (WithLp.toLp 2
          (EuclideanSpace.single 0 u₁, EuclideanSpace.single 0 u₂))
        let v := embedLast2 m hm (WithLp.toLp 2
          (EuclideanSpace.single 0 v₁, EuclideanSpace.single 0 v₂))
        have h1 : embedLast2 m hm (WithLp.toLp 2 (EuclideanSpace.single 0 (u₁ + v₁),
            EuclideanSpace.single 0 (u₂ + v₂))) = u + v := by
          rw [← map_add]; congr 1; apply WithLp.ofLp_injective 2; ext i <;> fin_cases i <;> simp
        have h3 : embedLast2 m hm (WithLp.toLp 2 (EuclideanSpace.single 0 (u₁ - v₁),
            EuclideanSpace.single 0 (u₂ - v₂))) = u - v := by
          rw [← map_sub]; congr 1
          apply WithLp.ofLp_injective 2; ext i <;> fin_cases i <;> simp [sub_eq_add_neg]
        have h2 : embedLast2 m hm (WithLp.toLp 2 (EuclideanSpace.single 0 (u₁ - v₁),
            EuclideanSpace.single 0 (u₂ + v₁ - v₂))) =
            u + LinearMap.adjoint (jordanNegOneOp (m + 1)) v := by
          dsimp only [u, v]; rw [embedLast2_adjoint_jordanNegOneOp m hm v₁ v₂, ← map_add]
          congr 1; apply WithLp.ofLp_injective 2; ext i <;> fin_cases i <;> simp <;> ring
        have h4 : embedLast2 m hm (WithLp.toLp 2 (EuclideanSpace.single 0 (u₁ + v₁),
            EuclideanSpace.single 0 (u₂ - v₁ + v₂))) =
            u - LinearMap.adjoint (jordanNegOneOp (m + 1)) v := by
          dsimp only [u, v]; rw [embedLast2_adjoint_jordanNegOneOp m hm v₁ v₂, ← map_sub]
          congr 1; apply WithLp.ofLp_injective 2
          ext i
          · fin_cases i; simp
          · fin_cases i
            rw [WithLp.ofLp_sub, Prod.snd_sub, WithLp.ofLp_sub]
            simp; ring
        rw [h1, h2, h3, h4]; exact hheyde u v
      obtain ⟨x, hx⟩ := twoVarJordan_charFun_second_axis
        (μ₁.map (projLast2 m hm)) (μ₂.map (projLast2 m hm)) hlast2_heq
      have hchar_last : ∀ y_last : ℝ,
          charFun μ₁ (EuclideanSpace.single ⟨m, by omega⟩ y_last) =
            Complex.exp ((x : ℂ) * (y_last : ℂ) * I) ∧
          charFun μ₂ (EuclideanSpace.single ⟨m, by omega⟩ y_last) =
            Complex.exp ((x : ℂ) * (y_last : ℂ) * I) := fun y_last ↦ by
        have hc1 := (hx y_last).1; have hc2 := (hx y_last).2
        rw [hchar_last2] at hc1 hc2
        have h0s : (0 : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 0 := by
          ext k; fin_cases k; simp
        have hemb : embedLast2 m hm (WithLp.toLp 2 (0, EuclideanSpace.single 0 y_last)) =
            EuclideanSpace.single ⟨m, by omega⟩ y_last := by
          rw [h0s]; ext i; simp [embedLast2_apply_eq, PiLp.single_apply, Fin.ext_iff]
        rw [hemb] at hc1 hc2; exact ⟨hc1, hc2⟩
      let s₁ : EuclideanSpace ℝ (Fin (m + 1)) :=
        EuclideanSpace.single ⟨m - 1, by omega⟩ x + EuclideanSpace.single ⟨m, by omega⟩ (-x)
      let s₂ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single ⟨m, by omega⟩ (-x)
      have hs : s₁ + jordanNegOneOp (m + 1) s₂ = 0 := jordanNegOneOp_shiftLast2 m hm x
      let μ₁' := μ₁ ∗ Measure.dirac s₁; let μ₂' := μ₂ ∗ Measure.dirac s₂
      have _ : IsProbabilityMeasure μ₁' := inferInstance
      have _ : IsProbabilityMeasure μ₂' := inferInstance
      have hμ'_heq : SatisfiesHeydeEq (jordanNegOneOp (m + 1)) μ₁' μ₂' :=
        (satisfiesHeydeEq_conv_dirac_iff (jordanNegOneOp (m + 1)) μ₁ μ₂ hs).mpr hheyde
      let L : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) :=
        Submodule.span ℝ {EuclideanSpace.single ⟨m, Nat.lt_succ_self m⟩ (1 : ℝ)}
      have hL_char : ∀ y ∈ L, charFun μ₁' y = 1 ∧ charFun μ₂' y = 1 := by
        intro y hy; rw [Submodule.mem_span_singleton] at hy; obtain ⟨c, rfl⟩ := hy
        have hsmul : c • EuclideanSpace.single (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) (1 : ℝ) =
            EuclideanSpace.single (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) c := by ext i; simp
        rw [hsmul]
        have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ ⟨m - 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        have hin1 : ⟪s₁, EuclideanSpace.single ⟨m, Nat.lt_succ_self m⟩ c⟫ = (-x) * c := by
          dsimp [s₁]; rw [inner_add_left, EuclideanSpace.inner_single_right,
            EuclideanSpace.inner_single_right]; simp [hne.symm, mul_comm]
        have hin2 : ⟪s₂, EuclideanSpace.single ⟨m, Nat.lt_succ_self m⟩ c⟫ = (-x) * c := by
          dsimp [s₂]; rw [EuclideanSpace.inner_single_right]; simp [mul_comm]
        refine ⟨?_, ?_⟩
        · dsimp [μ₁']; rw [charFun_conv, charFun_dirac, (hchar_last c).1, hin1, ← Complex.exp_add]
          convert Complex.exp_zero using 2; push_cast; ring
        · dsimp [μ₂']; rw [charFun_conv, charFun_dirac, (hchar_last c).2, hin2, ← Complex.exp_add]
          convert Complex.exp_zero using 2; push_cast; ring
      have hμ₁'_supp : μ₁' (Lᗮ : Set (EuclideanSpace ℝ (Fin (m + 1))))ᶜ = 0 := by
        rw [MeasureTheory.measure_compl_submodule_eq_zero_iff_charFun_eq_one μ₁' Lᗮ,
          Submodule.orthogonal_orthogonal]; exact fun y hy ↦ (hL_char y hy).1
      have hμ₂'_supp : μ₂' (Lᗮ : Set (EuclideanSpace ℝ (Fin (m + 1))))ᶜ = 0 := by
        rw [MeasureTheory.measure_compl_submodule_eq_zero_iff_charFun_eq_one μ₂' Lᗮ,
          Submodule.orthogonal_orthogonal]; exact fun y hy ↦ (hL_char y hy).2
      have hlast_zero : ∀ z ∈ Lᗮ, z ⟨m, Nat.lt_succ_self m⟩ = 0 := fun z hz ↦ by
        have hmem : EuclideanSpace.single ⟨m, Nat.lt_succ_self m⟩ (1 : ℝ) ∈ L :=
          Submodule.subset_span (Set.mem_singleton _)
        simpa [EuclideanSpace.inner_single_left] using
          Submodule.inner_right_of_mem_orthogonal hmem hz
      let ρ₁ := μ₁'.map (restrictInit m); let ρ₂ := μ₂'.map (restrictInit m)
      have _ : IsProbabilityMeasure ρ₁ :=
        ⟨by rw [Measure.map_apply hmeas_res MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have _ : IsProbabilityMeasure ρ₂ :=
        ⟨by rw [Measure.map_apply hmeas_res MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have hchar_ρ_ext : ∀ (μ : Measure (EuclideanSpace ℝ (Fin (m + 1))))
          (w : EuclideanSpace ℝ (Fin m)),
          charFun (μ.map (restrictInit m)) w = charFun μ (extendZero m w) := fun μ w ↦
        charFun_map_of_inner_eq μ hmeas_res (inner_restrictInit_eq_inner_extendZero m) w
      have hchar_ρ_adj : ∀ (μ : Measure (EuclideanSpace ℝ (Fin (m + 1)))) [IsProbabilityMeasure μ],
          μ (Lᗮ : Set (EuclideanSpace ℝ (Fin (m + 1))))ᶜ = 0 →
          ∀ u v : EuclideanSpace ℝ (Fin m),
            charFun (μ.map (restrictInit m)) (u + LinearMap.adjoint (jordanNegOneOp m) v) =
              charFun μ (extendZero m u +
                LinearMap.adjoint (jordanNegOneOp (m + 1)) (extendZero m v)) := by
        intro μ _ hsupp u v; have hae : ∀ᵐ z ∂μ, z ∈ Lᗮ := by rwa [ae_iff]
        rw [charFun_apply, integral_map hmeas_res.aemeasurable (by fun_prop), charFun_apply]
        refine integral_congr_ae ?_; filter_upwards [hae] with z hz
        have hz_ext := extendZero_restrictInit_of_last_eq_zero m z (hlast_zero z hz)
        congr 3
        calc ⟪restrictInit m z, u + LinearMap.adjoint (jordanNegOneOp m) v⟫
          _ = ⟪restrictInit m z, u⟫ + ⟪jordanNegOneOp m (restrictInit m z), v⟫ := by
              rw [inner_add_right, LinearMap.adjoint_inner_right]
          _ = ⟪extendZero m (restrictInit m z), extendZero m u⟫ +
                ⟪extendZero m (jordanNegOneOp m (restrictInit m z)), extendZero m v⟫ := by
              rw [← inner_restrictInit_eq_inner_extendZero, restrictInit_extendZero,
                ← inner_restrictInit_eq_inner_extendZero, restrictInit_extendZero]
          _ = ⟪z, extendZero m u⟫ + ⟪jordanNegOneOp (m + 1) z, extendZero m v⟫ := by
              rw [← jordanNegOneOp_extendZero, hz_ext]
          _ = ⟪z, extendZero m u +
                LinearMap.adjoint (jordanNegOneOp (m + 1)) (extendZero m v)⟫ := by
              rw [inner_add_right, LinearMap.adjoint_inner_right]
      have hchar_ρ_sub_adj :
          ∀ (μ : Measure (EuclideanSpace ℝ (Fin (m + 1)))) [IsProbabilityMeasure μ],
            μ (Lᗮ : Set (EuclideanSpace ℝ (Fin (m + 1))))ᶜ = 0 →
            ∀ u v : EuclideanSpace ℝ (Fin m),
              charFun (μ.map (restrictInit m)) (u - LinearMap.adjoint (jordanNegOneOp m) v) =
                charFun μ (extendZero m u -
                  LinearMap.adjoint (jordanNegOneOp (m + 1)) (extendZero m v)) :=
        fun μ _ hsupp u v ↦ by
          simpa [sub_eq_add_neg, map_neg] using hchar_ρ_adj μ hsupp u (-v)
      have hρ_heq : SatisfiesHeydeEq (jordanNegOneOp m) ρ₁ ρ₂ := by
        rw [satisfiesHeydeEq_iff]; intro u v; dsimp [ρ₁, ρ₂]
        rw [hchar_ρ_ext μ₁' (u + v), hchar_ρ_adj μ₂' hμ₂'_supp u v,
          hchar_ρ_ext μ₁' (u - v), hchar_ρ_sub_adj μ₂' hμ₂'_supp u v, map_add, map_sub]
        exact hμ'_heq (extendZero m u) (extendZero m v)
      obtain ⟨r₁, r₂, τ₀, hτ₀_prob, hτ₀_1, hτ₀_2, hτ₀_supp, hτ₀_heq⟩ := ih ρ₁ ρ₂ hρ_heq
      have hμ'_back : ∀ (μ : Measure (EuclideanSpace ℝ (Fin (m + 1)))) [IsProbabilityMeasure μ],
          μ (Lᗮ : Set (EuclideanSpace ℝ (Fin (m + 1))))ᶜ = 0 →
          (μ.map (restrictInit m)).map (extendZero m) = μ := fun μ _ hsupp ↦ by
        rw [Measure.map_map hmeas_ext hmeas_res]
        have hae : (extendZero m ∘ restrictInit m) =ᵐ[μ] id := by
          have haeL : ∀ᵐ z ∂μ, z ∈ Lᗮ := by rwa [ae_iff]
          filter_upwards [haeL] with z hz
          exact extendZero_restrictInit_of_last_eq_zero m z (hlast_zero z hz)
        rw [Measure.map_congr hae, Measure.map_id]
      let τ : Measure (EuclideanSpace ℝ (Fin (m + 1))) := τ₀.map (extendZero m)
      have _ : IsProbabilityMeasure τ :=
        ⟨by rw [Measure.map_apply hmeas_ext MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have hcf_lift : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin m)))
          (z : EuclideanSpace ℝ (Fin (m + 1))),
          charFun (ρ.map (extendZero m)) z = charFun ρ (restrictInit m z) := fun ρ z ↦
        charFun_map_of_inner_eq ρ hmeas_ext
          (fun w y ↦ by rw [real_inner_comm y (extendZero m w),
            ← inner_restrictInit_eq_inner_extendZero, real_inner_comm w (restrictInit m y)]) z
      have hconv_lift : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure ρ]
          (r : EuclideanSpace ℝ (Fin m)),
          (ρ.map (extendZero m)) ∗ Measure.dirac (extendZero m r) =
            (ρ ∗ Measure.dirac r).map (extendZero m) := fun ρ _ r ↦ by
        apply Measure.ext_of_charFun; ext z
        rw [charFun_conv, charFun_dirac, hcf_lift, hcf_lift, charFun_conv, charFun_dirac]
        congr 3; rw [real_inner_comm z (extendZero m r),
          ← inner_restrictInit_eq_inner_extendZero, real_inner_comm r (restrictInit m z)]
      have hconv_dirac_add : ∀ (μ : Measure (EuclideanSpace ℝ (Fin (m + 1))))
          [IsProbabilityMeasure μ] (a b : EuclideanSpace ℝ (Fin (m + 1))),
          μ ∗ Measure.dirac (a + b) = (μ ∗ Measure.dirac a) ∗ Measure.dirac b := fun μ _ a b ↦ by
        apply Measure.ext_of_charFun; ext z
        rw [charFun_conv, charFun_dirac, charFun_conv, charFun_conv, charFun_dirac, charFun_dirac]
        simp only [inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]; ring
      refine ⟨s₁ + extendZero m r₁, s₂ + extendZero m r₂, τ, inferInstance, ?_, ?_, ?_, ?_⟩
      · rw [hconv_dirac_add]; change μ₁' ∗ Measure.dirac (extendZero m r₁) = τ
        rw [← hμ'_back μ₁' hμ₁'_supp, hconv_lift ρ₁ r₁, hτ₀_1]
      · rw [hconv_dirac_add]; change μ₂' ∗ Measure.dirac (extendZero m r₂) = τ
        rw [← hμ'_back μ₂' hμ₂'_supp, hconv_lift ρ₂ r₂, hτ₀_2]
      · let Km := LinearMap.ker
          ((LinearMap.id : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) +
            jordanNegOneOp m)
        let Km1 := LinearMap.ker
          ((LinearMap.id : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) +
            jordanNegOneOp (m + 1))
        dsimp [τ]; rw [Measure.map_apply hmeas_ext
          (Submodule.isClosed_of_finiteDimensional Km1).measurableSet.compl]
        refine measure_mono_null (t := (Km : Set _)ᶜ) (fun w hw hmem ↦ hw ?_) hτ₀_supp
        change w ∈ Km at hmem
        change extendZero m w ∈ Km1
        rw [LinearMap.mem_ker] at hmem ⊢
        simp only [LinearMap.add_apply, LinearMap.id_coe, id_eq] at hmem ⊢
        rw [jordanNegOneOp_extendZero, ← map_add, hmem, map_zero]
      · rw [satisfiesHeydeEq_iff]; intro u v
        have hadj_restrict : ∀ z : EuclideanSpace ℝ (Fin (m + 1)),
            restrictInit m (LinearMap.adjoint (jordanNegOneOp (m + 1)) z) =
              LinearMap.adjoint (jordanNegOneOp m) (restrictInit m z) := fun z ↦ by
          ext i; simp only [restrictInit, LinearMap.coe_mk, AddHom.coe_mk,
            adjoint_jordanNegOneOp_apply, Fin.val_castSucc]; split_ifs <;> rfl
        rw [hcf_lift τ₀ (u + v), hcf_lift τ₀ (u + LinearMap.adjoint (jordanNegOneOp (m + 1)) v),
          hcf_lift τ₀ (u - v), hcf_lift τ₀ (u - LinearMap.adjoint (jordanNegOneOp (m + 1)) v),
          map_add, map_add, map_sub, map_sub, hadj_restrict v]
        exact hτ₀_heq (restrictInit m u) (restrictInit m v)

/-- **Lemma 2.5 (`lem13`, `main.tex:213-342`).** Let `αₙ = jordanNegOneOp n` (`n ≥ 2`), and let
`ξ₁, ξ₂` be independent `EuclideanSpace ℝ (Fin n)`-valued random vectors such that the regular
conditional distribution of `L₂ = ξ₁ + αₙ ξ₂` given `L₁ = ξ₁ + ξ₂` is symmetric. Then there
exist deterministic shifts `t₁, t₂` and a probability measure `τ` supported in `ker(I + αₙ)` such
that `(P.map ξ₁) ∗ dirac t₁ = τ`, `(P.map ξ₂) ∗ dirac t₂ = τ`, and for any independent random
vectors `η₁, η₂` with distribution `τ`, the conditional distribution of `η₁ + αₙ η₂` given
`η₁ + η₂` is symmetric. -/
theorem exists_shift_supported_in_ker_jordanNegOneOp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n)
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ (Fin n)} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P)
    (hsymm : IsCondDistribSymmetric (fun ω ↦ ξ₁ ω + jordanNegOneOp n (ξ₂ ω))
      (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    ∃ (t₁ t₂ : EuclideanSpace ℝ (Fin n)) (τ : Measure (EuclideanSpace ℝ (Fin n))),
      IsProbabilityMeasure τ ∧
      (P.map ξ₁) ∗ Measure.dirac t₁ = τ ∧
      (P.map ξ₂) ∗ Measure.dirac t₂ = τ ∧
      τ ((LinearMap.ker ((LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) +
        jordanNegOneOp n) : Set (EuclideanSpace ℝ (Fin n)))ᶜ) = 0 ∧
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {η₁ η₂ : Ω' → EuclideanSpace ℝ (Fin n)},
        Measurable η₁ → Measurable η₂ → IndepFun η₁ η₂ P' →
        P'.map η₁ = τ → P'.map η₂ = τ →
        IsCondDistribSymmetric (fun ω ↦ η₁ ω + jordanNegOneOp n (η₂ ω))
          (fun ω ↦ η₁ ω + η₂ ω) P' := by
  have hheyde : SatisfiesHeydeEq (jordanNegOneOp n) (P.map ξ₁) (P.map ξ₂) := by
    have h := (isCondDistribSymmetric_iff_satisfiesHeydeEq (jordanNegOneEquiv n) hξ₁ hξ₂ hind).mp
      hsymm
    rwa [jordanNegOneEquiv_toLinearMap] at h
  have _ : IsProbabilityMeasure (P.map ξ₁) :=
    ⟨by rw [Measure.map_apply hξ₁ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure (P.map ξ₂) :=
    ⟨by rw [Measure.map_apply hξ₂ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨t₁, t₂, τ, hτ_prob, ht₁, ht₂, hsupp, hτ_heq⟩ :=
    exists_shift_supported_in_ker_jordanNegOneOp_measure n hn (P.map ξ₁) (P.map ξ₂) hheyde
  refine ⟨t₁, t₂, τ, hτ_prob, ht₁, ht₂, hsupp, ?_⟩
  intro Ω' _ P' _ η₁ η₂ hη₁ hη₂ hind' hmap₁ hmap₂
  change IsCondDistribSymmetric (fun ω ↦ η₁ ω + jordanNegOneEquiv n (η₂ ω))
    (fun ω ↦ η₁ ω + η₂ ω) P'
  rw [isCondDistribSymmetric_iff_satisfiesHeydeEq (jordanNegOneEquiv n) hη₁ hη₂ hind',
    jordanNegOneEquiv_toLinearMap, hmap₁, hmap₂]; exact hτ_heq

/-- **Sharpness converse of Lemma 2.5 (`main.tex:343-348`).** Every probability measure `ω`
supported in `ker(I + jordanNegOneOp n)` and every pair of shifts `t₁, t₂` satisfying
`t₁ + jordanNegOneOp n t₂ = 0` produce shifted laws `ω ∗ dirac t₁` and `ω ∗ dirac t₂` solving
Heyde's functional equation for `jordanNegOneOp n`. -/
theorem jordanNegOneOp_sharpness {n : ℕ} (hn : 2 ≤ n)
    (ω : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure ω]
    (hω : ω ((LinearMap.ker
      ((LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) +
        jordanNegOneOp n) : Set (EuclideanSpace ℝ (Fin n)))ᶜ) = 0)
    {t₁ t₂ : EuclideanSpace ℝ (Fin n)} (ht : t₁ + jordanNegOneOp n t₂ = 0) :
    SatisfiesHeydeEq (jordanNegOneOp n) (ω ∗ Measure.dirac t₁) (ω ∗ Measure.dirac t₂) := by
  have _ := hn
  rw [satisfiesHeydeEq_conv_dirac_iff (jordanNegOneOp n) ω ω ht, satisfiesHeydeEq_iff]
  let K := LinearMap.ker
    ((LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) +
      jordanNegOneOp n)
  have hae : ∀ᵐ x ∂ω, x ∈ K := by rwa [ae_iff]
  have hcf_adj : ∀ u v : EuclideanSpace ℝ (Fin n),
      charFun ω (u + LinearMap.adjoint (jordanNegOneOp n) v) = charFun ω (u - v) := fun u v ↦ by
    rw [charFun_apply, charFun_apply]; refine integral_congr_ae ?_
    filter_upwards [hae] with x hx; rw [LinearMap.mem_ker] at hx
    have hx_neg : jordanNegOneOp n x = -x := eq_neg_of_add_eq_zero_right hx
    congr 3; rw [inner_add_right, LinearMap.adjoint_inner_right, hx_neg, inner_neg_left,
      ← sub_eq_add_neg, ← inner_sub_right]
  have hcf_sub_adj : ∀ u v : EuclideanSpace ℝ (Fin n),
      charFun ω (u - LinearMap.adjoint (jordanNegOneOp n) v) = charFun ω (u + v) := fun u v ↦ by
    simpa [sub_eq_add_neg, map_neg] using hcf_adj u (-v)
  intro u v; rw [hcf_adj u v, hcf_sub_adj u v, mul_comm]

end InductiveSupportReduction

end Papers.arxiv_2307_01132

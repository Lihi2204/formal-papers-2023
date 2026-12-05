module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Generic proving of
   replica symmetry breaking", arXiv:2311.18106 (v1), https://arxiv.org/abs/2311.18106. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18106.ParisiAnsatz
public import Papers.arxiv_2311_18106.LiftedGaussianIBP

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Separable Lifted-to-Parisi Cascade Decoupling and Perceptron & Hypercube Specializations

This module establishes two pillars bridging the fully lifted interpolation hierarchy and the
replica-symmetry-breaking Parisi ansatz:
1. **Separable $s = 1$ Lifted-to-Parisi Cascade Factorization**: zero-weight collapse of
   `liftedCascade` to `liftedLogZ`, $s = 1$ identification with `bilinearPartition`, additive
   separation at $s = 1$, and exact $(r + 1)$-level decoupling of `liftedCascade` into
   `parisiVecCascade y r β m p + parisiVecCascade x r β m q`.
2. **Closed-Form Positive Binary Perceptron and Hypercube Specializations**: strict interior bounds
   `0 < binaryOverlap βBar < 1` and `0 < posBinaryPerceptronFreeEnergyVal βBar`, closed-form
   hypercube and positive binary perceptron `parisiBasePartition`, `parisiVecCascade`,
   `parisiFreeEnergyCompactN`, and `parisiFreeEnergyCompact`, parametric overlap derivatives via
   Gaussian integration by parts, SK critical threshold $\bar{\beta} = 1$ and interior fixed point
   `p_sk ∈ Ioo 0 1` with two-sided zero partial derivatives, and Boltzmann overlap expectation.

All results are proved under standard Lean axioms.

## Main declarations

- `liftedCascade_zero_weights`, `liftedZ_one_bilinearHamiltonian`,
  `liftedLogZ_one_bilinearHamiltonian`, `integral_gaussVecCascade_emb_gaussMat`: zero-weight
  collapse and $s = 1$ identification with `bilinearPartition` and `gaussMat`.
- `liftedZ_one_add_sep`, `liftedLogZ_one_add_sep`, `liftedZeta_separable_eq_mul_parisiZetaVec`,
  `liftedCascade_separable_eq_parisiVecCascade`,
  `liftedCascade_separable_unitNorm_eq_parisiVecCascade`: separable $s = 1$ cascade factorization
  into `parisiVecCascade y r β m p + parisiVecCascade x r β m q`.
- `binaryOverlap`, `posConstFamily`, `posBinaryPerceptronFreeEnergyVal`, `binaryOverlap_pos`,
  `binaryOverlap_lt_one`, `posBinaryPerceptronFreeEnergyVal_pos`,
  `isPositiveBinaryPerceptronSpecialization_sk_posConst`, `parisiBasePartition_skConfigFamily`,
  `parisiVecCascade_skConfigFamily_zero`, `parisiVecCascade_posConstFamily_zero`,
  `parisiFreeEnergyCompactN_sk_posConst`, `parisiFreeEnergyCompact_sk_posConst`: exact hypercube
  and positive binary perceptron closed forms and strict interior bounds.
- `hasDerivAt_parisiFreeEnergyCompactN_sk_posConst_q0`,
  `hasDerivAt_parisiFreeEnergyCompactN_sk_posConst_p0`, `parisiFreeEnergyCompactN_sk_eq`,
  `hasDerivAt_parisiFreeEnergyCompactN_sk_q0`, `hasDerivAt_parisiFreeEnergyCompactN_sk_p0`,
  `binaryOverlap_lt_self_of_le_one`, `exists_sk_interior_fixedPoint`,
  `deriv_parisiFreeEnergyCompactN_sk_at_fixedPoint`,
  `integral_boltzmann_sk_overlap_eq_binaryOverlap`: parametric overlap derivatives, SK critical
  threshold and interior fixed point, and Boltzmann overlap expectation.

## Source correspondence

- Section 3.1, Eqs.,,: `liftedCascade_zero_weights`–
  `liftedCascade_separable_unitNorm_eq_parisiVecCascade`.
- Section 3.1, Eq. and Section 4: `binaryOverlap`–`integral_boltzmann_sk_overlap_eq_binaryOverlap`.

## Formalization Notes

None.
-/
public section
open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2311_18106

/-! ### 1. Zero-Weight Collapse and Separable $s = 1$ Lifted-to-Parisi Factorization -/

private lemma cascadeShift_zero_left {N l : ℕ} (V : Fin N → Fin l × Fin l → ℝ)
    (z : Fin N → ℝ) (p : Fin l × Fin l) : cascadeShift V (fun _ ↦ 0) z p = 0 := by
  simp [cascadeShift_def]

/-- When all hierarchy amplitude weights vanish (`σ = fun _ _ ↦ 0`) and `∀ i, 0 < m i`,
`liftedCascade` collapses identically to `liftedLogZ β s D`. -/
theorem liftedCascade_zero_weights {N l r : ℕ} (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i : Fin r, 0 < m i)
    (D : Fin l × Fin l → ℝ) :
    liftedCascade N l β s V r m (fun _ _ ↦ 0) D = liftedLogZ β s D := by
  induction r generalizing D with
  | zero => exact liftedCascade_zero β s V m (fun _ _ ↦ 0) D
  | succ r ih =>
    rw [liftedCascade_succ]
    have hshift : ∀ z : Fin N → ℝ, (fun p ↦ D p + cascadeShift V (fun _ ↦ 0) z p) = D :=
      fun _ ↦ funext fun p ↦ by rw [cascadeShift_zero_left, add_zero]
    simp_rw [hshift, ih (fun i ↦ hm i.succ) D]
    rw [integral_const, probReal_univ, one_smul, Real.log_exp, inv_mul_cancel_left₀ (hm 0).ne']

/-- At $s = 1$, `liftedZ β 1` on the bilinear Hamiltonian table coincides with
`bilinearPartition β G x y`. -/
theorem liftedZ_one_bilinearHamiltonian {mDim n l : ℕ} (β : ℝ)
    (G : Matrix (Fin mDim) (Fin n) ℝ) (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ) :
    liftedZ β 1 (fun q ↦ bilinearHamiltonian G (x q.1) (y q.2)) = bilinearPartition β G x y := by
  simp only [liftedZ_def, rowPart_def, innerExp_def, Real.rpow_one, bilinearPartition_def]

/-- At $s = 1$, `liftedLogZ β 1` on the bilinear Hamiltonian table coincides with
`Real.log (bilinearPartition β G x y)`. -/
theorem liftedLogZ_one_bilinearHamiltonian {mDim n l : ℕ} (β : ℝ)
    (G : Matrix (Fin mDim) (Fin n) ℝ) (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ) :
    liftedLogZ β 1 (fun q ↦ bilinearHamiltonian G (x q.1) (y q.2)) =
      Real.log (bilinearPartition β G x y) := by
  rw [liftedLogZ_def, liftedZ_one_bilinearHamiltonian]

private lemma proj_emb_split {ι : Type*} [Fintype ι] {N : ℕ} (e : ι ↪ Fin N) :
    ∃ (eMeas : (Fin N → ℝ) ≃ᵐ (ι → ℝ) × ({α : Fin N // ¬∃ i : ι, e i = α} → ℝ)),
      MeasurePreserving eMeas (gaussVecCascade N)
        ((Measure.pi fun _ : ι ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : {α : Fin N // ¬∃ i : ι, e i = α} ↦ gaussianReal 0 1)) ∧
      ∀ z : Fin N → ℝ, (eMeas z).1 = fun i : ι ↦ z (e i) := by
  classical
  let p : Fin N → Prop := fun α ↦ ∃ i : ι, e i = α
  let eSub : ι ≃ {α : Fin N // p α} :=
    ⟨fun i ↦ ⟨e i, ⟨i, rfl⟩⟩, fun x ↦ Classical.choose x.2,
      fun i ↦ e.injective (Classical.choose_spec (⟨i, rfl⟩ : ∃ j, e j = e i)),
      fun x ↦ Subtype.ext (Classical.choose_spec x.2)⟩
  refine ⟨(MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ ℝ) p).trans
    (((MeasurableEquiv.piCongrLeft (fun _ : {α : Fin N // p α} ↦ ℝ) eSub).symm).prodCongr
      (MeasurableEquiv.refl _)), ?_, fun _ ↦ rfl⟩
  rw [gaussVecCascade_def]
  exact ((measurePreserving_piCongrLeft (fun _ : {α : Fin N // p α} ↦ gaussianReal 0 1)
    eSub).symm.prod (MeasurePreserving.id _)).comp
    (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N ↦ gaussianReal 0 1) p)

private lemma measurePreserving_proj_emb {ι : Type*} [Fintype ι] {N : ℕ} (e : ι ↪ Fin N) :
    MeasurePreserving (fun z : Fin N → ℝ ↦ fun i : ι ↦ z (e i))
      (gaussVecCascade N) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  obtain ⟨eMeas, hmp, hfst⟩ := proj_emb_split e
  convert measurePreserving_fst.comp hmp using 1
  ext z i; exact congr_fun (hfst z).symm i
private lemma integral_proj_emb {ι : Type*} [Fintype ι] {N : ℕ}
    (e : ι ↪ Fin N) (F : (ι → ℝ) → ℝ) :
    (∫ z : Fin N → ℝ, F (fun i ↦ z (e i)) ∂gaussVecCascade N) =
      ∫ u : ι → ℝ, F u ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  obtain ⟨eMeas, hmp, hfst⟩ := proj_emb_split e
  have hcomp := hmp.integral_comp' (fun q ↦ F q.1 * (fun _ ↦ (1 : ℝ)) q.2)
  have hpt : (fun z : Fin N → ℝ ↦ F (fun i ↦ z (e i))) = fun z ↦ F (eMeas z).1 * 1 :=
    funext fun z ↦ by rw [hfst z, mul_one]
  rw [hpt, hcomp, integral_prod_mul F (fun _ ↦ (1 : ℝ)), integral_const, probReal_univ,
    one_smul, mul_one]

/-- Coordinate projection along `eG : Fin mDim × Fin n ↪ Fin N` pushes `gaussVecCascade N` to
`gaussMat mDim n`. -/
theorem integral_gaussVecCascade_emb_gaussMat {mDim n N : ℕ}
    (eG : Fin mDim × Fin n ↪ Fin N) (F : (Fin mDim × Fin n → ℝ) → ℝ) :
    (∫ z : Fin N → ℝ, F (fun p ↦ z (eG p)) ∂gaussVecCascade N) =
      ∫ g : Fin mDim × Fin n → ℝ, F g ∂gaussMat mDim n := by
  simpa only [gaussMat_def] using integral_proj_emb eG F

/-- At $s = 1$, an additively separable energy table `D (i₁, i₂) = A i₁ + B i₂` factors
`liftedZ β 1` into the product of single-channel partition sums. -/
theorem liftedZ_one_add_sep {l : ℕ} (β : ℝ) (A B : Fin l → ℝ) :
    liftedZ β 1 (fun q : Fin l × Fin l ↦ A q.1 + B q.2) =
      (∑ i₁ : Fin l, Real.exp (β * A i₁)) * (∑ i₂ : Fin l, Real.exp (β * B i₂)) := by
  simp only [liftedZ_def, rowPart_def, innerExp_def, Real.rpow_one]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_add, Real.exp_add]

/-- At $s = 1$ and `[NeZero l]`, an additively separable energy table splits `liftedLogZ β 1` into
the sum of single-channel log-partition sums. -/
theorem liftedLogZ_one_add_sep {l : ℕ} [NeZero l] (β : ℝ) (A B : Fin l → ℝ) :
    liftedLogZ β 1 (fun q : Fin l × Fin l ↦ A q.1 + B q.2) =
      Real.log (∑ i₁ : Fin l, Real.exp (β * A i₁)) +
        Real.log (∑ i₂ : Fin l, Real.exp (β * B i₂)) := by
  have hA := Finset.sum_pos (fun i₁ (_ : i₁ ∈ Finset.univ) ↦ Real.exp_pos (β * A i₁)) univ_nonempty
  have hB := Finset.sum_pos (fun i₂ (_ : i₂ ∈ Finset.univ) ↦ Real.exp_pos (β * B i₂)) univ_nonempty
  rw [liftedLogZ_def, liftedZ_one_add_sep, Real.log_mul hA.ne' hB.ne']

private lemma integral_mul_emb_sum {mDim n N : ℕ} (e : Fin mDim ⊕ Fin n ↪ Fin N)
    (f : (Fin mDim → ℝ) → ℝ) (g : (Fin n → ℝ) → ℝ) :
    (∫ z : Fin N → ℝ,
        f (fun i ↦ z (e (Sum.inl i))) * g (fun j ↦ z (e (Sum.inr j))) ∂gaussVecCascade N) =
      (∫ u : Fin mDim → ℝ, f u ∂gaussVec mDim) * (∫ v : Fin n → ℝ, g v ∂gaussVec n) := by
  let eSum := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin mDim ⊕ Fin n ↦ ℝ)
  have h1 := integral_proj_emb e (fun w ↦ (fun p ↦ f p.1 * g p.2) (eSum w))
  have h2 := (measurePreserving_sumPiEquivProdPi
    (fun _ : Fin mDim ⊕ Fin n ↦ gaussianReal 0 1)).integral_comp' (fun p ↦ f p.1 * g p.2)
  exact h1.trans (h2.trans (by rw [integral_prod_mul, ← gaussVec_def mDim, ← gaussVec_def n]))
private lemma cascadeShift_emb_sum {mDim n N l : ℕ} (e : Fin mDim ⊕ Fin n ↪ Fin N)
    (V : Fin N → Fin l × Fin l → ℝ) (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (hV_inl : ∀ (i : Fin mDim) (q : Fin l × Fin l), V (e (Sum.inl i)) q = y q.2 i)
    (hV_inr : ∀ (j : Fin n) (q : Fin l × Fin l), V (e (Sum.inr j)) q = x q.1 j)
    {c : Fin N → ℝ} {c₁ c₂ : ℝ} (hc_inl : ∀ i : Fin mDim, c (e (Sum.inl i)) = c₁)
    (hc_inr : ∀ j : Fin n, c (e (Sum.inr j)) = c₂) (hc_out : ∀ α ∉ Set.range e, c α = 0)
    (z : Fin N → ℝ) (q : Fin l × Fin l) :
    cascadeShift V c z q = vecDot (x q.1) (fun j ↦ c₂ * z (e (Sum.inr j))) +
      vecDot (y q.2) (fun i ↦ c₁ * z (e (Sum.inl i))) := by
  rw [cascadeShift_def]
  have hsub : (∑ α : Fin N, c α * V α q * z α) = ∑ α ∈ Finset.univ.map e, c α * V α q * z α := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun α _ hα ↦ ?_).symm
    rw [hc_out α fun ⟨s, hs⟩ ↦ hα (Finset.mem_map.mpr ⟨s, Finset.mem_univ s, hs⟩),
      zero_mul, zero_mul]
  rw [hsub, Finset.sum_map, Fintype.sum_sum_type, add_comm]
  congr 1 <;> simp only [hc_inr, hc_inl, hV_inr, hV_inl, vecDot_def] <;>
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma mPad_snoc_one_zero (r : ℕ) (m : Fin r → ℝ) :
    mPad (Fin.snoc (α := fun _ ↦ ℝ) m 1) 0 = parisiTopBlock r m := by
  cases r with
  | zero => rw [mPad_lt _ (Nat.zero_lt_succ 0), parisiTopBlock_zero]; simp [Fin.snoc]
  | succ r =>
    rw [mPad_lt _ (Nat.zero_lt_succ (r + 1)), parisiTopBlock_succ]
    change Fin.snoc (α := fun _ ↦ ℝ) m 1 (0 : Fin (r + 1)).castSucc = m 0; rw [Fin.snoc_castSucc]
private lemma snoc_one_tail {r : ℕ} (m : Fin (r + 1) → ℝ) :
    (fun i : Fin (r + 1) ↦ Fin.snoc (α := fun _ ↦ ℝ) m 1 i.succ) =
      Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin r ↦ m i.succ) 1 := by
  ext i; refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · change Fin.snoc (α := fun _ ↦ ℝ) m 1 (Fin.last (r + 1)) =
      Fin.snoc (α := fun _ ↦ ℝ) _ 1 (Fin.last r); rw [Fin.snoc_last, Fin.snoc_last]
  · change Fin.snoc (α := fun _ ↦ ℝ) m 1 k.succ.castSucc =
      Fin.snoc (α := fun _ ↦ ℝ) _ 1 k.castSucc; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
private lemma parisiAlphaStep_succ_tail (r : ℕ) (p : Fin (r + 2) → ℝ) (k : Fin (r + 1)) :
    parisiAlphaStep (r + 1) 1 p ⟨(r + 1) - k.succ.val, by omega⟩ =
      parisiAlphaStep r 1 (fun i ↦ p i.succ) ⟨r - k.val, by omega⟩ := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · have h1 : (⟨(r + 1) - (Fin.last r).succ.val, by omega⟩ : Fin (r + 3)) = 0 := by
      ext; simp [Fin.last]
    have h2 : (⟨r - (Fin.last r).val, by omega⟩ : Fin (r + 2)) = 0 := by ext; simp [Fin.last]
    rw [h1, h2, parisiAlphaStep_zero, parisiAlphaStep_zero]; rfl
  · change parisiAlphaStep (r + 1) 1 p ⟨(r + 1) - j.succ.val, by omega⟩ =
      parisiAlphaStep r 1 (fun i ↦ p i.succ) ⟨r - j.val, by omega⟩
    rw [parisiAlphaStep_mid (r + 1) 1 p j.succ, parisiAlphaStep_mid r 1 (fun i ↦ p i.succ) j]; rfl
private lemma liftedZ_one_vecDot_add {mDim n l : ℕ} (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ) (uX : Fin n → ℝ) (uY : Fin mDim → ℝ) :
    liftedZ β 1 (fun q : Fin l × Fin l ↦ vecDot (x q.1) uX + vecDot (y q.2) uY) =
      parisiBasePartition x (fun j ↦ β * uX j) * parisiBasePartition y (fun i ↦ β * uY i) := by
  rw [liftedZ_one_add_sep β (fun i₁ ↦ vecDot (x i₁) uX) (fun i₂ ↦ vecDot (y i₂) uY),
    parisiBasePartition_def, parisiBasePartition_def]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
    (congr 1; simp only [vecDot_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Exact factorization of the $(r + 1)$-level moment cascade `liftedZeta` at $s = 1$ into
`parisiZetaVec x * parisiZetaVec y` when `V` and `σ` decouple across `e`. -/
theorem liftedZeta_separable_eq_mul_parisiZetaVec {mDim n N l : ℕ}
    (e : Fin mDim ⊕ Fin n ↪ Fin N) (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (V : Fin N → Fin l × Fin l → ℝ)
    (hV_inl : ∀ (i : Fin mDim) (q : Fin l × Fin l), V (e (Sum.inl i)) q = y q.2 i)
    (hV_inr : ∀ (j : Fin n) (q : Fin l × Fin l), V (e (Sum.inr j)) q = x q.1 j)
    (r : ℕ) (β : ℝ) (m : Fin r → ℝ) (p q : Fin (r + 1) → ℝ) (σ : Fin (r + 1) → Fin N → ℝ)
    (hσ_inl : ∀ (k : Fin (r + 1)) (i : Fin mDim),
      σ k (e (Sum.inl i)) = parisiAlphaStep r 1 p ⟨r - k.val, by omega⟩)
    (hσ_inr : ∀ (k : Fin (r + 1)) (j : Fin n),
      σ k (e (Sum.inr j)) = parisiAlphaStep r 1 q ⟨r - k.val, by omega⟩)
    (hσ_out : ∀ (k : Fin (r + 1)) (α : Fin N), α ∉ Set.range e → σ k α = 0)
    (uX : Fin n → ℝ) (uY : Fin mDim → ℝ) :
    liftedZeta N l β 1 V (r + 1) (Fin.snoc (α := fun _ ↦ ℝ) m 1) σ
        (fun q_idx ↦ vecDot (x q_idx.1) uX + vecDot (y q_idx.2) uY) =
      parisiZetaVec x r β m q (fun j ↦ β * uX j) *
        parisiZetaVec y r β m p (fun i ↦ β * uY i) := by
  induction r generalizing uX uY with
  | zero =>
    rw [liftedZeta_succ]
    have hexp : Fin.snoc (α := fun _ ↦ ℝ) m 1 0 /
        mPad (fun i : Fin 0 ↦ Fin.snoc (α := fun _ ↦ ℝ) m 1 i.succ) 0 = 1 := by
      rw [mPad_ge _ le_rfl]; simp [Fin.snoc]
    have h0_inl : ∀ i : Fin mDim, σ 0 (e (Sum.inl i)) = √(1 - p 0) :=
      fun i ↦ by simpa [parisiAlphaStep_zero] using hσ_inl 0 i
    have h0_inr : ∀ j : Fin n, σ 0 (e (Sum.inr j)) = √(1 - q 0) :=
      fun j ↦ by simpa [parisiAlphaStep_zero] using hσ_inr 0 j
    have hcongr : ∀ z : Fin N → ℝ,
        (liftedZeta N l β 1 V 0 (fun i ↦ Fin.snoc (α := fun _ ↦ ℝ) m 1 i.succ) (fun i ↦ σ i.succ)
          (fun q_idx ↦ (vecDot (x q_idx.1) uX + vecDot (y q_idx.2) uY) +
            cascadeShift V (σ 0) z q_idx)) ^
          (Fin.snoc (α := fun _ ↦ ℝ) m 1 0 /
            mPad (fun i ↦ Fin.snoc (α := fun _ ↦ ℝ) m 1 i.succ) 0) =
        parisiBasePartition y (fun i ↦ β * √(1 - p 0) * z (e (Sum.inl i)) + β * uY i) *
          parisiBasePartition x (fun j ↦ β * √(1 - q 0) * z (e (Sum.inr j)) + β * uX j) := by
      intro z; rw [hexp, Real.rpow_one, liftedZeta_zero]
      have htable : (fun q_idx : Fin l × Fin l ↦
          (vecDot (x q_idx.1) uX + vecDot (y q_idx.2) uY) + cascadeShift V (σ 0) z q_idx) =
          fun q_idx ↦ vecDot (x q_idx.1) (fun j ↦ √(1 - q 0) * z (e (Sum.inr j)) + uX j) +
            vecDot (y q_idx.2) (fun i ↦ √(1 - p 0) * z (e (Sum.inl i)) + uY i) := by
        ext q_idx; rw [cascadeShift_emb_sum e V x y hV_inl hV_inr h0_inl h0_inr (hσ_out 0) z q_idx]
        simp only [vecDot_def, mul_add, Finset.sum_add_distrib]; ring
      rw [htable, liftedZ_one_vecDot_add, mul_comm]; congr 2 <;> (ext k; ring)
    simp_rw [hcongr]
    rw [integral_mul_emb_sum e
      (fun u ↦ parisiBasePartition y (fun i ↦ β * √(1 - p 0) * u i + β * uY i))
      (fun v ↦ parisiBasePartition x (fun j ↦ β * √(1 - q 0) * v j + β * uX j)),
      mul_comm, parisiZetaVec_zero, parisiZetaVec_zero]
  | succ r ih =>
    rw [liftedZeta_succ, snoc_one_tail m, mPad_snoc_one_zero r (fun i ↦ m i.succ),
      show Fin.snoc (α := fun _ ↦ ℝ) m 1 0 = m 0 by
        change Fin.snoc (α := fun _ ↦ ℝ) m 1 (0 : Fin (r + 1)).castSucc = m 0
        rw [Fin.snoc_castSucc]]
    have hidx : (⟨r + 1 - (0 : Fin (r + 2)).val, by omega⟩ : Fin (r + 3)) =
        ⟨(r + 1) - (0 : Fin (r + 1)).val, by omega⟩ := rfl
    have h0_inl : ∀ i : Fin mDim, σ 0 (e (Sum.inl i)) = √(p 1 - p 0) := fun i ↦ by
      have h := hσ_inl 0 i; rw [hidx, parisiAlphaStep_mid (r + 1) 1 p 0, one_mul] at h; exact h
    have h0_inr : ∀ j : Fin n, σ 0 (e (Sum.inr j)) = √(q 1 - q 0) := fun j ↦ by
      have h := hσ_inr 0 j; rw [hidx, parisiAlphaStep_mid (r + 1) 1 q 0, one_mul] at h; exact h
    set m' : Fin r → ℝ := fun i ↦ m i.succ
    set p' : Fin (r + 1) → ℝ := fun i ↦ p i.succ
    set q' : Fin (r + 1) → ℝ := fun i ↦ q i.succ
    set σ' : Fin (r + 1) → Fin N → ℝ := fun i ↦ σ i.succ
    have hσ'_inl : ∀ (k : Fin (r + 1)) (i : Fin mDim),
        σ' k (e (Sum.inl i)) = parisiAlphaStep r 1 p' ⟨r - k.val, by omega⟩ := fun k i ↦ by
      rw [show σ' k = σ k.succ from rfl, hσ_inl k.succ i, parisiAlphaStep_succ_tail]
    have hσ'_inr : ∀ (k : Fin (r + 1)) (j : Fin n),
        σ' k (e (Sum.inr j)) = parisiAlphaStep r 1 q' ⟨r - k.val, by omega⟩ := fun k j ↦ by
      rw [show σ' k = σ k.succ from rfl, hσ_inr k.succ j, parisiAlphaStep_succ_tail]
    have hcongr : ∀ z : Fin N → ℝ,
        (liftedZeta N l β 1 V (r + 1) (Fin.snoc (α := fun _ ↦ ℝ) m' 1) σ'
          (fun q_idx ↦ (vecDot (x q_idx.1) uX + vecDot (y q_idx.2) uY) +
            cascadeShift V (σ 0) z q_idx)) ^ (m 0 / parisiTopBlock r m') =
        (parisiZetaVec y r β m' p'
          (fun i ↦ β * √(p 1 - p 0) * z (e (Sum.inl i)) + β * uY i)) ^
            (m 0 / parisiTopBlock r m') *
        (parisiZetaVec x r β m' q'
          (fun j ↦ β * √(q 1 - q 0) * z (e (Sum.inr j)) + β * uX j)) ^
            (m 0 / parisiTopBlock r m') := by
      intro z
      have htable : (fun q_idx : Fin l × Fin l ↦
          (vecDot (x q_idx.1) uX + vecDot (y q_idx.2) uY) + cascadeShift V (σ 0) z q_idx) =
          fun q_idx ↦ vecDot (x q_idx.1) (fun j ↦ √(q 1 - q 0) * z (e (Sum.inr j)) + uX j) +
            vecDot (y q_idx.2) (fun i ↦ √(p 1 - p 0) * z (e (Sum.inl i)) + uY i) := by
        ext q_idx; rw [cascadeShift_emb_sum e V x y hV_inl hV_inr h0_inl h0_inr (hσ_out 0) z q_idx]
        simp only [vecDot_def, mul_add, Finset.sum_add_distrib]; ring
      rw [htable, ih m' p' q' σ' hσ'_inl hσ'_inr (fun k α hα ↦ hσ_out k.succ α hα),
        Real.mul_rpow (parisiZetaVec_nonneg _ _ _ _ _ _) (parisiZetaVec_nonneg _ _ _ _ _ _),
        mul_comm]
      congr 3 <;> (ext k; ring)
    simp_rw [hcongr]
    rw [integral_mul_emb_sum e
      (fun u ↦ (parisiZetaVec y r β m' p' (fun i ↦ β * √(p 1 - p 0) * u i + β * uY i)) ^
        (m 0 / parisiTopBlock r m'))
      (fun v ↦ (parisiZetaVec x r β m' q' (fun j ↦ β * √(q 1 - q 0) * v j + β * uX j)) ^
        (m 0 / parisiTopBlock r m')),
      mul_comm, parisiZetaVec_succ, parisiZetaVec_succ]

private lemma integrable_log_parisiZetaVec {l M : ℕ} [NeZero l] (y : Fin l → Fin M → ℝ)
    (r : ℕ) (β : ℝ) {m : Fin r → ℝ} (hm : ∀ k : Fin r, 0 < m k) (p : Fin (r + 1) → ℝ) :
    Integrable (fun z : Fin M → ℝ ↦
      Real.log (parisiZetaVec y r β m p (fun j ↦ β * √(p 0) * z j))) (gaussVec M) := by
  set α : ℝ := β * √(p 0)
  obtain ⟨A, _, B, _, hbnd⟩ := exists_exp_bounds_parisiZetaVec y r β hm p
  have hcont : Continuous (fun z : Fin M → ℝ ↦
      Real.log (parisiZetaVec y r β m p (fun j ↦ α * z j))) :=
    ((continuous_parisiZetaVec y r β hm p).comp
      (continuous_pi fun j ↦ continuous_const.mul (continuous_apply j))).log
      fun _ ↦ (parisiZetaVec_pos y r β hm p _).ne'
  have hint_abs : Integrable (vecAbsSum (N := M)) (gaussVec M) := by
    simpa [prodExpAbs_eq_exp] using (integrable_vecAbsSum_mul_prodExpAbs (N := M) 0)
  refine ((integrable_const A).add (hint_abs.const_mul (B * |α|))).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
  have hlo := Real.log_le_log (Real.exp_pos _) (hbnd (fun j ↦ α * z j)).1
  have hhi := Real.log_le_log (parisiZetaVec_pos y r β hm p _) (hbnd (fun j ↦ α * z j)).2
  have hscale : vecAbsSum (fun j ↦ α * z j) = |α| * vecAbsSum z := by
    change (∑ j : Fin M, |α * z j|) = |α| * ∑ j : Fin M, |z j|; simp only [Finset.mul_sum, abs_mul]
  rw [Real.log_exp, hscale] at hlo hhi; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Separable $s = 1$ additive decoupling of `liftedCascade`: when `V` and `(a, σ)` separate on
`e : Fin mDim ⊕ Fin n ↪ Fin N` with `m_sfl = Fin.snoc m 1`, the outer `gaussVecCascade N`
expectation equals `parisiVecCascade y r β m p + parisiVecCascade x r β m q`. -/
theorem liftedCascade_separable_eq_parisiVecCascade {mDim n N l : ℕ} [NeZero l]
    (e : Fin mDim ⊕ Fin n ↪ Fin N) (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (V : Fin N → Fin l × Fin l → ℝ)
    (hV_inl : ∀ (i : Fin mDim) (q : Fin l × Fin l), V (e (Sum.inl i)) q = y q.2 i)
    (hV_inr : ∀ (j : Fin n) (q : Fin l × Fin l), V (e (Sum.inr j)) q = x q.1 j)
    (r : ℕ) (β : ℝ) {m : Fin r → ℝ} (hm : ∀ k : Fin r, 0 < m k)
    (p q : Fin (r + 1) → ℝ) (a : Fin N → ℝ) (σ : Fin (r + 1) → Fin N → ℝ)
    (ha_inl : ∀ i : Fin mDim, a (e (Sum.inl i)) = parisiAlphaStep r 1 p (Fin.last (r + 1)))
    (ha_inr : ∀ j : Fin n, a (e (Sum.inr j)) = parisiAlphaStep r 1 q (Fin.last (r + 1)))
    (ha_out : ∀ α : Fin N, α ∉ Set.range e → a α = 0)
    (hσ_inl : ∀ (k : Fin (r + 1)) (i : Fin mDim),
      σ k (e (Sum.inl i)) = parisiAlphaStep r 1 p ⟨r - k.val, by omega⟩)
    (hσ_inr : ∀ (k : Fin (r + 1)) (j : Fin n),
      σ k (e (Sum.inr j)) = parisiAlphaStep r 1 q ⟨r - k.val, by omega⟩)
    (hσ_out : ∀ (k : Fin (r + 1)) (α : Fin N), α ∉ Set.range e → σ k α = 0) :
    (∫ z : Fin N → ℝ,
        liftedCascade N l β 1 V (r + 1) (Fin.snoc (α := fun _ ↦ ℝ) m 1) σ
          (fun q_idx ↦ cascadeShift V a z q_idx) ∂gaussVecCascade N) =
      parisiVecCascade y r β m p + parisiVecCascade x r β m q := by
  have hm_snoc : ∀ i : Fin (r + 1), 0 < Fin.snoc (α := fun _ ↦ ℝ) m 1 i :=
    Fin.lastCases (by rw [Fin.snoc_last]; exact zero_lt_one)
      (fun k ↦ by rw [Fin.snoc_castSucc]; exact hm k)
  have ha_inl' : ∀ i : Fin mDim, a (e (Sum.inl i)) = √(p 0) :=
    fun i ↦ by simpa [parisiAlphaStep_last] using ha_inl i
  have ha_inr' : ∀ j : Fin n, a (e (Sum.inr j)) = √(q 0) :=
    fun j ↦ by simpa [parisiAlphaStep_last] using ha_inr j
  have hpoint : ∀ z : Fin N → ℝ,
      liftedCascade N l β 1 V (r + 1) (Fin.snoc (α := fun _ ↦ ℝ) m 1) σ
          (fun q_idx ↦ cascadeShift V a z q_idx) =
        (parisiTopBlock r m)⁻¹ *
          Real.log (parisiZetaVec y r β m p (fun i ↦ β * √(p 0) * z (e (Sum.inl i)))) +
        (parisiTopBlock r m)⁻¹ *
          Real.log (parisiZetaVec x r β m q (fun j ↦ β * √(q 0) * z (e (Sum.inr j)))) := by
    intro z
    rw [← inv_mul_log_liftedZeta_eq_liftedCascade (N := N) (l := l) (r := r + 1)
      β 1 V hm_snoc σ (fun q_idx ↦ cascadeShift V a z q_idx), mPad_snoc_one_zero,
      funext (cascadeShift_emb_sum e V x y hV_inl hV_inr ha_inl' ha_inr' ha_out z),
      liftedZeta_separable_eq_mul_parisiZetaVec e x y V hV_inl hV_inr r β m p q σ
        hσ_inl hσ_inr hσ_out,
      show (fun j : Fin n ↦ β * (√(q 0) * z (e (Sum.inr j)))) =
        fun j ↦ β * √(q 0) * z (e (Sum.inr j)) from funext fun _ ↦ by ring,
      show (fun i : Fin mDim ↦ β * (√(p 0) * z (e (Sum.inl i)))) =
        fun i ↦ β * √(p 0) * z (e (Sum.inl i)) from funext fun _ ↦ by ring,
      Real.log_mul (parisiZetaVec_pos x r β hm q _).ne' (parisiZetaVec_pos y r β hm p _).ne',
      mul_add, add_comm]
  simp_rw [hpoint]
  have hmp_inl : MeasurePreserving (fun z : Fin N → ℝ ↦ fun i : Fin mDim ↦ z (e (Sum.inl i)))
      (gaussVecCascade N) (gaussVec mDim) := by
    simpa [gaussVec_def] using measurePreserving_proj_emb (Function.Embedding.inl.trans e)
  have hmp_inr : MeasurePreserving (fun z : Fin N → ℝ ↦ fun j : Fin n ↦ z (e (Sum.inr j)))
      (gaussVecCascade N) (gaussVec n) := by
    simpa [gaussVec_def] using measurePreserving_proj_emb (Function.Embedding.inr.trans e)
  have hint_y : Integrable (fun z : Fin N → ℝ ↦ (parisiTopBlock r m)⁻¹ *
      Real.log (parisiZetaVec y r β m p (fun i ↦ β * √(p 0) * z (e (Sum.inl i)))))
      (gaussVecCascade N) :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr
      ((integrable_log_parisiZetaVec y r β hm p).const_mul _)).comp_measurePreserving hmp_inl)
  have hint_x : Integrable (fun z : Fin N → ℝ ↦ (parisiTopBlock r m)⁻¹ *
      Real.log (parisiZetaVec x r β m q (fun j ↦ β * √(q 0) * z (e (Sum.inr j)))))
      (gaussVecCascade N) :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr
      ((integrable_log_parisiZetaVec x r β hm q).const_mul _)).comp_measurePreserving hmp_inr)
  have hinl : (∫ z : Fin N → ℝ,
      Real.log (parisiZetaVec y r β m p (fun i ↦ β * √(p 0) * z (e (Sum.inl i))))
      ∂gaussVecCascade N) = ∫ u : Fin mDim → ℝ,
      Real.log (parisiZetaVec y r β m p (fun i ↦ β * √(p 0) * u i)) ∂gaussVec mDim := by
    simpa [gaussVec_def] using integral_proj_emb (Function.Embedding.inl.trans e)
      (fun u ↦ Real.log (parisiZetaVec y r β m p (fun i ↦ β * √(p 0) * u i)))
  have hinr : (∫ z : Fin N → ℝ,
      Real.log (parisiZetaVec x r β m q (fun j ↦ β * √(q 0) * z (e (Sum.inr j))))
      ∂gaussVecCascade N) = ∫ v : Fin n → ℝ,
      Real.log (parisiZetaVec x r β m q (fun j ↦ β * √(q 0) * v j)) ∂gaussVec n := by
    simpa [gaussVec_def] using integral_proj_emb (Function.Embedding.inr.trans e)
      (fun v ↦ Real.log (parisiZetaVec x r β m q (fun j ↦ β * √(q 0) * v j)))
  rw [integral_add hint_y hint_x, integral_const_mul, integral_const_mul,
    hinl, hinr, ← parisiVecCascade_def, ← parisiVecCascade_def]

/-- Unit-norm specialization of `liftedCascade_separable_eq_parisiVecCascade` for basis tables
carrying cross-norm prefactors `vecNorm (x q.1) * y q.2 i` and `vecNorm (y q.2) * x q.1 j`. -/
theorem liftedCascade_separable_unitNorm_eq_parisiVecCascade {mDim n N l : ℕ} [NeZero l]
    (e : Fin mDim ⊕ Fin n ↪ Fin N) {x : Fin l → Fin n → ℝ} (hx : IsUnitNormFamily x)
    {y : Fin l → Fin mDim → ℝ} (hy : IsUnitNormFamily y) (V : Fin N → Fin l × Fin l → ℝ)
    (hV_inl : ∀ (i : Fin mDim) (q : Fin l × Fin l),
      V (e (Sum.inl i)) q = vecNorm (x q.1) * y q.2 i)
    (hV_inr : ∀ (j : Fin n) (q : Fin l × Fin l),
      V (e (Sum.inr j)) q = vecNorm (y q.2) * x q.1 j)
    (r : ℕ) (β : ℝ) {m : Fin r → ℝ} (hm : ∀ k : Fin r, 0 < m k)
    (p q : Fin (r + 1) → ℝ) (a : Fin N → ℝ) (σ : Fin (r + 1) → Fin N → ℝ)
    (ha_inl : ∀ i : Fin mDim, a (e (Sum.inl i)) = parisiAlphaStep r 1 p (Fin.last (r + 1)))
    (ha_inr : ∀ j : Fin n, a (e (Sum.inr j)) = parisiAlphaStep r 1 q (Fin.last (r + 1)))
    (ha_out : ∀ α : Fin N, α ∉ Set.range e → a α = 0)
    (hσ_inl : ∀ (k : Fin (r + 1)) (i : Fin mDim),
      σ k (e (Sum.inl i)) = parisiAlphaStep r 1 p ⟨r - k.val, by omega⟩)
    (hσ_inr : ∀ (k : Fin (r + 1)) (j : Fin n),
      σ k (e (Sum.inr j)) = parisiAlphaStep r 1 q ⟨r - k.val, by omega⟩)
    (hσ_out : ∀ (k : Fin (r + 1)) (α : Fin N), α ∉ Set.range e → σ k α = 0) :
    (∫ z : Fin N → ℝ,
        liftedCascade N l β 1 V (r + 1) (Fin.snoc (α := fun _ ↦ ℝ) m 1) σ
          (fun q_idx ↦ cascadeShift V a z q_idx) ∂gaussVecCascade N) =
      parisiVecCascade y r β m p + parisiVecCascade x r β m q :=
  liftedCascade_separable_eq_parisiVecCascade e x y V
    (fun i q_idx ↦ by rw [hV_inl, isUnitNormVec_iff.mp (hx q_idx.1), one_mul])
    (fun j q_idx ↦ by rw [hV_inr, isUnitNormVec_iff.mp (hy q_idx.2), one_mul])
    r β hm p q a σ ha_inl ha_inr ha_out hσ_inl hσ_inr hσ_out

/-! ### 2. Binary Overlap, Positive Binary Perceptron Free Energy, and Hypercube Identities -/

/-- Quenched single-site binary overlap $\mathbb{E}_{z \sim \mathcal{N}(0, 1)}[\tanh^2(\bar{\beta}
z)]$ at effective inverse temperature `βBar`. -/
noncomputable def binaryOverlap (βBar : ℝ) : ℝ :=
  ∫ z : ℝ, Real.tanh (βBar * z) ^ 2 ∂gaussianReal 0 1

/-- Definitional expansion of `binaryOverlap`. -/
theorem binaryOverlap_def (βBar : ℝ) :
    binaryOverlap βBar = ∫ z : ℝ, Real.tanh (βBar * z) ^ 2 ∂gaussianReal 0 1 := by rfl

/-- Closed-form replica-symmetric free energy value
$(2 \log 2 + \mathbb{E}_{z \sim \mathcal{N}(0, 1)}[\log \cosh(\bar{\beta} z)]) / \bar{\beta}$ of
the positive binary perceptron with uniform positive dual sphere family. -/
noncomputable def posBinaryPerceptronFreeEnergyVal (βBar : ℝ) : ℝ :=
  (2 * Real.log 2 + ∫ z : ℝ, Real.log (Real.cosh (βBar * z)) ∂gaussianReal 0 1) / βBar

/-- Definitional expansion of `posBinaryPerceptronFreeEnergyVal`. -/
theorem posBinaryPerceptronFreeEnergyVal_def (βBar : ℝ) :
    posBinaryPerceptronFreeEnergyVal βBar =
      (2 * Real.log 2 + ∫ z : ℝ, Real.log (Real.cosh (βBar * z)) ∂gaussianReal 0 1) / βBar := by
  rfl

/-- Uniform positive unit-sphere family `Fin (2 ^ n) → Fin n → ℝ` with entry `(√(n : ℝ))⁻¹`. -/
noncomputable def posConstFamily (n : ℕ) : Fin (2 ^ n) → Fin n → ℝ := fun _ _ ↦ (√(n : ℝ))⁻¹

/-- Definitional expansion of `posConstFamily`. -/
theorem posConstFamily_def (n : ℕ) : posConstFamily n = fun _ _ ↦ (√(n : ℝ))⁻¹ := by rfl

/-- Entrywise evaluation of `posConstFamily`. -/
@[simp, grind =]
theorem posConstFamily_apply (n : ℕ) (k : Fin (2 ^ n)) (j : Fin n) :
    posConstFamily n k j = (√(n : ℝ))⁻¹ := by rfl

/-- For `0 < n`, `(skConfigFamily n, posConstFamily n)` is a positive binary perceptron
specialization. -/
theorem isPositiveBinaryPerceptronSpecialization_sk_posConst {n : ℕ} (hn : 0 < n) :
    IsPositiveBinaryPerceptronSpecialization (skConfigFamily n) (posConstFamily n) := by
  rw [posConstFamily_def]
  exact ⟨isNormalizedHypercubeFamily_skConfigFamily n,
    fun _ ↦ isPositiveUnitSphereVec_const_inv_sqrt hn⟩

private lemma one_sub_tanh_sq (x : ℝ) : 1 - Real.tanh x ^ 2 = (Real.cosh x)⁻¹ ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, inv_pow]
  have hc := (Real.cosh_pos x).ne'; field_simp [hc]; linarith [Real.cosh_sq_sub_sinh_sq x]
private lemma tanh_sq_lt_one (x : ℝ) : Real.tanh x ^ 2 < 1 := by
  linarith [one_sub_tanh_sq x, sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos x))]
private lemma abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  nlinarith [sq_abs (Real.tanh x), tanh_sq_lt_one x, abs_nonneg (Real.tanh x)]
private lemma tanh_neg_eq (x : ℝ) : Real.tanh (-x) = -Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg, neg_div]
private lemma sinh_eq_zero_iff_real (x : ℝ) : Real.sinh x = 0 ↔ x = 0 := by
  rw [Real.sinh_eq, div_eq_zero_iff, sub_eq_zero]; simp only [OfNat.ofNat_ne_zero, or_false]
  exact ⟨fun h ↦ by linarith [Real.exp_injective h], fun h ↦ by subst h; simp⟩
private lemma hasDerivAt_log_cosh (x : ℝ) :
    HasDerivAt (fun u ↦ Real.log (Real.cosh u)) (Real.tanh x) x :=
  ((Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne').congr_deriv
    (Real.tanh_eq_sinh_div_cosh x).symm
private lemma hasDerivAt_tanh_real (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  rw [funext Real.tanh_eq_sinh_div_cosh]
  refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x)
    (Real.cosh_pos x).ne').congr_deriv ?_
  dsimp only; rw [← Real.tanh_eq_sinh_div_cosh, one_sub_tanh_sq, inv_pow]
  have hc := (Real.cosh_pos x).ne'; field_simp [hc]; linarith [Real.cosh_sq_sub_sinh_sq x]
private lemma continuous_tanh_real : Continuous Real.tanh :=
  Differentiable.continuous fun x ↦ (hasDerivAt_tanh_real x).differentiableAt
private lemma integrable_tanh_sq_gaussianReal (c : ℝ) :
    Integrable (fun z : ℝ ↦ Real.tanh (c * z) ^ 2) (gaussianReal 0 1) :=
  Integrable.of_bound
    (((continuous_tanh_real.comp (continuous_const.mul continuous_id)).pow 2).aestronglyMeasurable)
    1 (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact (tanh_sq_lt_one (c * z)).le)
private lemma log_cosh_le_abs (x : ℝ) : Real.log (Real.cosh x) ≤ |x| :=
  (Real.log_le_log (Real.cosh_pos x) (by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (le_abs_self x), Real.exp_le_exp.mpr (neg_le_abs x)])).trans_eq
    (Real.log_exp |x|)
private lemma integrable_abs_gaussianReal : Integrable (fun z : ℝ ↦ |z|) (gaussianReal 0 1) :=
  ((memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl).norm
private lemma integrable_log_cosh_gaussianReal (c : ℝ) :
    Integrable (fun z : ℝ ↦ Real.log (Real.cosh (c * z))) (gaussianReal 0 1) :=
  (integrable_abs_gaussianReal.const_mul |c|).mono'
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).log
      fun _ ↦ (Real.cosh_pos _).ne').aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (Real.one_le_cosh _)), ← abs_mul]
      exact log_cosh_le_abs (c * z))
private lemma integrable_eval_gaussVec {n : ℕ} {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal 0 1)) (j : Fin n) :
    Integrable (fun z : Fin n → ℝ ↦ g (z j)) (gaussVec n) :=
  memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hg).comp_measurePreserving
    (by rw [gaussVec_def]; exact measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j))
private lemma integral_eval_gaussVec {n : ℕ} {g : ℝ → ℝ} (hg : Continuous g) (j : Fin n) :
    (∫ z : Fin n → ℝ, g (z j) ∂gaussVec n) = ∫ u : ℝ, g u ∂gaussianReal 0 1 := by
  have hmp : MeasurePreserving (fun z : Fin n → ℝ ↦ z j) (gaussVec n) (gaussianReal 0 1) := by
    rw [gaussVec_def]; exact measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j
  rw [← hmp.map_eq, integral_map (measurable_pi_apply j).aemeasurable hg.aestronglyMeasurable]

/-- At `βBar = 0`, `binaryOverlap 0 = 0`. -/
@[simp]
theorem binaryOverlap_zero : binaryOverlap 0 = 0 := by simp [binaryOverlap_def]

/-- Strict positivity `0 < binaryOverlap βBar` whenever `βBar ≠ 0`. -/
theorem binaryOverlap_pos {βBar : ℝ} (hβ : βBar ≠ 0) : 0 < binaryOverlap βBar := by
  rw [binaryOverlap_def, integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    (integrable_tanh_sq_gaussianReal βBar)]
  have hsupp : Function.support (fun z : ℝ ↦ Real.tanh (βBar * z) ^ 2) = ({0} : Set ℝ)ᶜ := by
    ext z; simp only [Function.mem_support, ne_eq, sq_eq_zero_iff, Real.tanh_eq_sinh_div_cosh,
      div_eq_zero_iff, (Real.cosh_pos (βBar * z)).ne', or_false, sinh_eq_zero_iff_real,
      mul_eq_zero, hβ, false_or, mem_compl_iff, mem_singleton_iff]
  have _ : NullSingletonClass (gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [hsupp, measure_compl (measurableSet_singleton (0 : ℝ)) (measure_lt_top _ _).ne,
    measure_singleton, tsub_zero]; simp

/-- Strict upper bound `binaryOverlap βBar < 1` for every `βBar : ℝ`. -/
theorem binaryOverlap_lt_one (βBar : ℝ) : binaryOverlap βBar < 1 := by
  have hdiff : 1 - binaryOverlap βBar =
      ∫ z : ℝ, (1 - Real.tanh (βBar * z) ^ 2) ∂gaussianReal 0 1 := by
    rw [binaryOverlap_def, integral_sub (integrable_const 1)
      (integrable_tanh_sq_gaussianReal βBar), integral_const, probReal_univ, one_smul]
  have hsupp : Function.support (fun z : ℝ ↦ 1 - Real.tanh (βBar * z) ^ 2) = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ sub_ne_zero.mpr (tanh_sq_lt_one (βBar * z)).ne'
  have hpos : 0 < ∫ z : ℝ, (1 - Real.tanh (βBar * z) ^ 2) ∂gaussianReal 0 1 := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun _ ↦ sub_nonneg.mpr (tanh_sq_lt_one _).le)
      ((integrable_const 1).sub (integrable_tanh_sq_gaussianReal βBar)), hsupp]; simp
  linarith

/-- Nonnegativity `0 ≤ binaryOverlap βBar` for every `βBar : ℝ`. -/
theorem binaryOverlap_nonneg (βBar : ℝ) : 0 ≤ binaryOverlap βBar :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Continuity of `βBar ↦ binaryOverlap βBar` on `ℝ`. -/
theorem continuous_binaryOverlap : Continuous binaryOverlap := by
  rw [funext binaryOverlap_def]
  refine continuous_of_dominated
    (fun c ↦ ((continuous_tanh_real.comp (continuous_const.mul continuous_id)).pow
      2).aestronglyMeasurable)
    (fun c ↦ ae_of_all _ fun z ↦ ?_) (integrable_const (1 : ℝ))
    (ae_of_all _ fun _ ↦ ((continuous_tanh_real.comp (continuous_id.mul continuous_const)).pow 2))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact (tanh_sq_lt_one (c * z)).le

/-- Strict positivity `0 < posBinaryPerceptronFreeEnergyVal βBar` whenever `0 < βBar`. -/
theorem posBinaryPerceptronFreeEnergyVal_pos {βBar : ℝ} (hβ : 0 < βBar) :
    0 < posBinaryPerceptronFreeEnergyVal βBar := by
  rw [posBinaryPerceptronFreeEnergyVal_def]
  have hint : 0 ≤ ∫ z : ℝ, Real.log (Real.cosh (βBar * z)) ∂gaussianReal 0 1 :=
    integral_nonneg fun z ↦ Real.log_nonneg (Real.one_le_cosh (βBar * z))
  exact div_pos (by linarith [Real.log_pos one_lt_two]) hβ

private lemma sum_bool_exp_isingSpin (t : ℝ) :
    (∑ b : Bool, Real.exp (t * isingSpin b)) = 2 * Real.cosh t := by
  rw [Fintype.sum_bool, isingSpin_true, isingSpin_false, mul_one, mul_neg, mul_one,
    Real.cosh_eq]; ring
private lemma sum_bool_isingSpin_mul_exp (t : ℝ) :
    (∑ b : Bool, isingSpin b * Real.exp (t * isingSpin b)) = 2 * Real.sinh t := by
  rw [Fintype.sum_bool, isingSpin_true, isingSpin_false, one_mul, mul_one, neg_one_mul, mul_neg,
    mul_one, Real.sinh_eq]; ring

/-- Closed-form hypercube partition identity: for any external field `w : Fin n → ℝ`,
`parisiBasePartition (skConfigFamily n) w = 2 ^ n * ∏ j : Fin n, Real.cosh (w j / √(n : ℝ))`. -/
theorem parisiBasePartition_skConfigFamily (n : ℕ) (w : Fin n → ℝ) :
    parisiBasePartition (skConfigFamily n) w = 2 ^ n * ∏ j : Fin n, Real.cosh (w j / √(n : ℝ)) := by
  rw [parisiBasePartition_def]
  let eBool : (Fin n → Bool) ≃ Fin (2 ^ n) :=
    Fintype.equivFinOfCardEq (α := Fin n → Bool) (n := 2 ^ n) (by simp)
  rw [← eBool.sum_comp]
  have hterm : ∀ σ : Fin n → Bool, Real.exp (vecDot (skConfigFamily n (eBool σ)) w) =
      ∏ j : Fin n, Real.exp ((w j / √(n : ℝ)) * isingSpin (σ j)) := fun σ ↦ by
    rw [skConfigFamily_apply, eBool.symm_apply_apply, ← Real.exp_sum, vecDot_def]
    congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by rw [skConfigVec_apply, div_eq_mul_inv]; ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (j : Fin n) (b : Bool) ↦ Real.exp ((w j / √(n : ℝ)) * isingSpin b))]
  simp_rw [sum_bool_exp_isingSpin]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma parisiBasePartition_posConstFamily (n : ℕ) (w : Fin n → ℝ) :
    parisiBasePartition (posConstFamily n) w =
      2 ^ n * Real.exp ((√(n : ℝ))⁻¹ * ∑ j : Fin n, w j) := by
  rw [parisiBasePartition_def]
  have hterm : ∀ k : Fin (2 ^ n), Real.exp (vecDot (posConstFamily n k) w) =
      Real.exp ((√(n : ℝ))⁻¹ * ∑ j : Fin n, w j) :=
    fun _ ↦ by congr 1; simp [vecDot_def, Finset.mul_sum]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]

/-- Closed-form replica-symmetric ($r = 0$) `parisiVecCascade` evaluation for `skConfigFamily n`
at inverse temperature `β = βBar * √(n : ℝ)` when `0 < n` and `q₀ ≤ 1`. -/
theorem parisiVecCascade_skConfigFamily_zero {n : ℕ} (hn : 0 < n) (βBar : ℝ)
    {q₀ : ℝ} (hq1 : q₀ ≤ 1) :
    parisiVecCascade (skConfigFamily n) 0 (βBar * √(n : ℝ)) ![] ![q₀] =
      (n : ℝ) * (βBar ^ 2 * (1 - q₀) / 2 + Real.log 2 +
        ∫ z : ℝ, Real.log (Real.cosh (βBar * √q₀ * z)) ∂gaussianReal 0 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  rw [parisiVecCascade_def, parisiTopBlock_zero, inv_one, one_mul]
  have hpoint : ∀ z : Fin n → ℝ,
      Real.log (parisiZetaVec (skConfigFamily n) 0 (βBar * √(n : ℝ)) ![] ![q₀]
          (fun j ↦ (βBar * √(n : ℝ)) * √(![q₀] 0) * z j)) =
        ((n : ℝ) * (βBar ^ 2 * (1 - q₀) / 2 + Real.log 2)) +
          ∑ j : Fin n, Real.log (Real.cosh (βBar * √q₀ * z j)) := by
    intro z
    rw [parisiZetaVec_eq_exp_mul_reduced (isUnitNormFamily_skConfigFamily hn) 0
      (βBar * √(n : ℝ)) (fun k ↦ Fin.elim0 k) (by simpa [Fin.last] using hq1)]
    change Real.log (Real.exp (1 * ((βBar * √(n : ℝ)) ^ 2 * (1 - q₀) / 2)) *
        parisiBasePartition (skConfigFamily n) (fun j ↦ (βBar * √(n : ℝ)) * √q₀ * z j)) = _
    rw [parisiBasePartition_skConfigFamily]
    have hprod_pos : 0 < ∏ j : Fin n, Real.cosh (((βBar * √(n : ℝ)) * √q₀ * z j) / √(n : ℝ)) :=
      Finset.prod_pos fun _ _ ↦ Real.cosh_pos _
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [Real.log_mul (Real.exp_ne_zero _) (mul_pos h2n_pos hprod_pos).ne',
      Real.log_exp, Real.log_mul h2n_pos.ne' hprod_pos.ne', Real.log_pow,
      Real.log_prod (fun _ _ ↦ (Real.cosh_pos _).ne'), mul_pow, Real.sq_sqrt hn_pos.le]
    simp_rw [show ∀ j : Fin n, ((βBar * √(n : ℝ)) * √q₀ * z j) / √(n : ℝ) = βBar * √q₀ * z j from
      fun _ ↦ by field_simp [hsqrt_ne]]; ring
  simp_rw [hpoint]
  have hint_j : ∀ j : Fin n,
      Integrable (fun z : Fin n → ℝ ↦ Real.log (Real.cosh (βBar * √q₀ * z j))) (gaussVec n) :=
    fun j ↦ integrable_eval_gaussVec (integrable_log_cosh_gaussianReal (βBar * √q₀)) j
  have hcont_lc : Continuous (fun u : ℝ ↦ Real.log (Real.cosh (βBar * √q₀ * u))) :=
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).log
      fun _ ↦ (Real.cosh_pos _).ne'
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ ↦ hint_j j),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ fun j _ ↦ hint_j j]
  simp_rw [integral_eval_gaussVec hcont_lc, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; ring

/-- Closed-form replica-symmetric ($r = 0$) `parisiVecCascade` evaluation for `posConstFamily n`
at inverse temperature `β = βBar * √(n : ℝ)` when `0 < n` and `p₀ ≤ 1`. -/
theorem parisiVecCascade_posConstFamily_zero {n : ℕ} (hn : 0 < n) (βBar : ℝ)
    {p₀ : ℝ} (hp1 : p₀ ≤ 1) :
    parisiVecCascade (posConstFamily n) 0 (βBar * √(n : ℝ)) ![] ![p₀] =
      (n : ℝ) * (βBar ^ 2 * (1 - p₀) / 2 + Real.log 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  rw [parisiVecCascade_def, parisiTopBlock_zero, inv_one, one_mul]
  have hpoint : ∀ z : Fin n → ℝ,
      Real.log (parisiZetaVec (posConstFamily n) 0 (βBar * √(n : ℝ)) ![] ![p₀]
          (fun j ↦ (βBar * √(n : ℝ)) * √(![p₀] 0) * z j)) =
        ((n : ℝ) * (βBar ^ 2 * (1 - p₀) / 2 + Real.log 2)) +
          ∑ j : Fin n, (βBar * √p₀) * z j := by
    intro z
    rw [parisiZetaVec_eq_exp_mul_reduced
      (isPositiveBinaryPerceptronSpecialization_sk_posConst hn).2.isUnitNormFamily 0
      (βBar * √(n : ℝ)) (fun k ↦ Fin.elim0 k) (by simpa [Fin.last] using hp1)]
    change Real.log (Real.exp (1 * ((βBar * √(n : ℝ)) ^ 2 * (1 - p₀) / 2)) *
        parisiBasePartition (posConstFamily n) (fun j ↦ (βBar * √(n : ℝ)) * √p₀ * z j)) = _
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [parisiBasePartition_posConstFamily,
      Real.log_mul (Real.exp_ne_zero _) (mul_pos h2n_pos (Real.exp_pos _)).ne',
      Real.log_exp, Real.log_mul h2n_pos.ne' (Real.exp_ne_zero _), Real.log_pow, Real.log_exp,
      mul_pow, Real.sq_sqrt hn_pos.le, Finset.mul_sum,
      show (∑ x : Fin n, (√(n : ℝ))⁻¹ * ((βBar * √(n : ℝ)) * √p₀ * z x)) =
        ∑ j : Fin n, (βBar * √p₀) * z j from
        Finset.sum_congr rfl fun _ _ ↦ by field_simp [hsqrt_ne]]
    ring
  simp_rw [hpoint]
  have hint_j : ∀ j : Fin n, Integrable (fun z : Fin n → ℝ ↦ (βBar * √p₀) * z j) (gaussVec n) :=
    fun j ↦ integrable_eval_gaussVec
      (((memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl).const_mul
        (βBar * √p₀)) j
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ ↦ hint_j j),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ fun j _ ↦ hint_j j]
  have hzero : ∀ j : Fin n, (∫ z : Fin n → ℝ, (βBar * √p₀) * z j ∂gaussVec n) = 0 := fun j ↦ by
    rw [integral_const_mul, integral_eval_gaussVec (g := fun u : ℝ ↦ u) continuous_id j,
      show (∫ u : ℝ, u ∂gaussianReal 0 1) = 0 from integral_id_gaussianReal, mul_zero]
  simp_rw [hzero, Finset.sum_const_zero, add_zero]

private lemma parisiFreeEnergyCompactN_zero_expand {n l : ℕ} (hn : 0 < n)
    {βBar : ℝ} (hβ : βBar ≠ 0) (x y : Fin l → Fin n → ℝ) {q₀ p₀ : ℝ}
    (hq0 : 0 ≤ q₀) (hq1 : q₀ ≤ 1) (hp1 : p₀ ≤ 1) :
    parisiFreeEnergyCompactN 0 (βBar * √(n : ℝ)) x y ![] ![q₀] ![p₀] =
      ((βBar * (n : ℝ))⁻¹) * (-((n : ℝ) * βBar ^ 2 / 2 * (1 - q₀ * p₀)) +
        parisiVecCascade y 0 (βBar * √(n : ℝ)) ![] ![p₀] +
        parisiVecCascade x 0 (βBar * √(n : ℝ)) ![] ![q₀]) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hqp : q₀ * p₀ ≤ 1 := (mul_le_mul_of_nonneg_left hp1 hq0).trans (by linarith)
  rw [parisiFreeEnergyCompactN_def,
    parisiScalarCascade_eq_traceLimitCore 0 (βBar * √(n : ℝ))
      (fun k ↦ Fin.elim0 k) (by simpa [Fin.last] using hqp) (fun k ↦ Fin.elim0 k),
    parisiTraceLimitCore_zero]
  change ((βBar * √(n : ℝ)) * √(n : ℝ))⁻¹ * (-((βBar * √(n : ℝ)) ^ 2 / 2 * (1 - q₀ * p₀)) +
    parisiVecCascade y 0 (βBar * √(n : ℝ)) ![] ![p₀] +
    parisiVecCascade x 0 (βBar * √(n : ℝ)) ![] ![q₀]) = _
  rw [mul_assoc βBar (√(n : ℝ)) (√(n : ℝ)), Real.mul_self_sqrt hn_pos.le,
    mul_pow, Real.sq_sqrt hn_pos.le]
  field_simp [hβ, hn_pos.ne']

/-- Exact finite-size replica-symmetric ($r = 0$) free energy formula for
`(skConfigFamily n, posConstFamily n)` when `0 ≤ q₀ ≤ 1` and `p₀ ≤ 1`. -/
theorem parisiFreeEnergyCompactN_sk_posConst_eq {n : ℕ} (hn : 0 < n)
    {βBar : ℝ} (hβ : βBar ≠ 0) {q₀ p₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ ≤ 1) (hp1 : p₀ ≤ 1) :
    parisiFreeEnergyCompactN 0 (βBar * √(n : ℝ)) (skConfigFamily n) (posConstFamily n)
        ![] ![q₀] ![p₀] =
      (βBar / 2) * (1 - q₀) * (1 - p₀) +
        (2 * Real.log 2 +
          ∫ z : ℝ, Real.log (Real.cosh (βBar * √q₀ * z)) ∂gaussianReal 0 1) / βBar := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [parisiFreeEnergyCompactN_zero_expand hn hβ _ _ hq0 hq1 hp1,
    parisiVecCascade_posConstFamily_zero hn βBar hp1,
    parisiVecCascade_skConfigFamily_zero hn βBar hq1]
  field_simp [hβ, hn_pos.ne']; ring

/-- At `q₀ = 1`, `parisiFreeEnergyCompactN` for `(skConfigFamily n, posConstFamily n)` equals
`posBinaryPerceptronFreeEnergyVal βBar` independently of `n` and `p₀ ≤ 1`. -/
theorem parisiFreeEnergyCompactN_sk_posConst {n : ℕ} (hn : 0 < n)
    {βBar : ℝ} (hβ : 0 < βBar) {p₀ : ℝ} (hp1 : p₀ ≤ 1) :
    parisiFreeEnergyCompactN 0 (βBar * √(n : ℝ)) (skConfigFamily n) (posConstFamily n)
        ![] ![1] ![p₀] = posBinaryPerceptronFreeEnergyVal βBar := by
  rw [parisiFreeEnergyCompactN_sk_posConst_eq hn hβ.ne' zero_le_one le_rfl hp1,
    posBinaryPerceptronFreeEnergyVal_def, Real.sqrt_one, mul_one, sub_self, mul_zero, zero_mul,
    zero_add]

/-- Thermodynamic limit `n → ∞` of `parisiFreeEnergyCompact` for
`(skConfigFamily n, posConstFamily n)` at `q₀ = 1` equals
`posBinaryPerceptronFreeEnergyVal βBar`. -/
theorem parisiFreeEnergyCompact_sk_posConst {βBar : ℝ} (hβ : 0 < βBar) {p₀ : ℝ} (hp1 : p₀ ≤ 1) :
    parisiFreeEnergyCompact id (fun n ↦ 2 ^ n) 0 (fun n ↦ βBar * √(n : ℝ))
        (fun n ↦ skConfigFamily n) (fun n ↦ posConstFamily n) ![] ![1] ![p₀] =
      posBinaryPerceptronFreeEnergyVal βBar := by
  rw [parisiFreeEnergyCompact_def]
  have hev : (fun n : ℕ ↦ parisiFreeEnergyCompactN 0 (βBar * √(n : ℝ))
      (skConfigFamily n) (posConstFamily n) ![] ![1] ![p₀]) =ᶠ[atTop]
      fun _ ↦ posBinaryPerceptronFreeEnergyVal βBar := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact parisiFreeEnergyCompactN_sk_posConst hn hβ hp1
  exact (tendsto_const_nhds.congr' hev.symm).limUnder_eq

/-! ### 3. Parametric Overlap Derivatives, SK Spin-Glass Fixed Point, and Boltzmann Overlap -/

private lemma hasDerivAt_integral_log_cosh (c : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∫ z : ℝ, Real.log (Real.cosh (u * z)) ∂gaussianReal 0 1)
      (c * (1 - binaryOverlap c)) c := by
  have hmeas_zt : AEStronglyMeasurable (fun z : ℝ ↦ z * Real.tanh (c * z)) (gaussianReal 0 1) :=
    (continuous_id.mul
      (continuous_tanh_real.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  have hF_deriv : HasDerivAt
      (fun u : ℝ ↦ ∫ z : ℝ, Real.log (Real.cosh (u * z)) ∂gaussianReal 0 1)
      (∫ z : ℝ, z * Real.tanh (c * z) ∂gaussianReal 0 1) c := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u z ↦ Real.log (Real.cosh (u * z))) (F' := fun u z ↦ z * Real.tanh (u * z))
      (s := Set.univ) (bound := fun z : ℝ ↦ |z|) Filter.univ_mem
      (Eventually.of_forall fun u ↦ (integrable_log_cosh_gaussianReal u).aestronglyMeasurable)
      (integrable_log_cosh_gaussianReal c) hmeas_zt (ae_of_all _ fun z u _ ↦ ?_)
      integrable_abs_gaussianReal (ae_of_all _ fun z u _ ↦ ?_)).2
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg z) (abs_tanh_le_one (u * z))
    · change HasDerivAt ((fun w ↦ Real.log (Real.cosh w)) ∘ fun t : ℝ ↦ t * z) _ u
      exact ((hasDerivAt_log_cosh (u * z)).comp u
        (((hasDerivAt_id u).mul_const z).congr_deriv (one_mul z))).congr_deriv (by ring)
  set φ : ℝ → ℝ := fun z ↦ Real.tanh (c * z)
  have hφ_deriv : ∀ z : ℝ, HasDerivAt φ (c * (1 - Real.tanh (c * z) ^ 2)) z := fun z ↦ by
    change HasDerivAt (Real.tanh ∘ fun t : ℝ ↦ c * t) _ z
    exact ((hasDerivAt_tanh_real (c * z)).comp z
      (((hasDerivAt_id z).const_mul c).congr_deriv (mul_one c))).congr_deriv (by ring)
  have hderiv_eq : deriv φ = fun z ↦ c * (1 - Real.tanh (c * z) ^ 2) :=
    funext fun z ↦ (hφ_deriv z).deriv
  have hzφ_int : Integrable (fun z ↦ z * φ z) (gaussianReal 0 1) :=
    integrable_abs_gaussianReal.mono' hmeas_zt (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg z) (abs_tanh_le_one (c * z)))
  have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal φ
    (fun z ↦ (hφ_deriv z).differentiableAt) hzφ_int (by
      rw [hderiv_eq]
      exact ((integrable_const 1).sub (integrable_tanh_sq_gaussianReal c)).const_mul c)
  rw [hderiv_eq, integral_const_mul, integral_sub (integrable_const 1)
    (integrable_tanh_sq_gaussianReal c), integral_const, probReal_univ, one_smul,
    ← binaryOverlap_def] at hibp
  exact hF_deriv.congr_deriv hibp

private lemma hasDerivAt_rsFreeEnergy_aux {βBar : ℝ} (hβ : 0 < βBar)
    {u₀ : ℝ} (hu₀ : 0 < u₀) (v₀ C : ℝ) :
    HasDerivAt
      (fun u ↦ (βBar / 2) * (1 - u) * (1 - v₀) +
        (C + ∫ z : ℝ, Real.log (Real.cosh (βBar * √u * z)) ∂gaussianReal 0 1) / βBar)
      ((βBar / 2) * (v₀ - binaryOverlap (βBar * √u₀))) u₀ := by
  have hsqrt_pos : 0 < √u₀ := Real.sqrt_pos.mpr hu₀
  have h1 : HasDerivAt (fun u ↦ (βBar / 2) * (1 - u) * (1 - v₀))
      (-(βBar / 2) * (1 - v₀)) u₀ :=
    ((((hasDerivAt_const u₀ (1 : ℝ)).sub (hasDerivAt_id u₀)).const_mul
      (βBar / 2)).mul_const (1 - v₀)).congr_deriv (by ring)
  have hI : HasDerivAt
      (fun u ↦ ∫ z : ℝ, Real.log (Real.cosh (βBar * √u * z)) ∂gaussianReal 0 1)
      ((βBar * √u₀ * (1 - binaryOverlap (βBar * √u₀))) * (βBar * (1 / (2 * √u₀)))) u₀ := by
    change HasDerivAt
      ((fun c : ℝ ↦ ∫ z : ℝ, Real.log (Real.cosh (c * z)) ∂gaussianReal 0 1) ∘
        fun u : ℝ ↦ βBar * √u) _ u₀
    exact (hasDerivAt_integral_log_cosh (βBar * √u₀)).comp u₀
      ((Real.hasDerivAt_sqrt hu₀.ne').const_mul βBar)
  have h2 : HasDerivAt
      (fun u ↦ (C + ∫ z : ℝ, Real.log (Real.cosh (βBar * √u * z)) ∂gaussianReal 0 1) / βBar)
      ((βBar / 2) * (1 - binaryOverlap (βBar * √u₀))) u₀ :=
    (((hI.const_add C).div_const βBar).congr_deriv (by field_simp [hβ.ne', hsqrt_pos.ne']))
  exact (h1.add h2).congr_deriv (by ring)

/-- Exact partial derivative with respect to `q₀ ∈ Ioo 0 1` of `parisiFreeEnergyCompactN` on
`(skConfigFamily n, posConstFamily n)`. -/
theorem hasDerivAt_parisiFreeEnergyCompactN_sk_posConst_q0 {n : ℕ} (hn : 0 < n)
    {βBar : ℝ} (hβ : 0 < βBar) {q₀ : ℝ} (hq₀ : q₀ ∈ Ioo (0 : ℝ) 1) {p₀ : ℝ} (hp1 : p₀ ≤ 1) :
    HasDerivAt (fun q ↦ parisiFreeEnergyCompactN 0 (βBar * √(n : ℝ))
      (skConfigFamily n) (posConstFamily n) ![] ![q] ![p₀])
      ((βBar / 2) * (p₀ - binaryOverlap (βBar * √q₀))) q₀ := by
  refine (hasDerivAt_rsFreeEnergy_aux hβ hq₀.1 p₀ (2 * Real.log 2)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hq₀.1 hq₀.2] with q hq
  exact parisiFreeEnergyCompactN_sk_posConst_eq hn hβ.ne' hq.1.le hq.2.le hp1

/-- At `q₀ = 1`, the partial derivative with respect to `p₀` (`p₀ < 1`) of
`parisiFreeEnergyCompactN` on `(skConfigFamily n, posConstFamily n)` vanishes identically. -/
theorem hasDerivAt_parisiFreeEnergyCompactN_sk_posConst_p0 {n : ℕ} (hn : 0 < n)
    {βBar : ℝ} (hβ : 0 < βBar) {p₀ : ℝ} (hp₀ : p₀ < 1) :
    HasDerivAt (fun p ↦ parisiFreeEnergyCompactN 0 (βBar * √(n : ℝ))
      (skConfigFamily n) (posConstFamily n) ![] ![1] ![p]) 0 p₀ := by
  refine (hasDerivAt_const p₀ (posBinaryPerceptronFreeEnergyVal βBar)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hp₀] with p hp
  exact parisiFreeEnergyCompactN_sk_posConst hn hβ hp.le

/-- Exact finite-size replica-symmetric ($r = 0$) free energy formula for the symmetric hypercube
model `(skConfigFamily n, skConfigFamily n)` when `0 ≤ q₀ ≤ 1` and `p₀ ≤ 1`. -/
theorem parisiFreeEnergyCompactN_sk_eq {n : ℕ} (hn : 0 < n)
    {βBar : ℝ} (hβ : βBar ≠ 0) {q₀ p₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ ≤ 1) (hp1 : p₀ ≤ 1) :
    parisiFreeEnergyCompactN 0 (βBar * √(n : ℝ)) (skConfigFamily n) (skConfigFamily n)
        ![] ![q₀] ![p₀] =
      (βBar / 2) * (1 - q₀) * (1 - p₀) + (2 * Real.log 2 +
        (∫ z : ℝ, Real.log (Real.cosh (βBar * √p₀ * z)) ∂gaussianReal 0 1) +
        (∫ z : ℝ, Real.log (Real.cosh (βBar * √q₀ * z)) ∂gaussianReal 0 1)) / βBar := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [parisiFreeEnergyCompactN_zero_expand hn hβ _ _ hq0 hq1 hp1,
    parisiVecCascade_skConfigFamily_zero hn βBar hp1,
    parisiVecCascade_skConfigFamily_zero hn βBar hq1]
  field_simp [hβ, hn_pos.ne']; ring

/-- Exact partial derivative with respect to `q₀ ∈ Ioo 0 1` of `parisiFreeEnergyCompactN` on the
symmetric hypercube model `(skConfigFamily n, skConfigFamily n)`. -/
theorem hasDerivAt_parisiFreeEnergyCompactN_sk_q0 {n : ℕ} (hn : 0 < n)
    {βBar : ℝ} (hβ : 0 < βBar) {q₀ : ℝ} (hq₀ : q₀ ∈ Ioo (0 : ℝ) 1) {p₀ : ℝ} (hp1 : p₀ ≤ 1) :
    HasDerivAt (fun q ↦ parisiFreeEnergyCompactN 0 (βBar * √(n : ℝ))
      (skConfigFamily n) (skConfigFamily n) ![] ![q] ![p₀])
      ((βBar / 2) * (p₀ - binaryOverlap (βBar * √q₀))) q₀ := by
  set C₀ : ℝ := 2 * Real.log 2 + ∫ z : ℝ, Real.log (Real.cosh (βBar * √p₀ * z)) ∂gaussianReal 0 1
  refine (hasDerivAt_rsFreeEnergy_aux hβ hq₀.1 p₀ C₀).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hq₀.1 hq₀.2] with q hq
  exact parisiFreeEnergyCompactN_sk_eq hn hβ.ne' hq.1.le hq.2.le hp1

/-- Exact partial derivative with respect to `p₀ ∈ Ioo 0 1` of `parisiFreeEnergyCompactN` on the
symmetric hypercube model `(skConfigFamily n, skConfigFamily n)`. -/
theorem hasDerivAt_parisiFreeEnergyCompactN_sk_p0 {n : ℕ} (hn : 0 < n)
    {βBar : ℝ} (hβ : 0 < βBar) {q₀ : ℝ} (hq₀ : q₀ ∈ Icc (0 : ℝ) 1)
    {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun p ↦ parisiFreeEnergyCompactN 0 (βBar * √(n : ℝ))
      (skConfigFamily n) (skConfigFamily n) ![] ![q₀] ![p])
      ((βBar / 2) * (q₀ - binaryOverlap (βBar * √p₀))) p₀ := by
  set C₁ : ℝ := 2 * Real.log 2 + ∫ z : ℝ, Real.log (Real.cosh (βBar * √q₀ * z)) ∂gaussianReal 0 1
  refine (hasDerivAt_rsFreeEnergy_aux hβ hp₀.1 q₀ C₁).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hp₀.1 hp₀.2] with p hp
  rw [parisiFreeEnergyCompactN_sk_eq hn hβ.ne' hq₀.1 hq₀.2 hp.2.le]; dsimp [C₁]; ring

private lemma tanh_lt_self_of_pos {u : ℝ} (hu : 0 < u) : Real.tanh u < u := by
  let g : ℝ → ℝ := fun t ↦ t - Real.tanh t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.tanh t ^ 2) t := fun t ↦
    ((hasDerivAt_id t).sub (hasDerivAt_tanh_real t)).congr_deriv (by ring)
  have hsmono : StrictMonoOn g (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_id.sub continuous_tanh_real).continuousOn fun t ht ↦ by
      rw [interior_Ici, Set.mem_Ioi] at ht; rw [(hg_deriv t).deriv, Real.tanh_eq_sinh_div_cosh]
      exact sq_pos_of_ne_zero (div_ne_zero ((sinh_eq_zero_iff_real t).not.mpr ht.ne')
        (Real.cosh_pos t).ne')
  have hlt : g 0 < g u := hsmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu.le) hu
  have hg0 : g 0 = 0 := by simp [g]
  linarith [show g u = u - Real.tanh u from rfl]
private lemma tanh_sq_lt_sq_of_ne_zero {u : ℝ} (hu : u ≠ 0) : Real.tanh u ^ 2 < u ^ 2 := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · have hpos : 0 < -u := neg_pos.mpr h
    have h0 : 0 ≤ Real.tanh (-u) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr hpos.le) (Real.cosh_pos _).le
    have hsq := pow_lt_pow_left₀ (tanh_lt_self_of_pos hpos) h0 (by norm_num : 2 ≠ 0)
    rwa [tanh_neg_eq, neg_sq, neg_sq] at hsq
  · exact absurd rfl hu
  · have h0 : 0 ≤ Real.tanh u := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr h.le) (Real.cosh_pos _).le
    exact pow_lt_pow_left₀ (tanh_lt_self_of_pos h) h0 (by norm_num : 2 ≠ 0)
private lemma tanh_sq_le_sq (u : ℝ) : Real.tanh u ^ 2 ≤ u ^ 2 := by
  by_cases hu : u = 0
  · subst hu; simp
  · exact (tanh_sq_lt_sq_of_ne_zero hu).le
private lemma sub_cubic_le_tanh_of_nonneg {u : ℝ} (hu : 0 ≤ u) : u - u ^ 3 / 3 ≤ Real.tanh u := by
  let g : ℝ → ℝ := fun t ↦ Real.tanh t - (t - t ^ 3 / 3)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t ^ 2 - Real.tanh t ^ 2) t := fun t ↦ by
    have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t :=
      ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring)
    exact ((hasDerivAt_tanh_real t).sub ((hasDerivAt_id t).sub h3)).congr_deriv (by ring)
  have h0 : g 0 ≤ g u := monotone_of_deriv_nonneg (fun t ↦ (hg_deriv t).differentiableAt)
    (fun t ↦ by rw [(hg_deriv t).deriv]; linarith [tanh_sq_le_sq t]) hu
  have hg0 : g 0 = 0 := by simp [g]
  linarith [show g u = Real.tanh u - (u - u ^ 3 / 3) from rfl]
private lemma sq_sub_quartic_le_tanh_sq (u : ℝ) :
    u ^ 2 - (2 / 3 : ℝ) * u ^ 4 ≤ Real.tanh u ^ 2 := by
  suffices h : ∀ v ≥ 0, v ^ 2 - (2 / 3 : ℝ) * v ^ 4 ≤ Real.tanh v ^ 2 by
    have hv := h |u| (abs_nonneg u)
    have h4 : |u| ^ 4 = u ^ 4 := by calc |u| ^ 4 = (|u| ^ 2) ^ 2 := by ring
      _ = u ^ 4 := by rw [sq_abs]; ring
    have ht : Real.tanh |u| ^ 2 = Real.tanh u ^ 2 := by
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu]
      · rw [abs_of_nonpos hu, tanh_neg_eq, neg_sq]
    rwa [sq_abs, h4, ht] at hv
  intro v hv
  by_cases hsmall : v ^ 2 ≤ 3 / 2
  · have hsq : (v - v ^ 3 / 3) ^ 2 ≤ Real.tanh v ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self (by nlinarith : 0 ≤ v - v ^ 3 / 3)
        (sub_cubic_le_tanh_of_nonneg hv)
    nlinarith [sq_nonneg (v ^ 3)]
  · push Not at hsmall
    exact (show v ^ 2 - (2 / 3 : ℝ) * v ^ 4 ≤ 0 by nlinarith [sq_nonneg v]).trans (sq_nonneg _)
private lemma integrable_sq_gaussianReal : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := by
  simpa only [id_eq] using (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq
private lemma integral_sq_gaussianReal_zero_one : (∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1) = 1 := by
  have hderiv : deriv (fun z : ℝ ↦ z) = fun _ ↦ (1 : ℝ) := funext fun z ↦ (hasDerivAt_id z).deriv
  have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    (fun z : ℝ ↦ z) (fun z ↦ (hasDerivAt_id z).differentiableAt)
    (by simpa only [sq] using integrable_sq_gaussianReal) (by rw [hderiv]; exact integrable_const 1)
  rw [hderiv, integral_const, probReal_univ, one_smul] at hibp; simpa only [sq] using hibp

/-- High-temperature sharpness (`0 ≤ βBar ≤ 1`): for every `p > 0`,
`binaryOverlap (βBar * √p) < p`, so no strictly positive SK fixed point exists at or above the
critical temperature (`βBar ≤ 1`). -/
theorem binaryOverlap_lt_self_of_le_one {βBar : ℝ} (hβ0 : 0 ≤ βBar) (hβ1 : βBar ≤ 1)
    {p : ℝ} (hp : 0 < p) : binaryOverlap (βBar * √p) < p := by
  by_cases hβz : βBar = 0
  · subst hβz; simpa using hp
  set c : ℝ := βBar * √p
  have hc_pos : 0 < c := mul_pos (lt_of_le_of_ne hβ0 (Ne.symm hβz)) (Real.sqrt_pos.mpr hp)
  have hc_sq : c ^ 2 ≤ p := by
    dsimp [c]; rw [mul_pow, Real.sq_sqrt hp.le]; nlinarith [show βBar ^ 2 ≤ 1 by nlinarith]
  have hrew : (fun z : ℝ ↦ (c * z) ^ 2) = fun z ↦ c ^ 2 * z ^ 2 := funext fun _ ↦ by ring
  have hint_sq : Integrable (fun z : ℝ ↦ (c * z) ^ 2) (gaussianReal 0 1) := by
    rw [hrew]; exact integrable_sq_gaussianReal.const_mul (c ^ 2)
  have hm2 : (∫ z : ℝ, (c * z) ^ 2 ∂gaussianReal 0 1) = c ^ 2 := by
    rw [hrew, integral_const_mul, integral_sq_gaussianReal_zero_one, mul_one]
  have hsub : (∫ z : ℝ, (c * z) ^ 2 ∂gaussianReal 0 1) - binaryOverlap c =
      ∫ z : ℝ, ((c * z) ^ 2 - Real.tanh (c * z) ^ 2) ∂gaussianReal 0 1 := by
    rw [binaryOverlap_def, integral_sub hint_sq (integrable_tanh_sq_gaussianReal c)]
  have hpos : 0 < ∫ z : ℝ, ((c * z) ^ 2 - Real.tanh (c * z) ^ 2) ∂gaussianReal 0 1 := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun z ↦ sub_nonneg.mpr (tanh_sq_le_sq (c * z)))
      (hint_sq.sub (integrable_tanh_sq_gaussianReal c))]
    have hsupp : Function.support (fun z : ℝ ↦ (c * z) ^ 2 - Real.tanh (c * z) ^ 2) =
        ({0} : Set ℝ)ᶜ := by
      ext z; simp only [Function.mem_support, mem_compl_iff, mem_singleton_iff]
      exact ⟨fun h hz ↦ by subst hz; simp at h, fun hz ↦
        sub_ne_zero.mpr (tanh_sq_lt_sq_of_ne_zero (mul_ne_zero hc_pos.ne' hz)).ne'⟩
    have _ : NullSingletonClass (gaussianReal 0 1) :=
      ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [hsupp, measure_compl (measurableSet_singleton (0 : ℝ)) (measure_lt_top _ _).ne,
      measure_singleton, tsub_zero]; simp
  linarith

/-- In the Sherrington–Kirkpatrick spin-glass regime (`1 < βBar`), there exists a strictly interior
fixed point `p_sk ∈ Ioo 0 1` satisfying `p_sk = binaryOverlap (βBar * √p_sk)`. -/
theorem exists_sk_interior_fixedPoint {βBar : ℝ} (hβ : 1 < βBar) :
    ∃ p_sk ∈ Ioo (0 : ℝ) 1, p_sk = binaryOverlap (βBar * √p_sk) := by
  have hβ0 : 0 < βBar := zero_lt_one.trans hβ
  have hβ_sq : 1 < βBar ^ 2 := by nlinarith
  have hint4 : Integrable (fun z : ℝ ↦ z ^ 4) (gaussianReal 0 1) := by
    have h4 := (memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by simp)).integrable_norm_pow
      (by norm_num)
    have heq : (fun z : ℝ ↦ ‖id z‖ ^ 4) = fun z : ℝ ↦ z ^ 4 := funext fun z ↦ by
      rw [id_eq, Real.norm_eq_abs]; calc |z| ^ 4 = (|z| ^ 2) ^ 2 := by ring
        _ = z ^ 4 := by rw [sq_abs]; ring
    rwa [heq] at h4
  set M₄ : ℝ := ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1
  have hM₄_nonneg : 0 ≤ M₄ := integral_nonneg fun _ ↦ by positivity
  have hlow : ∀ p : ℝ, 0 ≤ p →
      p * (βBar ^ 2 - (2 / 3 : ℝ) * βBar ^ 4 * M₄ * p) ≤ binaryOverlap (βBar * √p) := by
    intro p hp; set c : ℝ := βBar * √p
    have hc2 : c ^ 2 = βBar ^ 2 * p := by dsimp [c]; rw [mul_pow, Real.sq_sqrt hp]
    have hc4 : c ^ 4 = βBar ^ 4 * p ^ 2 := by calc c ^ 4 = (c ^ 2) ^ 2 := by ring
      _ = βBar ^ 4 * p ^ 2 := by rw [hc2]; ring
    have h1 : Integrable (fun z : ℝ ↦ c ^ 2 * z ^ 2 - ((2 / 3 : ℝ) * c ^ 4) * z ^ 4)
        (gaussianReal 0 1) :=
      (integrable_sq_gaussianReal.const_mul (c ^ 2)).sub (hint4.const_mul ((2 / 3 : ℝ) * c ^ 4))
    have hmono := integral_mono h1 (integrable_tanh_sq_gaussianReal c) fun z ↦ by
      simpa [mul_pow, mul_assoc] using sq_sub_quartic_le_tanh_sq (c * z)
    rw [integral_sub (integrable_sq_gaussianReal.const_mul _) (hint4.const_mul _),
      integral_const_mul, integral_const_mul, integral_sq_gaussianReal_zero_one, mul_one,
      ← binaryOverlap_def, hc2, hc4] at hmono; linarith
  set K : ℝ := (2 / 3 : ℝ) * βBar ^ 4 * M₄ + 1
  have hK_pos : 0 < K := by positivity
  set p₁ : ℝ := min (1 / 2) ((βBar ^ 2 - 1) / (2 * K))
  have hp₁_pos : 0 < p₁ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hp₁_lt_one : p₁ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hp₁_K : ((2 / 3 : ℝ) * βBar ^ 4 * M₄) * p₁ < (βBar ^ 2 - 1) / 2 :=
    (mul_lt_mul_of_pos_right (by dsimp [K]; linarith) hp₁_pos).trans_le
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le).trans_eq
        (by field_simp [hK_pos.ne']))
  have hfp₁ : p₁ < binaryOverlap (βBar * √p₁) := by nlinarith [hlow p₁ hp₁_pos.le]
  have hf1 : binaryOverlap (βBar * √(1 : ℝ)) < 1 := binaryOverlap_lt_one _
  let g : ℝ → ℝ := fun p ↦ binaryOverlap (βBar * √p) - p
  have h0_mem : (0 : ℝ) ∈ Icc (g 1) (g p₁) := ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
  obtain ⟨p_sk, hp_mem, hp_eq⟩ := intermediate_value_Icc' hp₁_lt_one.le
    (((continuous_binaryOverlap.comp (continuous_const.mul Real.continuous_sqrt)).sub
      continuous_id).continuousOn) h0_mem
  have hpsk_eq : p_sk = binaryOverlap (βBar * √p_sk) := by dsimp [g] at hp_eq; linarith
  exact ⟨p_sk, ⟨lt_of_lt_of_le hp₁_pos hp_mem.1,
    lt_of_le_of_ne hp_mem.2 fun h ↦ by subst h; linarith⟩, hpsk_eq⟩

/-- At any interior SK fixed point `p_sk ∈ Ioo 0 1` satisfying
`p_sk = binaryOverlap (βBar * √p_sk)`, both two-sided partial derivatives of
`parisiFreeEnergyCompactN` on `(skConfigFamily n, skConfigFamily n)` vanish identically. -/
theorem deriv_parisiFreeEnergyCompactN_sk_at_fixedPoint {n : ℕ} (hn : 0 < n)
    {βBar : ℝ} (hβ : 0 < βBar) {p_sk : ℝ} (hp_mem : p_sk ∈ Ioo (0 : ℝ) 1)
    (hfp : p_sk = binaryOverlap (βBar * √p_sk)) :
    deriv (fun q ↦ parisiFreeEnergyCompactN 0 (βBar * √(n : ℝ))
        (skConfigFamily n) (skConfigFamily n) ![] ![q] ![p_sk]) p_sk = 0 ∧
      deriv (fun p ↦ parisiFreeEnergyCompactN 0 (βBar * √(n : ℝ))
        (skConfigFamily n) (skConfigFamily n) ![] ![p_sk] ![p]) p_sk = 0 := by
  rw [(hasDerivAt_parisiFreeEnergyCompactN_sk_q0 hn hβ hp_mem hp_mem.2.le).deriv,
    (hasDerivAt_parisiFreeEnergyCompactN_sk_p0 hn hβ ⟨hp_mem.1.le, hp_mem.2.le⟩ hp_mem).deriv,
    ← hfp, sub_self, mul_zero]; exact ⟨rfl, rfl⟩

private lemma boltzmann_sk_site_expect {n : ℕ} (hn : 0 < n) (c : ℝ) (z : Fin n → ℝ) (j : Fin n) :
    (∑ i₁ : Fin (2 ^ n),
        (Real.exp (c * √(n : ℝ) * vecDot (skConfigFamily n i₁) z) /
          parisiBasePartition (skConfigFamily n) (fun k ↦ c * √(n : ℝ) * z k)) *
        skConfigFamily n i₁ j) = (√(n : ℝ))⁻¹ * Real.tanh (c * z j) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  set w : Fin n → ℝ := fun k ↦ c * √(n : ℝ) * z k
  let eBool : (Fin n → Bool) ≃ Fin (2 ^ n) :=
    Fintype.equivFinOfCardEq (α := Fin n → Bool) (n := 2 ^ n) (by simp)
  have hZ : parisiBasePartition (skConfigFamily n) w = ∏ k : Fin n, (2 * Real.cosh (c * z k)) := by
    rw [parisiBasePartition_skConfigFamily]
    simp_rw [show ∀ k : Fin n, w k / √(n : ℝ) = c * z k from
      fun _ ↦ by dsimp [w]; field_simp [hsqrt_ne]]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hZ_ne : parisiBasePartition (skConfigFamily n) w ≠ 0 := by
    rw [hZ]; exact (Finset.prod_pos fun _ _ ↦ mul_pos zero_lt_two (Real.cosh_pos _)).ne'
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_eq_iff hZ_ne, hZ, ← eBool.sum_comp]
  have hnum : ∀ σ : Fin n → Bool,
      Real.exp (c * √(n : ℝ) * vecDot (skConfigFamily n (eBool σ)) z) *
          skConfigFamily n (eBool σ) j =
        (√(n : ℝ))⁻¹ * ∏ k : Fin n, ((if k = j then isingSpin (σ k) else 1) *
          Real.exp ((c * z k) * isingSpin (σ k))) := fun σ ↦ by
    rw [skConfigFamily_apply n (eBool σ), eBool.symm_apply_apply, skConfigVec_apply,
      Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [← Real.exp_sum, show c * √(n : ℝ) * vecDot (skConfigVec σ) z =
      ∑ k : Fin n, (c * z k) * isingSpin (σ k) from by
      rw [vecDot_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [skConfigVec_apply]; field_simp [hsqrt_ne]]
    ring
  simp_rw [hnum, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (k : Fin n) (b : Bool) ↦
    (if k = j then isingSpin b else 1) * Real.exp ((c * z k) * isingSpin b))]
  have hfactor : ∀ k : Fin n,
      (∑ b : Bool, (if k = j then isingSpin b else 1) * Real.exp ((c * z k) * isingSpin b)) =
        if k = j then 2 * Real.sinh (c * z k) else 2 * Real.cosh (c * z k) := fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simp only [↓reduceIte]; exact sum_bool_isingSpin_mul_exp (c * z k)
    · simp only [hkj, ↓reduceIte, one_mul]; exact sum_bool_exp_isingSpin (c * z k)
  simp_rw [hfactor]; rw [mul_assoc]; congr 1
  have hrhs : Real.tanh (c * z j) * (∏ k : Fin n, (2 * Real.cosh (c * z k))) =
      ∏ k : Fin n, ((if k = j then Real.tanh (c * z k) else 1) * (2 * Real.cosh (c * z k))) := by
    symm; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp
  rw [hrhs]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hkj : k = j
  · subst hkj; simp only [↓reduceIte, Real.tanh_eq_sinh_div_cosh]
    have hc := (Real.cosh_pos (c * z k)).ne'; field_simp [hc]
  · simp [hkj]

/-- Under an external Gaussian field `z ~ gaussVec n` (`0 < n`), the Boltzmann two-replica overlap
expectation of `skConfigFamily n` equals `binaryOverlap c`. -/
theorem integral_boltzmann_sk_overlap_eq_binaryOverlap {n : ℕ} (hn : 0 < n) (c : ℝ) :
    (∫ z : Fin n → ℝ,
        (∑ i₁ : Fin (2 ^ n), ∑ p₁ : Fin (2 ^ n),
          (Real.exp (c * √(n : ℝ) * vecDot (skConfigFamily n i₁) z) /
            parisiBasePartition (skConfigFamily n) (fun j ↦ c * √(n : ℝ) * z j)) *
          (Real.exp (c * √(n : ℝ) * vecDot (skConfigFamily n p₁) z) /
            parisiBasePartition (skConfigFamily n) (fun j ↦ c * √(n : ℝ) * z j)) *
          vecDot (skConfigFamily n i₁) (skConfigFamily n p₁)) ∂gaussVec n) =
      binaryOverlap c := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpoint : ∀ z : Fin n → ℝ,
      (∑ i₁ : Fin (2 ^ n), ∑ p₁ : Fin (2 ^ n),
        (Real.exp (c * √(n : ℝ) * vecDot (skConfigFamily n i₁) z) /
          parisiBasePartition (skConfigFamily n) (fun j ↦ c * √(n : ℝ) * z j)) *
        (Real.exp (c * √(n : ℝ) * vecDot (skConfigFamily n p₁) z) /
          parisiBasePartition (skConfigFamily n) (fun j ↦ c * √(n : ℝ) * z j)) *
        vecDot (skConfigFamily n i₁) (skConfigFamily n p₁)) =
      (n : ℝ)⁻¹ * ∑ j : Fin n, Real.tanh (c * z j) ^ 2 := by
    intro z
    set w : Fin (2 ^ n) → ℝ := fun i ↦
      Real.exp (c * √(n : ℝ) * vecDot (skConfigFamily n i) z) /
        parisiBasePartition (skConfigFamily n) (fun j ↦ c * √(n : ℝ) * z j)
    have hsq_j : ∀ j : Fin n, (∑ i₁ : Fin (2 ^ n), w i₁ * skConfigFamily n i₁ j) ^ 2 =
        ∑ i₁ : Fin (2 ^ n), ∑ p₁ : Fin (2 ^ n),
          (w i₁ * w p₁) * (skConfigFamily n i₁ j * skConfigFamily n p₁ j) := fun _ ↦ by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum : (∑ j : Fin n, (∑ i₁ : Fin (2 ^ n), w i₁ * skConfigFamily n i₁ j) ^ 2) =
        ∑ i₁ : Fin (2 ^ n), ∑ p₁ : Fin (2 ^ n),
          w i₁ * w p₁ * vecDot (skConfigFamily n i₁) (skConfigFamily n p₁) := by
      simp_rw [hsq_j]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, vecDot_def])
    rw [← hsum]; dsimp only [w]
    simp_rw [boltzmann_sk_site_expect hn c z, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le,
      ← Finset.mul_sum]
  simp_rw [hpoint]
  have hint_j : ∀ j : Fin n,
      Integrable (fun z : Fin n → ℝ ↦ Real.tanh (c * z j) ^ 2) (gaussVec n) :=
    fun j ↦ integrable_eval_gaussVec (integrable_tanh_sq_gaussianReal c) j
  have hcont_t : Continuous (fun u : ℝ ↦ Real.tanh (c * u) ^ 2) :=
    (continuous_tanh_real.comp (continuous_const.mul continuous_id)).pow 2
  rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hint_j j]
  simp_rw [integral_eval_gaussVec hcont_t, ← binaryOverlap_def, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']

end Papers.arxiv_2311_18106

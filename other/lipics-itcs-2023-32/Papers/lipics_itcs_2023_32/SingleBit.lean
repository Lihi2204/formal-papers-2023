module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Anna Gál, Sophie
   Laplante, Rajat Mittal, and Anupa Sunny, "Certificate Games", lipics-itcs-2023-32, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.32. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.SpectralSensitivity
public import Papers.lipics_itcs_2023_32.Measures
public import Papers.lipics_itcs_2023_32.UpperBounds
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Bit Certificate Games, Sensitivity, and Spectral Sensitivity

This module formalizes Section 7 of *Certificate Games* (Chakraborty, Gál, Laplante, Mittal,
Sunny, ITCS 2023):

- Partial sensitivity (`partialSensitivity`) and partial spectral sensitivity
  (`partialSpectralSensitivity`), proved equal to `Cslib.BitString.sensitivity` and
  `Cslib.BitString.spectralSensitivity` on total Boolean functions.
- **Equations (1)–(2)**: Single-bit adversary bound `MM_{[1]}(f)` (`singleBitMM`) and its
  equivalent probability formulation (`singleBitMM_eq_prob_formulation`).
- **Theorem 33**: `λ(f) = MM_{[1]}(f)` (`partialSpectralSensitivity_eq_singleBitMM`,
  `spectralSensitivity_eq_singleBitMM`), proved unconditionally via the perturbed symmetric
  adjacency matrix `A_ε = A_f + ε J` and `Matrix.IsHermitian.eigenvectorBasis`.
- **Definition 34**: Single-bit private-coin certificate game complexity `CG_{[1]}(f)`
  (`singleBitPrivateCG`).
- **Definition 35**: Single-bit public-coin certificate game complexity `CG_{[1]}^{pub}(f)`
  (`singleBitPublicCG`).
- **Definition 36**: Single-bit fractional and expectational certificate complexities
  `FC_{[1]}(f)` (`singleBitFC`) and `EC_{[1]}(f)` (`singleBitEC`).
- **Proposition 37**: `s(f) = FC_{[1]}(f) = EC_{[1]}(f)` (`singleBit_sensitivity_eq_fc_eq_ec`).
- **Theorem 38**:
  1. `s(f) ≤ CG_{[1]}^{pub}(f) ≤ e² · s(f)` (`singleBitPublicCG_bounds`).
  2. `CG_{[1]}(f) = λ(f)²` (`singleBitPrivateCG_eq_spectralSensitivity_sq`).
-/

public section

namespace Papers.lipics_itcs_2023_32

open Cslib Cslib.BitString Finset Function Matrix
open scoped BigOperators Matrix RealInnerProductSpace

/-! ## Partial sensitivity and partial spectral sensitivity -/

/-- A coordinate `i` is sensitive for a partial Boolean function `f` at `x` when both `x` and
`x^(i)` are in the domain of `f` and receive different Boolean values. -/
@[expose] def IsPartialSensitiveCoord {n : ℕ} (f : PartialBooleanFunction n) (x : BitString n)
    (i : Fin n) : Prop :=
  (f x).isSome ∧ (f (Function.update x i (!x i))).isSome ∧ f x ≠ f (Function.update x i (!x i))

instance {n : ℕ} (f : PartialBooleanFunction n) (x : BitString n) (i : Fin n) :
    Decidable (IsPartialSensitiveCoord f x i) := by
  unfold IsPartialSensitiveCoord; infer_instance

theorem isPartialSensitiveCoord_update_not_iff {n : ℕ} {f : PartialBooleanFunction n}
    {x : BitString n} {i : Fin n} :
    IsPartialSensitiveCoord f (Function.update x i (!x i)) i ↔ IsPartialSensitiveCoord f x i := by
  have hinv : Function.update (Function.update x i (!x i)) i (!(Function.update x i (!x i) i)) =
      x := by
    simp only [Function.update_self, Bool.not_not, Function.update_idem, Function.update_eq_self]
  simp only [IsPartialSensitiveCoord, hinv]
  tauto

theorem isPartialSensitiveCoord_ofTotal {n : ℕ} (f : BooleanFunction n) (x : BitString n)
    (i : Fin n) :
    IsPartialSensitiveCoord (ofTotal f) x i ↔ IsSensitiveCoord f x i := by
  change ((ofTotal f x).isSome ∧ (ofTotal f (Function.update x i (!x i))).isSome ∧
    ofTotal f x ≠ ofTotal f (Function.update x i (!x i))) ↔
    f (Function.update x i (!x i)) ≠ f x
  simp [ne_comm]

/-- Sensitive coordinates of a partial Boolean function `f` at `x`. -/
@[expose] def partialSensitiveCoords {n : ℕ} (f : PartialBooleanFunction n) (x : BitString n) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => IsPartialSensitiveCoord f x i

/-- Sensitivity of a partial Boolean function `f` at `x`. -/
@[expose] def partialSensitivityAt {n : ℕ} (f : PartialBooleanFunction n) (x : BitString n) : ℕ :=
  (partialSensitiveCoords f x).card

/-- Sensitivity `s(f)` of a partial Boolean function `f`. -/
@[expose] def partialSensitivity {n : ℕ} (f : PartialBooleanFunction n) : ℕ :=
  Finset.univ.sup (partialSensitivityAt f)

theorem partialSensitivity_ofTotal {n : ℕ} (f : BooleanFunction n) :
    partialSensitivity (ofTotal f) = BitString.sensitivity f := by
  unfold partialSensitivity partialSensitivityAt partialSensitiveCoords
    BitString.sensitivity BitString.sensitivityAt BitString.sensitiveCoords
  congr 1; funext x; congr 1; ext i
  simp [isPartialSensitiveCoord_ofTotal]

/-- A partial Boolean function has a sensitive pair (`s(f) ≠ 0`) when there exist `x ∈ f⁻¹(0)` and
`i ∈ Fin n` with `x^(i) ∈ f⁻¹(1)`. -/
@[expose] def HasSensitivePair {n : ℕ} (f : PartialBooleanFunction n) : Prop :=
  ∃ (x : ZeroInputs f) (i : Fin n), f (Function.update x.1 i (!x.1 i)) = some true

theorem isNonconstant_of_hasSensitivePair {n : ℕ} {f : PartialBooleanFunction n}
    (h : HasSensitivePair f) : IsNonconstant f := by
  obtain ⟨x, i, hi⟩ := h
  exact ⟨⟨x.1, x.2⟩, ⟨Function.update x.1 i (!x.1 i), hi⟩⟩

theorem hasSensitivePair_iff_partialSensitivity_pos {n : ℕ} {f : PartialBooleanFunction n} :
    HasSensitivePair f ↔ 0 < partialSensitivity f := by
  constructor
  · rintro ⟨x, i, hi⟩
    have hmem : i ∈ partialSensitiveCoords f x.1 := by
      simp [partialSensitiveCoords, IsPartialSensitiveCoord, x.2, hi]
    have h1 : 1 ≤ partialSensitivityAt f x.1 := Finset.card_pos.2 ⟨i, hmem⟩
    exact lt_of_lt_of_le Nat.zero_lt_one (h1.trans (Finset.le_sup (Finset.mem_univ x.1)))
  · intro hpos
    obtain ⟨x, -, hx⟩ :=
      Finset.exists_max_image Finset.univ (partialSensitivityAt f) Finset.univ_nonempty
    have heq : partialSensitivity f = partialSensitivityAt f x :=
      le_antisymm (Finset.sup_le fun y hy => hx y hy) (Finset.le_sup (Finset.mem_univ x))
    rw [heq] at hpos
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
    have hsens : IsPartialSensitiveCoord f x i := (Finset.mem_filter.1 hi).2
    cases hfx : f x with
    | none => simp [IsPartialSensitiveCoord, hfx] at hsens
    | some b =>
      cases hfy : f (Function.update x i (!x i)) with
      | none => simp [IsPartialSensitiveCoord, hfy] at hsens
      | some b' =>
        have hne : b ≠ b' := fun h => hsens.2.2 (by rw [hfx, hfy, h])
        cases b <;> cases b'
        · exact absurd rfl hne
        · exact ⟨⟨x, hfx⟩, i, hfy⟩
        · refine ⟨⟨Function.update x i (!x i), hfy⟩, i, ?_⟩
          simpa [Function.update_self, Bool.not_not, Function.update_idem, Function.update_eq_self]
            using hfx
        · exact absurd rfl hne

/-- The sensitivity graph `G_f` of a partial Boolean function `f`. -/
def partialSensitivityGraph {n : ℕ} (f : PartialBooleanFunction n) : SimpleGraph (BitString n) where
  Adj x y := ∃ i, IsPartialSensitiveCoord f x i ∧ Function.update x i (!x i) = y
  symm := ⟨by
    rintro x y ⟨i, hi, rfl⟩
    exact ⟨i, isPartialSensitiveCoord_update_not_iff.2 hi, by
      simp only [Function.update_self, Bool.not_not, Function.update_idem,
        Function.update_eq_self]⟩⟩
  loopless := ⟨by
    rintro x ⟨i, -, h⟩
    have := congrFun h i
    simp only [Function.update_self] at this
    cases x i <;> simp at this⟩

instance {n : ℕ} (f : PartialBooleanFunction n) : DecidableRel (partialSensitivityGraph f).Adj :=
  fun x y => inferInstanceAs
    (Decidable (∃ i, IsPartialSensitiveCoord f x i ∧ Function.update x i (!x i) = y))

theorem neighborFinset_partialSensitivityGraph {n : ℕ} (f : PartialBooleanFunction n)
    (x : BitString n) :
    (partialSensitivityGraph f).neighborFinset x =
      (partialSensitiveCoords f x).image fun i => Function.update x i (!x i) := by
  ext y
  rw [SimpleGraph.mem_neighborFinset]
  simp [partialSensitivityGraph, partialSensitiveCoords]

theorem adjMatrix_partialSensitivityGraph_mulVec_apply {n : ℕ} (f : PartialBooleanFunction n)
    (v : BitString n → ℝ) (x : BitString n) :
    ((partialSensitivityGraph f).adjMatrix ℝ *ᵥ v) x =
      ∑ i ∈ partialSensitiveCoords f x, v (Function.update x i (!x i)) := by
  rw [SimpleGraph.adjMatrix_mulVec_apply, neighborFinset_partialSensitivityGraph]
  refine Finset.sum_image fun i _ j _ h => ?_
  by_contra hne
  have h1 := congrFun h i
  simp only [Function.update_self, Function.update_of_ne hne] at h1
  cases hx : x i <;> simp [hx] at h1

/-- Spectral sensitivity `λ(f)` of a partial Boolean function `f`. -/
@[expose] noncomputable def partialSpectralSensitivity {n : ℕ}
    (f : PartialBooleanFunction n) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((partialSensitivityGraph f).adjMatrix ℝ)‖

theorem partialSpectralSensitivity_ofTotal {n : ℕ} (f : BooleanFunction n) :
    partialSpectralSensitivity (ofTotal f) = BitString.spectralSensitivity f := by
  let A := (partialSensitivityGraph (ofTotal f)).adjMatrix ℝ
  have hcoord : ∀ x, partialSensitiveCoords (ofTotal f) x = BitString.sensitiveCoords f x := by
    intro x; ext i
    rw [BitString.mem_sensitiveCoords]
    simp [partialSensitiveCoords, isPartialSensitiveCoord_ofTotal]
  apply le_antisymm
  · have hAherm : A.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext x y
      simp only [A, Matrix.transpose_apply, SimpleGraph.adjMatrix_apply]
      by_cases h : (partialSensitivityGraph (ofTotal f)).Adj y x
      · simp [h, h.symm]
      · have h' : ¬ (partialSensitivityGraph (ofTotal f)).Adj x y := fun hxy => h hxy.symm
        simp [h, h']
    let b := hAherm.eigenvectorBasis
    let ev := hAherm.eigenvalues
    obtain ⟨j₀, -, hj₀⟩ :=
      Finset.exists_max_image Finset.univ (fun j : BitString n => |ev j|) Finset.univ_nonempty
    set M : ℝ := |ev j₀|
    have hnorm_le_M : partialSpectralSensitivity (ofTotal f) ≤ M := by
      unfold partialSpectralSensitivity
      refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun z => ?_
      let c : BitString n → ℝ := fun j => inner ℝ (b j) z
      have hz_repr : ∑ j : BitString n, c j • b j = z := b.sum_repr' z
      have hAz_repr : Matrix.toEuclideanCLM (𝕜 := ℝ) A z =
          ∑ j : BitString n, (ev j * c j) • b j := by
        conv_lhs => rw [← hz_repr]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul]
        have hmul : Matrix.toEuclideanCLM (𝕜 := ℝ) A (b j) = ev j • b j := by
          apply PiLp.ext; intro x; exact congrFun (hAherm.mulVec_eigenvectorBasis j) x
        rw [hmul, smul_smul, mul_comm]
      have hz_sq : ‖z‖ ^ 2 = ∑ j : BitString n, (c j) ^ 2 := by
        calc ‖z‖ ^ 2 = inner ℝ z z := (real_inner_self_eq_norm_sq z).symm
          _ = inner ℝ (∑ j : BitString n, c j • b j) z := by rw [hz_repr]
          _ = ∑ j : BitString n, inner ℝ (c j • b j) z := sum_inner _ _ _
          _ = ∑ j : BitString n, (c j) ^ 2 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [inner_smul_left]; simp only [conj_trivial, c, sq]
      have hAz_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A z‖ ^ 2 =
          ∑ j : BitString n, (ev j * c j) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, hAz_repr, sum_inner]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_smul_left, inner_sum]
        rw [Finset.sum_eq_single j]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 j]; simp [sq]
        · intro k _ hk; rw [inner_smul_right, b.orthonormal.2 hk.symm]; simp
        · intro h; exact absurd (Finset.mem_univ j) h
      have hsq_le : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A z‖ ^ 2 ≤ (M * ‖z‖) ^ 2 := by
        rw [hAz_sq, mul_pow, hz_sq, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [mul_pow]
        have h1 : (ev j) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs (ev j)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hj₀ j (Finset.mem_univ j)) 2
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      have hM_nn : 0 ≤ M * ‖z‖ := mul_nonneg (abs_nonneg _) (norm_nonneg z)
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) A z)]
    have hM_le_lam : M ≤ BitString.spectralSensitivity f := by
      let v : BitString n → ℝ := fun x => |(b j₀).ofLp x|
      have hv_nn : 0 ≤ v := fun x => abs_nonneg _
      have hv_ne : v ≠ 0 := by
        intro h0
        have h1 : ‖b j₀‖ ^ 2 = 0 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          refine Finset.sum_eq_zero fun x _ => ?_
          have hx : |(b j₀).ofLp x| = 0 := congrFun h0 x
          rw [abs_eq_zero.1 hx]; ring
        rw [b.orthonormal.1 j₀] at h1; norm_num at h1
      refine BitString.le_spectralSensitivity_of_le_sum hv_nn hv_ne fun x => ?_
      have heig : (A *ᵥ (b j₀).ofLp) x = ev j₀ * (b j₀).ofLp x :=
        congrFun (hAherm.mulVec_eigenvectorBasis j₀) x
      calc M * v x = |ev j₀ * (b j₀).ofLp x| := (abs_mul _ _).symm
        _ = |(A *ᵥ (b j₀).ofLp) x| := by rw [heig]
        _ = |∑ i ∈ BitString.sensitiveCoords f x, (b j₀).ofLp (Function.update x i (!x i))| := by
            rw [adjMatrix_partialSensitivityGraph_mulVec_apply, hcoord]
        _ ≤ ∑ i ∈ BitString.sensitiveCoords f x, |(b j₀).ofLp (Function.update x i (!x i))| :=
            Finset.abs_sum_le_sum_abs _ _
    exact hnorm_le_M.trans hM_le_lam
  · refine BitString.spectralSensitivity_le_of_forall_sum_le (norm_nonneg _)
      fun u w _ _ hu1 hw1 => ?_
    let uE : EuclideanSpace ℝ (BitString n) := WithLp.toLp 2 u
    let wE : EuclideanSpace ℝ (BitString n) := WithLp.toLp 2 w
    have hu_norm : ‖uE‖ = 1 := by
      have hsq : ‖uE‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq]; exact hu1
      nlinarith [norm_nonneg uE]
    have hw_norm : ‖wE‖ = 1 := by
      have hsq : ‖wE‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq]; exact hw1
      nlinarith [norm_nonneg wE]
    have hinner : ∑ x : BitString n, ∑ i ∈ BitString.sensitiveCoords f x,
        u x * w (Function.update x i (!x i)) =
        inner ℝ uE (Matrix.toEuclideanCLM (𝕜 := ℝ) A wE) := by
      rw [Matrix.inner_toEuclideanCLM]
      simp only [dotProduct, uE, wE, A, adjMatrix_partialSensitivityGraph_mulVec_apply, hcoord,
        Finset.mul_sum]
    rw [hinner]
    calc inner ℝ uE (Matrix.toEuclideanCLM (𝕜 := ℝ) A wE)
        ≤ |inner ℝ uE (Matrix.toEuclideanCLM (𝕜 := ℝ) A wE)| := le_abs_self _
      _ ≤ ‖uE‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A wE‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖uE‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖wE‖) :=
          mul_le_mul_of_nonneg_left
            ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm wE) (norm_nonneg _)
      _ = partialSpectralSensitivity (ofTotal f) := by
          rw [hu_norm, hw_norm, one_mul, mul_one]; rfl

private theorem sum_sum_partialSensitiveCoords_update {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : PartialBooleanFunction n) (g : Fin n → BitString n → M) :
    ∑ x : BitString n, ∑ i ∈ partialSensitiveCoords f x, g i (Function.update x i (!x i)) =
      ∑ x : BitString n, ∑ i ∈ partialSensitiveCoords f x, g i x := by
  simp only [partialSensitiveCoords, Finset.sum_filter]
  rw [Finset.sum_comm,
    Finset.sum_comm (f := fun x i => if IsPartialSensitiveCoord f x i then g i x else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  let flip : BitString n ≃ BitString n :=
    { toFun := fun x => Function.update x i (!x i)
      invFun := fun x => Function.update x i (!x i)
      left_inv := fun x => by
        simp only [Function.update_self, Bool.not_not, Function.update_idem,
          Function.update_eq_self]
      right_inv := fun x => by
        simp only [Function.update_self, Bool.not_not, Function.update_idem,
          Function.update_eq_self] }
  rw [← Equiv.sum_comp flip (fun x => if IsPartialSensitiveCoord f x i then g i x else 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [flip, Equiv.coe_fn_mk, isPartialSensitiveCoord_update_not_iff]

/-! ## Single-bit adversary bound `MM_{[1]}(f)` (Equations (1)–(2)) and Theorem 33 -/

/-- Feasibility of single-bit adversary weights `w` (Equation (1)). -/
@[expose] def IsSingleBitWeights {n : ℕ} (f : PartialBooleanFunction n)
    (w : DefinedInputs f → Fin n → ℝ) : Prop :=
  (∀ z i, 0 ≤ w z i) ∧
  ∀ (x : ZeroInputs f) (y : OneInputs f) (i : Fin n),
    Function.update x.1 i (!x.1 i) = y.1 →
      1 ≤ w (zeroToDefined x) i * w (oneToDefined y) i

/-- **Equation (1)**: `MM_{[1]}(f) = min_w max_z ∑_i w_{z, i}` subject to
`w_{x, i} w_{x^(i), i} ≥ 1` on all sensitive edges. -/
@[expose] noncomputable def singleBitMM {n : ℕ} (f : PartialBooleanFunction n) : ℝ :=
  sInf {M : ℝ | ∃ w, IsSingleBitWeights f w ∧ ∀ z, ∑ i : Fin n, w z i ≤ M}

/-- Reciprocal of `MM_{[1]}(f)` in the probability formulation (Equation (2)). -/
@[expose] noncomputable def singleBitMMVal {n : ℕ} (f : PartialBooleanFunction n) : ℝ :=
  sSup {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧
    ∀ (x : ZeroInputs f) (y : OneInputs f) (i : Fin n),
      Function.update x.1 i (!x.1 i) = y.1 →
        ω ≤ Real.sqrt (p (zeroToDefined x) i * p (oneToDefined y) i)}

/-- **Equation (2)**: `MM_{[1]}(f)` equals its probability formulation
`min_p max_{x, i sensitive} 1 / √(p_{x,i} p_{x^(i),i})`. -/
private theorem privateStrategy_mul_le_one {n : ℕ} {f : PartialBooleanFunction n}
    {p : DefinedInputs f → Fin n → ℝ} (hp : IsPrivateStrategy f p)
    (x : ZeroInputs f) (y : OneInputs f) (i : Fin n) :
    p (zeroToDefined x) i * p (oneToDefined y) i ≤ 1 := by
  have hpx : p (zeroToDefined x) i ≤ 1 :=
    (Finset.single_le_sum (f := fun j => p (zeroToDefined x) j)
      (fun j _ => hp.1 _ j) (Finset.mem_univ i)).trans_eq (hp.2 _)
  have hpy : p (oneToDefined y) i ≤ 1 :=
    (Finset.single_le_sum (f := fun j => p (oneToDefined y) j)
      (fun j _ => hp.1 _ j) (Finset.mem_univ i)).trans_eq (hp.2 _)
  simpa using mul_le_mul hpx hpy (hp.1 _ i) zero_le_one

theorem singleBitMM_eq_prob_formulation {n : ℕ} {f : PartialBooleanFunction n}
    (hf : HasSensitivePair f) :
    singleBitMM f = (singleBitMMVal f)⁻¹ := by
  have hnc := isNonconstant_of_hasSensitivePair hf
  have hn : 0 < n := pos_of_isNonconstant hnc
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨x₀, i₀, hi₀⟩ := hf
  let y₀ : OneInputs f := ⟨Function.update x₀.1 i₀ (!x₀.1 i₀), hi₀⟩
  set W := {M : ℝ | ∃ w, IsSingleBitWeights f w ∧ ∀ z, ∑ i : Fin n, w z i ≤ M}
  set S := {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧
    ∀ (x : ZeroInputs f) (y : OneInputs f) (i : Fin n),
      Function.update x.1 i (!x.1 i) = y.1 →
        ω ≤ Real.sqrt (p (zeroToDefined x) i * p (oneToDefined y) i)}
  have hW_ne : W.Nonempty := ⟨n, fun _ _ => 1, ⟨fun _ _ => zero_le_one, fun _ _ _ _ => by norm_num⟩,
    fun _ => by simp⟩
  have hW_ge1 : ∀ M ∈ W, (1 : ℝ) ≤ M := by
    rintro M ⟨w, hw, hM⟩
    have h1 := hw.2 x₀ y₀ i₀ rfl
    have hwx_le : w (zeroToDefined x₀) i₀ ≤ M :=
      (Finset.single_le_sum (f := fun j => w (zeroToDefined x₀) j)
        (fun j _ => hw.1 _ j) (Finset.mem_univ i₀)).trans (hM _)
    have hwy_le : w (oneToDefined y₀) i₀ ≤ M :=
      (Finset.single_le_sum (f := fun j => w (oneToDefined y₀) j)
        (fun j _ => hw.1 _ j) (Finset.mem_univ i₀)).trans (hM _)
    have hM_nn : 0 ≤ M := (hw.1 (zeroToDefined x₀) i₀).trans hwx_le
    have hsq : 1 ≤ M * M := h1.trans (mul_le_mul hwx_le hwy_le (hw.1 _ i₀) hM_nn)
    nlinarith
  have hW_bdd : BddBelow W := ⟨1, hW_ge1⟩
  have hMM_ge1 : 1 ≤ singleBitMM f := le_csInf hW_ne hW_ge1
  have hMM_pos : 0 < singleBitMM f := lt_of_lt_of_le zero_lt_one hMM_ge1
  have hmem_invn : (n : ℝ)⁻¹ ∈ S := by
    refine ⟨fun _ _ => (n : ℝ)⁻¹,
      ⟨fun _ _ => inv_nonneg.2 hn_pos.le, fun _ => by simp [hn_pos.ne']⟩,
      fun _ _ _ _ => by rw [Real.sqrt_mul_self (inv_nonneg.2 hn_pos.le)]⟩
  have hS_ne : S.Nonempty := ⟨(n : ℝ)⁻¹, hmem_invn⟩
  have hS_bdd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro ω ⟨p, hp, hω⟩
    calc ω ≤ Real.sqrt (p (zeroToDefined x₀) i₀ * p (oneToDefined y₀) i₀) := hω x₀ y₀ i₀ rfl
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (privateStrategy_mul_le_one hp x₀ y₀ i₀)
      _ = 1 := Real.sqrt_one
  have hS_pos : 0 < singleBitMMVal f :=
    lt_of_lt_of_le (inv_pos.2 hn_pos) (le_csSup hS_bdd hmem_invn)
  apply le_antisymm
  · rw [← inv_inv (singleBitMM f)]
    refine inv_anti₀ hS_pos (csSup_le hS_ne ?_)
    rintro ω ⟨p, hp, hω⟩
    rcases le_or_gt ω 0 with hω0 | hω0
    · exact hω0.trans (inv_nonneg.2 hMM_pos.le)
    · rw [le_inv_comm₀ hω0 hMM_pos]
      refine csInf_le hW_bdd ⟨fun z i => p z i / ω, ⟨fun z i => div_nonneg (hp.1 z i) hω0.le,
        fun x y i hxy => ?_⟩, fun z => by rw [← Finset.sum_div, hp.2 z, one_div]⟩
      have h1 := hω x y i hxy
      have hsq : ω ^ 2 ≤ p (zeroToDefined x) i * p (oneToDefined y) i := by
        calc ω ^ 2 ≤ (Real.sqrt (p (zeroToDefined x) i * p (oneToDefined y) i)) ^ 2 := by gcongr
          _ = p (zeroToDefined x) i * p (oneToDefined y) i :=
              Real.sq_sqrt (mul_nonneg (hp.1 _ i) (hp.1 _ i))
      rw [div_mul_div_comm, one_le_div (by positivity)]
      linarith [sq ω]
  · refine le_csInf hW_ne ?_
    rintro M ⟨w, hw, hM⟩
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (hW_ge1 M ⟨w, hw, hM⟩)
    -- Pad each `w z` to sum to `M` by adding slack to coordinate `0` (only increases weights).
    let d₀ : Fin n := ⟨0, hn⟩
    let p : DefinedInputs f → Fin n → ℝ := fun z i =>
      (w z i + if i = d₀ then M - ∑ j : Fin n, w z j else 0) / M
    have hp : IsPrivateStrategy f p := by
      refine ⟨fun z i => div_nonneg ?_ hM_pos.le, fun z => ?_⟩
      · have h1 := hw.1 z i
        have h2 : 0 ≤ M - ∑ j : Fin n, w z j := sub_nonneg.2 (hM z)
        split_ifs <;> linarith
      · simp only [p, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, add_sub_cancel, div_self hM_pos.ne']
    have hmem : M⁻¹ ∈ S := by
      refine ⟨p, hp, fun x y i hxy => ?_⟩
      have hpx : w (zeroToDefined x) i / M ≤ p (zeroToDefined x) i := by
        refine div_le_div_of_nonneg_right ?_ hM_pos.le
        have h2 : 0 ≤ M - ∑ j : Fin n, w (zeroToDefined x) j := sub_nonneg.2 (hM _)
        split_ifs <;> linarith
      have hpy : w (oneToDefined y) i / M ≤ p (oneToDefined y) i := by
        refine div_le_div_of_nonneg_right ?_ hM_pos.le
        have h2 : 0 ≤ M - ∑ j : Fin n, w (oneToDefined y) j := sub_nonneg.2 (hM _)
        split_ifs <;> linarith
      have hprod : (M⁻¹) ^ 2 ≤ p (zeroToDefined x) i * p (oneToDefined y) i := by
        calc (M⁻¹) ^ 2 = 1 / (M * M) := by ring
          _ ≤ (w (zeroToDefined x) i * w (oneToDefined y) i) / (M * M) :=
              div_le_div_of_nonneg_right (hw.2 x y i hxy) (by positivity)
          _ = (w (zeroToDefined x) i / M) * (w (oneToDefined y) i / M) := by ring
          _ ≤ p (zeroToDefined x) i * p (oneToDefined y) i :=
              mul_le_mul hpx hpy (div_nonneg (hw.1 _ i) hM_pos.le) (hp.1 _ i)
      rw [← Real.sqrt_sq (inv_nonneg.2 hM_pos.le)]
      exact Real.sqrt_le_sqrt hprod
    exact (inv_anti₀ (inv_pos.2 hM_pos) (le_csSup hS_bdd hmem)).trans_eq (inv_inv M)

/-- **Theorem 33** (Aaronson–Ben-David–Kothari–Rao–Tal Thm. 28): for every (possibly partial)
Boolean function `f` with `s(f) ≠ 0`, `λ(f) = MM_{[1]}(f)`. -/
theorem partialSpectralSensitivity_eq_singleBitMM {n : ℕ} {f : PartialBooleanFunction n}
    (hf : HasSensitivePair f) :
    partialSpectralSensitivity f = singleBitMM f := by
  have hnc := isNonconstant_of_hasSensitivePair hf
  set A : Matrix (BitString n) (BitString n) ℝ := (partialSensitivityGraph f).adjMatrix ℝ
  apply le_antisymm
  · -- Direction 1: `λ(f) ≤ MM_{[1]}(f)`.
    refine le_csInf ⟨n, fun _ _ => 1, ⟨fun _ _ => zero_le_one, fun _ _ _ _ => by norm_num⟩,
      fun _ => by simp⟩ ?_
    rintro M ⟨w, hw, hM⟩
    have hM_nn : 0 ≤ M := by
      obtain ⟨x₀⟩ := nonempty_zeroInputs hnc
      exact (Finset.sum_nonneg fun i _ => hw.1 (zeroToDefined x₀) i).trans (hM _)
    -- Extend `w` to all of `BitString n` by `0` outside `DefinedInputs f`.
    let wExt : BitString n → Fin n → ℝ := fun x i =>
      if hx : (f x).isSome then w ⟨x, hx⟩ i else 0
    have hwExt_nn : ∀ x i, 0 ≤ wExt x i := fun x i => by
      dsimp only [wExt]; split_ifs with hx <;> [exact hw.1 ⟨x, hx⟩ i; exact le_rfl]
    have hwExt_sum : ∀ x, ∑ i : Fin n, wExt x i ≤ M := fun x => by
      dsimp only [wExt]
      split_ifs with hx
      · exact hM ⟨x, hx⟩
      · simp [hM_nn]
    have hwExt_edge : ∀ x i, IsPartialSensitiveCoord f x i →
        1 ≤ wExt x i * wExt (Function.update x i (!x i)) i := by
      intro x i hsens
      cases hfx : f x with
      | none => simp [IsPartialSensitiveCoord, hfx] at hsens
      | some b =>
        cases hfy : f (Function.update x i (!x i)) with
        | none => simp [IsPartialSensitiveCoord, hfy] at hsens
        | some b' =>
          have hne : b ≠ b' := fun h => hsens.2.2 (by rw [hfx, hfy, h])
          have hxs : (f x).isSome = true := by simp [hfx]
          have hys : (f (Function.update x i (!x i))).isSome = true := by simp [hfy]
          simp only [wExt, hxs, hys, ↓reduceDIte]
          cases b <;> cases b'
          · exact absurd rfl hne
          · exact hw.2 ⟨x, hfx⟩ ⟨Function.update x i (!x i), hfy⟩ i rfl
          · have hinv : Function.update (Function.update x i (!x i)) i
                (!(Function.update x i (!x i) i)) = x := by
              simp [Function.update_self, Bool.not_not, Function.update_idem,
                Function.update_eq_self]
            rw [mul_comm]
            exact hw.2 ⟨Function.update x i (!x i), hfy⟩ ⟨x, hfx⟩ i hinv
          · exact absurd rfl hne
    -- Bound the operator norm of `A` by `M`.
    unfold partialSpectralSensitivity
    refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun z => ?_
    set Az := Matrix.toEuclideanCLM (𝕜 := ℝ) A z
    rcases (norm_nonneg Az).eq_or_lt with h0 | hpos
    · rw [← h0]; exact mul_nonneg hM_nn (norm_nonneg z)
    have hnorm_sq : ‖Az‖ ^ 2 ≤ M * ‖Az‖ * ‖z‖ := by
      have h1 : ‖Az‖ ^ 2 = ∑ x : BitString n, ∑ i ∈ partialSensitiveCoords f x,
          Az.ofLp x * z.ofLp (Function.update x i (!x i)) := by
        rw [← real_inner_self_eq_norm_sq]
        change inner ℝ Az (Matrix.toEuclideanCLM (𝕜 := ℝ) A z) = _
        rw [Matrix.inner_toEuclideanCLM]
        simp only [dotProduct, A, adjMatrix_partialSensitivityGraph_mulVec_apply, Finset.mul_sum]
      have h2 : ‖Az‖ ^ 2 ≤ ∑ x : BitString n, ∑ i ∈ partialSensitiveCoords f x,
          |Az.ofLp x| * |z.ofLp (Function.update x i (!x i))| := by
        rw [h1]
        exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ =>
          (le_abs_self _).trans_eq (abs_mul _ _)
      -- Choose scale `t = ‖z‖ / ‖Az‖ > 0` for AM-GM (or if `‖z‖ = 0`, `Az = 0`).
      rcases (norm_nonneg z).eq_or_lt with hz0 | hzpos
      · have hzeq : z = 0 := norm_eq_zero.1 hz0.symm
        simp [Az, hzeq] at hpos
      set t : ℝ := ‖z‖ / ‖Az‖
      have ht_pos : 0 < t := div_pos hzpos hpos
      have hamgm : ∀ x : BitString n, ∀ i ∈ partialSensitiveCoords f x,
          |Az.ofLp x| * |z.ofLp (Function.update x i (!x i))| ≤
            (t * wExt x i * (Az.ofLp x) ^ 2 +
              t⁻¹ * wExt (Function.update x i (!x i)) i *
                (z.ofLp (Function.update x i (!x i))) ^ 2) / 2 := by
        intro x i hi
        have hsens : IsPartialSensitiveCoord f x i := (Finset.mem_filter.1 hi).2
        have hedge := hwExt_edge x i hsens
        set a := Real.sqrt (t * wExt x i) * |Az.ofLp x|
        set b := Real.sqrt (t⁻¹ * wExt (Function.update x i (!x i)) i) *
          |z.ofLp (Function.update x i (!x i))|
        have hab : |Az.ofLp x| * |z.ofLp (Function.update x i (!x i))| ≤ a * b := by
          have h1 : 1 ≤ Real.sqrt (t * wExt x i) *
              Real.sqrt (t⁻¹ * wExt (Function.update x i (!x i)) i) := by
            rw [← Real.sqrt_mul (mul_nonneg ht_pos.le (hwExt_nn x i)), ← Real.sqrt_one]
            refine Real.sqrt_le_sqrt ?_
            have hcancel : t * wExt x i * (t⁻¹ * wExt (Function.update x i (!x i)) i) =
                wExt x i * wExt (Function.update x i (!x i)) i := by
              field_simp [ht_pos.ne']
            linarith
          calc |Az.ofLp x| * |z.ofLp (Function.update x i (!x i))|
              = 1 * (|Az.ofLp x| * |z.ofLp (Function.update x i (!x i))|) := (one_mul _).symm
            _ ≤ (Real.sqrt (t * wExt x i) *
                  Real.sqrt (t⁻¹ * wExt (Function.update x i (!x i)) i)) *
                (|Az.ofLp x| * |z.ofLp (Function.update x i (!x i))|) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = a * b := by simp only [a, b]; ring
        have hsqa : a ^ 2 = t * wExt x i * (Az.ofLp x) ^ 2 := by
          simp only [a, mul_pow, Real.sq_sqrt (mul_nonneg ht_pos.le (hwExt_nn x i)), sq_abs]
        have hsqb : b ^ 2 = t⁻¹ * wExt (Function.update x i (!x i)) i *
            (z.ofLp (Function.update x i (!x i))) ^ 2 := by
          simp only [b, mul_pow, Real.sq_sqrt (mul_nonneg (inv_nonneg.2 ht_pos.le) (hwExt_nn _ i)),
            sq_abs]
        nlinarith [sq_nonneg (a - b), hsqa, hsqb]
      have hsum1 : ∑ x : BitString n, ∑ i ∈ partialSensitiveCoords f x,
          t * wExt x i * (Az.ofLp x) ^ 2 ≤ t * M * ‖Az‖ ^ 2 := by
        calc ∑ x : BitString n, ∑ i ∈ partialSensitiveCoords f x,
              t * wExt x i * (Az.ofLp x) ^ 2
            = ∑ x : BitString n, (t * (Az.ofLp x) ^ 2) *
                ∑ i ∈ partialSensitiveCoords f x, wExt x i := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ ≤ ∑ x : BitString n, (t * (Az.ofLp x) ^ 2) * M :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
                ((Finset.sum_le_univ_sum_of_nonneg (hwExt_nn x)).trans (hwExt_sum x))
                (by positivity)
          _ = t * M * ∑ x : BitString n, (Az.ofLp x) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
          _ = t * M * ‖Az‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
      have hsum2 : ∑ x : BitString n, ∑ i ∈ partialSensitiveCoords f x,
          t⁻¹ * wExt (Function.update x i (!x i)) i *
            (z.ofLp (Function.update x i (!x i))) ^ 2 ≤ t⁻¹ * M * ‖z‖ ^ 2 := by
        rw [sum_sum_partialSensitiveCoords_update f
          (fun i y => t⁻¹ * wExt y i * (z.ofLp y) ^ 2)]
        calc ∑ x : BitString n, ∑ i ∈ partialSensitiveCoords f x,
              t⁻¹ * wExt x i * (z.ofLp x) ^ 2
            = ∑ x : BitString n, (t⁻¹ * (z.ofLp x) ^ 2) *
                ∑ i ∈ partialSensitiveCoords f x, wExt x i := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ ≤ ∑ x : BitString n, (t⁻¹ * (z.ofLp x) ^ 2) * M :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
                ((Finset.sum_le_univ_sum_of_nonneg (hwExt_nn x)).trans (hwExt_sum x))
                (by positivity)
          _ = t⁻¹ * M * ∑ x : BitString n, (z.ofLp x) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
          _ = t⁻¹ * M * ‖z‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
      have hcomb : ‖Az‖ ^ 2 ≤ (t * M * ‖Az‖ ^ 2 + t⁻¹ * M * ‖z‖ ^ 2) / 2 := by
        calc ‖Az‖ ^ 2 ≤ ∑ x : BitString n, ∑ i ∈ partialSensitiveCoords f x,
              |Az.ofLp x| * |z.ofLp (Function.update x i (!x i))| := h2
          _ ≤ ∑ x : BitString n, ∑ i ∈ partialSensitiveCoords f x,
              (t * wExt x i * (Az.ofLp x) ^ 2 +
                t⁻¹ * wExt (Function.update x i (!x i)) i *
                  (z.ofLp (Function.update x i (!x i))) ^ 2) / 2 :=
              Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i hi => hamgm x i hi
          _ = ((∑ x : BitString n, ∑ i ∈ partialSensitiveCoords f x,
                t * wExt x i * (Az.ofLp x) ^ 2) +
              (∑ x : BitString n, ∑ i ∈ partialSensitiveCoords f x,
                t⁻¹ * wExt (Function.update x i (!x i)) i *
                  (z.ofLp (Function.update x i (!x i))) ^ 2)) / 2 := by
              simp only [← Finset.sum_div, Finset.sum_add_distrib]
          _ ≤ (t * M * ‖Az‖ ^ 2 + t⁻¹ * M * ‖z‖ ^ 2) / 2 := by linarith
      have hsimp : (t * M * ‖Az‖ ^ 2 + t⁻¹ * M * ‖z‖ ^ 2) / 2 = M * ‖Az‖ * ‖z‖ := by
        simp only [t]; field_simp [hpos.ne', hzpos.ne']; ring
      linarith
    nlinarith
  · -- Direction 2: `MM_{[1]}(f) ≤ λ(f)`, via perturbed symmetric matrix `A_ε = A + ε J`.
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set N : ℝ := (Fintype.card (BitString n) : ℝ)
    have hN_pos : 0 < N := Nat.cast_pos.2 Fintype.card_pos
    set ε : ℝ := δ / N
    have hε_pos : 0 < ε := div_pos hδ hN_pos
    let J : Matrix (BitString n) (BitString n) ℝ := Matrix.of fun _ _ => (1 : ℝ)
    let Aε : Matrix (BitString n) (BitString n) ℝ := A + ε • J
    have hAε_herm : Aε.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext x y
      simp only [Aε, A, J, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
        SimpleGraph.adjMatrix_apply, Matrix.of_apply, smul_eq_mul]
      by_cases h : (partialSensitivityGraph f).Adj y x
      · simp [h, h.symm]
      · have h' : ¬ (partialSensitivityGraph f).Adj x y := fun hxy => h hxy.symm
        simp [h, h']
    have hAε_pos : ∀ x y, ε ≤ Aε x y := fun x y => by
      simp only [Aε, A, J, Matrix.add_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply,
        Matrix.of_apply, smul_eq_mul, mul_one]
      split_ifs <;> linarith
    have hAε_nn : ∀ x y, 0 ≤ Aε x y := fun x y => hε_pos.le.trans (hAε_pos x y)
    have hA_le_Aε : ∀ x y, A x y ≤ Aε x y := fun x y => by
      simp only [Aε, J, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
      linarith
    -- Upper bound `‖Aε‖ ≤ λ(f) + δ`.
    have hJ_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) J‖ ≤ N := by
      refine ContinuousLinearMap.opNorm_le_bound _ hN_pos.le fun z => ?_
      have hJz : ∀ x,
          (Matrix.toEuclideanCLM (𝕜 := ℝ) J z).ofLp x = ∑ y : BitString n, z.ofLp y := by
        intro x
        change (J *ᵥ z.ofLp) x = _
        simp [Matrix.mulVec, dotProduct, J]
      have hcs : (∑ y : BitString n, z.ofLp y) ^ 2 ≤ N * ∑ y : BitString n, (z.ofLp y) ^ 2 := by
        have h0 : (0 : ℝ) ≤ ∑ x : BitString n, ∑ y : BitString n, (z.ofLp x - z.ofLp y) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hexp : ∑ x : BitString n, ∑ y : BitString n, (z.ofLp x - z.ofLp y) ^ 2 =
            2 * N * (∑ x : BitString n, (z.ofLp x) ^ 2) -
            2 * (∑ x : BitString n, z.ofLp x) ^ 2 := by
          have h1 : ∀ x : BitString n,
              ∑ y : BitString n, (z.ofLp x - z.ofLp y) ^ 2 =
                N * (z.ofLp x) ^ 2 - (2 * ∑ y : BitString n, z.ofLp y) * z.ofLp x +
                ∑ y : BitString n, (z.ofLp y) ^ 2 := by
            intro x
            have : ∀ y : BitString n, (z.ofLp x - z.ofLp y) ^ 2 =
                (z.ofLp x) ^ 2 - (2 * z.ofLp x) * z.ofLp y + (z.ofLp y) ^ 2 := fun y => by ring
            simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
            change N * (z.ofLp x) ^ 2 - _ + _ = _; ring
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          change N * _ - _ + N * _ = _; ring
        linarith
      have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) J z‖ ^ 2 ≤ (N * ‖z‖) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq]
        simp_rw [hJz]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        calc N * (∑ y : BitString n, z.ofLp y) ^ 2
            ≤ N * (N * ∑ y : BitString n, (z.ofLp y) ^ 2) := mul_le_mul_of_nonneg_left hcs hN_pos.le
          _ = N ^ 2 * ∑ y : BitString n, (z.ofLp y) ^ 2 := by ring
      have hNz_nn : 0 ≤ N * ‖z‖ := mul_nonneg hN_pos.le (norm_nonneg z)
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) J z)]
    have hAε_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aε‖ ≤ partialSpectralSensitivity f + δ := by
      have hmap : Matrix.toEuclideanCLM (𝕜 := ℝ) Aε =
          Matrix.toEuclideanCLM (𝕜 := ℝ) A + ε • Matrix.toEuclideanCLM (𝕜 := ℝ) J := by
        ext z x; simp [Aε]
      rw [hmap]
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A + ε • Matrix.toEuclideanCLM (𝕜 := ℝ) J‖
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ + ‖ε • Matrix.toEuclideanCLM (𝕜 := ℝ) J‖ :=
            norm_add_le _ _
        _ = partialSpectralSensitivity f + ε * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) J‖ := by
            rw [norm_smul, Real.norm_of_nonneg hε_pos.le]; rfl
        _ ≤ partialSpectralSensitivity f + ε * N := by gcongr
        _ = partialSpectralSensitivity f + δ := by simp only [ε]; field_simp [hN_pos.ne']
    -- Spectral radius and Perron–Frobenius eigenvector `u` for symmetric positive matrix `Aε`.
    let b := hAε_herm.eigenvectorBasis
    let ev := hAε_herm.eigenvalues
    obtain ⟨j₀, -, hj₀⟩ :=
      Finset.exists_max_image Finset.univ (fun j : BitString n => |ev j|) Finset.univ_nonempty
    set Mε : ℝ := |ev j₀|
    have hMε_ge : ∀ j, ev j ≤ Mε := fun j => (le_abs_self (ev j)).trans (hj₀ j (Finset.mem_univ j))
    have hMε_le_norm : Mε ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aε‖ := by
      have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aε (b j₀)‖ = Mε := by
        have hmul : Matrix.toEuclideanCLM (𝕜 := ℝ) Aε (b j₀) = ev j₀ • b j₀ := by
          apply PiLp.ext; intro x
          exact congrFun (hAε_herm.mulVec_eigenvectorBasis j₀) x
        rw [hmul, norm_smul, b.orthonormal.1 j₀, mul_one, Real.norm_eq_abs]
      calc Mε = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aε (b j₀)‖ := h1.symm
        _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aε‖ * ‖b j₀‖ :=
            (Matrix.toEuclideanCLM (𝕜 := ℝ) Aε).le_opNorm (b j₀)
        _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aε‖ := by rw [b.orthonormal.1 j₀, mul_one]
    -- Take `u = |b j₀|` (pointwise absolute value).
    let uFun : BitString n → ℝ := fun x => |(b j₀).ofLp x|
    let u : EuclideanSpace ℝ (BitString n) := WithLp.toLp 2 uFun
    have hu_nn : ∀ x, 0 ≤ uFun x := fun x => abs_nonneg _
    have hu_norm_sq : ∑ x : BitString n, (uFun x) ^ 2 = 1 := by
      calc ∑ x : BitString n, (uFun x) ^ 2
          = ∑ x : BitString n, ((b j₀).ofLp x) ^ 2 :=
            Finset.sum_congr rfl fun x _ => sq_abs _
        _ = ‖b j₀‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq (b j₀)).symm
        _ = 1 := by rw [b.orthonormal.1 j₀, one_pow]
    have hu_norm : ‖u‖ = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq]; exact hu_norm_sq
      nlinarith [norm_nonneg u]
    -- Rayleigh quotient at `u` is `≥ Mε`.
    have hray_ge : Mε ≤ inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) Aε u) := by
      have hev_eq : ev j₀ = inner ℝ (b j₀) (Matrix.toEuclideanCLM (𝕜 := ℝ) Aε (b j₀)) := by
        have hmul : Matrix.toEuclideanCLM (𝕜 := ℝ) Aε (b j₀) = ev j₀ • b j₀ := by
          apply PiLp.ext; intro x; exact congrFun (hAε_herm.mulVec_eigenvectorBasis j₀) x
        rw [hmul, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 j₀, one_pow,
          mul_one]
      have hinner_b : inner ℝ (b j₀) (Matrix.toEuclideanCLM (𝕜 := ℝ) Aε (b j₀)) =
          ∑ x : BitString n, ∑ y : BitString n, (b j₀).ofLp x * (Aε x y * (b j₀).ofLp y) := by
        simp only [Matrix.inner_toEuclideanCLM, dotProduct, Matrix.mulVec, Finset.mul_sum]
      have hinner_u : inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) Aε u) =
          ∑ x : BitString n, ∑ y : BitString n, uFun x * (Aε x y * uFun y) := by
        simp only [Matrix.inner_toEuclideanCLM, dotProduct, Matrix.mulVec, Finset.mul_sum]
        rfl
      rw [hinner_u]
      calc Mε
          = |∑ x : BitString n, ∑ y : BitString n, (b j₀).ofLp x * (Aε x y * (b j₀).ofLp y)| := by
            rw [← hinner_b, ← hev_eq]
        _ ≤ ∑ x : BitString n, |∑ y : BitString n, (b j₀).ofLp x * (Aε x y * (b j₀).ofLp y)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : BitString n, ∑ y : BitString n, |(b j₀).ofLp x * (Aε x y * (b j₀).ofLp y)| :=
            Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : BitString n, ∑ y : BitString n, uFun x * (Aε x y * uFun y) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (hAε_nn x y)]
    -- Expand `u` in orthonormal eigenbasis `b`: `u = ∑ j, c j • b j`.
    let c : BitString n → ℝ := fun j => inner ℝ (b j) u
    have hu_repr : ∑ j : BitString n, c j • b j = u := b.sum_repr' u
    have hAu_repr : Matrix.toEuclideanCLM (𝕜 := ℝ) Aε u =
        ∑ j : BitString n, (ev j * c j) • b j := by
      conv_lhs => rw [← hu_repr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      have hmul : Matrix.toEuclideanCLM (𝕜 := ℝ) Aε (b j) = ev j • b j := by
        apply PiLp.ext; intro x; exact congrFun (hAε_herm.mulVec_eigenvectorBasis j) x
      rw [hmul, smul_smul, mul_comm]
    have hc_sum_sq : ∑ j : BitString n, (c j) ^ 2 = 1 := by
      have h1 : inner ℝ u u = ∑ j : BitString n, (c j) ^ 2 := by
        calc inner ℝ u u = inner ℝ (∑ j : BitString n, c j • b j) u := by rw [hu_repr]
          _ = ∑ j : BitString n, inner ℝ (c j • b j) u := sum_inner _ _ _
          _ = ∑ j : BitString n, (c j) ^ 2 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [inner_smul_left]; simp only [conj_trivial, c, sq]
      rw [← h1, real_inner_self_eq_norm_sq, hu_norm, one_pow]
    have hray_eq : inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) Aε u) =
        ∑ j : BitString n, ev j * (c j) ^ 2 := by
      rw [hAu_repr, inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, real_inner_comm]; simp only [c]; ring
    have hzero_sum : ∑ j : BitString n, (Mε - ev j) * (c j) ^ 2 = 0 := by
      have hge0 : 0 ≤ ∑ j : BitString n, (Mε - ev j) * (c j) ^ 2 :=
        Finset.sum_nonneg fun j _ => mul_nonneg (sub_nonneg.2 (hMε_ge j)) (sq_nonneg _)
      have hle0 : ∑ j : BitString n, (Mε - ev j) * (c j) ^ 2 ≤ 0 := by
        have hrew : ∑ j : BitString n, (Mε - ev j) * (c j) ^ 2 =
            Mε * (∑ j : BitString n, (c j) ^ 2) - ∑ j : BitString n, ev j * (c j) ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hrew, hc_sum_sq, mul_one, ← hray_eq]
        linarith
      exact le_antisymm hle0 hge0
    have hAu_eq_smul : Matrix.toEuclideanCLM (𝕜 := ℝ) Aε u = Mε • u := by
      rw [hAu_repr, ← hu_repr, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]
      have hterm0 : (Mε - ev j) * (c j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
          mul_nonneg (sub_nonneg.2 (hMε_ge k)) (sq_nonneg _)).1 hzero_sum j (Finset.mem_univ j)
      have heq_coeff : ev j * c j = Mε * c j := by
        rcases mul_eq_zero.1 hterm0 with h1 | h2
        · have : ev j = Mε := by linarith
          rw [this]
        · have : c j = 0 := sq_eq_zero_iff.1 h2
          simp [this]
      rw [heq_coeff]
    have hAε_mulVec_u : ∀ x : BitString n, (Aε *ᵥ uFun) x = Mε * uFun x := fun x =>
      congrFun (congrArg WithLp.ofLp hAu_eq_smul) x
    -- Every entry of `uFun` is strictly positive!
    have hsum_u_pos : 0 < ∑ y : BitString n, uFun y := by
      have hex : ∃ y : BitString n, 0 < uFun y := by
        by_contra h
        push Not at h
        have h0 : ∀ y, uFun y = 0 := fun y => le_antisymm (h y) (hu_nn y)
        simp [h0] at hu_norm_sq
      obtain ⟨y₀, hy₀⟩ := hex
      exact lt_of_lt_of_le hy₀
        (Finset.single_le_sum (f := uFun) (fun y _ => hu_nn y) (Finset.mem_univ y₀))
    have hu_pos : ∀ x : BitString n, 0 < uFun x := by
      intro x
      have hpos_prod : 0 < Mε * uFun x := by
        rw [← hAε_mulVec_u x]
        calc 0 < ε * ∑ y : BitString n, uFun y := mul_pos hε_pos hsum_u_pos
          _ = ∑ y : BitString n, ε * uFun y := Finset.mul_sum _ _ _
          _ ≤ ∑ y : BitString n, Aε x y * uFun y :=
              Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hAε_pos x y) (hu_nn y)
          _ = (Aε *ᵥ uFun) x := rfl
      have hMε_nn : 0 ≤ Mε := abs_nonneg _
      nlinarith [hu_nn x]
    -- Define feasible single-bit weights `w z i = uFun(z^(i)) / uFun(z)` on sensitive edges.
    let w : DefinedInputs f → Fin n → ℝ := fun z i =>
      if IsPartialSensitiveCoord f z.1 i then
        uFun (Function.update z.1 i (!z.1 i)) / uFun z.1
      else 0
    have hw : IsSingleBitWeights f w := by
      refine ⟨fun z i => by
        dsimp only [w]
        split_ifs
        · exact div_nonneg (hu_pos _).le (hu_pos _).le
        · exact le_rfl,
        fun x y i hxy => ?_⟩
      have hsens_x : IsPartialSensitiveCoord f x.1 i := by
        refine ⟨by simp [x.2], by rw [hxy]; simp [y.2], by rw [hxy, x.2, y.2]; simp⟩
      have hinv : Function.update y.1 i (!y.1 i) = x.1 := by
        rw [← hxy]
        simp [Function.update_self, Bool.not_not, Function.update_idem, Function.update_eq_self]
      have hsens_y : IsPartialSensitiveCoord f y.1 i := by
        rw [← hxy]; exact isPartialSensitiveCoord_update_not_iff.2 hsens_x
      simp only [w, zeroToDefined_val, oneToDefined_val, hsens_x, hsens_y, ↓reduceIte, hxy, hinv]
      rw [div_mul_div_comm, mul_comm (uFun y.1) (uFun x.1),
        div_self (mul_pos (hu_pos x.1) (hu_pos y.1)).ne']
    have hM_bound :
        ∀ z : DefinedInputs f, ∑ i : Fin n, w z i ≤ partialSpectralSensitivity f + δ := by
      intro z
      calc ∑ i : Fin n, w z i
          = (∑ i ∈ partialSensitiveCoords f z.1,
              uFun (Function.update z.1 i (!z.1 i))) / uFun z.1 := by
            simp only [w, partialSensitiveCoords, Finset.sum_filter, Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
        _ = (A *ᵥ uFun) z.1 / uFun z.1 := by
            rw [adjMatrix_partialSensitivityGraph_mulVec_apply]
        _ ≤ (Aε *ᵥ uFun) z.1 / uFun z.1 := by
            refine div_le_div_of_nonneg_right ?_ (hu_pos z.1).le
            exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hA_le_Aε z.1 y) (hu_nn y)
        _ = Mε := by rw [hAε_mulVec_u z.1, mul_div_cancel_right₀ _ (hu_pos z.1).ne']
        _ ≤ partialSpectralSensitivity f + δ := hMε_le_norm.trans hAε_norm
    have hW_bdd : BddBelow {M : ℝ | ∃ w, IsSingleBitWeights f w ∧ ∀ z, ∑ i : Fin n, w z i ≤ M} := by
      obtain ⟨x₀⟩ := nonempty_zeroInputs hnc
      exact ⟨0, fun M ⟨u, hu, hle⟩ =>
        (Finset.sum_nonneg fun i _ => hu.1 (zeroToDefined x₀) i).trans (hle _)⟩
    exact csInf_le hW_bdd ⟨w, hw, hM_bound⟩

/-- **Theorem 33 (total Boolean functions)**: `λ(f) = MM_{[1]}(f)` for every nonconstant total
Boolean function `f`. -/
theorem spectralSensitivity_eq_singleBitMM {n : ℕ} (f : BooleanFunction n)
    (hf : ∃ x y, f x ≠ f y) :
    BitString.spectralSensitivity f = singleBitMM (ofTotal f) := by
  have hs_pos : 0 < partialSensitivity (ofTotal f) := by
    rw [partialSensitivity_ofTotal]
    have hfc := one_le_fractionalCertificate (isNonconstant_ofTotal hf)
    -- Directly pick a sensitive pair from `hf`.
    by_contra h0
    have hsens0 : BitString.sensitivity f = 0 := by omega
    obtain ⟨x, y, hxy⟩ := hf
    -- Flipping differing bits one by one preserves `f` when `sensitivity f = 0`.
    have hconst : ∀ (B : Finset (Fin n)) (z : BitString n), f (flipBlock B z) = f z := by
      intro B
      induction B using Finset.induction_on with
      | empty => intro z; simp
      | insert a s ha ih =>
        intro z
        have hstep : flipBlock (insert a s) z =
            Function.update (flipBlock s z) a (!(flipBlock s z a)) := by
          funext j
          by_cases hja : j = a
          · subst hja; simp [ha]
          · by_cases hjs : j ∈ s <;> simp [hja, hjs]
        rw [hstep]
        have hnot : ¬ IsSensitiveCoord f (flipBlock s z) a := by
          intro hsens
          have h1 : 1 ≤ sensitivityAt f (flipBlock s z) := by
            have := card_le_sensitivityAt (S := {a}) (fun i hi => by
              rw [Finset.mem_singleton.1 hi]; exact hsens)
            simpa using this
          have hle := h1.trans (sensitivityAt_le_sensitivity f (flipBlock s z))
          omega
        change ¬ f (Function.update (flipBlock s z) a (!(flipBlock s z a))) ≠
          f (flipBlock s z) at hnot
        push Not at hnot
        exact hnot.trans (ih z)
    have hfl : flipBlock (Finset.univ.filter fun i => x i ≠ y i) x = y := by
      funext i
      by_cases hi : x i ≠ y i
      · rw [flipBlock_apply_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)]
        cases hx : x i <;> cases hy : y i <;> simp_all
      · rw [flipBlock_apply_of_notMem (by simp [hi])]
        push Not at hi; exact hi
    exact hxy (by rw [← hfl, hconst])
  rw [← partialSpectralSensitivity_ofTotal f]
  exact partialSpectralSensitivity_eq_singleBitMM
    (hasSensitivePair_iff_partialSensitivity_pos.2 hs_pos)

/-! ## Definitions 34, 35, 36, Proposition 37, and Theorem 38 -/

/-- **Definition 34**: Single-bit private-coin certificate game winning probability `ω_{[1]}(f)`. -/
@[expose] noncomputable def singleBitPrivateWinProb {n : ℕ} (f : PartialBooleanFunction n) : ℝ :=
  sSup {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧
    ∀ (x : ZeroInputs f) (y : OneInputs f) (i : Fin n),
      Function.update x.1 i (!x.1 i) = y.1 →
        ω ≤ p (zeroToDefined x) i * p (oneToDefined y) i}

/-- **Definition 34 (Single-bit private coin certificate game complexity)**:
`CG_{[1]}(f) = 1 / ω_{[1]}(f)`. -/
@[expose] noncomputable def singleBitPrivateCG {n : ℕ} (f : PartialBooleanFunction n) : ℝ :=
  (singleBitPrivateWinProb f)⁻¹

/-- **Definition 35**: Single-bit public-coin certificate game winning probability
`ω_{[1]}^{pub}(f)`. -/
@[expose] noncomputable def singleBitPublicWinProb {n : ℕ} (f : PartialBooleanFunction n) : ℝ :=
  sSup {ω : ℝ | ∃ p, IsPublicStrategy f p ∧
    ∀ (x : ZeroInputs f) (y : OneInputs f) (i : Fin n),
      Function.update x.1 i (!x.1 i) = y.1 → ω ≤ publicPairWin p x y}

/-- **Definition 35 (Single-bit public coin certificate game complexity)**:
`CG_{[1]}^{pub}(f) = 1 / ω_{[1]}^{pub}(f)`. -/
@[expose] noncomputable def singleBitPublicCG {n : ℕ} (f : PartialBooleanFunction n) : ℝ :=
  (singleBitPublicWinProb f)⁻¹

/-- **Definition 36 (`FC_{[1]}(f)`)**: single-bit fractional certificate complexity. -/
@[expose] noncomputable def singleBitFC {n : ℕ} (f : PartialBooleanFunction n) : ℝ :=
  sInf {M : ℝ | ∃ v : DefinedInputs f → Fin n → ℝ,
    (∀ z i, 0 ≤ v z i) ∧
    (∀ z i, IsPartialSensitiveCoord f z.1 i → 1 ≤ v z i) ∧
    (∀ z, ∑ i : Fin n, v z i ≤ M)}

/-- **Definition 36 (`EC_{[1]}(f)`)**: single-bit expectational certificate complexity. -/
@[expose] noncomputable def singleBitEC {n : ℕ} (f : PartialBooleanFunction n) : ℝ :=
  sInf {M : ℝ | ∃ w : DefinedInputs f → Fin n → ℝ,
    (∀ z i, 0 ≤ w z i ∧ w z i ≤ 1) ∧
    (∀ (x : ZeroInputs f) (y : OneInputs f) (i : Fin n),
      Function.update x.1 i (!x.1 i) = y.1 →
        1 ≤ w (zeroToDefined x) i * w (oneToDefined y) i) ∧
    (∀ z, ∑ i : Fin n, w z i ≤ M)}

/-- **Proposition 37**: `s(f) = FC_{[1]}(f) = EC_{[1]}(f)` for every (possibly partial) Boolean
function `f` with `s(f) ≠ 0`. -/
theorem singleBit_sensitivity_eq_fc_eq_ec {n : ℕ} {f : PartialBooleanFunction n}
    (hf : HasSensitivePair f) :
    (partialSensitivity f : ℝ) = singleBitFC f ∧ singleBitFC f = singleBitEC f := by
  have hnc := isNonconstant_of_hasSensitivePair hf
  have hs_pos : 0 < partialSensitivity f := hasSensitivePair_iff_partialSensitivity_pos.1 hf
  -- Pick `z₀ : BitString n` attaining `partialSensitivity f`; since `s(f) > 0`, `z₀` is defined.
  obtain ⟨z₀, -, hz₀⟩ :=
    Finset.exists_max_image Finset.univ (partialSensitivityAt f) Finset.univ_nonempty
  have hsens_eq : partialSensitivity f = partialSensitivityAt f z₀ :=
    le_antisymm (Finset.sup_le fun y hy => hz₀ y hy) (Finset.le_sup (Finset.mem_univ z₀))
  have hz₀_def : (f z₀).isSome := by
    rw [hsens_eq] at hs_pos
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hs_pos
    exact (Finset.mem_filter.1 hi).2.1
  -- Characteristic indicator of sensitive coordinates is feasible for both `FC_{[1]}`
  -- and `EC_{[1]}` with total weight `≤ partialSensitivity f`.
  let w₀ : DefinedInputs f → Fin n → ℝ := fun z i =>
    if IsPartialSensitiveCoord f z.1 i then 1 else 0
  have hw₀_sum : ∀ z : DefinedInputs f, ∑ i : Fin n, w₀ z i ≤ (partialSensitivity f : ℝ) := by
    intro z
    have hcard : ∑ i : Fin n, w₀ z i = (partialSensitivityAt f z.1 : ℝ) := by
      simp [w₀, partialSensitivityAt, partialSensitiveCoords]
    rw [hcard]
    exact_mod_cast Finset.le_sup (f := partialSensitivityAt f) (Finset.mem_univ z.1)
  have hfc_ge : (partialSensitivity f : ℝ) ≤ singleBitFC f := by
    refine le_csInf ⟨(partialSensitivity f : ℝ), w₀,
      fun _ _ => by dsimp only [w₀]; split_ifs <;> norm_num,
      fun _ _ h => by simp [w₀, h], hw₀_sum⟩ ?_
    rintro M ⟨v, hv0, hv1, hM⟩
    rw [hsens_eq]
    calc (partialSensitivityAt f z₀ : ℝ) = ∑ _i ∈ partialSensitiveCoords f z₀, (1 : ℝ) := by
          simp [partialSensitivityAt]
      _ ≤ ∑ i ∈ partialSensitiveCoords f z₀, v ⟨z₀, hz₀_def⟩ i :=
          Finset.sum_le_sum fun i hi => hv1 ⟨z₀, hz₀_def⟩ i (Finset.mem_filter.1 hi).2
      _ ≤ ∑ i : Fin n, v ⟨z₀, hz₀_def⟩ i :=
          Finset.sum_le_univ_sum_of_nonneg (hv0 ⟨z₀, hz₀_def⟩)
      _ ≤ M := hM ⟨z₀, hz₀_def⟩
  have hec_le : singleBitEC f ≤ (partialSensitivity f : ℝ) := by
    obtain ⟨x₀⟩ := nonempty_zeroInputs hnc
    refine csInf_le ⟨0, fun M ⟨w, hw01, _, hM⟩ =>
      (Finset.sum_nonneg fun i _ => (hw01 (zeroToDefined x₀) i).1).trans (hM _)⟩ ?_
    refine ⟨w₀, fun _ _ => by dsimp only [w₀]; split_ifs <;> norm_num, fun x y i hxy => ?_, hw₀_sum⟩
    have hsx : IsPartialSensitiveCoord f x.1 i :=
      ⟨by simp [x.2], by rw [hxy]; simp [y.2], by rw [hxy, x.2, y.2]; simp⟩
    have hsy : IsPartialSensitiveCoord f y.1 i := by
      rw [← hxy]; exact isPartialSensitiveCoord_update_not_iff.2 hsx
    simp [w₀, hsx, hsy]
  have hfc_le_ec : singleBitFC f ≤ singleBitEC f := by
    refine le_csInf ⟨(partialSensitivity f : ℝ), w₀,
      fun _ _ => by dsimp only [w₀]; split_ifs <;> norm_num,
      fun x y i hxy => ?_, hw₀_sum⟩ ?_
    · have hsx : IsPartialSensitiveCoord f x.1 i :=
        ⟨by simp [x.2], by rw [hxy]; simp [y.2], by rw [hxy, x.2, y.2]; simp⟩
      have hsy : IsPartialSensitiveCoord f y.1 i := by
        rw [← hxy]; exact isPartialSensitiveCoord_update_not_iff.2 hsx
      simp [w₀, hsx, hsy]
    · rintro M ⟨w, hw01, hw_edge, hM⟩
      obtain ⟨x₀⟩ := nonempty_zeroInputs hnc
      refine csInf_le ⟨0, fun c ⟨v, hv0, _, hc⟩ =>
        (Finset.sum_nonneg fun i _ => hv0 (zeroToDefined x₀) i).trans (hc _)⟩ ?_
      refine ⟨w, fun z i => (hw01 z i).1, fun z i hsens => ?_, hM⟩
      cases hfz : f z.1 with
      | none => simp [IsPartialSensitiveCoord, hfz] at hsens
      | some b =>
        cases hfy : f (Function.update z.1 i (!z.1 i)) with
        | none => simp [IsPartialSensitiveCoord, hfy] at hsens
        | some b' =>
          have hne : b ≠ b' := fun h => hsens.2.2 (by rw [hfz, hfy, h])
          cases b <;> cases b'
          · exact absurd rfl hne
          · have h1 := hw_edge ⟨z.1, hfz⟩ ⟨Function.update z.1 i (!z.1 i), hfy⟩ i rfl
            have hle := (hw01 (oneToDefined ⟨Function.update z.1 i (!z.1 i), hfy⟩) i).2
            have hnn := (hw01 z i).1
            have : w (zeroToDefined ⟨z.1, hfz⟩) i = w z i := rfl
            nlinarith
          · have hinv : Function.update (Function.update z.1 i (!z.1 i)) i
                (!(Function.update z.1 i (!z.1 i) i)) = z.1 := by
              simp [Function.update_self, Bool.not_not, Function.update_idem,
                Function.update_eq_self]
            have h1 := hw_edge ⟨Function.update z.1 i (!z.1 i), hfy⟩ ⟨z.1, hfz⟩ i hinv
            have hle := (hw01 (zeroToDefined ⟨Function.update z.1 i (!z.1 i), hfy⟩) i).2
            have hnn := (hw01 z i).1
            have : w (oneToDefined ⟨z.1, hfz⟩) i = w z i := rfl
            nlinarith
          · exact absurd rfl hne
  exact ⟨le_antisymm hfc_ge (hfc_le_ec.trans hec_le),
    le_antisymm hfc_le_ec (hec_le.trans hfc_ge)⟩

private theorem bernoulli_unique_prob {n : ℕ} (U : Finset (Fin n)) (i : Fin n) (hiU : i ∈ U)
    (p : ℝ) :
    (∑ r : Fin n → Bool,
        if r i = true ∧ ∀ j ∈ U, j ≠ i → r j = false then
          ∏ j : Fin n, if r j then p else 1 - p
        else 0) = p * (1 - p) ^ (U.card - 1) := by
  let g : Fin n → Bool → ℝ := fun j b =>
    if j = i then (if b then p else 0)
    else if j ∈ U then (if b then 0 else 1 - p)
    else (if b then p else 1 - p)
  have hps := Fintype.prod_sum g
  have hL : (∏ j : Fin n, ∑ b : Bool, g j b) = p * (1 - p) ^ (U.card - 1) := by
    have hfac : ∀ j : Fin n, ∑ b : Bool, g j b =
        if j = i then p else if j ∈ U.erase i then 1 - p else 1 := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [g]
      · by_cases hjU : j ∈ U
        · have hm : j ∈ U.erase i := Finset.mem_erase.2 ⟨hj, hjU⟩
          simp [g, hj, hjU, hm]
        · have hm : j ∉ U.erase i := fun h => hjU (Finset.mem_of_mem_erase h)
          simp [g, hj, hjU, hm]
    simp_rw [hfac]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    congr 1
    have hsub : U.erase i ⊆ Finset.univ.erase i := fun j hj =>
      Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hj, Finset.mem_univ j⟩
    rw [← Finset.prod_subset hsub]
    · calc ∏ j ∈ U.erase i, (if j = i then p else if j ∈ U.erase i then 1 - p else 1)
          = ∏ _j ∈ U.erase i, (1 - p) := Finset.prod_congr rfl fun j hj => by
              simp [Finset.ne_of_mem_erase hj, hj]
        _ = (1 - p) ^ (U.card - 1) := by rw [Finset.prod_const, Finset.card_erase_of_mem hiU]
    · intro j hj hjnot; simp [Finset.ne_of_mem_erase hj, hjnot]
  have hR : (∑ r : Fin n → Bool, ∏ j : Fin n, g j (r j)) =
      ∑ r : Fin n → Bool,
        if r i = true ∧ ∀ j ∈ U, j ≠ i → r j = false then
          ∏ j : Fin n, if r j then p else 1 - p
        else 0 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hE : r i = true ∧ ∀ j ∈ U, j ≠ i → r j = false
    · rw [ite_eq_left hE]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp [g, hE.1]
      · by_cases hjU : j ∈ U
        · simp [g, hj, hjU, hE.2 j hjU hj]
        · simp [g, hj, hjU]
    · rw [ite_eq_right hE]
      simp only [not_and, not_forall] at hE
      by_cases h1 : r i = true
      · obtain ⟨j, hjU, hjne, hjT⟩ := hE h1
        have hrj : r j = true := by cases h : r j <;> simp_all
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [g, hjne, hjU, hrj])
      · have hri : r i = false := by cases h : r i <;> simp_all
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hri])
  linarith

/-- **Theorem 38(1)**: for every (possibly partial) Boolean function `f` with `s(f) ≠ 0`,
`s(f) ≤ CG_{[1]}^{pub}(f) ≤ e² · s(f)`. -/
theorem singleBitPublicCG_bounds {n : ℕ} {f : PartialBooleanFunction n}
    (hf : HasSensitivePair f) :
    (partialSensitivity f : ℝ) ≤ singleBitPublicCG f ∧
    singleBitPublicCG f ≤ Real.exp 2 * (partialSensitivity f : ℝ) := by
  classical
  have hnc := isNonconstant_of_hasSensitivePair hf
  have hn : 0 < n := pos_of_isNonconstant hnc
  have hs_pos : 0 < partialSensitivity f := hasSensitivePair_iff_partialSensitivity_pos.1 hf
  have hs_rpos : (0 : ℝ) < (partialSensitivity f : ℝ) := Nat.cast_pos.2 hs_pos
  set s := partialSensitivity f
  -- First establish the upper bound `CG_{[1]}^{pub}(f) ≤ e² · s(f)` via coordinate hashing.
  have hupper : (Real.exp 2 * (s : ℝ))⁻¹ ≤ singleBitPublicWinProb f := by
    let d₀ : Fin n := ⟨0, hn⟩
    let p : ℝ := (s : ℝ)⁻¹
    have hp_pos : 0 < p := inv_pos.2 hs_rpos
    have hp_le1 : p ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hs_pos)
    let μ : (Fin n → Bool) → ℝ := fun r => ∏ j : Fin n, if r j then p else 1 - p
    have hμ_nn : ∀ r, 0 ≤ μ r := fun r =>
      Finset.prod_nonneg fun j _ => by split_ifs <;> linarith
    have hμ_sum : ∑ r : Fin n → Bool, μ r = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then p else 1 - p)]
      simp
    let strat : (Fin n → Bool) → DetStrategy f := fun r =>
      (fun x => match ((partialSensitiveCoords f x.1).filter fun j => r j = true).toList with
        | [i] => i
        | _ => d₀,
       fun y => match ((partialSensitiveCoords f y.1).filter fun j => r j = true).toList with
        | [i] => i
        | _ => d₀)
    -- Push forward `μ` to a `IsPublicStrategy f q`.
    let q : DetStrategy f → ℝ := fun S => ∑ r : Fin n → Bool, if strat r = S then μ r else 0
    have hq : IsPublicStrategy f q := by
      refine ⟨fun S => Finset.sum_nonneg fun r _ => by
        split_ifs <;> [exact hμ_nn r; exact le_rfl], ?_⟩
      simp only [q]
      rw [Finset.sum_comm]
      calc ∑ r : Fin n → Bool, ∑ S : DetStrategy f, (if strat r = S then μ r else 0)
          = ∑ r : Fin n → Bool, μ r := Finset.sum_congr rfl fun r _ => by simp
        _ = 1 := hμ_sum
    have hwin_q : ∀ (x : ZeroInputs f) (y : OneInputs f) (i : Fin n),
        Function.update x.1 i (!x.1 i) = y.1 →
          (Real.exp 2 * (s : ℝ))⁻¹ ≤ publicPairWin q x y := by
      intro x y i hxy
      have hne_i : x.1 i ≠ y.1 i := by rw [← hxy]; simp
      have hsi_x : i ∈ partialSensitiveCoords f x.1 := by
        simp [partialSensitiveCoords, IsPartialSensitiveCoord, x.2, hxy, y.2]
      have hsi_y : i ∈ partialSensitiveCoords f y.1 := by
        rw [partialSensitiveCoords, Finset.mem_filter]
        refine ⟨Finset.mem_univ i, ?_⟩
        rw [← hxy]; exact isPartialSensitiveCoord_update_not_iff.2 (Finset.mem_filter.1 hsi_x).2
      let U : Finset (Fin n) := partialSensitiveCoords f x.1 ∪ partialSensitiveCoords f y.1
      have hiU : i ∈ U := Finset.mem_union_left _ hsi_x
      have hU_card : U.card ≤ 2 * s := by
        calc U.card ≤ (partialSensitiveCoords f x.1).card + (partialSensitiveCoords f y.1).card :=
              Finset.card_union_le _ _
          _ ≤ s + s := Nat.add_le_add
              (Finset.le_sup (f := partialSensitivityAt f) (Finset.mem_univ x.1))
              (Finset.le_sup (f := partialSensitivityAt f) (Finset.mem_univ y.1))
          _ = 2 * s := by ring
      have hhash := bernoulli_unique_prob U i hiU p
      have hgood : ∀ r : Fin n → Bool, (r i = true ∧ ∀ j ∈ U, j ≠ i → r j = false) →
          IsCorrect (strat r) x y := by
        intro r ⟨hri, hrother⟩
        have hfx : (partialSensitiveCoords f x.1).filter (fun j => r j = true) = {i} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hjx, hrj⟩
            by_contra hne
            have := hrother j (Finset.mem_union_left _ hjx) hne
            simp [this] at hrj
          · rintro rfl; exact ⟨hsi_x, hri⟩
        have hfy : (partialSensitiveCoords f y.1).filter (fun j => r j = true) = {i} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hjy, hrj⟩
            by_contra hne
            have := hrother j (Finset.mem_union_right _ hjy) hne
            simp [this] at hrj
          · rintro rfl; exact ⟨hsi_y, hri⟩
        refine ⟨by simp [strat, hfx, hfy], by simp [strat, hfx, hne_i]⟩
      have hpush : publicPairWin q x y =
          ∑ r : Fin n → Bool, if IsCorrect (strat r) x y then μ r else 0 := by
        simp only [publicPairWin_eq_sum, q]
        have h1 : (∑ S : DetStrategy f, if IsCorrect S x y then
            ∑ r : Fin n → Bool, (if strat r = S then μ r else 0) else 0) =
            ∑ S : DetStrategy f, ∑ r : Fin n → Bool,
              if IsCorrect S x y ∧ strat r = S then μ r else 0 :=
          Finset.sum_congr rfl fun S _ => by by_cases h : IsCorrect S x y <;> simp [h]
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single (strat r)]
        · simp
        · intro S _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hpush]
      calc (Real.exp 2 * (s : ℝ))⁻¹ = (s : ℝ)⁻¹ * Real.exp (-2) := by
            rw [mul_inv, Real.exp_neg]; ring
        _ ≤ p * (1 - p) ^ (U.card - 1) := by
            refine mul_le_mul_of_nonneg_left ?_ hp_pos.le
            have hcx : (partialSensitiveCoords f x.1).card ≤ s :=
              Finset.le_sup (f := partialSensitivityAt f) (Finset.mem_univ x.1)
            have hcy : (partialSensitiveCoords f y.1).card ≤ s :=
              Finset.le_sup (f := partialSensitivityAt f) (Finset.mem_univ y.1)
            have hinter :
                1 ≤ (partialSensitiveCoords f x.1 ∩ partialSensitiveCoords f y.1).card :=
              Finset.card_pos.2 ⟨i, Finset.mem_inter.2 ⟨hsi_x, hsi_y⟩⟩
            have hsum_ui := Finset.card_union_add_card_inter
              (partialSensitiveCoords f x.1) (partialSensitiveCoords f y.1)
            have hcard_U :
                U.card = (partialSensitiveCoords f x.1 ∪ partialSensitiveCoords f y.1).card := rfl
            by_cases hs1 : s = 1
            · have h0 : U.card - 1 = 0 := by omega
              rw [h0, pow_zero]
              exact Real.exp_le_one_iff.2 (by norm_num)
            · have hs2 : 2 ≤ s := by omega
              have hcard_le : U.card - 1 ≤ 2 * (s - 1) := by omega
              calc Real.exp (-2) ≤ (1 - (s : ℝ)⁻¹) ^ (2 * (s - 1)) :=
                    exp_neg_two_le_one_sub_inv_pow (by omega)
                _ ≤ (1 - (s : ℝ)⁻¹) ^ (U.card - 1) :=
                    pow_le_pow_of_le_one (by linarith) (by linarith) hcard_le
        _ = ∑ r : Fin n → Bool, if r i = true ∧ ∀ j ∈ U, j ≠ i → r j = false then μ r else 0 :=
            hhash.symm
        _ ≤ ∑ r : Fin n → Bool, if IsCorrect (strat r) x y then μ r else 0 :=
            Finset.sum_le_sum fun r _ => by
              split_ifs with h1 h2
              · exact le_rfl
              · exact absurd (hgood r h1) h2
              · exact hμ_nn r
              · exact le_rfl
    have hbdd : BddAbove {ω : ℝ | ∃ p, IsPublicStrategy f p ∧
        ∀ (x : ZeroInputs f) (y : OneInputs f) (i : Fin n),
          Function.update x.1 i (!x.1 i) = y.1 → ω ≤ publicPairWin p x y} := by
      obtain ⟨x₀, i₀, hi₀⟩ := hf
      refine ⟨1, ?_⟩
      rintro ω ⟨p, hp, hω⟩
      calc ω ≤ publicPairWin p x₀ ⟨Function.update x₀.1 i₀ (!x₀.1 i₀), hi₀⟩ :=
            hω x₀ ⟨Function.update x₀.1 i₀ (!x₀.1 i₀), hi₀⟩ i₀ rfl
        _ ≤ ∑ S : DetStrategy f, p S :=
            Finset.sum_le_sum fun S _ => by split_ifs <;> [exact le_rfl; exact hp.1 S]
        _ = 1 := hp.2
    exact le_csSup hbdd ⟨q, hq, hwin_q⟩
  have hwp_pos : 0 < singleBitPublicWinProb f := lt_of_lt_of_le (by positivity) hupper
  -- Second establish the lower bound `s(f) ≤ CG_{[1]}^{pub}(f)`, i.e., `ω_{[1]}^{pub}(f) ≤ 1 / s`.
  have hlower : singleBitPublicWinProb f ≤ (s : ℝ)⁻¹ := by
    obtain ⟨z₀, -, hz₀⟩ :=
      Finset.exists_max_image Finset.univ (partialSensitivityAt f) Finset.univ_nonempty
    have hsens_eq : s = partialSensitivityAt f z₀ :=
      le_antisymm (Finset.sup_le fun y hy => hz₀ y hy) (Finset.le_sup (Finset.mem_univ z₀))
    have hz₀_def : (f z₀).isSome := by
      have : 0 < partialSensitivityAt f z₀ := hsens_eq ▸ hs_pos
      obtain ⟨i, hi⟩ := Finset.card_pos.1 this
      exact (Finset.mem_filter.1 hi).2.1
    have hne : {ω : ℝ | ∃ p, IsPublicStrategy f p ∧
        ∀ (x : ZeroInputs f) (y : OneInputs f) (i : Fin n),
          Function.update x.1 i (!x.1 i) = y.1 → ω ≤ publicPairWin p x y}.Nonempty := by
      by_contra hempty
      have h0 := hwp_pos
      unfold singleBitPublicWinProb at h0
      rw [Set.not_nonempty_iff_eq_empty.1 hempty, Real.sSup_empty] at h0
      exact lt_irrefl 0 h0
    refine csSup_le hne ?_
    rintro ω ⟨p, hp, hω⟩
    -- Average `ω` over the `s` sensitive neighbors of `z₀`: each deterministic strategy can get
    -- at most ONE sensitive neighbor of `z₀` right!
    have hsum_le1 : (s : ℝ) * ω ≤ 1 := by
      cases hfz₀ : f z₀ with
      | none => simp [hfz₀] at hz₀_def
      | some b =>
        cases b
        · -- `z₀` is a `0`-input.
          let x₀ : ZeroInputs f := ⟨z₀, hfz₀⟩
          have hpair : ∀ i ∈ partialSensitiveCoords f z₀,
              ω ≤ ∑ S : DetStrategy f, if S.1 x₀ = i then p S else 0 := by
            intro i hi
            have hsens : IsPartialSensitiveCoord f z₀ i := (Finset.mem_filter.1 hi).2
            have hyi : f (Function.update z₀ i (!z₀ i)) = some true := by
              cases h : f (Function.update z₀ i (!z₀ i)) with
              | none => simp [IsPartialSensitiveCoord, h] at hsens
              | some b' =>
                cases b'
                · exfalso; exact hsens.2.2 (by rw [hfz₀, h])
                · rfl
            let yi : OneInputs f := ⟨Function.update z₀ i (!z₀ i), hyi⟩
            calc ω ≤ publicPairWin p x₀ yi := hω x₀ yi i rfl
              _ ≤ ∑ S : DetStrategy f, if S.1 x₀ = i then p S else 0 := by
                  rw [publicPairWin_eq_sum]
                  refine Finset.sum_le_sum fun S _ => ?_
                  by_cases hc : IsCorrect S x₀ yi
                  · have hSi : S.1 x₀ = i := by
                      by_contra hne_i
                      have heq : x₀.1 (S.1 x₀) = yi.1 (S.1 x₀) := by
                        simp [x₀, yi, Function.update_of_ne hne_i]
                      exact hc.2 heq
                    simp [hc, hSi]
                  · split_ifs <;> [exact hp.1 S; exact le_rfl]
          calc (s : ℝ) * ω = ∑ _i ∈ partialSensitiveCoords f z₀, ω := by
                rw [hsens_eq, Finset.sum_const, nsmul_eq_mul]; rfl
            _ ≤ ∑ i ∈ partialSensitiveCoords f z₀, ∑ S : DetStrategy f,
                  if S.1 x₀ = i then p S else 0 := Finset.sum_le_sum hpair
            _ = ∑ S : DetStrategy f, ∑ i ∈ partialSensitiveCoords f z₀,
                  if S.1 x₀ = i then p S else 0 := Finset.sum_comm
            _ ≤ ∑ S : DetStrategy f, p S := Finset.sum_le_sum fun S _ => by
                by_cases hmem : S.1 x₀ ∈ partialSensitiveCoords f z₀
                · rw [Finset.sum_eq_single (S.1 x₀)]
                  · simp
                  · intro i _ hne; simp [hne.symm]
                  · intro h; exact absurd hmem h
                · rw [Finset.sum_eq_zero]
                  · exact hp.1 S
                  · intro i hi; simp [show S.1 x₀ ≠ i from fun h => hmem (h ▸ hi)]
            _ = 1 := hp.2
        · -- `z₀` is a `1`-input.
          let y₀ : OneInputs f := ⟨z₀, hfz₀⟩
          have hpair : ∀ i ∈ partialSensitiveCoords f z₀,
              ω ≤ ∑ S : DetStrategy f, if S.2 y₀ = i then p S else 0 := by
            intro i hi
            have hsens : IsPartialSensitiveCoord f z₀ i := (Finset.mem_filter.1 hi).2
            have hxi : f (Function.update z₀ i (!z₀ i)) = some false := by
              cases h : f (Function.update z₀ i (!z₀ i)) with
              | none => simp [IsPartialSensitiveCoord, h] at hsens
              | some b' =>
                cases b'
                · rfl
                · exfalso; exact hsens.2.2 (by rw [hfz₀, h])
            let xi : ZeroInputs f := ⟨Function.update z₀ i (!z₀ i), hxi⟩
            have hinv : Function.update xi.1 i (!xi.1 i) = y₀.1 := by
              simp [xi, y₀, Function.update_self, Bool.not_not, Function.update_idem,
                Function.update_eq_self]
            calc ω ≤ publicPairWin p xi y₀ := hω xi y₀ i hinv
              _ ≤ ∑ S : DetStrategy f, if S.2 y₀ = i then p S else 0 := by
                  rw [publicPairWin_eq_sum]
                  refine Finset.sum_le_sum fun S _ => ?_
                  by_cases hc : IsCorrect S xi y₀
                  · have hSi : S.2 y₀ = i := by
                      by_contra hne_i
                      have heq : xi.1 (S.1 xi) = y₀.1 (S.1 xi) := by
                        rw [hc.1]; simp [xi, y₀, Function.update_of_ne hne_i]
                      exact hc.2 heq
                    simp [hc, hSi]
                  · split_ifs <;> [exact hp.1 S; exact le_rfl]
          calc (s : ℝ) * ω = ∑ _i ∈ partialSensitiveCoords f z₀, ω := by
                rw [hsens_eq, Finset.sum_const, nsmul_eq_mul]; rfl
            _ ≤ ∑ i ∈ partialSensitiveCoords f z₀, ∑ S : DetStrategy f,
                  if S.2 y₀ = i then p S else 0 := Finset.sum_le_sum hpair
            _ = ∑ S : DetStrategy f, ∑ i ∈ partialSensitiveCoords f z₀,
                  if S.2 y₀ = i then p S else 0 := Finset.sum_comm
            _ ≤ ∑ S : DetStrategy f, p S := Finset.sum_le_sum fun S _ => by
                by_cases hmem : S.2 y₀ ∈ partialSensitiveCoords f z₀
                · rw [Finset.sum_eq_single (S.2 y₀)]
                  · simp
                  · intro i _ hne; simp [hne.symm]
                  · intro h; exact absurd hmem h
                · rw [Finset.sum_eq_zero]
                  · exact hp.1 S
                  · intro i hi; simp [show S.2 y₀ ≠ i from fun h => hmem (h ▸ hi)]
            _ = 1 := hp.2
    have := (le_div_iff₀' hs_rpos).2 hsum_le1
    rwa [one_div] at this
  refine ⟨?_, ?_⟩
  · calc (s : ℝ) = (s : ℝ)⁻¹⁻¹ := (inv_inv _).symm
      _ ≤ (singleBitPublicWinProb f)⁻¹ := inv_anti₀ hwp_pos hlower
  · exact (inv_anti₀ (by positivity) hupper).trans_eq (inv_inv (Real.exp 2 * (s : ℝ)))

/-- **Theorem 38(2)**: for every (possibly partial) Boolean function `f` with `s(f) ≠ 0`,
`CG_{[1]}(f) = λ(f)²`. -/
theorem singleBitPrivateCG_eq_spectralSensitivity_sq {n : ℕ} {f : PartialBooleanFunction n}
    (hf : HasSensitivePair f) :
    singleBitPrivateCG f = (partialSpectralSensitivity f) ^ 2 := by
  rw [partialSpectralSensitivity_eq_singleBitMM hf, singleBitMM_eq_prob_formulation hf]
  have hnc := isNonconstant_of_hasSensitivePair hf
  have hn : 0 < n := pos_of_isNonconstant hnc
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨x₀, i₀, hi₀⟩ := hf
  let y₀ : OneInputs f := ⟨Function.update x₀.1 i₀ (!x₀.1 i₀), hi₀⟩
  set S_mm := {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧
    ∀ (x : ZeroInputs f) (y : OneInputs f) (i : Fin n),
      Function.update x.1 i (!x.1 i) = y.1 →
        ω ≤ Real.sqrt (p (zeroToDefined x) i * p (oneToDefined y) i)}
  set S_cg := {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧
    ∀ (x : ZeroInputs f) (y : OneInputs f) (i : Fin n),
      Function.update x.1 i (!x.1 i) = y.1 →
        ω ≤ p (zeroToDefined x) i * p (oneToDefined y) i}
  have hmem_mm : (n : ℝ)⁻¹ ∈ S_mm :=
    ⟨fun _ _ => (n : ℝ)⁻¹, ⟨fun _ _ => inv_nonneg.2 hn_pos.le, fun _ => by simp [hn_pos.ne']⟩,
      fun _ _ _ _ => by rw [Real.sqrt_mul_self (inv_nonneg.2 hn_pos.le)]⟩
  have hmem_cg : ((n : ℝ) ^ 2)⁻¹ ∈ S_cg :=
    ⟨fun _ _ => (n : ℝ)⁻¹, ⟨fun _ _ => inv_nonneg.2 hn_pos.le, fun _ => by simp [hn_pos.ne']⟩,
      fun _ _ _ _ => by ring_nf; exact le_rfl⟩
  have hbdd_mm : BddAbove S_mm := by
    refine ⟨1, ?_⟩
    rintro ω ⟨p, hp, hω⟩
    calc ω ≤ Real.sqrt (p (zeroToDefined x₀) i₀ * p (oneToDefined y₀) i₀) := hω x₀ y₀ i₀ rfl
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (privateStrategy_mul_le_one hp x₀ y₀ i₀)
      _ = 1 := Real.sqrt_one
  have hbdd_cg : BddAbove S_cg := by
    refine ⟨1, ?_⟩
    rintro ω ⟨p, hp, hω⟩
    exact (hω x₀ y₀ i₀ rfl).trans (privateStrategy_mul_le_one hp x₀ y₀ i₀)
  have hval_eq : singleBitPrivateWinProb f = (singleBitMMVal f) ^ 2 := by
    apply le_antisymm
    · refine csSup_le ⟨_, hmem_cg⟩ ?_
      rintro ω ⟨p, hp, hω⟩
      rcases le_or_gt ω 0 with hω0 | hω0
      · exact hω0.trans (sq_nonneg _)
      · have hsqrt_mem : Real.sqrt ω ∈ S_mm :=
          ⟨p, hp, fun x y i hxy => Real.sqrt_le_sqrt (hω x y i hxy)⟩
        have hle : Real.sqrt ω ≤ singleBitMMVal f := le_csSup hbdd_mm hsqrt_mem
        calc ω = (Real.sqrt ω) ^ 2 := (Real.sq_sqrt hω0.le).symm
          _ ≤ (singleBitMMVal f) ^ 2 := by gcongr
    · have hmm_pos : 0 < singleBitMMVal f :=
        lt_of_lt_of_le (inv_pos.2 hn_pos) (le_csSup hbdd_mm hmem_mm)
      have hcg_pos : 0 < singleBitPrivateWinProb f :=
        lt_of_lt_of_le (by positivity) (le_csSup hbdd_cg hmem_cg)
      suffices h : singleBitMMVal f ≤ Real.sqrt (singleBitPrivateWinProb f) by
        calc (singleBitMMVal f) ^ 2 ≤ (Real.sqrt (singleBitPrivateWinProb f)) ^ 2 := by
              gcongr
          _ = singleBitPrivateWinProb f := Real.sq_sqrt hcg_pos.le
      refine csSup_le ⟨_, hmem_mm⟩ ?_
      rintro ω ⟨p, hp, hω⟩
      rcases le_or_gt ω 0 with hω0 | hω0
      · exact hω0.trans (Real.sqrt_nonneg _)
      · have hsq_mem : ω ^ 2 ∈ S_cg := ⟨p, hp, fun x y i hxy => by
          have h1 := hω x y i hxy
          calc ω ^ 2 ≤ (Real.sqrt (p (zeroToDefined x) i * p (oneToDefined y) i)) ^ 2 := by gcongr
            _ = p (zeroToDefined x) i * p (oneToDefined y) i :=
                Real.sq_sqrt (mul_nonneg (hp.1 _ i) (hp.1 _ i))⟩
        have hle := le_csSup hbdd_cg hsq_mem
        rw [← Real.sqrt_sq hω0.le]
        exact Real.sqrt_le_sqrt hle
  unfold singleBitPrivateCG
  rw [hval_eq, inv_pow]

/-- Monotonicity: restricting the promise to adjacent sensitive pairs can only increase the
private-coin winning probability, so `CG_{[1]}(f) ≤ CG(f)`. -/
theorem singleBitPrivateCG_le_privateCG {n : ℕ} {f : PartialBooleanFunction n}
    (hf : HasSensitivePair f) :
    singleBitPrivateCG f ≤ privateCG f := by
  have hnc := isNonconstant_of_hasSensitivePair hf
  have hwp_pos : 0 < privateWinProb f := privateWinProb_pos hnc
  have hne : {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧ ∀ x y, ω ≤ privatePairWin p x y}.Nonempty := by
    by_contra hempty
    have h0 := hwp_pos
    rw [privateWinProb_eq_sSup] at h0
    rw [Set.not_nonempty_iff_eq_empty.1 hempty, Real.sSup_empty] at h0
    exact lt_irrefl 0 h0
  obtain ⟨x₀, i₀, hi₀⟩ := hf
  let y₀ : OneInputs f := ⟨Function.update x₀.1 i₀ (!x₀.1 i₀), hi₀⟩
  have hbdd : BddAbove {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧
      ∀ (x : ZeroInputs f) (y : OneInputs f) (i : Fin n),
        Function.update x.1 i (!x.1 i) = y.1 →
          ω ≤ p (zeroToDefined x) i * p (oneToDefined y) i} := by
    refine ⟨1, ?_⟩
    rintro ω ⟨p, hp, hω⟩
    exact (hω x₀ y₀ i₀ rfl).trans (privateStrategy_mul_le_one hp x₀ y₀ i₀)
  have hle : privateWinProb f ≤ singleBitPrivateWinProb f := by
    refine csSup_le hne ?_
    rintro ω ⟨p, hp, hω⟩
    refine le_csSup hbdd ⟨p, hp, fun x y i hxy => ?_⟩
    have hpair : privatePairWin p x y = p (zeroToDefined x) i * p (oneToDefined y) i := by
      rw [privatePairWin_eq_sum]
      rw [Finset.sum_eq_single i]
      · have hne_i : x.1 i ≠ y.1 i := by rw [← hxy]; simp
        simp [hne_i]
      · intro j _ hji
        have heq_j : x.1 j = y.1 j := by rw [← hxy]; simp [Function.update_of_ne hji]
        simp [heq_j]
      · intro h; exact absurd (Finset.mem_univ i) h
    exact (hω x y).trans_eq hpair
  exact inv_anti₀ hwp_pos hle

end Papers.lipics_itcs_2023_32

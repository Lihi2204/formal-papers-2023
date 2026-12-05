module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kabgyun Jeong, "Sample-size-reduction of
   quantum states for the noisy linear problem", arXiv:2301.02988v1,
   https://arxiv.org/abs/2301.02988v1, DOI: https://doi.org/10.1016/j.aop.2022.169215. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2301_02988.Defs
public import Papers.arxiv_2301_02988.SchattenAndNets
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Haar-Random Unitary Twirling, Sphere Pushforward, and Overlap Concentration

This module establishes the Haar-measure identities and tail bounds needed for Theorem 1 and
Lemma 6 of `arXiv:2301.02988`:

- **Bounded difference (`main.tex:337-342`, `bounded_diff_randomizingDeviation`)**: changing one
  unitary in `(U_j)_{j=1}^m` changes `‖Λ(φ) - 𝟙_d / d‖_p` by at most `2^(1/p) / m`.
- **Schatten norm continuity (`continuous_schattenNorm`)**: `A ↦ ‖A‖_p` is continuous on
  `Matrix (Fin d) (Fin d) ℂ` for every `p ≥ 1`.
- **Eq. (7) (`main.tex:129`, `haar_twirl_eq_trace_div_dim_smul_one`,
  `haar_twirl_eq_maximallyMixed`)**: Haar-average twirling of any matrix `M` equals
  `(Tr(M) / d) • 𝟙_d`, and for any density matrix `ρ` equals `maximallyMixedState d`.
- **Haar pushforward & overlap law (`map_mulVec_unitaryHaarMeasure`,
  `map_sq_inner_unitaryHaarMeasure`)**: `U ↦ U ψ` pushes `unitaryHaarMeasure d` forward to
  `uniformSphereMeasure (EuclideanSpace ℂ (Fin d))`, and `U ↦ |⟨φ, U ψ⟩|²` has exact distribution
  `betaMeasure 1 (d - 1)` for `d ≥ 2`.
- **Beta-overlap Chernoff concentration (`haar_overlap_chernoff`)**: for `m` i.i.d. Haar unitaries,
  the empirical overlap `(1 / m) ∑_j d |⟨φ, U_j ψ⟩|²` satisfies the two-sided Chernoff tail bound
  `2 * exp(-m * min(t, t²) / 4)` for all `t ≥ 0`.
-/

public section

namespace Papers.arxiv_2301_02988

open scoped BigOperators Matrix Real NNReal ENNReal ComplexOrder
open Cslib.Quantum Matrix Matrix.OrderedSVD MeasureTheory ProbabilityTheory
open TauCeti TauCeti.Probability

/-! ### Borel space on `Fin m → U(d)`, Schatten continuity, and bounded differences -/

/-- `Fin m → U(d)` carries its Borel measurable space (via second-countability of `Matrix`). -/
theorem unitaryGroup_pi_borelSpace (d m : ℕ) :
    BorelSpace (Fin m → Matrix.unitaryGroup (Fin d) ℂ) := by
  let hhomeo : Matrix (Fin d) (Fin d) ℂ ≃ₜ (Fin d → Fin d → ℂ) :=
    { toEquiv := Matrix.of.symm
      continuous_toFun :=
        continuous_pi fun i => continuous_pi fun j => continuous_id.matrix_elem i j
      continuous_invFun :=
        continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i) }
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℂ) :=
    hhomeo.isInducing.secondCountableTopology
  have : SecondCountableTopology (Matrix.unitaryGroup (Fin d) ℂ) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact Pi.borelSpace

/-- The Schatten `p`-norm (`1 ≤ p`) is continuous on `Matrix (Fin d) (Fin d) ℂ`. -/
theorem continuous_schattenNorm {d : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    Continuous (fun A : Matrix (Fin d) (Fin d) ℂ => schattenNorm p A) := by
  have hsch2_cont : Continuous (fun A : Matrix (Fin d) (Fin d) ℂ => schattenNorm 2 A) := by
    have hrew : (fun A : Matrix (Fin d) (Fin d) ℂ => schattenNorm 2 A) =
        fun A => Real.sqrt ((Aᴴ * A).trace.re) := by
      funext A
      have hsq : schattenNorm 2 A ^ 2 = (Aᴴ * A).trace.re := by
        rw [schattenNorm_two_sq, sum_sq_singVal_eq_re_trace_conjTranspose_mul]
        rfl
      rw [← hsq, Real.sqrt_sq (schattenNorm_nonneg 2 A)]
    rw [hrew]
    exact Real.continuous_sqrt.comp
      (Complex.continuous_re.comp ((continuous_star.mul continuous_id).matrix_trace))
  have hspec_le2 : ∀ C : Matrix (Fin d) (Fin d) ℂ, spectralOpNorm C ≤ schattenNorm 2 C := by
    intro C
    by_cases hd0 : d = 0
    · subst hd0
      have hC : C = 0 := Subsingleton.elim C 0
      rw [hC, spectralOpNorm_zero, schattenNorm_zero (by norm_num)]
    have hmin : 0 < min d d := by omega
    rw [spectralOpNorm_eq_singVal_zero C hmin]
    have hsq : singVal C ⟨0, hmin⟩ ^ 2 ≤ schattenNorm 2 C ^ 2 := by
      rw [schattenNorm_two_sq]
      exact Finset.single_le_sum (fun k _ => sq_nonneg _)
        (Finset.mem_univ (⟨0, hmin⟩ : Fin (min d d)))
    nlinarith [singVal_nonneg C ⟨0, hmin⟩, schattenNorm_nonneg 2 C]
  have hle2 : ∀ C : Matrix (Fin d) (Fin d) ℂ,
      schattenNorm p C ≤ (d : ℝ) ^ (1 / p) * schattenNorm 2 C := fun C =>
    le_trans (schattenNorm_le_dim_rpow_mul_spectralOpNorm hp C)
      (mul_le_mul_of_nonneg_left (hspec_le2 C) (Real.rpow_nonneg (Nat.cast_nonneg d) _))
  rw [continuous_iff_continuousAt]
  intro A
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hdom : Filter.Tendsto
      (fun B : Matrix (Fin d) (Fin d) ℂ => (d : ℝ) ^ (1 / p) * schattenNorm 2 (B - A))
      (nhds A) (nhds 0) := by
    have hc : Continuous (fun B : Matrix (Fin d) (Fin d) ℂ =>
        (d : ℝ) ^ (1 / p) * schattenNorm 2 (B - A)) :=
      continuous_const.mul (hsch2_cont.comp (continuous_id.sub continuous_const))
    have ht := hc.continuousAt (x := A)
    simpa [sub_self, schattenNorm_zero (by norm_num : (0 : ℝ) < 2)] using ht.tendsto
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun B => by
      rw [Real.dist_eq]
      exact le_trans (abs_schattenNorm_sub_le hp B A) (hle2 (B - A)))
    hdom

/-- Changing a single unitary in `(U_j)_{j=1}^m` changes `randomizingDeviation p φ U` by at most
`2^(1/p) / m` (`main.tex:337-342`). -/
theorem bounded_diff_randomizingDeviation {d m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 1 ≤ p)
    {φ : EuclideanSpace ℂ (Fin d)} (hφ : ‖φ‖ = 1)
    (j : Fin m) (U U' : Fin m → Matrix.unitaryGroup (Fin d) ℂ)
    (hdiff : ∀ l : Fin m, l ≠ j → U l = U' l) :
    |randomizingDeviation p φ U - randomizingDeviation p φ U'| ≤
      (2 : ℝ) ^ (1 / p) / (m : ℝ) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have htri :
      |randomizingDeviation p φ U - randomizingDeviation p φ U'| ≤
        schattenNorm p (randomUnitaryChannel U (pureState φ) -
          randomUnitaryChannel U' (pureState φ)) := by
    rw [randomizingDeviation_eq, randomizingDeviation_eq]
    have hsub : (randomUnitaryChannel U (pureState φ) - maximallyMixedState d) -
        (randomUnitaryChannel U' (pureState φ) - maximallyMixedState d) =
        randomUnitaryChannel U (pureState φ) - randomUnitaryChannel U' (pureState φ) := by abel
    simpa [hsub] using abs_schattenNorm_sub_le hp
      (randomUnitaryChannel U (pureState φ) - maximallyMixedState d)
      (randomUnitaryChannel U' (pureState φ) - maximallyMixedState d)
  have hsub_eq : randomUnitaryChannel U (pureState φ) - randomUnitaryChannel U' (pureState φ) =
      (((m : ℝ)⁻¹ : ℝ) : ℂ) •
        (pureState (Matrix.toEuclideanLin (U j : Matrix (Fin d) (Fin d) ℂ) φ) -
          pureState (Matrix.toEuclideanLin (U' j : Matrix (Fin d) (Fin d) ℂ) φ)) := by
    have hconj_pure : ∀ V : Matrix.unitaryGroup (Fin d) ℂ,
        (V : Matrix (Fin d) (Fin d) ℂ) * pureState φ * (V : Matrix (Fin d) (Fin d) ℂ)ᴴ =
          pureState (Matrix.toEuclideanLin (V : Matrix (Fin d) (Fin d) ℂ) φ) := by
      intro V
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureState_apply]
      have h1 : (Matrix.toEuclideanLin (V : Matrix (Fin d) (Fin d) ℂ) φ).ofLp a =
          ∑ k : Fin d, (V : Matrix (Fin d) (Fin d) ℂ) a k * φ.ofLp k := rfl
      have h2 : (Matrix.toEuclideanLin (V : Matrix (Fin d) (Fin d) ℂ) φ).ofLp b =
          ∑ l : Fin d, (V : Matrix (Fin d) (Fin d) ℂ) b l * φ.ofLp l := rfl
      rw [h1, h2, star_sum, Finset.sum_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum, star_mul']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hcast : ((m : ℂ)⁻¹) = (((m : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    simp only [randomUnitaryChannel_eq, hcast, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · rw [hconj_pure (U j), hconj_pure (U' j)]
    · intro l _ hl
      rw [hdiff l hl, sub_self]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hnorm_unit : ∀ V : Matrix.unitaryGroup (Fin d) ℂ,
      ‖Matrix.toEuclideanLin (V : Matrix (Fin d) (Fin d) ℂ) φ‖ = 1 := by
    intro V
    have hV' : (V : Matrix (Fin d) (Fin d) ℂ)ᴴ * (V : Matrix (Fin d) (Fin d) ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.property
    have hinner : inner ℂ (Matrix.toEuclideanLin (V : Matrix (Fin d) (Fin d) ℂ) φ)
        (Matrix.toEuclideanLin (V : Matrix (Fin d) (Fin d) ℂ) φ) = inner ℂ φ φ := by
      have hmul : (Matrix.toEuclideanLin (V : Matrix (Fin d) (Fin d) ℂ) φ).ofLp =
          (V : Matrix (Fin d) (Fin d) ℂ) *ᵥ φ.ofLp := rfl
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct, hmul,
        Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        hV', Matrix.one_mulVec, dotProduct_comm]
    have hre := congrArg Complex.re hinner
    simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re, hφ, one_pow] at hre
    nlinarith [norm_nonneg (Matrix.toEuclideanLin (V : Matrix (Fin d) (Fin d) ℂ) φ)]
  calc |randomizingDeviation p φ U - randomizingDeviation p φ U'|
      ≤ schattenNorm p (randomUnitaryChannel U (pureState φ) -
          randomUnitaryChannel U' (pureState φ)) := htri
    _ = ‖(((m : ℝ)⁻¹ : ℝ) : ℂ)‖ *
          schattenNorm p
            (pureState (Matrix.toEuclideanLin (U j : Matrix (Fin d) (Fin d) ℂ) φ) -
              pureState (Matrix.toEuclideanLin (U' j : Matrix (Fin d) (Fin d) ℂ) φ)) := by
        rw [hsub_eq, schattenNorm_smul hp0]
    _ ≤ (m : ℝ)⁻¹ * (2 : ℝ) ^ (1 / p) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm_pos)]
        exact mul_le_mul_of_nonneg_left
          (schattenNorm_pureState_sub_le_two_rpow hp (hnorm_unit (U j)) (hnorm_unit (U' j)))
          (inv_nonneg.mpr hm_pos.le)
    _ = (2 : ℝ) ^ (1 / p) / (m : ℝ) := by ring

/-! ### Eq. (7) (`main.tex:129`): Haar Twirling -/

/-- Auxiliary: diagonal sign matrix flipping coordinate `k` is unitary. -/
private def diagSignUnitary {d : ℕ} (k : Fin d) : Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨Matrix.diagonal fun i => if i = k then (-1 : ℂ) else 1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k <;> simp [hik]
    · simp [hij]⟩

/-- Auxiliary: transposition permutation matrix swapping `i` and `j` is unitary. -/
private def swapUnitary {d : ℕ} (i j : Fin d) : Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨Matrix.of fun a b => if a = Equiv.swap i j b then (1 : ℂ) else 0, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (Equiv.swap i j a)]
    · by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    · intro k _ hk
      have hne : a ≠ Equiv.swap i j k := by
        intro h; apply hk
        have := congrArg (Equiv.swap i j) h
        simpa using this.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

/-- **Eq. (7) (`main.tex:129`)**: Haar-average twirling of any matrix `M` equals
`(Tr(M) / d) • 𝟙_d`. -/
theorem haar_twirl_eq_trace_div_dim_smul_one {d : ℕ} (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.of (fun a b =>
        ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
          ((U : Matrix (Fin d) (Fin d) ℂ) * M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) a b
          ∂(unitaryHaarMeasure d)) =
      (M.trace / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  let μ := unitaryHaarMeasure d
  have := unitaryHaarMeasure_isProbabilityMeasure d
  have := unitaryHaarMeasure_isMulLeftInvariant d
  let T : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of fun a b =>
      ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        ((U : Matrix (Fin d) (Fin d) ℂ) * M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) a b ∂μ
  have hcont_mat : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (U : Matrix (Fin d) (Fin d) ℂ) * M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) :=
    ((continuous_subtype_val.mul continuous_const).mul
      (continuous_star.comp continuous_subtype_val))
  have hint_entry : ∀ a b : Fin d, Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      ((U : Matrix (Fin d) (Fin d) ℂ) * M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) a b) μ :=
    fun a b => (hcont_mat.matrix_elem a b).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  -- Conjugation invariance: `V * T * Vᴴ = T` for every unitary `V`.
  have hconj_inv : ∀ V : Matrix.unitaryGroup (Fin d) ℂ,
      (V : Matrix (Fin d) (Fin d) ℂ) * T * (V : Matrix (Fin d) (Fin d) ℂ)ᴴ = T := by
    intro V
    let Vm : Matrix (Fin d) (Fin d) ℂ := V
    change Vm * T * Vmᴴ = T
    ext a b
    have hT_apply : ∀ k l : Fin d, T k l =
        ∫ U, ((U : Matrix (Fin d) (Fin d) ℂ) * M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) k l ∂μ :=
      fun _ _ => rfl
    have hlhs : (Vm * T * Vmᴴ) a b =
        ∑ l : Fin d, (∑ k : Fin d, Vm a k * T k l) * star (Vm b l) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hlhs, hT_apply a b]
    simp_rw [hT_apply]
    have hinner : ∀ l : Fin d,
        (∑ k : Fin d, Vm a k *
          ∫ U, ((U : Matrix (Fin d) (Fin d) ℂ) * M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) k l ∂μ) *
          star (Vm b l) =
        ∫ U, (∑ k : Fin d, Vm a k *
          ((U : Matrix (Fin d) (Fin d) ℂ) * M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) k l) *
          star (Vm b l) ∂μ := by
      intro l
      have h1 : ∑ k : Fin d, Vm a k *
            ∫ U, ((U : Matrix (Fin d) (Fin d) ℂ) * M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) k l ∂μ =
          ∫ U, ∑ k : Fin d, Vm a k *
            ((U : Matrix (Fin d) (Fin d) ℂ) * M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) k l ∂μ := by
        simp_rw [← integral_const_mul]
        exact (MeasureTheory.integral_finsetSum Finset.univ fun k _ =>
          (hint_entry k l).const_mul _).symm
      rw [h1, ← integral_mul_const]
    have hsum_eq :
        ∑ l : Fin d, (∑ k : Fin d, Vm a k *
            ∫ U, ((U : Matrix (Fin d) (Fin d) ℂ) * M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) k l ∂μ) *
            star (Vm b l) =
        ∑ l : Fin d, ∫ U, (∑ k : Fin d, Vm a k *
            ((U : Matrix (Fin d) (Fin d) ℂ) * M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) k l) *
            star (Vm b l) ∂μ := Finset.sum_congr rfl fun l _ => hinner l
    rw [hsum_eq, ← MeasureTheory.integral_finsetSum Finset.univ fun l _ =>
      (integrable_finsetSum Finset.univ fun k _ =>
        (hint_entry k l).const_mul _).mul_const _]
    have hrew : (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        ∑ l : Fin d, (∑ k : Fin d, Vm a k *
          ((U : Matrix (Fin d) (Fin d) ℂ) * M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) k l) *
          star (Vm b l)) =
        fun U => (((V * U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * M *
          ((V * U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)ᴴ) a b := by
      funext U
      have hmat : ((V * U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * M *
          ((V * U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)ᴴ =
          Vm * ((U : Matrix (Fin d) (Fin d) ℂ) * M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) * Vmᴴ := by
        simp only [Vm, Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hmat]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hrew]
    exact MeasureTheory.integral_mul_left_eq_self
      (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        ((U : Matrix (Fin d) (Fin d) ℂ) * M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) a b) V
  -- Off-diagonal entries of `T` vanish using `diagSignUnitary`.
  have hoff : ∀ i j : Fin d, i ≠ j → T i j = 0 := by
    intro i j hij
    have hV := congrFun (congrFun (hconj_inv (diagSignUnitary i)) i) j
    have hneg : ((diagSignUnitary i : Matrix (Fin d) (Fin d) ℂ) * T *
        (diagSignUnitary i : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j = -T i j := by
      simp only [diagSignUnitary, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Pi.star_apply, hij.symm, ↓reduceIte, star_one, neg_mul, one_mul,
        mul_one]
    rw [hneg] at hV
    have h2 : (2 : ℂ) * T i j = 0 := by linear_combination -hV
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  -- Diagonal entries of `T` are all equal using `swapUnitary`.
  have hdiag : ∀ i j : Fin d, T i i = T j j := by
    intro i j
    have hV := congrFun (congrFun (hconj_inv (swapUnitary i j)) i) i
    have hswap : ((swapUnitary i j : Matrix (Fin d) (Fin d) ℂ) * T *
        (swapUnitary i j : Matrix (Fin d) (Fin d) ℂ)ᴴ) i i = T j j := by
      simp only [swapUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk
          have hne : i ≠ Equiv.swap i j k := by
            intro h; apply hk
            have := congrArg (Equiv.swap i j) h
            simpa using this.symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro l _ hl
        have hne : i ≠ Equiv.swap i j l := by
          intro h; apply hl
          have := congrArg (Equiv.swap i j) h
          simpa using this.symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hswap] at hV
    exact hV.symm
  let c : ℂ := T ⟨0, hd⟩ ⟨0, hd⟩
  have hT_eq : T = c • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, c]
      exact hdiag i ⟨0, hd⟩
    · simp only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero]
      exact hoff i j hij
  -- Determine `c` by taking the trace.
  have htr : T.trace = M.trace := by
    have h1 : T.trace = ∑ a : Fin d,
        ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
          ((U : Matrix (Fin d) (Fin d) ℂ) * M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) a a ∂μ := rfl
    rw [h1, ← MeasureTheory.integral_finsetSum Finset.univ fun a _ => hint_entry a a]
    have hconst : (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        ∑ a : Fin d, ((U : Matrix (Fin d) (Fin d) ℂ) * M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) a a) =
        fun _ => M.trace := by
      funext U
      change ((U : Matrix (Fin d) (Fin d) ℂ) * M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ).trace = M.trace
      have hU' : (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ) = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
      rw [Matrix.trace_mul_cycle, hU', Matrix.one_mul]
    rw [hconst, integral_const]
    simp [Measure.real, μ, measure_univ]
  have hc : c = M.trace / (d : ℂ) := by
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have h1 : T.trace = (d : ℂ) * c := by
      rw [hT_eq, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
    rw [h1] at htr
    exact eq_div_of_mul_eq hd_ne (by rw [mul_comm]; exact htr)
  change T = _
  rw [hT_eq, hc]

/-- **Eq. (7) for quantum states (`main.tex:129`)**: Haar twirling any density matrix `ρ` yields
the maximally mixed state `𝟙_d / d`. -/
theorem haar_twirl_eq_maximallyMixed {d : ℕ} (hd : 0 < d) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) :
    Matrix.of (fun a b =>
        ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
          ((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) a b
          ∂(unitaryHaarMeasure d)) =
      maximallyMixedState d := by
  rw [haar_twirl_eq_trace_div_dim_smul_one hd ρ, hρ.trace_eq_one, one_div,
    maximallyMixedState_eq_smul_one]

/-! ### Transitivity of `U(d)` and Haar pushforward to the unit sphere & Beta(1, d - 1) -/

/-- Any unit vector in `ℂ^d` (`d ≥ 1`) extends to an orthonormal basis with `b ⟨0, hd⟩ = ψ`. -/
private theorem exists_orthonormalBasis_first {d : ℕ} (hd : 0 < d)
    {ψ : EuclideanSpace ℂ (Fin d)} (hψ : ‖ψ‖ = 1) :
    ∃ b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)), b ⟨0, hd⟩ = ψ := by
  let m : ℕ := d - 1
  have hm : m + 1 = d := by omega
  have hdim_orth : Module.finrank ℂ (Submodule.span ℂ ({ψ} : Set (EuclideanSpace ℂ (Fin d))))ᗮ =
      m := by
    have h1 := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℂ ({ψ} : Set (EuclideanSpace ℂ (Fin d))))
    have hspan : Module.finrank ℂ
        (Submodule.span ℂ ({ψ} : Set (EuclideanSpace ℂ (Fin d)))) = 1 :=
      finrank_span_singleton (by intro h0; simp [h0] at hψ)
    have hfull : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = d := by simp
    omega
  let bOrth : OrthonormalBasis (Fin m) ℂ
      (Submodule.span ℂ ({ψ} : Set (EuclideanSpace ℂ (Fin d))))ᗮ :=
    (stdOrthonormalBasis ℂ _).reindex (finCongr hdim_orth)
  let vec : Fin (m + 1) → EuclideanSpace ℂ (Fin d) := Fin.cons ψ (fun i => (bOrth i : _))
  have hvec_orth : Orthonormal ℂ vec := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [vec, hψ]
    · simp only [vec, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
      exact (bOrth j').property ψ (Submodule.subset_span (Set.mem_singleton ψ))
    · simp only [vec, Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero, ↓reduceIte]
      have h0 : inner ℂ ψ (bOrth i' : EuclideanSpace ℂ (Fin d)) = 0 :=
        (bOrth i').property ψ (Submodule.subset_span (Set.mem_singleton ψ))
      rw [← inner_conj_symm (𝕜 := ℂ) (bOrth i' : EuclideanSpace ℂ (Fin d)) ψ, h0, map_zero]
    · simp only [vec, Fin.cons_succ, Fin.succ_inj]
      simpa using (orthonormal_iff_ite.mp bOrth.orthonormal) i' j'
  let b0 : OrthonormalBasis (Fin (m + 1)) ℂ (EuclideanSpace ℂ (Fin d)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hvec_orth (by
      have hfin : Module.finrank ℂ (Submodule.span ℂ (Set.range vec)) = m + 1 := by
        rw [finrank_span_eq_card hvec_orth.linearIndependent, Fintype.card_fin]
      have hfull : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = d := by simp
      have htop : Submodule.span ℂ (Set.range vec) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by omega)
      rw [htop]; exact Submodule.top_orthogonal_eq_bot)
  refine ⟨b0.reindex (finCongr hm), ?_⟩
  simp [OrthonormalBasis.reindex_apply, b0, vec]

/-- Transitivity of `U(d)` on the unit sphere of `ℂ^d`: for any unit vectors `ψ, φ`, there exists
`V ∈ U(d)` with `V ψ = φ`. -/
theorem exists_unitary_mulVec_eq {d : ℕ} (hd : 0 < d)
    {ψ φ : EuclideanSpace ℂ (Fin d)} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    ∃ V : Matrix.unitaryGroup (Fin d) ℂ,
      Matrix.toEuclideanLin (V : Matrix (Fin d) (Fin d) ℂ) ψ = φ := by
  obtain ⟨bψ, hbψ⟩ := exists_orthonormalBasis_first hd hψ
  obtain ⟨bφ, hbφ⟩ := exists_orthonormalBasis_first hd hφ
  let Uiso : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) :=
    bψ.repr.trans bφ.repr.symm
  let M : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of fun i j => (Uiso (EuclideanSpace.single j 1)).ofLp i
  have hM_apply : ∀ v : EuclideanSpace ℂ (Fin d), Matrix.toEuclideanLin M v = Uiso v := by
    intro v
    have hv : v = ∑ j : Fin d, v.ofLp j • EuclideanSpace.single j (1 : ℂ) := by
      ext i
      simp [EuclideanSpace.single, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    ext i
    change (M *ᵥ v.ofLp) i = _
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, map_smul, WithLp.ofLp_sum,
      Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hM_unit : M ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    have h1 : (Mᴴ * M) i j = inner ℂ (Matrix.toEuclideanLin M (EuclideanSpace.single i 1))
        (Matrix.toEuclideanLin M (EuclideanSpace.single j 1)) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, hM_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [M, mul_comm]
    rw [h1, hM_apply, hM_apply, Uiso.inner_map_map]
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.single, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij]
  refine ⟨⟨M, hM_unit⟩, ?_⟩
  rw [hM_apply]
  dsimp only [Uiso]
  rw [← hbψ, LinearIsometryEquiv.trans_apply, bψ.repr_self, bφ.repr_symm_single, hbφ]

/-- Real linear isometry equivalence of `EuclideanSpace ℂ (Fin d)` induced by `U ∈ U(d)`. -/
private noncomputable def unitaryRealLinearIsometryEquiv {d : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin d) :=
  { toLinearEquiv :=
      { toFun := fun v => Matrix.toEuclideanLin (U : Matrix (Fin d) (Fin d) ℂ) v
        invFun := fun v => Matrix.toEuclideanLin (U : Matrix (Fin d) (Fin d) ℂ)ᴴ v
        map_add' := fun x y => map_add _ x y
        map_smul' := fun r x => by simp
        left_inv := fun v => by
          ext i
          change ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ *ᵥ
            ((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ v.ofLp)) i = v.ofLp i
          have hU' : (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ) = 1 := by
            simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
          rw [Matrix.mulVec_mulVec, hU', Matrix.one_mulVec]
        right_inv := fun v => by
          ext i
          change ((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ
            ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ *ᵥ v.ofLp)) i = v.ofLp i
          have hU : (U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 := by
            simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.property
          rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec] }
    norm_map' := fun v => by
      have hU' : (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ) = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
      have hinner : inner ℂ (Matrix.toEuclideanLin (U : Matrix (Fin d) (Fin d) ℂ) v)
          (Matrix.toEuclideanLin (U : Matrix (Fin d) (Fin d) ℂ) v) = inner ℂ v v := by
        have hmul : (Matrix.toEuclideanLin (U : Matrix (Fin d) (Fin d) ℂ) v).ofLp =
            (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ v.ofLp := rfl
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct, hmul,
          Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          hU', Matrix.one_mulVec, dotProduct_comm]
      have hre := congrArg Complex.re hinner
      simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re] at hre
      change ‖Matrix.toEuclideanLin (U : Matrix (Fin d) (Fin d) ℂ) v‖ = ‖v‖
      nlinarith [norm_nonneg (Matrix.toEuclideanLin (U : Matrix (Fin d) (Fin d) ℂ) v),
        norm_nonneg v] }

/-- Action of `U ∈ U(d)` on the unit sphere `Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1`. -/
noncomputable def unitarySphereAct {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (u : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 :=
  ⟨unitaryRealLinearIsometryEquiv U u.1, by simp⟩

/-- **Haar pushforward to the unit sphere**: for any fixed unit vector `ψ ∈ S^{2d-1}` (`d ≥ 1`),
`U ↦ U ψ` pushes `unitaryHaarMeasure d` forward to
`uniformSphereMeasure (EuclideanSpace ℂ (Fin d))`. -/
theorem map_mulVec_unitaryHaarMeasure {d : ℕ} (hd : 0 < d)
    (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    (unitaryHaarMeasure d).map (fun U => unitarySphereAct U ψ) =
      uniformSphereMeasure (EuclideanSpace ℂ (Fin d)) := by
  have : Nontrivial (EuclideanSpace ℂ (Fin d)) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, ?_⟩⟩
    intro h
    have := congrArg (fun v : EuclideanSpace ℂ (Fin d) => v.ofLp ⟨0, hd⟩) h
    simp [EuclideanSpace.single] at this
  let μ := unitaryHaarMeasure d
  have := unitaryHaarMeasure_isProbabilityMeasure d
  have := unitaryHaarMeasure_isMulRightInvariant d
  let σ := uniformSphereMeasure (EuclideanSpace ℂ (Fin d))
  have hact_cont : Continuous (fun p : Matrix.unitaryGroup (Fin d) ℂ ×
      Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 => unitarySphereAct p.1 p.2) := by
    refine Continuous.subtype_mk ?_ _
    have hcoord : ∀ i : Fin d, Continuous (fun p : Matrix.unitaryGroup (Fin d) ℂ ×
        Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 =>
        (unitaryRealLinearIsometryEquiv p.1 p.2.1).ofLp i) := by
      intro i
      have hfun : (fun p : Matrix.unitaryGroup (Fin d) ℂ ×
          Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 =>
          (unitaryRealLinearIsometryEquiv p.1 p.2.1).ofLp i) =
          fun p => ∑ j : Fin d, (p.1 : Matrix (Fin d) (Fin d) ℂ) i j * p.2.1.ofLp j := by
        funext p; rfl
      rw [hfun]
      refine continuous_finsetSum _ fun j _ => ?_
      have h1 : Continuous (fun p : Matrix.unitaryGroup (Fin d) ℂ ×
          Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 =>
          (p.1 : Matrix (Fin d) (Fin d) ℂ) i j) :=
        (continuous_subtype_val.comp continuous_fst).matrix_elem i j
      have h2 : Continuous (fun p : Matrix.unitaryGroup (Fin d) ℂ ×
          Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 => p.2.1.ofLp j) :=
        ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val).comp continuous_snd
      exact h1.mul h2
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).comp (continuous_pi hcoord)
  have hact_ψ_meas : Measurable (fun U : Matrix.unitaryGroup (Fin d) ℂ => unitarySphereAct U ψ) :=
    (hact_cont.comp (continuous_id.prodMk continuous_const)).measurable
  ext A hA
  rw [Measure.map_apply hact_ψ_meas hA]
  -- Evaluate `∫⁻ p, A.indicator 1 (unitarySphereAct p.1 p.2) ∂(μ.prod σ)` in both orders.
  let g : Matrix.unitaryGroup (Fin d) ℂ →
      Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 → ℝ≥0∞ :=
    fun U u => A.indicator (fun _ => (1 : ℝ≥0∞)) (unitarySphereAct U u)
  have hmeas_ind : Measurable (Function.uncurry g) :=
    (measurable_const.indicator hA).comp hact_cont.measurable
  have hway1 : ∫⁻ U, ∫⁻ u, g U u ∂σ ∂μ = σ A := by
    have hinner : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∫⁻ u, g U u ∂σ = σ A := by
      intro U
      have hinv := (unitaryRealLinearIsometryEquiv U).map_uniformSphereMeasure
      have hact_eq : Subtype.map (unitaryRealLinearIsometryEquiv U)
          (fun x hx => by simpa using hx) = unitarySphereAct U := rfl
      rw [hact_eq] at hinv
      have hmeas_U : Measurable (unitarySphereAct U) :=
        (hact_cont.comp (continuous_const.prodMk continuous_id)).measurable
      have h1 : ∫⁻ u, g U u ∂σ =
          ∫⁻ v, A.indicator (fun _ => (1 : ℝ≥0∞)) v ∂(σ.map (unitarySphereAct U)) :=
        (lintegral_map (measurable_const.indicator hA) hmeas_U).symm
      rw [h1, hinv, lintegral_indicator hA, setLIntegral_one]
    simp_rw [hinner]
    simp [μ, measure_univ]
  have hway2 : ∫⁻ u, ∫⁻ U, g U u ∂μ ∂σ = μ ((fun U => unitarySphereAct U ψ) ⁻¹' A) := by
    have hinner : ∀ u : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1,
        ∫⁻ U, g U u ∂μ = μ ((fun U => unitarySphereAct U ψ) ⁻¹' A) := by
      intro u
      have hψ1 : ‖(ψ : EuclideanSpace ℂ (Fin d))‖ = 1 := by simp
      have hu1 : ‖(u : EuclideanSpace ℂ (Fin d))‖ = 1 := by simp
      obtain ⟨V, hV⟩ := exists_unitary_mulVec_eq hd hψ1 hu1
      have hmul_act : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
          unitarySphereAct U u = unitarySphereAct (U * V) ψ := by
        intro U
        apply Subtype.ext
        ext i
        change ((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ u.1.ofLp) i =
          (((U * V : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *ᵥ ψ.1.ofLp) i
        rw [← hV]
        change ((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ
          ((V : Matrix (Fin d) (Fin d) ℂ) *ᵥ ψ.1.ofLp)) i = _
        rw [Matrix.mulVec_mulVec]
        rfl
      have hrew : (fun U : Matrix.unitaryGroup (Fin d) ℂ => g U u) =
          fun U => g (U * V) ψ := by
        funext U; simp only [g, hmul_act]
      rw [hrew, MeasureTheory.lintegral_mul_right_eq_self (fun U => g U ψ) V]
      have hpre : (fun U => g U ψ) =
          ((fun U => unitarySphereAct U ψ) ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext U
        by_cases hU : unitarySphereAct U ψ ∈ A <;> simp [g, hU]
      rw [hpre, lintegral_indicator (hact_ψ_meas hA), setLIntegral_one]
    simp_rw [hinner]
    simp [σ, measure_univ]
  have hswap := lintegral_lintegral_swap (μ := μ) (ν := σ) (f := g) hmeas_ind.aemeasurable
  rw [hway1, hway2] at hswap
  exact hswap.symm

/-- **Exact Beta(1, d - 1) law of Haar-random pure-state overlaps**:
For `d ≥ 2` and any unit vectors `φ, ψ ∈ ℂ^d`, the squared overlap `|⟨φ, U ψ⟩|²` under Haar
measure on `U(d)` has distribution `betaMeasure 1 (d - 1)`. -/
theorem map_sq_inner_unitaryHaarMeasure {d : ℕ} (hd : 2 ≤ d)
    {φ ψ : EuclideanSpace ℂ (Fin d)} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    (unitaryHaarMeasure d).map
        (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
          ‖inner ℂ φ (Matrix.toEuclideanLin (U : Matrix (Fin d) (Fin d) ℂ) ψ)‖ ^ 2) =
      betaMeasure 1 ((d : ℝ) - 1) := by
  have hd0 : 0 < d := by omega
  let ψs : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 := ⟨ψ, by simpa [Metric.mem_sphere]⟩
  have hpush := map_mulVec_unitaryHaarMeasure hd0 ψs
  -- Express `U ↦ ‖⟪φ, U ψ⟫‖²` as composition with `unitarySphereAct · ψs`.
  let f : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 → ℝ :=
    fun u => ‖inner ℂ φ u.1‖ ^ 2
  have hf_meas : Measurable f :=
    ((continuous_const.inner continuous_subtype_val).norm.pow 2).measurable
  have hact_meas : Measurable (fun U : Matrix.unitaryGroup (Fin d) ℂ => unitarySphereAct U ψs) := by
    have hcoord : ∀ i : Fin d, Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        (unitaryRealLinearIsometryEquiv U ψs.1).ofLp i) := fun i => by
      have hfun : (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
          (unitaryRealLinearIsometryEquiv U ψs.1).ofLp i) =
          fun U : Matrix.unitaryGroup (Fin d) ℂ =>
            ∑ j : Fin d, (U : Matrix (Fin d) (Fin d) ℂ) i j * ψs.1.ofLp j := by
        funext U; rfl
      rw [hfun]
      exact continuous_finsetSum _ fun j _ =>
        ((continuous_subtype_val.matrix_elem i j).mul continuous_const)
    exact (((PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).comp (continuous_pi hcoord)).subtype_mk
      _).measurable
  have hcomp : (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      ‖inner ℂ φ (Matrix.toEuclideanLin (U : Matrix (Fin d) (Fin d) ℂ) ψ)‖ ^ 2) =
      f ∘ (fun U => unitarySphereAct U ψs) := rfl
  rw [hcomp, ← Measure.map_map hf_meas hact_meas, hpush]
  -- Build a real linear isometry `Φ : ℂ^d ≃ₗᵢ[ℝ] ℝ^{Fin d × Fin 2}` aligning `b 0 = φ`.
  obtain ⟨b, hb0⟩ := exists_orthonormalBasis_first hd0 hφ
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let Φ : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d × Fin 2) :=
    { toLinearEquiv :=
        { toFun := fun v => WithLp.toLp 2 fun p : Fin d × Fin 2 =>
            if p.2 = 0 then (inner ℂ (b p.1) v).re else (inner ℂ (b p.1) v).im
          invFun := fun w => ∑ i : Fin d,
            (⟨w.ofLp (i, 0), w.ofLp (i, 1)⟩ : ℂ) • b i
          map_add' := fun x y => by
            ext ⟨i, k⟩
            fin_cases k <;> simp [inner_add_right]
          map_smul' := fun r x => by
            ext ⟨i, k⟩
            have hsmul : r • x = (r : ℂ) • x := by
              ext j; simp [PiLp.smul_apply, Complex.real_smul]
            fin_cases k
            · change (inner ℂ (b i) (r • x)).re = r * (inner ℂ (b i) x).re
              rw [hsmul, inner_smul_right]; simp
            · change (inner ℂ (b i) (r • x)).im = r * (inner ℂ (b i) x).im
              rw [hsmul, inner_smul_right]; simp
          left_inv := fun v => by
            have hsum := (b.sum_repr' v).symm
            conv_rhs => rw [hsum]
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
          right_inv := fun w => by
            ext ⟨i, k⟩
            have hinner : inner ℂ (b i)
                (∑ j : Fin d, (⟨w.ofLp (j, 0), w.ofLp (j, 1)⟩ : ℂ) • b j) =
                ⟨w.ofLp (i, 0), w.ofLp (i, 1)⟩ := by
              rw [inner_sum, Finset.sum_eq_single i]
              · rw [inner_smul_right, (orthonormal_iff_ite.mp b.orthonormal) i i]
                simp
              · intro j _ hji
                rw [inner_smul_right, (orthonormal_iff_ite.mp b.orthonormal) i j,
                  ite_eq_right (Ne.symm hji), mul_zero]
              · intro h; exact absurd (Finset.mem_univ i) h
            fin_cases k <;> simp [hinner] }
      norm_map' := fun v => by
        have hsq : ‖WithLp.toLp 2 (fun p : Fin d × Fin 2 =>
            if p.2 = 0 then (inner ℂ (b p.1) v).re else (inner ℂ (b p.1) v).im)‖ ^ 2 =
            ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, ← b.repr.norm_map v, EuclideanSpace.norm_sq_eq,
            Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.sum_univ_two]
          simp only [↓reduceIte, h10, Real.norm_eq_abs, sq_abs, b.repr_apply_apply]
          rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
        change ‖WithLp.toLp 2 (fun p : Fin d × Fin 2 =>
            if p.2 = 0 then (inner ℂ (b p.1) v).re else (inner ℂ (b p.1) v).im)‖ = ‖v‖
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun p : Fin d × Fin 2 =>
            if p.2 = 0 then (inner ℂ (b p.1) v).re else (inner ℂ (b p.1) v).im)), norm_nonneg v] }
  let s : Finset (Fin d × Fin 2) := {(⟨0, hd0⟩, 0), (⟨0, hd0⟩, 1)}
  have hs_ne : s.Nonempty := ⟨(⟨0, hd0⟩, 0), by simp [s]⟩
  have hsc_ne : sᶜ.Nonempty := ⟨(⟨1, by omega⟩, 0), by simp [s, Fin.ext_iff]⟩
  have hs_card : s.card = 2 := by
    rw [Finset.card_pair]
    simp
  have hsc_card : sᶜ.card = 2 * d - 2 := by
    rw [Finset.card_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hs_card]
    omega
  have hbeta :=
    TauCeti.Probability.map_sum_sq_uniformSphereMeasure (ι := Fin d × Fin 2) hs_ne hsc_ne
  let Φs : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d × Fin 2)) 1 :=
    Subtype.map Φ (fun x hx => by simpa using hx)
  have hΦ : (uniformSphereMeasure (EuclideanSpace ℂ (Fin d))).map Φs =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin d × Fin 2)) := Φ.map_uniformSphereMeasure
  have hf_eq : f = (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d × Fin 2)) 1 =>
      ∑ p ∈ s, (w.1.ofLp p) ^ 2) ∘ Φs := by
    funext u
    dsimp only [f, Function.comp, Φs, Subtype.map]
    rw [Finset.sum_pair (by simp)]
    change ‖inner ℂ φ u.1‖ ^ 2 =
      (if (0 : Fin 2) = 0 then (inner ℂ (b ⟨0, hd0⟩) u.1).re
        else (inner ℂ (b ⟨0, hd0⟩) u.1).im) ^ 2 +
      (if (1 : Fin 2) = 0 then (inner ℂ (b ⟨0, hd0⟩) u.1).re
        else (inner ℂ (b ⟨0, hd0⟩) u.1).im) ^ 2
    simp only [↓reduceIte, h10, hb0]
    conv_rhs => rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  have hsum_meas : Measurable (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d × Fin 2)) 1 =>
      ∑ p ∈ s, (w.1.ofLp p) ^ 2) :=
    (continuous_finsetSum s fun p _ =>
      ((PiLp.continuous_apply 2 _ p).comp continuous_subtype_val).pow 2).measurable
  have hΦ_meas : Measurable Φs :=
    ((Φ.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  rw [hf_eq, ← Measure.map_map hsum_meas hΦ_meas, hΦ, hbeta]
  congr 1
  · rw [hs_card]; norm_num
  · rw [hsc_card]
    have hd2 : (2 : ℕ) ≤ 2 * d := by omega
    rw [Nat.cast_sub hd2]
    push_cast
    ring

/-! ### Beta(1, d - 1) Moments, MGF, and Chernoff Concentration for Haar Overlaps -/

/-- Elementary inequality: `exp(-u) ≤ 1 - u + u^2 / 2` for all `u ≥ 0`. -/
private theorem exp_neg_le_one_sub_add_half_sq {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let h : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hh0 : h 0 = 0 := by simp [h]
  have hderiv : ∀ x : ℝ, HasDerivAt h (-1 + x + Real.exp (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x :=
      ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    exact ((h1.add h2).sub h3).congr_deriv (by ring)
  have hmono : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact ((continuousOn_const.sub continuousOn_id).add
        ((continuousOn_id.pow 2).div_const 2)).sub
        (Real.continuous_exp.comp continuous_neg).continuousOn
    · intro x _; exact (hderiv x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hderiv x).deriv]
      linarith [Real.add_one_le_exp (-x)]
  have hge := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  rw [hh0] at hge
  dsimp only [h] at hge
  linarith

/-- Elementary inequality: `log (1 + t) - t ≤ -min(t, t^2) / 4` for all `t ≥ 0`. -/
private theorem log_one_add_sub_le_neg_min {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) - t ≤ -(min t (t ^ 2)) / 4 := by
  by_cases ht1 : t ≤ 1
  · have hmin : min t (t ^ 2) = t ^ 2 := min_eq_right (by nlinarith)
    rw [hmin]
    let f : ℝ → ℝ := fun x => x - x ^ 2 / 4 - Real.log (1 + x)
    have hf0 : f 0 = 0 := by simp [f]
    have hderiv_f : ∀ x : ℝ, 0 < x → HasDerivAt f (1 - x / 2 - 1 / (1 + x)) x := by
      intro x hx
      have h1 : HasDerivAt (fun y : ℝ => y - y ^ 2 / 4) (1 - x / 2) x := by
        have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 4) (x / 2) x :=
          ((hasDerivAt_pow 2 x).div_const 4).congr_deriv (by ring)
        exact (hasDerivAt_id x).sub hsq
      have h2 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
        have hadd : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
        exact (hadd.log (by linarith)).congr_deriv (by ring)
      exact h1.sub h2
    have hmono : MonotoneOn f (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
      · refine (continuousOn_id.sub ((continuousOn_id.pow 2).div_const 4)).sub ?_
        exact ContinuousOn.log (continuousOn_const.add continuousOn_id)
          fun x hx => by linarith [hx.1]
      · intro x hx
        have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at hx
        exact (hderiv_f x hx'.1).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at hx
        rw [(hderiv_f x hx'.1).deriv]
        have hpos : 0 < 1 + x := by linarith [hx'.1]
        have hrew : 1 - x / 2 - 1 / (1 + x) = x * (1 - x) / (2 * (1 + x)) := by
          field_simp; ring
        rw [hrew]
        have h1x : 0 ≤ 1 - x := by linarith [hx'.2]
        exact div_nonneg (mul_nonneg hx'.1.le h1x) (by positivity)
    have hge := hmono ⟨le_rfl, zero_le_one⟩ ⟨ht, ht1⟩ ht
    rw [hf0] at hge
    dsimp only [f] at hge
    linarith
  · push Not at ht1
    have hmin : min t (t ^ 2) = t := min_eq_left (by nlinarith)
    rw [hmin]
    let g : ℝ → ℝ := fun x => 3 * x / 4 - Real.log (1 + x)
    have hg1 : 0 ≤ g 1 := by
      dsimp only [g]
      have h2 : Real.log (2 : ℝ) < 3 / 4 := by linarith [Real.log_two_lt_d9]
      norm_num
      linarith
    have hderiv_g : ∀ x : ℝ, 1 < x → HasDerivAt g (3 / 4 - 1 / (1 + x)) x := by
      intro x hx1
      have h1 : HasDerivAt (fun y : ℝ => 3 * y / 4) (3 / 4) x := by
        simpa using (((hasDerivAt_id x).const_mul 3).div_const 4)
      have h2 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
        have hadd : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
        exact (hadd.log (by linarith)).congr_deriv (by ring)
      exact h1.sub h2
    have hmono : MonotoneOn g (Set.Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
      · refine ((continuousOn_const.mul continuousOn_id).div_const 4).sub ?_
        exact ContinuousOn.log (continuousOn_const.add continuousOn_id)
          fun x hx => by linarith [Set.mem_Ici.mp hx]
      · intro x hx
        have hx1 : 1 < x := by simpa [interior_Ici] using hx
        exact (hderiv_g x hx1).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx1 : 1 < x := by simpa [interior_Ici] using hx
        rw [(hderiv_g x hx1).deriv]
        have hdiv : 1 / (1 + x) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
    have hge := hmono (Set.mem_Ici.mpr le_rfl) ht1.le ht1.le
    dsimp only [g] at hge hg1
    linarith

/-- Upper MGF of `d * X` for `X ~ betaMeasure 1 (d - 1)` (`d ≥ 2`, `0 < λ < 1`):
`E[exp(λ d X)] ≤ (1 - λ)⁻¹`. -/
private theorem mgf_upper_beta_scaled {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ∫ x, Real.exp (lam * ((d : ℝ) * x)) ∂(betaMeasure 1 ((d : ℝ) - 1)) ≤ (1 - lam)⁻¹ := by
  let β := betaMeasure 1 ((d : ℝ) - 1)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have : IsProbabilityMeasure β := ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one hd1_pos
  have hmom : ∀ k : ℕ, ∫ x, ((d : ℝ) * x) ^ k ∂β ≤ (k.factorial : ℝ) := by
    intro k
    have hfact : (k.factorial : ℝ) = ∏ i ∈ Finset.range k, (1 + (i : ℝ)) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.factorial_succ, Finset.prod_range_succ, ← ih]
        push_cast; ring
    simp_rw [mul_pow]
    rw [integral_const_mul,
      TauCeti.Probability.integral_pow_betaMeasure_eq_prod zero_lt_one hd1_pos]
    have hprod_d : (d : ℝ) ^ k = ∏ _i ∈ Finset.range k, (d : ℝ) := by simp
    rw [hprod_d, ← Finset.prod_mul_distrib, hfact]
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    have hden : (1 : ℝ) + ((d : ℝ) - 1) + (i : ℝ) = (d : ℝ) + (i : ℝ) := by ring
    rw [hden, mul_div_assoc', mul_comm (d : ℝ), mul_div_assoc]
    have hfrac : (d : ℝ) / ((d : ℝ) + (i : ℝ)) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by positivity)
    exact mul_le_of_le_one_right (by positivity) hfrac
  -- Convert via `lintegral_tsum` over the power series of `exp`.
  have hint_exp : Integrable (fun x => Real.exp (lam * ((d : ℝ) * x))) β := by
    have hbdd : ∀ᵐ x ∂β, ‖Real.exp (lam * ((d : ℝ) * x))‖ ≤ Real.exp (lam * (d : ℝ)) := by
      filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure 1 ((d : ℝ) - 1)] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by nlinarith [hx.2, mul_pos h0 hd_pos])
    exact (integrable_const (Real.exp (lam * (d : ℝ)))).mono'
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.mul continuous_id))).aestronglyMeasurable
      hbdd
  have hle_enn : ENNReal.ofReal (∫ x, Real.exp (lam * ((d : ℝ) * x)) ∂β) ≤
      ENNReal.ofReal ((1 - lam)⁻¹) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_exp
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    have hae_sum : ∀ᵐ x ∂β, ENNReal.ofReal (Real.exp (lam * ((d : ℝ) * x))) =
        ∑' k : ℕ, ENNReal.ofReal ((lam * ((d : ℝ) * x)) ^ k / (k.factorial : ℝ)) := by
      filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure 1 ((d : ℝ) - 1)] with x hx
      have hhas : HasSum (fun k : ℕ => (lam * ((d : ℝ) * x)) ^ k / (k.factorial : ℝ))
          (Real.exp (lam * ((d : ℝ) * x))) := by
        simp [Real.exp_eq_exp_ℝ, NormedSpace.expSeries_div_hasSum_exp]
      rw [← hhas.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => by
        have := hx.1; positivity) hhas.summable]
    have hmeas_k : ∀ k : ℕ, AEMeasurable
        (fun x : ℝ => ENNReal.ofReal ((lam * ((d : ℝ) * x)) ^ k / (k.factorial : ℝ))) β :=
      fun k => (ENNReal.continuous_ofReal.comp
        (((continuous_const.mul (continuous_const.mul continuous_id)).pow k).div_const
          _)).measurable.aemeasurable
    rw [lintegral_congr_ae hae_sum, lintegral_tsum hmeas_k]
    have hterm : ∀ k : ℕ,
        ∫⁻ x, ENNReal.ofReal ((lam * ((d : ℝ) * x)) ^ k / (k.factorial : ℝ)) ∂β ≤
          ENNReal.ofReal (lam ^ k) := by
      intro k
      have hint_k : Integrable (fun x => (lam * ((d : ℝ) * x)) ^ k / (k.factorial : ℝ)) β := by
        have hrew : (fun x => (lam * ((d : ℝ) * x)) ^ k / (k.factorial : ℝ)) =
            fun x => (lam ^ k * (d : ℝ) ^ k / (k.factorial : ℝ)) * x ^ k := by
          funext x; rw [mul_pow, mul_pow]; ring
        rw [hrew]
        exact (TauCeti.Probability.integrable_pow_betaMeasure zero_lt_one hd1_pos k).const_mul _
      have hae_nn : ∀ᵐ x ∂β, 0 ≤ (lam * ((d : ℝ) * x)) ^ k / (k.factorial : ℝ) := by
        filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure 1 ((d : ℝ) - 1)] with x hx
        have := hx.1; positivity
      rw [← ofReal_integral_eq_lintegral_ofReal hint_k hae_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      have hrew : (fun x => (lam * ((d : ℝ) * x)) ^ k / (k.factorial : ℝ)) =
          fun x => (lam ^ k / (k.factorial : ℝ)) * ((d : ℝ) * x) ^ k := by
        funext x; rw [mul_pow]; ring
      rw [hrew, integral_const_mul]
      have h1 := mul_le_mul_of_nonneg_left (hmom k)
        (by positivity : 0 ≤ lam ^ k / (k.factorial : ℝ))
      have hfact_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hcancel : lam ^ k / (k.factorial : ℝ) * (k.factorial : ℝ) = lam ^ k := by field_simp
      linarith
    calc ∑' k : ℕ, ∫⁻ x, ENNReal.ofReal ((lam * ((d : ℝ) * x)) ^ k / (k.factorial : ℝ)) ∂β
        ≤ ∑' k : ℕ, ENNReal.ofReal (lam ^ k) := tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' k : ℕ, lam ^ k) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
            (summable_geometric_of_lt_one h0.le h1)).symm
      _ = ENNReal.ofReal ((1 - lam)⁻¹) := by
          rw [tsum_geometric_of_lt_one h0.le h1]
  exact (ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr (by linarith))).mp hle_enn

/-- Lower MGF of `d * X` for `X ~ betaMeasure 1 (d - 1)` (`d ≥ 2`, `lam ≥ 0`):
`E[exp(-lam d X)] ≤ exp(-lam + lam^2)`. -/
private theorem mgf_lower_beta_scaled {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (h0 : 0 ≤ lam) :
    ∫ x, Real.exp (-lam * ((d : ℝ) * x)) ∂(betaMeasure 1 ((d : ℝ) - 1)) ≤
      Real.exp (-lam + lam ^ 2) := by
  let β := betaMeasure 1 ((d : ℝ) - 1)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have : IsProbabilityMeasure β := ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one hd1_pos
  have hint_exp : Integrable (fun x => Real.exp (-lam * ((d : ℝ) * x))) β := by
    have hbdd : ∀ᵐ x ∂β, ‖Real.exp (-lam * ((d : ℝ) * x))‖ ≤ 1 := by
      filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure 1 ((d : ℝ) - 1)] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hx.1, mul_nonneg h0 hd_pos.le])
    exact (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.mul continuous_id))).aestronglyMeasurable
      hbdd
  have h1 : Integrable (fun x : ℝ => x) β := by
    simpa using TauCeti.Probability.integrable_pow_betaMeasure zero_lt_one hd1_pos 1
  have h2 : Integrable (fun x : ℝ => x ^ 2) β :=
    TauCeti.Probability.integrable_pow_betaMeasure zero_lt_one hd1_pos 2
  have hsub_int : Integrable (fun x : ℝ => (1 : ℝ) - (lam * (d : ℝ)) * x) β :=
    (integrable_const 1).sub (h1.const_mul _)
  have hint_poly :
      Integrable (fun x => 1 - lam * ((d : ℝ) * x) + (lam * ((d : ℝ) * x)) ^ 2 / 2) β := by
    have hrew : (fun x : ℝ => 1 - lam * ((d : ℝ) * x) + (lam * ((d : ℝ) * x)) ^ 2 / 2) =
        fun x => (1 : ℝ) - (lam * (d : ℝ)) * x + (lam ^ 2 * (d : ℝ) ^ 2 / 2) * x ^ 2 := by
      funext x; ring
    rw [hrew]
    exact hsub_int.add (h2.const_mul _)
  have hle_ae : ∀ᵐ x ∂β,
      Real.exp (-lam * ((d : ℝ) * x)) ≤
        1 - lam * ((d : ℝ) * x) + (lam * ((d : ℝ) * x)) ^ 2 / 2 := by
    filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure 1 ((d : ℝ) - 1)] with x hx
    have hnn : 0 ≤ lam * ((d : ℝ) * x) := mul_nonneg h0 (mul_nonneg hd_pos.le hx.1)
    have h := exp_neg_le_one_sub_add_half_sq hnn
    rwa [← neg_mul] at h
  have hm1 : ∫ x, x ∂β = (d : ℝ)⁻¹ := by
    have h := TauCeti.Probability.integral_id_betaMeasure zero_lt_one hd1_pos
    have hsum : (1 : ℝ) + ((d : ℝ) - 1) = (d : ℝ) := by ring
    simpa [β, hsum] using h
  have hm2 : ∫ x, x ^ 2 ∂β = 2 / ((d : ℝ) * ((d : ℝ) + 1)) := by
    have h := TauCeti.Probability.integral_pow_betaMeasure_eq_prod zero_lt_one hd1_pos 2
    rw [Finset.prod_range_succ, Finset.prod_range_one] at h
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hd1_ne : (d : ℝ) + 1 ≠ 0 := by linarith
    convert h using 1
    field_simp
    push_cast
    ring
  have hpoly_val :
      ∫ x, (1 - lam * ((d : ℝ) * x) + (lam * ((d : ℝ) * x)) ^ 2 / 2) ∂β =
        1 - lam + lam ^ 2 * ((d : ℝ) / ((d : ℝ) + 1)) := by
    have hrew : (fun x : ℝ => 1 - lam * ((d : ℝ) * x) + (lam * ((d : ℝ) * x)) ^ 2 / 2) =
        fun x => ((1 : ℝ) - (lam * (d : ℝ)) * x) + (lam ^ 2 * (d : ℝ) ^ 2 / 2) * x ^ 2 := by
      funext x; ring
    rw [hrew, integral_add hsub_int (h2.const_mul _),
      integral_sub (integrable_const 1) (h1.const_mul _), integral_const, integral_const_mul,
      integral_const_mul, hm1, hm2]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hd1_ne : (d : ℝ) + 1 ≠ 0 := by linarith
    field_simp
  calc ∫ x, Real.exp (-lam * ((d : ℝ) * x)) ∂β
      ≤ ∫ x, (1 - lam * ((d : ℝ) * x) + (lam * ((d : ℝ) * x)) ^ 2 / 2) ∂β :=
        integral_mono_ae hint_exp hint_poly hle_ae
    _ = 1 - lam + lam ^ 2 * ((d : ℝ) / ((d : ℝ) + 1)) := hpoly_val
    _ ≤ 1 - lam + lam ^ 2 := by
        have hfrac : (d : ℝ) / ((d : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
        nlinarith [sq_nonneg lam]
    _ ≤ Real.exp (-lam + lam ^ 2) := by
        have := Real.add_one_le_exp (-lam + lam ^ 2)
        linarith

/-- **Chernoff tail bound for empirical Haar-random pure-state overlaps**:
For `d ≥ 2`, `m ≥ 1`, any unit vectors `φ, ψ ∈ ℂ^d`, and any `t ≥ 0`, under `m` i.i.d. Haar
unitaries `U_1, ..., U_m`,
`Pr[|(1 / m) ∑_j d |⟨φ, U_j ψ⟩|² - 1| ≥ t] ≤ 2 * exp(-m * min(t, t²) / 4)`. -/
theorem haar_overlap_chernoff {d m : ℕ} (hd : 2 ≤ d) (hm : 0 < m)
    {φ ψ : EuclideanSpace ℂ (Fin d)} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin m => unitaryHaarMeasure d).real
        {U : Fin m → Matrix.unitaryGroup (Fin d) ℂ |
          t ≤ |(m : ℝ)⁻¹ * ∑ j : Fin m,
            (d : ℝ) * ‖inner ℂ φ (Matrix.toEuclideanLin (U j : Matrix (Fin d) (Fin d) ℂ) ψ)‖ ^ 2 -
            1|} ≤
      2 * Real.exp (-(m : ℝ) * min t (t ^ 2) / 4) := by
  let μ := unitaryHaarMeasure d
  have := unitaryHaarMeasure_isProbabilityMeasure d
  have := unitaryGroup_pi_borelSpace d m
  let μProd : Measure (Fin m → Matrix.unitaryGroup (Fin d) ℂ) := Measure.pi fun _ : Fin m => μ
  have : IsProbabilityMeasure μProd := inferInstance
  let X : Matrix.unitaryGroup (Fin d) ℂ → ℝ :=
    fun U => ‖inner ℂ φ (Matrix.toEuclideanLin (U : Matrix (Fin d) (Fin d) ℂ) ψ)‖ ^ 2
  have hX_cont : Continuous X := by
    have hlin : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        Matrix.toEuclideanLin (U : Matrix (Fin d) (Fin d) ℂ) ψ) := by
      have hcoord : ∀ i : Fin d, Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
          (Matrix.toEuclideanLin (U : Matrix (Fin d) (Fin d) ℂ) ψ).ofLp i) := fun i => by
        have hfun : (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
            (Matrix.toEuclideanLin (U : Matrix (Fin d) (Fin d) ℂ) ψ).ofLp i) =
            fun U : Matrix.unitaryGroup (Fin d) ℂ =>
              ∑ j : Fin d, (U : Matrix (Fin d) (Fin d) ℂ) i j * ψ.ofLp j := by
          funext U; rfl
        rw [hfun]
        exact continuous_finsetSum _ fun j _ =>
          ((continuous_subtype_val.matrix_elem i j).mul continuous_const)
      exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).comp (continuous_pi hcoord)
    exact (continuous_const.inner hlin).norm.pow 2
  have hX_law : μ.map X = betaMeasure 1 ((d : ℝ) - 1) :=
    map_sq_inner_unitaryHaarMeasure hd hφ hψ
  let S : (Fin m → Matrix.unitaryGroup (Fin d) ℂ) → ℝ :=
    fun U => (m : ℝ)⁻¹ * ∑ j : Fin m, (d : ℝ) * X (U j)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsum_cont : Continuous (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ =>
      ∑ j : Fin m, (d : ℝ) * X (U j)) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (hX_cont.comp (continuous_apply j))
  -- Helper: exponential moment of `∑_j d * X (U j)` factorizes via `integral_fintype_prod_eq_prod`.
  have hmgf_prod : ∀ s : ℝ,
      ∫ U, Real.exp (s * ∑ j : Fin m, (d : ℝ) * X (U j)) ∂μProd =
        (∫ x, Real.exp (s * ((d : ℝ) * x)) ∂(betaMeasure 1 ((d : ℝ) - 1))) ^ m := by
    intro s
    have hrew : (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ =>
        Real.exp (s * ∑ j : Fin m, (d : ℝ) * X (U j))) =
        fun U => ∏ j : Fin m, Real.exp (s * ((d : ℝ) * X (U j))) := by
      funext U
      rw [Finset.mul_sum, Real.exp_sum]
    rw [hrew, MeasureTheory.integral_fintype_prod_eq_prod (fun _ : Fin m =>
      fun u => Real.exp (s * ((d : ℝ) * X u)))]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have hcomp : ∫ x, Real.exp (s * ((d : ℝ) * x)) ∂(μ.map X) =
        ∫ u, Real.exp (s * ((d : ℝ) * X u)) ∂μ :=
      integral_map hX_cont.measurable.aemeasurable
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.mul continuous_id))).aestronglyMeasurable
    rw [hX_law] at hcomp
    exact hcomp.symm
  -- Upper tail: `Pr[S - 1 ≥ t] ≤ exp(-m * min(t, t^2) / 4)`.
  have hup : μProd.real {U | t ≤ S U - 1} ≤ Real.exp (-(m : ℝ) * min t (t ^ 2) / 4) := by
    by_cases ht0 : t = 0
    · subst ht0
      simp only [sq, mul_zero, min_self, zero_div, Real.exp_zero]
      simpa [Measure.real, μProd, measure_univ] using
        measureReal_mono (μ := μProd) (Set.subset_univ _)
    have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    let lam : ℝ := t / (1 + t)
    have hlam0 : 0 < lam := div_pos ht_pos (by linarith)
    have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hint_exp :
        Integrable (fun U => Real.exp (lam * ∑ j : Fin m, (d : ℝ) * X (U j))) μProd :=
      (Real.continuous_exp.comp (continuous_const.mul hsum_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmarkov : Real.exp (lam * (m : ℝ) * (1 + t)) * μProd.real {U | t ≤ S U - 1} ≤
        ∫ U, Real.exp (lam * ∑ j : Fin m, (d : ℝ) * X (U j)) ∂μProd := by
      have hsub : {U | t ≤ S U - 1} ⊆
          {U | Real.exp (lam * (m : ℝ) * (1 + t)) ≤
            Real.exp (lam * ∑ j : Fin m, (d : ℝ) * X (U j))} := by
        intro U hU
        dsimp only [Set.mem_ofPred_eq, S] at *
        refine Real.exp_le_exp.mpr ?_
        have hsum_ge : (m : ℝ) * (1 + t) ≤ ∑ j : Fin m, (d : ℝ) * X (U j) := by
          have := mul_le_mul_of_nonneg_left
            (show 1 + t ≤ (m : ℝ)⁻¹ * ∑ j, (d : ℝ) * X (U j) by linarith) hm_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at this
        nlinarith
      calc Real.exp (lam * (m : ℝ) * (1 + t)) * μProd.real {U | t ≤ S U - 1}
          ≤ Real.exp (lam * (m : ℝ) * (1 + t)) *
              μProd.real {U | Real.exp (lam * (m : ℝ) * (1 + t)) ≤
                Real.exp (lam * ∑ j : Fin m, (d : ℝ) * X (U j))} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le
        _ ≤ ∫ U, Real.exp (lam * ∑ j : Fin m, (d : ℝ) * X (U j)) ∂μProd :=
            mul_meas_ge_le_integral_of_nonneg
              (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) hint_exp _
    have hmgf_le : ∫ U, Real.exp (lam * ∑ j : Fin m, (d : ℝ) * X (U j)) ∂μProd ≤
        ((1 - lam)⁻¹) ^ m := by
      rw [hmgf_prod lam]
      exact pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le)
        (mgf_upper_beta_scaled hd hlam0 hlam1) m
    have h1lam : (1 - lam)⁻¹ = 1 + t := by
      dsimp only [lam]
      have hne : 1 + t ≠ 0 := by linarith
      field_simp; ring
    have hbound : μProd.real {U | t ≤ S U - 1} ≤
        Real.exp (-(lam * (m : ℝ) * (1 + t))) * (1 + t) ^ m := by
      rw [h1lam] at hmgf_le
      have hle := le_trans hmarkov hmgf_le
      have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-(lam * (m : ℝ) * (1 + t)))).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    have hpow_exp : (1 + t) ^ m = Real.exp ((m : ℝ) * Real.log (1 + t)) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by linarith), Real.rpow_natCast]
    have hlam_eq : lam * (1 + t) = t := by
      dsimp only [lam]; field_simp
    calc μProd.real {U | t ≤ S U - 1}
        ≤ Real.exp (-(lam * (m : ℝ) * (1 + t))) * (1 + t) ^ m := hbound
      _ = Real.exp ((m : ℝ) * (Real.log (1 + t) - t)) := by
          rw [hpow_exp, ← Real.exp_add]
          congr 1
          have : lam * (m : ℝ) * (1 + t) = (m : ℝ) * (lam * (1 + t)) := by ring
          rw [this, hlam_eq]; ring
      _ ≤ Real.exp (-(m : ℝ) * min t (t ^ 2) / 4) := by
          refine Real.exp_le_exp.mpr ?_
          have hlog := log_one_add_sub_le_neg_min ht
          have hmul := mul_le_mul_of_nonneg_left hlog hm_pos.le
          linarith
  -- Lower tail: `Pr[1 - S ≥ t] ≤ exp(-m * min(t, t^2) / 4)`.
  have hlo : μProd.real {U | t ≤ 1 - S U} ≤ Real.exp (-(m : ℝ) * min t (t ^ 2) / 4) := by
    by_cases ht1 : 1 < t
    · have hempty : {U : Fin m → Matrix.unitaryGroup (Fin d) ℂ | t ≤ 1 - S U} = ∅ := by
        ext U
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have hS_nn : 0 ≤ S U := by
          dsimp only [S, X]
          exact mul_nonneg (inv_nonneg.mpr hm_pos.le)
            (Finset.sum_nonneg fun j _ => by positivity)
        linarith
      rw [hempty, measureReal_empty]
      exact (Real.exp_pos _).le
    push Not at ht1
    let lam : ℝ := t / 2
    have hlam0 : 0 ≤ lam := by dsimp only [lam]; linarith
    have hint_exp :
        Integrable (fun U => Real.exp ((-lam) * ∑ j : Fin m, (d : ℝ) * X (U j))) μProd :=
      (Real.continuous_exp.comp (continuous_const.mul hsum_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmarkov : Real.exp ((-lam) * (m : ℝ) * (1 - t)) * μProd.real {U | t ≤ 1 - S U} ≤
        ∫ U, Real.exp ((-lam) * ∑ j : Fin m, (d : ℝ) * X (U j)) ∂μProd := by
      have hsub : {U | t ≤ 1 - S U} ⊆
          {U | Real.exp ((-lam) * (m : ℝ) * (1 - t)) ≤
            Real.exp ((-lam) * ∑ j : Fin m, (d : ℝ) * X (U j))} := by
        intro U hU
        dsimp only [Set.mem_ofPred_eq, S] at *
        refine Real.exp_le_exp.mpr ?_
        have hsum_le : ∑ j : Fin m, (d : ℝ) * X (U j) ≤ (m : ℝ) * (1 - t) := by
          have := mul_le_mul_of_nonneg_left
            (show (m : ℝ)⁻¹ * ∑ j, (d : ℝ) * X (U j) ≤ 1 - t by linarith) hm_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at this
        nlinarith
      calc Real.exp ((-lam) * (m : ℝ) * (1 - t)) * μProd.real {U | t ≤ 1 - S U}
          ≤ Real.exp ((-lam) * (m : ℝ) * (1 - t)) *
              μProd.real {U | Real.exp ((-lam) * (m : ℝ) * (1 - t)) ≤
                Real.exp ((-lam) * ∑ j : Fin m, (d : ℝ) * X (U j))} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le
        _ ≤ ∫ U, Real.exp ((-lam) * ∑ j : Fin m, (d : ℝ) * X (U j)) ∂μProd :=
            mul_meas_ge_le_integral_of_nonneg
              (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) hint_exp _
    have hmgf_le : ∫ U, Real.exp ((-lam) * ∑ j : Fin m, (d : ℝ) * X (U j)) ∂μProd ≤
        Real.exp ((m : ℝ) * (-lam + lam ^ 2)) := by
      rw [hmgf_prod (-lam)]
      calc (∫ x, Real.exp (-lam * ((d : ℝ) * x)) ∂(betaMeasure 1 ((d : ℝ) - 1))) ^ m
          ≤ (Real.exp (-lam + lam ^ 2)) ^ m :=
            pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le)
              (mgf_lower_beta_scaled hd hlam0) m
        _ = Real.exp ((m : ℝ) * (-lam + lam ^ 2)) := (Real.exp_nat_mul _ m).symm
    have hle := le_trans hmarkov hmgf_le
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (lam * (m : ℝ) * (1 - t))).le
    have hcancel : Real.exp (lam * (m : ℝ) * (1 - t)) *
        Real.exp ((-lam) * (m : ℝ) * (1 - t)) = 1 := by
      rw [← Real.exp_add]
      have : lam * (m : ℝ) * (1 - t) + (-lam) * (m : ℝ) * (1 - t) = 0 := by ring
      rw [this, Real.exp_zero]
    rw [← mul_assoc, hcancel, one_mul, ← Real.exp_add] at hmul
    have hmin : min t (t ^ 2) = t ^ 2 := min_eq_right (by nlinarith)
    have hexp_eq : lam * (m : ℝ) * (1 - t) + (m : ℝ) * (-lam + lam ^ 2) =
        -(m : ℝ) * min t (t ^ 2) / 4 := by
      rw [hmin]; dsimp only [lam]; ring
    rwa [hexp_eq] at hmul
  -- Combine upper and lower tails.
  have hsub : {U : Fin m → Matrix.unitaryGroup (Fin d) ℂ | t ≤ |S U - 1|} ⊆
      {U | t ≤ S U - 1} ∪ {U | t ≤ 1 - S U} := by
    intro U hU
    dsimp only [Set.mem_ofPred_eq, Set.mem_union] at *
    rcases le_total 0 (S U - 1) with h | h
    · left; rwa [abs_of_nonneg h] at hU
    · right
      rw [abs_of_nonpos h] at hU
      have hneg : -(S U - 1) = 1 - S U := by ring
      rwa [hneg] at hU
  calc μProd.real {U | t ≤ |S U - 1|}
      ≤ μProd.real ({U | t ≤ S U - 1} ∪ {U | t ≤ 1 - S U}) := measureReal_mono hsub
    _ ≤ μProd.real {U | t ≤ S U - 1} + μProd.real {U | t ≤ 1 - S U} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(m : ℝ) * min t (t ^ 2) / 4) := by linarith

end Papers.arxiv_2301_02988

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilham Ait Brik, Mohamed Boucetta, "On the
   Existence and Properties of Left Invariant $k$-Symplectic Structures on Lie Groups with
   Bi-Invariant Pseudo-Riemannian Metric", arXiv:2302.09660 (v1),
   https://arxiv.org/abs/2302.09660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09660.DoubleExtensionAndSln
public import Papers.arxiv_2302_09660.LieGroupGeometry
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Lie.Prod

/-!
# Smooth Lie-Group Structure on the Oscillator Group $\mathrm{Osc}_\lambda$ and Corollary 2.3

This module equips Streater's `(2n + 2)`-dimensional $\lambda$-oscillator group `OscGroup n lam`
(`main.tex:515-517`) with its smooth manifold and Lie-group structure modelled on
`OscModel n = ℝ × ℝ × (Fin n → ℂ)`, computes its Lie algebra `GroupLieAlgebra` as
`OscLieAlgebra n lam`, and lifts the non-existence result of Corollary 2.3 (`main.tex:533-535`)
to left-invariant $k$-symplectic structures on `OscGroup n lam` and products
`OscGroup n lam × K` (including `OscGroup n lam × EuclideanMultGroup p` for $\mathrm{Osc}_\lambda
\times \mathbb{R}^p$).

## Main declarations

* `Papers.arxiv_2302_09660.OscModel`: model space `ℝ × ℝ × (Fin n → ℂ)` for `OscGroup n lam`.
* `Papers.arxiv_2302_09660.instLieGroupOscGroup`: smooth `LieGroup 𝓘(ℝ, OscModel n) ∞` instance
  on `OscGroup n lam`.
* `Papers.arxiv_2302_09660.oscGroupLieAlgebraEquiv`: Lie-algebra isomorphism
  `GroupLieAlgebra 𝓘(ℝ, OscModel n) (OscGroup n lam) ≃ₗ⁅ℝ⁆ OscLieAlgebra n lam`.
* `Papers.arxiv_2302_09660.isEmpty_leftInvariantKSymplecticStructure_oscGroup`: non-existence of
  left-invariant $k$-symplectic structures on `OscGroup n lam`.
* `Papers.arxiv_2302_09660.isEmpty_leftInvariantKSymplecticStructure_oscGroup_prod`: non-existence
  on `OscGroup n lam × K` for any finite-dimensional Lie group `K` with abelian Lie algebra.
* `Papers.arxiv_2302_09660.EuclideanMultGroup`,
  `Papers.arxiv_2302_09660.isEmpty_leftInvariantKSymplecticStructure_oscGroup_prod_euclidean`:
  concrete non-existence on `OscGroup n lam × EuclideanMultGroup p` ($\mathrm{Osc}_\lambda \times
  \mathbb{R}^p$).

## Source correspondence

* Section 2 oscillator group $\mathrm{Osc}_\lambda$, Lie algebra $\mathrm{osc}(\lambda)$, and
  Corollary 2.3 (`main.tex:515-535`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_09660

open Bundle Function LieAlgebra Manifold Module Set VectorField
open scoped ContDiff Manifold Topology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### Smooth manifold and Lie-group structure on `OscGroup n lam` -/

/-- Underlying Euclidean model space `ℝ × ℝ × (Fin n → ℂ)` for `OscGroup n lam`. -/
abbrev OscModel (n : ℕ) : Type := ℝ × ℝ × (Fin n → ℂ)

namespace OscGroup

variable {n : ℕ} {lam : Fin n → ℝ}

/-- Bijection between `OscGroup n lam` and its Euclidean model space `OscModel n`. -/
def modelEquiv (n : ℕ) (lam : Fin n → ℝ) : OscGroup n lam ≃ OscModel n where
  toFun g := (g.t, g.s, g.z)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma modelEquiv_apply (g : OscGroup n lam) :
    modelEquiv n lam g = (g.t, g.s, g.z) := by rfl

@[simp]
lemma modelEquiv_symm_apply (p : OscModel n) :
    (modelEquiv n lam).symm p = ⟨p.1, p.2.1, p.2.2⟩ := by rfl

lemma modelEquiv_one : modelEquiv n lam (1 : OscGroup n lam) = 0 := by rfl

lemma modelEquiv_symm_zero : (modelEquiv n lam).symm (0 : OscModel n) = 1 := by rfl

instance : TopologicalSpace (OscGroup n lam) :=
  TopologicalSpace.induced (modelEquiv n lam) inferInstance

/-- Global homeomorphism `OscGroup n lam ≃ₜ OscModel n`. -/
def homeomorph (n : ℕ) (lam : Fin n → ℝ) : OscGroup n lam ≃ₜ OscModel n where
  toEquiv := modelEquiv n lam
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp]
lemma coe_homeomorph : ⇑(homeomorph n lam) = modelEquiv n lam := by rfl

@[simp]
lemma coe_homeomorph_symm : ⇑(homeomorph n lam).symm = (modelEquiv n lam).symm := by rfl

instance : ChartedSpace (OscModel n) (OscGroup n lam) where
  atlas := {(homeomorph n lam).toOpenPartialHomeomorph}
  chartAt _ := (homeomorph n lam).toOpenPartialHomeomorph
  mem_chart_source _ := Set.mem_univ _
  chart_mem_atlas _ := Set.mem_singleton _

@[simp]
lemma chartAt_eq (g : OscGroup n lam) :
    chartAt (OscModel n) g = (homeomorph n lam).toOpenPartialHomeomorph := by rfl

lemma extChartAt_apply (x g : OscGroup n lam) :
    extChartAt 𝓘(ℝ, OscModel n) x g = modelEquiv n lam g := by rfl

lemma extChartAt_symm_apply (x : OscGroup n lam) (p : OscModel n) :
    (extChartAt 𝓘(ℝ, OscModel n) x).symm p = (modelEquiv n lam).symm p := by rfl

instance : IsManifold 𝓘(ℝ, OscModel n) ∞ (OscGroup n lam) := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, OscModel n) ∞ (OscGroup n lam) fun e e' he he' ↦ ?_
  rw [show atlas (OscModel n) (OscGroup n lam) =
      {(homeomorph n lam).toOpenPartialHomeomorph} from rfl, Set.mem_singleton_iff] at he he'
  subst he; subst he'
  refine contDiffOn_id.congr fun p _ ↦ ?_
  simp

private def oscModelMul (lam : Fin n → ℝ) (p q : OscModel n) : OscModel n :=
  modelEquiv n lam ((modelEquiv n lam).symm p * (modelEquiv n lam).symm q)

private def oscModelInv (lam : Fin n → ℝ) (p : OscModel n) : OscModel n :=
  modelEquiv n lam ((modelEquiv n lam).symm p)⁻¹

private lemma oscModelMul_apply (lam : Fin n → ℝ) (p q : OscModel n) :
    oscModelMul lam p q =
      (p.1 + q.1,
        p.2.1 + q.2.1 + (1 / 2 : ℝ) * ∑ j : Fin n,
          (starRingEnd ℂ (p.2.2 j) * Complex.exp (Complex.I * ↑(p.1 * lam j)) * q.2.2 j).im,
        fun j ↦ p.2.2 j + Complex.exp (Complex.I * ↑(p.1 * lam j)) * q.2.2 j) := (rfl)

private lemma oscModelInv_apply (lam : Fin n → ℝ) (p : OscModel n) :
    oscModelInv lam p =
      (-p.1, -p.2.1, fun j ↦ -Complex.exp (-Complex.I * ↑(p.1 * lam j)) * p.2.2 j) := (rfl)

private lemma contDiff_exp_I_mul (c : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ Complex.exp (Complex.I * ↑(t * c))) := by
  have hlin : ContDiff ℝ ∞ (fun t : ℝ ↦ Complex.I * Complex.ofRealCLM (c * t)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))
  have heq : (fun t : ℝ ↦ Complex.exp (Complex.I * ↑(t * c))) =
      fun t : ℝ ↦ Complex.exp (Complex.I * Complex.ofRealCLM (c * t)) := by
    funext t
    simp [mul_comm t c]
  rw [heq]
  exact hlin.cexp

private lemma contDiff_oscModelMul (lam : Fin n → ℝ) :
    ContDiff ℝ ∞ (fun x : OscModel n × OscModel n ↦ oscModelMul lam x.1 x.2) := by
  have h1 : ContDiff ℝ ∞ (fun x : OscModel n × OscModel n ↦ x.1.1 + x.2.1) :=
    (contDiff_fst.comp contDiff_fst).add (contDiff_fst.comp contDiff_snd)
  have hcoord : ∀ j : Fin n,
      ContDiff ℝ ∞ (fun x : OscModel n × OscModel n ↦
        (starRingEnd ℂ (x.1.2.2 j) * Complex.exp (Complex.I * ↑(x.1.1 * lam j)) *
          x.2.2.2 j).im) := by
    intro j
    have hz1 : ContDiff ℝ ∞ (fun x : OscModel n × OscModel n ↦
        Complex.conjCLE (x.1.2.2 j)) :=
      Complex.conjCLE.contDiff.comp
        ((contDiff_apply ℝ _ j).comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))
    have hexp : ContDiff ℝ ∞ (fun x : OscModel n × OscModel n ↦
        Complex.exp (Complex.I * ↑(x.1.1 * lam j))) :=
      (contDiff_exp_I_mul (lam j)).comp (contDiff_fst.comp contDiff_fst)
    have hz2 : ContDiff ℝ ∞ (fun x : OscModel n × OscModel n ↦ x.2.2.2 j) :=
      (contDiff_apply ℝ _ j).comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    have hmul : ContDiff ℝ ∞ (fun x : OscModel n × OscModel n ↦
        starRingEnd ℂ (x.1.2.2 j) * Complex.exp (Complex.I * ↑(x.1.1 * lam j)) * x.2.2.2 j) :=
      (hz1.mul hexp).mul hz2
    exact Complex.imCLM.contDiff.comp hmul
  have h2 : ContDiff ℝ ∞ (fun x : OscModel n × OscModel n ↦
      x.1.2.1 + x.2.2.1 + (1 / 2 : ℝ) * ∑ j : Fin n,
        (starRingEnd ℂ (x.1.2.2 j) * Complex.exp (Complex.I * ↑(x.1.1 * lam j)) *
          x.2.2.2 j).im) := by
    refine ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).add
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).add ?_
    exact contDiff_const.mul (ContDiff.sum fun j _ ↦ hcoord j)
  have h3 : ContDiff ℝ ∞ (fun x : OscModel n × OscModel n ↦ fun j : Fin n ↦
      x.1.2.2 j + Complex.exp (Complex.I * ↑(x.1.1 * lam j)) * x.2.2.2 j) := by
    rw [contDiff_pi]
    intro j
    have hz1 : ContDiff ℝ ∞ (fun x : OscModel n × OscModel n ↦ x.1.2.2 j) :=
      (contDiff_apply ℝ _ j).comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
    have hexp : ContDiff ℝ ∞ (fun x : OscModel n × OscModel n ↦
        Complex.exp (Complex.I * ↑(x.1.1 * lam j))) :=
      (contDiff_exp_I_mul (lam j)).comp (contDiff_fst.comp contDiff_fst)
    have hz2 : ContDiff ℝ ∞ (fun x : OscModel n × OscModel n ↦ x.2.2.2 j) :=
      (contDiff_apply ℝ _ j).comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    exact hz1.add (hexp.mul hz2)
  exact h1.prodMk (h2.prodMk h3)

private lemma contDiff_oscModelInv (lam : Fin n → ℝ) :
    ContDiff ℝ ∞ (oscModelInv lam) := by
  have h1 : ContDiff ℝ ∞ (fun p : OscModel n ↦ -p.1) := contDiff_fst.neg
  have h2 : ContDiff ℝ ∞ (fun p : OscModel n ↦ -p.2.1) :=
    (contDiff_fst.comp contDiff_snd).neg
  have h3 : ContDiff ℝ ∞ (fun p : OscModel n ↦ fun j : Fin n ↦
      -Complex.exp (-Complex.I * ↑(p.1 * lam j)) * p.2.2 j) := by
    rw [contDiff_pi]
    intro j
    have hexp : ContDiff ℝ ∞ (fun p : OscModel n ↦
        -Complex.exp (-Complex.I * ↑(p.1 * lam j))) := by
      have hlin : ContDiff ℝ ∞ (fun p : OscModel n ↦
          -Complex.I * Complex.ofRealCLM (lam j * p.1)) :=
        contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst))
      have heq : (fun p : OscModel n ↦ -Complex.exp (-Complex.I * ↑(p.1 * lam j))) =
          fun p : OscModel n ↦ -Complex.exp (-Complex.I * Complex.ofRealCLM (lam j * p.1)) := by
        funext p
        simp [mul_comm p.1 (lam j)]
      rw [heq]
      exact hlin.cexp.neg
    have hz : ContDiff ℝ ∞ (fun p : OscModel n ↦ p.2.2 j) :=
      (contDiff_apply ℝ _ j).comp (contDiff_snd.comp contDiff_snd)
    exact hexp.mul hz
  exact h1.prodMk (h2.prodMk h3)

instance : ContMDiffMul 𝓘(ℝ, OscModel n) ∞ (OscGroup n lam) where
  contMDiff_mul := by
    intro g₀
    have hc : ContMDiffAt (𝓘(ℝ, OscModel n).prod 𝓘(ℝ, OscModel n)) 𝓘(ℝ, OscModel n) ∞
        (fun p : OscGroup n lam × OscGroup n lam ↦ p.1 * p.2) g₀ := by
      rw [contMDiffAt_iff]
      refine ⟨?_, ?_⟩
      · change ContinuousAt (fun p : OscGroup n lam × OscGroup n lam ↦
            (homeomorph n lam).symm (oscModelMul lam (homeomorph n lam p.1)
              (homeomorph n lam p.2))) g₀
        exact (homeomorph n lam).symm.continuous.continuousAt.comp
          ((contDiff_oscModelMul lam).continuous.continuousAt.comp
            (((homeomorph n lam).continuous.comp continuous_fst).prodMk
              ((homeomorph n lam).continuous.comp continuous_snd)).continuousAt)
      · refine ((contDiff_oscModelMul lam).contDiffAt.contDiffWithinAt).congr ?_ ?_
        · intro x _
          rfl
        · rfl
    exact hc

instance instLieGroupOscGroup : LieGroup 𝓘(ℝ, OscModel n) ∞ (OscGroup n lam) where
  contMDiff_inv := by
    intro g₀
    rw [contMDiffAt_iff]
    refine ⟨?_, ?_⟩
    · change ContinuousAt (fun g : OscGroup n lam ↦
          (homeomorph n lam).symm (oscModelInv lam (homeomorph n lam g))) g₀
      exact (homeomorph n lam).symm.continuous.continuousAt.comp
        ((contDiff_oscModelInv lam).continuous.continuousAt.comp
          (homeomorph n lam).continuous.continuousAt)
    · refine ((contDiff_oscModelInv lam).contDiffAt.contDiffWithinAt).congr ?_ ?_
      · intro x _
        rfl
      · rfl

end OscGroup

/-! ### Lie-algebra identification
`GroupLieAlgebra 𝓘(ℝ, OscModel n) (OscGroup n lam) ≃ₗ⁅ℝ⁆ OscLieAlgebra n lam` -/

section OscLieIdent

variable {n : ℕ} (lam : Fin n → ℝ)

private def oscLeftMulCLM (p : OscModel n) : OscModel n →L[ℝ] OscModel n :=
  LinearMap.toContinuousLinearMap
    { toFun v :=
        (v.1,
          v.2.1 + (1 / 2 : ℝ) * ∑ j : Fin n,
            (starRingEnd ℂ (p.2.2 j) * Complex.exp (Complex.I * ↑(p.1 * lam j)) * v.2.2 j).im,
          fun j ↦ Complex.exp (Complex.I * ↑(p.1 * lam j)) * v.2.2 j)
      map_add' u v := by
        refine Prod.ext rfl (Prod.ext ?_ (funext fun j ↦ by simp [mul_add]))
        simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, mul_add, Complex.add_im,
          Finset.sum_add_distrib]
        ring
      map_smul' c v := by
        refine Prod.ext rfl (Prod.ext ?_ (funext fun j ↦ ?_))
        · change c * v.2.1 + (1 / 2 : ℝ) * ∑ j : Fin n,
              (starRingEnd ℂ (p.2.2 j) * Complex.exp (Complex.I * ↑(p.1 * lam j)) *
                ((c : ℂ) * v.2.2 j)).im =
            c * (v.2.1 + (1 / 2 : ℝ) * ∑ j : Fin n,
              (starRingEnd ℂ (p.2.2 j) * Complex.exp (Complex.I * ↑(p.1 * lam j)) * v.2.2 j).im)
          have hs : ∑ j : Fin n, (starRingEnd ℂ (p.2.2 j) *
                Complex.exp (Complex.I * ↑(p.1 * lam j)) * (↑c * v.2.2 j)).im =
              c * ∑ j : Fin n, (starRingEnd ℂ (p.2.2 j) *
                Complex.exp (Complex.I * ↑(p.1 * lam j)) * v.2.2 j).im := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hmul : starRingEnd ℂ (p.2.2 j) * Complex.exp (Complex.I * ↑(p.1 * lam j)) *
                  (↑c * v.2.2 j) =
                (c : ℂ) * (starRingEnd ℂ (p.2.2 j) * Complex.exp (Complex.I * ↑(p.1 * lam j)) *
                  v.2.2 j) := by ring
            rw [hmul, Complex.im_ofReal_mul]
          rw [hs]
          ring
        · change Complex.exp (Complex.I * ↑(p.1 * lam j)) * ((c : ℂ) * v.2.2 j) =
            (c : ℂ) * (Complex.exp (Complex.I * ↑(p.1 * lam j)) * v.2.2 j)
          ring }

private lemma hasFDerivAt_oscModelMul (p : OscModel n) :
    HasFDerivAt (OscGroup.oscModelMul lam p) (oscLeftMulCLM lam p) 0 := by
  have hdiff : ∀ q : OscModel n,
      OscGroup.oscModelMul lam p q = p + oscLeftMulCLM lam p q := by
    intro q
    refine Prod.ext rfl (Prod.ext ?_ (funext fun j ↦ rfl))
    change p.2.1 + q.2.1 + (1 / 2 : ℝ) * ∑ j : Fin n,
        (starRingEnd ℂ (p.2.2 j) * Complex.exp (Complex.I * ↑(p.1 * lam j)) * q.2.2 j).im =
      p.2.1 + (q.2.1 + (1 / 2 : ℝ) * ∑ j : Fin n,
        (starRingEnd ℂ (p.2.2 j) * Complex.exp (Complex.I * ↑(p.1 * lam j)) * q.2.2 j).im)
    ring
  have hfn : OscGroup.oscModelMul lam p = (fun _ : OscModel n ↦ p) + ⇑(oscLeftMulCLM lam p) :=
    funext hdiff
  rw [hfn]
  simpa using (hasFDerivAt_const p (0 : OscModel n)).add (oscLeftMulCLM lam p).hasFDerivAt

private lemma oscGroup_mulInvariantVectorField_eq (v : GroupLieAlgebra 𝓘(ℝ, OscModel n)
    (OscGroup n lam)) (g : OscGroup n lam) :
    mulInvariantVectorField v g = oscLeftMulCLM lam (OscGroup.modelEquiv n lam g) v := by
  have _ : IsManifold 𝓘(ℝ, OscModel n) 1 (OscGroup n lam) :=
    IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hd : MDifferentiableAt 𝓘(ℝ, OscModel n) 𝓘(ℝ, OscModel n) (g * ·) 1 :=
    (contMDiff_mul_left (I := 𝓘(ℝ, OscModel n)) (n := ∞)).mdifferentiableAt (by simp)
  have hfun : (writtenInExtChartAt 𝓘(ℝ, OscModel n) 𝓘(ℝ, OscModel n) (1 : OscGroup n lam)
      (g * ·)) = OscGroup.oscModelMul lam (OscGroup.modelEquiv n lam g) := by
    funext q
    rfl
  have hm := DFunLike.congr_fun hd.mfderiv v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    show (Set.range (𝓘(ℝ, OscModel n) : OscModel n → OscModel n)) = Set.univ from Set.range_id,
    fderivWithin_univ, OscGroup.extChartAt_apply, OscGroup.modelEquiv_one, hfun,
    (hasFDerivAt_oscModelMul lam (OscGroup.modelEquiv n lam g)).fderiv] at hm
  exact hm

private def oscVecFieldDeriv (v : OscModel n) : OscModel n →L[ℝ] OscModel n :=
  LinearMap.toContinuousLinearMap
    { toFun w :=
        (0,
          (1 / 2 : ℝ) * ∑ j : Fin n, (starRingEnd ℂ (w.2.2 j) * v.2.2 j).im,
          fun j ↦ Complex.I * ↑(w.1 * lam j) * v.2.2 j)
      map_add' w₁ w₂ := by
        refine Prod.ext (by simp) (Prod.ext ?_ (funext fun j ↦ ?_))
        · change (1 / 2 : ℝ) * ∑ j : Fin n,
              (starRingEnd ℂ (w₁.2.2 j + w₂.2.2 j) * v.2.2 j).im =
            (1 / 2 : ℝ) * ∑ j : Fin n, (starRingEnd ℂ (w₁.2.2 j) * v.2.2 j).im +
            (1 / 2 : ℝ) * ∑ j : Fin n, (starRingEnd ℂ (w₂.2.2 j) * v.2.2 j).im
          simp only [map_add, add_mul, Complex.add_im, Finset.sum_add_distrib]
          ring
        · change Complex.I * ↑((w₁.1 + w₂.1) * lam j) * v.2.2 j =
            Complex.I * ↑(w₁.1 * lam j) * v.2.2 j + Complex.I * ↑(w₂.1 * lam j) * v.2.2 j
          push_cast
          ring
      map_smul' c w := by
        refine Prod.ext (by simp) (Prod.ext ?_ (funext fun j ↦ ?_))
        · change (1 / 2 : ℝ) * ∑ j : Fin n,
              (starRingEnd ℂ ((c : ℂ) * w.2.2 j) * v.2.2 j).im =
            c * ((1 / 2 : ℝ) * ∑ j : Fin n, (starRingEnd ℂ (w.2.2 j) * v.2.2 j).im)
          have hs : ∑ j : Fin n, (starRingEnd ℂ (↑c * w.2.2 j) * v.2.2 j).im =
              c * ∑ j : Fin n, (starRingEnd ℂ (w.2.2 j) * v.2.2 j).im := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hconj : starRingEnd ℂ ((c : ℂ) * w.2.2 j) * v.2.2 j =
                (c : ℂ) * (starRingEnd ℂ (w.2.2 j) * v.2.2 j) := by
              rw [map_mul, Complex.conj_ofReal]
              ring
            rw [hconj, Complex.im_ofReal_mul]
          rw [hs]
          ring
        · change Complex.I * ↑((c * w.1) * lam j) * v.2.2 j =
            (c : ℂ) * (Complex.I * ↑(w.1 * lam j) * v.2.2 j)
          push_cast
          ring }

private lemma hasFDerivAt_oscVecField (v : OscModel n) :
    HasFDerivAt (fun p : OscModel n ↦ oscLeftMulCLM lam p v)
      (oscVecFieldDeriv lam v) 0 := by
  let L_arg (j : Fin n) : OscModel n →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun w := Complex.I * ↑(w.1 * lam j)
        map_add' w₁ w₂ := by simp; ring
        map_smul' c w := by
          change Complex.I * ↑((c * w.1) * lam j) = (c : ℂ) * (Complex.I * ↑(w.1 * lam j))
          push_cast; ring }
  let fz (j : Fin n) : OscModel n →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun w := starRingEnd ℂ (w.2.2 j)
        map_add' w₁ w₂ := by simp
        map_smul' c w := by simp [Complex.real_smul] }
  have hexp : ∀ j : Fin n,
      HasFDerivAt (fun p : OscModel n ↦ Complex.exp (Complex.I * ↑(p.1 * lam j)) * v.2.2 j)
        (v.2.2 j • L_arg j) 0 := by
    intro j
    have he := ((L_arg j).hasFDerivAt (x := (0 : OscModel n))).cexp
    have h0 : L_arg j 0 = 0 := by simp [L_arg]
    rw [h0, Complex.exp_zero, one_smul] at he
    exact he.mul_const (v.2.2 j)
  have h1 : HasFDerivAt (fun _ : OscModel n ↦ v.1) (0 : OscModel n →L[ℝ] ℝ) 0 :=
    hasFDerivAt_const _ _
  have h3 : HasFDerivAt
      (fun p : OscModel n ↦ fun j : Fin n ↦ Complex.exp (Complex.I * ↑(p.1 * lam j)) * v.2.2 j)
      (ContinuousLinearMap.pi fun j ↦ v.2.2 j • L_arg j) 0 :=
    hasFDerivAt_pi.mpr hexp
  have hterm : ∀ j : Fin n,
      HasFDerivAt (fun p : OscModel n ↦
          (starRingEnd ℂ (p.2.2 j) * Complex.exp (Complex.I * ↑(p.1 * lam j)) * v.2.2 j).im)
        (Complex.imCLM.comp (v.2.2 j • fz j)) 0 := by
    intro j
    have hfz : HasFDerivAt (fun p : OscModel n ↦ starRingEnd ℂ (p.2.2 j)) (fz j) 0 :=
      (fz j).hasFDerivAt
    have hmul := hfz.mul (hexp j)
    have hmul' : HasFDerivAt
        (fun p : OscModel n ↦ starRingEnd ℂ (p.2.2 j) *
          (Complex.exp (Complex.I * ↑(p.1 * lam j)) * v.2.2 j))
        (v.2.2 j • fz j) 0 := by
      refine hmul.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp
    have hcomp : HasFDerivAt (fun p : OscModel n ↦
          (starRingEnd ℂ (p.2.2 j) * Complex.exp (Complex.I * ↑(p.1 * lam j)) * v.2.2 j).im)
        (Complex.imCLM.comp (v.2.2 j • fz j)) 0 := by
      convert Complex.imCLM.hasFDerivAt.comp (0 : OscModel n) hmul' using 1
      funext p
      simp [mul_assoc]
    exact hcomp
  have hsum : HasFDerivAt
      (fun p : OscModel n ↦ ∑ j : Fin n,
        (starRingEnd ℂ (p.2.2 j) * Complex.exp (Complex.I * ↑(p.1 * lam j)) * v.2.2 j).im)
      (∑ j : Fin n, Complex.imCLM.comp (v.2.2 j • fz j)) 0 :=
    HasFDerivAt.fun_sum fun j _ ↦ hterm j
  have h2 : HasFDerivAt
      (fun p : OscModel n ↦ v.2.1 + (1 / 2 : ℝ) * ∑ j : Fin n,
        (starRingEnd ℂ (p.2.2 j) * Complex.exp (Complex.I * ↑(p.1 * lam j)) * v.2.2 j).im)
      ((0 : OscModel n →L[ℝ] ℝ) +
        (1 / 2 : ℝ) • ∑ j : Fin n, Complex.imCLM.comp (v.2.2 j • fz j)) 0 :=
    (hasFDerivAt_const v.2.1 0).add (hsum.const_smul (1 / 2 : ℝ))
  have hprod := h1.prodMk (h2.prodMk h3)
  refine hprod.congr_fderiv (ContinuousLinearMap.ext fun w ↦
    Prod.ext rfl (Prod.ext ?_ (funext fun j ↦ ?_)))
  · simp only [ContinuousLinearMap.prod_apply, zero_apply, zero_add,
      smul_apply, smul_eq_mul, FunLike.coe_sum,
      Finset.sum_apply, ContinuousLinearMap.comp_apply, Complex.imCLM_apply]
    change (1 / 2 : ℝ) * ∑ j : Fin n, (v.2.2 j * starRingEnd ℂ (w.2.2 j)).im =
      (1 / 2 : ℝ) * ∑ j : Fin n, (starRingEnd ℂ (w.2.2 j) * v.2.2 j).im
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm]
  · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
      smul_apply, smul_eq_mul]
    change v.2.2 j * (Complex.I * ↑(w.1 * lam j)) = Complex.I * ↑(w.1 * lam j) * v.2.2 j
    ring

/-- Linear equivalence between `GroupLieAlgebra 𝓘(ℝ, OscModel n) (OscGroup n lam)` and
`OscLieAlgebra n lam`. -/
def oscGroupLinearEquiv :
    GroupLieAlgebra 𝓘(ℝ, OscModel n) (OscGroup n lam) ≃ₗ[ℝ] OscLieAlgebra n lam where
  toFun v :=
    { coordNegOne := v.1
      coordZero := v.2.1
      coordE := fun j ↦ (v.2.2 j).re
      coordCheck := fun j ↦ (v.2.2 j).im }
  map_add' _ _ := rfl
  map_smul' c v := OscLieAlgebra.ext rfl rfl
    (funext fun j ↦ by change (c • v.2.2 j).re = c * (v.2.2 j).re; simp)
    (funext fun j ↦ by change (c • v.2.2 j).im = c * (v.2.2 j).im; simp)
  invFun x := (x.coordNegOne, x.coordZero, fun j ↦ ⟨x.coordE j, x.coordCheck j⟩)
  left_inv v := Prod.ext rfl (Prod.ext rfl (funext fun _ ↦ Complex.ext rfl rfl))
  right_inv _ := rfl

private def tangentSpaceCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace E M₁]
    [TopologicalSpace M₂] [ChartedSpace E M₂] (a : M₁) (b : M₂) :
    TangentSpace 𝓘(ℝ, E) a ≃L[ℝ] TangentSpace 𝓘(ℝ, E) b where
  toFun u := u
  invFun u := u
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

private lemma clm_inverse_apply_tangentSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace E M₁]
    [TopologicalSpace M₂] [ChartedSpace E M₂] (a : M₁) (b : M₂)
    (f : TangentSpace 𝓘(ℝ, E) a →L[ℝ] TangentSpace 𝓘(ℝ, E) b)
    (hf : ∀ u : TangentSpace 𝓘(ℝ, E) a, f u = tangentSpaceCLE a b u)
    (y : TangentSpace 𝓘(ℝ, E) b) :
    f.inverse y = (tangentSpaceCLE a b).symm y := by
  have hfe : f = (tangentSpaceCLE a b).toContinuousLinearMap := ContinuousLinearMap.ext hf
  rw [hfe]
  simp

private lemma mfderiv_extChartAt_symm_oscGroup (p : OscModel n)
    (u : TangentSpace 𝓘(ℝ, OscModel n) p) :
    mfderiv 𝓘(ℝ, OscModel n) 𝓘(ℝ, OscModel n)
      (extChartAt 𝓘(ℝ, OscModel n) (1 : OscGroup n lam)).symm p u = u := by
  have hfun : (writtenInExtChartAt 𝓘(ℝ, OscModel n) 𝓘(ℝ, OscModel n) p
      (extChartAt 𝓘(ℝ, OscModel n) (1 : OscGroup n lam)).symm) = id := by
    funext q
    rfl
  have hd : MDifferentiableAt 𝓘(ℝ, OscModel n) 𝓘(ℝ, OscModel n)
      (extChartAt 𝓘(ℝ, OscModel n) (1 : OscGroup n lam)).symm p := by
    rw [← mdifferentiableWithinAt_univ, mdifferentiableWithinAt_iff, continuousWithinAt_univ]
    refine ⟨(OscGroup.homeomorph n lam).symm.continuous.continuousAt, ?_⟩
    change DifferentiableWithinAt ℝ (writtenInExtChartAt 𝓘(ℝ, OscModel n) 𝓘(ℝ, OscModel n) p
      (extChartAt 𝓘(ℝ, OscModel n) (1 : OscGroup n lam)).symm) _ _
    rw [hfun]
    exact differentiableWithinAt_id
  have hm := DFunLike.congr_fun hd.mfderiv u
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    show (Set.range (𝓘(ℝ, OscModel n) : OscModel n → OscModel n)) = Set.univ from Set.range_id,
    fderivWithin_univ, hfun, fderiv_id] at hm
  exact hm

private lemma mpullbackWithin_mulInvariantVectorField_oscGroup
    (v : GroupLieAlgebra 𝓘(ℝ, OscModel n) (OscGroup n lam)) (p : OscModel n) :
    mpullbackWithin 𝓘(ℝ, OscModel n) 𝓘(ℝ, OscModel n)
      (extChartAt 𝓘(ℝ, OscModel n) (1 : OscGroup n lam)).symm
      (mulInvariantVectorField v) (Set.range 𝓘(ℝ, OscModel n)) p =
      oscLeftMulCLM lam p v := by
  rw [mpullbackWithin_apply]
  have hr : Set.range (𝓘(ℝ, OscModel n) : OscModel n → OscModel n) = Set.univ := Set.range_id
  rw [hr, mfderivWithin_univ]
  rw [clm_inverse_apply_tangentSpace p ((extChartAt 𝓘(ℝ, OscModel n) (1 : OscGroup n lam)).symm p)
    _ (fun u ↦ mfderiv_extChartAt_symm_oscGroup lam p u)]
  exact oscGroup_mulInvariantVectorField_eq lam v _

private lemma oscGroup_bracket_eq (v w : GroupLieAlgebra 𝓘(ℝ, OscModel n) (OscGroup n lam)) :
    ⁅v, w⁆ = oscVecFieldDeriv lam w v - oscVecFieldDeriv lam v w := by
  have _ : IsManifold 𝓘(ℝ, OscModel n) 1 (OscGroup n lam) :=
    IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hm_eq : ∀ u : TangentSpace 𝓘(ℝ, OscModel n) (1 : OscGroup n lam),
      mfderiv 𝓘(ℝ, OscModel n) 𝓘(ℝ, OscModel n)
        (extChartAt 𝓘(ℝ, OscModel n) (1 : OscGroup n lam)) (1 : OscGroup n lam) u =
        tangentSpaceCLE (1 : OscGroup n lam)
          ((extChartAt 𝓘(ℝ, OscModel n) (1 : OscGroup n lam)) (1 : OscGroup n lam)) u :=
    fun u ↦ DFunLike.congr_fun
      (mfderiv_extChartAt_self (I := 𝓘(ℝ, OscModel n)) (x := (1 : OscGroup n lam))) u
  rw [GroupLieAlgebra.bracket_def, ← mlieBracketWithin_univ, mlieBracketWithin_apply]
  refine (clm_inverse_apply_tangentSpace (1 : OscGroup n lam)
    ((extChartAt 𝓘(ℝ, OscModel n) (1 : OscGroup n lam)) (1 : OscGroup n lam)) _ hm_eq _).trans ?_
  have hdom : ((extChartAt 𝓘(ℝ, OscModel n) (1 : OscGroup n lam)).symm ⁻¹' Set.univ ∩
      Set.range 𝓘(ℝ, OscModel n)) = Set.univ := by
    ext p
    simp
  have hfun1 : mpullbackWithin 𝓘(ℝ, OscModel n) 𝓘(ℝ, OscModel n)
      (extChartAt 𝓘(ℝ, OscModel n) (1 : OscGroup n lam)).symm
      (mulInvariantVectorField v) (Set.range 𝓘(ℝ, OscModel n)) =
      fun p ↦ oscLeftMulCLM lam p v :=
    funext (mpullbackWithin_mulInvariantVectorField_oscGroup lam v)
  have hfun2 : mpullbackWithin 𝓘(ℝ, OscModel n) 𝓘(ℝ, OscModel n)
      (extChartAt 𝓘(ℝ, OscModel n) (1 : OscGroup n lam)).symm
      (mulInvariantVectorField w) (Set.range 𝓘(ℝ, OscModel n)) =
      fun p ↦ oscLeftMulCLM lam p w :=
    funext (mpullbackWithin_mulInvariantVectorField_oscGroup lam w)
  rw [hdom, hfun1, hfun2, OscGroup.extChartAt_apply, OscGroup.modelEquiv_one,
    VectorField.lieBracketWithin_univ, VectorField.lieBracket_eq]
  change fderiv ℝ (fun p ↦ oscLeftMulCLM lam p (w : OscModel n)) 0
      (oscLeftMulCLM lam 0 (v : OscModel n)) -
    fderiv ℝ (fun p ↦ oscLeftMulCLM lam p (v : OscModel n)) 0
      (oscLeftMulCLM lam 0 (w : OscModel n)) =
    oscVecFieldDeriv lam (w : OscModel n) (v : OscModel n) -
      oscVecFieldDeriv lam (v : OscModel n) (w : OscModel n)
  rw [(hasFDerivAt_oscVecField lam (w : OscModel n)).fderiv,
    (hasFDerivAt_oscVecField lam (v : OscModel n)).fderiv]
  have h0 : ∀ u : OscModel n, oscLeftMulCLM lam 0 u = u := fun u ↦ by
    refine Prod.ext rfl (Prod.ext ?_ (funext fun j ↦ ?_))
    · change u.2.1 + (1 / 2 : ℝ) * ∑ j : Fin n,
        (starRingEnd ℂ 0 * Complex.exp (Complex.I * ↑((0 : ℝ) * lam j)) * u.2.2 j).im = u.2.1
      simp
    · change Complex.exp (Complex.I * ↑((0 : ℝ) * lam j)) * u.2.2 j = u.2.2 j
      simp
  rw [h0 (v : OscModel n), h0 (w : OscModel n)]

/-- Canonical Lie-algebra isomorphism identifying the native Lie algebra `GroupLieAlgebra` of
`OscGroup n lam` with `OscLieAlgebra n lam`. -/
def oscGroupLieAlgebraEquiv :
    GroupLieAlgebra 𝓘(ℝ, OscModel n) (OscGroup n lam) ≃ₗ⁅ℝ⁆ OscLieAlgebra n lam :=
  { oscGroupLinearEquiv lam with
    map_lie' {v w} := by
      rw [oscGroup_bracket_eq]
      refine OscLieAlgebra.ext ?_ ?_ (funext fun j ↦ ?_) (funext fun j ↦ ?_)
      · change (0 : ℝ) - 0 = 0
        simp
      · change (1 / 2 : ℝ) * ∑ j : Fin n, (starRingEnd ℂ (v.2.2 j) * w.2.2 j).im -
            (1 / 2 : ℝ) * ∑ j : Fin n, (starRingEnd ℂ (w.2.2 j) * v.2.2 j).im =
          ∑ j : Fin n, ((v.2.2 j).re * (w.2.2 j).im - (v.2.2 j).im * (w.2.2 j).re)
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      · change (Complex.I * ↑(v.1 * lam j) * w.2.2 j -
            Complex.I * ↑(w.1 * lam j) * v.2.2 j).re =
          -lam j * (v.1 * (w.2.2 j).im - w.1 * (v.2.2 j).im)
        simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      · change (Complex.I * ↑(v.1 * lam j) * w.2.2 j -
            Complex.I * ↑(w.1 * lam j) * v.2.2 j).im =
          lam j * (v.1 * (w.2.2 j).re - w.1 * (v.2.2 j).re)
        simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring }

end OscLieIdent

/-! ### Corollary 2.3 on `OscGroup n lam`, `OscGroup n lam × K`, and `OscGroup n lam × ℝ^p` -/

section OscillatorCorollaryGroup

private def lieEquivProd {L₁ L₂ L₁' L₂' : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] [LieRing L₁'] [LieAlgebra ℝ L₁']
    [LieRing L₂'] [LieAlgebra ℝ L₂'] (e₁ : L₁ ≃ₗ⁅ℝ⁆ L₁') (e₂ : L₂ ≃ₗ⁅ℝ⁆ L₂') :
    (L₁ × L₂) ≃ₗ⁅ℝ⁆ (L₁' × L₂') where
  toFun p := (e₁ p.1, e₂ p.2)
  invFun q := (e₁.symm q.1, e₂.symm q.2)
  left_inv p := Prod.ext (e₁.left_inv p.1) (e₂.left_inv p.2)
  right_inv q := Prod.ext (e₁.right_inv q.1) (e₂.right_inv q.2)
  map_add' p q := Prod.ext (e₁.map_add p.1 q.1) (e₂.map_add p.2 q.2)
  map_smul' c p := Prod.ext (e₁.map_smul c p.1) (e₂.map_smul c p.2)
  map_lie' {p q} := Prod.ext (LieEquiv.map_lie e₁ p.1 q.1) (LieEquiv.map_lie e₂ p.2 q.2)

/-- Smooth Lie-group single-factor form of Corollary 2.3 (`main.tex:533-535`): `OscGroup n lam`
admits no left-invariant $k$-symplectic structure when `0 < n` and `∀ i, lam i ≠ 0`
(in particular `0 < lam i`). -/
theorem isEmpty_leftInvariantKSymplecticStructure_oscGroup {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, lam i ≠ 0) (k : ℕ) :
    IsEmpty (LeftInvariantKSymplecticStructure 𝓘(ℝ, OscModel n) (OscGroup n lam) k) := by
  refine ⟨fun S ↦ ?_⟩
  let S_alg := (leftInvariantKSymplecticEquiv k S).map (oscGroupLieAlgebraEquiv lam)
  exact (isEmpty_kSymplecticStructure_osc hn hlam k).false S_alg

/-- Smooth Lie-group product form of Corollary 2.3 (`main.tex:533-535`): for any finite-dimensional
real Lie group `K` with abelian Lie algebra `GroupLieAlgebra I' K`, `OscGroup n lam × K` admits no
left-invariant $k$-symplectic structure when `0 < n` and `∀ i, lam i ≠ 0`. -/
theorem isEmpty_leftInvariantKSymplecticStructure_oscGroup_prod {n : ℕ} (hn : 0 < n)
    {lam : Fin n → ℝ} (hlam : ∀ i, lam i ≠ 0)
    {E' H' K : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace K] [ChartedSpace H' K] [Group K] [LieGroup I' ∞ K]
    [IsLieAbelian (GroupLieAlgebra I' K)] (k : ℕ) :
    IsEmpty (LeftInvariantKSymplecticStructure (𝓘(ℝ, OscModel n).prod I')
      (OscGroup n lam × K) k) := by
  refine ⟨fun S ↦ ?_⟩
  let _ : BoundarylessManifold 𝓘(ℝ, OscModel n) (OscGroup n lam) :=
    ContMDiffMul.boundarylessManifold
  let _ : BoundarylessManifold I' K := ContMDiffMul.boundarylessManifold
  let b := Module.finBasis ℝ (GroupLieAlgebra I' K)
  let BK : LinearMap.BilinForm ℝ (GroupLieAlgebra I' K) :=
    LinearMap.mk₂ ℝ (fun u v ↦ ∑ i, b.repr u i * b.repr v i)
      (fun u₁ u₂ v ↦ by
        simp only [map_add, Finsupp.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib])
      (fun c u v ↦ by
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
          Finset.mul_sum])
      (fun u v₁ v₂ ↦ by
        simp only [map_add, Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
      (fun c u v ↦ by
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring)
  have hsymm : BK.IsSymm := ⟨fun u v ↦ by
    simp only [BK, LinearMap.mk₂_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _⟩
  have hsep : BK.SeparatingLeft := by
    intro u hu
    have huu : ∑ i, b.repr u i * b.repr u i = 0 := hu u
    have hcoord := Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (b.repr u i)) |>.mp
      huu
    have hrepr : b.repr u = 0 := by
      ext i
      exact mul_self_eq_zero.mp (hcoord i (Finset.mem_univ i))
    exact b.repr.injective (hrepr.trans (map_zero b.repr).symm)
  have _ : IsQuadraticLieForm BK :=
    { isSymm := hsymm
      nondegenerate := ⟨hsep, fun y hy ↦ hsep y fun x ↦ (hsymm.eq y x).trans (hy x)⟩
      lieInvariant := fun u v w ↦ by simp [trivial_lie_zero] }
  let e₁ : LeftInvariantDerivation 𝓘(ℝ, OscModel n) (OscGroup n lam) ≃ₗ⁅ℝ⁆ OscLieAlgebra n lam :=
    (leftInvariantDerivationLieEquivGroupLieAlgebra BoundarylessManifold.isInteriorPoint).trans
      (oscGroupLieAlgebraEquiv lam)
  let e₂ : LeftInvariantDerivation I' K ≃ₗ⁅ℝ⁆ GroupLieAlgebra I' K :=
    leftInvariantDerivationLieEquivGroupLieAlgebra BoundarylessManifold.isInteriorPoint
  let e_total : LeftInvariantDerivation (𝓘(ℝ, OscModel n).prod I') (OscGroup n lam × K) ≃ₗ⁅ℝ⁆
      (OscLieAlgebra n lam × GroupLieAlgebra I' K) :=
    (TauCeti.Lie.prodLieEquiv).trans (lieEquivProd e₁ e₂)
  let S_alg := (leftInvariantKSymplecticEquivDerivation k S).map e_total
  exact (isEmpty_kSymplecticStructure_osc_prod hn hlam BK k).false S_alg

/-- Multiplicative Euclidean Lie group `(Fin p → ℝ, +)` modelling the abelian factor `ℝ^p` in
Corollary 2.3 (`main.tex:533-535`). -/
@[ext]
structure EuclideanMultGroup (p : ℕ) where
  /-- Underlying coordinate vector in `Fin p → ℝ`. -/
  val : Fin p → ℝ

namespace EuclideanMultGroup

instance (p : ℕ) : Mul (EuclideanMultGroup p) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance (p : ℕ) : One (EuclideanMultGroup p) := ⟨⟨0⟩⟩
instance (p : ℕ) : Inv (EuclideanMultGroup p) := ⟨fun x ↦ ⟨-x.val⟩⟩

instance (p : ℕ) : Group (EuclideanMultGroup p) where
  mul_assoc x y z := EuclideanMultGroup.ext (add_assoc _ _ _)
  one_mul x := EuclideanMultGroup.ext (zero_add _)
  mul_one x := EuclideanMultGroup.ext (add_zero _)
  inv_mul_cancel x := EuclideanMultGroup.ext (neg_add_cancel _)

@[simp] lemma mul_val {p : ℕ} (x y : EuclideanMultGroup p) :
    (x * y).val = x.val + y.val := by rfl
@[simp] lemma one_val {p : ℕ} : (1 : EuclideanMultGroup p).val = 0 := by rfl
@[simp] lemma inv_val {p : ℕ} (x : EuclideanMultGroup p) : x⁻¹.val = -x.val := by rfl

/-- Bijection between `EuclideanMultGroup p` and `Fin p → ℝ`. -/
def modelEquiv (p : ℕ) : EuclideanMultGroup p ≃ (Fin p → ℝ) where
  toFun x := x.val
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (p : ℕ) : TopologicalSpace (EuclideanMultGroup p) :=
  TopologicalSpace.induced (modelEquiv p) inferInstance

/-- Global homeomorphism `EuclideanMultGroup p ≃ₜ (Fin p → ℝ)`. -/
def homeomorph (p : ℕ) : EuclideanMultGroup p ≃ₜ (Fin p → ℝ) where
  toEquiv := modelEquiv p
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance (p : ℕ) : ChartedSpace (Fin p → ℝ) (EuclideanMultGroup p) where
  atlas := {(homeomorph p).toOpenPartialHomeomorph}
  chartAt _ := (homeomorph p).toOpenPartialHomeomorph
  mem_chart_source _ := Set.mem_univ _
  chart_mem_atlas _ := Set.mem_singleton _

instance (p : ℕ) : IsManifold 𝓘(ℝ, Fin p → ℝ) ∞ (EuclideanMultGroup p) := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, Fin p → ℝ) ∞ (EuclideanMultGroup p) fun e e' he he' ↦ ?_
  rw [show atlas (Fin p → ℝ) (EuclideanMultGroup p) =
      {(homeomorph p).toOpenPartialHomeomorph} from rfl, Set.mem_singleton_iff] at he he'
  subst he; subst he'
  refine contDiffOn_id.congr fun x _ ↦ ?_
  simp

instance (p : ℕ) : ContMDiffMul 𝓘(ℝ, Fin p → ℝ) ∞ (EuclideanMultGroup p) where
  contMDiff_mul := by
    intro x₀
    rw [contMDiffAt_iff]
    refine ⟨?_, ?_⟩
    · change ContinuousAt (fun x : EuclideanMultGroup p × EuclideanMultGroup p ↦
          (homeomorph p).symm ((homeomorph p x.1) + (homeomorph p x.2))) x₀
      exact (homeomorph p).symm.continuous.continuousAt.comp
        (((homeomorph p).continuous.comp continuous_fst).add
          ((homeomorph p).continuous.comp continuous_snd)).continuousAt
    · refine ((contDiff_fst.add contDiff_snd).contDiffAt.contDiffWithinAt).congr ?_ ?_
      · intro x _
        rfl
      · rfl

instance instLieGroupEuclideanMultGroup (p : ℕ) :
    LieGroup 𝓘(ℝ, Fin p → ℝ) ∞ (EuclideanMultGroup p) where
  contMDiff_inv := by
    intro x₀
    rw [contMDiffAt_iff]
    refine ⟨?_, ?_⟩
    · change ContinuousAt (fun x : EuclideanMultGroup p ↦
          (homeomorph p).symm (-(homeomorph p x))) x₀
      exact (homeomorph p).symm.continuous.continuousAt.comp
        ((homeomorph p).continuous.neg.continuousAt)
    · refine (contDiff_id.neg.contDiffAt.contDiffWithinAt).congr ?_ ?_
      · intro x _
        rfl
      · rfl

private lemma mulInvariantVectorField_eq (p : ℕ)
    (v : GroupLieAlgebra 𝓘(ℝ, Fin p → ℝ) (EuclideanMultGroup p)) (g : EuclideanMultGroup p) :
    mulInvariantVectorField v g = v := by
  have _ : IsManifold 𝓘(ℝ, Fin p → ℝ) 1 (EuclideanMultGroup p) :=
    IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hd_mul : MDifferentiableAt 𝓘(ℝ, Fin p → ℝ) 𝓘(ℝ, Fin p → ℝ) (g * ·) 1 :=
    (contMDiff_mul_left (I := 𝓘(ℝ, Fin p → ℝ)) (n := ∞)).mdifferentiableAt (by simp)
  have hfun : (writtenInExtChartAt 𝓘(ℝ, Fin p → ℝ) 𝓘(ℝ, Fin p → ℝ) (1 : EuclideanMultGroup p)
      (g * ·)) = fun q : Fin p → ℝ ↦ g.val + q := by
    funext q
    rfl
  have hd : HasFDerivAt (fun q : Fin p → ℝ ↦ g.val + q)
      (ContinuousLinearMap.id ℝ (Fin p → ℝ)) 0 := by
    simpa using
      (hasFDerivAt_const g.val (0 : Fin p → ℝ)).add (hasFDerivAt_id (𝕜 := ℝ) (0 : Fin p → ℝ))
  have hm := DFunLike.congr_fun hd_mul.mfderiv v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    show (Set.range (𝓘(ℝ, Fin p → ℝ) : (Fin p → ℝ) → (Fin p → ℝ))) = Set.univ from Set.range_id,
    fderivWithin_univ,
    show extChartAt 𝓘(ℝ, Fin p → ℝ) (1 : EuclideanMultGroup p) 1 = (0 : Fin p → ℝ) from rfl,
    hfun, hd.fderiv] at hm
  exact hm

instance instIsLieAbelianGroupLieAlgebra (p : ℕ) :
    IsLieAbelian (GroupLieAlgebra 𝓘(ℝ, Fin p → ℝ) (EuclideanMultGroup p)) := by
  have _ : IsManifold 𝓘(ℝ, Fin p → ℝ) 1 (EuclideanMultGroup p) :=
    IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  refine ⟨fun v w ↦ ?_⟩
  have hm_eq : ∀ u : TangentSpace 𝓘(ℝ, Fin p → ℝ) (1 : EuclideanMultGroup p),
      mfderiv 𝓘(ℝ, Fin p → ℝ) 𝓘(ℝ, Fin p → ℝ)
        (extChartAt 𝓘(ℝ, Fin p → ℝ) (1 : EuclideanMultGroup p)) (1 : EuclideanMultGroup p) u =
        tangentSpaceCLE (1 : EuclideanMultGroup p)
          ((extChartAt 𝓘(ℝ, Fin p → ℝ) (1 : EuclideanMultGroup p)) (1 : EuclideanMultGroup p)) u :=
    fun u ↦ DFunLike.congr_fun
      (mfderiv_extChartAt_self (I := 𝓘(ℝ, Fin p → ℝ)) (x := (1 : EuclideanMultGroup p))) u
  rw [GroupLieAlgebra.bracket_def, ← mlieBracketWithin_univ, mlieBracketWithin_apply]
  refine (clm_inverse_apply_tangentSpace (1 : EuclideanMultGroup p)
    ((extChartAt 𝓘(ℝ, Fin p → ℝ) (1 : EuclideanMultGroup p)) (1 : EuclideanMultGroup p))
    _ hm_eq _).trans ?_
  have hdom : ((extChartAt 𝓘(ℝ, Fin p → ℝ) (1 : EuclideanMultGroup p)).symm ⁻¹' Set.univ ∩
      Set.range 𝓘(ℝ, Fin p → ℝ)) = Set.univ := by
    ext q
    simp
  have hmf : ∀ q : Fin p → ℝ,
      ∀ u : TangentSpace 𝓘(ℝ, Fin p → ℝ) q,
        mfderiv 𝓘(ℝ, Fin p → ℝ) 𝓘(ℝ, Fin p → ℝ)
          (extChartAt 𝓘(ℝ, Fin p → ℝ) (1 : EuclideanMultGroup p)).symm q u = u := fun q u ↦ by
    have hfun : (writtenInExtChartAt 𝓘(ℝ, Fin p → ℝ) 𝓘(ℝ, Fin p → ℝ) q
        (extChartAt 𝓘(ℝ, Fin p → ℝ) (1 : EuclideanMultGroup p)).symm) = id := by
      funext r
      rfl
    have hd : MDifferentiableAt 𝓘(ℝ, Fin p → ℝ) 𝓘(ℝ, Fin p → ℝ)
        (extChartAt 𝓘(ℝ, Fin p → ℝ) (1 : EuclideanMultGroup p)).symm q := by
      rw [← mdifferentiableWithinAt_univ, mdifferentiableWithinAt_iff, continuousWithinAt_univ]
      refine ⟨(EuclideanMultGroup.homeomorph p).symm.continuous.continuousAt, ?_⟩
      change DifferentiableWithinAt ℝ (writtenInExtChartAt 𝓘(ℝ, Fin p → ℝ) 𝓘(ℝ, Fin p → ℝ) q
        (extChartAt 𝓘(ℝ, Fin p → ℝ) (1 : EuclideanMultGroup p)).symm) _ _
      rw [hfun]
      exact differentiableWithinAt_id
    have hm := DFunLike.congr_fun hd.mfderiv u
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      show (Set.range (𝓘(ℝ, Fin p → ℝ) : (Fin p → ℝ) → (Fin p → ℝ))) = Set.univ from Set.range_id,
      fderivWithin_univ, hfun, fderiv_id] at hm
    exact hm
  have hpull : ∀ u : GroupLieAlgebra 𝓘(ℝ, Fin p → ℝ) (EuclideanMultGroup p),
      mpullbackWithin 𝓘(ℝ, Fin p → ℝ) 𝓘(ℝ, Fin p → ℝ)
        (extChartAt 𝓘(ℝ, Fin p → ℝ) (1 : EuclideanMultGroup p)).symm
        (mulInvariantVectorField u) (Set.range 𝓘(ℝ, Fin p → ℝ)) =
        fun _ ↦ ContinuousLinearMap.id ℝ (Fin p → ℝ) u := fun u ↦ by
    funext q
    have hr : Set.range (𝓘(ℝ, Fin p → ℝ) : (Fin p → ℝ) → (Fin p → ℝ)) = Set.univ := Set.range_id
    rw [mpullbackWithin_apply, hr, mfderivWithin_univ]
    rw [clm_inverse_apply_tangentSpace q
      ((extChartAt 𝓘(ℝ, Fin p → ℝ) (1 : EuclideanMultGroup p)).symm q) _ (fun u ↦ hmf q u)]
    exact mulInvariantVectorField_eq p u _
  rw [hdom, hpull v, hpull w]
  change VectorField.lieBracketWithin ℝ
      (fun _ ↦ ContinuousLinearMap.id ℝ (Fin p → ℝ) v)
      (fun _ ↦ ContinuousLinearMap.id ℝ (Fin p → ℝ) w) Set.univ 0 = 0
  rw [VectorField.lieBracketWithin_univ, VectorField.lieBracket_eq]
  simp

end EuclideanMultGroup

/-- Concrete smooth Lie-group Corollary 2.3 (`main.tex:533-535`): `OscGroup n lam × ℝ^p` admits
no left-invariant $k$-symplectic structure when `0 < n` and `∀ i, lam i ≠ 0`. -/
theorem isEmpty_leftInvariantKSymplecticStructure_oscGroup_prod_euclidean {n : ℕ} (hn : 0 < n)
    {lam : Fin n → ℝ} (hlam : ∀ i, lam i ≠ 0) (p k : ℕ) :
    IsEmpty (LeftInvariantKSymplecticStructure (𝓘(ℝ, OscModel n).prod 𝓘(ℝ, Fin p → ℝ))
      (OscGroup n lam × EuclideanMultGroup p) k) :=
  isEmpty_leftInvariantKSymplecticStructure_oscGroup_prod hn hlam k

end OscillatorCorollaryGroup

end Papers.arxiv_2302_09660

end

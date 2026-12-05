module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Grabovsky, Lev Truskinovsky, "A class
   of nonlinear elasticity problems with no local but many global minimizers",
   arXiv:2301.01870 (v1), https://arxiv.org/abs/2301.01870. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import Papers.arxiv_2301_01870.HadamardEnergy
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Acoustic Tensor Degeneracy on Rank-One Convex Envelopes (Appendix A)

This module formalizes Appendix A of Yury Grabovsky and Lev Truskinovsky,
*A class of nonlinear elasticity problems with no local but many global minimizers*
(`arXiv:2301.01870v1`), under standard Lean axioms:

1. **Acoustic tensor and second-variation quadratic form**:
   - `acousticTensor`: $A_{ij}(\mathbf{n}) = D^2 W(\mathbf{F}_0)[\mathbf{e}_i \otimes \mathbf{n},
     \mathbf{e}_j \otimes \mathbf{n}]$.
   - `dotProduct_acousticTensor_mulVec` and `dotProduct_acousticTensor_mulVec_self_eq_deriv2`:
     $\mathbf{a} \cdot \mathbf{A}(\mathbf{n})\mathbf{a} =
     \left.\frac{d^2}{ds^2}\right|_{s=0} W(\mathbf{F}_0 + s(\mathbf{a} \otimes \mathbf{n}))$.
   - `isSymm_acousticTensor`: symmetry $\mathbf{A}(\mathbf{n})^{\mathsf{T}} =
     \mathbf{A}(\mathbf{n})$
     for $C^2$ stored-energy densities.
2. **Degeneracy of acoustic tensors of rank-one envelopes (`\label{th:acou}`, Theorem A.1)**:
   - `rankOneConvexEnvelope` and `le_rankOneConvexEnvelope`.
   - `exists_unit_det_acousticTensor_eq_zero_of_lt`: if $RW(\mathbf{F}_0) < W(\mathbf{F}_0)$ where
     $RW$ is the rank-one convex envelope of $W$ and both $W$ and $RW$ are $C^2$ near
     $\mathbf{F}_0$, then there exists a unit direction $\mathbf{n} \in S^{d-1}$ with
     $\det \mathbf{A}_0(\mathbf{n}) = 0$.
3. **Isotropic stored-energy acoustic tensor and determinant (`\eqref{acou}`)**:
   - `acousticTensor_isotropicEnergy`:
     $\mathbf{A}(\mathbf{n}) = (F''(\mathrm{Tr}\,\mathbf{H}) + \frac{d-2}{d}\mu)\,
     \mathbf{n} \otimes \mathbf{n} + \mu \mathbf{I}_d$.
   - `det_acousticTensor_isotropicEnergy` and `det_acousticTensor_isotropicEnergy_fin_three`:
     $\det \mathbf{A}(\mathbf{n}) = \mu^{d-1}\big(F''(\mathrm{Tr}\,\mathbf{H}) +
     \frac{2(d-1)}{d}\mu\big)$.
-/

@[expose] public section

namespace Papers.arxiv_2301_01870

open Filter MeasureTheory Metric Set Topology
open scoped Matrix Matrix.Norms.Elementwise Real Topology

/-! ### 1. Acoustic Tensor and Second-Variation Quadratic Form -/

section AcousticTensor

/-- The acoustic tensor $\mathbf{A}(\mathbf{n}) \in \mathbb{R}^{m \times m}$ of a stored-energy
density $W : \mathbb{R}^{m \times d} \to \mathbb{R}$ at $\mathbf{F}_0$ in direction
$\mathbf{n} \in \mathbb{R}^d$, defined entrywise by
$A_{ij}(\mathbf{n}) = D^2 W(\mathbf{F}_0)[\mathbf{e}_i \otimes \mathbf{n},
\mathbf{e}_j \otimes \mathbf{n}]$. -/
noncomputable def acousticTensor {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (F₀ : Matrix (Fin m) (Fin d) ℝ) (n : Fin d → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun F ↦ fderiv ℝ W F (Matrix.vecMulVec (Pi.single j 1) n)) F₀
      (Matrix.vecMulVec (Pi.single i 1) n)

/-- Definitional formula for `acousticTensor`. -/
lemma acousticTensor_def {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (F₀ : Matrix (Fin m) (Fin d) ℝ) (n : Fin d → ℝ) :
    acousticTensor W F₀ n = Matrix.of fun i j ↦
      fderiv ℝ (fun F ↦ fderiv ℝ W F (Matrix.vecMulVec (Pi.single j 1) n)) F₀
        (Matrix.vecMulVec (Pi.single i 1) n) := rfl

/-- Entrywise evaluation of `acousticTensor`. -/
@[simp, grind =] lemma acousticTensor_apply {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (F₀ : Matrix (Fin m) (Fin d) ℝ) (n : Fin d → ℝ) (i j : Fin m) :
    acousticTensor W F₀ n i j =
      fderiv ℝ (fun F ↦ fderiv ℝ W F (Matrix.vecMulVec (Pi.single j 1) n)) F₀
        (Matrix.vecMulVec (Pi.single i 1) n) := rfl

private lemma fderiv_apply_one_eq_deriv {g : ℝ → ℝ} {s : ℝ} (hg : DifferentiableAt ℝ g s) :
    fderiv ℝ g s 1 = deriv g s := by
  rw [hg.hasDerivAt.hasFDerivAt.fderiv]; simp

private lemma fderiv_apply_const_eq_fderiv2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : E → ℝ} {F₀ : E} (hW : DifferentiableAt ℝ (fderiv ℝ W) F₀) (U V : E) :
    fderiv ℝ (fun F ↦ fderiv ℝ W F V) F₀ U = fderiv ℝ (fderiv ℝ W) F₀ U V := by
  have hev : (fun F ↦ fderiv ℝ W F V) = (ContinuousLinearMap.apply ℝ ℝ V) ∘ (fderiv ℝ W) := rfl
  rw [hev, fderiv_comp F₀ (ContinuousLinearMap.apply ℝ ℝ V).differentiableAt hW,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]

private lemma vecMulVec_eq_sum_single {m d : ℕ} (a : Fin m → ℝ) (n : Fin d → ℝ) :
    Matrix.vecMulVec a n = ∑ i : Fin m, a i • Matrix.vecMulVec (Pi.single i 1) n := by
  ext i j; simp [Matrix.vecMulVec_apply, Matrix.sum_apply, Pi.single_apply]

/-- Bilinear pairing $\mathbf{a} \cdot \mathbf{A}(\mathbf{n})\mathbf{b} =
D^2 W(\mathbf{F}_0)[\mathbf{a} \otimes \mathbf{n}, \mathbf{b} \otimes \mathbf{n}]$ when
$DW$ is Fréchet differentiable at $\mathbf{F}_0$. -/
theorem dotProduct_acousticTensor_mulVec {m d : ℕ} {W : Matrix (Fin m) (Fin d) ℝ → ℝ}
    {F₀ : Matrix (Fin m) (Fin d) ℝ} (hW : DifferentiableAt ℝ (fderiv ℝ W) F₀)
    (n : Fin d → ℝ) (a b : Fin m → ℝ) :
    dotProduct (acousticTensor W F₀ n *ᵥ b) a =
      fderiv ℝ (fderiv ℝ W) F₀ (Matrix.vecMulVec a n) (Matrix.vecMulVec b n) := by
  conv_rhs => rw [vecMulVec_eq_sum_single a n, map_sum]
  simp only [map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecMulVec_eq_sum_single b n, map_sum]
  simp only [map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [acousticTensor_apply]
  calc (fderiv ℝ (fun F ↦ fderiv ℝ W F (Matrix.vecMulVec (Pi.single j 1) n)) F₀)
        (Matrix.vecMulVec (Pi.single i 1) n) * b j * a i
      = a i * (b j * (fderiv ℝ (fun F ↦ fderiv ℝ W F (Matrix.vecMulVec (Pi.single j 1) n)) F₀)
          (Matrix.vecMulVec (Pi.single i 1) n)) := by ring
    _ = a i * (b j * fderiv ℝ (fderiv ℝ W) F₀ (Matrix.vecMulVec (Pi.single i 1) n)
          (Matrix.vecMulVec (Pi.single j 1) n)) :=
        congrArg (fun z ↦ a i * (b j * z)) (fderiv_apply_const_eq_fderiv2 hW _ _)

private lemma deriv2_line_eq_fderiv2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : E → ℝ} {F₀ : E} (hW : ContDiffAt ℝ 2 W F₀) (H : E) :
    deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ W (F₀ + s • H)) t) (0 : ℝ) =
      fderiv ℝ (fderiv ℝ W) F₀ H H := by
  have hD₁ : DifferentiableAt ℝ (fderiv ℝ W) F₀ :=
    (hW.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hline_tendsto : Tendsto (fun s : ℝ ↦ F₀ + s • H) (𝓝 (0 : ℝ)) (𝓝 F₀) := by
    simpa using (by fun_prop : Continuous fun s : ℝ ↦ F₀ + s • H).tendsto (0 : ℝ)
  have hd₁_ev : deriv (fun s : ℝ ↦ W (F₀ + s • H)) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ ↦ fderiv ℝ W (F₀ + s • H) H := by
    filter_upwards [hline_tendsto.eventually (hW.eventually (by simp))] with s hs
    have hline_d : HasDerivAt (fun t : ℝ ↦ F₀ + t • H) H s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const H).const_add F₀
    exact ((hs.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt s hline_d).deriv
  have hline0 : HasDerivAt (fun s : ℝ ↦ F₀ + s • H) H (0 : ℝ) := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const H).const_add F₀
  have hD₁0 : HasFDerivAt (fderiv ℝ W) (fderiv ℝ (fderiv ℝ W) F₀) (F₀ + (0 : ℝ) • H) := by
    simpa using hD₁.hasFDerivAt
  have hcomp_d : HasDerivAt (fun s : ℝ ↦ fderiv ℝ W (F₀ + s • H) H)
      (fderiv ℝ (fderiv ℝ W) F₀ H H) (0 : ℝ) := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ ℝ H).hasFDerivAt.comp _ hD₁0).comp_hasDerivAt (0 : ℝ) hline0
  simp_rw [Filter.EventuallyEq.deriv_eq hd₁_ev]; exact hcomp_d.deriv

/-- Quadratic form identity for $C^2$ integrands:
$\mathbf{a} \cdot \mathbf{A}(\mathbf{n})\mathbf{a} =
\left.\frac{d^2}{ds^2}\right|_{s=0} W(\mathbf{F}_0 + s(\mathbf{a} \otimes \mathbf{n}))$. -/
theorem dotProduct_acousticTensor_mulVec_self_eq_deriv2 {m d : ℕ}
    {W : Matrix (Fin m) (Fin d) ℝ → ℝ} {F₀ : Matrix (Fin m) (Fin d) ℝ}
    (hW : ContDiffAt ℝ 2 W F₀) (n : Fin d → ℝ) (a : Fin m → ℝ) :
    dotProduct (acousticTensor W F₀ n *ᵥ a) a =
      deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ W (F₀ + s • Matrix.vecMulVec a n)) t) (0 : ℝ) := by
  have hD₁ : DifferentiableAt ℝ (fderiv ℝ W) F₀ :=
    (hW.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [dotProduct_acousticTensor_mulVec hD₁ n a a, deriv2_line_eq_fderiv2 hW]; rfl

/-- Symmetry of `acousticTensor W F₀ n` for any $C^2$ energy density $W$. -/
theorem isSymm_acousticTensor {m d : ℕ} {W : Matrix (Fin m) (Fin d) ℝ → ℝ}
    {F₀ : Matrix (Fin m) (Fin d) ℝ} (hW : ContDiffAt ℝ 2 W F₀) (n : Fin d → ℝ) :
    (acousticTensor W F₀ n).IsSymm := by
  have hD₁ : DifferentiableAt ℝ (fderiv ℝ W) F₀ :=
    (hW.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  ext i j
  change fderiv ℝ (fun F ↦ fderiv ℝ W F (Matrix.vecMulVec (Pi.single i 1) n)) F₀
      (Matrix.vecMulVec (Pi.single j 1) n) =
    fderiv ℝ (fun F ↦ fderiv ℝ W F (Matrix.vecMulVec (Pi.single j 1) n)) F₀
      (Matrix.vecMulVec (Pi.single i 1) n)
  exact (fderiv_apply_const_eq_fderiv2 hD₁ _ _).trans
    (((hW.isSymmSndFDerivAt (by simp)).eq _ _).trans
      (fderiv_apply_const_eq_fderiv2 hD₁ _ _).symm)

end AcousticTensor

/-! ### 2. Degeneracy of Acoustic Tensors of Rank-One Envelopes (Theorem A.1) -/

section AcousticDegeneracy

/-- The rank-one convex envelope $RW(\mathbf{F}) = \sup \{ T(\mathbf{F}) :
T \text{ rank-one convex},\, T \le W \}$ of a stored-energy density
$W : \mathbb{R}^{m \times d} \to \mathbb{R}$. -/
noncomputable def rankOneConvexEnvelope {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (F : Matrix (Fin m) (Fin d) ℝ) : ℝ :=
  sSup {v : ℝ | ∃ T : Matrix (Fin m) (Fin d) ℝ → ℝ,
    Matrix.IsRankOneConvex T ∧ (∀ G, T G ≤ W G) ∧ T F = v}

/-- Maximality of `rankOneConvexEnvelope W` among rank-one convex minorants of `W`. -/
theorem le_rankOneConvexEnvelope {m d : ℕ} {W T : Matrix (Fin m) (Fin d) ℝ → ℝ}
    (hT : Matrix.IsRankOneConvex T) (hTW : ∀ G, T G ≤ W G) (F : Matrix (Fin m) (Fin d) ℝ) :
    T F ≤ rankOneConvexEnvelope W F :=
  le_csSup ⟨W F, by rintro v ⟨T', _, hT'W, rfl⟩; exact hT'W F⟩ ⟨T, hT, hTW, rfl⟩

private lemma deriv_nonneg_of_monotoneOn_ball {h : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hmono : MonotoneOn h (Metric.ball 0 r)) (hd : DifferentiableAt ℝ h 0) : 0 ≤ deriv h 0 := by
  refine ge_of_tendsto (hd.hasDerivAt.tendsto_slope_zero.mono_left
    (nhdsWithin_mono (0 : ℝ) fun _ (ht : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt ht)) ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  rw [smul_eq_mul, zero_add]
  exact mul_nonneg (inv_nonneg.mpr ht.1.le)
    (sub_nonneg.mpr (hmono (Metric.mem_ball_self hr)
      (by simp [Metric.mem_ball, abs_of_pos ht.1, ht.2]) ht.1.le))

private lemma dotProduct_acousticTensor_nonneg_of_isRankOneConvex {m d : ℕ}
    {RW : Matrix (Fin m) (Fin d) ℝ → ℝ} {F₀ : Matrix (Fin m) (Fin d) ℝ}
    (hr1 : Matrix.IsRankOneConvex RW) (hRW : ContDiffAt ℝ 2 RW F₀)
    (n : Fin d → ℝ) (a : Fin m → ℝ) :
    0 ≤ dotProduct (acousticTensor RW F₀ n *ᵥ a) a := by
  rw [dotProduct_acousticTensor_mulVec_self_eq_deriv2 hRW n a]
  let g : ℝ → ℝ := fun s ↦ RW (F₀ + s • Matrix.vecMulVec a n)
  have hg_c2 : ContDiffAt ℝ 2 g (0 : ℝ) :=
    (by simpa using hRW : ContDiffAt ℝ 2 RW (F₀ + (0 : ℝ) • Matrix.vecMulVec a n)).comp (0 : ℝ)
      ((contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt (x := (0 : ℝ)))
  obtain ⟨u, hu_nhds, hu_c2⟩ := hg_c2.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  have hdiff_on : DifferentiableOn ℝ g (Metric.ball 0 r) :=
    (hu_c2.mono hr_sub).differentiableOn two_ne_zero
  have hmono : MonotoneOn (deriv g) (Metric.ball 0 r) :=
    ((hr1.convexOn_vecMulVec F₀ a n).subset (Set.subset_univ _) (convex_ball 0 r)).monotoneOn_deriv
      (fun x hx ↦ (hdiff_on x hx).differentiableAt (Metric.isOpen_ball.mem_nhds hx))
  have hc1 := ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) Metric.isOpen_ball).mp
    (hu_c2.mono hr_sub)).2.2
  have heq : deriv g =ᶠ[𝓝 (0 : ℝ)] fun s ↦ fderiv ℝ g s 1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)] with s hs
    exact (fderiv_apply_one_eq_deriv ((hdiff_on s hs).differentiableAt
      (Metric.isOpen_ball.mem_nhds hs))).symm
  have hd2 : DifferentiableAt ℝ (deriv g) 0 := by
    rw [heq.differentiableAt_iff]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp (0 : ℝ)
      ((hc1.differentiableOn one_ne_zero) 0 (Metric.mem_ball_self hr_pos) |>.differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)))
  exact deriv_nonneg_of_monotoneOn_ball hr_pos hmono hd2

private lemma det_eq_zero_of_isSymm_of_psd_of_dotProduct_eq_zero {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hsymm : M.IsSymm)
    (hpsd : ∀ x : Fin m → ℝ, 0 ≤ dotProduct (M *ᵥ x) x)
    {a : Fin m → ℝ} (ha : a ≠ 0) (ha0 : dotProduct (M *ᵥ a) a = 0) : M.det = 0 := by
  have hMa : M *ᵥ a = 0 := by
    by_contra hne
    have ⟨i₀, hi₀⟩ : ∃ i, (M *ᵥ a) i ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
    have hpos : 0 < dotProduct (M *ᵥ a) (M *ᵥ a) :=
      Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    let y : Fin m → ℝ := M *ᵥ a; let c : ℝ := dotProduct (M *ᵥ y) y
    have hpos_y : 0 < dotProduct (M *ᵥ a) y := hpos
    have hc0 : 0 ≤ c := hpsd y
    have hc1 : 0 < c + 1 := by linarith
    have hc2 : 0 < c + 2 := by linarith
    let t : ℝ := -dotProduct (M *ᵥ a) y / (c + 1)
    have hsymm_ay : dotProduct (M *ᵥ y) a = dotProduct (M *ᵥ a) y := by
      calc dotProduct (M *ᵥ y) a = dotProduct a (M *ᵥ y) := dotProduct_comm _ _
        _ = dotProduct (a ᵥ* M) y := Matrix.dotProduct_mulVec a M y
        _ = dotProduct (Mᵀ *ᵥ a) y := by rw [Matrix.mulVec_transpose]
        _ = dotProduct (M *ᵥ a) y := by rw [hsymm.eq]
    have hquad : dotProduct (M *ᵥ (a + t • y)) (a + t • y) =
        2 * t * dotProduct (M *ᵥ a) y + t ^ 2 * c := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, ha0, hsymm_ay]
      dsimp only [c]; ring
    have hlt0 : 2 * t * dotProduct (M *ᵥ a) y + t ^ 2 * c < 0 := by
      rw [show 2 * t * dotProduct (M *ᵥ a) y + t ^ 2 * c =
        -(dotProduct (M *ᵥ a) y) ^ 2 * (c + 2) / (c + 1) ^ 2 by
          dsimp only [t]; field_simp [hc1.ne']; ring]
      have hnum : -(dotProduct (M *ᵥ a) y) ^ 2 * (c + 2) < 0 :=
        mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hpos_y)) hc2
      exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hc1)
    have hnonneg := hpsd (a + t • y); rw [hquad] at hnonneg; linarith
  by_contra hdet
  exact ha (Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_iff_isUnit_det M |>.mpr
    (Ne.isUnit hdet)) (by simpa using hMa))

private lemma convexOn_Icc_of_convexOn_Ioo_of_continuousOn {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) (hconv : ConvexOn ℝ (Set.Ioo a b) f) :
    ConvexOn ℝ (Set.Icc a b) f := by
  have hlt_case : ∀ x y u v : ℝ, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x < y →
      0 < u → 0 < v → u + v = 1 → f (u * x + v * y) ≤ u * f x + v * f y := by
    intro x y u v hx hy hxy hu hv huv
    have hyx : 0 < y - x := sub_pos.mpr hxy
    have hsub : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        x + t * (y - x) ∈ Set.Ioo a b ∧ y - t * (y - x) ∈ Set.Ioo a b := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
          (div_pos (sub_pos.mpr (hxy.trans_le hy.2)) hyx)),
        Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
          (div_pos (sub_pos.mpr (hx.1.trans_lt hxy)) hyx))] with t ht1 ht2
      have h1 := (lt_div_iff₀ hyx).mp (lt_min_iff.mp ht1.2).2
      have h2 := (lt_div_iff₀ hyx).mp (lt_min_iff.mp ht2.2).2
      exact ⟨⟨by linarith [hx.1, mul_pos ht1.1 hyx], by linarith⟩,
        ⟨by linarith, by linarith [hy.2, mul_pos ht1.1 hyx]⟩⟩
    have ht_cc : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        x + t * (y - x) ∈ Set.Icc a b ∧ y - t * (y - x) ∈ Set.Icc a b := by
      filter_upwards [hsub] with t ht
      exact ⟨Set.Ioo_subset_Icc_self ht.1, Set.Ioo_subset_Icc_self ht.2⟩
    have harg_z : Tendsto (fun t : ℝ ↦ u * (x + t * (y - x)) + v * (y - t * (y - x)))
        (𝓝[>] 0) (𝓝[Set.Icc a b] (u * x + v * y)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · rw [show u * x + v * y = u * (x + 0 * (y - x)) + v * (y - 0 * (y - x)) by ring]
        exact ((by fun_prop : Continuous fun t : ℝ ↦
          u * (x + t * (y - x)) + v * (y - t * (y - x))).tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [ht_cc] with t ht
        simpa only [smul_eq_mul] using (convex_Icc a b) ht.1 ht.2 hu.le hv.le huv
    have harg1 : Tendsto (fun t : ℝ ↦ x + t * (y - x)) (𝓝[>] 0) (𝓝[Set.Icc a b] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using ((by fun_prop : Continuous fun t : ℝ ↦
        x + t * (y - x)).tendsto 0).mono_left nhdsWithin_le_nhds,
        by filter_upwards [ht_cc] with t ht; exact ht.1⟩
    have harg2 : Tendsto (fun t : ℝ ↦ y - t * (y - x)) (𝓝[>] 0) (𝓝[Set.Icc a b] y) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using ((by fun_prop : Continuous fun t : ℝ ↦
        y - t * (y - x)).tendsto 0).mono_left nhdsWithin_le_nhds,
        by filter_upwards [ht_cc] with t ht; exact ht.2⟩
    refine le_of_tendsto_of_tendsto
      ((hcont _ ((convex_Icc a b) hx hy hu.le hv.le huv)).tendsto.comp harg_z)
      (((hcont x hx).tendsto.comp harg1 |>.const_mul u).add
        ((hcont y hy).tendsto.comp harg2 |>.const_mul v)) ?_
    filter_upwards [hsub] with t ht; exact hconv.2 ht.1 ht.2 hu.le hv.le huv
  refine ⟨convex_Icc a b, fun x hx y hy u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp only [zero_add] at huv; subst huv; simp
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp only [add_zero] at huv; subst huv; simp
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hlt_case x y u v hx hy hxy hu_pos hv_pos huv
  · rw [show u * x + v * x = x by linear_combination x * huv,
      show u * f x + v * f x = f x by linear_combination f x * huv]
  · rw [add_comm (u * x), add_comm (u * f x)]
    exact hlt_case y x v u hy hx hyx hv_pos hu_pos (by linarith)

private lemma exists_left_zero_or_endpoint {g₁ : ℝ → ℝ} {I : Set ℝ}
    (hg₁ : Continuous g₁) (hI_conv : Convex ℝ I) (hsupp : Function.support g₁ ⊆ I)
    {x z : ℝ} (hxz : x ≤ z) (hzI : z ∈ I) :
    ∃ a' ∈ Set.Icc x z, (a' = x ∨ g₁ a' = 0) ∧ ∀ t ∈ Set.Ioo a' z, t ∈ I := by
  by_cases hxI : x ∈ I
  · refine ⟨x, Set.left_mem_Icc.mpr hxz, Or.inl rfl, fun t ht ↦ ?_⟩
    have hzx : 0 < z - x := sub_pos.mpr (ht.1.trans ht.2)
    convert hI_conv hxI hzI (div_nonneg (sub_nonneg.mpr ht.2.le) hzx.le)
      (div_nonneg (sub_nonneg.mpr ht.1.le) hzx.le) (by field_simp [hzx.ne']; ring) using 1
    simp only [smul_eq_mul]; field_simp [hzx.ne']; ring
  · obtain ⟨a', ha'S, ha'max⟩ :=
      (isCompact_Icc.inter_right (isClosed_eq hg₁ continuous_const)).exists_isMaxOn
        (⟨x, Set.left_mem_Icc.mpr hxz, Function.notMem_support.mp fun hm ↦ hxI (hsupp hm)⟩ :
          ({t ∈ Set.Icc x z | g₁ t = 0} : Set ℝ).Nonempty) continuous_id.continuousOn
    exact ⟨a', ha'S.1, Or.inr ha'S.2, fun t ht ↦ by
      by_contra htI
      exact not_lt_of_ge (ha'max ⟨⟨ha'S.1.1.trans ht.1.le, ht.2.le⟩,
        Function.notMem_support.mp fun hm ↦ htI (hsupp hm)⟩) ht.1⟩

private lemma convexOn_univ_of_add_nonneg_compactlySupported {g₀ g₁ : ℝ → ℝ} {I : Set ℝ}
    (hg₀ : ConvexOn ℝ Set.univ g₀) (hg₁ : ContDiff ℝ 2 g₁) (hg₁_nonneg : ∀ t, 0 ≤ g₁ t)
    (hI_conv : Convex ℝ I) (hsupp : Function.support g₁ ⊆ I)
    (hg₀_c2 : ContDiffOn ℝ 2 g₀ I)
    (hderiv2 : ∀ s ∈ I, 0 ≤ deriv (deriv (fun t : ℝ ↦ g₀ t + g₁ t)) s) :
    ConvexOn ℝ Set.univ (fun t ↦ g₀ t + g₁ t) := by
  let g : ℝ → ℝ := fun t ↦ g₀ t + g₁ t
  have hg_cont : Continuous g := (ConvexOn.locallyLipschitz hg₀).continuous.add hg₁.continuous
  have hconv_seg : ∀ a b : ℝ, a ≤ b → a ∈ I → b ∈ I → ConvexOn ℝ (Set.Icc a b) g := by
    intro a b hab ha hb
    have hsub : Set.Icc a b ⊆ I := fun t ht ↦ by
      obtain ⟨u, v, hu, hv, huv, rfl⟩ := (segment_eq_Icc hab).symm ▸ ht
      exact hI_conv ha hb hu hv huv
    have hc2 : ContDiffOn ℝ 2 g (Set.Ioo a b) :=
      (hg₀_c2.add hg₁.contDiffOn).mono (Set.Ioo_subset_Icc_self.trans hsub)
    have hdiff1 : DifferentiableOn ℝ g (Set.Ioo a b) := hc2.differentiableOn two_ne_zero
    have hc1 := ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) isOpen_Ioo).mp hc2).2.2
    have hdiff2 : DifferentiableOn ℝ (deriv g) (Set.Ioo a b) :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiable.comp_differentiableOn
        (hc1.differentiableOn one_ne_zero)).congr fun s hs ↦
          (fderiv_apply_one_eq_deriv ((hdiff1 s hs).differentiableAt
            (isOpen_Ioo.mem_nhds hs))).symm
    have hint_oo : interior (Set.Ioo a b) = Set.Ioo a b := isOpen_Ioo.interior_eq
    exact convexOn_Icc_of_convexOn_Ioo_of_continuousOn hg_cont.continuousOn
      (convexOn_of_deriv2_nonneg (convex_Ioo a b) hdiff1.continuousOn (by rwa [hint_oo])
        (by rwa [hint_oo]) fun t ht ↦ hderiv2 t (hsub (Set.Ioo_subset_Icc_self (hint_oo ▸ ht))))
  have hg_convI : ConvexOn ℝ I g := ⟨hI_conv, fun x hx y hy u v hu hv huv ↦ by
    simp only [smul_eq_mul]
    rcases le_total x y with hxy | hyx
    · exact (hconv_seg x y hxy hx hy).2 (Set.left_mem_Icc.mpr hxy)
        (Set.right_mem_Icc.mpr hxy) hu hv huv
    · rw [add_comm (u * x), add_comm (u * g x)]
      exact (hconv_seg y x hyx hy hx).2 (Set.left_mem_Icc.mpr hyx)
        (Set.right_mem_Icc.mpr hyx) hv hu (by linarith)⟩
  have hseg : ∀ x y : ℝ, x ≤ y → ∀ z ∈ Set.Icc x y, ∀ u v : ℝ,
      0 ≤ u → 0 ≤ v → u + v = 1 → z = u * x + v * y → g z ≤ u * g x + v * g y := by
    intro x y hxy z hz u v hu hv huv hzeq
    have hg₀x : g₀ x ≤ g x := le_add_of_nonneg_right (hg₁_nonneg x)
    have hg₀y : g₀ y ≤ g y := le_add_of_nonneg_right (hg₁_nonneg y)
    by_cases hzI : z ∈ I
    · obtain ⟨a', ha'cc, ha'end, ha'oo⟩ :=
        exists_left_zero_or_endpoint hg₁.continuous hI_conv hsupp hz.1 hzI
      obtain ⟨nb', hnb'cc, hnb'end, hnb'oo⟩ :=
        exists_left_zero_or_endpoint (hg₁.continuous.comp continuous_neg)
          (hI_conv.neg) (fun t ht ↦ by simpa using hsupp (by simpa using ht))
          (neg_le_neg hz.2) (by simpa using hzI)
      let b' : ℝ := -nb'
      have hb'cc : b' ∈ Set.Icc z y := ⟨by linarith [hnb'cc.2], by linarith [hnb'cc.1]⟩
      have hb'end : b' = y ∨ g₁ b' = 0 := hnb'end.imp (fun h ↦ by linarith) (fun h ↦ by simpa [b']
        using h)
      have hb'oo : ∀ t ∈ Set.Ioo z b', t ∈ I := fun t ht ↦ by
        have := hnb'oo (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩; simpa using this
      have hab' : a' ≤ b' := ha'cc.2.trans hb'cc.1
      have hconv_ab' := convexOn_Icc_of_convexOn_Ioo_of_continuousOn hg_cont.continuousOn
        (hg_convI.subset (fun t ht ↦ by
          rcases lt_trichotomy t z with htz | rfl | hzt
          · exact ha'oo t ⟨ht.1, htz⟩
          · exact hzI
          · exact hb'oo t ⟨hzt, ht.2⟩) (convex_Ioo a' b'))
      rcases eq_or_lt_of_le hab' with heq' | hlt'
      · have hza' : z = a' := le_antisymm (heq' ▸ hb'cc.1) ha'cc.2
        have hzb' : z = b' := hza'.trans heq'
        rcases ha'end with hax | hg₁a'
        · rcases hb'end with hby | hg₁b'
          · rw [hax.symm.trans hza'.symm, hby.symm.trans hzb'.symm]
            exact (show u * g z + v * g z = g z by linear_combination g z * huv).ge
          · calc g z = g₀ z := by simp [g, hzb' ▸ hg₁b']
              _ ≤ u * g₀ x + v * g₀ y := hzeq ▸ hg₀.2 (Set.mem_univ x) (Set.mem_univ y) hu hv huv
              _ ≤ u * g x + v * g y := by nlinarith
        · calc g z = g₀ z := by simp [g, hza' ▸ hg₁a']
            _ ≤ u * g₀ x + v * g₀ y := hzeq ▸ hg₀.2 (Set.mem_univ x) (Set.mem_univ y) hu hv huv
            _ ≤ u * g x + v * g y := by nlinarith
      · have hden : 0 < b' - a' := sub_pos.mpr hlt'
        have hden_xy : 0 < y - x := sub_pos.mpr (lt_of_le_of_lt ha'cc.1 (hlt'.trans_le hb'cc.2))
        let θ₁ := (b' - z) / (b' - a'); let θ₂ := (z - a') / (b' - a')
        let α₁ := (y - a') / (y - x); let α₂ := (a' - x) / (y - x)
        let β₁ := (y - b') / (y - x); let β₂ := (b' - x) / (y - x)
        have hθsum : θ₁ + θ₂ = 1 := by dsimp only [θ₁, θ₂]; field_simp [hden.ne']; ring
        have hαsum : α₁ + α₂ = 1 := by dsimp only [α₁, α₂]; field_simp [hden_xy.ne']; ring
        have hβsum : β₁ + β₂ = 1 := by dsimp only [β₁, β₂]; field_simp [hden_xy.ne']; ring
        have hz_ab : z = θ₁ * a' + θ₂ * b' := by dsimp only [θ₁, θ₂]; field_simp [hden.ne']; ring
        have ha'_xy : a' = α₁ * x + α₂ * y := by dsimp only [α₁, α₂]; field_simp [hden_xy.ne']; ring
        have hb'_xy : b' = β₁ * x + β₂ * y := by dsimp only [β₁, β₂]; field_simp [hden_xy.ne']; ring
        have hga'_le : g a' ≤ α₁ * g x + α₂ * g y := by
          rcases ha'end with ha'x | hg₁a'
          · rw [ha'x]; dsimp only [α₁, α₂]; rw [ha'x, div_self hden_xy.ne', sub_self, zero_div]
            ring_nf; exact le_rfl
          · have hα₁ : 0 ≤ α₁ := div_nonneg (sub_nonneg.mpr (ha'cc.2.trans (hb'cc.1.trans
            hb'cc.2))) hden_xy.le
            have hα₂ : 0 ≤ α₂ := div_nonneg (sub_nonneg.mpr ha'cc.1) hden_xy.le
            calc g a' = g₀ a' := by simp [g, hg₁a']
              _ ≤ α₁ * g₀ x + α₂
                * g₀ y := ha'_xy ▸ hg₀.2 (Set.mem_univ x) (Set.mem_univ y) hα₁ hα₂ hαsum
              _ ≤ α₁ * g x + α₂ * g y := by nlinarith
        have hgb'_le : g b' ≤ β₁ * g x + β₂ * g y := by
          rcases hb'end with hb'y | hg₁b'
          · rw [hb'y]; dsimp only [β₁, β₂]; rw [hb'y, sub_self, zero_div, div_self hden_xy.ne']
            ring_nf; exact le_rfl
          · have hβ₁ : 0 ≤ β₁ := div_nonneg (sub_nonneg.mpr hb'cc.2) hden_xy.le
            have hβ₂ : 0 ≤ β₂ := div_nonneg (sub_nonneg.mpr (ha'cc.1.trans (ha'cc.2.trans
              hb'cc.1))) hden_xy.le
            calc g b' = g₀ b' := by simp [g, hg₁b']
              _ ≤ β₁ * g₀ x + β₂
                * g₀ y := hb'_xy ▸ hg₀.2 (Set.mem_univ x) (Set.mem_univ y) hβ₁ hβ₂ hβsum
              _ ≤ β₁ * g x + β₂ * g y := by nlinarith
        have hcomb_sum : (θ₁ * α₁ + θ₂ * β₁) + (θ₁ * α₂ + θ₂ * β₂) = 1 := by
          dsimp only [θ₁, θ₂, α₁, α₂, β₁, β₂]; field_simp [hden.ne', hden_xy.ne']; ring
        have hcomb_eq : (θ₁ * α₁ + θ₂ * β₁) * x + (θ₁ * α₂ + θ₂ * β₂) * y = u * x + v * y := by
          rw [← hzeq]; dsimp only [θ₁, θ₂, α₁, α₂, β₁, β₂]; field_simp [hden.ne', hden_xy.ne']; ring
        have hcomb_x : θ₁ * α₁ + θ₂ * β₁ = u := sub_eq_zero.mp ((mul_eq_zero.mp
          (show (θ₁ * α₁ + θ₂ * β₁ - u) * (x - y) = 0 by
            linear_combination hcomb_eq - y * hcomb_sum + y * huv)).resolve_right (by linarith))
        have hcomb_y : θ₁ * α₂ + θ₂ * β₂ = v := by linear_combination hcomb_sum - huv - hcomb_x
        have hθ₁ : 0 ≤ θ₁ := div_nonneg (sub_nonneg.mpr hb'cc.1) hden.le
        have hθ₂ : 0 ≤ θ₂ := div_nonneg (sub_nonneg.mpr ha'cc.2) hden.le
        calc g z ≤ θ₁ * g a' + θ₂ * g b' := hz_ab ▸ hconv_ab'.2 (Set.left_mem_Icc.mpr hlt'.le)
              (Set.right_mem_Icc.mpr hlt'.le) hθ₁ hθ₂ hθsum
          _ ≤ θ₁ * (α₁ * g x + α₂ * g y) + θ₂ * (β₁ * g x + β₂ * g y) := by nlinarith
          _ = u * g x + v * g y := by linear_combination g x * hcomb_x + g y * hcomb_y
    · calc g z = g₀ z := by simp [g, Function.notMem_support.mp fun hm ↦ hzI (hsupp hm)]
        _ ≤ u * g₀ x + v * g₀ y := hzeq ▸ hg₀.2 (Set.mem_univ x) (Set.mem_univ y) hu hv huv
        _ ≤ u * g x + v * g y := by nlinarith
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · have hmem : u * x + v * y ∈ Set.Icc x y :=
      ⟨by have := mul_le_mul_of_nonneg_left hxy hv
          calc x = (u + v) * x := by rw [huv, one_mul]
            _ = u * x + v * x := add_mul u v x
            _ ≤ u * x + v * y := by linarith,
       by have := mul_le_mul_of_nonneg_left hxy hu
          calc u * x + v * y ≤ u * y + v * y := by linarith
            _ = (u + v) * y := (add_mul u v y).symm
            _ = y := by rw [huv, one_mul]⟩
    exact hseg x y hxy (u * x + v * y) hmem u v hu hv huv rfl
  · rw [add_comm (u * g x), add_comm (u * x)]
    have hmem : v * y + u * x ∈ Set.Icc y x :=
      ⟨by have := mul_le_mul_of_nonneg_left hyx hu
          calc y = (v + u) * y := by rw [add_comm v u, huv, one_mul]
            _ = v * y + u * y := add_mul v u y
            _ ≤ v * y + u * x := by linarith,
       by have := mul_le_mul_of_nonneg_left hyx hv
          calc v * y + u * x ≤ v * x + u * x := by linarith
            _ = (v + u) * x := (add_mul v u x).symm
            _ = x := by rw [add_comm v u, huv, one_mul]⟩
    exact hseg y x hyx (v * y + u * x) hmem v u hv hu (by linarith) rfl

private lemma convexOn_univ_comp_mul_const {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun t ↦ f (c * t)) :=
  ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ by
    dsimp only; simp only [smul_eq_mul]
    rw [show c * (u * x + v * y) = u * (c * x) + v * (c * y) by ring]
    exact hf.2 (Set.mem_univ _) (Set.mem_univ _) hu hv huv⟩

private lemma isCompact_unitSphere_fin {m : ℕ} :
    IsCompact {x : Fin m → ℝ | dotProduct x x = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const)
    (isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx ↦ ?_⟩)
  rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i
  have hsq : x i ^ 2 ≤ dotProduct x x := by
    simpa [sq, dotProduct] using
      Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (x k)) (Finset.mem_univ i)
  rw [hx] at hsq; rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (x i), sq_abs (x i)]

/-- **Theorem A.1**: Let $RW$ be the rank-one convex envelope of $W$, and
suppose $RW(\mathbf{F}_0) < W(\mathbf{F}_0)$ with both $W$ and $RW$ of class $C^2$ near
$\mathbf{F}_0$. Then the acoustic tensor $\mathbf{A}_0(\mathbf{n})$ of $RW$ at $\mathbf{F}_0$ is
degenerate ($\det \mathbf{A}_0(\mathbf{n}) = 0$) for some unit direction $\mathbf{n}$. -/
theorem exists_unit_det_acousticTensor_eq_zero_of_lt {m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    {W RW : Matrix (Fin m) (Fin d) ℝ → ℝ} {F₀ : Matrix (Fin m) (Fin d) ℝ}
    (hle : ∀ F, RW F ≤ W F) (hlt : RW F₀ < W F₀)
    (hr1 : Matrix.IsRankOneConvex RW)
    (hRW_max : ∀ T : Matrix (Fin m) (Fin d) ℝ → ℝ,
      Matrix.IsRankOneConvex T → (∀ F, T F ≤ W F) → T F₀ ≤ RW F₀)
    (hW : ContDiffAt ℝ 2 W F₀) (hRW : ContDiffAt ℝ 2 RW F₀) :
    ∃ n : Fin d → ℝ, dotProduct n n = 1 ∧ (acousticTensor RW F₀ n).det = 0 := by
  by_contra! hdet
  let Sn : Set (Fin d → ℝ) := {n | dotProduct n n = 1}
  let Sa : Set (Fin m → ℝ) := {a | dotProduct a a = 1}
  have hSn_ne : Sn.Nonempty := ⟨Pi.single ⟨0, hd⟩ 1, by simp [Sn]⟩
  have hSa_ne : Sa.Nonempty := ⟨Pi.single ⟨0, hm⟩ 1, by simp [Sa]⟩
  have hpos_unit : ∀ p ∈ Sn ×ˢ Sa, 0 < dotProduct (acousticTensor RW F₀ p.1 *ᵥ p.2) p.2 := by
    rintro ⟨n, a⟩ ⟨hn, ha⟩
    simp only [Sn, Sa, Set.mem_ofPred_eq] at hn ha
    refine lt_of_le_of_ne (dotProduct_acousticTensor_nonneg_of_isRankOneConvex hr1 hRW n a)
      fun h0 ↦ hdet n hn (det_eq_zero_of_isSymm_of_psd_of_dotProduct_eq_zero
        (isSymm_acousticTensor hRW n) (dotProduct_acousticTensor_nonneg_of_isRankOneConvex hr1 hRW
          n)
        (fun hzero ↦ by dsimp only at hzero; rw [hzero,
          dotProduct_zero] at ha; exact zero_ne_one ha)
        h0.symm)
  have hD₁₀ : DifferentiableAt ℝ (fderiv ℝ RW) F₀ :=
    (hRW.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hvec_cont : Continuous fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ Matrix.vecMulVec p.2 p.1 :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by simp only [Matrix.vecMulVec_apply]; fun_prop
  have hcont_F₀ : Continuous fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦
      dotProduct (acousticTensor RW F₀ p.1 *ᵥ p.2) p.2 := by
    rw [show (fun p : (Fin d → ℝ) × (Fin m
      → ℝ) ↦ dotProduct (acousticTensor RW F₀ p.1 *ᵥ p.2) p.2) =
        fun p ↦ fderiv ℝ (fderiv ℝ RW) F₀ (Matrix.vecMulVec p.2 p.1) (Matrix.vecMulVec p.2 p.1)
      from funext fun p ↦ dotProduct_acousticTensor_mulVec hD₁₀ p.1 p.2 p.2]
    exact (fderiv ℝ (fderiv ℝ RW) F₀).isBoundedBilinearMap.continuous.comp (hvec_cont.prodMk
      hvec_cont)
  obtain ⟨⟨n₀, a₀⟩, hp₀, hmin⟩ :=
    (isCompact_unitSphere_fin.prod isCompact_unitSphere_fin).exists_isMinOn
      (hSn_ne.prod hSa_ne) hcont_F₀.continuousOn
  let α : ℝ := dotProduct (acousticTensor RW F₀ n₀ *ᵥ a₀) a₀
  have hα : 0 < α := hpos_unit ⟨n₀, a₀⟩ hp₀
  obtain ⟨u₁, hu₁_nhds, hu₁_c2⟩ := hRW.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hu₁_nhds
  have hr₁_c2 : ContDiffOn ℝ 2 RW (Metric.ball F₀ r₁) := hu₁_c2.mono hr₁_sub
  have hD₂_ball : ContinuousOn (fderiv ℝ (fderiv ℝ RW)) (Metric.ball F₀ r₁) := fun F hF ↦
    (((hr₁_c2.contDiffAt (Metric.isOpen_ball.mem_nhds hF)).fderiv_right
      (m := 1) le_rfl).fderiv_right (m := 0) le_rfl).continuousAt.continuousWithinAt
  let U : Set (Matrix (Fin m) (Fin d) ℝ × ((Fin d → ℝ) × (Fin m → ℝ))) :=
    (Metric.ball F₀ r₁ ×ˢ Set.univ) ∩
      {q | α / 2 < fderiv ℝ (fderiv ℝ RW) q.1 (Matrix.vecMulVec q.2.2 q.2.1)
        (Matrix.vecMulVec q.2.2 q.2.1)}
  have hmat_basis : ∀ M : Matrix (Fin m) (Fin d) ℝ,
      M = ∑ i : Fin m, ∑ j : Fin d, M i j • Matrix.single i j (1 : ℝ) := fun M ↦ by
    ext a b
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq']
  have hU_open : IsOpen U := by
    dsimp only [U]
    have hbasis_cont : ∀ i k : Fin m, ∀ j l : Fin d,
        ContinuousOn (fun q : Matrix (Fin m) (Fin d) ℝ × ((Fin d → ℝ) × (Fin m → ℝ)) ↦
          (q.2.2 i * q.2.1 j) * (q.2.2 k * q.2.1 l) *
            fderiv ℝ (fderiv ℝ RW) q.1 (Matrix.single i j 1) (Matrix.single k l 1))
          (Metric.ball F₀ r₁ ×ˢ Set.univ) := fun i k j l ↦ by
      have heval : Continuous (fun L : Matrix (Fin m) (Fin d) ℝ →L[ℝ]
          (Matrix (Fin m) (Fin d) ℝ →L[ℝ] ℝ) ↦
          L (Matrix.single i j 1) (Matrix.single k l 1)) :=
        (continuous_eval_const (Matrix.single k l 1)).comp
          (continuous_eval_const (Matrix.single i j 1))
      have h1 : ContinuousOn (fun q : Matrix (Fin m) (Fin d) ℝ × ((Fin d → ℝ) × (Fin m → ℝ)) ↦
          (q.2.2 i * q.2.1 j) * (q.2.2 k * q.2.1 l)) (Metric.ball F₀ r₁ ×ˢ Set.univ) := by
        fun_prop
      exact h1.mul (heval.comp_continuousOn
        (hD₂_ball.comp continuousOn_fst fun _ hq ↦ (Set.mem_prod.mp hq).1))
    have hsum_cont : ContinuousOn (fun q : Matrix (Fin m) (Fin d) ℝ × ((Fin d → ℝ) × (Fin m → ℝ)) ↦
        ∑ i : Fin m, ∑ j : Fin d, ∑ k : Fin m, ∑ l : Fin d,
          (q.2.2 i * q.2.1 j) * (q.2.2 k * q.2.1 l) *
            fderiv ℝ (fderiv ℝ RW) q.1 (Matrix.single i j 1) (Matrix.single k l 1))
        (Metric.ball F₀ r₁ ×ˢ Set.univ) := by
      have hfin : ∀ {ι : Type} (s : Finset ι)
          (g : ι → Matrix (Fin m) (Fin d) ℝ × ((Fin d → ℝ) × (Fin m → ℝ)) → ℝ),
          (∀ i ∈ s, ContinuousOn (g i) (Metric.ball F₀ r₁ ×ˢ Set.univ)) →
          ContinuousOn (fun q ↦ ∑ i ∈ s, g i q) (Metric.ball F₀ r₁ ×ˢ Set.univ) := by
        intro ι s g hg
        induction s using Finset.cons_induction_on with
        | empty => simpa using continuousOn_const
        | cons a s ha ih =>
          simp only [Finset.sum_cons]
          exact (hg a (Finset.mem_cons_self _ _)).add
            (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))
      exact hfin (Finset.univ : Finset (Fin m)) _ fun i _ ↦
        hfin (Finset.univ : Finset (Fin d)) _ fun j _ ↦
          hfin (Finset.univ : Finset (Fin m)) _ fun k _ ↦
            hfin (Finset.univ : Finset (Fin d)) _ fun l _ ↦ hbasis_cont i k j l
    have heq_fn : (fun q : Matrix (Fin m) (Fin d) ℝ × ((Fin d → ℝ) × (Fin m → ℝ)) ↦
        fderiv ℝ (fderiv ℝ RW) q.1 (Matrix.vecMulVec q.2.2 q.2.1)
          (Matrix.vecMulVec q.2.2 q.2.1)) =
        fun q ↦ ∑ i : Fin m, ∑ j : Fin d, ∑ k : Fin m, ∑ l : Fin d,
          (q.2.2 i * q.2.1 j) * (q.2.2 k * q.2.1 l) *
            fderiv ℝ (fderiv ℝ RW) q.1 (Matrix.single i j 1) (Matrix.single k l 1) := by
      ext q
      conv_lhs =>
        rw [hmat_basis (Matrix.vecMulVec q.2.2 q.2.1), map_sum]
        simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
          smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]; arg 2; ext i; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext i; arg 2; ext l; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hset : (Metric.ball F₀ r₁ ×ˢ Set.univ) ∩
        {q : Matrix (Fin m) (Fin d) ℝ × ((Fin d → ℝ) × (Fin m → ℝ)) |
          α / 2 < fderiv ℝ (fderiv ℝ RW) q.1 (Matrix.vecMulVec q.2.2 q.2.1)
            (Matrix.vecMulVec q.2.2 q.2.1)} =
        (Metric.ball F₀ r₁ ×ˢ Set.univ) ∩
          ((fun q : Matrix (Fin m) (Fin d) ℝ × ((Fin d → ℝ) × (Fin m → ℝ)) ↦
            fderiv ℝ (fderiv ℝ RW) q.1 (Matrix.vecMulVec q.2.2 q.2.1)
              (Matrix.vecMulVec q.2.2 q.2.1)) ⁻¹' Set.Ioi (α / 2)) := rfl
    rw [hset, heq_fn]
    exact hsum_cont.isOpen_inter_preimage (Metric.isOpen_ball.prod isOpen_univ) isOpen_Ioi
  have hsubU : ({F₀} : Set (Matrix (Fin m) (Fin d) ℝ)) ×ˢ (Sn ×ˢ Sa) ⊆ U := by
    rintro ⟨F, p⟩ ⟨hF, hp⟩; rw [Set.mem_singleton_iff] at hF; subst hF
    refine ⟨⟨Metric.mem_ball_self hr₁_pos, Set.mem_univ p⟩, ?_⟩
    have hmin_p : α ≤ dotProduct (acousticTensor RW F p.1 *ᵥ p.2) p.2 := hmin hp
    rw [Set.mem_ofPred_eq, ← dotProduct_acousticTensor_mulVec hD₁₀ p.1 p.2 p.2]; linarith
  obtain ⟨V, W', hV_open, _, hF₀V, hW'_sub, hVW'_U⟩ :=
    generalized_tube_lemma isCompact_singleton
      (isCompact_unitSphere_fin.prod isCompact_unitSphere_fin) hU_open hsubU
  obtain ⟨r₂, hr₂_pos, hr₂_V⟩ := Metric.isOpen_iff.mp hV_open F₀ (hF₀V rfl)
  let β : ℝ := (W F₀ - RW F₀) / 2
  have hβ : 0 < β := half_pos (sub_pos.mpr hlt)
  obtain ⟨r₃, hr₃_pos, hr₃_β⟩ :=
    Metric.continuousAt_iff.mp (hW.continuousAt.sub hRW.continuousAt) β hβ
  let δ : ℝ := min r₁ (min r₂ r₃)
  have hδ : 0 < δ := lt_min hr₁_pos (lt_min hr₂_pos hr₃_pos)
  have hball_c2 : ContDiffOn ℝ 2 RW (Metric.ball F₀ δ) :=
    hr₁_c2.mono (Metric.ball_subset_ball (min_le_left _ _))
  have hball_coer : ∀ F ∈ Metric.ball F₀ δ, ∀ n ∈ Sn, ∀ a ∈ Sa,
      α / 2 ≤ dotProduct (acousticTensor RW F n *ᵥ a) a := fun F hF n hn a ha ↦ by
    have hmemU := hVW'_U (Set.mk_mem_prod (hr₂_V (Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_left _ _)) hF)) (hW'_sub (Set.mk_mem_prod hn ha)))
    have hF_diff : DifferentiableAt ℝ (fderiv ℝ RW) F :=
      ((hball_c2.contDiffAt (Metric.isOpen_ball.mem_nhds hF)).fderiv_right
        (m := 1) le_rfl).differentiableAt one_ne_zero
    rw [dotProduct_acousticTensor_mulVec hF_diff n a a]; exact le_of_lt hmemU.2
  have hball_gap : ∀ F ∈ Metric.ball F₀ δ, β ≤ W F - RW F := fun F hF ↦ by
    have hdist := hr₃_β (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hF)
    have hβ_eq : W F₀ - RW F₀ = 2 * β := by dsimp only [β]; ring
    rw [Real.dist_eq, Pi.sub_apply, Pi.sub_apply, abs_lt] at hdist; linarith
  let b : ContDiffBump (0 : Matrix (Fin m) (Fin d) ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : Matrix (Fin m) (Fin d) ℝ → ℝ := b
  have hφ_c2 : ContDiff ℝ 2 φ := b.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
  have hφ_D2_cont : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    continuous_iff_continuousAt.mpr fun X ↦
      (((hφ_c2.contDiffOn.contDiffAt Filter.univ_mem).fderiv_right (m := 1) le_rfl).fderiv_right
        (m := 0) le_rfl).continuousAt
  have hφ_eval_cont : Continuous (fun t : Matrix (Fin m) (Fin d) ℝ ×
      (Matrix (Fin m) (Fin d) ℝ × Matrix (Fin m) (Fin d) ℝ) ↦
      fderiv ℝ (fderiv ℝ φ) t.1 t.2.1 t.2.2) := by
    have heq_t : (fun t : Matrix (Fin m) (Fin d) ℝ ×
        (Matrix (Fin m) (Fin d) ℝ × Matrix (Fin m) (Fin d) ℝ) ↦
        fderiv ℝ (fderiv ℝ φ) t.1 t.2.1 t.2.2) =
        fun t ↦ ∑ i : Fin m, ∑ j : Fin d, ∑ k : Fin m, ∑ l : Fin d,
          (t.2.1 i j * t.2.2 k l) *
            fderiv ℝ (fderiv ℝ φ) t.1 (Matrix.single i j 1) (Matrix.single k l 1) := by
      ext t
      conv_lhs =>
        rw [hmat_basis t.2.1, hmat_basis t.2.2, map_sum]
        simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
          smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]; arg 2; ext i; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext i; arg 2; ext l; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [heq_t]
    have hfin : ∀ {ι : Type} (s : Finset ι)
        (g : ι → Matrix (Fin m) (Fin d) ℝ ×
          (Matrix (Fin m) (Fin d) ℝ × Matrix (Fin m) (Fin d) ℝ) → ℝ),
        (∀ i ∈ s, Continuous (g i)) → Continuous (fun t ↦ ∑ i ∈ s, g i t) := by
      intro ι s g hg
      induction s using Finset.cons_induction_on with
      | empty => simpa using continuous_const
      | cons a s ha ih =>
        simp only [Finset.sum_cons]
        exact (hg a (Finset.mem_cons_self _ _)).add (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))
    refine hfin (Finset.univ : Finset (Fin m)) _ fun i _ ↦
      hfin (Finset.univ : Finset (Fin d)) _ fun j _ ↦
        hfin (Finset.univ : Finset (Fin m)) _ fun k _ ↦
          hfin (Finset.univ : Finset (Fin d)) _ fun l _ ↦ ?_
    have heval : Continuous (fun L : Matrix (Fin m) (Fin d) ℝ →L[ℝ]
        (Matrix (Fin m) (Fin d) ℝ →L[ℝ] ℝ) ↦
        L (Matrix.single i j 1) (Matrix.single k l 1)) :=
      (continuous_eval_const (Matrix.single k l 1)).comp
        (continuous_eval_const (Matrix.single i j 1))
    exact (by fun_prop : Continuous fun t : Matrix (Fin m) (Fin d) ℝ ×
      (Matrix (Fin m) (Fin d) ℝ × Matrix (Fin m) (Fin d) ℝ) ↦
      t.2.1 i j * t.2.2 k l).mul (heval.comp (hφ_D2_cont.comp continuous_fst))
  let B₁ : Set (Matrix (Fin m) (Fin d) ℝ) := Metric.closedBall 0 1
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (0 : Matrix (Fin m) (Fin d) ℝ) 1).prod
      ((isCompact_closedBall (0 : Matrix (Fin m) (Fin d) ℝ) 1).prod
        (isCompact_closedBall (0 : Matrix (Fin m) (Fin d) ℝ) 1))
      |>.exists_bound_of_continuousOn hφ_eval_cont.continuousOn
  let Cφ : ℝ := max M₀ 0
  have hCφ_bound : ∀ X U V : Matrix (Fin m) (Fin d) ℝ,
      U ∈ B₁ → V ∈ B₁ → |fderiv ℝ (fderiv ℝ φ) X U V| ≤ Cφ := fun X U V hU hV ↦ by
    by_cases hX : X ∈ B₁
    · exact (Real.norm_eq_abs _ ▸ hM₀ ⟨X, U, V⟩ ⟨hX, hU, hV⟩).trans (le_max_left _ _)
    · rw [show B₁ = Metric.closedBall 0 1 from rfl, Metric.mem_closedBall,
        dist_zero_right, not_le] at hX
      have hev0 : φ =ᶠ[𝓝 X] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hX] with Y hY
        exact b.zero_of_le_dist (by simpa [dist_zero_right] using (le_of_lt hY))
      have hfd1 : fderiv ℝ φ =ᶠ[𝓝 X] 0 := by
        filter_upwards [hev0.eventuallyEq_nhds] with Y hY; rw [hY.fderiv_eq]; simp
      rw [show fderiv ℝ (fderiv ℝ φ) X = 0 by rw [hfd1.fderiv_eq]; simp]
      simp [Cφ]
  let ε₀ : ℝ := min (β / 2) (min ((min 1 δ) ^ 4 / 2) ((α / (4 * (Cφ + 1))) ^ 2 / 2))
  have hε₀ : 0 < ε₀ := lt_min (half_pos hβ) (lt_min (half_pos (pow_pos (lt_min zero_lt_one hδ) 4))
    (half_pos (sq_pos_of_pos (div_pos hα (by linarith [le_max_right M₀ (0 : ℝ)])))))
  let r : ℝ := ε₀ ^ (1 / 4 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hε₀ _
  have hr_lt_δ : r < δ := by
    have h1 : ε₀ < (min 1 δ) ^ 4 :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt
        (half_lt_self (pow_pos (lt_min zero_lt_one hδ) 4))
    have h2 : r < min 1 δ := by
      rw [← Real.rpow_lt_rpow_iff hr_pos.le (lt_min zero_lt_one hδ).le (by norm_num : (0 : ℝ) < 4)]
      dsimp only [r]
      have h4 : (ε₀ ^ (1 / 4 : ℝ)) ^ (4 : ℝ) = ε₀ := by
        rw [← Real.rpow_mul hε₀.le]; norm_num
      convert h4.symm ▸ h1 using 2; norm_cast
    exact h2.trans_le (min_le_right _ _)
  have hε_r2_bound : ε₀ * r⁻¹ ^ 2 * Cφ ≤ α / 4 := by
    have hr_sq : r ^ 2 = ε₀ ^ (1 / 2 : ℝ) := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε₀.le]; norm_num
    have hε_div : ε₀ * r⁻¹ ^ 2 = ε₀ ^ (1 / 2 : ℝ) := by
      rw [inv_pow, hr_sq]
      calc ε₀ * (ε₀ ^ (1 / 2 : ℝ))⁻¹
          = (ε₀ ^ (1 / 2 : ℝ) * ε₀ ^ (1 / 2 : ℝ)) * (ε₀ ^ (1 / 2 : ℝ))⁻¹ := by
              congr 1; rw [← Real.rpow_add hε₀]; norm_num
        _ = ε₀ ^ (1 / 2 : ℝ) :=
              mul_inv_cancel_right₀ (Real.rpow_pos_of_pos hε₀ (1 / 2 : ℝ)).ne' _
    have hε_lt_sq : ε₀ < (α / (4 * (Cφ + 1))) ^ 2 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
        (half_lt_self (sq_pos_of_pos (div_pos hα (by linarith [le_max_right M₀ (0 : ℝ)]))))
    have hhalf_lt : ε₀ ^ (1 / 2 : ℝ) < α / (4 * (Cφ + 1)) := by
      rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg hε₀.le _)
        (div_nonneg hα.le (by linarith [le_max_right M₀ (0 : ℝ)])) (by norm_num : (0 : ℝ) < 2)]
      have h2 : (ε₀ ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = ε₀ := by
        rw [← Real.rpow_mul hε₀.le]; norm_num
      convert h2.symm ▸ hε_lt_sq using 2; norm_cast
    rw [hε_div]
    have hCφ1 : 0 < Cφ + 1 := by linarith [le_max_right M₀ (0 : ℝ)]
    have hmul : ε₀ ^ (1 / 2 : ℝ) * (4 * (Cφ + 1)) ≤ α :=
      (le_div_iff₀ (by linarith)).mp hhalf_lt.le
    nlinarith [Real.rpow_nonneg hε₀.le (1 / 2 : ℝ), le_max_right M₀ (0 : ℝ)]
  let ψ : Matrix (Fin m) (Fin d) ℝ → ℝ := fun F ↦ ε₀ * φ (r⁻¹ • (F - F₀))
  let T : Matrix (Fin m) (Fin d) ℝ → ℝ := fun F ↦ RW F + ψ F
  have hT_le_W : ∀ F, T F ≤ W F := fun F ↦ by
    by_cases hF : F ∈ Metric.ball F₀ δ
    · have := mul_le_mul_of_nonneg_left (b.le_one (x := r⁻¹ • (F - F₀))) hε₀.le
      have : ε₀ ≤ β / 2 := min_le_left _ _
      linarith [hball_gap F hF]
    · have hnorm_ge : δ ≤ ‖F - F₀‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hF
      have hscaled_ge : 1 ≤ dist (r⁻¹ • (F - F₀)) 0 := by
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
          ← div_eq_inv_mul, one_le_div hr_pos]
        exact hr_lt_δ.le.trans hnorm_ge
      dsimp only [T, ψ, φ]; rw [b.zero_of_le_dist (by simpa using hscaled_ge), mul_zero, add_zero]
      exact hle F
  have hψ_c2 : ContDiff ℝ 2 ψ :=
    contDiff_const.mul (hφ_c2.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹))
  have hT_r1 : Matrix.IsRankOneConvex T := by
    rw [Matrix.isRankOneConvex_iff_vecMulVec]; intro A a b_vec
    by_cases ha0 : a = 0
    · subst ha0; simpa [T, ψ] using convexOn_const (T A) convex_univ
    by_cases hb0 : b_vec = 0
    · subst hb0
      have h0 : Matrix.vecMulVec a (0 : Fin d → ℝ) = 0 := by ext; simp [Matrix.vecMulVec_apply]
      simpa [T, ψ, h0] using convexOn_const (T A) convex_univ
    let na := Real.sqrt (dotProduct a a); let nb := Real.sqrt (dotProduct b_vec b_vec)
    have ⟨i₀, hi₀⟩ : ∃ i, a i ≠ 0 := by by_contra h; push Not at h; exact ha0 (funext h)
    have ⟨j₀, hj₀⟩ : ∃ j, b_vec j ≠ 0 := by by_contra h; push Not at h; exact hb0 (funext h)
    have ha_dot_pos : 0 < dotProduct a a :=
      Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have hb_dot_pos : 0 < dotProduct b_vec b_vec :=
      Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hj₀⟩
    have hna_pos : 0 < na := Real.sqrt_pos.mpr ha_dot_pos
    have hnb_pos : 0 < nb := Real.sqrt_pos.mpr hb_dot_pos
    let a' : Fin m → ℝ := na⁻¹ • a; let n' : Fin d → ℝ := nb⁻¹ • b_vec
    have ha'_unit : a' ∈ Sa := by
      simp only [Sa, Set.mem_ofPred_eq, a', dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [show na⁻¹ * (na⁻¹ * dotProduct a a) = (na ^ 2)⁻¹ * dotProduct a a by ring,
        Real.sq_sqrt ha_dot_pos.le, inv_mul_cancel₀ ha_dot_pos.ne']
    have hn'_unit : n' ∈ Sn := by
      simp only [Sn, Set.mem_ofPred_eq, n', dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [show nb⁻¹ * (nb⁻¹ * dotProduct b_vec b_vec) = (nb ^ 2)⁻¹ * dotProduct b_vec b_vec by ring,
        Real.sq_sqrt hb_dot_pos.le, inv_mul_cancel₀ hb_dot_pos.ne']
    let H : Matrix (Fin m) (Fin d) ℝ := Matrix.vecMulVec a' n'
    have hH_norm : ‖H‖ ≤ 1 := by
      rw [Matrix.norm_le_iff zero_le_one]; intro i j
      have ha_le : |a' i| ≤ 1 := by
        have h1 : a' i ^ 2 ≤ dotProduct a' a' := by
          simpa [sq, dotProduct] using Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (a' k))
            (Finset.mem_univ i)
        rw [ha'_unit] at h1; nlinarith [abs_nonneg (a' i), sq_abs (a' i)]
      have hn_le : |n' j| ≤ 1 := by
        have h1 : n' j ^ 2 ≤ dotProduct n' n' := by
          simpa [sq, dotProduct] using Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (n' k))
            (Finset.mem_univ j)
        rw [hn'_unit] at h1; nlinarith [abs_nonneg (n' j), sq_abs (n' j)]
      simp only [H, Matrix.vecMulVec_apply, Real.norm_eq_abs, abs_mul]
      nlinarith [abs_nonneg (a' i), abs_nonneg (n' j)]
    have hline_eq : ∀ t : ℝ, A + t • Matrix.vecMulVec a b_vec = A + (na * nb * t) • H := fun t ↦ by
      congr 1; ext i j
      simp only [H, a', n', Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hna_pos.ne', hnb_pos.ne']
    let g₀ : ℝ → ℝ := fun s ↦ RW (A + s • H)
    let g₁ : ℝ → ℝ := fun s ↦ ψ (A + s • H)
    let I : Set ℝ := {s : ℝ | A + s • H ∈ Metric.ball F₀ δ}
    have hI_open : IsOpen I := Metric.isOpen_ball.preimage (by fun_prop)
    have hI_conv : Convex ℝ I := fun s₁ hs₁ s₂ hs₂ u v hu hv huv ↦ by
      simp only [I, Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm, smul_eq_mul] at hs₁ hs₂ ⊢
      have hsplit : A + (u * s₁ + v * s₂) • H - F₀ =
          u • (A + s₁ • H - F₀) + v • (A + s₂ • H - F₀) := by
        calc A + (u * s₁ + v * s₂) • H - F₀
            = (u + v) • A + (u * s₁ + v * s₂) • H - (u + v) • F₀ := by rw [huv, one_smul, one_smul]
          _ = u • (A + s₁ • H - F₀) + v • (A + s₂ • H - F₀) := by
            simp only [add_smul, smul_add, smul_sub, mul_smul]; abel
      rw [hsplit]
      calc ‖u • (A + s₁ • H - F₀) + v • (A + s₂ • H - F₀)‖
          ≤ u * ‖A + s₁ • H - F₀‖ + v * ‖A + s₂ • H - F₀‖ := by
            simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu, abs_of_nonneg hv] using
              norm_add_le (u • (A + s₁ • H - F₀)) (v • (A + s₂ • H - F₀))
        _ < u * δ + v * δ := by
          rcases eq_or_lt_of_le hu with rfl | _
          · simp only [zero_add] at huv; subst huv; linarith
          · rcases eq_or_lt_of_le hv with rfl | _
            · simp only [add_zero] at huv; subst huv; linarith
            · nlinarith
        _ = δ := by linear_combination δ * huv
    have hsupp : Function.support g₁ ⊆ I := fun s hs ↦ by
      rw [Function.mem_support] at hs; by_contra hsI
      have hnorm_ge : δ ≤ ‖A + s • H - F₀‖ := by simpa [I, Metric.mem_ball, dist_eq_norm] using hsI
      have hscaled_ge : 1 ≤ dist (r⁻¹ • (A + s • H - F₀)) 0 := by
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
          ← div_eq_inv_mul, one_le_div hr_pos]
        exact hr_lt_δ.le.trans hnorm_ge
      apply hs; dsimp only [g₁, ψ, φ]
      rw [b.zero_of_le_dist (by simpa using hscaled_ge), mul_zero]
    have hg₁_c2 : ContDiff ℝ 2 g₁ :=
      hψ_c2.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hg₀_c2 : ContDiffOn ℝ 2 g₀ I :=
      hball_c2.comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn fun _ hs ↦ hs
    have hderiv2_I : ∀ s ∈ I, 0 ≤ deriv (deriv (fun t : ℝ ↦ g₀ t + g₁ t)) s := fun s hs ↦ by
      have hs_c2 : ContDiffAt ℝ 2 g₀ s := hg₀_c2.contDiffAt (hI_open.mem_nhds hs)
      have hg₁_at : ContDiffAt ℝ 2 g₁ s := hg₁_c2.contDiffOn.contDiffAt Filter.univ_mem
      have hd1_ev :
          deriv (fun t : ℝ ↦ g₀ t + g₁ t) =ᶠ[𝓝 s] fun t : ℝ ↦ deriv g₀ t + deriv g₁ t := by
        filter_upwards [hs_c2.eventually (by simp), hg₁_at.eventually (by simp)] with t ht0 ht1
        exact deriv_add (ht0.differentiableAt two_ne_zero) (ht1.differentiableAt two_ne_zero)
      have hd0_diff : DifferentiableAt ℝ (deriv g₀) s :=
        ((hs_c2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
          (differentiableAt_const (1 : ℝ))
      have hd1_diff : DifferentiableAt ℝ (deriv g₁) s :=
        ((hg₁_at.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
          (differentiableAt_const (1 : ℝ))
      have hd_add_s : deriv (fun t : ℝ ↦ deriv g₀ t + deriv g₁ t) s =
          deriv (deriv g₀) s + deriv (deriv g₁) s := deriv_add hd0_diff hd1_diff
      rw [Filter.EventuallyEq.deriv_eq hd1_ev, hd_add_s]
      have hcomp_d2 : ∀ f : ℝ → ℝ,
          deriv (deriv f) s =
            deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ f (s + u)) t) (0 : ℝ) := fun f ↦ by
        rw [show deriv (fun u : ℝ ↦ f (s + u)) = fun u : ℝ ↦ deriv f (s + u) from
          funext fun u ↦ deriv_comp_const_add f s u, deriv_comp_const_add (deriv f) s (0 : ℝ),
            add_zero]
      have hg₀_d2 : deriv (deriv g₀) s =
          dotProduct (acousticTensor RW (A + s • H) n' *ᵥ a') a' := by
        rw [hcomp_d2 g₀, show (fun t : ℝ ↦ g₀ (s + t)) = fun t : ℝ ↦ RW ((A + s • H) + t • H) from
          funext fun t ↦ by dsimp only [g₀]; congr 1; module,
          dotProduct_acousticTensor_mulVec_self_eq_deriv2
            (hball_c2.contDiffAt (Metric.isOpen_ball.mem_nhds hs))]
      have hg₁_d2 : deriv (deriv g₁) s = fderiv ℝ (fderiv ℝ ψ) (A + s • H) H H := by
        rw [hcomp_d2 g₁, show (fun t : ℝ ↦ g₁ (s + t)) = fun t : ℝ ↦ ψ ((A + s • H) + t • H) from
          funext fun t ↦ by dsimp only [g₁]; congr 1; module,
          deriv2_line_eq_fderiv2 (hψ_c2.contDiffOn.contDiffAt Filter.univ_mem) H]
        rfl
      let X₀ : Matrix (Fin m) (Fin d) ℝ := A + s • H
      have hfd_ψ2 : fderiv ℝ (fderiv ℝ ψ) X₀ H H =
          ε₀ * r⁻¹ ^ 2 * fderiv ℝ (fderiv ℝ φ) (r⁻¹ • (X₀ - F₀)) H H := by
        let Y₀ : Matrix (Fin m) (Fin d) ℝ := r⁻¹ • (X₀ - F₀)
        let k : ℝ → ℝ := fun t ↦ φ (Y₀ + t • H)
        have hk_c2 : ContDiff ℝ 2 k :=
          hφ_c2.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
        have hk_d2 : deriv (deriv k) 0 = fderiv ℝ (fderiv ℝ φ) Y₀ H H :=
          deriv2_line_eq_fderiv2
            (hφ_c2.contDiffOn.contDiffAt (Filter.univ_mem : Set.univ ∈ 𝓝 Y₀)) H
        have hg_eq : (fun t : ℝ ↦ ψ (X₀ + t • H)) = fun t ↦ ε₀ * k (r⁻¹ * t) := by
          ext t; dsimp only [ψ, k, Y₀]
          congr 1; rw [add_sub_right_comm, smul_add, mul_smul]
        have hd1 : deriv (fun t : ℝ ↦ ε₀ * k (r⁻¹ * t)) =
            fun t ↦ (ε₀ * r⁻¹) * deriv k (r⁻¹ * t) := by
          ext t
          have hlin : HasDerivAt (fun u : ℝ ↦ r⁻¹ * u) r⁻¹ t := by
            simpa only [mul_one] using (hasDerivAt_id' t).const_mul r⁻¹
          have h1 : HasDerivAt (fun u : ℝ ↦ k (r⁻¹ * u)) (deriv k (r⁻¹ * t) * r⁻¹) t :=
            ((hk_c2.differentiable two_ne_zero _).hasDerivAt).comp t hlin
          rw [deriv_const_mul _ h1.differentiableAt, h1.deriv]; ring
        have hd2 : deriv (fun t : ℝ ↦ (ε₀ * r⁻¹) * deriv k (r⁻¹ * t)) 0 =
            ε₀ * r⁻¹ ^ 2 * deriv (deriv k) 0 := by
          have hk_at : ContDiffAt ℝ 2 k (r⁻¹ * 0) := hk_c2.contDiffOn.contDiffAt Filter.univ_mem
          have hk1_diff : DifferentiableAt ℝ (deriv k) (r⁻¹ * 0) :=
            ((hk_at.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
              (differentiableAt_const (1 : ℝ))
          have h1 : HasDerivAt (fun u : ℝ ↦ deriv k (r⁻¹ * u))
              (deriv (deriv k) (r⁻¹ * 0) * r⁻¹) 0 :=
            hk1_diff.hasDerivAt.comp (0 : ℝ)
              (by simpa using (hasDerivAt_id' (0 : ℝ)).const_mul r⁻¹)
          rw [deriv_const_mul _ h1.differentiableAt, h1.deriv, mul_zero]; ring
        calc fderiv ℝ (fderiv ℝ ψ) X₀ H H
            = deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ ψ (X₀ + u • H)) t) 0 :=
                (deriv2_line_eq_fderiv2
                  (hψ_c2.contDiffOn.contDiffAt (Filter.univ_mem : Set.univ ∈ 𝓝 X₀)) H).symm
          _ = deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ ε₀ * k (r⁻¹ * u)) t) 0 :=
                congrArg (fun g ↦ deriv (fun t : ℝ ↦ deriv g t) 0) hg_eq
          _ = deriv (fun t : ℝ ↦ (ε₀ * r⁻¹) * deriv k (r⁻¹ * t)) 0 := by
                rw [hd1]
          _ = ε₀ * r⁻¹ ^ 2 * deriv (deriv k) 0 := hd2
          _ = ε₀ * r⁻¹ ^ 2 * fderiv ℝ (fderiv ℝ φ) (r⁻¹ • (X₀ - F₀)) H H := by
                rw [hk_d2]
      have hH_mem : H ∈ B₁ := by simpa [B₁, Metric.mem_closedBall, dist_zero_right] using hH_norm
      have hle1 : |fderiv ℝ (fderiv ℝ φ) (r⁻¹ • (X₀ - F₀)) H H| ≤ Cφ :=
        hCφ_bound (r⁻¹ • (X₀ - F₀)) H H hH_mem hH_mem
      have hψ_fderiv2 : |fderiv ℝ (fderiv ℝ ψ) X₀ H H| ≤ α / 4 := by
        rw [hfd_ψ2, abs_mul, abs_of_nonneg (mul_nonneg hε₀.le (sq_nonneg _))]
        exact (mul_le_mul_of_nonneg_left hle1 (mul_nonneg hε₀.le (sq_nonneg _))).trans hε_r2_bound
      have hcoer_s := hball_coer X₀ hs n' hn'_unit a' ha'_unit
      rw [hg₀_d2, hg₁_d2]; linarith [abs_le.mp hψ_fderiv2]
    exact (convexOn_univ_comp_mul_const
      (convexOn_univ_of_add_nonneg_compactlySupported
        (hr1.convexOn_vecMulVec A a' n') hg₁_c2 (fun _ ↦ mul_nonneg hε₀.le b.nonneg)
        hI_conv hsupp hg₀_c2 hderiv2_I)
      (na * nb)).congr fun t _ ↦ by dsimp only; rw [hline_eq t]
  have hTF₀ : T F₀ = RW F₀ + ε₀ := by
    dsimp only [T, ψ, φ]
    rw [sub_self, smul_zero, b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num)),
      mul_one]
  linarith [hRW_max T hT_r1 hT_le_W]

end AcousticDegeneracy

/-! ### 3. Acoustic Tensor and Determinant for Isotropic Stored Energy (`\eqref{acou}`) -/

section IsotropicAcousticTensor

private lemma trace_vecMulVec {d : ℕ} (a n : Fin d → ℝ) :
    (Matrix.vecMulVec a n).trace = dotProduct a n := by
  simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct]

private lemma frobInner_vecMulVec {m d : ℕ} (a c : Fin m → ℝ) (b e : Fin d → ℝ) :
    Matrix.frobInner (Matrix.vecMulVec a b) (Matrix.vecMulVec c e) =
      dotProduct a c * dotProduct b e := by
  rw [Matrix.frobInner_eq_sum]
  simp only [Matrix.vecMulVec_apply, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma frobInner_one_right_fin {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.frobInner A (1 : Matrix (Fin d) (Fin d) ℝ) = A.trace := by
  rw [Matrix.frobInner_def, Matrix.transpose_one, Matrix.mul_one]

private lemma frobInner_devStrain_devStrain {d : ℕ} (hd : 0 < d) (U V : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.frobInner (devStrain d U) (devStrain d V) =
      Matrix.frobInner (linStrain U) (linStrain V) - U.trace * V.trace / (d : ℝ) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp only [devStrain_def, trace_linStrain, Matrix.frobInner_sub_left, Matrix.frobInner_sub_right,
    Matrix.frobInner_smul_left, Matrix.frobInner_smul_right, frobInner_one_right_fin,
    Matrix.frobInner_comm (1 : Matrix (Fin d) (Fin d) ℝ), Matrix.trace_one, Fintype.card_fin]
  field_simp [hd_ne]; ring

private lemma frobInner_linStrain_vecMulVec {d : ℕ} (a b n : Fin d → ℝ) (hn : dotProduct n n = 1) :
    Matrix.frobInner (linStrain (Matrix.vecMulVec a n)) (linStrain (Matrix.vecMulVec b n)) =
      (1 / 2 : ℝ) * dotProduct a b + (1 / 2 : ℝ) * dotProduct a n * dotProduct b n := by
  have htr : ∀ x y : Fin d → ℝ, (Matrix.vecMulVec x y)ᵀ = Matrix.vecMulVec y x := fun x y ↦ by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  simp only [linStrain_def, Matrix.frobInner_smul_left, Matrix.frobInner_smul_right,
    Matrix.frobInner_add_left, Matrix.frobInner_add_right, htr, frobInner_vecMulVec, hn]
  rw [dotProduct_comm n b]; ring

/-- Explicit formula `\eqref{acou}` for the acoustic tensor of `hadamardLinearizedEnergy d F μ`:
$\mathbf{A}(\mathbf{n}) = (F''(\mathrm{Tr}\,\mathbf{H}) + \frac{d-2}{d}\mu)\,
\mathbf{n} \otimes \mathbf{n} + \mu \mathbf{I}_d$ for any unit vector $\mathbf{n}$. -/
theorem acousticTensor_hadamardLinearizedEnergy {d : ℕ} (hd : 0 < d) {F : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (μ : ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    {n : Fin d → ℝ} (hn : dotProduct n n = 1) :
    acousticTensor (hadamardLinearizedEnergy d F μ) H n =
      (deriv (deriv F) H.trace + ((d - 2 : ℝ) / d) * μ) • Matrix.vecMulVec n n +
        μ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  let pij (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Fin d → ℝ) i)
  let devEntry (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • (pij i j + pij j i) -
      ((if i = j then (1 : ℝ) else 0) / (d : ℝ)) • (∑ k : Fin d, pij k k)
  have hpij : ∀ (i j : Fin d) (M : Matrix (Fin d) (Fin d) ℝ), pij i j M = M i j :=
    fun _ _ _ ↦ rfl
  have hclm_add : ∀ (A B : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ) (X), (A + B) X = A X + B X :=
    fun _ _ _ ↦ rfl
  have hclm_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ) (X),
      (∑ i ∈ s, f i) X = ∑ i ∈ s, f i X := fun s f X ↦ by
    induction s using Finset.cons_induction_on with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, hclm_add, ih, Finset.sum_cons]
  have hdevEntry : ∀ (i j : Fin d) (M : Matrix (Fin d) (Fin d) ℝ),
      devEntry i j M = devStrain d M i j := by
    intro i j M
    rw [devStrain_def, trace_linStrain, linStrain_def]
    simp only [devEntry, sub_apply, smul_apply, add_apply, sum_apply, hpij,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.one_apply, Matrix.trace, Matrix.diag_apply, smul_eq_mul]
    ring
  have htr_c2 : ContDiff ℝ 2 (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.trace) :=
    ContDiff.sum fun i _ ↦ (pij i i).contDiff
  have hsum_fd : ∀ {ι : Type} (s : Finset ι)
      (g : ι → Matrix (Fin d) (Fin d) ℝ → ℝ)
      (g' : ι → Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ) (M : Matrix (Fin d) (Fin d) ℝ),
      (∀ i ∈ s, HasFDerivAt (g i) (g' i) M) →
      HasFDerivAt (fun X ↦ ∑ i ∈ s, g i X) (∑ i ∈ s, g' i) M := by
    intro ι s g g' M hg
    induction s using Finset.cons_induction_on with
    | empty => simpa using hasFDerivAt_const (0 : ℝ) M
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      exact (hg a (Finset.mem_cons_self _ _)).add (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))
  have htr_fd : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      HasFDerivAt (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X.trace) (∑ i : Fin d, pij i i) M := fun M ↦
    hsum_fd Finset.univ (fun i X ↦ X i i) (fun i ↦ pij i i) M fun i _ ↦ (pij i i).hasFDerivAt
  have hW_eq : hadamardLinearizedEnergy d F μ =
      (fun X : Matrix (Fin d) (Fin d) ℝ ↦ F X.trace) +
        (fun X : Matrix (Fin d) (Fin d) ℝ ↦
          μ * ∑ i : Fin d, ∑ j : Fin d, devEntry i j X * devEntry i j X) := by
    ext M
    simp only [Pi.add_apply, hadamardLinearizedEnergy_def, trace_linStrain,
      Matrix.frobInner_eq_sum, hdevEntry]
  have hW_c2 : ContDiff ℝ 2 (hadamardLinearizedEnergy d F μ) := by
    rw [hW_eq]
    refine (hF.comp htr_c2).add (contDiff_const.mul ?_)
    exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      (devEntry i j).contDiff.mul (devEntry i j).contDiff
  have hW_c2_at : ContDiffAt ℝ 2 (hadamardLinearizedEnergy d F μ) H :=
    hW_c2.contDiffOn.contDiffAt Filter.univ_mem
  have hD₁_diff : DifferentiableAt ℝ (fderiv ℝ (hadamardLinearizedEnergy d F μ)) H :=
    (hW_c2_at.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hfderiv1 : ∀ M V : Matrix (Fin d) (Fin d) ℝ,
      fderiv ℝ (hadamardLinearizedEnergy d F μ) M V =
        deriv F M.trace * V.trace + 2 * μ * Matrix.frobInner (devStrain d M) (devStrain d V) := by
    intro M V
    have h1 : HasFDerivAt (fun X : Matrix (Fin d) (Fin d) ℝ ↦ F X.trace)
        ((deriv F M.trace) • (∑ i : Fin d, pij i i)) M :=
      ((hF.differentiable two_ne_zero M.trace).hasDerivAt).comp_hasFDerivAt M (htr_fd M)
    have h2 : HasFDerivAt (fun X : Matrix (Fin d) (Fin d) ℝ ↦
        μ * ∑ i : Fin d, ∑ j : Fin d, devEntry i j X * devEntry i j X)
        (μ • ∑ i : Fin d, ∑ j : Fin d,
          (devEntry i j M • devEntry i j + devEntry i j M • devEntry i j)) M :=
      (hsum_fd Finset.univ _ _ M fun i _ ↦ hsum_fd Finset.univ _ _ M fun j _ ↦
        ((devEntry i j).hasFDerivAt (x := M)).mul
          ((devEntry i j).hasFDerivAt (x := M))).const_mul μ
    rw [hW_eq]
    refine (congrArg (fun L ↦ L V) (h1.add h2).fderiv).trans ?_
    change deriv F M.trace * ((∑ i : Fin d, pij i i) V) +
      μ * ((∑ i : Fin d, ∑ j : Fin d,
        (devEntry i j M • devEntry i j + devEntry i j M • devEntry i j)) V) = _
    rw [Matrix.frobInner_eq_sum]
    simp only [hclm_sum]
    change deriv F M.trace * (∑ i : Fin d, pij i i V) +
      μ * ∑ i : Fin d, ∑ j : Fin d,
        (devEntry i j M * devEntry i j V + devEntry i j M * devEntry i j V) = _
    simp only [hpij, hdevEntry, Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
    exact congrArg₂ (· + ·) rfl
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hfderiv2 : ∀ U V : Matrix (Fin d) (Fin d) ℝ,
      fderiv ℝ (fderiv ℝ (hadamardLinearizedEnergy d F μ)) H U V =
        deriv (deriv F) H.trace * U.trace * V.trace +
          2 * μ * Matrix.frobInner (devStrain d U) (devStrain d V) := by
    intro U V
    refine (fderiv_apply_const_eq_fderiv2 hD₁_diff U V).symm.trans ?_
    have h1 : HasFDerivAt (fun M : Matrix (Fin d) (Fin d) ℝ ↦ deriv F M.trace * V.trace)
        ((deriv (deriv F) H.trace * V.trace) • (∑ i : Fin d, pij i i)) H := by
      have hdF' : HasDerivAt (deriv F) (deriv (deriv F) H.trace) H.trace :=
        (((contDiff_succ_iff_deriv (n := 1)).mp hF).2.2.differentiable one_ne_zero
          H.trace).hasDerivAt
      exact ((hdF'.comp_hasFDerivAt H (htr_fd H)).mul_const V.trace).congr_fderiv
        (by
          ext X
          change V.trace * (deriv (deriv F) H.trace * (∑ i : Fin d, pij i i) X) =
            (deriv (deriv F) H.trace * V.trace) * (∑ i : Fin d, pij i i) X
          ring)
    have h2 : HasFDerivAt (fun M : Matrix (Fin d) (Fin d) ℝ ↦
        2 * μ * ∑ i : Fin d, ∑ j : Fin d, devEntry i j M * devEntry i j V)
        ((2 * μ) • ∑ i : Fin d, ∑ j : Fin d,
          (devEntry i j V) • (devEntry i j)) H :=
      (hsum_fd Finset.univ _ _ H fun i _ ↦ hsum_fd Finset.univ _ _ H fun j _ ↦
        ((devEntry i j).hasFDerivAt (x := H)).mul_const (devEntry i j V)).const_mul (2 * μ)
    have hfn : (fun M : Matrix (Fin d) (Fin d) ℝ ↦
        fderiv ℝ (hadamardLinearizedEnergy d F μ) M V) =
        (fun M ↦ deriv F M.trace * V.trace) +
          (fun M ↦ 2 * μ * ∑ i : Fin d, ∑ j : Fin d, devEntry i j M * devEntry i j V) := by
      ext M
      simp only [Pi.add_apply, hfderiv1 M V, Matrix.frobInner_eq_sum, hdevEntry]
    have hfd_eq : fderiv ℝ (fun M ↦ fderiv ℝ (hadamardLinearizedEnergy d F μ) M V) H =
        fderiv ℝ ((fun M ↦ deriv F M.trace * V.trace) +
          (fun M ↦ 2 * μ * ∑ i : Fin d, ∑ j : Fin d, devEntry i j M * devEntry i j V)) H :=
      congrArg (fun g ↦ fderiv ℝ g H) hfn
    refine (congrArg (fun L ↦ L U) (hfd_eq.trans (h1.add h2).fderiv)).trans ?_
    change (deriv (deriv F) H.trace * V.trace) * ((∑ i : Fin d, pij i i) U) +
      (2 * μ) * ((∑ i : Fin d, ∑ j : Fin d, (devEntry i j V) • (devEntry i j)) U) = _
    rw [Matrix.frobInner_eq_sum]
    simp only [hclm_sum]
    change (deriv (deriv F) H.trace * V.trace) * (∑ i : Fin d, pij i i U) +
      (2 * μ) * ∑ i : Fin d, ∑ j : Fin d, devEntry i j V * devEntry i j U = _
    simp only [hpij, hdevEntry, Matrix.trace, Matrix.diag_apply]
    refine congrArg₂ (· + ·) (by ring) ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hquad : ∀ a b : Fin d → ℝ,
      dotProduct (acousticTensor (hadamardLinearizedEnergy d F μ) H n *ᵥ b) a =
        dotProduct (((deriv (deriv F) H.trace + ((d - 2 : ℝ) / d) * μ) •
          Matrix.vecMulVec n n + μ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ b) a := by
    intro a b
    rw [dotProduct_acousticTensor_mulVec hD₁_diff n a b, hfderiv2,
      frobInner_devStrain_devStrain hd, frobInner_linStrain_vecMulVec a b n hn,
      trace_vecMulVec, trace_vecMulVec]
    have h1 : dotProduct (((deriv (deriv F) H.trace + ((d - 2 : ℝ) / d) * μ) •
        Matrix.vecMulVec n n + μ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ b) a =
        (deriv (deriv F) H.trace + ((d - 2 : ℝ) / d) * μ) * dotProduct a n * dotProduct b n +
          μ * dotProduct a b := by
      simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.mul_sum, Finset.sum_mul, add_mul]
      simp_rw [Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        ring
    rw [h1]; field_simp [hd_ne]; ring
  ext i j
  have hij := hquad (Pi.single i 1) (Pi.single j 1)
  simp only [dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hij
  exact hij

/-- Determinant formula `\eqref{acou}` for the isotropic acoustic tensor:
$\det \mathbf{A}(\mathbf{n}) = \mu^{d-1}\left(F''(\mathrm{Tr}\,\mathbf{H}) +
\frac{2(d-1)}{d}\mu\right)$ for any unit vector $\mathbf{n} \in S^{d-1}$. -/
theorem det_acousticTensor_hadamardLinearizedEnergy {d : ℕ} (hd : 0 < d) {F : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (μ : ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    {n : Fin d → ℝ} (hn : dotProduct n n = 1) :
    (acousticTensor (hadamardLinearizedEnergy d F μ) H n).det =
      μ ^ (d - 1) * (deriv (deriv F) H.trace + (2 * (d - 1 : ℝ) / d) * μ) := by
  rw [acousticTensor_hadamardLinearizedEnergy hd hF μ H hn, add_comm,
    Matrix.det_add_smul_vecMulVec_adjugate]
  have hdet1 : (μ • (1 : Matrix (Fin d) (Fin d) ℝ)).det = μ ^ d := by simp [Fintype.card_fin]
  have hadj1 : (μ • (1 : Matrix (Fin d) (Fin d) ℝ)).adjugate =
      μ ^ (d - 1) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [Matrix.adjugate_smul, Fintype.card_fin, Matrix.adjugate_one]
  have hsum : ∑ i : Fin d, ∑ j : Fin d,
      (μ ^ (d - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) j i * n i * n j = μ ^ (d - 1) := by
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, ite_mul, mul_zero,
      zero_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc]
    rw [← Finset.mul_sum, show (∑ i : Fin d, n i * n i) = dotProduct n n from rfl, hn, mul_one]
  have hpow : μ ^ d = μ ^ (d - 1) * μ := by conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [hdet1, hadj1, hsum, hpow]
  have hcoeff : deriv (deriv F) H.trace + ((d - 2 : ℝ) / d) * μ + μ =
      deriv (deriv F) H.trace + (2 * (d - 1 : ℝ) / d) * μ := by field_simp [hd_ne]; ring
  linear_combination μ ^ (d - 1) * hcoeff

/-- Three-dimensional specialization of `det_acousticTensor_hadamardLinearizedEnergy`:
$\det \mathbf{A}(\mathbf{n}) = \mu^2 (F''(\mathrm{Tr}\,\mathbf{H}) + \frac{4}{3}\mu)$. -/
theorem det_acousticTensor_hadamardLinearizedEnergy_fin_three {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (μ : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) {n : Fin 3 → ℝ} (hn : dotProduct n n = 1) :
    (acousticTensor (hadamardLinearizedEnergy 3 F μ) H n).det =
      μ ^ 2 * (deriv (deriv F) H.trace + (4 / 3 : ℝ) * μ) := by
  have h := det_acousticTensor_hadamardLinearizedEnergy (by decide : 0 < 3) hF μ H hn
  norm_num at h; exact h

end IsotropicAcousticTensor

end Papers.arxiv_2301_01870

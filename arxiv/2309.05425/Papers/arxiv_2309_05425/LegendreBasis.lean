module

public import Papers.arxiv_2309_05425.LegendrePoly
public import TauCeti.Analysis.InnerProductSpace.L2.Pi
public import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness

/-!
# Orthonormal Legendre Hilbert Bases and Bivariate Fourier-Legendre Coefficients

Constructs the one-dimensional Hilbert basis `legendreIntervalBasis` of `L²([-1, 1])`, the
tensor-product Hilbert basis `legendreSquareBasis` of `L²([-1, 1]^2)`, the bivariate
Fourier-Legendre coefficient functional `flCoeff` with integral and Parseval identities, the
continuous basis functions `legendreTensorC`, and the coordinate-swap linear isometries on
`L²([-1, 1]^2)` and `C([-1, 1]^2)`.

## Main declarations

* `setIntegral_unitIntervalIcc_eq_intervalIntegral`, `legendreIntervalBasis`,
  `coeFn_legendreIntervalBasis`, `legendreON2D`, `restrict_unitSquare_eq_prod`.
* `legendreSquareBasis`, `coeFn_legendreSquareBasis`, `flCoeff`, `flCoeff_eq_inner`,
  `flCoeff_eq_integral`, `flCoeff_eq_intervalIntegral`, `summable_flCoeff_sq`,
  `norm_sq_eq_tsum_flCoeff_sq`, `flCoeff_basis`.
* `legendreTensorC`, `toL2SquareCLM_legendreTensorC`, `flCoeff_toL2SquareCLM_legendreTensorC`,
  `swapL2Square`, `coeFn_swapL2Square`, `swapL2Square_basis`, `flCoeff_swapL2Square`,
  `swapContinuousSquare`, `toL2SquareCLM_swapContinuousSquare`, `sum_legendreBasis_norm_sq`,
  `flCoeff_sum_legendreBasis`.

## Source correspondence

* `Leg_r,0__Ver6.tex` (`arXiv:2309.05425v1`):
  - Section 2 (L229–245, L277): orthonormal Legendre Hilbert bases on `[-1, 1]` and
    `Q = [-1, 1]^2`, Fourier-Legendre coefficients, and Parseval's identity.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Nat Real Topology ENNReal InnerProductSpace Polynomial

namespace Papers.arxiv_2309_05425

/-- Set integral over `unitIntervalIcc = [-1, 1]` equals the interval integral `∫ t in -1..1`. -/
theorem setIntegral_unitIntervalIcc_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ t in unitIntervalIcc, f t = ∫ t in (-1 : ℝ)..1, f t := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), unitIntervalIcc_def,
    integral_Icc_eq_integral_Ioc]

/-- The orthonormal Legendre polynomials `{\varphi_k}` form a Hilbert basis of `L^2([-1, 1])`. -/
def legendreIntervalBasis : HilbertBasis ℕ ℝ L2Interval :=
  let hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|))
      ((volume.restrict unitIntervalIcc).withDensity fun _ ↦ ENNReal.ofReal 1) := by
    refine ⟨1, one_pos, ?_⟩
    rw [show (fun _ : ℝ ↦ ENNReal.ofReal 1) = (1 : ℝ → ℝ≥0∞) from
        funext fun _ ↦ ENNReal.ofReal_one,
      withDensity_one, unitIntervalIcc_def]
    simp_rw [one_mul]; exact (by fun_prop : Continuous fun x : ℝ ↦ Real.exp |x|).integrableOn_Icc
  TauCeti.hilbertBasisOfOrthogonalSystem (𝕜 := ℝ)
    (fun k t ↦ (Polynomial.legendre k).eval t) (fun _ ↦ 1) (fun k ↦ 2 / (2 * (k : ℝ) + 1))
    (Filter.Eventually.of_forall fun _ ↦ zero_lt_one) aemeasurable_const (fun _ ↦ by positivity)
    (fun m n ↦ by
      simp only [mul_one]
      rw [setIntegral_unitIntervalIcc_eq_intervalIntegral,
        integral_legendre_mul_legendre]
      split_ifs with hmn
      · subst hmn; rfl
      · rfl)
    (TauCeti.memLp_two_bareNormalized (𝕜 := ℝ) hexp
      Polynomial.legendre (fun k ↦ 2 / (2 * (k : ℝ) + 1)))
    (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := ℝ)
      Polynomial.legendre (fun _ ↦ 1) (fun k ↦ 2 / (2 * (k : ℝ) + 1))
      Polynomial.degree_legendre (fun _ ↦ by positivity) hexp)

/-- Almost-everywhere representative of the `k`-th basis vector of `legendreIntervalBasis` is
`\varphi_k`. -/
theorem coeFn_legendreIntervalBasis (k : ℕ) :
    ⇑(legendreIntervalBasis k) =ᵐ[volume.restrict unitIntervalIcc] legendreON k := by
  dsimp only [legendreIntervalBasis]
  filter_upwards [TauCeti.coeFn_hilbertBasisOfOrthogonalSystem (𝕜 := ℝ)
    _ _ _ _ _ _ _ _ _ k] with t ht
  rw [ht, Algebra.algebraMap_self, RingHom.id_apply, Real.sqrt_one, mul_one]
  have hinv : (2 / (2 * (k : ℝ) + 1)) = ((k : ℝ) + 1 / 2)⁻¹ := by
    have hpos : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
    field_simp [hpos.ne']
  rw [hinv, Real.sqrt_inv, div_inv_eq_mul, mul_comm, legendreON_apply]

/-- Tensor product `\varphi_k(t)\,\varphi_j(\tau)` on `ℝ × ℝ`. -/
def legendreON2D (k j : ℕ) (p : ℝ × ℝ) : ℝ := legendreON k p.1 * legendreON j p.2

/-- Definitional unfolding of `legendreON2D`. -/
lemma legendreON2D_def (k j : ℕ) :
    legendreON2D k j = fun p ↦ legendreON k p.1 * legendreON j p.2 := rfl

/-- Evaluation of `legendreON2D k j`. -/
lemma legendreON2D_apply (k j : ℕ) (p : ℝ × ℝ) :
    legendreON2D k j p = legendreON k p.1 * legendreON j p.2 := rfl

/-- Continuity of `legendreON2D k j`. -/
@[fun_prop] theorem continuous_legendreON2D (k j : ℕ) : Continuous (legendreON2D k j) := by
  rw [legendreON2D_def]; fun_prop

/-- Product measure on `unitIntervalIcc × unitIntervalIcc` agrees with
`volume.restrict unitSquare`. -/
theorem restrict_unitSquare_eq_prod :
    (volume.restrict unitIntervalIcc).prod (volume.restrict unitIntervalIcc) =
      volume.restrict unitSquare := by
  rw [unitIntervalIcc_def, unitSquare_def, Measure.prod_restrict, ← Measure.volume_eq_prod]

private lemma measurePreserving_swap_unitSquare :
    MeasurePreserving Prod.swap (volume.restrict unitSquare) (volume.restrict unitSquare) := by
  rw [← restrict_unitSquare_eq_prod]; exact Measure.measurePreserving_swap

/-- Tensor-product orthonormal Legendre Hilbert basis `{\varphi_k(t)\varphi_j(\tau)}` of
`L^2(unitSquare)`. -/
def legendreSquareBasis : HilbertBasis (ℕ × ℕ) ℝ L2Square :=
  let μ₁ : Measure ℝ := volume.restrict unitIntervalIcc
  let hmp : MeasurePreserving MeasurableEquiv.finTwoArrow (Measure.pi fun _ : Fin 2 ↦ μ₁)
      (volume.restrict unitSquare) :=
    restrict_unitSquare_eq_prod ▸ MeasureTheory.measurePreserving_finTwoArrow μ₁
  let eL2 : Lp ℝ 2 (Measure.pi fun _ : Fin 2 ↦ μ₁) ≃ₗᵢ[ℝ] L2Square :=
    { toFun := Lp.compMeasurePreserving MeasurableEquiv.finTwoArrow.symm hmp.symm
      invFun := Lp.compMeasurePreserving MeasurableEquiv.finTwoArrow hmp
      map_add' := (Lp.compMeasurePreserving MeasurableEquiv.finTwoArrow.symm hmp.symm).map_add
      map_smul' := (Lp.compMeasurePreservingₗ ℝ MeasurableEquiv.finTwoArrow.symm hmp.symm).map_smul
      left_inv := fun f ↦ by
        rw [← Lp.compMeasurePreserving_comp_apply f hmp.symm hmp]
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_compMeasurePreserving f (hmp.symm.comp hmp)] with x hx
        have hxid : ![x 0, x 1] = x := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
        rw [hx]; exact congrArg (⇑f) hxid
      right_inv := fun f ↦ by
        rw [← Lp.compMeasurePreserving_comp_apply f hmp hmp.symm]
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_compMeasurePreserving f (hmp.comp hmp.symm)] with x hx
        exact hx
      norm_map' := fun f ↦ Lp.norm_compMeasurePreserving f hmp.symm }
  let bPi := TauCeti.piHilbertBasis fun _ : Fin 2 ↦ legendreIntervalBasis
  let eIdx : (ℕ × ℕ) ≃ (Fin 2 → ℕ) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) }
  HilbertBasis.mkOfOrthogonalEqBot (v := fun p ↦ eL2 (bPi (eIdx p)))
    (by
      rw [orthonormal_iff_ite]; intro p q; rw [eL2.inner_map_map]
      simpa [eIdx.injective.eq_iff] using
        orthonormal_iff_ite.mp bPi.orthonormal (eIdx p) (eIdx q))
    (by
      rw [Submodule.eq_bot_iff]; intro x hx; apply eL2.symm.injective; rw [map_zero]
      apply bPi.repr.injective; ext a
      simp only [map_zero, lp.coeFn_zero, Pi.zero_apply, bPi.repr_apply_apply]
      have hxy : inner ℝ (bPi a) (eL2.symm x) = inner ℝ (eL2 (bPi a)) x := by
        rw [← eL2.inner_map_map, eL2.apply_symm_apply]
      have ha : eL2 (bPi a) ∈ Submodule.span ℝ (Set.range fun p ↦ eL2 (bPi (eIdx p))) :=
        Submodule.subset_span ⟨eIdx.symm a, by dsimp only; rw [eIdx.apply_symm_apply]⟩
      rw [hxy]; exact (Submodule.mem_orthogonal _ _).mp hx _ ha)

/-- Almost-everywhere representative of `legendreSquareBasis (k, j)` on `unitSquare` is
`legendreON2D k j`. -/
theorem coeFn_legendreSquareBasis (k j : ℕ) :
    ⇑(legendreSquareBasis (k, j)) =ᵐ[volume.restrict unitSquare] legendreON2D k j := by
  dsimp only [legendreSquareBasis]; rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  let μ₁ : Measure ℝ := volume.restrict unitIntervalIcc
  let hmp : MeasurePreserving MeasurableEquiv.finTwoArrow (Measure.pi fun _ : Fin 2 ↦ μ₁)
      (volume.restrict unitSquare) :=
    restrict_unitSquare_eq_prod ▸ MeasureTheory.measurePreserving_finTwoArrow μ₁
  have h1 : ⇑(Lp.compMeasurePreserving MeasurableEquiv.finTwoArrow.symm hmp.symm
      (TauCeti.piHilbertBasis (fun _ : Fin 2 ↦ legendreIntervalBasis) ![k, j]))
      =ᵐ[volume.restrict unitSquare]
      fun p ↦ legendreIntervalBasis k p.1 * legendreIntervalBasis j p.2 := by
    have hcomp := Lp.coeFn_compMeasurePreserving
      (TauCeti.piHilbertBasis (fun _ : Fin 2 ↦ legendreIntervalBasis) ![k, j]) hmp.symm
    have hpi := hmp.symm.quasiMeasurePreserving.ae_eq_comp
      (TauCeti.coeFn_piHilbertBasis (fun _ : Fin 2 ↦ legendreIntervalBasis) ![k, j])
    filter_upwards [hcomp, hpi] with p hp1 hp2
    dsimp only [Function.comp_apply] at hp1 hp2
    rw [hp1, hp2, Fin.prod_univ_two]; rfl
  have hfst : (fun p : ℝ × ℝ ↦ legendreIntervalBasis k p.1) =ᵐ[volume.restrict unitSquare]
      fun p ↦ legendreON k p.1 :=
    restrict_unitSquare_eq_prod ▸
      Measure.quasiMeasurePreserving_fst.ae_eq_comp (coeFn_legendreIntervalBasis k)
  have hsnd : (fun p : ℝ × ℝ ↦ legendreIntervalBasis j p.2) =ᵐ[volume.restrict unitSquare]
      fun p ↦ legendreON j p.2 :=
    restrict_unitSquare_eq_prod ▸
      Measure.quasiMeasurePreserving_snd.ae_eq_comp (coeFn_legendreIntervalBasis j)
  filter_upwards [h1, hfst, hsnd] with p hp hfp hsp
  change (Lp.compMeasurePreserving MeasurableEquiv.finTwoArrow.symm hmp.symm
    (TauCeti.piHilbertBasis (fun _ : Fin 2 ↦ legendreIntervalBasis) ![k, j])) p =
    legendreON2D k j p
  rw [hp, hfp, hsp, legendreON2D_apply]

/-- The `(k, j)`-th Fourier-Legendre coefficient `\langle f, \varphi_{k,j}\rangle` of
`f : L2Square`. -/
def flCoeff (f : L2Square) (k j : ℕ) : ℝ := (legendreSquareBasis.repr f) (k, j)

/-- Definitional unfolding of `flCoeff`. -/
lemma flCoeff_def (f : L2Square) (k j : ℕ) :
    flCoeff f k j = (legendreSquareBasis.repr f) (k, j) := rfl

/-- `flCoeff f k j` as the `L^2(Q)` inner product against `legendreSquareBasis (k, j)`. -/
theorem flCoeff_eq_inner (f : L2Square) (k j : ℕ) :
    flCoeff f k j = inner ℝ (legendreSquareBasis (k, j)) f :=
  legendreSquareBasis.repr_apply_apply f (k, j)

/-- Additivity of `flCoeff` in `f`. -/
@[simp] theorem flCoeff_add (f g : L2Square) (k j : ℕ) :
    flCoeff (f + g) k j = flCoeff f k j + flCoeff g k j := by simp [flCoeff_def]

/-- Subtraction formula for `flCoeff`. -/
@[simp] theorem flCoeff_sub (f g : L2Square) (k j : ℕ) :
    flCoeff (f - g) k j = flCoeff f k j - flCoeff g k j := by simp [flCoeff_def]

/-- Scalar homogeneity of `flCoeff`. -/
@[simp] theorem flCoeff_smul (c : ℝ) (f : L2Square) (k j : ℕ) :
    flCoeff (c • f) k j = c * flCoeff f k j := by simp [flCoeff_def]

/-- Negation formula for `flCoeff`. -/
@[simp] theorem flCoeff_neg (f : L2Square) (k j : ℕ) :
    flCoeff (-f) k j = -flCoeff f k j := by simp [flCoeff_def]

/-- Vanishing of `flCoeff` at zero. -/
@[simp] theorem flCoeff_zero (k j : ℕ) : flCoeff 0 k j = 0 := by simp [flCoeff_def]

/-- Integral representation of Fourier-Legendre coefficients over `unitSquare`. -/
theorem flCoeff_eq_integral (f : L2Square) (k j : ℕ) :
    flCoeff f k j = ∫ p in unitSquare, f p * (legendreON k p.1 * legendreON j p.2) := by
  rw [flCoeff_eq_inner, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_legendreSquareBasis k j] with p hp
  rw [hp, legendreON2D_apply, RCLike.inner_apply, conj_trivial]

/-- Double interval-integral representation of Fourier-Legendre coefficients:
`flCoeff f k j = ∫_{-1}^1 ∫_{-1}^1 f(t, τ) \varphi_k(t) \varphi_j(τ) dτ dt`. -/
theorem flCoeff_eq_intervalIntegral (f : L2Square) (k j : ℕ) :
    flCoeff f k j =
      ∫ t in (-1 : ℝ)..1, ∫ τ in (-1 : ℝ)..1, f (t, τ) * (legendreON k t * legendreON j τ) := by
  rw [flCoeff_eq_integral]
  let F : ℝ × ℝ → ℝ := ⇑f
  have hint : Integrable (fun p : ℝ × ℝ ↦ F p * (legendreON k p.1 * legendreON j p.2))
      ((volume.restrict unitIntervalIcc).prod (volume.restrict unitIntervalIcc)) := by
    rw [restrict_unitSquare_eq_prod]
    refine (L2.integrable_inner (legendreSquareBasis (k, j)) f).congr ?_
    filter_upwards [coeFn_legendreSquareBasis k j] with p hp
    rw [hp, legendreON2D_apply, RCLike.inner_apply, conj_trivial]
  change ∫ p, F p * (legendreON k p.1 * legendreON j p.2) ∂(volume.restrict unitSquare) =
    ∫ t in (-1 : ℝ)..1, ∫ τ in (-1 : ℝ)..1, F (t, τ) * (legendreON k t * legendreON j τ)
  rw [← restrict_unitSquare_eq_prod, integral_prod _ hint,
    setIntegral_unitIntervalIcc_eq_intervalIntegral]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  exact setIntegral_unitIntervalIcc_eq_intervalIntegral
    (fun τ ↦ F (t, τ) * (legendreON k t * legendreON j τ))

/-- Summability of squared Fourier-Legendre coefficients of `f : L2Square`. -/
theorem summable_flCoeff_sq (f : L2Square) :
    Summable fun p : ℕ × ℕ ↦ (flCoeff f p.1 p.2) ^ 2 := by
  have hfn : (fun p : ℕ × ℕ ↦ (flCoeff f p.1 p.2) ^ 2) =
      fun p ↦ inner ℝ f (legendreSquareBasis p) * inner ℝ (legendreSquareBasis p) f := by
    ext p; rw [flCoeff_eq_inner, real_inner_comm f, sq]
  rw [hfn]; exact legendreSquareBasis.summable_inner_mul_inner f f

/-- Parseval's identity in `L^2(Q)`: `‖f‖^2 = ∑_{k,j} |flCoeff f k j|^2`. -/
theorem norm_sq_eq_tsum_flCoeff_sq (f : L2Square) :
    ‖f‖ ^ 2 = ∑' p : ℕ × ℕ, (flCoeff f p.1 p.2) ^ 2 := by
  have hp := legendreSquareBasis.tsum_inner_mul_inner f f
  rw [real_inner_self_eq_norm_sq] at hp
  have hfn : (fun p : ℕ × ℕ ↦ (flCoeff f p.1 p.2) ^ 2) =
      fun p ↦ inner ℝ f (legendreSquareBasis p) * inner ℝ (legendreSquareBasis p) f := by
    ext p; rw [flCoeff_eq_inner, real_inner_comm f, sq]
  rw [hfn]; exact hp.symm

/-- Fourier-Legendre coefficients of a basis element `legendreSquareBasis (k₀, j₀)`. -/
theorem flCoeff_basis (k₀ j₀ k j : ℕ) :
    flCoeff (legendreSquareBasis (k₀, j₀)) k j = if (k, j) = (k₀, j₀) then 1 else 0 := by
  rw [flCoeff_eq_inner]
  exact orthonormal_iff_ite.mp legendreSquareBasis.orthonormal (k, j) (k₀, j₀)

/-- Continuous tensor-product basis function `(t, τ) ↦ \varphi_k(t)\,\varphi_j(\tau)` in `C(Q)`. -/
def legendreTensorC (k j : ℕ) : ContinuousSquare :=
  ⟨fun p ↦ legendreON k p.1.1 * legendreON j p.1.2,
    (continuous_legendreON k).comp (continuous_fst.comp continuous_subtype_val) |>.mul
      ((continuous_legendreON j).comp (continuous_snd.comp continuous_subtype_val))⟩

/-- Definitional unfolding of `legendreTensorC`. -/
lemma legendreTensorC_def (k j : ℕ) :
    legendreTensorC k j = ⟨fun p ↦ legendreON k p.1.1 * legendreON j p.1.2,
      (continuous_legendreON k).comp (continuous_fst.comp continuous_subtype_val) |>.mul
        ((continuous_legendreON j).comp (continuous_snd.comp continuous_subtype_val))⟩ := rfl

/-- Pointwise evaluation of `legendreTensorC k j`. -/
@[simp] theorem legendreTensorC_apply (k j : ℕ) (p : unitSquare) :
    legendreTensorC k j p = legendreON k p.1.1 * legendreON j p.1.2 := rfl

/-- The `L^2(Q)` image of `legendreTensorC k j` is `legendreSquareBasis (k, j)`. -/
theorem toL2SquareCLM_legendreTensorC (k j : ℕ) :
    toL2SquareCLM (legendreTensorC k j) = legendreSquareBasis (k, j) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_toL2SquareCLM (legendreTensorC k j), coeFn_legendreSquareBasis k j,
    ae_restrict_mem measurableSet_unitSquare] with p h1 h2 hp
  rw [h1, h2, legendreON2D_apply]; split_ifs; rfl

/-- Fourier-Legendre coefficients of `toL2SquareCLM (legendreTensorC k₀ j₀)`. -/
theorem flCoeff_toL2SquareCLM_legendreTensorC (k₀ j₀ k j : ℕ) :
    flCoeff (toL2SquareCLM (legendreTensorC k₀ j₀)) k j =
      if (k, j) = (k₀, j₀) then 1 else 0 := by
  rw [toL2SquareCLM_legendreTensorC, flCoeff_basis]

/-- Coordinate swap `(t, τ) ↦ (τ, t)` as a linear isometric equivalence on `L^2(Q)`. -/
def swapL2Square : L2Square ≃ₗᵢ[ℝ] L2Square :=
  let hmp : MeasurePreserving Prod.swap (volume.restrict unitSquare)
      (volume.restrict unitSquare) := by
    rw [← restrict_unitSquare_eq_prod]; exact Measure.measurePreserving_swap
  { toFun := Lp.compMeasurePreserving Prod.swap hmp
    invFun := Lp.compMeasurePreserving Prod.swap hmp
    map_add' := (Lp.compMeasurePreserving Prod.swap hmp).map_add
    map_smul' := (Lp.compMeasurePreservingₗ ℝ Prod.swap hmp).map_smul
    left_inv := fun f ↦ by
      rw [← Lp.compMeasurePreserving_comp_apply f hmp hmp]
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_compMeasurePreserving f (hmp.comp hmp)] with p hp; rw [hp]; simp
    right_inv := fun f ↦ by
      rw [← Lp.compMeasurePreserving_comp_apply f hmp hmp]
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_compMeasurePreserving f (hmp.comp hmp)] with p hp; rw [hp]; simp
    norm_map' := fun f ↦ Lp.norm_compMeasurePreserving f hmp }

/-- Almost-everywhere representative of `swapL2Square f` is `f ∘ Prod.swap`. -/
theorem coeFn_swapL2Square (f : L2Square) :
    ⇑(swapL2Square f) =ᵐ[volume.restrict unitSquare] f ∘ Prod.swap := by
  dsimp only [swapL2Square]; exact Lp.coeFn_compMeasurePreserving f _

/-- Coordinate swap sends `legendreSquareBasis (k, j)` to `legendreSquareBasis (j, k)`. -/
theorem swapL2Square_basis (k j : ℕ) :
    swapL2Square (legendreSquareBasis (k, j)) = legendreSquareBasis (j, k) := by
  refine Lp.ext ?_
  have h1 := measurePreserving_swap_unitSquare.quasiMeasurePreserving.ae_eq_comp
    (coeFn_legendreSquareBasis k j)
  filter_upwards [coeFn_swapL2Square (legendreSquareBasis (k, j)), h1,
    coeFn_legendreSquareBasis j k] with p hp hcomp hk2
  dsimp only [Function.comp_apply] at hp hcomp
  rw [hp, hcomp, hk2, legendreON2D_apply, legendreON2D_apply, Prod.fst_swap, Prod.snd_swap,
    mul_comm]

/-- `swapL2Square` exchanges Fourier-Legendre indices:
`flCoeff (swapL2Square f) k j = flCoeff f j k`. -/
theorem flCoeff_swapL2Square (f : L2Square) (k j : ℕ) :
    flCoeff (swapL2Square f) k j = flCoeff f j k := by
  rw [flCoeff_eq_inner, flCoeff_eq_inner, ← swapL2Square_basis j k, swapL2Square.inner_map_map]

/-- Coordinate swap `(t, τ) ↦ (τ, t)` as a linear isometric equivalence on `ContinuousSquare`. -/
def swapContinuousSquare : ContinuousSquare ≃ₗᵢ[ℝ] ContinuousSquare :=
  let swapMap : ContinuousMap unitSquare unitSquare :=
    ⟨fun p ↦ ⟨(p.1.2, p.1.1), ⟨p.2.2, p.2.1⟩⟩,
      Continuous.subtype_mk
        ((continuous_snd.comp continuous_subtype_val).prodMk
          (continuous_fst.comp continuous_subtype_val)) _⟩
  { toFun := fun g ↦ g.comp swapMap
    invFun := fun g ↦ g.comp swapMap
    left_inv := fun g ↦ by ext p; rfl
    right_inv := fun g ↦ by ext p; rfl
    map_add' := fun g₁ g₂ ↦ by ext p; rfl
    map_smul' := fun c g ↦ by ext p; rfl
    norm_map' := fun g ↦ le_antisymm
      (by change ‖g.comp swapMap‖ ≤ ‖g‖; rw [ContinuousMap.norm_le _ (norm_nonneg g)]
          exact fun p ↦ g.norm_coe_le_norm (swapMap p))
      (by change ‖g‖ ≤ ‖g.comp swapMap‖
          rw [ContinuousMap.norm_le _ (norm_nonneg (g.comp swapMap))]
          exact fun p ↦ (g.comp swapMap).norm_coe_le_norm (swapMap p)) }

/-- Pointwise evaluation of `swapContinuousSquare g`. -/
@[simp] theorem swapContinuousSquare_apply (g : ContinuousSquare) (p : unitSquare) :
    swapContinuousSquare g p = g ⟨(p.1.2, p.1.1), ⟨p.2.2, p.2.1⟩⟩ := rfl

/-- `toL2SquareCLM` intertwines `swapContinuousSquare` and `swapL2Square`. -/
theorem toL2SquareCLM_swapContinuousSquare (g : ContinuousSquare) :
    toL2SquareCLM (swapContinuousSquare g) = swapL2Square (toL2SquareCLM g) := by
  refine Lp.ext ?_
  have hcomp := measurePreserving_swap_unitSquare.quasiMeasurePreserving.ae_eq_comp
    (coeFn_toL2SquareCLM g)
  filter_upwards [coeFn_toL2SquareCLM (swapContinuousSquare g),
    coeFn_swapL2Square (toL2SquareCLM g), hcomp,
    ae_restrict_mem measurableSet_unitSquare] with p h1 h2 h3 hp
  have hp_swap : Prod.swap p ∈ unitSquare := ⟨hp.2, hp.1⟩
  dsimp only [Function.comp_apply] at h2 h3
  rw [h1, h2, h3]; split_ifs; rfl

/-- Squared `L^2` norm of a finite orthogonal expansion in `legendreSquareBasis`. -/
theorem sum_legendreBasis_norm_sq {s : Finset (ℕ × ℕ)} (c : ℕ × ℕ → ℝ) :
    ‖∑ p ∈ s, c p • legendreSquareBasis p‖ ^ 2 = ∑ p ∈ s, (c p) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [inner_smul_left, inner_sum]
  simp_rw [inner_smul_right, orthonormal_iff_ite.mp legendreSquareBasis.orthonormal]
  rw [Finset.sum_eq_single p (fun _ _ hqp ↦ by simp [hqp.symm]) (fun hpn ↦ absurd hp hpn)]
  simp [sq]

/-- Fourier-Legendre coefficients of a finite linear combination of `legendreSquareBasis`. -/
theorem flCoeff_sum_legendreBasis {s : Finset (ℕ × ℕ)} (c : ℕ × ℕ → ℝ) (k j : ℕ) :
    flCoeff (∑ p ∈ s, c p • legendreSquareBasis p) k j = if (k, j) ∈ s then c (k, j) else 0 := by
  rw [flCoeff_eq_inner, inner_sum]
  simp_rw [inner_smul_right, orthonormal_iff_ite.mp legendreSquareBasis.orthonormal]
  split_ifs with hmem
  · rw [Finset.sum_eq_single (k, j) (fun _ _ hp ↦ by simp [hp.symm]) (fun h ↦ absurd hmem h)]
    simp
  · exact Finset.sum_eq_zero fun p hp ↦ by simp [show (k, j) ≠ p by rintro rfl; exact hmem hp]

end Papers.arxiv_2309_05425

module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ruo Li, Yixiao Lu, Yanli Wang,
"A highly efficient asymptotic preserving IMEX method for the quantum BGK equation",
arXiv:2312.16585 (v1), https://arxiv.org/abs/2312.16585v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver
public import Papers.arxiv_2312_16585.IMEXScheme

/-!
# CFL Condition and Multi-D Finite Volume HLL Discretization

Formalization of the CFL wave-speed condition and spatial discretization in Section 3.2 of Li,
Lu, and Wang (`arXiv:2312.16585v1`): the directional CFL
condition (`\eqref{eq:CFL}`), the multi-dimensional finite-volume HLL scheme (`\eqref{eq:FVM}`,
`\eqref{eq:col_fin}`), discrete box-sum conservation, and asymptotic-preserving collisional
relaxation.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2312_16585`:

* CFL wave speeds: `hermiteConvectionSpeed`, `hermiteConvectionSpeed_eq`,
  `hermiteConvectionSpeed_pos_of_pos`, `hermiteMaxWaveSpeed`, `hermiteMaxWaveSpeed_le_iff`,
  `hermiteMaxWaveSpeed_pos_of_pos`, `hermiteCFLNumber`,
  `hermiteCFLNumber_lt_one_iff_satisfiesCFLCondition`,
  `satisfiesCFLCondition_cflTimeStep_hermite`, `hermiteCFLNumber_cflTimeStep_eq`.
* HLL finite-volume discretization: `hermiteHLLFlux`, `hermiteHLLFlux_self`,
  `hermiteHLLFlux_symm_eq_laxFriedrichsFlux`, `hermiteFVMConvectionStep`,
  `hermiteFVMConvectionStep_const`, `hermiteFVMConvectionStep_one_eq_conservativeUpdate`,
  `sum_box_hermiteFVMConvectionStep`, `sum_box_hermiteFVMConvectionStep_eq_of_flux_eq`,
  `hermiteFVMCollisionStep`, `satisfiesBGKCollisionStep_iff_eq_fvmCollisionStep`,
  `tendsto_hermiteFVMCollisionStep_at_zero`.

## Source correspondence

* `article_model.tex`, Section 3.2 (`\label{sec:discretize}`, lines 138–157): `\eqref{eq:CFL}`,
  `\eqref{eq:FVM}`, and `\eqref{eq:col_fin}`.

## Formalization Notes

None.
-/

public section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2312_16585

/-! ### Section 1: Directional CFL Condition and Wave-Speed Bounds (`\eqref{eq:CFL}`) -/

section CFLAndWaveSpeed

/-- Directional Hermite wave-speed bound $\lambda(\mathbf{A}_d) =
(\rho_{\mathrm{spec}}(\mathbf{A}_d))_{\mathbb{R}}$ in `\eqref{eq:CFL}`. -/
noncomputable def hermiteConvectionSpeed (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    (TBar : ℝ) (d : Fin D) : ℝ :=
  (spectralRadius ℝ (convectionMatrix D M uBar TBar d)).toReal

/-- Definitional unfolding of `hermiteConvectionSpeed`. -/
theorem hermiteConvectionSpeed_def (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    (TBar : ℝ) (d : Fin D) :
    hermiteConvectionSpeed D M uBar TBar d =
      (spectralRadius ℝ (convectionMatrix D M uBar TBar d)).toReal := by rfl

/-- Exact spectral formula for `hermiteConvectionSpeed`:
$\lambda(\mathbf{A}_d) = |\overline{u}_d| + \sqrt{\overline{T}} \xi_{\max}^{(M+1)}$. -/
theorem hermiteConvectionSpeed_eq (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    (TBar : ℝ) (d : Fin D) :
    hermiteConvectionSpeed D M uBar TBar d =
      |uBar d| + Real.sqrt TBar *
        Polynomial.probabilistsHermiteLargestZero (M + 1) (Nat.succ_pos M) :=
  toReal_spectralRadius_convectionMatrix D M uBar TBar d

/-- Nonnegativity of `hermiteConvectionSpeed`. -/
theorem hermiteConvectionSpeed_nonneg (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    (TBar : ℝ) (d : Fin D) : 0 ≤ hermiteConvectionSpeed D M uBar TBar d :=
  ENNReal.toReal_nonneg

/-- Strict positivity of `hermiteConvectionSpeed` whenever `1 ≤ M` and `0 < TBar`. -/
theorem hermiteConvectionSpeed_pos_of_pos {D M : ℕ} (hM : 1 ≤ M)
    (uBar : EuclideanSpace ℝ (Fin D)) {TBar : ℝ} (hT : 0 < TBar) (d : Fin D) :
    0 < hermiteConvectionSpeed D M uBar TBar d := by
  have h1 : (1 : ℝ) ≤ Polynomial.probabilistsHermiteLargestZero (M + 1) (Nat.succ_pos M) := by
    have h2 : Polynomial.probabilistsHermiteLargestZero 2 (by decide) = 1 := by
      rw [Polynomial.probabilistsHermiteLargestZero_def]
      exact Polynomial.probabilistsHermiteZero_two.2
    rw [← h2]
    exact probabilistsHermiteLargestZero_mono_le (by decide : 0 < 2) (Nat.succ_pos M) (by omega)
  rw [hermiteConvectionSpeed_eq]
  have hsq : 0 < Real.sqrt TBar := Real.sqrt_pos.mpr hT
  nlinarith [abs_nonneg (uBar d)]

/-- Global maximum Hermite convection speed $\max_{d} \lambda(\mathbf{A}_d)$ in `\eqref{eq:CFL}`.
-/
noncomputable def hermiteMaxWaveSpeed (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    (TBar : ℝ) : ℝ :=
  ((Finset.univ.sup fun d : Fin D ↦
    (⟨hermiteConvectionSpeed D M uBar TBar d,
      hermiteConvectionSpeed_nonneg D M uBar TBar d⟩ : NNReal) : NNReal) : ℝ)

/-- Definitional unfolding of `hermiteMaxWaveSpeed`. -/
theorem hermiteMaxWaveSpeed_def (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) :
    hermiteMaxWaveSpeed D M uBar TBar =
      ((Finset.univ.sup fun d : Fin D ↦
        (⟨hermiteConvectionSpeed D M uBar TBar d,
          hermiteConvectionSpeed_nonneg D M uBar TBar d⟩ : NNReal) : NNReal) : ℝ) := by rfl

/-- Nonnegativity of `hermiteMaxWaveSpeed`. -/
theorem hermiteMaxWaveSpeed_nonneg (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) :
    0 ≤ hermiteMaxWaveSpeed D M uBar TBar :=
  NNReal.coe_nonneg _

/-- Every directional spectral radius `hermiteConvectionSpeed ... d` is bounded by
`hermiteMaxWaveSpeed`. -/
theorem hermiteConvectionSpeed_le_hermiteMaxWaveSpeed (D M : ℕ)
    (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) (d : Fin D) :
    hermiteConvectionSpeed D M uBar TBar d ≤ hermiteMaxWaveSpeed D M uBar TBar :=
  NNReal.coe_le_coe.mpr <|
    Finset.le_sup (f := fun d : Fin D ↦
      (⟨hermiteConvectionSpeed D M uBar TBar d,
        hermiteConvectionSpeed_nonneg D M uBar TBar d⟩ : NNReal)) (Finset.mem_univ d)

/-- Supremum characterization: `hermiteMaxWaveSpeed ≤ c` iff `0 ≤ c` and every directional wave
speed is bounded by `c`. -/
theorem hermiteMaxWaveSpeed_le_iff {D M : ℕ} (uBar : EuclideanSpace ℝ (Fin D)) (TBar c : ℝ) :
    hermiteMaxWaveSpeed D M uBar TBar ≤ c ↔
      0 ≤ c ∧ ∀ d : Fin D, hermiteConvectionSpeed D M uBar TBar d ≤ c := by
  constructor
  · intro hc
    exact ⟨(hermiteMaxWaveSpeed_nonneg D M uBar TBar).trans hc,
      fun d ↦ (hermiteConvectionSpeed_le_hermiteMaxWaveSpeed D M uBar TBar d).trans hc⟩
  · rintro ⟨hc0, hd⟩
    have hle : (Finset.univ.sup fun d : Fin D ↦
        (⟨hermiteConvectionSpeed D M uBar TBar d,
          hermiteConvectionSpeed_nonneg D M uBar TBar d⟩ : NNReal)) ≤ ⟨c, hc0⟩ :=
      Finset.sup_le fun d _ ↦ NNReal.coe_le_coe.mp (hd d)
    exact NNReal.coe_le_coe.mpr hle

/-- Strict positivity of `hermiteMaxWaveSpeed` whenever `0 < D`, `1 ≤ M`, and `0 < TBar`. -/
theorem hermiteMaxWaveSpeed_pos_of_pos {D M : ℕ} (hD : 0 < D) (hM : 1 ≤ M)
    (uBar : EuclideanSpace ℝ (Fin D)) {TBar : ℝ} (hT : 0 < TBar) :
    0 < hermiteMaxWaveSpeed D M uBar TBar :=
  lt_of_lt_of_le (hermiteConvectionSpeed_pos_of_pos hM uBar hT ⟨0, hD⟩)
    (hermiteConvectionSpeed_le_hermiteMaxWaveSpeed D M uBar TBar ⟨0, hD⟩)

/-- Exact scalar CFL number `\mathrm{CFL} = \frac{\Delta t}{\Delta x} \max_d \lambda(\mathbf{A}_d)`
in `\eqref{eq:CFL}`. -/
noncomputable def hermiteCFLNumber (dt dx : ℝ) (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    (TBar : ℝ) : ℝ :=
  (dt / dx) * hermiteMaxWaveSpeed D M uBar TBar

/-- Definitional unfolding of `hermiteCFLNumber`. -/
theorem hermiteCFLNumber_def (dt dx : ℝ) (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    (TBar : ℝ) :
    hermiteCFLNumber dt dx D M uBar TBar = (dt / dx) * hermiteMaxWaveSpeed D M uBar TBar := by rfl

/-- Nonnegativity of `hermiteCFLNumber` for `0 ≤ dt` and `0 ≤ dx`. -/
theorem hermiteCFLNumber_nonneg {dt dx : ℝ} (hdt : 0 ≤ dt) (hdx : 0 ≤ dx)
    (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) :
    0 ≤ hermiteCFLNumber dt dx D M uBar TBar :=
  mul_nonneg (div_nonneg hdt hdx) (hermiteMaxWaveSpeed_nonneg D M uBar TBar)

/-- Equivalence between the strict CFL bound `\mathrm{CFL} < 1` (`\eqref{eq:CFL}`) and the canonical
`NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition` predicate at some Courant number `ν < 1`. -/
theorem hermiteCFLNumber_lt_one_iff_satisfiesCFLCondition {dt dx : ℝ} (hdt : 0 < dt) (hdx : 0 < dx)
    {D M : ℕ} (uBar : EuclideanSpace ℝ (Fin D)) {TBar : ℝ}
    (hL : 0 < hermiteMaxWaveSpeed D M uBar TBar) :
    hermiteCFLNumber dt dx D M uBar TBar < 1 ↔
      ∃ ν : ℝ, ν < 1 ∧
        NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition
          dt dx (hermiteMaxWaveSpeed D M uBar TBar) ν := by
  constructor
  · intro hcfl
    refine ⟨hermiteCFLNumber dt dx D M uBar TBar, hcfl, ?_⟩
    rw [NumericalAnalysis.FiniteVolume.satisfiesCFLCondition_iff]
    refine ⟨hdt, hdx, hL.le,
      mul_pos (div_pos hdt hdx) hL, hcfl.le, ?_⟩
    rw [hermiteCFLNumber_def, mul_assoc, mul_comm (hermiteMaxWaveSpeed D M uBar TBar) dx,
      ← mul_assoc, div_mul_cancel₀ _ hdx.ne']
  · rintro ⟨ν, hν1, hsat⟩
    rw [hermiteCFLNumber_def]
    exact hsat.div_mul_le.trans_lt hν1

/-- Canonical `cflTimeStep` choice satisfies `SatisfiesCFLCondition` for the Hermite spectral
system. -/
theorem satisfiesCFLCondition_cflTimeStep_hermite {ν dx : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hdx : 0 < dx) {D M : ℕ} (hD : 0 < D) (hM : 1 ≤ M)
    (uBar : EuclideanSpace ℝ (Fin D)) {TBar : ℝ} (hT : 0 < TBar) :
    NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition
      (NumericalAnalysis.FiniteVolume.cflTimeStep ν dx (hermiteMaxWaveSpeed D M uBar TBar))
      dx (hermiteMaxWaveSpeed D M uBar TBar) ν :=
  NumericalAnalysis.FiniteVolume.satisfiesCFLCondition_cflTimeStep hν hν1 hdx
    (hermiteMaxWaveSpeed_pos_of_pos hD hM uBar hT)

/-- Exact evaluation `hermiteCFLNumber (cflTimeStep ν dx L) dx ... = ν` when `0 < D`, `1 ≤ M`,
`0 < TBar`, and `dx ≠ 0`. -/
theorem hermiteCFLNumber_cflTimeStep_eq (ν : ℝ) {dx : ℝ} (hdx : dx ≠ 0) {D M : ℕ}
    (hD : 0 < D) (hM : 1 ≤ M) (uBar : EuclideanSpace ℝ (Fin D)) {TBar : ℝ} (hT : 0 < TBar) :
    hermiteCFLNumber
        (NumericalAnalysis.FiniteVolume.cflTimeStep ν dx (hermiteMaxWaveSpeed D M uBar TBar))
        dx D M uBar TBar = ν := by
  have hL : hermiteMaxWaveSpeed D M uBar TBar ≠ 0 :=
    (hermiteMaxWaveSpeed_pos_of_pos hD hM uBar hT).ne'
  rw [hermiteCFLNumber_def, NumericalAnalysis.FiniteVolume.cflTimeStep_def]
  field_simp [hdx, hL]

end CFLAndWaveSpeed

/-! ### Section 2: Multi-D Finite Volume HLL Discretization (`\eqref{eq:FVM}`, `\eqref{eq:col_fin}`)
-/

section FiniteVolumeHLL

/-- HLL numerical flux for the truncated Hermite moment system in direction `d` with left/right
wave speed estimates `sL, sR` (`\eqref{eq:FVM}`, citing `\cite{HLL, multi2022}`). -/
noncomputable def hermiteHLLFlux (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (d : Fin D) (sL sR : ℝ) (fL fR : MultiIndexBound D M → ℝ) : MultiIndexBound D M → ℝ :=
  NumericalAnalysis.FiniteVolume.hllFlux sL sR fL fR
    (convectionMatrix D M uBar TBar d *ᵥ fL)
    (convectionMatrix D M uBar TBar d *ᵥ fR)

/-- Definitional unfolding of `hermiteHLLFlux`. -/
theorem hermiteHLLFlux_def (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (d : Fin D) (sL sR : ℝ) (fL fR : MultiIndexBound D M → ℝ) :
    hermiteHLLFlux D M uBar TBar d sL sR fL fR =
      NumericalAnalysis.FiniteVolume.hllFlux sL sR fL fR
        (convectionMatrix D M uBar TBar d *ᵥ fL)
        (convectionMatrix D M uBar TBar d *ᵥ fR) := by rfl

/-- Consistency of `hermiteHLLFlux` on equal left/right states (`sL < sR`). -/
theorem hermiteHLLFlux_self (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (d : Fin D) {sL sR : ℝ} (hs : sL < sR) (f : MultiIndexBound D M → ℝ) :
    hermiteHLLFlux D M uBar TBar d sL sR f f = convectionMatrix D M uBar TBar d *ᵥ f :=
  NumericalAnalysis.FiniteVolume.hllFlux_self hs f (convectionMatrix D M uBar TBar d *ᵥ f)

/-- For symmetric wave-speed bounds `(-α, α)` (`0 < α`), `hermiteHLLFlux` coincides with the global
Lax–Friedrichs flux on the Hermite convection operator `convectionMatrix D M uBar TBar d *ᵥ ·`. -/
theorem hermiteHLLFlux_symm_eq_laxFriedrichsFlux (D M : ℕ)
    (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) (d : Fin D) {α : ℝ} (hα : 0 < α)
    (fL fR : MultiIndexBound D M → ℝ) :
    hermiteHLLFlux D M uBar TBar d (-α) α fL fR =
      NumericalAnalysis.FiniteVolume.laxFriedrichsFlux
        (fun w ↦ convectionMatrix D M uBar TBar d *ᵥ w) α fL fR :=
  NumericalAnalysis.FiniteVolume.hllFlux_symm_eq_laxFriedrichsFlux
    (fun w ↦ convectionMatrix D M uBar TBar d *ᵥ w) hα fL fR

/-- Multi-dimensional finite-volume convection step `\eqref{eq:FVM}` on cell grid `Fin D → ℤ`:
$\mathbf{f}_k^{n+1,\ast} = \mathbf{f}_k^n - \sum_{d=1}^D \frac{\Delta t}{\Delta x_d}
(\mathbf{F}_{k + \frac{1}{2} e_d}^n - \mathbf{F}_{k - \frac{1}{2} e_d}^n)$. -/
noncomputable def hermiteFVMConvectionStep (D M : ℕ) (dt : ℝ) (dx : Fin D → ℝ)
    (fCurr : (Fin D → ℤ) → MultiIndexBound D M → ℝ)
    (flux : Fin D → (Fin D → ℤ) → MultiIndexBound D M → ℝ) (k : Fin D → ℤ) :
    MultiIndexBound D M → ℝ :=
  fCurr k - ∑ d : Fin D, (dt / dx d) • (flux d k - flux d (Function.update k d (k d - 1)))

/-- Definitional unfolding of `hermiteFVMConvectionStep`. -/
theorem hermiteFVMConvectionStep_def (D M : ℕ) (dt : ℝ) (dx : Fin D → ℝ)
    (fCurr : (Fin D → ℤ) → MultiIndexBound D M → ℝ)
    (flux : Fin D → (Fin D → ℤ) → MultiIndexBound D M → ℝ) (k : Fin D → ℤ) :
    hermiteFVMConvectionStep D M dt dx fCurr flux k =
      fCurr k -
        ∑ d : Fin D, (dt / dx d) • (flux d k - flux d (Function.update k d (k d - 1))) := by rfl

@[simp, grind =]
lemma hermiteFVMConvectionStep_apply (D M : ℕ) (dt : ℝ) (dx : Fin D → ℝ)
    (fCurr : (Fin D → ℤ) → MultiIndexBound D M → ℝ)
    (flux : Fin D → (Fin D → ℤ) → MultiIndexBound D M → ℝ) (k : Fin D → ℤ)
    (α : MultiIndexBound D M) :
    hermiteFVMConvectionStep D M dt dx fCurr flux k α =
      fCurr k α - ∑ d : Fin D,
        (dt / dx d) * (flux d k α - flux d (Function.update k d (k d - 1)) α) := by
  simp [hermiteFVMConvectionStep_def]

/-- Constant-state preservation for the multi-dimensional finite-volume HLL update when `sL < sR`.
-/
theorem hermiteFVMConvectionStep_const (D M : ℕ) (dt : ℝ) (dx : Fin D → ℝ)
    (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) {sL sR : ℝ} (hs : sL < sR)
    (c : MultiIndexBound D M → ℝ) (k : Fin D → ℤ) :
    hermiteFVMConvectionStep D M dt dx (fun _ ↦ c)
        (fun d _ ↦ hermiteHLLFlux D M uBar TBar d sL sR c c) k = c := by
  simp [hermiteFVMConvectionStep_def, hermiteHLLFlux_self D M uBar TBar _ hs c]

/-- In one spatial dimension (`D = 1`), `hermiteFVMConvectionStep` reduces identically to the
canonical `NumericalAnalysis.FiniteVolume.conservativeUpdate`. -/
theorem hermiteFVMConvectionStep_one_eq_conservativeUpdate (M : ℕ) (dt : ℝ) (dx : Fin 1 → ℝ)
    (fCurr : (Fin 1 → ℤ) → MultiIndexBound 1 M → ℝ)
    (flux : Fin 1 → (Fin 1 → ℤ) → MultiIndexBound 1 M → ℝ) (j : ℤ) :
    hermiteFVMConvectionStep 1 M dt dx fCurr flux (fun _ ↦ j) =
      NumericalAnalysis.FiniteVolume.conservativeUpdate dt (dx 0)
        (fun i ↦ fCurr (fun _ ↦ i)) (fun i ↦ flux 0 (fun _ ↦ i)) j := by
  rw [hermiteFVMConvectionStep_def, NumericalAnalysis.FiniteVolume.conservativeUpdate_def,
    Fin.sum_univ_one]
  have hup : Function.update (fun _ : Fin 1 ↦ j) 0 (j - 1) = fun _ ↦ j - 1 := by
    ext i; rw [Fin.eq_zero i, Function.update_self]
  rw [hup]

private lemma sum_piFinset_update_telescoping {D : ℕ} {E : Type*} [AddCommGroup E]
    (kMin kMax : Fin D → ℤ) (hk : ∀ i : Fin D, kMin i ≤ kMax i)
    (d : Fin D) (F : (Fin D → ℤ) → E) :
    let box := Fintype.piFinset fun i : Fin D ↦ Finset.Icc (kMin i) (kMax i)
    let rest := Fintype.piFinset fun i : {i : Fin D // i ≠ d} ↦ Finset.Icc (kMin i.1) (kMax i.1)
    ∑ k ∈ box, (F k - F (Function.update k d (k d - 1))) =
      ∑ r ∈ rest, (F (fun i ↦ if h : i = d then kMax d else r ⟨i, h⟩) -
        F (fun i ↦ if h : i = d then kMin d - 1 else r ⟨i, h⟩)) := by
  intro box rest
  let merge : ℤ × ({i : Fin D // i ≠ d} → ℤ) → (Fin D → ℤ) :=
    fun p i ↦ if h : i = d then p.1 else p.2 ⟨i, h⟩
  have hbij :
      ∑ k ∈ box, (F k - F (Function.update k d (k d - 1))) =
        ∑ p ∈ Finset.Icc (kMin d) (kMax d) ×ˢ rest,
          (F (merge p) - F (Function.update (merge p) d (merge p d - 1))) := by
    symm
    refine Finset.sum_bij (fun p _ ↦ merge p) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product, Finset.mem_Icc, Fintype.mem_piFinset] at hp
      rw [Fintype.mem_piFinset]
      intro i
      dsimp only [merge]
      split_ifs with h
      · subst h; exact Finset.mem_Icc.mpr hp.1
      · exact hp.2 ⟨i, h⟩
    · rintro ⟨m1, r1⟩ _ ⟨m2, r2⟩ _ heq
      have hm : m1 = m2 := by
        have hd := congrFun heq d
        simpa [merge] using hd
      refine Prod.ext hm ?_
      ext j
      have hjv := congrFun heq j.1
      dsimp only [merge] at hjv
      split_ifs at hjv with h
      · exact absurd h j.2
      · exact hjv
    · intro k hk_box
      rw [Fintype.mem_piFinset] at hk_box
      refine ⟨(k d, fun i ↦ k i.1), Finset.mem_product.mpr ⟨hk_box d, Fintype.mem_piFinset.mpr
        fun i ↦ hk_box i.1⟩, ?_⟩
      ext i; dsimp only [merge]; split_ifs with h <;> simp [h]
    · intro p _; rfl
  rw [hbij, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hupd : ∀ m : ℤ,
      Function.update (merge (m, r)) d (merge (m, r) d - 1) = merge (m - 1, r) := fun m ↦ by
    ext i
    by_cases h : i = d
    · subst h; simp [merge]
    · simp [merge, h]
  have htele : ∑ m ∈ Finset.Icc (kMin d) (kMax d),
        (F (merge (m, r)) - F (Function.update (merge (m, r)) d (merge (m, r) d - 1))) =
      ∑ m ∈ Finset.Icc (kMin d) (kMax d), (F (merge (m, r)) - F (merge (m - 1, r))) :=
    Finset.sum_congr rfl fun m _ ↦ by rw [hupd m]
  rw [htele,
    NumericalAnalysis.FiniteVolume.sum_Icc_sub_pred_int (fun m ↦ F (merge (m, r))) (hk d)]

/-- Exact multi-dimensional box-sum telescoping conservation law for `hermiteFVMConvectionStep`. -/
theorem sum_box_hermiteFVMConvectionStep (D M : ℕ) (dt : ℝ) (dx : Fin D → ℝ)
    (fCurr : (Fin D → ℤ) → MultiIndexBound D M → ℝ)
    (flux : Fin D → (Fin D → ℤ) → MultiIndexBound D M → ℝ)
    {kMin kMax : Fin D → ℤ} (hk : ∀ d : Fin D, kMin d ≤ kMax d) :
    let box := Fintype.piFinset fun d : Fin D ↦ Finset.Icc (kMin d) (kMax d)
    ∑ k ∈ box, hermiteFVMConvectionStep D M dt dx fCurr flux k =
      (∑ k ∈ box, fCurr k) - ∑ d : Fin D, (dt / dx d) •
        ∑ r ∈ Fintype.piFinset (fun i : {i : Fin D // i ≠ d} ↦ Finset.Icc (kMin i.1) (kMax i.1)),
          (flux d (fun i ↦ if h : i = d then kMax d else r ⟨i, h⟩) -
            flux d (fun i ↦ if h : i = d then kMin d - 1 else r ⟨i, h⟩)) := by
  intro box
  simp_rw [hermiteFVMConvectionStep_def]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Finset.smul_sum]
  congr 1
  exact sum_piFinset_update_telescoping kMin kMax hk d (flux d)

/-- Global discrete moment conservation over a rectangular grid box `box` whenever opposing
boundary fluxes match along every coordinate axis (e.g., periodic boundary conditions). -/
theorem sum_box_hermiteFVMConvectionStep_eq_of_flux_eq (D M : ℕ) (dt : ℝ) (dx : Fin D → ℝ)
    (fCurr : (Fin D → ℤ) → MultiIndexBound D M → ℝ)
    (flux : Fin D → (Fin D → ℤ) → MultiIndexBound D M → ℝ)
    {kMin kMax : Fin D → ℤ} (hk : ∀ d : Fin D, kMin d ≤ kMax d)
    (hflux : ∀ (d : Fin D) (k : Fin D → ℤ),
      flux d (Function.update k d (kMax d)) = flux d (Function.update k d (kMin d - 1))) :
    let box := Fintype.piFinset fun d : Fin D ↦ Finset.Icc (kMin d) (kMax d)
    ∑ k ∈ box, hermiteFVMConvectionStep D M dt dx fCurr flux k = ∑ k ∈ box, fCurr k := by
  intro box
  rw [sum_box_hermiteFVMConvectionStep D M dt dx fCurr flux hk]
  have hzero : (∑ d : Fin D, (dt / dx d) •
      ∑ r ∈ Fintype.piFinset (fun i : {i : Fin D // i ≠ d} ↦ Finset.Icc (kMin i.1) (kMax i.1)),
        (flux d (fun i ↦ if h : i = d then kMax d else r ⟨i, h⟩) -
          flux d (fun i ↦ if h : i = d then kMin d - 1 else r ⟨i, h⟩))) = 0 := by
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    have hinner :
        (∑ r ∈ Fintype.piFinset (fun i : {i : Fin D // i ≠ d} ↦ Finset.Icc (kMin i.1) (kMax i.1)),
          (flux d (fun i ↦ if h : i = d then kMax d else r ⟨i, h⟩) -
            flux d (fun i ↦ if h : i = d then kMin d - 1 else r ⟨i, h⟩))) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      let k0 : Fin D → ℤ := fun i ↦ if h : i = d then 0 else r ⟨i, h⟩
      have h1 : (fun i ↦ if h : i = d then kMax d else r ⟨i, h⟩) =
          Function.update k0 d (kMax d) := by
        ext i; by_cases h : i = d <;> simp [k0, h]
      have h2 : (fun i ↦ if h : i = d then kMin d - 1 else r ⟨i, h⟩) =
          Function.update k0 d (kMin d - 1) := by
        ext i; by_cases h : i = d <;> simp [k0, h]
      rw [h1, h2, hflux d k0, sub_self]
    rw [hinner, smul_zero]
  rw [hzero, sub_zero]

/-- Explicit cell-wise solution of the fully discretized collision step `\eqref{eq:col_fin}`:
$\mathbf{f}_k^{n+1} = \frac{\varepsilon}{\varepsilon + \Delta t} \mathbf{f}_k^{n+1,\ast} +
\frac{\Delta t}{\varepsilon + \Delta t} \boldsymbol{\mathcal{M}}_{q,k}^{n+1}$. -/
noncomputable def hermiteFVMCollisionStep (D M : ℕ) (dt ε : ℝ)
    (fStar MqNext : (Fin D → ℤ) → MultiIndexBound D M → ℝ) (k : Fin D → ℤ) :
    MultiIndexBound D M → ℝ :=
  imex1CollisionExplicit dt ε (fStar k) (MqNext k)

/-- Definitional unfolding of `hermiteFVMCollisionStep`. -/
theorem hermiteFVMCollisionStep_def (D M : ℕ) (dt ε : ℝ)
    (fStar MqNext : (Fin D → ℤ) → MultiIndexBound D M → ℝ) (k : Fin D → ℤ) :
    hermiteFVMCollisionStep D M dt ε fStar MqNext k =
      imex1CollisionExplicit dt ε (fStar k) (MqNext k) := by rfl

/-- Exact equivalence between the cell-wise implicit collision equation `\eqref{eq:col_fin}` and
`hermiteFVMCollisionStep` whenever `dt ≠ 0`, `ε ≠ 0`, and `ε + dt ≠ 0`. -/
theorem satisfiesBGKCollisionStep_iff_eq_fvmCollisionStep (D M : ℕ) {dt ε : ℝ}
    (hdt : dt ≠ 0) (hε : ε ≠ 0) (hsum : ε + dt ≠ 0)
    (fStar fNext MqNext : (Fin D → ℤ) → MultiIndexBound D M → ℝ) (k : Fin D → ℤ) :
    SatisfiesBGKCollisionStep dt ε (fStar k) (fNext k) (MqNext k) ↔
      fNext k = hermiteFVMCollisionStep D M dt ε fStar MqNext k :=
  satisfiesBGKCollisionStep_iff_eq_explicit hdt hε hsum (fStar k) (fNext k) (MqNext k)

/-- Asymptotic-preserving relaxation of the cell-wise collision step `\eqref{eq:col_fin}` as
`ε → 0⁺` for fixed `0 < dt`: `hermiteFVMCollisionStep D M dt ε fStar MqNext k → MqNext k`. -/
theorem tendsto_hermiteFVMCollisionStep_at_zero (D M : ℕ) {dt : ℝ} (hdt : 0 < dt)
    (fStar MqNext : (Fin D → ℤ) → MultiIndexBound D M → ℝ) (k : Fin D → ℤ) :
    Tendsto (fun ε : ℝ ↦ hermiteFVMCollisionStep D M dt ε fStar MqNext k)
      (𝓝[>] 0) (𝓝 (MqNext k)) :=
  tendsto_imex1CollisionExplicit_at_zero hdt (fStar k) (MqNext k)

end FiniteVolumeHLL

end Papers.arxiv_2312_16585

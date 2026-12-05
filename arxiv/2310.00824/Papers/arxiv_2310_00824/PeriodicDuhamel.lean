module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dianming Hou, Lili Ju, Zhonghua Qiao,
   "Energy-Dissipative Spectral Renormalization Exponential Integrator Method for Gradient Flow
   Problems", arXiv:2310.00824, https://arxiv.org/abs/2310.00824, DOI:
   https://doi.org/10.1137/23m158190x. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Compactness
public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.AdamsMoulton
public import Papers.arxiv_2310_00824.ContinuousTDSR

/-!
# Periodic Fourier Semi-Discretization, Duhamel Representation, and ETD-AM Quadratures

This module formalizes the periodic Fourier spectral projection $\Pi_{FS}$, the spatially
semi-discrete periodic TDSR system `\eqref{sem-d1}` and its exact modewise Duhamel representation,
the variable-step Exponential Time Differencing Adams--Moulton (ETD-AM) quadratures of orders
$1, 2, 3$ ($r = 0, 1, 2$) with $(r + 1)$-th order local consistency bounds, and the **Erratum 2**
sign and clamping counterexample for $r = 2$ alongside the sharp repaired positivity theorems for
$r = 0$ and $r = 1$ from Section 2.1 of Dianming Hou, Lili Ju, and Zhonghua Qiao,
*Energy-Dissipative Spectral Renormalization Exponential Integrator Method for Gradient Flow
Problems* (`arXiv:2310.00824`, `ETD-TDSR.tex`).

## Main declarations

* **Fourier spectral hypercube modes, projections, and spatially constant Sobolev states**:
  * `fourierBoxModes`, `fourierBoxProj`, `fourierBoxProj_idem`, `inner_toL2_fourierBoxProj_symm`,
    `periodicMean_fourierBoxProj`, `fourierBoxProjL2`, `fourierBoxProjL2_idem`,
    `fourierBoxProjL2_inner_symm`, `fourierBoxProjL2_periodicMean`, `periodicConstSobolev`,
    `coeFn_val_periodicConstSobolev`, `fourierBoxProj_periodicConstSobolev`.
* **Linearly stabilized symbols, semi-discrete periodic TDSR system, and Duhamel theorem**:
  * `allenCahnSymbol`, `cahnHilliardSymbol`, `stabilizedBulkTerm`, `periodicLinearStabilizedOp`,
    `IsPeriodicSemidiscreteTDSR`, `modewise_duhamel_formula`, `energy_ode_integral_formula`,
    `duhamel_of_isPeriodicSemidiscreteTDSR`,
    `exists_isPeriodicSemidiscreteTDSR_and_duhamel_witness`.
* **ETD-AM quadratures ($r = 0, 1, 2$), local consistency, Erratum 2, and Example 4.1 datum**:
  * `etdModeQuad`, `etdScalarQuad`, `etdModeQuad_etdAMNodes0`, `etdModeQuad_etdAMNodes1`,
    `etdModeQuad_etdAMNodes2`, `etdScalarQuad_etdAMNodes0`, `etdScalarQuad_etdAMNodes1`,
    `etdScalarQuad_etdAMNodes2`, `abs_integral_sub_etdModeQuad_le`,
    `abs_max_etdScalarQuad_sub_integral_le`, `etdScalarQuad_etdAMNodes0_nonneg_and_max`,
    `etdScalarQuad_etdAMNodes1_nonneg_and_max`, `erratum2_r2_beta_neg_and_clamping_counterexample`,
    `example41AllenCahnInitMode`, `example41AllenCahnInitMode_ne_zero`,
    `periodicMean_example41AllenCahnInitMode`, `norm_sq_example41AllenCahnInitMode_val`.

## Source correspondence

* `ETD-TDSR.tex`, Section 2.1, Example 4.1 & Section 4.2.1:
  * `\label{scase1}`, `\label{eq11}` (lines 145--185, 741--745):
    `fourierBoxModes`, `fourierBoxProj`, `fourierBoxProjL2`, `allenCahnSymbol`,
    `cahnHilliardSymbol`, `IsPeriodicSemidiscreteTDSR`, `modewise_duhamel_formula`,
    `energy_ode_integral_formula`, `duhamel_of_isPeriodicSemidiscreteTDSR`,
    `exists_isPeriodicSemidiscreteTDSR_and_duhamel_witness`.
  * `\label{int_num}`, `\label{int_num2}` (lines 187--248) & `\label{expl1}`
    (line 600):
    `etdModeQuad`, `etdScalarQuad`, `etdModeQuad_etdAMNodes*`, `etdScalarQuad_etdAMNodes*`,
    `abs_integral_sub_etdModeQuad_le`, `abs_max_etdScalarQuad_sub_integral_le`,
    `etdScalarQuad_etdAMNodes0_nonneg_and_max`, `etdScalarQuad_etdAMNodes1_nonneg_and_max`,
    `erratum2_r2_beta_neg_and_clamping_counterexample`, `example41AllenCahnInitMode`.

## Formalization Notes

* **Erratum 2 (`arXiv:2310.00824`, `ETD-TDSR.tex`, Section 2.1, lines 246--247)**:
  Lines 246--247 state that *"when $r=1$ and $2$, it is easy to verify that $\beta^{r,j}>0$ for
  $j=-1,\cdots,r-1$ and thus $\max\{\mathcal{I}^{\mu,r}_{2,n+1},0\}=\mathcal{I}^{\mu,r}_{2,n+1}$"*.
  While all scalar Adams--Moulton weights are strictly positive for $r = 0$ and $r = 1$
  (`etdScalarQuad_etdAMNodes0_nonneg_and_max`, `etdScalarQuad_etdAMNodes1_nonneg_and_max`), at
  $r = 2$ the tail weight $\beta^{2,1} = -\frac{\gamma_{n+1}^2 \Delta t_{n+1}}{6(1 + \gamma_{n+1})}$
  is strictly negative for all $\Delta t_n, \Delta t_{n+1} > 0$, and along the smooth 2D periodic
  Allen--Cahn trajectory `allenCahnTrajectory` on $[0, 2\pi]^2$ with $\Delta t_n = \Delta t_{n+1} =
  1$ at $t_n = 1$, $\mathcal{I}^{\mu,2}_{2,2} < 0$ so
  $\max\{\mathcal{I}^{\mu,2}_{2,2}, 0\} = 0 \ne \mathcal{I}^{\mu,2}_{2,2}$
  (`erratum2_r2_beta_neg_and_clamping_counterexample`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric NumericalAnalysis Set Topology UnitAddTorus
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2310_00824

/-! ### 1. Fourier Spectral Hypercube Modes, Projections, and Constant Sobolev States -/

section FourierBoxAndConstants

/-- Finite hypercube set $\{-N, \dots, N\}^d$ of spatial Fourier wavevectors in $\mathbb{Z}^d$ for
spectral truncation order `N : ℕ`. -/
def fourierBoxModes (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Definitional unfolding of `fourierBoxModes`. -/
theorem fourierBoxModes_def (d N : ℕ) :
    fourierBoxModes d N = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
  rfl

@[simp, grind =]
theorem mem_fourierBoxModes {d N : ℕ} {k : Fin d → ℤ} :
    k ∈ fourierBoxModes d N ↔ ∀ i : Fin d, -(N : ℤ) ≤ k i ∧ k i ≤ (N : ℤ) := by
  simp [fourierBoxModes_def]

/-- The zero wavevector `0` belongs to `fourierBoxModes d N` for every `d` and `N`. -/
theorem zero_mem_fourierBoxModes (d N : ℕ) : (0 : Fin d → ℤ) ∈ fourierBoxModes d N := by
  rw [mem_fourierBoxModes]
  exact fun _ ↦ ⟨neg_nonpos.2 (Nat.cast_nonneg N), Nat.cast_nonneg N⟩

/-- Negation invariance `-k ∈ fourierBoxModes d N ↔ k ∈ fourierBoxModes d N`. -/
theorem neg_mem_fourierBoxModes {d N : ℕ} {k : Fin d → ℤ} :
    -k ∈ fourierBoxModes d N ↔ k ∈ fourierBoxModes d N := by
  simp only [mem_fourierBoxModes, Pi.neg_apply]
  exact ⟨fun h i ↦ ⟨by linarith [(h i).2], by linarith [(h i).1]⟩,
    fun h i ↦ ⟨by linarith [(h i).2], by linarith [(h i).1]⟩⟩

private theorem fourierBoxModes_symmClosure (d N : ℕ) :
    fourierBoxModes d N ∪ (fourierBoxModes d N).image Neg.neg = fourierBoxModes d N := by
  ext k
  simp only [Finset.mem_union, Finset.mem_image]
  refine ⟨fun h ↦ h.elim id ?_, Or.inl⟩
  rintro ⟨j, hj, rfl⟩
  exact neg_mem_fourierBoxModes.2 hj

/-- Bounded Fourier spectral hypercube projection $\Pi_{FS}$ onto
$X_N(\Omega) = \mathrm{span}\{e^{2\pi i k \cdot x / L} : k \in \{-N, \dots, N\}^d\}$ on
`PeriodicSobolev d L m` (`ETD-TDSR.tex`, lines 149--155). -/
def fourierBoxProj (d : ℕ) (L : ℝ) [Fact (0 < L)] (m N : ℕ) :
    PeriodicSobolev d L m →L[ℝ] PeriodicSobolev d L m :=
  PeriodicSobolev.freqTruncCLM le_rfl (fourierBoxModes d N)

/-- Definitional unfolding of `fourierBoxProj`. -/
theorem fourierBoxProj_def (d : ℕ) (L : ℝ) [Fact (0 < L)] (m N : ℕ) :
    fourierBoxProj d L m N = PeriodicSobolev.freqTruncCLM le_rfl (fourierBoxModes d N) := by rfl

/-- Evaluation of `fourierBoxProj` in terms of `PeriodicSobolev.freqTrunc`. -/
theorem fourierBoxProj_apply (d : ℕ) (L : ℝ) [Fact (0 < L)] (m N : ℕ)
    (u : PeriodicSobolev d L m) :
    fourierBoxProj d L m N u = PeriodicSobolev.freqTrunc (fourierBoxModes d N) u := by
  rw [fourierBoxProj_def, PeriodicSobolev.freqTruncCLM_apply, PeriodicSobolev.toLower_refl]

@[simp]
theorem torusCosCoeff_fourierBoxProj (d : ℕ) (L : ℝ) [Fact (0 < L)] (m N : ℕ)
    (u : PeriodicSobolev d L m) (k : Fin d → ℤ) :
    torusCosCoeff (fourierBoxProj d L m N u).val k =
      if k ∈ fourierBoxModes d N then torusCosCoeff u.val k else 0 := by
  rw [fourierBoxProj_apply, PeriodicSobolev.torusCosCoeff_freqTrunc, fourierBoxModes_symmClosure]

@[simp]
theorem torusSinCoeff_fourierBoxProj (d : ℕ) (L : ℝ) [Fact (0 < L)] (m N : ℕ)
    (u : PeriodicSobolev d L m) (k : Fin d → ℤ) :
    torusSinCoeff (fourierBoxProj d L m N u).val k =
      if k ∈ fourierBoxModes d N then torusSinCoeff u.val k else 0 := by
  rw [fourierBoxProj_apply, PeriodicSobolev.torusSinCoeff_freqTrunc, fourierBoxModes_symmClosure]

/-- `fourierBoxProj` preserves cosine Fourier coefficients inside `fourierBoxModes d N`. -/
theorem torusCosCoeff_fourierBoxProj_of_mem {d : ℕ} {L : ℝ} [Fact (0 < L)] {m N : ℕ}
    (u : PeriodicSobolev d L m) {k : Fin d → ℤ} (hk : k ∈ fourierBoxModes d N) :
    torusCosCoeff (fourierBoxProj d L m N u).val k = torusCosCoeff u.val k := by
  rw [torusCosCoeff_fourierBoxProj]; simp [hk]

/-- `fourierBoxProj` annihilates cosine Fourier coefficients outside `fourierBoxModes d N`. -/
theorem torusCosCoeff_fourierBoxProj_of_not_mem {d : ℕ} {L : ℝ} [Fact (0 < L)] {m N : ℕ}
    (u : PeriodicSobolev d L m) {k : Fin d → ℤ} (hk : k ∉ fourierBoxModes d N) :
    torusCosCoeff (fourierBoxProj d L m N u).val k = 0 := by
  rw [torusCosCoeff_fourierBoxProj]; simp [hk]

/-- `fourierBoxProj` preserves sine Fourier coefficients inside `fourierBoxModes d N`. -/
theorem torusSinCoeff_fourierBoxProj_of_mem {d : ℕ} {L : ℝ} [Fact (0 < L)] {m N : ℕ}
    (u : PeriodicSobolev d L m) {k : Fin d → ℤ} (hk : k ∈ fourierBoxModes d N) :
    torusSinCoeff (fourierBoxProj d L m N u).val k = torusSinCoeff u.val k := by
  rw [torusSinCoeff_fourierBoxProj]; simp [hk]

/-- `fourierBoxProj` annihilates sine Fourier coefficients outside `fourierBoxModes d N`. -/
theorem torusSinCoeff_fourierBoxProj_of_not_mem {d : ℕ} {L : ℝ} [Fact (0 < L)] {m N : ℕ}
    (u : PeriodicSobolev d L m) {k : Fin d → ℤ} (hk : k ∉ fourierBoxModes d N) :
    torusSinCoeff (fourierBoxProj d L m N u).val k = 0 := by
  rw [torusSinCoeff_fourierBoxProj]; simp [hk]

/-- Idempotence $\Pi_{FS}(\Pi_{FS} u) = \Pi_{FS} u$ of `fourierBoxProj`. -/
@[simp]
theorem fourierBoxProj_idem (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m N : ℕ)
    (u : PeriodicSobolev d L m) :
    fourierBoxProj d L m N (fourierBoxProj d L m N u) = fourierBoxProj d L m N u := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_fourierBoxProj, torusCosCoeff_fourierBoxProj]
    by_cases hk : k ∈ fourierBoxModes d N <;> simp [hk]
  · rw [torusSinCoeff_fourierBoxProj, torusSinCoeff_fourierBoxProj]
    by_cases hk : k ∈ fourierBoxModes d N <;> simp [hk]

/-- $L^2([0, L]^d)$ self-adjointness $\langle \Pi_{FS} u, v \rangle_{L^2} = \langle u, \Pi_{FS} v
\rangle_{L^2}$ of `fourierBoxProj`. -/
theorem inner_toL2_fourierBoxProj_symm (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m N : ℕ)
    (u v : PeriodicSobolev d L m) :
    ⟪PeriodicSobolev.toL2 (fourierBoxProj d L m N u), PeriodicSobolev.toL2 v⟫_ℝ =
      ⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 (fourierBoxProj d L m N v)⟫_ℝ := by
  simp only [PeriodicSobolev.toL2_apply]
  have h1 := hasSum_inner_periodicBoxMeasure hL.out (fourierBoxProj d L m N u).val v.val
  have h2 := hasSum_inner_periodicBoxMeasure hL.out u.val (fourierBoxProj d L m N v).val
  refine (h1.congr_fun fun k ↦ ?_).unique h2
  rw [torusCosCoeff_fourierBoxProj, torusSinCoeff_fourierBoxProj,
    torusCosCoeff_fourierBoxProj, torusSinCoeff_fourierBoxProj]
  by_cases hk : k ∈ fourierBoxModes d N <;> simp [hk]

/-- Spatial mean preservation `periodicMean (fourierBoxProj d L m N u).val = periodicMean u.val`. -/
@[simp]
theorem periodicMean_val_fourierBoxProj (d : ℕ) (L : ℝ) [Fact (0 < L)] (m N : ℕ)
    (u : PeriodicSobolev d L m) :
    periodicMean (fourierBoxProj d L m N u).val = periodicMean u.val := by
  rw [periodicMean_def, periodicMean_def,
    torusCosCoeff_fourierBoxProj_of_mem u (zero_mem_fourierBoxModes d N)]

/-- Spatial mean preservation $\mathrm{mean}(\Pi_{FS} u) = \mathrm{mean}(u)$ on `[0, L]^d`. -/
theorem periodicMean_fourierBoxProj (d : ℕ) (L : ℝ) [Fact (0 < L)] (m N : ℕ)
    (u : PeriodicSobolev d L m) :
    periodicMean (PeriodicSobolev.toL2 (fourierBoxProj d L m N u)) =
      periodicMean (PeriodicSobolev.toL2 u) := by
  simp only [PeriodicSobolev.toL2_apply, periodicMean_val_fourierBoxProj]

private def liftL2ToSobolevZero (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] :
    Lp ℝ 2 (periodicBoxMeasure d L) →L[ℝ] PeriodicSobolev d L 0 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u, memPeriodicSobolev_zero_order hL.out u⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun u ↦ by
      rw [one_mul]
      change ‖(⟨u, memPeriodicSobolev_zero_order hL.out u⟩ : PeriodicSobolev d L 0)‖ ≤ ‖u‖
      rw [PeriodicSobolev.norm_zero_order, PeriodicSobolev.toL2_apply])

/-- Bounded orthogonal $L^2([0, L]^d)$ Fourier projection $\Pi_{FS}$ onto `fourierBoxModes d N`
(`ETD-TDSR.tex`, lines 152--155). -/
def fourierBoxProjL2 (d : ℕ) (L : ℝ) [Fact (0 < L)] (N : ℕ) :
    Lp ℝ 2 (periodicBoxMeasure d L) →L[ℝ] Lp ℝ 2 (periodicBoxMeasure d L) :=
  PeriodicSobolev.toL2.comp ((fourierBoxProj d L 0 N).comp (liftL2ToSobolevZero d L))

/-- Definitional characterization of `fourierBoxProjL2` via `fourierBoxProj d L 0 N`. -/
theorem fourierBoxProjL2_def (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (N : ℕ)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    fourierBoxProjL2 d L N u =
      PeriodicSobolev.toL2 (fourierBoxProj d L 0 N ⟨u, memPeriodicSobolev_zero_order hL.out u⟩) :=
  by rfl

@[simp]
theorem torusCosCoeff_fourierBoxProjL2 {d : ℕ} {L : ℝ} [Fact (0 < L)] {N : ℕ}
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    torusCosCoeff (fourierBoxProjL2 d L N u) k =
      if k ∈ fourierBoxModes d N then torusCosCoeff u k else 0 := by
  rw [fourierBoxProjL2_def, PeriodicSobolev.toL2_apply, torusCosCoeff_fourierBoxProj]

@[simp]
theorem torusSinCoeff_fourierBoxProjL2 {d : ℕ} {L : ℝ} [Fact (0 < L)] {N : ℕ}
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    torusSinCoeff (fourierBoxProjL2 d L N u) k =
      if k ∈ fourierBoxModes d N then torusSinCoeff u k else 0 := by
  rw [fourierBoxProjL2_def, PeriodicSobolev.toL2_apply, torusSinCoeff_fourierBoxProj]

@[simp, grind =]
theorem fourierBoxProjL2_idem {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {N : ℕ}
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    fourierBoxProjL2 d L N (fourierBoxProjL2 d L N u) = fourierBoxProjL2 d L N u := by
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [torusCosCoeff_fourierBoxProjL2]; split_ifs <;> rfl
  · simp only [torusSinCoeff_fourierBoxProjL2]; split_ifs <;> rfl

/-- $L^2([0, L]^d)$ self-adjointness of `fourierBoxProjL2`. -/
theorem fourierBoxProjL2_inner_symm {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {N : ℕ}
    (u v : Lp ℝ 2 (periodicBoxMeasure d L)) :
    ⟪fourierBoxProjL2 d L N u, v⟫_ℝ = ⟪u, fourierBoxProjL2 d L N v⟫_ℝ := by
  refine (hasSum_inner_periodicBoxMeasure hL.out _ _).unique
    ((hasSum_inner_periodicBoxMeasure hL.out _ _).congr_fun fun k ↦ ?_)
  simp only [torusCosCoeff_fourierBoxProjL2, torusSinCoeff_fourierBoxProjL2]
  split_ifs <;> ring

@[simp, grind =]
theorem fourierBoxProjL2_periodicMean {d : ℕ} {L : ℝ} [Fact (0 < L)] {N : ℕ}
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    periodicMean (fourierBoxProjL2 d L N u) = periodicMean u := by
  rw [periodicMean_def, periodicMean_def, torusCosCoeff_fourierBoxProjL2,
    ite_eq_left_iff.2 fun h ↦ (h (zero_mem_fourierBoxModes d N)).elim]

/-- Spatially constant field $x \mapsto c$ as an element of $H^m_{\mathrm{per}}([0, L]^d)$. -/
def periodicConstSobolev (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) (c : ℝ) :
    PeriodicSobolev d L m :=
  ⟨Lp.const 2 (periodicBoxMeasure d L) c, by
    have hae : (Lp.const 2 (periodicBoxMeasure d L) c : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume]
        Function.const _ c := (ae_periodicBoxMeasure_iff hL.out).1 (Lp.coeFn_const 2 _ c)
    rw [memPeriodicSobolev_iff]
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    rw [Finset.mem_singleton] at hk
    rw [torusCosCoeff_congr_ae hae,
      show Function.const (UnitAddTorus (Fin d)) c = fun _ ↦ c from rfl,
      torusCosCoeff_const, torusSinCoeff_congr_ae hae,
      show Function.const (UnitAddTorus (Fin d)) c = fun _ ↦ c from rfl,
      torusSinCoeff_const]
    simp [hk]⟩

/-- Definitional characterization of `(periodicConstSobolev d L m c).val`. -/
theorem periodicConstSobolev_def (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) (c : ℝ) :
    (periodicConstSobolev d L m c).val = Lp.const 2 (periodicBoxMeasure d L) c := by rfl

/-- Almost-everywhere constant evaluation of `(periodicConstSobolev d L m c).val`. -/
theorem coeFn_val_periodicConstSobolev {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ} (c : ℝ) :
    ((periodicConstSobolev d L m c).val : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L]
      fun _ ↦ c :=
  Lp.coeFn_const 2 (periodicBoxMeasure d L) c

@[simp]
theorem torusCosCoeff_periodicConstSobolev {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (c : ℝ) (k : Fin d → ℤ) :
    torusCosCoeff (periodicConstSobolev d L m c).val k = if k = 0 then c else 0 := by
  rw [torusCosCoeff_congr_ae
    ((ae_periodicBoxMeasure_iff hL.out).1 (coeFn_val_periodicConstSobolev c)), torusCosCoeff_const]

@[simp]
theorem torusSinCoeff_periodicConstSobolev {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (c : ℝ) (k : Fin d → ℤ) :
    torusSinCoeff (periodicConstSobolev d L m c).val k = 0 := by
  rw [torusSinCoeff_congr_ae
    ((ae_periodicBoxMeasure_iff hL.out).1 (coeFn_val_periodicConstSobolev c)), torusSinCoeff_const]

@[simp, grind =]
theorem periodicConstSobolev_zero (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) :
    periodicConstSobolev d L m 0 = 0 := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_periodicConstSobolev, PeriodicSobolev.val_zero,
      torusCosCoeff_zero_periodic hL.out]; simp
  · rw [torusSinCoeff_periodicConstSobolev, PeriodicSobolev.val_zero,
      torusSinCoeff_zero_periodic hL.out]

/-- Linearity of `periodicConstSobolev` under addition. -/
theorem periodicConstSobolev_add (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) (c₁ c₂ : ℝ) :
    periodicConstSobolev d L m (c₁ + c₂) =
      periodicConstSobolev d L m c₁ + periodicConstSobolev d L m c₂ := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [PeriodicSobolev.val_add, torusCosCoeff_add_periodic hL.out]
    simp only [torusCosCoeff_periodicConstSobolev]; split_ifs <;> ring
  · rw [PeriodicSobolev.val_add, torusSinCoeff_add_periodic hL.out]; simp

/-- Linearity of `periodicConstSobolev` under scalar multiplication. -/
theorem periodicConstSobolev_smul (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) (a c : ℝ) :
    periodicConstSobolev d L m (a * c) = a • periodicConstSobolev d L m c := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic hL.out]
    simp only [torusCosCoeff_periodicConstSobolev]; split_ifs <;> ring
  · rw [PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic hL.out]; simp

@[simp, grind =]
theorem periodicConstSobolev_toLower {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m₁ m₂ : ℕ}
    (h : m₁ ≤ m₂) (c : ℝ) :
    PeriodicSobolev.toLower h (periodicConstSobolev d L m₂ c) = periodicConstSobolev d L m₁ c := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_) <;> simp

@[simp, grind =]
theorem periodicConstSobolev_periodicMean {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ} (c : ℝ) :
    periodicMean (periodicConstSobolev d L m c).val = c := by
  rw [periodicMean_def, torusCosCoeff_periodicConstSobolev]; simp

@[simp, grind =]
theorem fourierBoxProj_periodicConstSobolev {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m N : ℕ} (c : ℝ) :
    fourierBoxProj d L m N (periodicConstSobolev d L m c) = periodicConstSobolev d L m c := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_fourierBoxProj, torusCosCoeff_periodicConstSobolev]
    by_cases hk : k = 0 <;> simp [hk]
  · simp

end FourierBoxAndConstants

/-! ### 2. Stabilized Symbols, Semi-Discrete Periodic TDSR System, and Duhamel Law -/

section SymbolAndDuhamel

/-- Stabilized Fourier symbol $\mathcal{L}_k = -\varepsilon^2 |2\pi k / L|^2 - s$ of the linear
operator $\varepsilon^2 \Delta - s I$ at wavevector `k : Fin d → ℤ` (`ETD-TDSR.tex`, line 179). -/
def allenCahnSymbol {d : ℕ} (L ε s : ℝ) (k : Fin d → ℤ) : ℝ :=
  -(ε ^ 2) * periodicFreqSq L k - s

/-- Definitional unfolding of `allenCahnSymbol`. -/
theorem allenCahnSymbol_def {d : ℕ} (L ε s : ℝ) (k : Fin d → ℤ) :
    allenCahnSymbol L ε s k = -(ε ^ 2) * periodicFreqSq L k - s := by rfl

@[simp]
theorem allenCahnSymbol_neg_k {d : ℕ} (L ε s : ℝ) (k : Fin d → ℤ) :
    allenCahnSymbol L ε s (-k) = allenCahnSymbol L ε s k := by
  rw [allenCahnSymbol_def, allenCahnSymbol_def, periodicFreqSq_neg]

@[simp]
theorem allenCahnSymbol_zero_mode {d : ℕ} (L ε s : ℝ) :
    allenCahnSymbol L ε s (0 : Fin d → ℤ) = -s := by
  rw [allenCahnSymbol_def, periodicFreqSq_zero, mul_zero, zero_sub]

/-- Nonpositivity $\mathcal{L}_k \le 0$ whenever the stabilizing parameter satisfies $0 \le s$. -/
theorem allenCahnSymbol_nonpos {d : ℕ} (L ε : ℝ) {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) :
    allenCahnSymbol L ε s k ≤ 0 := by
  rw [allenCahnSymbol_def]
  linarith [mul_nonneg (sq_nonneg ε) (periodicFreqSq_nonneg L k)]

/-- Strict negativity $\mathcal{L}_k < 0$ whenever the stabilizing parameter satisfies $0 < s$. -/
theorem allenCahnSymbol_neg_of_pos {d : ℕ} (L ε : ℝ) {s : ℝ} (hs : 0 < s) (k : Fin d → ℤ) :
    allenCahnSymbol L ε s k < 0 := by
  rw [allenCahnSymbol_def]
  linarith [mul_nonneg (sq_nonneg ε) (periodicFreqSq_nonneg L k)]

/-- Stabilized Fourier symbol $\mathcal{L}^{\mathrm{CH}}_k = -|2\pi k / L|^2 (\varepsilon^2
|2\pi k / L|^2 + s)$ of the fourth-order Cahn--Hilliard linear operator
$\Delta(-\varepsilon^2 \Delta + s I)$ on periodic tori (`ETD-TDSR.tex`, Section 4.2.1, line 742). -/
def cahnHilliardSymbol {d : ℕ} (L ε s : ℝ) (k : Fin d → ℤ) : ℝ :=
  -periodicFreqSq L k * (ε ^ 2 * periodicFreqSq L k + s)

/-- Definitional unfolding of `cahnHilliardSymbol`. -/
theorem cahnHilliardSymbol_def {d : ℕ} (L ε s : ℝ) (k : Fin d → ℤ) :
    cahnHilliardSymbol L ε s k = -periodicFreqSq L k * (ε ^ 2 * periodicFreqSq L k + s) := by rfl

@[simp]
theorem cahnHilliardSymbol_neg_k {d : ℕ} (L ε s : ℝ) (k : Fin d → ℤ) :
    cahnHilliardSymbol L ε s (-k) = cahnHilliardSymbol L ε s k := by
  rw [cahnHilliardSymbol_def, cahnHilliardSymbol_def, periodicFreqSq_neg]

@[simp, grind =]
theorem cahnHilliardSymbol_zero_mode {d : ℕ} (L ε s : ℝ) :
    cahnHilliardSymbol L ε s (0 : Fin d → ℤ) = 0 := by
  rw [cahnHilliardSymbol_def, periodicFreqSq_zero, neg_zero, zero_mul]

/-- Nonpositivity $\mathcal{L}^{\mathrm{CH}}_k \le 0$ whenever $0 \le s$. -/
theorem cahnHilliardSymbol_nonpos {d : ℕ} (L ε : ℝ) {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) :
    cahnHilliardSymbol L ε s k ≤ 0 := by
  rw [cahnHilliardSymbol_def]
  have hfreq := periodicFreqSq_nonneg L k
  have hfac : 0 ≤ ε ^ 2 * periodicFreqSq L k + s :=
    add_nonneg (mul_nonneg (sq_nonneg ε) hfreq) hs
  nlinarith

/-- Linearly stabilized bulk nonlinearity $\mathcal{N}(u) = f(u) - s u$ (`ETD-TDSR.tex`,
line 163). -/
def stabilizedBulkTerm (s : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  f u - s * u

/-- Definitional unfolding of `stabilizedBulkTerm`. -/
theorem stabilizedBulkTerm_def (s : ℝ) (f : ℝ → ℝ) :
    stabilizedBulkTerm s f = fun u ↦ f u - s * u := by rfl

@[simp, grind =]
theorem stabilizedBulkTerm_apply (s : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    stabilizedBulkTerm s f u = f u - s * u := by rfl

/-- Bounded linear operator $\varepsilon^2 \Delta - s I : H^2_{\mathrm{per}}([0, L]^d) \to
L^2([0, L]^d)$ appearing in `\eqref{prob1a}` and `\eqref{sem-d1}` (`ETD-TDSR.tex`, lines 141, 159).
-/
def periodicLinearStabilizedOp (d : ℕ) (L ε s : ℝ) [Fact (0 < L)] :
    PeriodicSobolev d L 2 →L[ℝ] Lp ℝ 2 (periodicBoxMeasure d L) :=
  (ε ^ 2) • (PeriodicSobolev.toL2.comp (periodicLaplacianL d L 0)) - s • PeriodicSobolev.toL2

/-- Definitional unfolding of `periodicLinearStabilizedOp`. -/
theorem periodicLinearStabilizedOp_def (d : ℕ) (L ε s : ℝ) [Fact (0 < L)]
    (u : PeriodicSobolev d L 2) :
    periodicLinearStabilizedOp d L ε s u =
      (ε ^ 2) • PeriodicSobolev.toL2 (periodicLaplacianL d L 0 u) - s • PeriodicSobolev.toL2 u :=
  by rfl

@[simp]
theorem torusCosCoeff_periodicLinearStabilizedOp {d : ℕ} {L ε s : ℝ} [hL : Fact (0 < L)]
    (u : PeriodicSobolev d L 2) (k : Fin d → ℤ) :
    torusCosCoeff (periodicLinearStabilizedOp d L ε s u) k =
      allenCahnSymbol L ε s k * torusCosCoeff u.val k := by
  rw [periodicLinearStabilizedOp_def, torusCosCoeff_sub_periodic hL.out,
    torusCosCoeff_smul_periodic hL.out, torusCosCoeff_smul_periodic hL.out,
    PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply, torusCosCoeff_periodicLaplacianL,
    allenCahnSymbol_def]
  ring

@[simp]
theorem torusSinCoeff_periodicLinearStabilizedOp {d : ℕ} {L ε s : ℝ} [hL : Fact (0 < L)]
    (u : PeriodicSobolev d L 2) (k : Fin d → ℤ) :
    torusSinCoeff (periodicLinearStabilizedOp d L ε s u) k =
      allenCahnSymbol L ε s k * torusSinCoeff u.val k := by
  rw [periodicLinearStabilizedOp_def, torusSinCoeff_sub_periodic hL.out,
    torusSinCoeff_smul_periodic hL.out, torusSinCoeff_smul_periodic hL.out,
    PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply, torusSinCoeff_periodicLaplacianL,
    allenCahnSymbol_def]
  ring

/-- **Spatially semi-discrete periodic Fourier spectral TDSR system** (`\eqref{sem-d1}`, lines
156--163, unified with enforcing parameter $\theta \in \mathbb{R}$, specializing to `\eqref{sem-d1}`
at $\theta = 0$): given initial datum $\phi_0 \in H^2_{\mathrm{per}}([0, L]^d)$, find $R(t)$ and
$\psi_N(t) \in X_N(\Omega)$ on $[0, T]$ with $R(0) = 1$, $\psi_N(0) = \Pi_{FS}\phi_0$,
$\partial_t(R\psi_N) = (\varepsilon^2 \Delta - s)(R\psi_N) - \Pi_{FS}\mathcal{N}(R\psi_N)$, and
$\frac{d}{dt}(E[R\psi_N] + \theta R^2) = -\|\mu(R\psi_N)\|_{L^2}^2$ on $(0, T)$. -/
def IsPeriodicSemidiscreteTDSR (d : ℕ) (L : ℝ) [Fact (0 < L)] (N : ℕ) (ε s : ℝ) (F : ℝ → ℝ)
    (fOp : Lp ℝ 2 (periodicBoxMeasure d L) → Lp ℝ 2 (periodicBoxMeasure d L))
    (θ : ℝ) (φ₀ : PeriodicSobolev d L 2) (T : ℝ)
    (R : ℝ → ℝ) (ψ_N : ℝ → PeriodicSobolev d L 2) : Prop :=
  R 0 = 1 ∧
    ψ_N 0 = fourierBoxProj d L 2 N φ₀ ∧
    (∀ t ∈ Set.Icc 0 T, fourierBoxProj d L 2 N (ψ_N t) = ψ_N t) ∧
    (∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun τ ↦ PeriodicSobolev.toL2 (R τ • ψ_N τ))
        (periodicLinearStabilizedOp d L ε s (R t • ψ_N t) -
          fourierBoxProjL2 d L N
            (fOp (PeriodicSobolev.toL2 (R t • ψ_N t)) - s • PeriodicSobolev.toL2 (R t • ψ_N t)))
        t) ∧
    (∀ t ∈ Set.Ioo 0 T,
      HasDerivAt
        (fun τ ↦ ginzburgLandauEnergy d L ε F (PeriodicSobolev.toLower (by omega) (R τ • ψ_N τ)) +
          θ * (R τ) ^ 2)
        (-‖chemicalPotentialL2 d L ε (R t • ψ_N t)
          (fOp (PeriodicSobolev.toL2 (R t • ψ_N t)))‖ ^ 2) t)

/-- Definitional unfolding of `IsPeriodicSemidiscreteTDSR`. -/
theorem isPeriodicSemidiscreteTDSR_def (d : ℕ) (L : ℝ) [Fact (0 < L)] (N : ℕ) (ε s : ℝ)
    (F : ℝ → ℝ) (fOp : Lp ℝ 2 (periodicBoxMeasure d L) → Lp ℝ 2 (periodicBoxMeasure d L))
    (θ : ℝ) (φ₀ : PeriodicSobolev d L 2) (T : ℝ)
    (R : ℝ → ℝ) (ψ_N : ℝ → PeriodicSobolev d L 2) :
    IsPeriodicSemidiscreteTDSR d L N ε s F fOp θ φ₀ T R ψ_N =
      (R 0 = 1 ∧
        ψ_N 0 = fourierBoxProj d L 2 N φ₀ ∧
        (∀ t ∈ Set.Icc 0 T, fourierBoxProj d L 2 N (ψ_N t) = ψ_N t) ∧
        (∀ t ∈ Set.Ioo 0 T,
          HasDerivAt (fun τ ↦ PeriodicSobolev.toL2 (R τ • ψ_N τ))
            (periodicLinearStabilizedOp d L ε s (R t • ψ_N t) -
              fourierBoxProjL2 d L N
                (fOp (PeriodicSobolev.toL2 (R t • ψ_N t)) -
                  s • PeriodicSobolev.toL2 (R t • ψ_N t)))
            t) ∧
        (∀ t ∈ Set.Ioo 0 T,
          HasDerivAt
            (fun τ ↦ ginzburgLandauEnergy d L ε F
                (PeriodicSobolev.toLower (by omega) (R τ • ψ_N τ)) + θ * (R τ) ^ 2)
            (-‖chemicalPotentialL2 d L ε (R t • ψ_N t)
              (fOp (PeriodicSobolev.toL2 (R t • ψ_N t)))‖ ^ 2) t)) := by rfl

/-- **Semi-discrete modewise Duhamel variation-of-constants formula**: if $t_0 \le t_1$, scalar mode
trajectory $c$ and projected nonlinear forcing $g$ are continuous on $[t_0, t_1]$, and
$c'(\tau) = \lambda c(\tau) - g(\tau)$ on $(t_0, t_1)$, then
$c(t_1) = e^{(t_1 - t_0)\lambda} c(t_0) - \int_{t_0}^{t_1} e^{(t_1 - \tau)\lambda} g(\tau)\,d\tau$.
-/
theorem modewise_duhamel_formula {t₀ t₁ lam : ℝ} {c g : ℝ → ℝ} (ht : t₀ ≤ t₁)
    (hc : ContinuousOn c (Set.Icc t₀ t₁)) (hg : ContinuousOn g (Set.Icc t₀ t₁))
    (hode : ∀ τ ∈ Set.Ioo t₀ t₁, HasDerivAt c (lam * c τ - g τ) τ) :
    c t₁ = Real.exp ((t₁ - t₀) * lam) * c t₀ -
      ∫ τ in t₀..t₁, Real.exp ((t₁ - τ) * lam) * g τ := by
  let F : ℝ → ℝ := fun τ ↦ Real.exp ((t₁ - τ) * lam) * c τ
  have hexp_cont : Continuous fun τ : ℝ ↦ Real.exp ((t₁ - τ) * lam) := by fun_prop
  have hF_deriv : ∀ τ ∈ Set.Ioo t₀ t₁,
      HasDerivAt F (-(Real.exp ((t₁ - τ) * lam) * g τ)) τ := fun τ hτ ↦ by
    have hexp_d : HasDerivAt (fun s ↦ Real.exp ((t₁ - s) * lam))
        (Real.exp ((t₁ - τ) * lam) * (-lam)) τ := by
      simpa only [neg_one_mul] using (((hasDerivAt_id' τ).const_sub t₁).mul_const lam).exp
    convert hexp_d.mul (hode τ hτ) using 1
    ring
  have hF_cont : ContinuousOn F (Set.Icc t₀ t₁) := hexp_cont.continuousOn.mul hc
  have hint : IntervalIntegrable (fun τ : ℝ ↦ -(Real.exp ((t₁ - τ) * lam) * g τ)) volume t₀ t₁ :=
    (hexp_cont.continuousOn.mul hg).neg.intervalIntegrable_of_Icc ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont hF_deriv hint
  rw [intervalIntegral.integral_neg, show F t₁ = c t₁ by simp [F]] at hftc
  linarith

/-- **Exact integral energy-rate identity**: if $t_0 \le t_1$, the modified energy trajectory
$\tau \mapsto E(R(\tau)\psi(\tau)) + \theta R(\tau)^2$ and dissipation trajectory
$\tau \mapsto D(R(\tau)\psi(\tau))$ are continuous on $[t_0, t_1]$, and
$\frac{d}{d\tau}\bigl(E(R(\tau)\psi(\tau)) + \theta R(\tau)^2\bigr) = -D(R(\tau)\psi(\tau))$ on
$(t_0, t_1)$, then
$E(R(t_1)\psi(t_1)) - E(R(t_0)\psi(t_0)) + \theta(R(t_1)^2 - R(t_0)^2) =
-\int_{t_0}^{t_1} D(R(\tau)\psi(\tau))\,d\tau$. -/
theorem energy_ode_integral_formula {V : Type*} [SMul ℝ V] {E D : V → ℝ} {θ t₀ t₁ : ℝ}
    {R : ℝ → ℝ} {ψ : ℝ → V} (ht : t₀ ≤ t₁)
    (hE_cont : ContinuousOn (fun τ ↦ E (R τ • ψ τ) + θ * (R τ) ^ 2) (Set.Icc t₀ t₁))
    (hD_cont : ContinuousOn (fun τ ↦ D (R τ • ψ τ)) (Set.Icc t₀ t₁))
    (hode : ∀ τ ∈ Set.Ioo t₀ t₁,
      HasDerivAt (fun s ↦ E (R s • ψ s) + θ * (R s) ^ 2) (-D (R τ • ψ τ)) τ) :
    E (R t₁ • ψ t₁) - E (R t₀ • ψ t₀) + θ * ((R t₁) ^ 2 - (R t₀) ^ 2) =
      -∫ τ in t₀..t₁, D (R τ • ψ τ) := by
  have hint : IntervalIntegrable (fun τ ↦ -D (R τ • ψ τ)) volume t₀ t₁ :=
    hD_cont.neg.intervalIntegrable_of_Icc ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hE_cont hode hint
  rw [intervalIntegral.integral_neg] at hftc
  linarith

private def l2CosCoeffCLM (d : ℕ) (L : ℝ) [Fact (0 < L)] (k : Fin d → ℤ) :
    Lp ℝ 2 (periodicBoxMeasure d L) →L[ℝ] ℝ :=
  (PeriodicSobolev.cosCoeffCLM (d := d) (L := L) (m := 0) k).comp (liftL2ToSobolevZero d L)

private def l2SinCoeffCLM (d : ℕ) (L : ℝ) [Fact (0 < L)] (k : Fin d → ℤ) :
    Lp ℝ 2 (periodicBoxMeasure d L) →L[ℝ] ℝ :=
  (PeriodicSobolev.sinCoeffCLM (d := d) (L := L) (m := 0) k).comp (liftL2ToSobolevZero d L)

private theorem l2CosCoeffCLM_apply {d : ℕ} {L : ℝ} [Fact (0 < L)] (k : Fin d → ℤ)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    l2CosCoeffCLM d L k u = torusCosCoeff u k := by
  simp [l2CosCoeffCLM, liftL2ToSobolevZero]

private theorem l2SinCoeffCLM_apply {d : ℕ} {L : ℝ} [Fact (0 < L)] (k : Fin d → ℤ)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    l2SinCoeffCLM d L k u = torusSinCoeff u k := by
  simp [l2SinCoeffCLM, liftL2ToSobolevZero]

/-- **Exact Duhamel system for the spatially semi-discrete periodic TDSR scheme** (`ETD-TDSR.tex`,
Section 2.1, lines 171--185): any solution `(R, ψ_N)` of `IsPeriodicSemidiscreteTDSR` on `[0, T]`
satisfies the exact modewise variation-of-constants equations for all Fourier modes
`k ∈ fourierBoxModes d N` and the exact integral energy dissipation balance over every subinterval
`[t₀, t₁] ⊆ [0, T]`. -/
theorem duhamel_of_isPeriodicSemidiscreteTDSR {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {N : ℕ}
    {ε s : ℝ} {F : ℝ → ℝ}
    {fOp : Lp ℝ 2 (periodicBoxMeasure d L) → Lp ℝ 2 (periodicBoxMeasure d L)}
    {θ : ℝ} {φ₀ : PeriodicSobolev d L 2} {T t₀ t₁ : ℝ}
    {R : ℝ → ℝ} {ψ_N : ℝ → PeriodicSobolev d L 2}
    (hsemi : IsPeriodicSemidiscreteTDSR d L N ε s F fOp θ φ₀ T R ψ_N)
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ T)
    (hu_cont : ContinuousOn (fun τ ↦ PeriodicSobolev.toL2 (R τ • ψ_N τ)) (Set.Icc t₀ t₁))
    (hN_cont : ContinuousOn
      (fun τ ↦ fOp (PeriodicSobolev.toL2 (R τ • ψ_N τ)) - s • PeriodicSobolev.toL2 (R τ • ψ_N τ))
      (Set.Icc t₀ t₁))
    (hE_cont : ContinuousOn
      (fun τ ↦ ginzburgLandauEnergy d L ε F (PeriodicSobolev.toLower (by omega) (R τ • ψ_N τ)) +
        θ * (R τ) ^ 2) (Set.Icc t₀ t₁))
    (hD_cont : ContinuousOn
      (fun τ ↦ ‖chemicalPotentialL2 d L ε (R τ • ψ_N τ)
        (fOp (PeriodicSobolev.toL2 (R τ • ψ_N τ)))‖ ^ 2) (Set.Icc t₀ t₁)) :
    (∀ k ∈ fourierBoxModes d N,
      (R t₁ * torusCosCoeff (ψ_N t₁).val k =
        Real.exp ((t₁ - t₀) * allenCahnSymbol L ε s k) * (R t₀ * torusCosCoeff (ψ_N t₀).val k) -
          ∫ τ in t₀..t₁, Real.exp ((t₁ - τ) * allenCahnSymbol L ε s k) *
            torusCosCoeff (fOp (PeriodicSobolev.toL2 (R τ • ψ_N τ)) -
              s • PeriodicSobolev.toL2 (R τ • ψ_N τ)) k) ∧
      (R t₁ * torusSinCoeff (ψ_N t₁).val k =
        Real.exp ((t₁ - t₀) * allenCahnSymbol L ε s k) * (R t₀ * torusSinCoeff (ψ_N t₀).val k) -
          ∫ τ in t₀..t₁, Real.exp ((t₁ - τ) * allenCahnSymbol L ε s k) *
            torusSinCoeff (fOp (PeriodicSobolev.toL2 (R τ • ψ_N τ)) -
              s • PeriodicSobolev.toL2 (R τ • ψ_N τ)) k)) ∧
    ginzburgLandauEnergy d L ε F (PeriodicSobolev.toLower (by omega) (R t₁ • ψ_N t₁)) -
      ginzburgLandauEnergy d L ε F (PeriodicSobolev.toLower (by omega) (R t₀ • ψ_N t₀)) +
      θ * ((R t₁) ^ 2 - (R t₀) ^ 2) =
      -∫ τ in t₀..t₁, ‖chemicalPotentialL2 d L ε (R τ • ψ_N τ)
        (fOp (PeriodicSobolev.toL2 (R τ • ψ_N τ)))‖ ^ 2 := by
  obtain ⟨-, -, -, hode_u, hode_E⟩ := hsemi
  have hsub_ioo : Set.Ioo t₀ t₁ ⊆ Set.Ioo 0 T :=
    fun τ hτ ↦ ⟨ht₀.trans_lt hτ.1, hτ.2.trans_le ht₁⟩
  refine ⟨fun k hk ↦ ⟨?_, ?_⟩,
    energy_ode_integral_formula (E := fun w ↦ ginzburgLandauEnergy d L ε F
        (PeriodicSobolev.toLower (by omega) w))
      (D := fun w ↦ ‖chemicalPotentialL2 d L ε w (fOp (PeriodicSobolev.toL2 w))‖ ^ 2)
      ht₀₁ hE_cont hD_cont fun τ hτ ↦ hode_E τ (hsub_ioo hτ)⟩
  · have hc_eq : (fun τ ↦ R τ * torusCosCoeff (ψ_N τ).val k) =
        (l2CosCoeffCLM d L k) ∘ (fun τ ↦ PeriodicSobolev.toL2 (R τ • ψ_N τ)) := by
      funext τ
      rw [Function.comp_apply, l2CosCoeffCLM_apply, PeriodicSobolev.toL2_apply,
        PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic hL.out]
    have hg_eq : (fun τ ↦ torusCosCoeff (fOp (PeriodicSobolev.toL2 (R τ • ψ_N τ)) -
          s • PeriodicSobolev.toL2 (R τ • ψ_N τ)) k) =
        (l2CosCoeffCLM d L k) ∘ (fun τ ↦ fOp (PeriodicSobolev.toL2 (R τ • ψ_N τ)) -
          s • PeriodicSobolev.toL2 (R τ • ψ_N τ)) := by
      funext τ; simp [l2CosCoeffCLM_apply]
    refine modewise_duhamel_formula ht₀₁
      (hc_eq ▸ (l2CosCoeffCLM d L k).continuous.comp_continuousOn hu_cont)
      (hg_eq ▸ (l2CosCoeffCLM d L k).continuous.comp_continuousOn hN_cont)
      fun τ hτ ↦ ?_
    rw [hc_eq]
    have hd := (l2CosCoeffCLM d L k).hasFDerivAt.comp_hasDerivAt τ (hode_u τ (hsub_ioo hτ))
    simpa only [l2CosCoeffCLM_apply, torusCosCoeff_sub_periodic hL.out,
      torusCosCoeff_periodicLinearStabilizedOp, torusCosCoeff_fourierBoxProjL2, hk, ↓reduceIte,
      PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic hL.out] using hd
  · have hs_eq : (fun τ ↦ R τ * torusSinCoeff (ψ_N τ).val k) =
        (l2SinCoeffCLM d L k) ∘ (fun τ ↦ PeriodicSobolev.toL2 (R τ • ψ_N τ)) := by
      funext τ
      rw [Function.comp_apply, l2SinCoeffCLM_apply, PeriodicSobolev.toL2_apply,
        PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic hL.out]
    have hg_eq : (fun τ ↦ torusSinCoeff (fOp (PeriodicSobolev.toL2 (R τ • ψ_N τ)) -
          s • PeriodicSobolev.toL2 (R τ • ψ_N τ)) k) =
        (l2SinCoeffCLM d L k) ∘ (fun τ ↦ fOp (PeriodicSobolev.toL2 (R τ • ψ_N τ)) -
          s • PeriodicSobolev.toL2 (R τ • ψ_N τ)) := by
      funext τ; simp [l2SinCoeffCLM_apply]
    refine modewise_duhamel_formula ht₀₁
      (hs_eq ▸ (l2SinCoeffCLM d L k).continuous.comp_continuousOn hu_cont)
      (hg_eq ▸ (l2SinCoeffCLM d L k).continuous.comp_continuousOn hN_cont)
      fun τ hτ ↦ ?_
    rw [hs_eq]
    have hd := (l2SinCoeffCLM d L k).hasFDerivAt.comp_hasDerivAt τ (hode_u τ (hsub_ioo hτ))
    simpa only [l2SinCoeffCLM_apply, torusSinCoeff_sub_periodic hL.out,
      torusSinCoeff_periodicLinearStabilizedOp, torusSinCoeff_fourierBoxProjL2, hk, ↓reduceIte,
      PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic hL.out] using hd

end SymbolAndDuhamel

/-! ### 3. Variable-Step ETD-AM Quadratures, Stencil Identities, Consistency, and Erratum 2 -/

section QuadraturesAndErratum2

/-- Exponentially weighted Lagrange Adams--Moulton quadrature
$\mathcal{I}_1^r = \sum_{j=0}^r \alpha^{(r,j-1)}(\lambda)\,v_j$ over $[t_0, t_1]$
(`\eqref{int_num1}`, line 240). -/
def etdModeQuad {r : ℕ} (t₀ t₁ lam : ℝ) (nodes : Fin (r + 1) → ℝ) (vals : Fin (r + 1) → ℝ) : ℝ :=
  ∑ j : Fin (r + 1), etdLagrangeWeight t₀ t₁ lam nodes j * vals j

/-- Definitional unfolding of `etdModeQuad`. -/
theorem etdModeQuad_def {r : ℕ} (t₀ t₁ lam : ℝ) (nodes : Fin (r + 1) → ℝ)
    (vals : Fin (r + 1) → ℝ) :
    etdModeQuad t₀ t₁ lam nodes vals =
      ∑ j : Fin (r + 1), etdLagrangeWeight t₀ t₁ lam nodes j * vals j := by rfl

/-- Unweighted scalar Lagrange Adams--Moulton quadrature
$\mathcal{I}_2^r = \sum_{j=0}^r \beta^{(r,j-1)}\,v_j$ over $[t_0, t_1]$ (`\eqref{int_num2}`,
line 241). -/
def etdScalarQuad {r : ℕ} (t₀ t₁ : ℝ) (nodes : Fin (r + 1) → ℝ) (vals : Fin (r + 1) → ℝ) : ℝ :=
  ∑ j : Fin (r + 1), lagrangeQuadWeight t₀ t₁ nodes j * vals j

/-- Definitional unfolding of `etdScalarQuad`. -/
theorem etdScalarQuad_def {r : ℕ} (t₀ t₁ : ℝ) (nodes : Fin (r + 1) → ℝ)
    (vals : Fin (r + 1) → ℝ) :
    etdScalarQuad t₀ t₁ nodes vals =
      ∑ j : Fin (r + 1), lagrangeQuadWeight t₀ t₁ nodes j * vals j := by rfl

@[simp, grind =]
theorem etdModeQuad_zero_lam {r : ℕ} (t₀ t₁ : ℝ) (nodes : Fin (r + 1) → ℝ)
    (vals : Fin (r + 1) → ℝ) :
    etdModeQuad t₀ t₁ 0 nodes vals = etdScalarQuad t₀ t₁ nodes vals := by
  simp [etdModeQuad_def, etdScalarQuad_def]

@[simp, grind =]
theorem etdModeQuad_self {r : ℕ} (t₀ lam : ℝ) (nodes : Fin (r + 1) → ℝ)
    (vals : Fin (r + 1) → ℝ) :
    etdModeQuad t₀ t₀ lam nodes vals = 0 := by simp [etdModeQuad_def]

@[simp, grind =]
theorem etdScalarQuad_self {r : ℕ} (t₀ : ℝ) (nodes : Fin (r + 1) → ℝ)
    (vals : Fin (r + 1) → ℝ) :
    etdScalarQuad t₀ t₀ nodes vals = 0 := by simp [etdScalarQuad_def]

/-- Closed-form ETD-AM1 ($r = 0$, order 1) mode quadrature on `etdAMNodes0 tₙ τ₁`. -/
theorem etdModeQuad_etdAMNodes0 (tₙ τ₁ lam : ℝ) (vals : Fin 1 → ℝ) :
    etdModeQuad tₙ (tₙ + τ₁) lam (etdAMNodes0 tₙ τ₁) vals = etdMoment 0 τ₁ lam * vals 0 := by
  rw [etdModeQuad_def, Fin.sum_univ_one, etdLagrangeWeight_etdAMNodes0_zero]

/-- Closed-form classical AM1 ($r = 0$, order 1) scalar quadrature on `etdAMNodes0 tₙ τ₁`. -/
theorem etdScalarQuad_etdAMNodes0 (tₙ τ₁ : ℝ) (vals : Fin 1 → ℝ) :
    etdScalarQuad tₙ (tₙ + τ₁) (etdAMNodes0 tₙ τ₁) vals = τ₁ * vals 0 := by
  rw [etdScalarQuad_def, Fin.sum_univ_one, lagrangeQuadWeight_etdAMNodes0_zero]

/-- Closed-form ETD-AM2 ($r = 1$, order 2) mode quadrature on `etdAMNodes1 tₙ τ₁` ($\tau_1 \ne 0$).
-/
theorem etdModeQuad_etdAMNodes1 (tₙ : ℝ) {τ₁ : ℝ} (hτ₁ : τ₁ ≠ 0) (lam : ℝ) (vals : Fin 2 → ℝ) :
    etdModeQuad tₙ (tₙ + τ₁) lam (etdAMNodes1 tₙ τ₁) vals =
      etdMoment 1 τ₁ lam * vals 0 + (etdMoment 0 τ₁ lam - etdMoment 1 τ₁ lam) * vals 1 := by
  rw [etdModeQuad_def, Fin.sum_univ_two, etdLagrangeWeight_etdAMNodes1_zero tₙ hτ₁ lam,
    etdLagrangeWeight_etdAMNodes1_one tₙ hτ₁ lam]

/-- Closed-form classical AM2 ($r = 1$, order 2) scalar quadrature on `etdAMNodes1 tₙ τ₁`
($\tau_1 \ne 0$). -/
theorem etdScalarQuad_etdAMNodes1 (tₙ : ℝ) {τ₁ : ℝ} (hτ₁ : τ₁ ≠ 0) (vals : Fin 2 → ℝ) :
    etdScalarQuad tₙ (tₙ + τ₁) (etdAMNodes1 tₙ τ₁) vals =
      (τ₁ / 2) * vals 0 + (τ₁ / 2) * vals 1 := by
  rw [etdScalarQuad_def, Fin.sum_univ_two, lagrangeQuadWeight_etdAMNodes1_zero tₙ hτ₁,
    lagrangeQuadWeight_etdAMNodes1_one tₙ hτ₁]

/-- Closed-form variable-step ETD-AM3 ($r = 2$, order 3) mode quadrature on `etdAMNodes2 tₙ τ₀ τ₁`
with step ratio $\gamma = \tau_1 / \tau_0$ ($\tau_0 > 0, \tau_1 > 0$). -/
theorem etdModeQuad_etdAMNodes2 (tₙ : ℝ) {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) (hτ₁ : 0 < τ₁) (lam : ℝ)
    (vals : Fin 3 → ℝ) :
    etdModeQuad tₙ (tₙ + τ₁) lam (etdAMNodes2 tₙ τ₀ τ₁) vals =
      ((etdMoment 1 τ₁ lam + (τ₁ / τ₀) * etdMoment 2 τ₁ lam) / (1 + τ₁ / τ₀)) * vals 0 +
        (etdMoment 0 τ₁ lam - etdMoment 1 τ₁ lam +
          (τ₁ / τ₀) * (etdMoment 1 τ₁ lam - etdMoment 2 τ₁ lam)) * vals 1 +
        (-((τ₁ / τ₀) ^ 2 / (1 + τ₁ / τ₀)) * (etdMoment 1 τ₁ lam - etdMoment 2 τ₁ lam)) *
          vals 2 := by
  rw [etdModeQuad_def, Fin.sum_univ_three, etdLagrangeWeight_etdAMNodes2_zero tₙ hτ₀ hτ₁ lam,
    etdLagrangeWeight_etdAMNodes2_one tₙ hτ₀ hτ₁ lam,
    etdLagrangeWeight_etdAMNodes2_two tₙ hτ₀ hτ₁ lam]

/-- Closed-form variable-step classical AM3 ($r = 2$, order 3) scalar quadrature on
`etdAMNodes2 tₙ τ₀ τ₁` with step ratio $\gamma = \tau_1 / \tau_0$ ($\tau_0 > 0, \tau_1 > 0$). -/
theorem etdScalarQuad_etdAMNodes2 (tₙ : ℝ) {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) (hτ₁ : 0 < τ₁)
    (vals : Fin 3 → ℝ) :
    etdScalarQuad tₙ (tₙ + τ₁) (etdAMNodes2 tₙ τ₀ τ₁) vals =
      (τ₁ * (2 * (τ₁ / τ₀) + 3) / (6 * (1 + τ₁ / τ₀))) * vals 0 +
        ((3 + τ₁ / τ₀) / 6 * τ₁) * vals 1 +
        (-((τ₁ / τ₀) ^ 2 * τ₁) / (6 * (1 + τ₁ / τ₀))) * vals 2 := by
  rw [etdScalarQuad_def, Fin.sum_univ_three, lagrangeQuadWeight_etdAMNodes2_zero tₙ hτ₀ hτ₁,
    lagrangeQuadWeight_etdAMNodes2_one tₙ hτ₀ hτ₁, lagrangeQuadWeight_etdAMNodes2_two tₙ hτ₀ hτ₁]

/-- Local $(r + 1)$-th order quadrature consistency bound for `etdModeQuad` on
$[t_0, t_1] \subseteq [a, b]$. -/
theorem abs_integral_sub_etdModeQuad_le {r : ℕ} {a b t₀ t₁ lam M : ℝ}
    {nodes : Fin (r + 1) → ℝ} {u : ℝ → ℝ} (hab : a < b)
    (ht₀ : t₀ ∈ Set.Icc a b) (ht₁ : t₁ ∈ Set.Icc a b) (ht₀₁ : t₀ ≤ t₁)
    (hnodes : Function.Injective nodes) (hnodes_mem : ∀ j, nodes j ∈ Set.Icc a b)
    (hu : ContDiffOn ℝ (r + 1) u (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin (r + 1) u (Set.Icc a b) t‖ ≤ M) :
    |(∫ t in t₀..t₁, Real.exp ((t₁ - t) * lam) * u t) -
        etdModeQuad t₀ t₁ lam nodes (fun j ↦ u (nodes j))| ≤
      Real.exp ((t₁ - t₀) * max lam 0) * (1 + etdLagrangeLebesgueBound a b nodes) *
        (M / ((r + 1).factorial : ℝ)) * ((t₁ - t₀) * (b - a) ^ (r + 1)) := by
  rw [etdModeQuad_def]
  exact abs_integral_sub_sum_etdLagrangeWeight_le hab ht₀ ht₁ ht₀₁ hnodes hnodes_mem hu hM

/-- Clamped $(r + 1)$-th order local quadrature consistency for $\max(\mathcal{I}_{2,n+1}^r, 0)$
approximating a nonnegative dissipation integrand $d(t) \ge 0$ on $[t_0, t_1] \subseteq [a, b]$
(`ETD-TDSR.tex`, lines 244--246). -/
theorem abs_max_etdScalarQuad_sub_integral_le {r : ℕ} {a b t₀ t₁ M : ℝ}
    {nodes : Fin (r + 1) → ℝ} {d : ℝ → ℝ} (hab : a < b)
    (ht₀ : t₀ ∈ Set.Icc a b) (ht₁ : t₁ ∈ Set.Icc a b) (ht₀₁ : t₀ ≤ t₁)
    (hnodes : Function.Injective nodes) (hnodes_mem : ∀ j, nodes j ∈ Set.Icc a b)
    (hd : ContDiffOn ℝ (r + 1) d (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin (r + 1) d (Set.Icc a b) t‖ ≤ M)
    (hd_nn : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ d t) :
    |max (etdScalarQuad t₀ t₁ nodes (fun j ↦ d (nodes j))) 0 - ∫ t in t₀..t₁, d t| ≤
        |etdScalarQuad t₀ t₁ nodes (fun j ↦ d (nodes j)) - ∫ t in t₀..t₁, d t| ∧
      |max (etdScalarQuad t₀ t₁ nodes (fun j ↦ d (nodes j))) 0 - ∫ t in t₀..t₁, d t| ≤
        (1 + etdLagrangeLebesgueBound a b nodes) *
          (M / ((r + 1).factorial : ℝ)) * ((t₁ - t₀) * (b - a) ^ (r + 1)) := by
  refine ⟨abs_max_zero_sub_le_abs_sub (intervalIntegral.integral_nonneg ht₀₁ hd_nn), ?_⟩
  rw [← etdModeQuad_zero_lam, etdModeQuad_def]
  simpa using abs_max_zero_sum_etdLagrangeWeight_sub_integral_le (L := 0) hab ht₀ ht₁ ht₀₁ hnodes
    hnodes_mem hd hM hd_nn

/-- **Sharp $r = 0$ weight positivity and unclamped identity**: for every $t_n \in \mathbb{R}$,
$\tau_1 > 0$, and nonnegative nodal values $d \ge 0$, the $r = 0$ scalar weight is strictly
positive, `0 ≤ etdScalarQuad`, and `max (etdScalarQuad ...) 0 = etdScalarQuad ...`. -/
theorem etdScalarQuad_etdAMNodes0_nonneg_and_max (tₙ : ℝ) {τ₁ : ℝ} (hτ₁ : 0 < τ₁)
    {d : Fin 1 → ℝ} (hd : ∀ j, 0 ≤ d j) :
    (∀ j, 0 < lagrangeQuadWeight tₙ (tₙ + τ₁) (etdAMNodes0 tₙ τ₁) j) ∧
      0 ≤ etdScalarQuad tₙ (tₙ + τ₁) (etdAMNodes0 tₙ τ₁) d ∧
      max (etdScalarQuad tₙ (tₙ + τ₁) (etdAMNodes0 tₙ τ₁) d) 0 =
        etdScalarQuad tₙ (tₙ + τ₁) (etdAMNodes0 tₙ τ₁) d := by
  have hw := lagrangeQuadWeight_etdAMNodes0_pos tₙ hτ₁
  have hnn : 0 ≤ etdScalarQuad tₙ (tₙ + τ₁) (etdAMNodes0 tₙ τ₁) d := by
    rw [etdScalarQuad_def]; exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j).le (hd j)
  exact ⟨hw, hnn, max_eq_left hnn⟩

/-- **Sharp repaired $r = 1$ theorem (Erratum 2 valid case)**: for every $t_n \in \mathbb{R}$,
$\tau_1 > 0$, and nonnegative nodal values $d \ge 0$, both $r = 1$ scalar weights $\beta^{1,-1}$
and $\beta^{1,0}$ are strictly positive, `0 ≤ etdScalarQuad`, and
`max (etdScalarQuad ...) 0 = etdScalarQuad ...`. -/
theorem etdScalarQuad_etdAMNodes1_nonneg_and_max (tₙ : ℝ) {τ₁ : ℝ} (hτ₁ : 0 < τ₁)
    {d : Fin 2 → ℝ} (hd : ∀ j, 0 ≤ d j) :
    (∀ j, 0 < lagrangeQuadWeight tₙ (tₙ + τ₁) (etdAMNodes1 tₙ τ₁) j) ∧
      0 ≤ etdScalarQuad tₙ (tₙ + τ₁) (etdAMNodes1 tₙ τ₁) d ∧
      max (etdScalarQuad tₙ (tₙ + τ₁) (etdAMNodes1 tₙ τ₁) d) 0 =
        etdScalarQuad tₙ (tₙ + τ₁) (etdAMNodes1 tₙ τ₁) d := by
  have hw := lagrangeQuadWeight_etdAMNodes1_pos tₙ hτ₁
  have hnn : 0 ≤ etdScalarQuad tₙ (tₙ + τ₁) (etdAMNodes1 tₙ τ₁) d := by
    rw [etdScalarQuad_def]; exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j).le (hd j)
  exact ⟨hw, hnn, max_eq_left hnn⟩

private theorem toL2_periodicLaplacianL_allenCahnInitMode :
    PeriodicSobolev.toL2 (periodicLaplacianL 2 (2 * Real.pi) 0 allenCahnInitMode) =
      -PeriodicSobolev.toL2 allenCahnInitMode := by
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply, torusCosCoeff_periodicLaplacianL,
      torusCosCoeff_neg_periodic Real.two_pi_pos, torusCosCoeff_allenCahnInitMode]
    by_cases hk : k = allenCahnWavevec ∨ k = -allenCahnWavevec
    · have hfreq : periodicFreqSq (2 * Real.pi) k = 1 := by
        rcases hk with rfl | rfl <;> simp [periodicFreqSq_allenCahnWavevec]
      simp [hk, hfreq]
    · simp [hk]
  · rw [PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply, torusSinCoeff_periodicLaplacianL,
      torusSinCoeff_neg_periodic Real.two_pi_pos, torusSinCoeff_allenCahnInitMode]
    simp

private theorem chemicalPotentialL2_allenCahnTrajectory_eq (t : ℝ) :
    chemicalPotentialL2 2 (2 * Real.pi) 1 (allenCahnTrajectory t)
        (PeriodicSobolev.toL2 (allenCahnTrajectory t)) =
      (2 * Real.exp (-2 * t)) • PeriodicSobolev.toL2 allenCahnInitMode := by
  rw [chemicalPotentialL2_def, allenCahnTrajectory_def]
  simp only [map_smul, toL2_periodicLaplacianL_allenCahnInitMode, one_pow, smul_neg, neg_one_smul,
    neg_neg, ← add_smul]
  congr 1; ring

/-- **Erratum 2 counterexample for $r = 2$**:
1. For **all** $t_n \in \mathbb{R}$ and positive step sizes $\tau_0, \tau_1 > 0$, the tail weight
   `lagrangeQuadWeight tₙ (tₙ + τ₁) (etdAMNodes2 tₙ τ₀ τ₁) 2` ($\beta^{2,1}$) is strictly negative;
2. Along the exact smooth 2D periodic Allen--Cahn solution `allenCahnTrajectory` on $[0, 2\pi]^2$
   ($\varepsilon = 1$, $F(u) = u^2/2$, $f(u) = u$, uniform time step $\tau_0 = \tau_1 = 1$ at
   $t_n = 1$), the unclamped $r = 2$ scalar dissipation quadrature $\mathcal{I}^{\mu,2}_{2,2}$ is
   strictly negative and $\max\{\mathcal{I}^{\mu,2}_{2,2}, 0\} \ne \mathcal{I}^{\mu,2}_{2,2}$. -/
theorem erratum2_r2_beta_neg_and_clamping_counterexample :
    (∀ (tₙ τ₀ τ₁ : ℝ), 0 < τ₀ → 0 < τ₁ →
      lagrangeQuadWeight tₙ (tₙ + τ₁) (etdAMNodes2 tₙ τ₀ τ₁) 2 < 0) ∧
    (let d : Fin 3 → ℝ := fun j ↦
      ‖chemicalPotentialL2 2 (2 * Real.pi) 1 (allenCahnTrajectory (etdAMNodes2 1 1 1 j))
          (PeriodicSobolev.toL2 (allenCahnTrajectory (etdAMNodes2 1 1 1 j)))‖ ^ 2
     etdScalarQuad 1 2 (etdAMNodes2 1 1 1) d < 0 ∧
       max (etdScalarQuad 1 2 (etdAMNodes2 1 1 1) d) 0 ≠
         etdScalarQuad 1 2 (etdAMNodes2 1 1 1) d) := by
  refine ⟨fun tₙ _ _ hτ₀ hτ₁ ↦ lagrangeQuadWeight_etdAMNodes2_two_neg tₙ hτ₀ hτ₁, ?_⟩
  intro d
  let C : ℝ := ‖PeriodicSobolev.toL2 allenCahnInitMode‖ ^ 2
  have hC_pos : 0 < C := sq_pos_of_pos <| norm_pos_iff.2 fun h0 ↦
    allenCahnInitMode_ne_zero (PeriodicSobolev.toL2_injective (by simpa using h0))
  have hd_eq (j : Fin 3) : d j = 4 * Real.exp (-4 * etdAMNodes2 1 1 1 j) * C := by
    dsimp only [d, C]
    rw [chemicalPotentialL2_allenCahnTrajectory_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      mul_pow, ← Real.exp_nat_mul]
    ring_nf
  have hquad : etdScalarQuad 1 2 (etdAMNodes2 1 1 1) d =
      (C / 3) * (5 * Real.exp (-8) + 8 * Real.exp (-4) - 1) := by
    rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num,
      etdScalarQuad_etdAMNodes2 1 zero_lt_one zero_lt_one d, hd_eq 0, hd_eq 1, hd_eq 2,
      etdAMNodes2_zero, etdAMNodes2_one, etdAMNodes2_two]
    norm_num; ring
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have h16_lt_e4 : (16 : ℝ) < Real.exp 4 := by
    have hp := pow_lt_pow_left₀ h2_lt_e (by norm_num) (by norm_num : 4 ≠ 0)
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; exact hp
  have he4 : Real.exp (-4) < 1 / 16 := by
    rw [Real.exp_neg]; simpa [one_div] using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 16) h16_lt_e4
  have he8 : Real.exp (-8) < 1 / 256 := by
    rw [show Real.exp (-8) = (Real.exp (-4)) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
    nlinarith [Real.exp_pos (-4)]
  have hneg : etdScalarQuad 1 2 (etdAMNodes2 1 1 1) d < 0 := by
    rw [hquad]; exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  exact ⟨hneg, by rw [max_eq_right hneg.le]; exact hneg.ne'⟩

private theorem fourierBoxProj_allenCahnInitMode_one :
    fourierBoxProj 2 (2 * Real.pi) 2 1 allenCahnInitMode = allenCahnInitMode := by
  have hw_mem : allenCahnWavevec ∈ fourierBoxModes 2 1 := by
    rw [mem_fourierBoxModes]; intro i; fin_cases i <;> simp [allenCahnWavevec_def]
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_fourierBoxProj, torusCosCoeff_allenCahnInitMode]
    by_cases hk : k = allenCahnWavevec ∨ k = -allenCahnWavevec
    · have hmem : k ∈ fourierBoxModes 2 1 :=
        hk.elim (fun h ↦ h ▸ hw_mem) (fun h ↦ h ▸ neg_mem_fourierBoxModes.2 hw_mem)
      simp [hk, hmem]
    · simp [hk]
  · rw [torusSinCoeff_fourierBoxProj, torusSinCoeff_allenCahnInitMode]; simp

/-- **Concrete spatially non-constant trajectory witness for `IsPeriodicSemidiscreteTDSR` and
`duhamel_of_isPeriodicSemidiscreteTDSR` on `[0, 2π]²`**: `(1, allenCahnTrajectory)` jointly
satisfies `IsPeriodicSemidiscreteTDSR` (`N = 1, ε = 1, s = 1, θ = 1, T = 1`) and all continuity
hypotheses of `duhamel_of_isPeriodicSemidiscreteTDSR`, whereas the gauge-shifted pair
`(t ↦ t + 1, t ↦ (t + 1)⁻¹ • allenCahnTrajectory t)` does not satisfy `IsPeriodicSemidiscreteTDSR`
at `θ = 1`. -/
theorem exists_isPeriodicSemidiscreteTDSR_and_duhamel_witness :
    ∃ (RPos RNeg : ℝ → ℝ) (ψPos ψNeg : ℝ → PeriodicSobolev 2 (2 * Real.pi) 2),
      ψPos 0 ≠ 0 ∧ periodicMean (ψPos 0).val = 0 ∧
      IsPeriodicSemidiscreteTDSR 2 (2 * Real.pi) 1 1 1 (fun r ↦ r ^ 2 / 2) id 1
        allenCahnInitMode 1 RPos ψPos ∧
      ContinuousOn (fun τ ↦ PeriodicSobolev.toL2 (RPos τ • ψPos τ)) (Set.Icc 0 1) ∧
      ContinuousOn
        (fun τ ↦ id (PeriodicSobolev.toL2 (RPos τ • ψPos τ)) -
          (1 : ℝ) • PeriodicSobolev.toL2 (RPos τ • ψPos τ)) (Set.Icc 0 1) ∧
      ContinuousOn
        (fun τ ↦ ginzburgLandauEnergy 2 (2 * Real.pi) 1 (fun r ↦ r ^ 2 / 2)
          (PeriodicSobolev.toLower (by omega) (RPos τ • ψPos τ)) + 1 * (RPos τ) ^ 2)
        (Set.Icc 0 1) ∧
      ContinuousOn
        (fun τ ↦ ‖chemicalPotentialL2 2 (2 * Real.pi) 1 (RPos τ • ψPos τ)
          (id (PeriodicSobolev.toL2 (RPos τ • ψPos τ)))‖ ^ 2) (Set.Icc 0 1) ∧
      ψNeg 0 ≠ 0 ∧
      ¬ IsPeriodicSemidiscreteTDSR 2 (2 * Real.pi) 1 1 1 (fun r ↦ r ^ 2 / 2) id 1
          allenCahnInitMode 1 RNeg ψNeg := by
  let u₁ := PeriodicSobolev.toLower (m₁ := 1) (by omega : 1 ≤ 2) allenCahnInitMode
  have hu₁_sq : ‖u₁‖ ^ 2 = 2 * ‖PeriodicSobolev.toL2 allenCahnInitMode‖ ^ 2 := by
    have h1 := PeriodicSobolev.hasSum_norm_sq u₁
    have h2 := (hasSum_norm_sq_periodicBoxMeasure Real.two_pi_pos allenCahnInitMode.val).mul_left 2
    rw [PeriodicSobolev.toL2_apply]
    refine h1.unique (h2.congr_fun fun k ↦ ?_)
    dsimp only [u₁]
    rw [PeriodicSobolev.val_toLower, pow_one, torusCosCoeff_allenCahnInitMode,
      torusSinCoeff_allenCahnInitMode]
    by_cases hk : k = allenCahnWavevec ∨ k = -allenCahnWavevec
    · have hfreq : periodicFreqSq (2 * Real.pi) k = 1 := by
        rcases hk with rfl | rfl <;> simp [periodicFreqSq_allenCahnWavevec]
      simp only [hk, ↓reduceIte, hfreq]; ring
    · simp [hk]
  have hE_eq (τ : ℝ) : ginzburgLandauEnergy 2 (2 * Real.pi) 1 (fun r ↦ r ^ 2 / 2)
        (PeriodicSobolev.toLower (by omega) (allenCahnTrajectory τ)) =
      Real.exp (-4 * τ) * ‖PeriodicSobolev.toL2 allenCahnInitMode‖ ^ 2 := by
    rw [ginzburgLandauEnergy_unit_quad_eq_half_norm_sq, allenCahnTrajectory_def, map_smul,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu₁_sq, ← Real.exp_nat_mul]
    ring_nf
  have hD_eq (τ : ℝ) : ‖chemicalPotentialL2 2 (2 * Real.pi) 1 (allenCahnTrajectory τ)
        (PeriodicSobolev.toL2 (allenCahnTrajectory τ))‖ ^ 2 =
      4 * Real.exp (-4 * τ) * ‖PeriodicSobolev.toL2 allenCahnInitMode‖ ^ 2 := by
    rw [chemicalPotentialL2_allenCahnTrajectory_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hE_deriv (t : ℝ) : HasDerivAt
      (fun τ ↦ ginzburgLandauEnergy 2 (2 * Real.pi) 1 (fun r ↦ r ^ 2 / 2)
        (PeriodicSobolev.toLower (by omega) (allenCahnTrajectory τ)))
      (-‖chemicalPotentialL2 2 (2 * Real.pi) 1 (allenCahnTrajectory t)
        (PeriodicSobolev.toL2 (allenCahnTrajectory t))‖ ^ 2) t := by
    rw [funext hE_eq, hD_eq]
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-4 * τ)) (Real.exp (-4 * t) * (-4)) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-4 : ℝ)).exp
    exact (hexp.mul_const _).congr_deriv (by ring)
  have hsemi : IsPeriodicSemidiscreteTDSR 2 (2 * Real.pi) 1 1 1 (fun r ↦ r ^ 2 / 2) id 1
      allenCahnInitMode 1 (fun _ ↦ 1) allenCahnTrajectory := by
    rw [isPeriodicSemidiscreteTDSR_def]
    refine ⟨rfl, ?_, ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · rw [allenCahnTrajectory_zero, fourierBoxProj_allenCahnInitMode_one]
    · intro t _; rw [allenCahnTrajectory_def, map_smul, fourierBoxProj_allenCahnInitMode_one]
    · simp only [one_smul, id_eq, sub_self, map_zero, sub_zero]
      have hlin : periodicLinearStabilizedOp 2 (2 * Real.pi) 1 1 (allenCahnTrajectory t) =
          (-2 : ℝ) • PeriodicSobolev.toL2 (allenCahnTrajectory t) := by
        rw [periodicLinearStabilizedOp_def, allenCahnTrajectory_def, map_smul, map_smul,
          toL2_periodicLaplacianL_allenCahnInitMode, map_smul, one_pow, one_smul, smul_neg]
        have hy (y : Lp ℝ 2 (periodicBoxMeasure 2 (2 * Real.pi))) :
            -y - (1 : ℝ) • y = (-2 : ℝ) • y := by
          rw [← neg_one_smul ℝ y, sub_eq_add_neg, ← neg_smul, ← add_smul]; norm_num
        exact hy _
      rw [hlin, ← map_smul PeriodicSobolev.toL2]
      exact PeriodicSobolev.toL2.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_allenCahnTrajectory t)
    · simpa only [one_smul, id_eq, one_pow, mul_one] using (hE_deriv t).add_const (1 : ℝ)
  let RNeg : ℝ → ℝ := fun t ↦ t + 1
  let ψNeg : ℝ → PeriodicSobolev 2 (2 * Real.pi) 2 := fun t ↦ (t + 1)⁻¹ • allenCahnTrajectory t
  refine ⟨fun _ ↦ 1, RNeg, allenCahnTrajectory, ψNeg, allenCahnTrajectory_ne_zero 0, ?_, hsemi,
    ?_, ?_, ?_, ?_, ?_, fun hbad ↦ ?_⟩
  · rw [allenCahnTrajectory_zero, periodicMean_def, torusCosCoeff_allenCahnInitMode]
    have h0a : (0 : Fin 2 → ℤ) ≠ allenCahnWavevec := fun h ↦ by
      have := congrFun h 0; simp [allenCahnWavevec_def] at this
    have h0b : (0 : Fin 2 → ℤ) ≠ -allenCahnWavevec := fun h ↦
      h0a (by simpa using congrArg Neg.neg h)
    simp [h0a, h0b]
  · simpa only [one_smul, Function.comp_def] using
      (PeriodicSobolev.toL2.continuous.comp continuous_allenCahnTrajectory).continuousOn
  · simp only [one_smul, id_eq, sub_self]; exact continuousOn_const
  · simp only [one_smul, hE_eq, one_pow, mul_one]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).add continuous_const |>.continuousOn
  · simp only [one_smul, id_eq, hD_eq]
    exact ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).mul continuous_const).continuousOn
  · dsimp only [ψNeg]; norm_num; exact allenCahnInitMode_ne_zero
  · rw [isPeriodicSemidiscreteTDSR_def] at hbad
    have hprod : (fun τ ↦ ginzburgLandauEnergy 2 (2 * Real.pi) 1 (fun r ↦ r ^ 2 / 2)
          (PeriodicSobolev.toLower (by omega) (RNeg τ • ψNeg τ)) +
            1 * (RNeg τ) ^ 2) =ᶠ[nhds (1 / 2)]
        fun τ ↦ ginzburgLandauEnergy 2 (2 * Real.pi) 1 (fun r ↦ r ^ 2 / 2)
          (PeriodicSobolev.toLower (by omega) (allenCahnTrajectory τ)) + (τ + 1) ^ 2 := by
      filter_upwards [lt_mem_nhds (by norm_num : (-1 : ℝ) < 1 / 2)] with τ hτ
      have hne : τ + 1 ≠ 0 := by linarith
      dsimp only [RNeg, ψNeg]; rw [smul_smul, mul_inv_cancel₀ hne, one_smul, one_mul]
    have hd_bad := (hbad.2.2.2.2 (1 / 2) ⟨by norm_num, by norm_num⟩).congr_of_eventuallyEq
      hprod.symm
    have h12_eq : RNeg (1 / 2) • ψNeg (1 / 2) = allenCahnTrajectory (1 / 2) := by
      dsimp only [RNeg, ψNeg]; rw [smul_smul]; norm_num
    rw [h12_eq, id_eq] at hd_bad
    have hlin1 : HasDerivAt (fun τ : ℝ ↦ τ + 1) 1 (1 / 2) :=
      (hasDerivAt_id' (1 / 2)).add_const (1 : ℝ)
    have hsq : HasDerivAt (fun τ : ℝ ↦ (τ + 1) ^ 2) (2 * ((1 / 2 : ℝ) + 1)) (1 / 2) := by
      rw [show (fun τ : ℝ ↦ (τ + 1) ^ 2) = (fun τ : ℝ ↦ τ + 1) * (fun τ : ℝ ↦ τ + 1) by
        ext τ; simp only [Pi.mul_apply]; ring]
      exact (hlin1.mul hlin1).congr_deriv (by ring)
    have hsum := (hE_deriv (1 / 2)).add hsq
    have heq := hd_bad.unique hsum
    linarith

private def ex41Wave1 : Fin 2 → ℤ := ![2, 3]
private def ex41Wave2 : Fin 2 → ℤ := ![2, -3]

private def ex41MatchNeg (k : Fin 2 → ℤ) : Prop := k = ex41Wave1 ∨ k = ex41Wave2
private def ex41MatchPos (k : Fin 2 → ℤ) : Prop := k = -ex41Wave1 ∨ k = -ex41Wave2

private theorem ex41_disjoint {k : Fin 2 → ℤ} (hn : ex41MatchNeg k) (hp : ex41MatchPos k) :
    False := by
  have h1 : k 0 = 2 := by rcases hn with rfl | rfl <;> rfl
  have h2 : k 0 = -2 := by rcases hp with rfl | rfl <;> rfl
  omega

private def ex41SinCoeff (k : Fin 2 → ℤ) : ℝ := by
  classical exact if ex41MatchNeg k then -(1 / 4) else if ex41MatchPos k then 1 / 4 else 0

private theorem ex41SinCoeff_odd (k : Fin 2 → ℤ) : ex41SinCoeff (-k) = -ex41SinCoeff k := by
  classical
  have hnp : ex41MatchNeg (-k) ↔ ex41MatchPos k :=
    ⟨fun h ↦ h.imp neg_eq_iff_eq_neg.1 neg_eq_iff_eq_neg.1,
      fun h ↦ h.imp neg_eq_iff_eq_neg.2 neg_eq_iff_eq_neg.2⟩
  have hpn : ex41MatchPos (-k) ↔ ex41MatchNeg k :=
    ⟨fun h ↦ h.imp neg_inj.1 neg_inj.1, fun h ↦ h.imp (congrArg Neg.neg) (congrArg Neg.neg)⟩
  unfold ex41SinCoeff
  by_cases hn : ex41MatchNeg k
  · have hp : ¬ ex41MatchPos k := ex41_disjoint hn
    simp [hn, hnp.not.2 hp, hpn.2 hn]
  · by_cases hp : ex41MatchPos k
    · simp [hn, hp, hnp.2 hp]
    · simp [hn, hp, hnp.not.2 hp, hpn.not.2 hn]

/-- **Example 4.1 periodic Allen--Cahn initial profile** (`ETD-TDSR.tex`, line 600):
$\phi_0(x, y) = \sin 2x \cos 3y = \frac{1}{2}\bigl(\sin(2x + 3y) + \sin(2x - 3y)\bigr)$ on
$\Omega = (0, 2\pi)^2$ as an element of `PeriodicSobolev 2 (2 * Real.pi) 2` (since each opposite
wavevector pair $\{\mathbf{w}, -\mathbf{w}\}$ with odd sine coefficients $s(-\mathbf{w}) =
-s(\mathbf{w})$ represents $-2 s(\mathbf{w}) \sin(\mathbf{w} \cdot \mathbf{x})$, setting
$s(\mathbf{w}) = -1/4$ on $(2, \pm 3)$ gives exact unit amplitude). -/
def example41AllenCahnInitMode : PeriodicSobolev 2 (2 * Real.pi) 2 :=
  PeriodicSobolev.ofRealFourierCoeffs (fun _ ↦ 0) ex41SinCoeff (fun _ ↦ rfl) ex41SinCoeff_odd
    (summable_of_ne_finset_zero
      (s := {ex41Wave1, -ex41Wave1, ex41Wave2, -ex41Wave2}) fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        obtain ⟨h1, h2, h3, h4⟩ := hk
        have hn : ¬ ex41MatchNeg k := by unfold ex41MatchNeg; tauto
        have hp : ¬ ex41MatchPos k := by unfold ex41MatchPos; tauto
        unfold ex41SinCoeff; simp [hn, hp])

/-- `example41AllenCahnInitMode` is nonzero in `PeriodicSobolev 2 (2 * Real.pi) 2`. -/
theorem example41AllenCahnInitMode_ne_zero : example41AllenCahnInitMode ≠ 0 := fun h0 ↦ by
  have hs := congrArg
    (fun w : PeriodicSobolev 2 (2 * Real.pi) 2 ↦ torusSinCoeff w.val ex41Wave1) h0
  rw [example41AllenCahnInitMode, PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs,
    PeriodicSobolev.val_zero, torusSinCoeff_zero_periodic Real.two_pi_pos] at hs
  have hn : ex41MatchNeg ex41Wave1 := Or.inl rfl
  unfold ex41SinCoeff at hs; simp [hn] at hs

/-- `example41AllenCahnInitMode` has zero spatial mean on `[0, 2π]²`. -/
@[simp]
theorem periodicMean_example41AllenCahnInitMode :
    periodicMean example41AllenCahnInitMode.val = 0 := by
  rw [periodicMean_def, example41AllenCahnInitMode,
    PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]

/-- Exact $L^2((0, 2\pi)^2)$ norm-squared identity
$\|\sin 2x \cos 3y\|_{L^2((0, 2\pi)^2)}^2 = \pi^2$ for `example41AllenCahnInitMode`. -/
theorem norm_sq_example41AllenCahnInitMode_val :
    ‖example41AllenCahnInitMode.val‖ ^ 2 = Real.pi ^ 2 := by
  rw [← (hasSum_norm_sq_periodicBoxMeasure Real.two_pi_pos example41AllenCahnInitMode.val).tsum_eq]
  rw [tsum_eq_sum (s := {ex41Wave1, -ex41Wave1, ex41Wave2, -ex41Wave2}) fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    obtain ⟨h1, h2, h3, h4⟩ := hk
    have hn : ¬ ex41MatchNeg k := by unfold ex41MatchNeg; tauto
    have hp : ¬ ex41MatchPos k := by unfold ex41MatchPos; tauto
    rw [example41AllenCahnInitMode, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
      PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
    unfold ex41SinCoeff; simp [hn, hp]]
  have hd1 : ex41Wave1 ∉ ({-ex41Wave1, ex41Wave2, -ex41Wave2} : Finset (Fin 2 → ℤ)) := by decide
  have hd2 : -ex41Wave1 ∉ ({ex41Wave2, -ex41Wave2} : Finset (Fin 2 → ℤ)) := by decide
  have hd3 : ex41Wave2 ≠ -ex41Wave2 := by decide
  rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_pair hd3]
  simp only [example41AllenCahnInitMode, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
    PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
  have hw1 : ex41SinCoeff ex41Wave1 = -(1 / 4) := by
    unfold ex41SinCoeff; simp [show ex41MatchNeg ex41Wave1 from Or.inl rfl]
  have hw2 : ex41SinCoeff (-ex41Wave1) = 1 / 4 := by
    rw [ex41SinCoeff_odd, hw1]; ring
  have hw3 : ex41SinCoeff ex41Wave2 = -(1 / 4) := by
    unfold ex41SinCoeff; simp [show ex41MatchNeg ex41Wave2 from Or.inr rfl]
  have hw4 : ex41SinCoeff (-ex41Wave2) = 1 / 4 := by
    rw [ex41SinCoeff_odd, hw3]; ring
  rw [hw1, hw2, hw3, hw4]; ring

/-- `example41AllenCahnInitMode` lies inside the $N = 3$ Fourier spectral space on `[0, 2π]²`. -/
@[simp]
theorem fourierBoxProj_example41AllenCahnInitMode :
    fourierBoxProj 2 (2 * Real.pi) 2 3 example41AllenCahnInitMode = example41AllenCahnInitMode := by
  have hw1 : ex41Wave1 ∈ fourierBoxModes 2 3 := by
    rw [mem_fourierBoxModes]; intro i; fin_cases i <;> decide
  have hw2 : ex41Wave2 ∈ fourierBoxModes 2 3 := by
    rw [mem_fourierBoxModes]; intro i; fin_cases i <;> decide
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_fourierBoxProj, example41AllenCahnInitMode,
      PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]; simp
  · rw [torusSinCoeff_fourierBoxProj, example41AllenCahnInitMode,
      PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
    by_cases hk : k ∈ fourierBoxModes 2 3
    · simp [hk]
    · have hn : ¬ ex41MatchNeg k := fun h ↦ hk (h.elim (· ▸ hw1) (· ▸ hw2))
      have hp : ¬ ex41MatchPos k := fun h ↦ hk
        (h.elim (fun e ↦ e ▸ neg_mem_fourierBoxModes.2 hw1)
          (fun e ↦ e ▸ neg_mem_fourierBoxModes.2 hw2))
      unfold ex41SinCoeff; simp [hk, hn, hp]

end QuadraturesAndErratum2

end Papers.arxiv_2310_00824

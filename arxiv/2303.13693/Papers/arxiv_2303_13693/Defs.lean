module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Costabel, "Convergence of a simple
   discretization of the finite Hilbert transformation", arXiv:2303.13693,
   https://arxiv.org/abs/2303.13693v2, DOI: https://doi.org/10.1016/j.camwa.2023.09.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.HolderNorm
public import TauCeti.Analysis.Fourier.RieszTransform.Basic

/-!
# Core Definitions for the Finite Hilbert Transformation and Delta–Delta Discretization

This module defines the continuous and discrete mathematical objects studied in Martin Costabel's
*Convergence of a simple discretization of the finite Hilbert transformation*
(`arXiv:2303.13693v2`):

1. **Function and sequence Hilbert spaces**: `L2Real` ($L^2(\mathbb{R}; \mathbb{C})$),
   `L2Interval a b` ($L^2((a, b); \mathbb{C})$), `l2Int` ($\ell^2(\mathbb{Z})$),
   `l2Fin M` ($\ell^2(\mathrm{Fin}\,M)$), and `l2Sub S` ($\ell^2(S)$ for $S \subseteq \mathbb{Z}$).
2. **Cauchy principal value and finite Hilbert transformation**: `cauchyPV`,
   `finiteHilbertApply`, `wholeLineHilbertOp` ($A = i R_1$), isometric interval extension
   `extendIntervalToL2`, orthogonal restriction `restrictL2ToInterval`, and the compressed finite
   Hilbert operator `finiteHilbertOp` ($A_\Omega = P_\Omega A P_\Omega^*$).
3. **Grids, midpoint-aligned meshes, and discrete operators**: `meshWidth` ($h = 1/N$),
   `gridPoint` ($x_m^N = a^N + m h$), `gridIndexSet` ($\omega^N$), `midpointNode`,
   `midpointPanel`, `MidpointMesh`, `discreteHilbertEntry`, `discreteHilbertMatrix` ($T^N$), and
   the Toeplitz symbol `toeplitzSymbol` ($\sigma_T(\tau) = \mathrm{sign}\,\tau - \tau/\pi$).
4. **Approximants and error quantities**: `panelIndicator` ($\chi_j$), `piecewiseConstApprox`
   ($u^N$), `nystromInterpolant` ($u^{(N)}$), `gridRestrict` ($R_N$), `consistencyError` ($c^N[u]$),
   `discreteError` ($E^N$), and `approxError` ($e^N = u - u^N$).
   Throughout, we adopt the $(y - x)$ / $(x_n - x_m)$ kernel orientation of Eqs. (2.7) and
   (3.2)–(3.8).

## Main declarations

- `Papers.arxiv_2303_13693.L2Real`, `Papers.arxiv_2303_13693.L2Interval`,
  `Papers.arxiv_2303_13693.l2Int`, `Papers.arxiv_2303_13693.l2Fin`,
  `Papers.arxiv_2303_13693.l2Sub`.
- `Papers.arxiv_2303_13693.cauchyPV`, `Papers.arxiv_2303_13693.finiteHilbertApply`,
  `Papers.arxiv_2303_13693.wholeLineHilbertOp`, `Papers.arxiv_2303_13693.extendIntervalToL2`,
  `Papers.arxiv_2303_13693.restrictL2ToInterval`, `Papers.arxiv_2303_13693.finiteHilbertOp`.
- `Papers.arxiv_2303_13693.meshWidth`, `Papers.arxiv_2303_13693.gridPoint`,
  `Papers.arxiv_2303_13693.gridIndexSet`, `Papers.arxiv_2303_13693.midpointNode`,
  `Papers.arxiv_2303_13693.midpointPanel`, `Papers.arxiv_2303_13693.MidpointMesh`,
  `Papers.arxiv_2303_13693.discreteHilbertEntry`,
  `Papers.arxiv_2303_13693.discreteHilbertMatrix`, `Papers.arxiv_2303_13693.toeplitzSymbol`.
- `Papers.arxiv_2303_13693.panelIndicator`, `Papers.arxiv_2303_13693.piecewiseConstApprox`,
  `Papers.arxiv_2303_13693.nystromInterpolant`, `Papers.arxiv_2303_13693.gridRestrict`,
  `Papers.arxiv_2303_13693.consistencyError`, `Papers.arxiv_2303_13693.discreteError`,
  `Papers.arxiv_2303_13693.approxError`.

## Source correspondence

- `Conv1D-v2.tex` (`arXiv:2303.13693v2`):
  - Section 1 (, Eqs. `\eqref{E:SIE}`, `\eqref{E:DDD}`): `cauchyPV`,
    `finiteHilbertApply`, `meshWidth`, `gridPoint`, `gridIndexSet`, `discreteHilbertEntry`.
  - Section 2.1 (, Eq. `\eqref{E:Toep}`): `wholeLineHilbertOp`,
    `extendIntervalToL2`, `restrictL2ToInterval`, `finiteHilbertOp`, `toeplitzSymbol`.
  - Sections 3.1–3.4 (–,
    Eqs. `\eqref{E:abmesh}`–`\eqref{E:cjN}`): `midpointNode`, `midpointPanel`, `MidpointMesh`,
    `discreteHilbertMatrix`, `panelIndicator`, `piecewiseConstApprox`, `nystromInterpolant`,
    `gridRestrict`, `consistencyError`, `discreteError`, `approxError`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Interval
open MeasureTheory Set Filter Topology

namespace Papers.arxiv_2303_13693

/-! ### 1. Function and Sequence Hilbert Spaces -/

/-- The complex Hilbert space $L^2(\mathbb{R}; \mathbb{C})$ with respect to Lebesgue measure. -/
abbrev L2Real : Type :=
  Lp ℂ 2 (volume : Measure ℝ)

/-- The complex Hilbert space $L^2((a, b); \mathbb{C})$ with respect to restricted Lebesgue
measure on the open interval $(a, b)$. -/
abbrev L2Interval (a b : ℝ) : Type :=
  Lp ℂ 2 (volume.restrict (Ioo a b))

/-- The complex Hilbert sequence space $\ell^2(\mathbb{Z})$. -/
abbrev l2Int : Type :=
  lp (fun _ : ℤ ↦ ℂ) 2

/-- The complex Hilbert space $\ell^2(\mathrm{Fin}\,M)$ on $M$ grid nodes. -/
abbrev l2Fin (M : ℕ) : Type :=
  lp (fun _ : Fin M ↦ ℂ) 2

/-- The complex Hilbert sequence space $\ell^2(S)$ on an index subset $S \subseteq \mathbb{Z}$. -/
abbrev l2Sub (S : Set ℤ) : Type :=
  lp (fun _ : S ↦ ℂ) 2

/-! ### 2. Cauchy Principal Value and Finite Hilbert Transformation -/

/-- Symmetric Cauchy principal value integral
$\mathrm{p.v.}\int_a^b \frac{u(y)}{y - x}\,dy =
\lim_{\varepsilon \to 0^+} \left(\int_a^{x-\varepsilon} \frac{u(y)}{y-x}\,dy +
\int_{x+\varepsilon}^b \frac{u(y)}{y-x}\,dy\right)$ at $x \in (a, b)$. -/
def cauchyPV (a b : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  limUnder (nhdsWithin 0 (Ioi 0)) fun ε : ℝ ↦
    (∫ y in a..(x - ε), u y / ((y : ℂ) - x)) + (∫ y in (x + ε)..b, u y / ((y : ℂ) - x))

/-- Unfolding lemma for `cauchyPV`. -/
theorem cauchyPV_def (a b : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    cauchyPV a b u x = limUnder (nhdsWithin 0 (Ioi 0)) fun ε : ℝ ↦
      (∫ y in a..(x - ε), u y / ((y : ℂ) - x)) + (∫ y in (x + ε)..b, u y / ((y : ℂ) - x)) :=
  rfl

/-- Pointwise finite Hilbert transform action
$(A_\Omega u)(x) = \frac{1}{i\pi}\mathrm{p.v.}\int_a^b \frac{u(y)}{y - x}\,dy$. -/
def finiteHilbertApply (a b : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / (Complex.I * Real.pi)) * cauchyPV a b u x

/-- Unfolding lemma for `finiteHilbertApply`. -/
theorem finiteHilbertApply_def (a b : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    finiteHilbertApply a b u x = (1 / (Complex.I * Real.pi)) * cauchyPV a b u x :=
  rfl

/-- The Hilbert transform $A = i R_1$ on $L^2(\mathbb{R}; \mathbb{C})$, defined via the
one-dimensional Riesz transform `TauCeti.rieszTransform ℂ (1 : ℝ)` so that its Fourier multiplier
symbol is $\mathrm{sign}\,\xi$. -/
def wholeLineHilbertOp : L2Real →L[ℂ] L2Real :=
  Complex.I • TauCeti.rieszTransform ℂ (1 : ℝ)

/-- Unfolding lemma for `wholeLineHilbertOp`. -/
theorem wholeLineHilbertOp_def :
    wholeLineHilbertOp = Complex.I • TauCeti.rieszTransform ℂ (1 : ℝ) :=
  rfl

/-- Extension by zero of an element of $L^2((a, b); \mathbb{C})$ to $L^2(\mathbb{R}; \mathbb{C})$,
constructed as a complex-linear isometry via `MemLp.toLp` on `(Ioo a b).indicator f`. -/
def extendIntervalToL2 (a b : ℝ) : L2Interval a b →ₗᵢ[ℂ] L2Real where
  toFun f :=
    ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 (Lp.memLp f)).toLp
      ((Ioo a b).indicator f)
  map_add' f g := Lp.ext <| by
    filter_upwards [MemLp.coeFn_toLp ((memLp_indicator_iff_restrict
        measurableSet_Ioo.nullMeasurableSet).2 (Lp.memLp (f + g))),
      Lp.coeFn_add
        (((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 (Lp.memLp f)).toLp
          ((Ioo a b).indicator f))
        (((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 (Lp.memLp g)).toLp
          ((Ioo a b).indicator g)),
      MemLp.coeFn_toLp ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2
        (Lp.memLp f)),
      MemLp.coeFn_toLp ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2
        (Lp.memLp g)),
      (ae_restrict_iff' measurableSet_Ioo).mp (Lp.coeFn_add f g)] with x h1 h2 h3 h4 hx
    rw [h1, h2, Pi.add_apply, h3, h4]
    by_cases hxs : x ∈ Ioo a b
    · rw [indicator_of_mem hxs, indicator_of_mem hxs, indicator_of_mem hxs, hx hxs, Pi.add_apply]
    · simp [hxs]
  map_smul' c f := Lp.ext <| by
    filter_upwards [MemLp.coeFn_toLp ((memLp_indicator_iff_restrict
        measurableSet_Ioo.nullMeasurableSet).2 (Lp.memLp (c • f))),
      Lp.coeFn_smul c
        (((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 (Lp.memLp f)).toLp
          ((Ioo a b).indicator f)),
      MemLp.coeFn_toLp ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2
        (Lp.memLp f)),
      (ae_restrict_iff' measurableSet_Ioo).mp (Lp.coeFn_smul c f)] with x h1 h2 h3 hx
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]
    by_cases hxs : x ∈ Ioo a b
    · rw [indicator_of_mem hxs, indicator_of_mem hxs, hx hxs, Pi.smul_apply]
    · simp [hxs]
  norm_map' f := by
    change ‖MemLp.toLp ((Ioo a b).indicator f)
      ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 (Lp.memLp f))‖ = ‖f‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
      ← Lp.norm_def]

/-- Almost-everywhere pointwise formula for `extendIntervalToL2`. -/
theorem ae_extendIntervalToL2 (a b : ℝ) (f : L2Interval a b) :
    (extendIntervalToL2 a b f : ℝ → ℂ) =ᵐ[volume] (Ioo a b).indicator (f : ℝ → ℂ) :=
  MemLp.coeFn_toLp ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2
    (Lp.memLp f))

/-- Restriction of an element of $L^2(\mathbb{R}; \mathbb{C})$ to $L^2((a, b); \mathbb{C})$,
defined via `MemLp.toLp` with respect to `volume.restrict (Ioo a b)`. -/
def restrictL2ToInterval (a b : ℝ) : L2Real →L[ℂ] L2Interval a b :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ((Lp.memLp g).restrict (Ioo a b)).toLp (g : ℝ → ℂ)
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).restrict (Ioo a b)),
          Lp.coeFn_add
            (((Lp.memLp f).restrict (Ioo a b)).toLp (f : ℝ → ℂ))
            (((Lp.memLp g).restrict (Ioo a b)).toLp (g : ℝ → ℂ)),
          MemLp.coeFn_toLp ((Lp.memLp f).restrict (Ioo a b)),
          MemLp.coeFn_toLp ((Lp.memLp g).restrict (Ioo a b)),
          ae_restrict_of_ae (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).restrict (Ioo a b)),
          Lp.coeFn_smul c (((Lp.memLp f).restrict (Ioo a b)).toLp (f : ℝ → ℂ)),
          MemLp.coeFn_toLp ((Lp.memLp f).restrict (Ioo a b)),
          ae_restrict_of_ae (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
    1
    (fun g ↦ by
      rw [one_mul]
      change ‖((Lp.memLp g).restrict (Ioo a b)).toLp (g : ℝ → ℂ)‖ ≤ ‖g‖
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g)
        (eLpNorm_mono_measure _ Measure.restrict_le_self))

/-- Almost-everywhere pointwise formula on `(a, b)` for `restrictL2ToInterval`. -/
theorem ae_restrictL2ToInterval (a b : ℝ) (g : L2Real) :
    (restrictL2ToInterval a b g : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] (g : ℝ → ℂ) :=
  MemLp.coeFn_toLp ((Lp.memLp g).restrict (Ioo a b))

/-- Restricting an extended $L^2((a, b))$ function recovers the original function. -/
@[simp]
theorem restrictL2ToInterval_extendIntervalToL2 (a b : ℝ) (f : L2Interval a b) :
    restrictL2ToInterval a b (extendIntervalToL2 a b f) = f := by
  apply Lp.ext
  have h1 : (extendIntervalToL2 a b f : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)]
      (Ioo a b).indicator (f : ℝ → ℂ) :=
    ae_restrict_of_ae (ae_extendIntervalToL2 a b f)
  filter_upwards [ae_restrictL2ToInterval a b (extendIntervalToL2 a b f), h1,
    ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hmem
  rw [hx1, hx2, indicator_of_mem hmem]

/-- Adjoint identity $\langle \mathrm{extend}\,f, g \rangle_{L^2(\mathbb{R})} =
\langle f, \mathrm{restrict}\,g \rangle_{L^2(a, b)}$. -/
theorem inner_extendIntervalToL2_left (a b : ℝ) (f : L2Interval a b) (g : L2Real) :
    ⟪extendIntervalToL2 a b f, g⟫_ℂ = ⟪f, restrictL2ToInterval a b g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  have h1 := ae_extendIntervalToL2 a b f
  have h2 := ae_restrictL2ToInterval a b g
  have h2' : ∀ᵐ x ∂volume, x ∈ Ioo a b →
      (restrictL2ToInterval a b g : ℝ → ℂ) x = (g : ℝ → ℂ) x :=
    (ae_restrict_iff' measurableSet_Ioo).mp h2
  filter_upwards [h1, h2'] with x hx1 hx2
  by_cases hx : x ∈ Ioo a b
  · simp [hx, hx1, hx2 hx]
  · simp [hx, hx1]

/-- The finite Hilbert transformation $A_\Omega = P_\Omega A P_\Omega^*$ acting on
$L^2((a, b); \mathbb{C})$. -/
def finiteHilbertOp (a b : ℝ) : L2Interval a b →L[ℂ] L2Interval a b :=
  restrictL2ToInterval a b ∘L wholeLineHilbertOp ∘L
    (extendIntervalToL2 a b).toContinuousLinearMap

/-- Unfolding lemma for `finiteHilbertOp`. -/
theorem finiteHilbertOp_def (a b : ℝ) :
    finiteHilbertOp a b = restrictL2ToInterval a b ∘L wholeLineHilbertOp ∘L
      (extendIntervalToL2 a b).toContinuousLinearMap :=
  rfl

/-! ### 3. Grids, Midpoint-Aligned Meshes, and Discrete Operators -/

/-- The mesh width $h = 1 / N$. -/
def meshWidth (N : ℕ) : ℝ :=
  1 / (N : ℝ)

/-- Unfolding lemma for `meshWidth`. -/
theorem meshWidth_def (N : ℕ) : meshWidth N = 1 / (N : ℝ) :=
  rfl

@[simp]
theorem meshWidth_zero : meshWidth 0 = 0 := by
  simp [meshWidth_def]

theorem meshWidth_pos {N : ℕ} (hN : 1 ≤ N) : 0 < meshWidth N := by
  rw [meshWidth_def]
  exact one_div_pos.mpr (Nat.cast_pos.mpr (by omega))

/-- The $m$-th point $x_m^N = a^N + m h$ of the infinite regular grid $\Sigma^N$. -/
def gridPoint (aN : ℝ) (N : ℕ) (m : ℤ) : ℝ :=
  aN + (m : ℝ) * meshWidth N

/-- Unfolding lemma for `gridPoint`. -/
theorem gridPoint_def (aN : ℝ) (N : ℕ) (m : ℤ) :
    gridPoint aN N m = aN + (m : ℝ) * meshWidth N :=
  rfl

/-- The finite grid index set $\omega^N = \{m \in \mathbb{Z} \mid x_m^N \in (a, b)\}$. -/
def gridIndexSet (a b aN : ℝ) (N : ℕ) : Set ℤ :=
  {m : ℤ | gridPoint aN N m ∈ Ioo a b}

/-- Membership characterization for `gridIndexSet`. -/
@[simp]
theorem mem_gridIndexSet_iff (a b aN : ℝ) (N : ℕ) (m : ℤ) :
    m ∈ gridIndexSet a b aN N ↔ a < gridPoint aN N m ∧ gridPoint aN N m < b :=
  Iff.rfl

/-- The $j$-th midpoint node $x_{j+1}^N = a + (j + 1/2) h$ for $j \in \mathrm{Fin}\,M$. -/
def midpointNode (a : ℝ) (N : ℕ) {M : ℕ} (j : Fin M) : ℝ :=
  a + ((j : ℝ) + 1 / 2) * meshWidth N

/-- Unfolding lemma for `midpointNode`. -/
theorem midpointNode_def (a : ℝ) (N : ℕ) {M : ℕ} (j : Fin M) :
    midpointNode a N j = a + ((j : ℝ) + 1 / 2) * meshWidth N :=
  rfl

/-- The $j$-th subinterval $I_{j+1} = [x_{j+1}^N - h/2, x_{j+1}^N + h/2]$. -/
def midpointPanel (a : ℝ) (N : ℕ) {M : ℕ} (j : Fin M) : Set ℝ :=
  Icc (midpointNode a N j - meshWidth N / 2) (midpointNode a N j + meshWidth N / 2)

/-- Unfolding lemma for `midpointPanel`. -/
theorem midpointPanel_def (a : ℝ) (N : ℕ) {M : ℕ} (j : Fin M) :
    midpointPanel a N j =
      Icc (midpointNode a N j - meshWidth N / 2) (midpointNode a N j + meshWidth N / 2) :=
  rfl

/-- Midpoint-aligned mesh assumption \eqref{E:abmesh}: $a < b$, $N \ge 1$, $M \ge 1$, and
$b - a = M h$ with $h = 1/N$. -/
def MidpointMesh (a b : ℝ) (N M : ℕ) : Prop :=
  a < b ∧ 1 ≤ N ∧ 1 ≤ M ∧ b - a = (M : ℝ) * meshWidth N

/-- Unfolding lemma for `MidpointMesh`. -/
theorem midpointMesh_iff (a b : ℝ) (N M : ℕ) :
    MidpointMesh a b N M ↔ a < b ∧ 1 ≤ N ∧ 1 ≤ M ∧ b - a = (M : ℝ) * meshWidth N :=
  Iff.rfl

/-- Every midpoint node on a `MidpointMesh` lies strictly inside $(a, b)$. -/
theorem midpointNode_mem_Ioo {a b : ℝ} {N M : ℕ} (hmesh : MidpointMesh a b N M) (j : Fin M) :
    midpointNode a N j ∈ Ioo a b := by
  rcases hmesh with ⟨_, hN, _, hba⟩
  have hh : 0 < meshWidth N := meshWidth_pos hN
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  have hjM : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j.isLt
  rw [mem_Ioo, midpointNode_def]
  refine ⟨by nlinarith, ?_⟩
  have hmul : ((j : ℝ) + 1 / 2) * meshWidth N < (M : ℝ) * meshWidth N :=
    mul_lt_mul_of_pos_right (by linarith) hh
  linarith

/-- Matrix entry $\frac{1}{i\pi(n - m)}$ ($m \ne n$) and $0$ ($m = n$) of the discrete
delta–delta system \eqref{E:DDA1D} and bi-infinite Toeplitz operator \eqref{E:Toep}. -/
def discreteHilbertEntry (m n : ℤ) : ℂ :=
  if m = n then 0 else 1 / (Complex.I * Real.pi * ((n : ℂ) - m))

/-- Unfolding lemma for `discreteHilbertEntry`. -/
theorem discreteHilbertEntry_def (m n : ℤ) :
    discreteHilbertEntry m n =
      if m = n then 0 else 1 / (Complex.I * Real.pi * ((n : ℂ) - m)) :=
  rfl

@[simp]
theorem discreteHilbertEntry_self (m : ℤ) : discreteHilbertEntry m m = 0 := by
  simp [discreteHilbertEntry_def]

theorem discreteHilbertEntry_of_ne {m n : ℤ} (hmn : m ≠ n) :
    discreteHilbertEntry m n = 1 / (Complex.I * Real.pi * ((n : ℂ) - m)) := by
  simp [discreteHilbertEntry_def, hmn]

/-- Hermitian symmetry $\overline{T_{n, m}} = T_{m, n}$ of `discreteHilbertEntry`. -/
theorem star_discreteHilbertEntry (m n : ℤ) :
    star (discreteHilbertEntry n m) = discreteHilbertEntry m n := by
  by_cases hmn : m = n
  · subst hmn; simp
  · have hnm : n ≠ m := Ne.symm hmn
    rw [discreteHilbertEntry_of_ne hnm, discreteHilbertEntry_of_ne hmn]
    simp only [RCLike.star_def, map_div₀, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal,
      map_sub, map_intCast]
    ring

/-- The $M \times M$ discrete delta–delta system matrix $T^N$ on a midpoint-aligned mesh. -/
def discreteHilbertMatrix (M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun m n ↦ discreteHilbertEntry (m : ℤ) (n : ℤ)

/-- Entry formula for `discreteHilbertMatrix`. -/
@[simp]
theorem discreteHilbertMatrix_apply (M : ℕ) (m n : Fin M) :
    discreteHilbertMatrix M m n = discreteHilbertEntry (m : ℤ) (n : ℤ) :=
  rfl

/-- `discreteHilbertMatrix M` is Hermitian (`IsHermitian`). -/
theorem isHermitian_discreteHilbertMatrix (M : ℕ) :
    (discreteHilbertMatrix M).IsHermitian := by
  ext m n
  simp [Matrix.conjTranspose_apply, star_discreteHilbertEntry]

/-- The Toeplitz symbol $\sigma_T(\tau) = \mathrm{sign}\,\tau - \tau/\pi$ ($\tau \ne 0$),
$\sigma_T(0) = 0$ from Section 2.1. -/
def toeplitzSymbol (τ : ℝ) : ℂ :=
  if τ = 0 then 0 else
    (((if τ < 0 then (-1 : ℝ) else 1) - τ / Real.pi : ℝ) : ℂ)

/-- Unfolding lemma for `toeplitzSymbol`. -/
theorem toeplitzSymbol_def (τ : ℝ) :
    toeplitzSymbol τ = if τ = 0 then 0 else
      (((if τ < 0 then (-1 : ℝ) else 1) - τ / Real.pi : ℝ) : ℂ) :=
  rfl

@[simp]
theorem toeplitzSymbol_zero : toeplitzSymbol 0 = 0 := by
  simp [toeplitzSymbol_def]

theorem toeplitzSymbol_of_pos {τ : ℝ} (hτ : 0 < τ) :
    toeplitzSymbol τ = ((1 - τ / Real.pi : ℝ) : ℂ) := by
  simp [toeplitzSymbol_def, hτ.ne', not_lt.mpr hτ.le]

theorem toeplitzSymbol_of_neg {τ : ℝ} (hτ : τ < 0) :
    toeplitzSymbol τ = ((-1 - τ / Real.pi : ℝ) : ℂ) := by
  simp [toeplitzSymbol_def, hτ.ne, hτ]

/-! ### 4. Approximants and Error Quantities -/

/-- Characteristic function $\chi_j$ of the $j$-th subinterval $I_{j+1}$. -/
def panelIndicator (a : ℝ) (N : ℕ) {M : ℕ} (j : Fin M) (x : ℝ) : ℂ :=
  (midpointPanel a N j).indicator 1 x

/-- Unfolding lemma for `panelIndicator`. -/
theorem panelIndicator_def (a : ℝ) (N : ℕ) {M : ℕ} (j : Fin M) (x : ℝ) :
    panelIndicator a N j x = (midpointPanel a N j).indicator 1 x :=
  rfl

/-- Piecewise constant approximation $u^N = \sum_{j \in \omega^N} u_j \chi_j$ from \eqref{E:Col}. -/
def piecewiseConstApprox (a : ℝ) (N : ℕ) {M : ℕ} (U : Fin M → ℂ) (x : ℝ) : ℂ :=
  ∑ j : Fin M, U j * panelIndicator a N j x

/-- Unfolding lemma for `piecewiseConstApprox`. -/
theorem piecewiseConstApprox_def (a : ℝ) (N : ℕ) {M : ℕ} (U : Fin M → ℂ) (x : ℝ) :
    piecewiseConstApprox a N U x = ∑ j : Fin M, U j * panelIndicator a N j x :=
  rfl

/-- Nyström-type modified equation interpolant $u^{(N)}(x)$ from \eqref{E:Ny} for
$\lambda \ne 0$. -/
def nystromInterpolant (lam : ℂ) (f : ℝ → ℂ) (a : ℝ) (N : ℕ) {M : ℕ} (U : Fin M → ℂ)
    (x : ℝ) : ℂ :=
  lam⁻¹ * (f x + (1 / (Complex.I * Real.pi)) *
    ∑ n : Fin M, meshWidth N * (U n / ((midpointNode a N n : ℂ) - x)))

/-- Unfolding lemma for `nystromInterpolant`. -/
theorem nystromInterpolant_def (lam : ℂ) (f : ℝ → ℂ) (a : ℝ) (N : ℕ) {M : ℕ} (U : Fin M → ℂ)
    (x : ℝ) :
    nystromInterpolant lam f a N U x = lam⁻¹ * (f x + (1 / (Complex.I * Real.pi)) *
      ∑ n : Fin M, meshWidth N * (U n / ((midpointNode a N n : ℂ) - x))) :=
  rfl

/-- Grid restriction operator $R_N$ mapping $u : \mathbb{R} \to \mathbb{C}$ to its nodal values
$(u(x_j^N))_{j \in \mathrm{Fin}\,M}$. -/
def gridRestrict (a : ℝ) (N M : ℕ) (u : ℝ → ℂ) : Fin M → ℂ :=
  fun j ↦ u (midpointNode a N j)

/-- Unfolding lemma for `gridRestrict`. -/
theorem gridRestrict_def (a : ℝ) (N M : ℕ) (u : ℝ → ℂ) :
    gridRestrict a N M u = fun j ↦ u (midpointNode a N j) :=
  rfl

/-- Consistency error $c^N[u]$ defined in \eqref{E:cjN}. -/
def consistencyError (a b : ℝ) (N M : ℕ) (u : ℝ → ℂ) (j : Fin M) : ℂ :=
  (1 / (Complex.I * Real.pi)) *
    (cauchyPV a b u (midpointNode a N j) -
      meshWidth N * ∑ n ∈ Finset.univ.erase j,
        u (midpointNode a N n) / ((midpointNode a N n : ℂ) - midpointNode a N j))

/-- Unfolding lemma for `consistencyError`. -/
theorem consistencyError_def (a b : ℝ) (N M : ℕ) (u : ℝ → ℂ) (j : Fin M) :
    consistencyError a b N M u j = (1 / (Complex.I * Real.pi)) *
      (cauchyPV a b u (midpointNode a N j) -
        meshWidth N * ∑ n ∈ Finset.univ.erase j,
          u (midpointNode a N n) / ((midpointNode a N n : ℂ) - midpointNode a N j)) :=
  rfl

/-- Discrete nodal error $E_j^N = u(x_j^N) - u_j$ from Section 3.3. -/
def discreteError (a : ℝ) (N M : ℕ) (u : ℝ → ℂ) (U : Fin M → ℂ) (j : Fin M) : ℂ :=
  u (midpointNode a N j) - U j

/-- Unfolding lemma for `discreteError`. -/
theorem discreteError_def (a : ℝ) (N M : ℕ) (u : ℝ → ℂ) (U : Fin M → ℂ) (j : Fin M) :
    discreteError a N M u U j = u (midpointNode a N j) - U j :=
  rfl

/-- Piecewise constant approximation error $e^N(x) = u(x) - u^N(x)$ from Section 3.4. -/
def approxError (a : ℝ) (N M : ℕ) (u : ℝ → ℂ) (U : Fin M → ℂ) (x : ℝ) : ℂ :=
  u x - piecewiseConstApprox a N U x

/-- Unfolding lemma for `approxError`. -/
theorem approxError_def (a : ℝ) (N M : ℕ) (u : ℝ → ℂ) (U : Fin M → ℂ) (x : ℝ) :
    approxError a N M u U x = u x - piecewiseConstApprox a N U x :=
  rfl

end Papers.arxiv_2303_13693

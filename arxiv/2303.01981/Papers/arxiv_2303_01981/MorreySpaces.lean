module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runzhe Zhang, Hua Wang, "Several
   inequalities concerning interpolation in classical Fourier analysis", arXiv:2303.01981,
   https://arxiv.org/abs/2303.01981. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.MorreySpace.Basic
public import Papers.arxiv_2303_01981.Spaces

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Morrey and Weak Morrey Spaces on Euclidean Space

This module formalizes the cube-based Morrey spaces $L^{p,\kappa}(\mathbb{R}^n)$ and weak
Morrey spaces $WL^{p,\kappa}(\mathbb{R}^n)$ on `EuclideanSpace ℝ (Fin n)` equipped with Lebesgue
measure (`volume`), building on `Papers.«arxiv-2303.01981».Spaces`, together with their bridges to
`MeasureTheory.eMorreySeminorm`, Chebyshev embeddings, vanishing of constant functions for
$n \ge 1$ and $\kappa < 1$, and scale endpoint identities at $\kappa = 0$ and $\kappa = 1$ under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2303.01981».eCubeMorreyPow`, `Papers.«arxiv-2303.01981».eCubeMorrey`,
  `Papers.«arxiv-2303.01981».cubeMorreyNorm`, `Papers.«arxiv-2303.01981».MemCubeMorrey`,
  `Papers.«arxiv-2303.01981».eWeakCubeMorrey`, `Papers.«arxiv-2303.01981».weakCubeMorreyNorm`,
  `Papers.«arxiv-2303.01981».MemWeakCubeMorrey`: Morrey and weak Morrey functionals, norms, and
  membership predicates, closed-cube characterizations, Minkowski subadditivity, and Chebyshev
  embeddings `L^{p,κ}(ℝ^n) ⊆ WL^{p,κ}(ℝ^n)`.
* `Papers.«arxiv-2303.01981».ae_eq_zero_of_memCubeMorrey_of_bmo_eq_zero`: vanishing of constant
  functions in $L^{p,\kappa}(\mathbb{R}^n)$ for $n \ge 1$ and $\kappa < 1$.
* `Papers.«arxiv-2303.01981».eCubeMorrey_zero_kappa`,
  `Papers.«arxiv-2303.01981».eWeakCubeMorrey_zero_kappa`,
  `Papers.«arxiv-2303.01981».eCubeMorrey_one_kappa`: endpoint identities at $\kappa = 0$ ($L^p$
  and $WL^p$) and $\kappa = 1$ ($L^\infty$).

## Source correspondence

* `main.tex`, Section 1 (lines 137–149), including Remark 1.3 (lines 147–149).
-/

public section

open Filter MeasureTheory Metric Set WithLp
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_01981

private theorem map_volume_ofLp_eq (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).map
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm = (1 : ℝ≥0∞) • volume := by
  rw [one_smul]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).map_eq


section Morrey

/-- The `p`-th power cube-based Morrey functional
$\sup_Q |Q|^{-\kappa} \int_Q |f(y)|^p\,dy$ valued in `ℝ≥0∞`, where `Q` ranges over all
axis-parallel cubes in `EuclideanSpace ℝ (Fin n)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def eCubeMorreyPow {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p κ : ℝ) : ℝ≥0∞ :=
  ⨆ (Q : Set (EuclideanSpace ℝ (Fin n))) (_ : IsAxisCube Q),
    (volume Q) ^ (-κ) * ∫⁻ y in Q, ‖f y‖ₑ ^ p ∂volume

/-- The extended cube-based Morrey seminorm `(eCubeMorreyPow f p κ) ^ (1 / p)` in `ℝ≥0∞`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def eCubeMorrey {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p κ : ℝ) : ℝ≥0∞ :=
  (eCubeMorreyPow f p κ) ^ (1 / p)

/-- The real-valued Morrey norm
$\|f\|_{L^{p,\kappa}} = (\mathrm{eCubeMorrey}\;f\;p\;\kappa).\mathrm{toReal}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cubeMorreyNorm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p κ : ℝ) : ℝ :=
  (eCubeMorrey f p κ).toReal

/-- Membership in the Morrey space $L^{p,\kappa}(\mathbb{R}^n)$: `f` is locally integrable on
`EuclideanSpace ℝ (Fin n)` and has finite extended Morrey seminorm `eCubeMorrey f p κ < ∞`. -/
@[expose, nolint defsWithUnderscore]
def MemCubeMorrey {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p κ : ℝ) : Prop :=
  MeasureTheory.LocallyIntegrable f volume ∧ eCubeMorrey f p κ < ∞

/-- The extended weak Morrey quasinorm
$\sup_Q \sup_{\lambda > 0} |Q|^{-\kappa/p} \lambda |\{y \in Q : |f(y)| > \lambda\}|^{1/p}$ valued
in `ℝ≥0∞`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def eWeakCubeMorrey {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p κ : ℝ) : ℝ≥0∞ :=
  ⨆ (Q : Set (EuclideanSpace ℝ (Fin n))) (_ : IsAxisCube Q) (lam ∈ Set.Ioi (0 : ℝ)),
    (volume Q) ^ (-κ / p) * ENNReal.ofReal lam * (volume {y ∈ Q | lam < |f y|}) ^ (1 / p)

/-- The real-valued weak Morrey quasinorm
$\|f\|_{WL^{p,\kappa}} = (\mathrm{eWeakCubeMorrey}\;f\;p\;\kappa).\mathrm{toReal}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def weakCubeMorreyNorm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p κ : ℝ) : ℝ :=
  (eWeakCubeMorrey f p κ).toReal

/-- Membership in the weak Morrey space $WL^{p,\kappa}(\mathbb{R}^n)$: `f` is `volume`-a.e.
strongly measurable and has finite extended weak Morrey quasinorm `eWeakCubeMorrey f p κ < ∞`. -/
@[expose, nolint defsWithUnderscore]
def MemWeakCubeMorrey {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p κ : ℝ) : Prop :=
  MeasureTheory.AEStronglyMeasurable f volume ∧ eWeakCubeMorrey f p κ < ∞

/-- Definitional unfolding of `eCubeMorreyPow`. -/
theorem eCubeMorreyPow_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p κ : ℝ) :
    eCubeMorreyPow f p κ =
      ⨆ (Q : Set (EuclideanSpace ℝ (Fin n))) (_ : IsAxisCube Q),
        (volume Q) ^ (-κ) * ∫⁻ y in Q, ‖f y‖ₑ ^ p ∂volume := rfl

/-- Definitional unfolding of `eCubeMorrey`. -/
theorem eCubeMorrey_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p κ : ℝ) :
    eCubeMorrey f p κ = (eCubeMorreyPow f p κ) ^ (1 / p) := rfl

/-- Definitional unfolding of `cubeMorreyNorm`. -/
theorem cubeMorreyNorm_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p κ : ℝ) :
    cubeMorreyNorm f p κ = (eCubeMorrey f p κ).toReal := rfl

/-- Definitional unfolding of `MemCubeMorrey`. -/
theorem memCubeMorrey_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p κ : ℝ) :
    MemCubeMorrey f p κ = (MeasureTheory.LocallyIntegrable f volume ∧ eCubeMorrey f p κ < ∞) := rfl

/-- Equivalence characterization for `MemCubeMorrey`. -/
@[grind =]
theorem memCubeMorrey_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p κ : ℝ} :
    MemCubeMorrey f p κ ↔ MeasureTheory.LocallyIntegrable f volume ∧ eCubeMorrey f p κ < ∞ :=
  Iff.rfl

/-- Definitional unfolding of `eWeakCubeMorrey`. -/
theorem eWeakCubeMorrey_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p κ : ℝ) :
    eWeakCubeMorrey f p κ =
      ⨆ (Q : Set (EuclideanSpace ℝ (Fin n))) (_ : IsAxisCube Q) (lam ∈ Set.Ioi (0 : ℝ)),
        (volume Q) ^ (-κ / p) * ENNReal.ofReal lam * (volume {y ∈ Q | lam < |f y|}) ^ (1 / p) :=
  rfl

/-- Definitional unfolding of `weakCubeMorreyNorm`. -/
theorem weakCubeMorreyNorm_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p κ : ℝ) :
    weakCubeMorreyNorm f p κ = (eWeakCubeMorrey f p κ).toReal := rfl

/-- Definitional unfolding of `MemWeakCubeMorrey`. -/
theorem memWeakCubeMorrey_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p κ : ℝ) :
    MemWeakCubeMorrey f p κ =
      (MeasureTheory.AEStronglyMeasurable f volume ∧ eWeakCubeMorrey f p κ < ∞) := rfl

/-- Equivalence characterization for `MemWeakCubeMorrey`. -/
@[grind =]
theorem memWeakCubeMorrey_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p κ : ℝ} :
    MemWeakCubeMorrey f p κ ↔
      MeasureTheory.AEStronglyMeasurable f volume ∧ eWeakCubeMorrey f p κ < ∞ := Iff.rfl

/-- Extraction of `LocallyIntegrable` from `MemCubeMorrey`. -/
theorem MemCubeMorrey.locallyIntegrable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p κ : ℝ}
    (hf : MemCubeMorrey f p κ) : MeasureTheory.LocallyIntegrable f volume := hf.1

/-- Extraction of `AEStronglyMeasurable` from `MemCubeMorrey`. -/
theorem MemCubeMorrey.aestronglyMeasurable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p κ : ℝ}
    (hf : MemCubeMorrey f p κ) : MeasureTheory.AEStronglyMeasurable f volume :=
  hf.1.aestronglyMeasurable

/-- Extraction of `eCubeMorrey f p κ < ∞` from `MemCubeMorrey`. -/
theorem MemCubeMorrey.eCubeMorrey_lt_top {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p κ : ℝ}
    (hf : MemCubeMorrey f p κ) : eCubeMorrey f p κ < ∞ := hf.2

/-- Extraction of `eCubeMorrey f p κ ≠ ∞` from `MemCubeMorrey`. -/
theorem MemCubeMorrey.eCubeMorrey_ne_top {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p κ : ℝ}
    (hf : MemCubeMorrey f p κ) : eCubeMorrey f p κ ≠ ∞ := hf.2.ne

/-- Raising `eCubeMorrey f p κ` to the power `p > 0` recovers `eCubeMorreyPow f p κ`. -/
theorem eCubeMorrey_rpow_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : ℝ} (hp : 0 < p)
    (κ : ℝ) : (eCubeMorrey f p κ) ^ p = eCubeMorreyPow f p κ := by
  rw [eCubeMorrey_def, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- Finiteness of `eCubeMorreyPow f p κ` for `f ∈ L^{p,κ}(ℝ^n)` (`0 < p`). -/
theorem MemCubeMorrey.eCubeMorreyPow_lt_top {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p κ : ℝ}
    (hp : 0 < p) (hf : MemCubeMorrey f p κ) : eCubeMorreyPow f p κ < ∞ :=
  eCubeMorrey_rpow_eq f hp κ ▸ ENNReal.rpow_lt_top_of_nonneg hp.le hf.2.ne

/-- Extraction of `AEStronglyMeasurable` from `MemWeakCubeMorrey`. -/
theorem MemWeakCubeMorrey.aestronglyMeasurable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p κ : ℝ} (hf : MemWeakCubeMorrey f p κ) : MeasureTheory.AEStronglyMeasurable f volume := hf.1

/-- Extraction of `eWeakCubeMorrey f p κ < ∞` from `MemWeakCubeMorrey`. -/
theorem MemWeakCubeMorrey.eWeakCubeMorrey_lt_top {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p κ : ℝ} (hf : MemWeakCubeMorrey f p κ) : eWeakCubeMorrey f p κ < ∞ := hf.2

/-- Extraction of `eWeakCubeMorrey f p κ ≠ ∞` from `MemWeakCubeMorrey`. -/
theorem MemWeakCubeMorrey.eWeakCubeMorrey_ne_top {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p κ : ℝ} (hf : MemWeakCubeMorrey f p κ) : eWeakCubeMorrey f p κ ≠ ∞ := hf.2.ne

/-- Coercing `cubeMorreyNorm f p κ` via `ENNReal.ofReal` recovers `eCubeMorrey f p κ` for
`f ∈ L^{p,κ}(ℝ^n)`. -/
theorem ofReal_cubeMorreyNorm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p κ : ℝ}
    (hf : MemCubeMorrey f p κ) : ENNReal.ofReal (cubeMorreyNorm f p κ) = eCubeMorrey f p κ :=
  ENNReal.ofReal_toReal hf.eCubeMorrey_ne_top

/-- Coercing `weakCubeMorreyNorm f p κ` via `ENNReal.ofReal` recovers `eWeakCubeMorrey f p κ` for
`f ∈ WL^{p,κ}(ℝ^n)`. -/
theorem ofReal_weakCubeMorreyNorm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p κ : ℝ}
    (hf : MemWeakCubeMorrey f p κ) :
    ENNReal.ofReal (weakCubeMorreyNorm f p κ) = eWeakCubeMorrey f p κ :=
  ENNReal.ofReal_toReal hf.eWeakCubeMorrey_ne_top

/-- `cubeMorreyNorm f p κ` is always nonnegative. -/
@[simp]
theorem cubeMorreyNorm_nonneg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p κ : ℝ) :
    0 ≤ cubeMorreyNorm f p κ :=
  ENNReal.toReal_nonneg

/-- `weakCubeMorreyNorm f p κ` is always nonnegative. -/
@[simp]
theorem weakCubeMorreyNorm_nonneg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p κ : ℝ) :
    0 ≤ weakCubeMorreyNorm f p κ :=
  ENNReal.toReal_nonneg

/-- Introduction bound for `eCubeMorreyPow` on any axis-parallel cube `Q`. -/
theorem le_eCubeMorreyPow {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p κ : ℝ)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsAxisCube Q) :
    (volume Q) ^ (-κ) * ∫⁻ y in Q, ‖f y‖ₑ ^ p ∂volume ≤ eCubeMorreyPow f p κ :=
  le_iSup₂_of_le Q hQ le_rfl

/-- Upper-bound characterization of `eCubeMorreyPow`. -/
theorem eCubeMorreyPow_le_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p κ : ℝ} {C : ℝ≥0∞} :
    eCubeMorreyPow f p κ ≤ C ↔
      ∀ Q, IsAxisCube Q → (volume Q) ^ (-κ) * ∫⁻ y in Q, ‖f y‖ₑ ^ p ∂volume ≤ C :=
  iSup₂_le_iff

/-- **Closed-cube characterization of `eCubeMorreyPow`**: the supremum over all axis-parallel cubes
equals the supremum over closed cubes `closedCube c r` (`r > 0`). -/
theorem eCubeMorreyPow_eq_iSup_closedCube {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p κ : ℝ) :
    eCubeMorreyPow f p κ =
      ⨆ (c : Fin n → ℝ) (r : ℝ) (_ : 0 < r),
        (volume (closedCube c r)) ^ (-κ) * ∫⁻ y in closedCube c r, ‖f y‖ₑ ^ p ∂volume := by
  refine le_antisymm (eCubeMorreyPow_le_iff.2 fun Q hQ ↦ ?_)
    (iSup_le fun c ↦ iSup_le fun r ↦ iSup_le fun hr ↦
      le_eCubeMorreyPow f p κ (isAxisCube_closedCube c hr))
  obtain ⟨c, r, hr, hae, _⟩ := hQ.exists_ae_eq_closedCube
  rw [measure_congr hae, setLIntegral_congr hae]
  exact le_iSup₂_of_le c r (le_iSup_of_le hr le_rfl)

/-- **Closed-cube characterization of `eWeakCubeMorrey`**: the supremum over all axis-parallel cubes
equals the supremum over closed cubes `closedCube c r` (`r > 0`). -/
theorem eWeakCubeMorrey_eq_iSup_closedCube {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p κ : ℝ) :
    eWeakCubeMorrey f p κ =
      ⨆ (c : Fin n → ℝ) (r : ℝ) (_ : 0 < r) (lam ∈ Set.Ioi (0 : ℝ)),
        (volume (closedCube c r)) ^ (-κ / p) * ENNReal.ofReal lam *
          (volume {y ∈ closedCube c r | lam < |f y|}) ^ (1 / p) := by
  refine le_antisymm
    (iSup₂_le fun Q hQ ↦ iSup₂_le fun lam hlam ↦ ?_)
    (iSup_le fun c ↦ iSup_le fun r ↦ iSup_le fun hr ↦ iSup₂_le fun lam hlam ↦
      le_iSup₂_of_le (closedCube c r) (isAxisCube_closedCube c hr)
        (le_iSup₂_of_le lam hlam le_rfl))
  obtain ⟨c, r, hr, hae, _⟩ := hQ.exists_ae_eq_closedCube
  have hmeas_eq : volume {y ∈ Q | lam < |f y|} = volume {y ∈ closedCube c r | lam < |f y|} :=
    measure_congr (hae.mono fun _ hy ↦ and_congr_left' hy)
  rw [measure_congr hae, hmeas_eq]
  exact le_iSup₂_of_le c r (le_iSup_of_le hr (le_iSup₂_of_le lam hlam le_rfl))

/-- For `1 ≤ p`, `MemCubeMorrey f p κ` is equivalent to `AEStronglyMeasurable f volume` together
with `eCubeMorrey f p κ < ∞` (local integrability follows automatically by Hölder's inequality on
compact subsets enclosed in `closedCube 0 R`). -/
theorem memCubeMorrey_iff_aestronglyMeasurable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p κ : ℝ} (hp : 1 ≤ p) :
    MemCubeMorrey f p κ ↔ MeasureTheory.AEStronglyMeasurable f volume ∧ eCubeMorrey f p κ < ∞ := by
  refine ⟨fun hf ↦ ⟨hf.aestronglyMeasurable, hf.2⟩, fun ⟨hf_meas, hfin⟩ ↦ ⟨?_, hfin⟩⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpow_lt : eCubeMorreyPow f p κ < ∞ :=
    eCubeMorrey_rpow_eq f hp0 κ ▸ ENNReal.rpow_lt_top_of_nonneg hp0.le hfin.ne
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  set S : ℝ := max R 1
  have hS : 0 < S := lt_max_of_lt_right one_pos
  have hKS : K ⊆ closedCube (0 : Fin n → ℝ) S := by
    intro x hx
    have hball : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) S :=
      closedBall_subset_closedBall (le_max_left R 1) (hKR hx)
    exact PiLp.closedBall_subset_preimage_ofLp_closedBall (0 : EuclideanSpace ℝ (Fin n)) S hball
  have hQ : IsAxisCube (closedCube (0 : Fin n → ℝ) S) := isAxisCube_closedCube 0 hS
  have hv_pos : (volume (closedCube (0 : Fin n → ℝ) S)) ^ (-κ) ≠ 0 :=
    (ENNReal.rpow_pos hQ.volume_pos hQ.volume_ne_top).ne'
  have hv_top : (volume (closedCube (0 : Fin n → ℝ) S)) ^ (-κ) ≠ ∞ := by
    simp [ENNReal.rpow_eq_top_iff, hQ.volume_ne_zero, hQ.volume_ne_top]
  have hint_pow : ∫⁻ y in closedCube (0 : Fin n → ℝ) S, ‖f y‖ₑ ^ p ∂volume < ∞ := by
    refine lt_of_le_of_lt ?_ (ENNReal.div_lt_top hpow_lt.ne hv_pos)
    rw [ENNReal.le_div_iff_mul_le (.inl hv_pos) (.inl hv_top), mul_comm]
    exact le_eCubeMorreyPow f p κ hQ
  have hmemLp : MemLp f (ENNReal.ofReal p) (volume.restrict (closedCube (0 : Fin n → ℝ) S)) := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hf_meas.restrict, ENNReal.toReal_ofReal hp0.le]
    exact hint_pow
  have : Fact (volume (closedCube (0 : Fin n → ℝ) S) < ∞) := ⟨hQ.volume_lt_top⟩
  have hf_on : IntegrableOn f (closedCube (0 : Fin n → ℝ) S) volume := by
    rw [IntegrableOn, ← memLp_one_iff_integrable]
    exact hmemLp.mono_exponent (ENNReal.one_le_ofReal.2 hp)
  exact hf_on.mono_set hKS

/-- **Exact bridge to `MeasureTheory.eMorreySeminorm`**: for `0 < p`,
`eCubeMorrey f p κ = ENNReal.ofReal (2 ^ (-(n * κ / p))) *
  MeasureTheory.eMorreySeminorm volume p (n * κ) (f ∘ WithLp.toLp 2)`. -/
theorem eCubeMorrey_eq_eMorreySeminorm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : ℝ}
    (hp : 0 < p) (κ : ℝ) :
    eCubeMorrey f p κ =
      ENNReal.ofReal ((2 : ℝ) ^ (-(n * κ / p))) *
        MeasureTheory.eMorreySeminorm volume p (n * κ) (f ∘ WithLp.toLp 2) := by
  have he := map_volume_ofLp_eq n
  have hpow : eCubeMorreyPow f p κ =
      ENNReal.ofReal ((2 : ℝ) ^ (-(n * κ))) *
        MeasureTheory.eMorreySeminormPow volume p (n * κ) (f ∘ WithLp.toLp 2) := by
    rw [eCubeMorreyPow_eq_iSup_closedCube, MeasureTheory.eMorreySeminormPow_def, ENNReal.mul_iSup]
    refine iSup_congr fun c ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun r ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun hr ↦ ?_
    have hvol : (volume (closedCube c r)) ^ (-κ) =
        ENNReal.ofReal ((2 : ℝ) ^ (-(n * κ))) * ENNReal.ofReal (r ^ (-(n * κ))) := by
      rw [volume_closedCube c hr.le, ENNReal.ofReal_rpow_of_pos (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [← Real.rpow_natCast (2 * r) n, ← Real.rpow_mul (by positivity),
        Real.mul_rpow zero_le_two hr.le]
      congr 2 <;> ring
    have hint : ∫⁻ y in closedCube c r, ‖f y‖ₑ ^ p ∂volume =
        ∫⁻ z in closedBall c r, ‖(f ∘ WithLp.toLp 2) z‖ₑ ^ p ∂volume := by
      have h0 := TauCeti.setLIntegral_comp_preimage_of_map_eq_smul
        (e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm) he
        (fun z ↦ ‖(f ∘ WithLp.toLp 2) z‖ₑ ^ p) (closedBall c r)
      simpa only [MeasurableEquiv.coe_toLp_symm, Function.comp_def, closedCube_def, one_mul,
        ENNReal.toReal_one] using h0
    rw [hvol, hint, mul_assoc]
  rw [eCubeMorrey_def, hpow, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← MeasureTheory.eMorreySeminorm_def, ENNReal.ofReal_rpow_of_pos (by positivity),
    ← Real.rpow_mul zero_le_two]
  congr 3
  ring

/-- `eCubeMorreyPow` depends only on the `volume`-a.e. class of `f`. -/
theorem eCubeMorreyPow_congr_ae {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : f =ᵐ[volume] g) (p κ : ℝ) : eCubeMorreyPow f p κ = eCubeMorreyPow g p κ := by
  simp only [eCubeMorreyPow_def]
  refine iSup_congr fun Q ↦ iSup_congr fun _ ↦ congrArg _ (lintegral_congr_ae ?_)
  exact (ae_restrict_of_ae h).mono fun _ hy ↦ by dsimp only; rw [hy]

/-- `eCubeMorrey` depends only on the `volume`-a.e. class of `f`. -/
theorem eCubeMorrey_congr_ae {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : f =ᵐ[volume] g) (p κ : ℝ) : eCubeMorrey f p κ = eCubeMorrey g p κ :=
  congrArg (· ^ (1 / p)) (eCubeMorreyPow_congr_ae h p κ)

/-- `cubeMorreyNorm` depends only on the `volume`-a.e. class of `f`. -/
theorem cubeMorreyNorm_congr_ae {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : f =ᵐ[volume] g) (p κ : ℝ) : cubeMorreyNorm f p κ = cubeMorreyNorm g p κ := by
  rw [cubeMorreyNorm_def, cubeMorreyNorm_def, eCubeMorrey_congr_ae h]

/-- `MemCubeMorrey` is invariant under `volume`-a.e. equality. -/
theorem MemCubeMorrey.congr_ae {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ} {p κ : ℝ}
    (hf : MemCubeMorrey f p κ) (h : f =ᵐ[volume] g) : MemCubeMorrey g p κ :=
  ⟨hf.1.congr h, eCubeMorrey_congr_ae h p κ ▸ hf.2⟩

/-- `eWeakCubeMorrey` depends only on the `volume`-a.e. class of `f`. -/
theorem eWeakCubeMorrey_congr_ae {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : f =ᵐ[volume] g) (p κ : ℝ) : eWeakCubeMorrey f p κ = eWeakCubeMorrey g p κ := by
  simp only [eWeakCubeMorrey_def]
  refine iSup_congr fun Q ↦ iSup_congr fun _ ↦ iSup_congr fun lam ↦ iSup_congr fun _ ↦ ?_
  have hmeas : volume {y ∈ Q | lam < |f y|} = volume {y ∈ Q | lam < |g y|} :=
    measure_congr (h.mono fun y hy ↦ by simp [hy])
  rw [hmeas]

/-- `weakCubeMorreyNorm` depends only on the `volume`-a.e. class of `f`. -/
theorem weakCubeMorreyNorm_congr_ae {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : f =ᵐ[volume] g) (p κ : ℝ) : weakCubeMorreyNorm f p κ = weakCubeMorreyNorm g p κ := by
  rw [weakCubeMorreyNorm_def, weakCubeMorreyNorm_def, eWeakCubeMorrey_congr_ae h]

/-- `MemWeakCubeMorrey` is invariant under `volume`-a.e. equality. -/
theorem MemWeakCubeMorrey.congr_ae {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ} {p κ : ℝ}
    (hf : MemWeakCubeMorrey f p κ) (h : f =ᵐ[volume] g) : MemWeakCubeMorrey g p κ :=
  ⟨hf.1.congr h, eWeakCubeMorrey_congr_ae h p κ ▸ hf.2⟩

/-- `eCubeMorreyPow` of the zero function vanishes for `0 < p`. -/
@[simp]
theorem eCubeMorreyPow_zero {n : ℕ} {p : ℝ} (hp : 0 < p) (κ : ℝ) :
    eCubeMorreyPow (0 : EuclideanSpace ℝ (Fin n) → ℝ) p κ = 0 := by
  simp [eCubeMorreyPow_def, ENNReal.zero_rpow_of_pos hp]

/-- `eCubeMorrey` of the zero function vanishes for `0 < p`. -/
@[simp]
theorem eCubeMorrey_zero {n : ℕ} {p : ℝ} (hp : 0 < p) (κ : ℝ) :
    eCubeMorrey (0 : EuclideanSpace ℝ (Fin n) → ℝ) p κ = 0 := by
  rw [eCubeMorrey_def, eCubeMorreyPow_zero hp, ENNReal.zero_rpow_of_pos (one_div_pos.2 hp)]

/-- `cubeMorreyNorm` of the zero function vanishes for `0 < p`. -/
@[simp]
theorem cubeMorreyNorm_zero {n : ℕ} {p : ℝ} (hp : 0 < p) (κ : ℝ) :
    cubeMorreyNorm (0 : EuclideanSpace ℝ (Fin n) → ℝ) p κ = 0 := by
  simp [cubeMorreyNorm_def, hp]

/-- The zero function belongs to `L^{p,κ}(ℝ^n)` for `0 < p`. -/
theorem memCubeMorrey_zero {n : ℕ} {p : ℝ} (hp : 0 < p) (κ : ℝ) :
    MemCubeMorrey (0 : EuclideanSpace ℝ (Fin n) → ℝ) p κ :=
  ⟨locallyIntegrable_zero, by simp [hp]⟩

/-- `eWeakCubeMorrey` of the zero function vanishes for `0 < p`. -/
@[simp]
theorem eWeakCubeMorrey_zero {n : ℕ} {p : ℝ} (hp : 0 < p) (κ : ℝ) :
    eWeakCubeMorrey (0 : EuclideanSpace ℝ (Fin n) → ℝ) p κ = 0 := by
  rw [eWeakCubeMorrey_def]
  refine le_antisymm (iSup₂_le fun Q _ ↦ iSup₂_le fun lam (hlam : 0 < lam) ↦ ?_) zero_le
  have hempty : {y ∈ Q | lam < |(0 : EuclideanSpace ℝ (Fin n) → ℝ) y|} = ∅ := by
    ext y
    simp only [Pi.zero_apply, abs_zero, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
      not_lt]
    exact fun _ ↦ hlam.le
  rw [hempty, measure_empty, ENNReal.zero_rpow_of_pos (one_div_pos.2 hp), mul_zero]

/-- `weakCubeMorreyNorm` of the zero function vanishes for `0 < p`. -/
@[simp]
theorem weakCubeMorreyNorm_zero {n : ℕ} {p : ℝ} (hp : 0 < p) (κ : ℝ) :
    weakCubeMorreyNorm (0 : EuclideanSpace ℝ (Fin n) → ℝ) p κ = 0 := by
  simp [weakCubeMorreyNorm_def, hp]

/-- The zero function belongs to `WL^{p,κ}(ℝ^n)` for `0 < p`. -/
theorem memWeakCubeMorrey_zero {n : ℕ} {p : ℝ} (hp : 0 < p) (κ : ℝ) :
    MemWeakCubeMorrey (0 : EuclideanSpace ℝ (Fin n) → ℝ) p κ :=
  ⟨aestronglyMeasurable_zero, by simp [hp]⟩

/-- Negation invariance of `eCubeMorreyPow`. -/
@[simp]
theorem eCubeMorreyPow_neg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p κ : ℝ) :
    eCubeMorreyPow (-f) p κ = eCubeMorreyPow f p κ := by
  simp [eCubeMorreyPow_def]

/-- Negation invariance of `eCubeMorrey`. -/
@[simp]
theorem eCubeMorrey_neg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p κ : ℝ) :
    eCubeMorrey (-f) p κ = eCubeMorrey f p κ := by
  simp [eCubeMorrey_def]

/-- Negation invariance of `cubeMorreyNorm`. -/
@[simp]
theorem cubeMorreyNorm_neg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p κ : ℝ) :
    cubeMorreyNorm (-f) p κ = cubeMorreyNorm f p κ := by
  simp [cubeMorreyNorm_def]

/-- Negation closure of `MemCubeMorrey`. -/
theorem MemCubeMorrey.neg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p κ : ℝ}
    (hf : MemCubeMorrey f p κ) : MemCubeMorrey (-f) p κ :=
  ⟨hf.1.neg, by simpa using hf.2⟩

/-- Negation invariance of `eWeakCubeMorrey`. -/
@[simp]
theorem eWeakCubeMorrey_neg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p κ : ℝ) :
    eWeakCubeMorrey (-f) p κ = eWeakCubeMorrey f p κ := by
  simp [eWeakCubeMorrey_def]

/-- Negation invariance of `weakCubeMorreyNorm`. -/
@[simp]
theorem weakCubeMorreyNorm_neg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p κ : ℝ) :
    weakCubeMorreyNorm (-f) p κ = weakCubeMorreyNorm f p κ := by
  simp [weakCubeMorreyNorm_def]

/-- Negation closure of `MemWeakCubeMorrey`. -/
theorem MemWeakCubeMorrey.neg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p κ : ℝ}
    (hf : MemWeakCubeMorrey f p κ) : MemWeakCubeMorrey (-f) p κ :=
  ⟨hf.1.neg, by simpa using hf.2⟩

/-- Scalar homogeneity of `eCubeMorrey` (`0 < p`):
`eCubeMorrey (k • f) p κ = ‖k‖ₑ * eCubeMorrey f p κ`. -/
@[simp]
theorem eCubeMorrey_const_smul {n : ℕ} (k : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : ℝ}
    (hp : 0 < p) (κ : ℝ) :
    eCubeMorrey (k • f) p κ = ‖k‖ₑ * eCubeMorrey f p κ := by
  rw [eCubeMorrey_eq_eMorreySeminorm _ hp, eCubeMorrey_eq_eMorreySeminorm _ hp]
  have hsmul : (k • f) ∘ WithLp.toLp 2 = k • (f ∘ WithLp.toLp 2) := rfl
  rw [hsmul, MeasureTheory.eMorreySeminorm_const_smul hp, mul_left_comm]

/-- Scalar homogeneity of `cubeMorreyNorm` (`0 < p`):
`cubeMorreyNorm (k • f) p κ = |k| * cubeMorreyNorm f p κ`. -/
@[simp]
theorem cubeMorreyNorm_const_smul {n : ℕ} (k : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : ℝ}
    (hp : 0 < p) (κ : ℝ) :
    cubeMorreyNorm (k • f) p κ = |k| * cubeMorreyNorm f p κ := by
  rw [cubeMorreyNorm_def, eCubeMorrey_const_smul k f hp, ENNReal.toReal_mul, toReal_eNorm,
    Real.norm_eq_abs, cubeMorreyNorm_def]

/-- Scalar multiplication closure of `MemCubeMorrey` (`0 < p`). -/
theorem MemCubeMorrey.const_smul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p κ : ℝ}
    (hp : 0 < p) (hf : MemCubeMorrey f p κ) (k : ℝ) : MemCubeMorrey (k • f) p κ :=
  ⟨hf.1.smul k, by rw [eCubeMorrey_const_smul k f hp]; exact ENNReal.mul_lt_top eNorm_lt_top hf.2⟩

/-- Scalar homogeneity of `eWeakCubeMorrey` (`0 < p`):
`eWeakCubeMorrey (k • f) p κ = ‖k‖ₑ * eWeakCubeMorrey f p κ`. -/
@[simp]
theorem eWeakCubeMorrey_const_smul {n : ℕ} (k : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : ℝ}
    (hp : 0 < p) (κ : ℝ) :
    eWeakCubeMorrey (k • f) p κ = ‖k‖ₑ * eWeakCubeMorrey f p κ := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [hp]
  have hk_pos : 0 < |k| := abs_pos.2 hk
  have hk_enorm : ‖k‖ₑ = ENNReal.ofReal |k| := by rw [← ofReal_norm, Real.norm_eq_abs]
  rw [hk_enorm, eWeakCubeMorrey_def, eWeakCubeMorrey_def, ENNReal.mul_iSup]
  refine iSup_congr fun Q ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun hQ ↦ ?_
  refine le_antisymm (iSup₂_le fun lam (hlam : 0 < lam) ↦ ?_) ?_
  · set t := lam / |k|
    have ht : 0 < t := div_pos hlam hk_pos
    have hset : {y ∈ Q | lam < |(k • f) y|} = {y ∈ Q | t < |f y|} := by
      ext y
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, mem_ofPred_eq, and_congr_right_iff]
      intro _
      rw [div_lt_iff₀ hk_pos, mul_comm]
    have hlam_eq : ENNReal.ofReal lam = ENNReal.ofReal |k| * ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_mul hk_pos.le, mul_div_cancel₀ _ hk_pos.ne']
    rw [hset, hlam_eq]
    calc (volume Q) ^ (-κ / p) * (ENNReal.ofReal |k| * ENNReal.ofReal t) *
            (volume {y ∈ Q | t < |f y|}) ^ (1 / p)
        = ENNReal.ofReal |k| *
            ((volume Q) ^ (-κ / p) * ENNReal.ofReal t *
              (volume {y ∈ Q | t < |f y|}) ^ (1 / p)) := by ring
      _ ≤ ENNReal.ofReal |k| *
            ⨆ lam ∈ Ioi (0 : ℝ), (volume Q) ^ (-κ / p) * ENNReal.ofReal lam *
              (volume {y ∈ Q | lam < |f y|}) ^ (1 / p) := by
          refine mul_le_mul_right ?_ _
          exact le_iSup₂_of_le (α := ℝ≥0∞) (i := t) ht le_rfl
  · rw [ENNReal.mul_iSup]
    refine iSup_le fun t ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun (ht : 0 < t) ↦ ?_
    set lam := |k| * t
    have hlam : 0 < lam := mul_pos hk_pos ht
    have hset : {y ∈ Q | t < |f y|} = {y ∈ Q | lam < |(k • f) y|} := by
      ext y
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, mem_ofPred_eq, and_congr_right_iff, lam]
      intro _
      exact (mul_lt_mul_iff_right₀ hk_pos).symm
    have hlam_eq : ENNReal.ofReal |k| * ENNReal.ofReal t = ENNReal.ofReal lam :=
      (ENNReal.ofReal_mul hk_pos.le).symm
    calc ENNReal.ofReal |k| *
            ((volume Q) ^ (-κ / p) * ENNReal.ofReal t *
              (volume {y ∈ Q | t < |f y|}) ^ (1 / p))
        = (volume Q) ^ (-κ / p) * (ENNReal.ofReal |k| * ENNReal.ofReal t) *
            (volume {y ∈ Q | t < |f y|}) ^ (1 / p) := by ring
      _ = (volume Q) ^ (-κ / p) * ENNReal.ofReal lam *
            (volume {y ∈ Q | lam < |(k • f) y|}) ^ (1 / p) := by rw [hlam_eq, hset]
      _ ≤ _ := le_iSup₂_of_le lam hlam le_rfl

/-- Scalar homogeneity of `weakCubeMorreyNorm` (`0 < p`):
`weakCubeMorreyNorm (k • f) p κ = |k| * weakCubeMorreyNorm f p κ`. -/
@[simp]
theorem weakCubeMorreyNorm_const_smul {n : ℕ} (k : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : ℝ}
    (hp : 0 < p) (κ : ℝ) :
    weakCubeMorreyNorm (k • f) p κ = |k| * weakCubeMorreyNorm f p κ := by
  rw [weakCubeMorreyNorm_def, eWeakCubeMorrey_const_smul k f hp, ENNReal.toReal_mul, toReal_eNorm,
    Real.norm_eq_abs, weakCubeMorreyNorm_def]

/-- Scalar multiplication closure of `MemWeakCubeMorrey` (`0 < p`). -/
theorem MemWeakCubeMorrey.const_smul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p κ : ℝ}
    (hp : 0 < p) (hf : MemWeakCubeMorrey f p κ) (k : ℝ) : MemWeakCubeMorrey (k • f) p κ :=
  ⟨hf.1.const_smul k, by
    rw [eWeakCubeMorrey_const_smul k f hp]
    exact ENNReal.mul_lt_top eNorm_lt_top hf.2⟩

/-- Minkowski subadditivity of `eCubeMorrey` (`1 ≤ p`). -/
theorem eCubeMorrey_add_le {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ} {p κ : ℝ} (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    eCubeMorrey (f + g) p κ ≤ eCubeMorrey f p κ + eCubeMorrey g p κ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [eCubeMorrey_eq_eMorreySeminorm _ hp0, eCubeMorrey_eq_eMorreySeminorm _ hp0,
    eCubeMorrey_eq_eMorreySeminorm _ hp0, ← mul_add]
  refine mul_le_mul_right ?_ _
  have hadd : (f + g) ∘ WithLp.toLp 2 = (f ∘ WithLp.toLp 2) + (g ∘ WithLp.toLp 2) := rfl
  rw [hadd]
  exact MeasureTheory.eMorreySeminorm_add_le hp
    (hf.comp_quasiMeasurePreserving
      (PiLp.volume_preserving_toLp (Fin n)).quasiMeasurePreserving).eNorm
    (hg.comp_quasiMeasurePreserving
      (PiLp.volume_preserving_toLp (Fin n)).quasiMeasurePreserving).eNorm

/-- Addition closure of `MemCubeMorrey` (`1 ≤ p`). -/
theorem MemCubeMorrey.add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ} {p κ : ℝ} (hp : 1 ≤ p)
    (hf : MemCubeMorrey f p κ) (hg : MemCubeMorrey g p κ) : MemCubeMorrey (f + g) p κ :=
  ⟨hf.1.add hg.1, (eCubeMorrey_add_le hp hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt
    (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩)⟩

/-- Subtraction closure of `MemCubeMorrey` (`1 ≤ p`). -/
theorem MemCubeMorrey.sub {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ} {p κ : ℝ} (hp : 1 ≤ p)
    (hf : MemCubeMorrey f p κ) (hg : MemCubeMorrey g p κ) : MemCubeMorrey (f - g) p κ := by
  simpa [sub_eq_add_neg] using hf.add hp hg.neg

/-- Every `f ∈ L^{p,κ}(ℝ^n)` (`1 ≤ p`) has `|f|^p` integrable on every axis-parallel cube `Q`. -/
theorem MemCubeMorrey.integrableOn_rpow {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p κ : ℝ}
    (hp : 1 ≤ p) (hf : MemCubeMorrey f p κ) {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : IsAxisCube Q) : IntegrableOn (fun y ↦ |f y| ^ p) Q volume := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hv_pos : (volume Q) ^ (-κ) ≠ 0 := (ENNReal.rpow_pos hQ.volume_pos hQ.volume_ne_top).ne'
  have hv_top : (volume Q) ^ (-κ) ≠ ∞ := by
    simp [ENNReal.rpow_eq_top_iff, hQ.volume_ne_zero, hQ.volume_ne_top]
  have hint_pow : ∫⁻ y in Q, ‖f y‖ₑ ^ p ∂volume < ∞ := by
    refine lt_of_le_of_lt ?_ (ENNReal.div_lt_top (hf.eCubeMorreyPow_lt_top hp0).ne hv_pos)
    rw [ENNReal.le_div_iff_mul_le (.inl hv_pos) (.inl hv_top), mul_comm]
    exact le_eCubeMorreyPow f p κ hQ
  have hmemLp : MemLp f (ENNReal.ofReal p) (volume.restrict Q) := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable.restrict, ENNReal.toReal_ofReal hp0.le]
    exact hint_pow
  change Integrable (fun y ↦ |f y| ^ p) (volume.restrict Q)
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
    hmemLp.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top

/-- **Bochner integral bound on cubes for `L^{p,κ}(ℝ^n)`**: for `1 ≤ p`, `f ∈ L^{p,κ}(ℝ^n)`, and
any axis-parallel cube `Q`,
`(volume.real Q) ^ (-κ) * ∫ y in Q, |f y| ^ p ∂volume ≤ (cubeMorreyNorm f p κ) ^ p`. -/
theorem setIntegral_rpow_le_cubeMorreyNorm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p κ : ℝ}
    (hp : 1 ≤ p) (hf : MemCubeMorrey f p κ) {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : IsAxisCube Q) :
    (volume.real Q) ^ (-κ) * ∫ y in Q, |f y| ^ p ∂volume ≤ (cubeMorreyNorm f p κ) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hint := hf.integrableOn_rpow hp hQ
  have hboch : ENNReal.ofReal (∫ y in Q, |f y| ^ p ∂volume) = ∫⁻ y in Q, ‖f y‖ₑ ^ p ∂volume := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun y ↦ by positivity)]
    refine lintegral_congr fun y ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, ← ofReal_norm, Real.norm_eq_abs]
  have hvol : ENNReal.ofReal ((volume.real Q) ^ (-κ)) = (volume Q) ^ (-κ) := by
    rw [← ENNReal.ofReal_rpow_of_pos hQ.volumeReal_pos, measureReal_def,
      ENNReal.ofReal_toReal hQ.volume_ne_top]
  have hle : ENNReal.ofReal ((volume.real Q) ^ (-κ) * ∫ y in Q, |f y| ^ p ∂volume) ≤
      ENNReal.ofReal ((cubeMorreyNorm f p κ) ^ p) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hQ.volumeReal_pos.le _), hvol, hboch,
      ← ENNReal.ofReal_rpow_of_nonneg (cubeMorreyNorm_nonneg f p κ) hp0.le,
      ofReal_cubeMorreyNorm hf, eCubeMorrey_rpow_eq f hp0 κ]
    exact le_eCubeMorreyPow f p κ hQ
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (cubeMorreyNorm_nonneg f p κ) p)).1 hle

/-- **Superlevel tail bound on cubes for `WL^{p,κ}(ℝ^n)`**: for `0 < p`, `0 < lam`,
`f ∈ WL^{p,κ}(ℝ^n)`, and any axis-parallel cube `Q`,
`volume.real {y ∈ Q | lam < |f y|} ≤ (volume.real Q) ^ κ * (weakCubeMorreyNorm f p κ / lam) ^ p`.
-/
theorem volumeReal_gt_le_weakCubeMorreyNorm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p κ lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) (hf : MemWeakCubeMorrey f p κ)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsAxisCube Q) :
    volume.real {y ∈ Q | lam < |f y|} ≤
      (volume.real Q) ^ κ * (weakCubeMorreyNorm f p κ / lam) ^ p := by
  have hle : (volume Q) ^ (-κ / p) * ENNReal.ofReal lam *
      (volume {y ∈ Q | lam < |f y|}) ^ (1 / p) ≤ eWeakCubeMorrey f p κ :=
    le_iSup₂_of_le Q hQ (le_iSup₂_of_le lam hlam le_rfl)
  have hv_pos : (volume Q) ^ (-κ / p) * ENNReal.ofReal lam ≠ 0 :=
    mul_ne_zero (ENNReal.rpow_pos hQ.volume_pos hQ.volume_ne_top).ne'
      (ENNReal.ofReal_pos.2 hlam).ne'
  have hv_top : (volume Q) ^ (-κ / p) * ENNReal.ofReal lam ≠ ∞ :=
    ENNReal.mul_ne_top (by simp [ENNReal.rpow_eq_top_iff, hQ.volume_ne_zero, hQ.volume_ne_top])
      ENNReal.ofReal_ne_top
  have hdiv : (volume {y ∈ Q | lam < |f y|}) ^ (1 / p) ≤
      eWeakCubeMorrey f p κ / ((volume Q) ^ (-κ / p) * ENNReal.ofReal lam) := by
    rw [ENNReal.le_div_iff_mul_le (.inl hv_pos) (.inl hv_top), mul_comm]
    exact hle
  have hrpow := ENNReal.rpow_le_rpow hdiv hp.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at hrpow
  have hrhs_top : (eWeakCubeMorrey f p κ / ((volume Q) ^ (-κ / p) * ENNReal.ofReal lam)) ^ p ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.div_ne_top hf.eWeakCubeMorrey_ne_top hv_pos)
  rw [measureReal_def]
  refine (ENNReal.toReal_mono hrhs_top hrpow).trans_eq ?_
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_div, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hlam.le, ← measureReal_def, ← weakCubeMorreyNorm_def]
  have hQ_pos := hQ.volumeReal_pos
  have hdiv_eq : weakCubeMorreyNorm f p κ / (volume.real Q ^ (-κ / p) * lam) =
      volume.real Q ^ (κ / p) * (weakCubeMorreyNorm f p κ / lam) := by
    rw [neg_div, Real.rpow_neg hQ_pos.le, div_mul_eq_div_div, div_inv_eq_mul]
    ring
  rw [hdiv_eq, Real.mul_rpow (Real.rpow_nonneg hQ_pos.le _)
      (div_nonneg (weakCubeMorreyNorm_nonneg f p κ) hlam.le),
    ← Real.rpow_mul hQ_pos.le, div_mul_cancel₀ _ hp.ne']

/-- **Chebyshev embedding in extended norms (`L^{p,κ}(ℝ^n) ⊆ WL^{p,κ}(ℝ^n)`)**: for `1 ≤ p` and
`volume`-a.e. strongly measurable `f : EuclideanSpace ℝ (Fin n) → ℝ`,
`eWeakCubeMorrey f p κ ≤ eCubeMorrey f p κ`. -/
theorem eWeakCubeMorrey_le_eCubeMorrey {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p κ : ℝ}
    (hp : 1 ≤ p) (hf : AEStronglyMeasurable f volume) :
    eWeakCubeMorrey f p κ ≤ eCubeMorrey f p κ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine iSup₂_le fun Q hQ ↦ iSup₂_le fun lam (hlam : 0 < lam) ↦ ?_
  have hmarkov : ENNReal.ofReal lam ^ p * volume {y ∈ Q | lam < |f y|} ≤
      ∫⁻ y in Q, ‖f y‖ₑ ^ p ∂volume := by
    have hsub : {y ∈ Q | lam < |f y|} ⊆ Q ∩ {y | ENNReal.ofReal lam ^ p ≤ ‖f y‖ₑ ^ p} := by
      intro y ⟨hyQ, hylam⟩
      refine ⟨hyQ, ENNReal.rpow_le_rpow ?_ hp0.le⟩
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal hylam.le
    calc ENNReal.ofReal lam ^ p * volume {y ∈ Q | lam < |f y|}
        ≤ ENNReal.ofReal lam ^ p * volume (Q ∩ {y | ENNReal.ofReal lam ^ p ≤ ‖f y‖ₑ ^ p}) :=
          mul_le_mul_right (measure_mono hsub) _
      _ = ENNReal.ofReal lam ^ p *
            (volume.restrict Q) {y | ENNReal.ofReal lam ^ p ≤ ‖f y‖ₑ ^ p} := by
          rw [Measure.restrict_apply' hQ.measurableSet, inter_comm]
      _ ≤ ∫⁻ y in Q, ‖f y‖ₑ ^ p ∂volume :=
          mul_meas_ge_le_lintegral₀ (hf.restrict.eNorm.pow_const p) _
  have hrpow := ENNReal.rpow_le_rpow hmarkov (one_div_nonneg.2 hp0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp0.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at hrpow
  calc (volume Q) ^ (-κ / p) * ENNReal.ofReal lam * (volume {y ∈ Q | lam < |f y|}) ^ (1 / p)
      = (volume Q) ^ (-κ / p) *
          (ENNReal.ofReal lam * (volume {y ∈ Q | lam < |f y|}) ^ (1 / p)) := mul_assoc _ _ _
    _ ≤ (volume Q) ^ (-κ / p) * (∫⁻ y in Q, ‖f y‖ₑ ^ p ∂volume) ^ (1 / p) :=
        mul_le_mul_right hrpow _
    _ = ((volume Q) ^ (-κ) * ∫⁻ y in Q, ‖f y‖ₑ ^ p ∂volume) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp0.le), ← ENNReal.rpow_mul,
          ← mul_one_div, div_eq_mul_inv]
    _ ≤ eCubeMorrey f p κ :=
        ENNReal.rpow_le_rpow (le_eCubeMorreyPow f p κ hQ) (one_div_nonneg.2 hp0.le)

/-- **Chebyshev embedding (`L^{p,κ}(ℝ^n) ⊆ WL^{p,κ}(ℝ^n)`)**: for `1 ≤ p`, every
`f ∈ L^{p,κ}(ℝ^n)` belongs to `WL^{p,κ}(ℝ^n)`. -/
theorem MemCubeMorrey.memWeakCubeMorrey {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p κ : ℝ}
    (hp : 1 ≤ p) (hf : MemCubeMorrey f p κ) : MemWeakCubeMorrey f p κ :=
  ⟨hf.aestronglyMeasurable,
    (eWeakCubeMorrey_le_eCubeMorrey hp hf.aestronglyMeasurable).trans_lt hf.eCubeMorrey_lt_top⟩

/-- **Chebyshev norm inequality on Morrey spaces**: for `1 ≤ p` and `f ∈ L^{p,κ}(ℝ^n)`,
`weakCubeMorreyNorm f p κ ≤ cubeMorreyNorm f p κ`. -/
theorem weakCubeMorreyNorm_le_cubeMorreyNorm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p κ : ℝ}
    (hp : 1 ≤ p) (hf : MemCubeMorrey f p κ) :
    weakCubeMorreyNorm f p κ ≤ cubeMorreyNorm f p κ :=
  ENNReal.toReal_mono hf.eCubeMorrey_ne_top
    (eWeakCubeMorrey_le_eCubeMorrey hp hf.aestronglyMeasurable)

/-- **Chebyshev superlevel tail bound on cubes for `L^{p,κ}(ℝ^n)`**: for `1 ≤ p`, `0 < lam`,
`f ∈ L^{p,κ}(ℝ^n)`, and any axis-parallel cube `Q`,
`volume.real {y ∈ Q | lam < |f y|} ≤ (volume.real Q) ^ κ * (cubeMorreyNorm f p κ / lam) ^ p`. -/
theorem volumeReal_gt_le_cubeMorreyNorm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p κ lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam) (hf : MemCubeMorrey f p κ)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsAxisCube Q) :
    volume.real {y ∈ Q | lam < |f y|} ≤
      (volume.real Q) ^ κ * (cubeMorreyNorm f p κ / lam) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine (volumeReal_gt_le_weakCubeMorreyNorm hp0 hlam (hf.memWeakCubeMorrey hp) hQ).trans ?_
  gcongr
  · exact div_nonneg (weakCubeMorreyNorm_nonneg f p κ) hlam.le
  · exact weakCubeMorreyNorm_le_cubeMorreyNorm hp hf

/-- **Vanishing of constant functions in `L^{p,κ}(ℝ^n)` for `n ≥ 1` and `κ < 1`**: if `1 ≤ n`,
`1 ≤ p`, `κ < 1`, `f ∈ L^{p,κ}(ℝ^n) ∩ BMO(ℝ^n)`, and `cubeBMONorm f = 0`, then `f =ᵐ[volume] 0`. -/
theorem ae_eq_zero_of_memCubeMorrey_of_bmo_eq_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p κ : ℝ} (hn : 1 ≤ n) (hp : 1 ≤ p) (hκ : κ < 1) (hf : MemCubeMorrey f p κ)
    (hbmo : MemCubeBMO f) (hzero : cubeBMONorm f = 0) :
    f =ᵐ[volume] 0 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨b, hb⟩ := (cubeBMONorm_eq_zero_iff hbmo).1 hzero
  suffices hb0 : b = 0 by
    exact hb.trans (.of_forall fun _ ↦ hb0)
  by_contra hb_ne
  have hb_pos : 0 < |b| ^ p := Real.rpow_pos_of_pos (abs_pos.2 hb_ne) p
  have hn_pos : (0 : ℝ) < (n : ℝ) * (1 - κ) :=
    mul_pos (Nat.cast_pos.2 (Nat.one_le_iff_ne_zero.1 hn |> Nat.pos_of_ne_zero)) (sub_pos.2 hκ)
  have hM_fin : eCubeMorreyPow (fun _ : EuclideanSpace ℝ (Fin n) ↦ b) p κ < ∞ :=
    eCubeMorreyPow_congr_ae hb p κ ▸ hf.eCubeMorreyPow_lt_top hp0
  have hval (R : ℝ) (hR : 0 < R) :
      ENNReal.ofReal (|b| ^ p * (2 * R) ^ ((n : ℝ) * (1 - κ))) ≤
        eCubeMorreyPow (fun _ : EuclideanSpace ℝ (Fin n) ↦ b) p κ := by
    have hQ : IsAxisCube (closedCube (0 : Fin n → ℝ) R) := isAxisCube_closedCube 0 hR
    refine (le_of_eq ?_).trans (le_eCubeMorreyPow (fun _ ↦ b) p κ hQ)
    have hb_enn : ‖b‖ₑ ^ p = ENNReal.ofReal (|b| ^ p) := by
      rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_pos (abs_pos.2 hb_ne)]
    rw [setLIntegral_const, hb_enn, volume_closedCube 0 hR.le,
      ENNReal.ofReal_rpow_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h2R : 0 < 2 * R := by positivity
    rw [← Real.rpow_natCast (2 * R) n, ← Real.rpow_mul h2R.le, mul_left_comm,
      ← Real.rpow_add h2R]
    congr 2
    ring
  have htend : Tendsto
      (fun R : ℝ ↦ ENNReal.ofReal (|b| ^ p * (2 * R) ^ ((n : ℝ) * (1 - κ))))
      atTop (𝓝 ∞) := by
    refine ENNReal.tendsto_ofReal_atTop.comp ?_
    refine Tendsto.const_mul_atTop hb_pos ?_
    exact (tendsto_rpow_atTop hn_pos).comp (tendsto_id.const_mul_atTop two_pos)
  obtain ⟨R, hR1, hR_gt⟩ :=
    (eventually_ge_atTop (1 : ℝ)).and
      ((tendsto_order.1 htend).1 _ hM_fin) |>.exists
  exact (hR_gt.trans_le (hval R (zero_lt_one.trans_le hR1))).false

/-! #### Endpoint Scale Identities (`κ = 0` and `κ = 1`) -/

/-- At `κ = 0` and `1 ≤ p`, `eCubeMorrey f p 0` coincides with `MeasureTheory.eLpNorm` for every
`volume`-a.e. strongly measurable `f`. -/
theorem eCubeMorrey_zero_kappa {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable f volume) :
    eCubeMorrey f p 0 = MeasureTheory.eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hf_comp : AEStronglyMeasurable (f ∘ WithLp.toLp 2) volume :=
    hf.comp_quasiMeasurePreserving (PiLp.volume_preserving_toLp (Fin n)).quasiMeasurePreserving
  have heLp : MeasureTheory.eLpNorm (f ∘ WithLp.toLp 2) (ENNReal.ofReal p) volume =
      MeasureTheory.eLpNorm f (ENNReal.ofReal p) volume :=
    eLpNorm_comp_measurePreserving hf (PiLp.volume_preserving_toLp (Fin n))
  rw [eCubeMorrey_eq_eMorreySeminorm f hp0 0]
  simp only [mul_zero, zero_div, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  rw [MeasureTheory.eMorreySeminorm_zero_growth_eq_eLpNorm volume hp0 hf_comp, heLp]

/-- **Endpoint `κ = 0` (`L^{p,0}(ℝ^n) = L^p(ℝ^n)`)**: for `1 ≤ p`, `MemCubeMorrey f p 0` is
equivalent to `MeasureTheory.MemLp f (ENNReal.ofReal p) volume`. -/
theorem memCubeMorrey_zero_kappa_iff_memLp {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ}
    (hp : 1 ≤ p) :
    MemCubeMorrey f p 0 ↔ MeasureTheory.MemLp f (ENNReal.ofReal p) volume := by
  rw [memCubeMorrey_iff_aestronglyMeasurable hp]
  by_cases hf : AEStronglyMeasurable f volume
  · rw [eCubeMorrey_zero_kappa hp hf, memLp_iff, and_iff_right hf]
  · simp [memLp_iff, hf, eLpNorm_of_not_aestronglyMeasurable]

/-- **Endpoint `κ = 0` real-valued norm identity**: for `1 ≤ p` and
`volume`-a.e. strongly measurable `f`,
`cubeMorreyNorm f p 0 = MeasureTheory.lpNorm f (ENNReal.ofReal p) volume`. -/
theorem cubeMorreyNorm_zero_kappa {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable f volume) :
    cubeMorreyNorm f p 0 = MeasureTheory.lpNorm f (ENNReal.ofReal p) volume := by
  rw [cubeMorreyNorm_def, eCubeMorrey_zero_kappa hp hf, MeasureTheory.toReal_eLpNorm]

/-- **Endpoint `κ = 0` for weak Morrey spaces (`WL^{p,0}(ℝ^n) = WL^p(ℝ^n)`)**: for `0 < p`,
`eWeakCubeMorrey f p 0 = eWeakLp f p`. -/
theorem eWeakCubeMorrey_zero_kappa {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : ℝ}
    (hp : 0 < p) :
    eWeakCubeMorrey f p 0 = eWeakLp f p := by
  refine le_antisymm
    (iSup₂_le fun Q _ ↦ iSup₂_le fun lam (hlam : 0 < lam) ↦ ?_)
    (iSup₂_le fun lam (hlam : 0 < lam) ↦ ?_)
  · simp only [neg_zero, zero_div, ENNReal.rpow_zero, one_mul]
    refine (mul_le_mul_right (ENNReal.rpow_le_rpow (measure_mono (sep_subset_ofPred _ _))
      (one_div_nonneg.2 hp.le)) _).trans ?_
    exact le_iSup₂_of_le lam hlam le_rfl
  · have huniv : {y : EuclideanSpace ℝ (Fin n) | lam < |f y|} =
        ⋃ k : ℕ, {y ∈ closedCube (0 : Fin n → ℝ) ((k : ℝ) + 1) | lam < |f y|} := by
      ext y
      simp only [mem_ofPred_eq, mem_iUnion]
      refine ⟨fun hy ↦ ?_, fun ⟨_, _, hy⟩ ↦ hy⟩
      obtain ⟨k, hk⟩ := exists_nat_ge (dist y.ofLp 0)
      refine ⟨k, ?_, hy⟩
      rw [closedCube_def, mem_preimage, mem_closedBall]
      exact hk.trans (by linarith)
    have hmono : Monotone fun k : ℕ ↦
        {y ∈ closedCube (0 : Fin n → ℝ) ((k : ℝ) + 1) | lam < |f y|} := by
      intro i j hij y ⟨hyQ, hylam⟩
      refine ⟨?_, hylam⟩
      rw [closedCube_def] at hyQ ⊢
      exact preimage_mono
        (closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hij 1)) hyQ
    have htend : Tendsto
        (fun k : ℕ ↦ ENNReal.ofReal lam *
          (volume {y ∈ closedCube (0 : Fin n → ℝ) ((k : ℝ) + 1) | lam < |f y|}) ^ (1 / p))
        atTop (𝓝 (ENNReal.ofReal lam * (distFun f lam) ^ (1 / p))) := by
      rw [distFun_def, huniv]
      refine ENNReal.Tendsto.const_mul ?_ (.inr ENNReal.ofReal_ne_top)
      exact (ENNReal.continuous_rpow_const.tendsto _).comp (tendsto_measure_iUnion_atTop hmono)
    refine le_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hQ : IsAxisCube (closedCube (0 : Fin n → ℝ) ((k : ℝ) + 1)) :=
      isAxisCube_closedCube 0 hk_pos
    have hsup : (volume (closedCube (0 : Fin n → ℝ) ((k : ℝ) + 1))) ^ (-(0 : ℝ) / p) *
          ENNReal.ofReal lam *
          (volume {y ∈ closedCube (0 : Fin n → ℝ) ((k : ℝ) + 1) | lam < |f y|}) ^ (1 / p) ≤
        eWeakCubeMorrey f p 0 :=
      le_iSup₂_of_le (closedCube (0 : Fin n → ℝ) ((k : ℝ) + 1)) hQ
        (le_iSup₂_of_le lam hlam le_rfl)
    simpa [neg_zero, zero_div] using hsup

/-- **Endpoint `κ = 0` membership equivalence for weak Morrey spaces**: for `0 < p`,
`MemWeakCubeMorrey f p 0 ↔ MemWeakLp f p`. -/
theorem memWeakCubeMorrey_zero_kappa_iff_memWeakLp {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ} (hp : 0 < p) :
    MemWeakCubeMorrey f p 0 ↔ MemWeakLp f p := by
  rw [memWeakCubeMorrey_iff, memWeakLp_iff, eWeakCubeMorrey_zero_kappa f hp]

/-- **Endpoint `κ = 0` real-valued norm identity for weak Morrey spaces**: for `0 < p`,
`weakCubeMorreyNorm f p 0 = weakLpNorm f p`. -/
theorem weakCubeMorreyNorm_zero_kappa {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : ℝ}
    (hp : 0 < p) :
    weakCubeMorreyNorm f p 0 = weakLpNorm f p := by
  rw [weakCubeMorreyNorm_def, weakLpNorm_def, eWeakCubeMorrey_zero_kappa f hp]

/-- **Endpoint `κ = 1` (`L^{p,1}(ℝ^n) = L^∞(ℝ^n)`) in extended norms**: for `1 ≤ p` and
`volume`-a.e. strongly measurable `f`, `eCubeMorrey f p 1 = MeasureTheory.eLpNorm f ⊤ volume`
(by the Lebesgue differentiation theorem). -/
theorem eCubeMorrey_one_kappa {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable f volume) :
    eCubeMorrey f p 1 = MeasureTheory.eLpNorm f ⊤ volume := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hf_comp : AEStronglyMeasurable (f ∘ WithLp.toLp 2) volume :=
    hf.comp_quasiMeasurePreserving (PiLp.volume_preserving_toLp (Fin n)).quasiMeasurePreserving
  have heLp : MeasureTheory.eLpNorm (f ∘ WithLp.toLp 2) ⊤ volume =
      MeasureTheory.eLpNorm f ⊤ volume :=
    eLpNorm_comp_measurePreserving hf (PiLp.volume_preserving_toLp (Fin n))
  have hfinrank : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
  rw [eCubeMorrey_eq_eMorreySeminorm f hp0 1, mul_one]
  have hmorrey := MeasureTheory.eMorreySeminorm_finrank_eq_eLpNorm_top
    (E := Fin n → ℝ) volume hp hf_comp
  rw [hfinrank] at hmorrey
  rw [hmorrey, heLp, Real.volume_pi_closedBall 0 zero_le_one, Fintype.card_fin, mul_one,
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ← mul_assoc]
  have hcancel : ENNReal.ofReal ((2 : ℝ) ^ (-(n / p))) * ((2 : ℝ≥0∞) ^ n) ^ (1 / p) = 1 := by
    have h2 : ((2 : ℝ≥0∞) ^ n) ^ (1 / p) = ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_natCast 2 n,
        ← Real.rpow_mul zero_le_two, mul_one_div]
    rw [h2, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos, neg_add_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  rw [hcancel, one_mul]

/-- **Endpoint `κ = 1` membership equivalence (`L^{p,1}(ℝ^n) = L^∞(ℝ^n)`)**: for `1 ≤ p`,
`MemCubeMorrey f p 1 ↔ MeasureTheory.MemLp f ⊤ volume`. -/
theorem memCubeMorrey_one_kappa_iff_memLp_top {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : ℝ} (hp : 1 ≤ p) :
    MemCubeMorrey f p 1 ↔ MeasureTheory.MemLp f ⊤ volume := by
  rw [memCubeMorrey_iff_aestronglyMeasurable hp]
  by_cases hf : AEStronglyMeasurable f volume
  · rw [eCubeMorrey_one_kappa hp hf, memLp_iff, and_iff_right hf]
  · simp [memLp_iff, hf, eLpNorm_of_not_aestronglyMeasurable]

/-- **Endpoint `κ = 1` real-valued norm identity**: for `1 ≤ p` and `volume`-a.e. strongly
measurable `f`, `cubeMorreyNorm f p 1 = MeasureTheory.lpNorm f ⊤ volume`. -/
theorem cubeMorreyNorm_one_kappa {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable f volume) :
    cubeMorreyNorm f p 1 = MeasureTheory.lpNorm f ⊤ volume := by
  rw [cubeMorreyNorm_def, eCubeMorrey_one_kappa hp hf, MeasureTheory.toReal_eLpNorm]

end Morrey

end Papers.arxiv_2303_01981

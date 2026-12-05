module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Aykut Has, Beyhan
   Yilmaz, "A non-Newtonian approach in differential geometry of curves: multiplicative
   rectifying curves", arXiv:2307.16782 (arXiv:2307.16782v1), https://arxiv.org/abs/2307.16782.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16782.MultiplicativeEuclideanSpace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multiplicative Space Curves, Regularity, and Arc-Length Reparametrization

This module develops the logarithmic curve bridge between multiplicative space curves in
`MulEuclideanSpace 3` ($\mathbb{E}_*^3$) and classical curves in Euclidean $3$-space
`EuclideanSpace ℝ (Fin 3)` ($\mathbb{R}^3$), together with multiplicative regularity, unit-speed
parametrization, multiplicative arc length, arc-length reparametrization, and biregularity from
`arXiv:2307.16782v1`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `toEuclideanCurve`, `ofEuclideanCurve`, `mulVecDeriv2`,
  `MulVecContDiffOn.toEuclidean_mulVecDeriv3`, `hasMulVecDerivAt_comp`, `mulVecDeriv_comp`,
  `eq_of_hasMulDerivAt_zero_on_Ioo`, `eq_of_hasMulVecDerivAt_zero_on_Ioo`: log-Euclidean curve
  bridge, higher multiplicative vector derivatives, chain rule, $C^k_*$ transfer, and
  vanishing-derivative constancy lemmas on open intervals.
* `IsMulRegularOn`, `IsMulUnitSpeedOn`, `isMulUnitSpeedOn_iff_val`,
  `isMulUnitSpeedOn_iff_euclidean`, `mulArcLength`, `val_mulArcLength`,
  `mulArcLength_hasMulDerivAt`, `mulArcLength_strictMonoOn`, `exists_mulArcLength_reparam`,
  `exists_mulArcLength_reparam_Ioo_subinterval`, `IsMulBiregularOn`: multiplicative regularity,
  unit speed and its translation/rigid-motion invariance, multiplicative arc-length function and
  reparametrization existence, and multiplicative biregularity.

## Source correspondence

* `Manuscript-Aydin,Has,Yilmaz.tex`:
  * `\label{sec3}` (regularity, unit speed, arc length, biregularity): `IsMulRegularOn`,
    `IsMulUnitSpeedOn`, `isMulUnitSpeedOn_iff_val`, `isMulUnitSpeedOn_add_const`,
    `isMulUnitSpeedOn_rigidMotion`, `mulArcLength`, `val_mulArcLength`,
    `mulArcLength_hasMulDerivAt`, `exists_mulArcLength_reparam`,
    `exists_mulArcLength_reparam_Ioo_subinterval`, `IsMulBiregularOn`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_16782

open PaperLib Filter Set WithLp
open scoped EuclideanSpace RealInnerProductSpace Topology

/-! ### 1. Log-Euclidean Curve Bridge and Higher Multiplicative Vector Derivatives -/

section LogEuclideanCurveBridge

private noncomputable def mulLogHomeomorph : MulReal ≃ₜ ℝ where
  toFun := mulLog; invFun := mulOfReal
  left_inv := mulOfReal_mulLog; right_inv := mulLog_mulOfReal
  continuous_toFun := (NonNewtonianReal.isometry_toReal NonNewtonianReal.expGenerator).continuous
  continuous_invFun := (NonNewtonianReal.isometry_ofReal NonNewtonianReal.expGenerator).continuous

/-- Conjugate a multiplicative curve $\gamma : \mathbb{R}_* \to \mathbb{E}_*^n$ to a Euclidean
curve $\mathbb{R} \to \mathbb{R}^n$ via $u \mapsto \log(\gamma(e^u))$. -/
noncomputable def toEuclideanCurve {n : ℕ} (γ : MulReal → MulEuclideanSpace n) (u : ℝ) :
    EuclideanSpace ℝ (Fin n) := toEuclidean (γ (mulOfReal u))
theorem toEuclideanCurve_def {n : ℕ} (γ : MulReal → MulEuclideanSpace n) (u : ℝ) :
    toEuclideanCurve γ u = toEuclidean (γ (mulOfReal u)) := rfl

/-- Conjugate a Euclidean curve $X : \mathbb{R} \to \mathbb{R}^n$ to a multiplicative curve
$\mathbb{R}_* \to \mathbb{E}_*^n$ via $s \mapsto \exp(X(\log s))$. -/
noncomputable def ofEuclideanCurve {n : ℕ} (X : ℝ → EuclideanSpace ℝ (Fin n)) (s : MulReal) :
    MulEuclideanSpace n := ofEuclidean (X (mulLog s))
theorem ofEuclideanCurve_def {n : ℕ} (X : ℝ → EuclideanSpace ℝ (Fin n)) (s : MulReal) :
    ofEuclideanCurve X s = ofEuclidean (X (mulLog s)) := rfl

/-- Second multiplicative vector derivative $\gamma^{**}(s) = (\gamma^*)^*(s)$. -/
noncomputable def mulVecDeriv2 {n : ℕ} (γ : MulReal → MulEuclideanSpace n) (s : MulReal) :
    MulEuclideanSpace n := mulVecDeriv (mulVecDeriv γ) s
theorem mulVecDeriv2_def {n : ℕ} (γ : MulReal → MulEuclideanSpace n) (s : MulReal) :
    mulVecDeriv2 γ s = mulVecDeriv (mulVecDeriv γ) s := rfl

@[simp] theorem toEuclideanCurve_mulLog {n : ℕ} (γ : MulReal → MulEuclideanSpace n)
    (s : MulReal) : toEuclideanCurve γ (mulLog s) = toEuclidean (γ s) := by
  rw [toEuclideanCurve_def, mulOfReal_mulLog]
@[simp] theorem ofEuclideanCurve_mulOfReal {n : ℕ} (X : ℝ → EuclideanSpace ℝ (Fin n))
    (u : ℝ) : ofEuclideanCurve X (mulOfReal u) = ofEuclidean (X u) := by
  rw [ofEuclideanCurve_def, mulLog_mulOfReal]
@[simp] theorem toEuclidean_ofEuclideanCurve {n : ℕ} (X : ℝ → EuclideanSpace ℝ (Fin n))
    (s : MulReal) : toEuclidean (ofEuclideanCurve X s) = X (mulLog s) := by
  rw [ofEuclideanCurve_def, toEuclidean_ofEuclidean]
@[simp] theorem ofEuclidean_toEuclideanCurve {n : ℕ} (γ : MulReal → MulEuclideanSpace n)
    (u : ℝ) : ofEuclidean (toEuclideanCurve γ u) = γ (mulOfReal u) := by
  rw [toEuclideanCurve_def, ofEuclidean_toEuclidean]
@[simp] theorem toEuclideanCurve_ofEuclideanCurve {n : ℕ} (X : ℝ → EuclideanSpace ℝ (Fin n)) :
    toEuclideanCurve (ofEuclideanCurve X) = X := funext fun _ ↦ by simp [toEuclideanCurve_def]
@[simp] theorem ofEuclideanCurve_toEuclideanCurve {n : ℕ} (γ : MulReal → MulEuclideanSpace n) :
    ofEuclideanCurve (toEuclideanCurve γ) = γ := funext fun _ ↦ by simp [ofEuclideanCurve_def]
@[simp] theorem toEuclideanCurve_const {n : ℕ} (c : MulEuclideanSpace n) :
    toEuclideanCurve (fun _ ↦ c) = fun _ ↦ toEuclidean c := rfl
@[simp] theorem mulLog_range : Set.range mulLog = Set.univ := by
  ext u; simp only [Set.mem_range, Set.mem_univ, iff_true]
  exact ⟨mulOfReal u, mulLog_mulOfReal u⟩
theorem mulLog_image_univ : mulLog '' (Set.univ : Set MulReal) = Set.univ := by
  rw [Set.image_univ, mulLog_range]

theorem isOpen_image_mulLog {I : Set MulReal} (hI : IsOpen I) : IsOpen (mulLog '' I) :=
  mulLogHomeomorph.isOpenMap I hI
theorem isOpen_image_mulOfReal {J : Set ℝ} (hJ : IsOpen J) : IsOpen (mulOfReal '' J) :=
  mulLogHomeomorph.symm.isOpenMap J hJ
theorem mem_mulLog_image_iff {I : Set MulReal} {u : ℝ} : u ∈ mulLog '' I ↔ mulOfReal u ∈ I :=
  ⟨by rintro ⟨s, hs, rfl⟩; rwa [mulOfReal_mulLog], fun h ↦ ⟨mulOfReal u, h, mulLog_mulOfReal u⟩⟩
theorem mem_Ioo_of_mulLog {p q : MulReal} {u : ℝ}
    (hu : u ∈ Set.Ioo (mulLog p) (mulLog q)) : mulOfReal u ∈ Set.Ioo p q :=
  ⟨by rw [← mulLog_lt_iff, mulLog_mulOfReal]; exact hu.1,
   by rw [← mulLog_lt_iff, mulLog_mulOfReal]; exact hu.2⟩
theorem mulLog_mem_Ioo {p q s : MulReal} (hs : s ∈ Set.Ioo p q) :
    mulLog s ∈ Set.Ioo (mulLog p) (mulLog q) :=
  ⟨mulLog_lt_iff.mpr hs.1, mulLog_lt_iff.mpr hs.2⟩
private theorem uIcc_subset_Ioo_sc {a b x y : ℝ} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    Set.uIcc x y ⊆ Set.Ioo a b := fun _ hz ↦
  ⟨lt_of_lt_of_le (lt_min hx.1 hy.1) hz.1, lt_of_le_of_lt hz.2 (max_lt hx.2 hy.2)⟩

theorem mulVecContDiffOn_iff_contDiffOn {n : ℕ} (k : WithTop ℕ∞)
    (γ : MulReal → MulEuclideanSpace n) (I : Set MulReal) :
    MulVecContDiffOn k γ I ↔ ContDiffOn ℝ k (toEuclideanCurve γ) (mulLog '' I) := by
  rw [mulVecContDiffOn_def]; rfl
theorem mulVecContDiffOn_Ioo_iff {n : ℕ} (k : WithTop ℕ∞)
    (γ : MulReal → MulEuclideanSpace n) (p q : MulReal) :
    MulVecContDiffOn k γ (Set.Ioo p q) ↔
      ContDiffOn ℝ k (toEuclideanCurve γ) (Set.Ioo (mulLog p) (mulLog q)) := by
  rw [mulVecContDiffOn_iff_contDiffOn, mulLog_image_Ioo]
theorem mulVecContDiffOn_ofEuclideanCurve_iff {n : ℕ} (k : WithTop ℕ∞)
    (X : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set MulReal) :
    MulVecContDiffOn k (ofEuclideanCurve X) I ↔ ContDiffOn ℝ k X (mulLog '' I) := by
  rw [mulVecContDiffOn_iff_contDiffOn, toEuclideanCurve_ofEuclideanCurve]
theorem MulVecContDiffOn.of_le {n : ℕ} {j k : WithTop ℕ∞}
    {γ : MulReal → MulEuclideanSpace n} {I : Set MulReal}
    (hγ : MulVecContDiffOn k γ I) (hjk : j ≤ k) : MulVecContDiffOn j γ I :=
  (mulVecContDiffOn_iff_contDiffOn k γ I).mp hγ |>.of_le hjk
theorem MulVecContDiffOn.mono {n : ℕ} {k : WithTop ℕ∞}
    {γ : MulReal → MulEuclideanSpace n} {I₁ I₂ : Set MulReal}
    (hγ : MulVecContDiffOn k γ I₂) (hsub : I₁ ⊆ I₂) : MulVecContDiffOn k γ I₁ :=
  ((mulVecContDiffOn_iff_contDiffOn k γ I₂).mp hγ).mono (Set.image_mono hsub)
theorem MulContDiffOn.of_le {j k : WithTop ℕ∞} {f : MulReal → MulReal} {I : Set MulReal}
    (hf : MulContDiffOn k f I) (hjk : j ≤ k) : MulContDiffOn j f I :=
  ((mulContDiffOn_def k f I).mp hf).of_le hjk
theorem MulContDiffOn.mono {k : WithTop ℕ∞} {f : MulReal → MulReal} {I₁ I₂ : Set MulReal}
    (hf : MulContDiffOn k f I₂) (hsub : I₁ ⊆ I₂) : MulContDiffOn k f I₁ :=
  ((mulContDiffOn_def k f I₂).mp hf).mono (Set.image_mono hsub)

theorem MulVecContDiffOn.contDiffAt {n : ℕ} {k : WithTop ℕ∞}
    {γ : MulReal → MulEuclideanSpace n} {I : Set MulReal}
    (hγ : MulVecContDiffOn k γ I) (hI : IsOpen I) {s : MulReal} (hs : s ∈ I) :
    ContDiffAt ℝ k (toEuclideanCurve γ) (mulLog s) :=
  ((mulVecContDiffOn_iff_contDiffOn k γ I).mp hγ).contDiffAt
    ((isOpen_image_mulLog hI).mem_nhds (Set.mem_image_of_mem mulLog hs))
theorem MulContDiffOn.contDiffAt {k : WithTop ℕ∞} {f : MulReal → MulReal} {I : Set MulReal}
    (hf : MulContDiffOn k f I) (hI : IsOpen I) {s : MulReal} (hs : s ∈ I) :
    ContDiffAt ℝ k (fun u ↦ mulLog (f (mulOfReal u))) (mulLog s) :=
  ((mulContDiffOn_def k f I).mp hf).contDiffAt
    ((isOpen_image_mulLog hI).mem_nhds (Set.mem_image_of_mem mulLog hs))
theorem MulVecContDiffOn.mulVecDifferentiableAt {n : ℕ} {k : WithTop ℕ∞}
    {γ : MulReal → MulEuclideanSpace n} {I : Set MulReal}
    (hγ : MulVecContDiffOn k γ I) (hI : IsOpen I) (hk : 1 ≤ k) {s : MulReal} (hs : s ∈ I) :
    MulVecDifferentiableAt γ s :=
  (hγ.contDiffAt hI hs).differentiableAt (fun h0 ↦ by simp [h0] at hk)
theorem MulContDiffOn.mulDifferentiableAt {k : WithTop ℕ∞} {f : MulReal → MulReal}
    {I : Set MulReal} (hf : MulContDiffOn k f I) (hI : IsOpen I) (hk : 1 ≤ k)
    {s : MulReal} (hs : s ∈ I) : MulDifferentiableAt f s :=
  (hf.contDiffAt hI hs).differentiableAt (fun h0 ↦ by simp [h0] at hk)
theorem MulContDiffOn.hasMulDerivAt_open {k : WithTop ℕ∞} {f : MulReal → MulReal}
    {I : Set MulReal} (hf : MulContDiffOn k f I) (hI : IsOpen I) (hk : 1 ≤ k)
    {s : MulReal} (hs : s ∈ I) : HasMulDerivAt f (mulDeriv f s) s :=
  (hf.mulDifferentiableAt hI hk hs).hasMulDerivAt

theorem toEuclidean_mulVecDeriv_of_differentiableAt {n : ℕ} {γ : MulReal → MulEuclideanSpace n}
    {s : MulReal} (hγ : MulVecDifferentiableAt γ s) :
    toEuclidean (mulVecDeriv γ s) = deriv (toEuclideanCurve γ) (mulLog s) :=
  hγ.toEuclidean_mulVecDeriv
theorem MulVecContDiffOn.toEuclidean_mulVecDeriv {n : ℕ} {k : WithTop ℕ∞}
    {γ : MulReal → MulEuclideanSpace n} {I : Set MulReal}
    (hγ : MulVecContDiffOn k γ I) (hI : IsOpen I) (hk : 1 ≤ k) {s : MulReal} (hs : s ∈ I) :
    toEuclidean (mulVecDeriv γ s) = deriv (toEuclideanCurve γ) (mulLog s) :=
  (hγ.mulVecDifferentiableAt hI hk hs).toEuclidean_mulVecDeriv

theorem mulVecContDiffOn_mulVecDeriv {n : ℕ} {m k : WithTop ℕ∞}
    {γ : MulReal → MulEuclideanSpace n} {I : Set MulReal}
    (hγ : MulVecContDiffOn k γ I) (hI : IsOpen I) (hmk : m + 1 ≤ k) :
    MulVecContDiffOn m (mulVecDeriv γ) I := by
  have hk1 : 1 ≤ k := le_trans (by simp) hmk
  have hd : ContDiffOn ℝ m (deriv (toEuclideanCurve γ)) (mulLog '' I) :=
    ((mulVecContDiffOn_iff_contDiffOn k γ I).mp hγ).deriv_of_isOpen (isOpen_image_mulLog hI) hmk
  rw [mulVecContDiffOn_iff_contDiffOn]
  exact hd.congr fun u hu ↦ by
    rw [toEuclideanCurve_def, hγ.toEuclidean_mulVecDeriv hI hk1 (mem_mulLog_image_iff.mp hu),
      mulLog_mulOfReal]

theorem MulVecContDiffOn.toEuclidean_mulVecDeriv2 {n : ℕ} {k : WithTop ℕ∞}
    {γ : MulReal → MulEuclideanSpace n} {I : Set MulReal}
    (hγ : MulVecContDiffOn k γ I) (hI : IsOpen I) (hk : 2 ≤ k) {s : MulReal} (hs : s ∈ I) :
    toEuclidean (mulVecDeriv2 γ s) = deriv (deriv (toEuclideanCurve γ)) (mulLog s) := by
  have hk11 : (1 : WithTop ℕ∞) + 1 ≤ k := by
    simpa [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num] using hk
  have hd1 := mulVecContDiffOn_mulVecDeriv (m := 1) hγ hI hk11
  have hev : toEuclideanCurve (mulVecDeriv γ) =ᶠ[nhds (mulLog s)] deriv (toEuclideanCurve γ) := by
    filter_upwards [(isOpen_image_mulLog hI).mem_nhds (Set.mem_image_of_mem mulLog hs)] with u hu
    rw [toEuclideanCurve_def, hγ.toEuclidean_mulVecDeriv hI (le_trans (by norm_num) hk)
      (mem_mulLog_image_iff.mp hu), mulLog_mulOfReal]
  rw [mulVecDeriv2_def, hd1.toEuclidean_mulVecDeriv hI le_rfl hs, hev.deriv_eq]

theorem MulVecContDiffOn.toEuclidean_mulVecDeriv3 {n : ℕ} {k : WithTop ℕ∞}
    {γ : MulReal → MulEuclideanSpace n} {I : Set MulReal}
    (hγ : MulVecContDiffOn k γ I) (hI : IsOpen I) (hk : 3 ≤ k) {s : MulReal} (hs : s ∈ I) :
    toEuclidean (mulVecDeriv (mulVecDeriv2 γ) s) =
      deriv (deriv (deriv (toEuclideanCurve γ))) (mulLog s) := by
  have hk21 : (2 : WithTop ℕ∞) + 1 ≤ k := by
    simpa [show (2 : WithTop ℕ∞) + 1 = 3 by norm_num] using hk
  have hd2 := mulVecContDiffOn_mulVecDeriv (m := 1)
    (mulVecContDiffOn_mulVecDeriv (m := 2) hγ hI hk21) hI
    (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)
  have hev : toEuclideanCurve (mulVecDeriv2 γ) =ᶠ[nhds (mulLog s)]
      deriv (deriv (toEuclideanCurve γ)) := by
    filter_upwards [(isOpen_image_mulLog hI).mem_nhds (Set.mem_image_of_mem mulLog hs)] with u hu
    rw [toEuclideanCurve_def, hγ.toEuclidean_mulVecDeriv2 hI (le_trans (by norm_num) hk)
      (mem_mulLog_image_iff.mp hu), mulLog_mulOfReal]
  have hfun : mulVecDeriv2 γ = mulVecDeriv (mulVecDeriv γ) := funext fun _ ↦ rfl
  rw [hfun, hd2.toEuclidean_mulVecDeriv hI le_rfl hs, ← hfun, hev.deriv_eq]

theorem MulVecContDiffOn.comp {n : ℕ} {k : WithTop ℕ∞}
    {γ : MulReal → MulEuclideanSpace n} {σ : MulReal → MulReal} {I J : Set MulReal}
    (hγ : MulVecContDiffOn k γ I) (hσ : MulContDiffOn k σ J) (hmaps : Set.MapsTo σ J I) :
    MulVecContDiffOn k (γ ∘ σ) J := by
  rw [mulVecContDiffOn_iff_contDiffOn] at hγ ⊢; rw [mulContDiffOn_def] at hσ
  rw [show toEuclideanCurve (γ ∘ σ) = (toEuclideanCurve γ) ∘ (fun u ↦ mulLog (σ (mulOfReal u)))
    from funext fun _ ↦ by simp [toEuclideanCurve_def]]
  exact hγ.comp hσ fun u hu ↦ by
    rw [mem_mulLog_image_iff, mulOfReal_mulLog]; exact hmaps (mem_mulLog_image_iff.mp hu)

/-- Chain rule for multiplicative vector-valued curves (`HasMulVecDerivAt` form):
$(\gamma \circ \sigma)^*(s) = \sigma^*(s) \cdot_* \gamma^*(\sigma(s))$. -/
theorem hasMulVecDerivAt_comp {n : ℕ} {γ : MulReal → MulEuclideanSpace n}
    {σ : MulReal → MulReal} {γ' : MulEuclideanSpace n} {σ' s : MulReal}
    (hγ : HasMulVecDerivAt γ γ' (σ s)) (hσ : HasMulDerivAt σ σ' s) :
    HasMulVecDerivAt (γ ∘ σ) (σ' • γ') s := by
  rw [hasMulVecDerivAt_iff_hasDerivAt] at hγ ⊢; rw [hasMulDerivAt_iff_hasDerivAt_log] at hσ
  have hγ' : HasDerivAt (fun u ↦ toEuclidean (γ (mulOfReal u))) (toEuclidean γ')
      (mulLog (σ (mulOfReal (mulLog s)))) := by simpa [mulOfReal_mulLog] using hγ
  simpa [Function.comp_def, mulOfReal_mulLog, toEuclidean_smul] using hγ'.scomp (mulLog s) hσ

/-- Chain rule for multiplicative vector-valued curves (`mulVecDeriv` form). -/
theorem mulVecDeriv_comp {n : ℕ} {γ : MulReal → MulEuclideanSpace n}
    {σ : MulReal → MulReal} {s : MulReal}
    (hγ : MulVecDifferentiableAt γ (σ s)) (hσ : MulDifferentiableAt σ s) :
    mulVecDeriv (γ ∘ σ) s = mulDeriv σ s • mulVecDeriv γ (σ s) :=
  (hasMulVecDerivAt_comp hγ.hasMulVecDerivAt hσ.hasMulDerivAt).mulVecDeriv

/-- A scalar function on `(p, q)` with zero multiplicative derivative everywhere is constant. -/
theorem eq_of_hasMulDerivAt_zero_on_Ioo {f : MulReal → MulReal} {p q s₁ s₂ : MulReal}
    (hf : ∀ s ∈ Set.Ioo p q, HasMulDerivAt f 0 s)
    (hs₁ : s₁ ∈ Set.Ioo p q) (hs₂ : s₂ ∈ Set.Ioo p q) : f s₁ = f s₂ := by
  let g : ℝ → ℝ := fun u ↦ mulLog (f (mulOfReal u))
  have hg : ∀ u ∈ Set.Ioo (mulLog p) (mulLog q), HasDerivAt g 0 u := fun u hu ↦ by
    simpa [g, mulLog_mulOfReal, mulLog_zero] using
      hasMulDerivAt_iff_hasDerivAt_log.mp (hf _ (mem_Ioo_of_mulLog hu))
  have hconst := (convex_Ioo (mulLog p) (mulLog q)).is_const_of_fderivWithin_eq_zero
    (fun u hu ↦ (hg u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by rw [fderivWithin_of_isOpen isOpen_Ioo hu]; ext; simp [(hg u hu).deriv])
    (mulLog_mem_Ioo hs₁) (mulLog_mem_Ioo hs₂)
  dsimp only [g] at hconst; rwa [mulOfReal_mulLog, mulOfReal_mulLog, mulLog_inj] at hconst

/-- A vector-valued curve on `(p, q)` with zero multiplicative derivative everywhere is
constant. -/
theorem eq_of_hasMulVecDerivAt_zero_on_Ioo {n : ℕ} {γ : MulReal → MulEuclideanSpace n}
    {p q s₁ s₂ : MulReal} (hγ : ∀ s ∈ Set.Ioo p q, HasMulVecDerivAt γ 0 s)
    (hs₁ : s₁ ∈ Set.Ioo p q) (hs₂ : s₂ ∈ Set.Ioo p q) : γ s₁ = γ s₂ :=
  MulEuclideanSpace.ext (funext fun i ↦
    eq_of_hasMulDerivAt_zero_on_Ioo (fun s hs ↦ by simpa using hγ s hs i) hs₁ hs₂)

end LogEuclideanCurveBridge

/-! ### 2. Regularity, Multiplicative Arc Length, Reparametrization, and Biregularity -/

section RegularityAndArcLength

/-- A curve $\gamma : \mathbb{R}_* \to \mathbb{E}_*^3$ is **multiplicatively regular** on $I$ if
$\gamma^*(s) \neq \mathbf{0}_*$ for every $s \in I$. -/
def IsMulRegularOn (γ : MulReal → MulEuclideanSpace 3) (I : Set MulReal) : Prop :=
  ∀ s ∈ I, mulVecDeriv γ s ≠ 0
theorem isMulRegularOn_def (γ : MulReal → MulEuclideanSpace 3) (I : Set MulReal) :
    IsMulRegularOn γ I ↔ ∀ s ∈ I, mulVecDeriv γ s ≠ 0 := Iff.rfl
theorem IsMulRegularOn.mono {γ : MulReal → MulEuclideanSpace 3} {I₁ I₂ : Set MulReal}
    (h : IsMulRegularOn γ I₂) (hsub : I₁ ⊆ I₂) : IsMulRegularOn γ I₁ := fun s hs ↦ h s (hsub hs)

/-- A curve $\gamma : \mathbb{R}_* \to \mathbb{E}_*^3$ has **multiplicative unit speed** on $I$ if
$\|\gamma^*(s)\|_* = 1_*$ for every $s \in I$. -/
def IsMulUnitSpeedOn (γ : MulReal → MulEuclideanSpace 3) (I : Set MulReal) : Prop :=
  ∀ s ∈ I, mulNorm (mulVecDeriv γ s) = 1
theorem isMulUnitSpeedOn_def (γ : MulReal → MulEuclideanSpace 3) (I : Set MulReal) :
    IsMulUnitSpeedOn γ I ↔ ∀ s ∈ I, mulNorm (mulVecDeriv γ s) = 1 := Iff.rfl
theorem IsMulUnitSpeedOn.mono {γ : MulReal → MulEuclideanSpace 3} {I₁ I₂ : Set MulReal}
    (h : IsMulUnitSpeedOn γ I₂) (hsub : I₁ ⊆ I₂) : IsMulUnitSpeedOn γ I₁ :=
  fun s hs ↦ h s (hsub hs)
theorem IsMulUnitSpeedOn.isMulRegularOn {γ : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (h : IsMulUnitSpeedOn γ I) : IsMulRegularOn γ I := fun s hs h0 ↦ by
  have h1 := h s hs; rw [h0, mulNorm_zero] at h1; exact zero_ne_one h1

theorem mulNorm_mulVecDeriv_eq_one_iff_val (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    mulNorm (mulVecDeriv γ s) = 1 ↔
      Real.exp ((Real.log ((mulVecDeriv γ s).coord 0).val) ^ 2 +
        (Real.log ((mulVecDeriv γ s).coord 1).val) ^ 2 +
        (Real.log ((mulVecDeriv γ s).coord 2).val) ^ 2) = Real.exp 1 := by
  have hsq : mulNorm (mulVecDeriv γ s) = 1 ↔ mulNorm (mulVecDeriv γ s) ^ 2 = 1 :=
    ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by
      rw [← abs_of_nonneg (mulNorm_nonneg _), ← mulSqrt_sq (mulNorm _), h, mulSqrt_one]⟩
  have hval : mulInner (mulVecDeriv γ s) (mulVecDeriv γ s) = 1 ↔
      (mulInner (mulVecDeriv γ s) (mulVecDeriv γ s)).val = (1 : MulReal).val :=
    ⟨fun h ↦ by rw [h], fun h ↦ by ext; exact h⟩
  rw [hsq, mulNorm_sq, hval, val_mulInner_eq_exp, Fin.sum_univ_three, val_one]; simp [← sq]

/-- Classical exponential characterization of multiplicative arc-length parametrization. -/
theorem isMulUnitSpeedOn_iff_val (γ : MulReal → MulEuclideanSpace 3) (I : Set MulReal) :
    IsMulUnitSpeedOn γ I ↔
      ∀ s ∈ I, Real.exp ((Real.log ((mulVecDeriv γ s).coord 0).val) ^ 2 +
        (Real.log ((mulVecDeriv γ s).coord 1).val) ^ 2 +
        (Real.log ((mulVecDeriv γ s).coord 2).val) ^ 2) = Real.exp 1 :=
  forall₂_congr fun s _ ↦ mulNorm_mulVecDeriv_eq_one_iff_val γ s

theorem isMulUnitSpeedOn_iff_euclidean {γ : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (hdiff : ∀ s ∈ I, MulVecDifferentiableAt γ s) :
    IsMulUnitSpeedOn γ I ↔ ∀ s ∈ I, ‖deriv (toEuclideanCurve γ) (mulLog s)‖ = 1 :=
  forall₂_congr fun s hs ↦ by
    rw [← mulLog_inj, mulLog_mulNorm, mulLog_one,
      toEuclidean_mulVecDeriv_of_differentiableAt (hdiff s hs)]

theorem mulVecDeriv_add_const {n : ℕ} (γ : MulReal → MulEuclideanSpace n)
    (b : MulEuclideanSpace n) (s : MulReal) :
    mulVecDeriv (fun t ↦ γ t + b) s = mulVecDeriv γ s := by
  ext i; rw [mulVecDeriv_coord, mulVecDeriv_coord, mulDeriv_def, mulDeriv_def]
  congr 1; simp [add_coord, mulLog_add, deriv_add_const]

theorem isMulUnitSpeedOn_add_const {γ : MulReal → MulEuclideanSpace 3}
    {I : Set MulReal} (h : IsMulUnitSpeedOn γ I) (b : MulEuclideanSpace 3) :
    IsMulUnitSpeedOn (fun t ↦ γ t + b) I := fun s hs ↦ by rw [mulVecDeriv_add_const, h s hs]

private theorem deriv_shift_right {g : ℝ → ℝ} (c u : ℝ) :
    deriv (fun t ↦ g (t + c)) u = deriv g (u + c) := by
  by_cases hg : DifferentiableAt ℝ g (u + c)
  · simpa [Function.comp_def] using ((hg.hasDerivAt).comp u ((hasDerivAt_id u).add_const c)).deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun t ↦ g (t + c)) u := fun h ↦ hg <| by
      have h' : DifferentiableAt ℝ (fun t ↦ g (t + c)) ((u + c) - c) := by
        simpa [sub_add_cancel] using h
      have hc := h'.comp (u + c) (differentiableAt_id.sub_const c)
      simpa [Function.comp_def, sub_add_cancel] using hc
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hnd]

theorem mulVecDeriv_comp_add_right {n : ℕ} (γ : MulReal → MulEuclideanSpace n)
    (c s : MulReal) : mulVecDeriv (fun t ↦ γ (t + c)) s = mulVecDeriv γ (s + c) := by
  ext i; rw [mulVecDeriv_coord, mulVecDeriv_coord, mulDeriv_def, mulDeriv_def, mulLog_add]
  have hfun : (fun u ↦ mulLog ((γ (mulOfReal u + c)).coord i)) =
      fun u ↦ mulLog ((γ (mulOfReal (u + mulLog c))).coord i) := by
    ext u; rw [mulOfReal_add, mulOfReal_mulLog]
  rw [hfun]
  have hderiv := deriv_shift_right (g := fun x ↦ mulLog ((γ (mulOfReal x)).coord i))
    (mulLog c) (mulLog s)
  exact congrArg (fun r ↦ (mulOfReal r).val) hderiv

theorem isMulUnitSpeedOn_comp_add_right {γ : MulReal → MulEuclideanSpace 3}
    {I : Set MulReal} (h : IsMulUnitSpeedOn γ I) (c : MulReal) :
    IsMulUnitSpeedOn (fun t ↦ γ (t + c)) {s | s + c ∈ I} := fun s hs ↦ by
  rw [mulVecDeriv_comp_add_right, h (s + c) hs]

theorem rigidMotion_toEuclideanCurve {n : ℕ}
    {F : MulEuclideanSpace n → MulEuclideanSpace n} (hF : IsProperMulRigidMotion F) :
    ∃ (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (b : MulEuclideanSpace n),
      LinearMap.det (L.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)) = 1 ∧
      (∀ v, F v - F 0 = ofEuclidean (L (toEuclidean v))) ∧
      ∀ γ, toEuclideanCurve (F ∘ γ) = fun u ↦ L (toEuclideanCurve γ u) + toEuclidean b := by
  obtain ⟨L, b, hdet, hFeq⟩ := (isProperMulRigidMotion_iff_euclidean F).mp hF
  refine ⟨L, b, hdet, fun v ↦ ?_, fun γ ↦ funext fun u ↦ by simp [toEuclideanCurve_def, hFeq]⟩
  rw [hFeq v, hFeq 0, toEuclidean_zero, map_zero, ofEuclidean_zero, zero_add,
    add_sub_cancel_right]

theorem mulVecDeriv_rigidMotion {n : ℕ} {F : MulEuclideanSpace n → MulEuclideanSpace n}
    (hF : IsProperMulRigidMotion F) {γ : MulReal → MulEuclideanSpace n} {s : MulReal}
    (hγ : MulVecDifferentiableAt γ s) :
    mulVecDeriv (F ∘ γ) s = F (mulVecDeriv γ s) - F 0 := by
  obtain ⟨L, b, _, hsub, hfun⟩ := rigidMotion_toEuclideanCurve hF
  rw [hsub]
  have hd : HasDerivAt (toEuclideanCurve γ) (toEuclidean (mulVecDeriv γ s)) (mulLog s) :=
    hasMulVecDerivAt_iff_hasDerivAt.mp hγ.hasMulVecDerivAt
  have hdF : HasDerivAt (toEuclideanCurve (F ∘ γ))
      (L (toEuclidean (mulVecDeriv γ s))) (mulLog s) := by
    rw [hfun]
    exact (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (mulLog s) hd).add_const _
  have hdF' : HasDerivAt (fun u ↦ toEuclidean ((F ∘ γ) (mulOfReal u)))
      (toEuclidean (ofEuclidean (L (toEuclidean (mulVecDeriv γ s))))) (mulLog s) := by
    rw [toEuclidean_ofEuclidean]
    exact hdF
  exact (hasMulVecDerivAt_iff_hasDerivAt.mpr hdF').mulVecDeriv

theorem isMulUnitSpeedOn_rigidMotion {F : MulEuclideanSpace 3 → MulEuclideanSpace 3}
    (hF : IsProperMulRigidMotion F) {γ : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (hdiff : ∀ s ∈ I, MulVecDifferentiableAt γ s) (h : IsMulUnitSpeedOn γ I) :
    IsMulUnitSpeedOn (F ∘ γ) I := fun s hs ↦ by
  rw [mulVecDeriv_rigidMotion hF (hdiff s hs)]
  have hd := hF.dist_eq (mulVecDeriv γ s) 0; rw [sub_zero] at hd; rw [hd, h s hs]

/-- Multiplicative arc-length function from base point $s_0$ to $s$:
$\int_{* s_0}^s \|\gamma^*(u)\|_* \cdot_* d_*u$. -/
noncomputable def mulArcLength (γ : MulReal → MulEuclideanSpace 3) (s₀ s : MulReal) : MulReal :=
  mulIntegral (fun u ↦ mulNorm (mulVecDeriv γ u)) s₀ s
theorem mulArcLength_def (γ : MulReal → MulEuclideanSpace 3) (s₀ s : MulReal) :
    mulArcLength γ s₀ s = mulIntegral (fun u ↦ mulNorm (mulVecDeriv γ u)) s₀ s := rfl

@[simp] theorem mulArcLength_self (γ : MulReal → MulEuclideanSpace 3) (s₀ : MulReal) :
    mulArcLength γ s₀ s₀ = 0 := by
  rw [← mulLog_inj, mulArcLength_def, mulLog_mulIntegral, intervalIntegral.integral_same,
    mulLog_zero]

theorem val_mulArcLength (γ : MulReal → MulEuclideanSpace 3) (s₀ s : MulReal) :
    (mulArcLength γ s₀ s).val =
      Real.exp (∫ u in mulLog s₀..mulLog s, ‖toEuclidean (mulVecDeriv γ (mulOfReal u))‖) := by
  rw [← exp_mulLog, mulArcLength_def, mulLog_mulIntegral]
  congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ mulLog_mulNorm _

theorem mulArcLength_hasMulDerivAt {γ : MulReal → MulEuclideanSpace 3}
    {p q s₀ s : MulReal} (hγ : MulVecContDiffOn 1 γ (Set.Ioo p q))
    (hs₀ : s₀ ∈ Set.Ioo p q) (hs : s ∈ Set.Ioo p q) :
    HasMulDerivAt (mulArcLength γ s₀) (mulNorm (mulVecDeriv γ s)) s := by
  have hX := (mulVecContDiffOn_Ioo_iff 1 γ p q).mp hγ
  have hcont : ContinuousOn (fun t ↦ ‖deriv (toEuclideanCurve γ) t‖)
      (Set.Ioo (mulLog p) (mulLog q)) := (hX.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).norm
  have hu₀ := mulLog_mem_Ioo hs₀; have hu := mulLog_mem_Ioo hs
  have hφ := intervalIntegral.integral_hasDerivAt_right
    (hcont.mono (uIcc_subset_Ioo_sc hu₀ hu)).intervalIntegrable
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo (mulLog s) hu)
    (hcont.continuousAt (isOpen_Ioo.mem_nhds hu))
  have hev : (fun t ↦ mulLog (mulArcLength γ s₀ (mulOfReal t))) =ᶠ[nhds (mulLog s)]
      (fun t ↦ ∫ r in mulLog s₀..t, ‖deriv (toEuclideanCurve γ) r‖) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
    rw [mulArcLength_def, mulLog_mulIntegral, mulLog_mulOfReal]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [mulLog_mulNorm, hγ.toEuclidean_mulVecDeriv isOpen_Ioo le_rfl
      (mem_Ioo_of_mulLog (uIcc_subset_Ioo_sc hu₀ ht hr)), mulLog_mulOfReal]
  rw [hasMulDerivAt_iff_hasDerivAt_log, mulLog_mulNorm,
    hγ.toEuclidean_mulVecDeriv isOpen_Ioo le_rfl hs]
  exact hφ.congr_of_eventuallyEq hev

theorem mulArcLength_strictMonoOn {γ : MulReal → MulEuclideanSpace 3} {p q s₀ : MulReal}
    (hγ : MulVecContDiffOn 1 γ (Set.Ioo p q)) (hreg : IsMulRegularOn γ (Set.Ioo p q))
    (hs₀ : s₀ ∈ Set.Ioo p q) : StrictMonoOn (mulArcLength γ s₀) (Set.Ioo p q) := by
  let φ : ℝ → ℝ := fun u ↦ mulLog (mulArcLength γ s₀ (mulOfReal u))
  have hφ_mono : StrictMonoOn φ (Set.Ioo (mulLog p) (mulLog q)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
    · intro u hu
      have hd := hasMulDerivAt_iff_hasDerivAt_log.mp
        (mulArcLength_hasMulDerivAt hγ hs₀ (mem_Ioo_of_mulLog hu))
      simpa [φ, mulLog_mulOfReal] using hd.continuousAt.continuousWithinAt
    · rw [interior_Ioo]; intro u hu
      have hs := mem_Ioo_of_mulLog hu
      have hd := hasMulDerivAt_iff_hasDerivAt_log.mp (mulArcLength_hasMulDerivAt hγ hs₀ hs)
      rw [mulLog_mulOfReal] at hd
      rw [hd.deriv, mulLog_mulNorm,
        (hγ.mulVecDifferentiableAt isOpen_Ioo le_rfl hs).toEuclidean_mulVecDeriv]
      exact norm_pos_iff.mpr fun h0 ↦ hreg _ hs (by
        rw [← toEuclidean_inj,
          (hγ.mulVecDifferentiableAt isOpen_Ioo le_rfl hs).toEuclidean_mulVecDeriv,
          toEuclidean_zero]
        exact h0)
  intro s₁ hs₁ s₂ hs₂ h12
  simpa [φ, mulOfReal_mulLog, ← mulLog_lt_iff] using
    hφ_mono (mulLog_mem_Ioo hs₁) (mulLog_mem_Ioo hs₂) (mulLog_lt_iff.mpr h12)

private theorem contDiffAt_split_succ {k : WithTop ℕ∞} (hk1 : 1 ≤ k) (hk_ne : k ≠ ⊤) :
    ∃ m : WithTop ℕ∞, m ≠ ⊤ ∧ m + 1 = k := by
  obtain ⟨k₀, rfl⟩ := WithTop.ne_top_iff_exists.mp hk_ne
  rcases eq_or_ne k₀ ⊤ with rfl | hk₀_ne
  · refine ⟨((⊤ : ℕ∞) : WithTop ℕ∞), WithTop.coe_ne_top, ?_⟩
    rw [← WithTop.coe_one, ← WithTop.coe_add, show (⊤ : ℕ∞) + 1 = (⊤ : ℕ∞) by simp]
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hk₀_ne
    have hn : 1 ≤ n := by
      have h' : ((1 : ℕ) : WithTop ℕ∞) ≤ ((n : ℕ) : WithTop ℕ∞) := hk1
      exact Nat.cast_le.mp (WithTop.coe_le_coe.mp h')
    refine ⟨((n - 1 : ℕ) : WithTop ℕ∞), WithTop.coe_ne_top, ?_⟩
    exact congrArg (fun m : ℕ ↦ ((m : ℕ∞) : WithTop ℕ∞)) (Nat.sub_add_cancel hn)

private theorem exists_real_arcLength_reparam {k : WithTop ℕ∞} (hk1 : 1 ≤ k) (hk_ne : k ≠ ⊤)
    {X : ℝ → EuclideanSpace ℝ (Fin 3)} {a b u₀ : ℝ}
    (hX : ContDiffOn ℝ k X (Set.Ioo a b)) (hreg : ∀ u ∈ Set.Ioo a b, deriv X u ≠ 0)
    (hu₀ : u₀ ∈ Set.Ioo a b) :
    let φ : ℝ → ℝ := fun u ↦ ∫ t in u₀..u, ‖deriv X t‖
    let J : Set ℝ := φ '' Set.Ioo a b
    IsOpen J ∧ Set.OrdConnected J ∧ (0 : ℝ) ∈ J ∧ StrictMonoOn φ (Set.Ioo a b) ∧
      ∃ ψ : ℝ → ℝ, StrictMonoOn ψ J ∧ Set.InjOn ψ J ∧ ψ '' J = Set.Ioo a b ∧
        (∀ y ∈ J, φ (ψ y) = y) ∧ (∀ u ∈ Set.Ioo a b, ψ (φ u) = u) ∧
        ContDiffOn ℝ k ψ J ∧ (∀ y ∈ J, 0 < deriv ψ y) ∧ (∀ y ∈ J, ‖deriv (X ∘ ψ) y‖ = 1) := by
  intro φ J
  obtain ⟨m, hm_ne, hmk⟩ := contDiffAt_split_succ hk1 hk_ne
  have hnorm_cd : ContDiffOn ℝ m (fun t ↦ ‖deriv X t‖) (Set.Ioo a b) :=
    (hX.deriv_of_isOpen isOpen_Ioo (le_of_eq hmk)).norm ℝ hreg
  have hnorm_cont := hnorm_cd.continuousOn
  have hφ_hasDeriv : ∀ u ∈ Set.Ioo a b, HasDerivAt φ ‖deriv X u‖ u := fun u hu ↦
    intervalIntegral.integral_hasDerivAt_right
      (hnorm_cont.mono (uIcc_subset_Ioo_sc hu₀ hu)).intervalIntegrable
      (hnorm_cont.stronglyMeasurableAtFilter isOpen_Ioo u hu)
      (hnorm_cont.continuousAt (isOpen_Ioo.mem_nhds hu))
  have hφ_cd : ContDiffOn ℝ k φ (Set.Ioo a b) := by
    rw [← hmk, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun u hu ↦ (hφ_hasDeriv u hu).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h hm_ne, hnorm_cd.congr fun u hu ↦ (hφ_hasDeriv u hu).deriv⟩
  have hφ_cont := hφ_cd.continuousOn
  have hφ_mono : StrictMonoOn φ (Set.Ioo a b) :=
    strictMonoOn_of_deriv_pos (convex_Ioo a b) hφ_cont
    (by
      rw [interior_Ioo]; intro u hu
      rw [(hφ_hasDeriv u hu).deriv]; exact norm_pos_iff.mpr (hreg u hu))
  have hJ_open : IsOpen J := by
    rw [isOpen_iff_mem_nhds]; rintro y ⟨u, hu, rfl⟩
    let u₁ := (a + u) / 2; let u₂ := (u + b) / 2
    have hu₁ : u₁ ∈ Set.Ioo a b :=
      ⟨by dsimp [u₁]; linarith [hu.1, hu.2], by dsimp [u₁]; linarith [hu.1, hu.2]⟩
    have hu₂ : u₂ ∈ Set.Ioo a b :=
      ⟨by dsimp [u₂]; linarith [hu.1, hu.2], by dsimp [u₂]; linarith [hu.1, hu.2]⟩
    refine mem_nhds_iff.mpr ⟨Set.Ioo (φ u₁) (φ u₂), fun z hz ↦ ?_, isOpen_Ioo,
      ⟨hφ_mono hu₁ hu (by dsimp [u₁]; linarith [hu.1]),
       hφ_mono hu hu₂ (by dsimp [u₂]; linarith [hu.2])⟩⟩
    obtain ⟨w, hw, rfl⟩ := intermediate_value_Icc (by dsimp [u₁, u₂]; linarith [hu.1, hu.2])
      (hφ_cont.mono (Set.Icc_subset_Ioo hu₁.1 hu₂.2)) ⟨hz.1.le, hz.2.le⟩
    exact ⟨w, Set.Icc_subset_Ioo hu₁.1 hu₂.2 hw, rfl⟩
  have hJ_ord : Set.OrdConnected J := ⟨by
    rintro y₁ ⟨u₁, hu₁, rfl⟩ y₂ ⟨u₂, hu₂, rfl⟩ z ⟨hz1, hz2⟩
    rcases le_total u₁ u₂ with h12 | h21
    · obtain ⟨w, hw, rfl⟩ := intermediate_value_Icc h12
        (hφ_cont.mono (Set.Icc_subset_Ioo hu₁.1 hu₂.2)) ⟨hz1, hz2⟩
      exact ⟨w, Set.Icc_subset_Ioo hu₁.1 hu₂.2 hw, rfl⟩
    · exact ⟨u₁, hu₁, le_antisymm hz1 (le_trans hz2 (hφ_mono.monotoneOn hu₂ hu₁ h21))⟩⟩
  let ψ : ℝ → ℝ := Function.invFunOn φ (Set.Ioo a b)
  have hψ_mem : ∀ y ∈ J, ψ y ∈ Set.Ioo a b := fun y hy ↦ Function.invFunOn_mem hy
  have hφψ : ∀ y ∈ J, φ (ψ y) = y := fun y hy ↦ Function.invFunOn_eq hy
  have hψφ : ∀ u ∈ Set.Ioo a b, ψ (φ u) = u := fun u hu ↦
    hφ_mono.injOn (Function.invFunOn_mem (Set.mem_image_of_mem φ hu)) hu
      (Function.invFunOn_eq (Set.mem_image_of_mem φ hu))
  have hψ_mono : StrictMonoOn ψ J := fun y₁ hy₁ y₂ hy₂ h12 ↦ by
    by_contra hle
    have hle' := hφ_mono.monotoneOn (hψ_mem y₂ hy₂) (hψ_mem y₁ hy₁) (not_lt.mp hle)
    rw [hφψ y₁ hy₁, hφψ y₂ hy₂] at hle'; exact not_le_of_gt h12 hle'
  have hψ_cd_deriv : ∀ y₀ ∈ J, ContDiffAt ℝ k ψ y₀ ∧ HasDerivAt ψ ‖deriv X (ψ y₀)‖⁻¹ y₀ :=
    fun y₀ hy₀ ↦ by
      let u := ψ y₀; have hu := hψ_mem y₀ hy₀
      have hφ_at := hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds hu)
      let c := ‖deriv X u‖; have hc : c ≠ 0 := (norm_pos_iff.mpr (hreg u hu)).ne'
      let f' : ℝ ≃L[ℝ] ℝ :=
        { toFun := fun x ↦ x * c, invFun := fun y ↦ y * c⁻¹, map_add' := fun _ _ ↦ add_mul _ _ c,
          map_smul' := fun r x ↦ by simp [smul_eq_mul]; ring
          left_inv := fun _ ↦ by simp [hc], right_inv := fun _ ↦ by simp [hc]
          continuous_toFun := continuous_id.mul continuous_const
          continuous_invFun := continuous_id.mul continuous_const }
      have hf' : HasFDerivAt φ (f' : ℝ →L[ℝ] ℝ) u :=
        (hφ_hasDeriv u hu).hasFDerivAt.congr_fderiv (by ext; simp [f', c])
      have hk0 : k ≠ 0 := fun h0 ↦ by simp [h0] at hk1
      let g := hφ_at.localInverse hf' hk0
      have hg_cd := hφ_at.to_localInverse hf' hk0
      have hg_has : HasDerivAt g c⁻¹ (φ u) := by
        have h := (hφ_at.hasStrictFDerivAt hf' hk0).to_localInverse.hasFDerivAt.hasDerivAt
        exact h.congr_deriv (one_mul c⁻¹)
      have hev : ψ =ᶠ[𝓝 (φ u)] g := by
        have hg_mem : ∀ᶠ y in 𝓝 (φ u), g y ∈ Set.Ioo a b :=
          hg_cd.continuousAt.preimage_mem_nhds
            (by rw [hφ_at.localInverse_apply_image hf' hk0]; exact isOpen_Ioo.mem_nhds hu)
        filter_upwards [(hφ_at.hasStrictFDerivAt hf' hk0).eventually_right_inverse, hg_mem,
          hJ_open.mem_nhds (by rw [hφψ y₀ hy₀]; exact hy₀)] with y hy1 hy2 hyJ
        exact hφ_mono.injOn (hψ_mem y hyJ) hy2 ((hφψ y hyJ).trans hy1.symm)
      have hy₀_eq : φ u = y₀ := hφψ y₀ hy₀
      refine ⟨by rw [← hy₀_eq]; exact hg_cd.congr_of_eventuallyEq hev, ?_⟩
      rw [← hy₀_eq, hψφ u hu]
      exact hg_has.congr_of_eventuallyEq hev
  refine ⟨hJ_open, hJ_ord, ⟨u₀, hu₀, by simp [φ]⟩, hφ_mono, ψ, hψ_mono, hψ_mono.injOn, ?_,
    hφψ, hψφ, fun y hy ↦ (hψ_cd_deriv y hy).1.contDiffWithinAt, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · ext u
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact hψ_mem y hy, fun hu ↦ ⟨φ u, ⟨u, hu, rfl⟩, hψφ u hu⟩⟩
  · rw [(hψ_cd_deriv y hy).2.deriv]; exact inv_pos.mpr (norm_pos_iff.mpr (hreg _ (hψ_mem y hy)))
  · have hcomp := ((hX.contDiffAt (isOpen_Ioo.mem_nhds (hψ_mem y hy))).differentiableAt
      (fun h0 ↦ by simp [h0] at hk1)).hasDerivAt.scomp y (hψ_cd_deriv y hy).2
    rw [hcomp.deriv, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hreg _ (hψ_mem y hy)))]

/-- **Existence of multiplicative arc-length reparametrization** on the open order-connected image
interval $I' = s(\cdot)(p, q)$. -/
theorem exists_mulArcLength_reparam {k : WithTop ℕ∞} (hk1 : 1 ≤ k) (hk_ne : k ≠ ⊤)
    {γ : MulReal → MulEuclideanSpace 3} {p q s₀ : MulReal}
    (hγ : MulVecContDiffOn k γ (Set.Ioo p q)) (hreg : IsMulRegularOn γ (Set.Ioo p q))
    (hs₀ : s₀ ∈ Set.Ioo p q) :
    let sMap := mulArcLength γ s₀
    let I' := sMap '' Set.Ioo p q
    IsOpen I' ∧ Set.OrdConnected I' ∧ (0 : MulReal) ∈ I' ∧ StrictMonoOn sMap (Set.Ioo p q) ∧
      ∃ σ : MulReal → MulReal, StrictMonoOn σ I' ∧ Set.InjOn σ I' ∧ σ '' I' = Set.Ioo p q ∧
        (∀ t ∈ I', sMap (σ t) = t) ∧ (∀ s ∈ Set.Ioo p q, σ (sMap s) = s) ∧
        MulContDiffOn k σ I' ∧ (∀ t ∈ I', 0 < mulDeriv σ t) ∧ IsMulUnitSpeedOn (γ ∘ σ) I' := by
  intro sMap I'
  let X := toEuclideanCurve γ
  have hX : ContDiffOn ℝ k X (Set.Ioo (mulLog p) (mulLog q)) :=
    (mulVecContDiffOn_Ioo_iff k γ p q).mp hγ
  have hregX : ∀ u ∈ Set.Ioo (mulLog p) (mulLog q), deriv X u ≠ 0 := fun u hu ↦ by
    have hs := mem_Ioo_of_mulLog hu
    have hd := (hγ.mulVecDifferentiableAt isOpen_Ioo hk1 hs).toEuclidean_mulVecDeriv
    change toEuclidean (mulVecDeriv γ (mulOfReal u)) = deriv X (mulLog (mulOfReal u)) at hd
    rw [mulLog_mulOfReal] at hd; rw [← hd]
    simpa [← toEuclidean_zero, toEuclidean_inj] using hreg _ hs
  have hu₀ := mulLog_mem_Ioo hs₀
  let φ : ℝ → ℝ := fun u ↦ ∫ t in mulLog s₀..u, ‖deriv X t‖
  have hφ_eq : ∀ u ∈ Set.Ioo (mulLog p) (mulLog q), mulLog (sMap (mulOfReal u)) = φ u :=
    fun u hu ↦ by
      dsimp only [sMap]; rw [mulArcLength_def, mulLog_mulIntegral, mulLog_mulOfReal]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [mulLog_mulNorm, hγ.toEuclidean_mulVecDeriv isOpen_Ioo hk1
        (mem_Ioo_of_mulLog (uIcc_subset_Ioo_sc hu₀ hu ht)), mulLog_mulOfReal]
  obtain ⟨hJ_open, hJ_ord, _, _, ψ, hψ_mono, _, hψ_img, hφψ, hψφ, hψ_cd, hψ_pos, hunit⟩ :=
    exists_real_arcLength_reparam hk1 hk_ne hX hregX hu₀
  let J := φ '' Set.Ioo (mulLog p) (mulLog q)
  have hI'_eq : I' = mulOfReal '' J := by
    ext t; constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨φ (mulLog s), ⟨mulLog s, mulLog_mem_Ioo hs, rfl⟩, ?_⟩
      rw [← hφ_eq _ (mulLog_mem_Ioo hs), mulOfReal_mulLog, mulOfReal_mulLog]
    · rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨mulOfReal u, mem_Ioo_of_mulLog hu,
        by rw [← mulLog_inj, mulLog_mulOfReal, hφ_eq u hu]⟩
  have hI'_open : IsOpen I' := by rw [hI'_eq]; exact isOpen_image_mulOfReal hJ_open
  have hI'_ord : Set.OrdConnected I' := ⟨fun t₁ ht₁ t₂ ht₂ t ht ↦ by
    rw [hI'_eq] at ht₁ ht₂ ⊢
    obtain ⟨y₁, hy₁, rfl⟩ := ht₁; obtain ⟨y₂, hy₂, rfl⟩ := ht₂
    exact ⟨mulLog t, hJ_ord.out hy₁ hy₂ ⟨by simpa [← mulLog_le_iff] using ht.1,
      by simpa [← mulLog_le_iff] using ht.2⟩, mulOfReal_mulLog t⟩⟩
  let σ : MulReal → MulReal := fun t ↦ mulOfReal (ψ (mulLog t))
  have hmulLog_I' : mulLog '' I' = J := by
    rw [hI'_eq]; ext y; simp only [Set.mem_image]
    exact ⟨by rintro ⟨t, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
      fun hy ↦ ⟨mulOfReal y, ⟨y, hy, rfl⟩, mulLog_mulOfReal y⟩⟩
  have toJ : ∀ {t : MulReal}, t ∈ I' → mulLog t ∈ J := fun ht ↦ by
    rw [← hmulLog_I']; exact Set.mem_image_of_mem mulLog ht
  have hσ_mono : StrictMonoOn σ I' := fun t₁ ht₁ t₂ ht₂ h12 ↦ by
    simpa [σ, ← mulLog_lt_iff] using hψ_mono (toJ ht₁) (toJ ht₂) (mulLog_lt_iff.mpr h12)
  have hsσ : ∀ t ∈ I', sMap (σ t) = t := fun t ht ↦ by
    dsimp only [σ]
    rw [← mulLog_inj, hφ_eq _ (hψ_img ▸ Set.mem_image_of_mem ψ (toJ ht))]
    exact hφψ _ (toJ ht)
  have hσs : ∀ s ∈ Set.Ioo p q, σ (sMap s) = s := fun s hs ↦ by
    dsimp only [σ]
    rw [← mulLog_inj, mulLog_mulOfReal]
    have h1 : mulLog (sMap s) = φ (mulLog s) := by
      have heq := hφ_eq _ (mulLog_mem_Ioo hs)
      rwa [mulOfReal_mulLog] at heq
    rw [h1]
    exact hψφ _ (mulLog_mem_Ioo hs)
  have hσ_img : σ '' I' = Set.Ioo p q := by
    ext s; constructor
    · rintro ⟨t, ht, rfl⟩
      exact mem_Ioo_of_mulLog (hψ_img ▸ Set.mem_image_of_mem ψ (toJ ht))
    · intro hs; exact ⟨sMap s, Set.mem_image_of_mem sMap hs, hσs s hs⟩
  have hσ_cd : MulContDiffOn k σ I' := by
    rw [mulContDiffOn_def, hmulLog_I']; exact hψ_cd.congr fun y _ ↦ by simp [σ]
  have hσ_pos : ∀ t ∈ I', 0 < mulDeriv σ t := fun t ht ↦ by
    have hfun : (fun u ↦ mulLog (σ (mulOfReal u))) = ψ := by ext u; simp [σ]
    rw [mulDeriv_def, ← mulLog_lt_iff, mulLog_zero, mulLog_mulOfReal, hfun]
    exact hψ_pos _ (toJ ht)
  have hγσ_cd := hγ.comp hσ_cd fun t ht ↦ hσ_img ▸ Set.mem_image_of_mem σ ht
  have hγσ_unit : IsMulUnitSpeedOn (γ ∘ σ) I' := by
    rw [isMulUnitSpeedOn_iff_euclidean (fun t ht ↦ hγσ_cd.mulVecDifferentiableAt hI'_open hk1 ht)]
    intro t ht
    rw [show toEuclideanCurve (γ ∘ σ) = X ∘ ψ from
      funext fun u ↦ by simp [toEuclideanCurve_def, X, σ]]
    exact hunit _ (toJ ht)
  exact ⟨hI'_open, hI'_ord, ⟨s₀, hs₀, mulArcLength_self γ s₀⟩,
    mulArcLength_strictMonoOn (hγ.of_le hk1) hreg hs₀, σ, hσ_mono, hσ_mono.injOn, hσ_img,
    hsσ, hσs, hσ_cd, hσ_pos, hγσ_unit⟩

/-- Interior-subinterval specialization of `exists_mulArcLength_reparam`: for any compactly
contained subinterval `(p₁, q₁) ⊆ (p, q)` with `s₀ ∈ (p₁, q₁)`, `mulArcLength γ s₀` maps
`(p₁, q₁)` onto `Set.Ioo p' q'` unconditionally, with $C^k_*$ inverse $\sigma$. -/
theorem exists_mulArcLength_reparam_Ioo_subinterval {k : WithTop ℕ∞} (hk1 : 1 ≤ k) (hk_ne : k ≠ ⊤)
    {γ : MulReal → MulEuclideanSpace 3} {p q p₁ q₁ s₀ : MulReal}
    (hγ : MulVecContDiffOn k γ (Set.Ioo p q)) (hreg : IsMulRegularOn γ (Set.Ioo p q))
    (hp : p < p₁) (hq : q₁ < q) (hs₀ : s₀ ∈ Set.Ioo p₁ q₁) :
    let p' := mulArcLength γ s₀ p₁
    let q' := mulArcLength γ s₀ q₁
    p' < 0 ∧ 0 < q' ∧ mulArcLength γ s₀ '' Set.Ioo p₁ q₁ = Set.Ioo p' q' ∧
      StrictMonoOn (mulArcLength γ s₀) (Set.Ioo p₁ q₁) ∧
      ∃ σ : MulReal → MulReal, StrictMonoOn σ (Set.Ioo p' q') ∧
        Set.InjOn σ (Set.Ioo p' q') ∧ σ '' Set.Ioo p' q' = Set.Ioo p₁ q₁ ∧
        (∀ t ∈ Set.Ioo p' q', mulArcLength γ s₀ (σ t) = t) ∧
        (∀ s ∈ Set.Ioo p₁ q₁, σ (mulArcLength γ s₀ s) = s) ∧
        MulContDiffOn k σ (Set.Ioo p' q') ∧ (∀ t ∈ Set.Ioo p' q', 0 < mulDeriv σ t) ∧
        IsMulUnitSpeedOn (γ ∘ σ) (Set.Ioo p' q') := by
  have hsub : Set.Ioo p₁ q₁ ⊆ Set.Ioo p q := Set.Ioo_subset_Ioo hp.le hq.le
  have hmono := mulArcLength_strictMonoOn (hγ.of_le hk1) hreg (hsub hs₀)
  have hp₁_mem : p₁ ∈ Set.Ioo p q := ⟨hp, lt_trans hs₀.1 (lt_trans hs₀.2 hq)⟩
  have hq₁_mem : q₁ ∈ Set.Ioo p q := ⟨lt_trans hp (lt_trans hs₀.1 hs₀.2), hq⟩
  obtain ⟨_, _, _, hmono₁, σ, hσ_mono, hσ_inj, hσ_img, hsσ, hσs, hσ_cd, hσ_pos, hunit⟩ :=
    exists_mulArcLength_reparam hk1 hk_ne (hγ.mono hsub) (hreg.mono hsub) hs₀
  have hcont : ContinuousOn (fun u ↦ mulLog (mulArcLength γ s₀ (mulOfReal u)))
      (Set.Icc (mulLog p₁) (mulLog q₁)) := fun u hu ↦ by
    have hu_pq : u ∈ Set.Ioo (mulLog p) (mulLog q) :=
      ⟨lt_of_lt_of_le (mulLog_lt_iff.mpr hp) hu.1, lt_of_le_of_lt hu.2 (mulLog_lt_iff.mpr hq)⟩
    have hd := hasMulDerivAt_iff_hasDerivAt_log.mp
      (mulArcLength_hasMulDerivAt (hγ.of_le hk1) (hsub hs₀) (mem_Ioo_of_mulLog hu_pq))
    simpa [mulLog_mulOfReal] using hd.continuousAt.continuousWithinAt
  have himg_eq : mulArcLength γ s₀ '' Set.Ioo p₁ q₁ =
      Set.Ioo (mulArcLength γ s₀ p₁) (mulArcLength γ s₀ q₁) := by
    ext t; constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨hmono hp₁_mem (hsub hs) hs.1, hmono (hsub hs) hq₁_mem hs.2⟩
    · intro ht
      have hmem : mulLog t ∈ Set.Icc
          (mulLog (mulArcLength γ s₀ (mulOfReal (mulLog p₁))))
          (mulLog (mulArcLength γ s₀ (mulOfReal (mulLog q₁)))) := by
        rw [mulOfReal_mulLog, mulOfReal_mulLog]
        exact ⟨(mulLog_lt_iff.mpr ht.1).le, (mulLog_lt_iff.mpr ht.2).le⟩
      obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc
        (mulLog_lt_iff.mpr (lt_trans hs₀.1 hs₀.2)).le hcont hmem
      have hs_eq : mulArcLength γ s₀ (mulOfReal u) = t := by
        rw [← mulLog_inj]; exact hu_eq
      have hne_p₁ : p₁ ≠ mulOfReal u := fun heq ↦ by rw [← heq] at hs_eq; exact ht.1.ne hs_eq
      have hne_q₁ : mulOfReal u ≠ q₁ := fun heq ↦ by rw [heq] at hs_eq; exact ht.2.ne' hs_eq
      have h1 : p₁ ≤ mulOfReal u := by rw [← mulLog_le_iff, mulLog_mulOfReal]; exact hu.1
      have h2 : mulOfReal u ≤ q₁ := by rw [← mulLog_le_iff, mulLog_mulOfReal]; exact hu.2
      exact ⟨mulOfReal u, ⟨lt_of_le_of_ne h1 hne_p₁, lt_of_le_of_ne h2 hne_q₁⟩, hs_eq⟩
  rw [himg_eq] at hσ_mono hσ_inj hσ_img hsσ hσ_cd hσ_pos hunit
  exact ⟨by rw [← mulArcLength_self γ s₀]; exact hmono hp₁_mem (hsub hs₀) hs₀.1,
    by rw [← mulArcLength_self γ s₀]; exact hmono (hsub hs₀) hq₁_mem hs₀.2,
    himg_eq, hmono₁, σ, hσ_mono, hσ_inj, hσ_img, hsσ, hσs, hσ_cd, hσ_pos, hunit⟩

/-- A curve $\gamma : \mathbb{R}_* \to \mathbb{E}_*^3$ is **multiplicatively biregular** on $I$ if
$\gamma^*(s)$ and $\gamma^{**}(s)$ are never multiplicatively collinear for $s \in I$. -/
def IsMulBiregularOn (γ : MulReal → MulEuclideanSpace 3) (I : Set MulReal) : Prop :=
  ∀ s ∈ I, ¬ IsMulCollinear (mulVecDeriv γ s) (mulVecDeriv2 γ s)
theorem isMulBiregularOn_def (γ : MulReal → MulEuclideanSpace 3) (I : Set MulReal) :
    IsMulBiregularOn γ I ↔ ∀ s ∈ I, ¬ IsMulCollinear (mulVecDeriv γ s) (mulVecDeriv2 γ s) :=
  Iff.rfl
theorem IsMulBiregularOn.mono {γ : MulReal → MulEuclideanSpace 3} {I₁ I₂ : Set MulReal}
    (h : IsMulBiregularOn γ I₂) (hsub : I₁ ⊆ I₂) : IsMulBiregularOn γ I₁ :=
  fun s hs ↦ h s (hsub hs)
theorem isMulBiregularOn_iff_mulCross_ne_zero (γ : MulReal → MulEuclideanSpace 3)
    (I : Set MulReal) :
    IsMulBiregularOn γ I ↔ ∀ s ∈ I, mulCross (mulVecDeriv γ s) (mulVecDeriv2 γ s) ≠ 0 :=
  forall₂_congr fun _ _ ↦ (not_congr (mulCross_eq_zero_iff_collinear _ _)).symm
theorem IsMulBiregularOn.isMulRegularOn {γ : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (h : IsMulBiregularOn γ I) : IsMulRegularOn γ I := fun s hs h0 ↦
  h s hs ((isMulCollinear_iff_exists_smul).mpr (Or.inl h0))

end RegularityAndArcLength

end Papers.arxiv_2307_16782

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Abdelkarim Kari, Arsalan
   Hojjat Ansari, "C-class functions and fixed points for weakly contractive mappings in
   rectangular b-metric spaces", arXiv:2305.11925, https://arxiv.org/abs/2305.11925. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.RectangularBMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.RectangularBMetricSpace.ControlFunction
public import Papers.arxiv_2305_11925.Preliminaries
public import Papers.arxiv_2305_11925.ExampleSpace

import Mathlib.Tactic

/-!
# $C$-Class Generalized Weak Contractions and Fixed-Point Theorems in Rectangular $b$-Metric Spaces

This module formalizes Section 3, Part 1 (`main.tex`, lines 421–1051,
and the Example 3.9 fixed-point conclusions at lines 1330–1331) of Mohamed Rossafi, Abdelkarim
Kari, and Arsalan Hojjat Ansari, *"C-class functions and fixed points for weakly contractive
mappings in rectangular $b$-metric spaces"* (`arXiv:2305.11925`, CC BY 4.0), verified in Lean
with standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Definition 3.1**: `IsCClassGeneralizedWeakContraction`,
  `isCClassGeneralizedWeakContraction_def`, `isCClassGeneralizedWeakContraction_iff`.
- **Theorem 3.2**: `existsUnique_fixedPt_of_isCClassGeneralizedWeakContraction` (existence and
  uniqueness of a fixed point $z \in X$ with $Tz = z$ and $\varphi(z) = 0$ on any nonempty complete
  rectangular $b$-metric space with coefficient $s \ge 1$).
- **Corollaries 3.3–3.8**:
  - `existsUnique_fixedPt_of_linear_cClass_contraction` (linear factor $k \in (0, 1)$),
  - `existsUnique_fixedPt_of_kannan_cClass_contraction` (Kannan-type sum with
    $\alpha \in (0, 1 / 2)$),
  - `existsUnique_fixedPt_of_reich_cClass_contraction` (Reich-type three-term sum with
    $\lambda \in (0, 1 / 3)$),
  - `existsUnique_fixedPt_of_convex_combination_cClass_contraction` (nonnegative convex weights
    $\beta_1 + \beta_2 + \beta_3 \le 1$ and $k \in (0, 1)$),
  - `existsUnique_fixedPt_of_logb_cClass_contraction` (variable-base logarithmic damping
    $\log_{a + \phi(M)} a$ with $a > 1$),
  - `existsUnique_fixedPt_of_div_one_add_cClass_contraction` (rational damping
    $\psi(M) / (1 + \phi(M))$).
- **Example 3.9 fixed-point conclusions**:
  - `isCClassGeneralizedWeakContraction_fourPointStepMap_linear`,
  - `existsUnique_fixedPt_fourPointStepMap_linear`,
  - `existsUnique_fixedPt_fourPointStepMap_piecewise`.

## Source correspondence

All declarations live in `namespace Papers.arxiv_2305_11925` (`main.tex`, lines 421–1051 and
lines 1330–1331):
- Lines 428–446 (Definition 3.1): `IsCClassGeneralizedWeakContraction`,
  `isCClassGeneralizedWeakContraction_def`, `isCClassGeneralizedWeakContraction_iff`.
- Lines 448–889 (Theorem 3.2):
  `existsUnique_fixedPt_of_isCClassGeneralizedWeakContraction`.
- Lines 891–910 (Corollary 3.3):
  `existsUnique_fixedPt_of_linear_cClass_contraction`.
- Lines 912–946 (Corollary 3.4):
  `existsUnique_fixedPt_of_kannan_cClass_contraction`.
- Lines 948–984 (Corollary 3.5):
  `existsUnique_fixedPt_of_reich_cClass_contraction`.
- Lines 986–1007 (Corollary 3.6):
  `existsUnique_fixedPt_of_convex_combination_cClass_contraction`.
- Lines 1009–1029 (Corollary 3.7):
  `existsUnique_fixedPt_of_logb_cClass_contraction`.
- Lines 1031–1051 (Corollary 3.8):
  `existsUnique_fixedPt_of_div_one_add_cClass_contraction`.
- Lines 1330–1331 (Example 3.9 fixed point):
  `isCClassGeneralizedWeakContraction_fourPointStepMap_linear`,
  `existsUnique_fixedPt_fourPointStepMap_linear`,
  `existsUnique_fixedPt_fourPointStepMap_piecewise`.

## Formalization Notes

- Minor typographical slips in `main.tex:448–1051` are handled cleanly: `main.tex:460` writes
  $x_{n_0} = x_{n_0+1} = 0$ on an abstract set $X$; `main.tex:903,922,960,1022,1044` write
  $\varphi : \mathbb{R}^+ \to \mathbb{R}^+$ instead of $\varphi : X \to \mathbb{R}^+$;
  `main.tex:919–920` scrambles $d(y, Ty) + \varphi(y) + \varphi(Ty)$; `main.tex:987,991,999`
  misprint $d(X, d)$, $\varphi(Tx) + \varphi(Tx)$, and $\sum_{i=0}^3 \beta_i \le 1$; and
  `main.tex:1023` misprints $\psi, \varphi \in \Phi$ instead of $\psi \in \Phi, \phi \in \Phi_u$.
- In Example 3.9 (`main.tex:1094–1095`), the piecewise gauge `piecewiseSixteenthGauge` jumps from
  $1/16$ to $1/8$ at $t = 1$ and is not continuous on $[0, \infty)$; it satisfies Theorem 2.15
  (`existsUnique_fixedPt_fourPointStepMap_piecewise`), while replacing it with the continuous
  gauge `linearSixteenthGauge` ($t \mapsto t / 16 \in \Phi_u$) satisfies Theorem 3.2
  (`isCClassGeneralizedWeakContraction_fourPointStepMap_linear`,
  `existsUnique_fixedPt_fourPointStepMap_linear`).
-/

public section

open Filter Set PaperLib
open scoped Topology

namespace Papers.arxiv_2305_11925

/-! ### Definition 3.1: $C$-Class $F$-Generalized Weakly Contractive Mappings -/

section Definition31

/-- A self-mapping $T : X \to X$ on a rectangular $b$-metric space $(X, d)$ with coefficient $s$
is a *$C$-class $F$-generalized weakly contractive mapping* relative to
$\varphi : X \to \mathbb{R}$, $\psi \in \Phi$, $\phi \in \Phi_u$, and $F \in \mathcal{C}$ if
$\varphi$ is sequentially lower semicontinuous on $(X, d)$, $\psi$ is an altering distance
function, $\phi$ is an Ansari control function, $F$ is a $C$-class function, and
$\psi(s^2 d(Tx, Ty) + \varphi(Tx) + \varphi(Ty)) \le F(\psi(M(x, y)), \phi(M(x, y)))$
for all $x, y \in X$, where $M(x, y) = \mathrm{weakContractionMax}\ d\ T\ \varphi\ x\ y$. -/
@[expose] def IsCClassGeneralizedWeakContraction {X : Type*} (s : ℝ) (d : X → X → ℝ) (T : X → X)
    (φ : X → ℝ) (ψ ϕ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  BRectangularMetric.IsSeqLowerSemicontinuous d φ ∧ IsAlteringDistanceFun ψ ∧
    IsAnsariControlFun ϕ ∧ IsCClassFunction F ∧
    ∀ x y : X, ψ (s ^ 2 * d (T x) (T y) + φ (T x) + φ (T y)) ≤
      F (ψ (weakContractionMax d T φ x y)) (ϕ (weakContractionMax d T φ x y))

/-- Definitional unfolding of `IsCClassGeneralizedWeakContraction`. -/
lemma isCClassGeneralizedWeakContraction_def {X : Type*} (s : ℝ) (d : X → X → ℝ) (T : X → X)
    (φ : X → ℝ) (ψ ϕ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) :
    IsCClassGeneralizedWeakContraction s d T φ ψ ϕ F =
      (BRectangularMetric.IsSeqLowerSemicontinuous d φ ∧ IsAlteringDistanceFun ψ ∧
        IsAnsariControlFun ϕ ∧ IsCClassFunction F ∧
        ∀ x y : X, ψ (s ^ 2 * d (T x) (T y) + φ (T x) + φ (T y)) ≤
          F (ψ (weakContractionMax d T φ x y)) (ϕ (weakContractionMax d T φ x y))) :=
  rfl

/-- Unfolding characterization of `IsCClassGeneralizedWeakContraction`. -/
@[grind =]
lemma isCClassGeneralizedWeakContraction_iff {X : Type*} {s : ℝ} {d : X → X → ℝ} {T : X → X}
    {φ : X → ℝ} {ψ ϕ : ℝ → ℝ} {F : ℝ → ℝ → ℝ} :
    IsCClassGeneralizedWeakContraction s d T φ ψ ϕ F ↔
      BRectangularMetric.IsSeqLowerSemicontinuous d φ ∧ IsAlteringDistanceFun ψ ∧
        IsAnsariControlFun ϕ ∧ IsCClassFunction F ∧
        ∀ x y : X, ψ (s ^ 2 * d (T x) (T y) + φ (T x) + φ (T y)) ≤
          F (ψ (weakContractionMax d T φ x y)) (ϕ (weakContractionMax d T φ x y)) :=
  Iff.rfl

end Definition31

/-! ### Theorem 3.2: Fixed-Point Existence and Uniqueness -/

section Theorem32

private lemma antitone_nonneg_tendsto {f : ℕ → ℝ} (hf : Antitone f) (hnn : ∀ n, 0 ≤ f n) :
    ∃ r : ℝ, Tendsto f atTop (nhds r) := by
  rcases tendsto_atTop_of_antitone hf with hbot | ⟨r, hr⟩
  · exfalso
    rcases (hbot.eventually (Iio_mem_atBot (0 : ℝ))).exists with ⟨n, hn⟩
    linarith [hnn n]
  · exact ⟨r, hr⟩

private lemma eq_zero_of_tendsto_le_cClass {ψ ϕ : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hψ : IsAlteringDistanceFun ψ) (hϕ : IsAnsariControlFun ϕ) (hF : IsCClassFunction F)
    {u v : ℕ → ℝ} {A B : ℝ} (hu_nn : ∀ n, 0 ≤ u n) (hv_nn : ∀ n, 0 ≤ v n)
    (hu : Tendsto u atTop (nhds A)) (hv : Tendsto v atTop (nhds B)) (hBA : B ≤ A)
    (hle : ∀ n, ψ (u n) ≤ F (ψ (v n)) (ϕ (v n))) :
    B = 0 := by
  have hB_nn : 0 ≤ B := ge_of_tendsto' hv hv_nn
  have hA_nn : 0 ≤ A := hB_nn.trans hBA
  have hψu : Tendsto (fun n ↦ ψ (u n)) atTop (nhds (ψ A)) :=
    (hψ.continuousOn A hA_nn).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu (Eventually.of_forall hu_nn))
  have hψv : Tendsto (fun n ↦ ψ (v n)) atTop (nhds (ψ B)) :=
    (hψ.continuousOn B hB_nn).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv (Eventually.of_forall hv_nn))
  have hϕv : Tendsto (fun n ↦ ϕ (v n)) atTop (nhds (ϕ B)) :=
    (hϕ.continuousOn B hB_nn).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv (Eventually.of_forall hv_nn))
  have hpair : Tendsto (fun n ↦ (ψ (v n), ϕ (v n))) atTop
      (𝓝[(Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))] (ψ B, ϕ B)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hψv.prodMk_nhds hϕv)
      (Eventually.of_forall fun n ↦ ⟨hψ.map_nonneg (hv_nn n), hϕ.map_nonneg (hv_nn n)⟩)
  have hFv : Tendsto (fun n ↦ F (ψ (v n)) (ϕ (v n))) atTop (nhds (F (ψ B) (ϕ B))) :=
    (hF.continuousOn (ψ B, ϕ B) ⟨hψ.map_nonneg hB_nn, hϕ.map_nonneg hB_nn⟩).tendsto.comp hpair
  have hψA_le : ψ A ≤ F (ψ B) (ϕ B) := le_of_tendsto_of_tendsto hψu hFv (Eventually.of_forall hle)
  have hψB_le : ψ B ≤ ψ A := hψ.monotoneOn hB_nn hA_nn hBA
  have hF_le : F (ψ B) (ϕ B) ≤ ψ B := hF.le_left (hψ.map_nonneg hB_nn) (hϕ.map_nonneg hB_nn)
  have hF_eq : F (ψ B) (ϕ B) = ψ B := le_antisymm hF_le (hψB_le.trans hψA_le)
  rcases hF.eq_left_imp (hψ.map_nonneg hB_nn) (hϕ.map_nonneg hB_nn) hF_eq with hψ0 | hϕ0
  · exact (hψ.map_eq_zero_iff hB_nn).mp hψ0
  · exact hϕ.eq_zero_of_map_eq_zero hB_nn hϕ0

private lemma cClass_orbit_tendsto_zero {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hd : BRectangularMetric.IsRectangularBMetric s d) {T : X → X} {φ : X → ℝ}
    {ψ ϕ : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hT : IsCClassGeneralizedWeakContraction s d T φ ψ ϕ F) (x₀ : X) :
    Tendsto (fun n ↦ d ((T^[n]) x₀) ((T^[n + 1]) x₀) + φ ((T^[n]) x₀) + φ ((T^[n + 1]) x₀))
      atTop (nhds 0) ∧
    Tendsto (fun n ↦ d ((T^[n]) x₀) ((T^[n + 2]) x₀)) atTop (nhds 0) := by
  rcases hT with ⟨hφ, hψ, hϕ, hF, hcontr⟩
  have hs1 : 1 ≤ s := hd.one_le
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have hle_step : ∀ u v : X,
      d (T u) (T v) + φ (T u) + φ (T v) ≤ s ^ 2 * d (T u) (T v) + φ (T u) + φ (T v) :=
    fun u v ↦ by linarith [le_mul_of_one_le_left (hd.nonneg (T u) (T v)) hs2]
  let x : ℕ → X := fun n ↦ (T^[n]) x₀
  let b : ℕ → ℝ := fun n ↦ d (x n) (x (n + 1)) + φ (x n) + φ (x (n + 1))
  have hb_nn : ∀ n, 0 ≤ b n := fun n ↦
    add_nonneg (add_nonneg (hd.nonneg _ _) (hφ.nonneg _)) (hφ.nonneg _)
  have hTx : ∀ k, T (x k) = x (k + 1) := fun k ↦ (Function.iterate_succ_apply' T k x₀).symm
  have hmax_b : ∀ n, weakContractionMax d T φ (x n) (x (n + 1)) = max (b n) (b (n + 1)) := by
    intro n; simp only [weakContractionMax_apply, hTx]
    change max (b n) (max (b n) (b (n + 1))) = max (b n) (b (n + 1))
    rw [← max_assoc, max_self]
  have hψb_le : ∀ n, ψ (b (n + 1)) ≤ F (ψ (max (b n) (b (n + 1)))) (ϕ (max (b n) (b (n + 1)))) :=
    fun n ↦ by
      have h1 := hψ.monotoneOn (hb_nn (n + 1))
        (add_nonneg (add_nonneg (mul_nonneg (sq_nonneg s) (hd.nonneg _ _)) (hφ.nonneg _))
          (hφ.nonneg _))
        (by simpa only [b, hTx] using hle_step (x n) (x (n + 1)))
      have h2 := hcontr (x n) (x (n + 1))
      rw [hTx, hTx, hmax_b n] at h2
      exact h1.trans h2
  have hb_anti : ∀ n, b (n + 1) ≤ b n := fun n ↦ by
    by_contra! hlt
    have hself := hψb_le n
    rw [max_eq_right hlt.le] at hself
    have hb0 := hψ.eq_zero_of_le_cClass_self hϕ hF (hb_nn (n + 1)) hself
    linarith [hb_nn n]
  obtain ⟨r, hr⟩ := antitone_nonneg_tendsto (antitone_nat_of_succ_le hb_anti) hb_nn
  have hr0 : r = 0 := eq_zero_of_tendsto_le_cClass hψ hϕ hF (fun n ↦ hb_nn (n + 1)) hb_nn
    ((tendsto_add_atTop_iff_nat 1).mpr hr) hr le_rfl fun n ↦ by
      have h := hψb_le n; rwa [max_eq_left (hb_anti n)] at h
  have hb_zero : Tendsto b atTop (nhds 0) := by simpa only [hr0] using hr
  refine ⟨hb_zero, ?_⟩
  let a : ℕ → ℝ := fun n ↦ d (x n) (x (n + 2)) + φ (x n) + φ (x (n + 2))
  let c : ℕ → ℝ := fun n ↦ max (a n) (b n)
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦
    add_nonneg (add_nonneg (hd.nonneg _ _) (hφ.nonneg _)) (hφ.nonneg _)
  have hc_nn : ∀ n, 0 ≤ c n := fun n ↦ le_max_of_le_left (ha_nn n)
  have hmax_a : ∀ n, weakContractionMax d T φ (x n) (x (n + 2)) = c n := fun n ↦ by
    simp only [weakContractionMax_apply, hTx]
    change max (a n) (max (b n) (b (n + 2))) = max (a n) (b n)
    rw [max_eq_left ((hb_anti (n + 1)).trans (hb_anti n))]
  have hψa_le : ∀ n, ψ (a (n + 1)) ≤ F (ψ (c n)) (ϕ (c n)) := fun n ↦ by
    have h1 := hψ.monotoneOn (ha_nn (n + 1))
      (add_nonneg (add_nonneg (mul_nonneg (sq_nonneg s) (hd.nonneg _ _)) (hφ.nonneg _))
        (hφ.nonneg _))
      (by simpa only [a, hTx] using hle_step (x n) (x (n + 2)))
    have h2 := hcontr (x n) (x (n + 2))
    rw [hTx, hTx, hmax_a n] at h2
    exact h1.trans h2
  have hc_anti : ∀ n, c (n + 1) ≤ c n := fun n ↦
    max_le (hψ.le_of_le_cClass hϕ hF (ha_nn (n + 1)) (hc_nn n) (hψa_le n))
      ((hb_anti n).trans (le_max_right (a n) (b n)))
  obtain ⟨L, hL⟩ := antitone_nonneg_tendsto (antitone_nat_of_succ_le hc_anti) hc_nn
  have hL0 : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne (ge_of_tendsto' hL hc_nn) (Ne.symm hne)
    have hL_le : ∀ n, L ≤ c n := fun n ↦
      le_of_tendsto hL (eventually_atTop.mpr ⟨n, fun _ hm ↦ antitone_nat_of_succ_le hc_anti hm⟩)
    rcases eventually_atTop.mp (((tendsto_add_atTop_iff_nat 1).mpr hb_zero).eventually
      (Iio_mem_nhds hL_pos)) with ⟨N, hN⟩
    have hc_eq_a : ∀ n, c (n + N + 1) = a (n + N + 1) := fun n ↦
      max_eq_left (le_of_not_gt fun hlt ↦ absurd
        ((hN (n + N) (by omega)).trans_le ((hL_le (n + N + 1)).trans_eq (max_eq_right hlt.le)))
        (lt_irrefl _))
    have hc_shift : Tendsto (fun n ↦ c (n + N)) atTop (nhds L) :=
      (tendsto_add_atTop_iff_nat N).mpr hL
    have hL_zero := eq_zero_of_tendsto_le_cClass hψ hϕ hF (fun n ↦ hc_nn (n + N + 1))
      (fun n ↦ hc_nn (n + N))
      (by simpa only [Nat.add_right_comm] using (tendsto_add_atTop_iff_nat 1).mpr hc_shift)
      hc_shift le_rfl fun n ↦ by rw [hc_eq_a n]; exact hψa_le (n + N)
    exact hne hL_zero
  exact squeeze_zero (fun _ ↦ hd.nonneg _ _)
    (fun n ↦ (show d (x n) (x (n + 2)) ≤ a n by
      linarith [hφ.nonneg (x n), hφ.nonneg (x (n + 2))]).trans (le_max_left (a n) (b n)))
    (by simpa only [hL0] using hL)

private lemma periodic_fixedPt_of_cClass {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hd : BRectangularMetric.IsRectangularBMetric s d) {T : X → X} {φ : X → ℝ}
    {ψ ϕ : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hT : IsCClassGeneralizedWeakContraction s d T φ ψ ϕ F) {x₀ : X}
    (hninj : ¬ Function.Injective (fun n ↦ (T^[n]) x₀)) :
    ∃ z : X, T z = z ∧ φ z = 0 := by
  have hφ_nn := hT.1.nonneg
  rw [Function.Injective] at hninj
  push Not at hninj
  rcases hninj with ⟨p, q, hpq, hne⟩
  wlog hlt : p < q generalizing p q
  · exact this q p hpq.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  let z : X := (T^[p]) x₀
  let m : ℕ := q - p
  have hTm : (T^[m]) z = z := by
    dsimp only [z]
    rw [← Function.iterate_add_apply T m p x₀, Nat.sub_add_cancel hlt.le, hpq]
  have hTkm : ∀ k : ℕ, (T^[k * m]) z = z := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, Function.iterate_add_apply, hTm, ih]
  let b : ℕ → ℝ := fun n ↦
    d ((T^[n]) z) ((T^[n + 1]) z) + φ ((T^[n]) z) + φ ((T^[n + 1]) z)
  have hb_const : ∀ k : ℕ, b (k * m) = b 0 := fun k ↦ by
    have hk1 : (T^[k * m + 1]) z = T z := by
      rw [add_comm (k * m) 1, Function.iterate_add_apply, hTkm k, Function.iterate_one]
    simp only [b, hTkm k, hk1, Function.iterate_zero_apply, zero_add, Function.iterate_one]
  have hm_top : Tendsto (fun k : ℕ ↦ k * m) atTop atTop :=
    (strictMono_mul_right_of_pos (Nat.sub_pos_of_lt hlt)).tendsto_atTop
  have hb0 : b 0 = 0 := tendsto_nhds_unique tendsto_const_nhds
    ((((cClass_orbit_tendsto_zero hd hT z).1).comp hm_top).congr fun k ↦ hb_const k)
  simp only [b, Function.iterate_zero_apply, zero_add, Function.iterate_one] at hb0
  exact ⟨z, (hd.eq_zero_iff.mp (by linarith [hd.nonneg z (T z), hφ_nn z, hφ_nn (T z)])).symm,
    by linarith [hd.nonneg z (T z), hφ_nn z, hφ_nn (T z)]⟩

private lemma fixedPt_unique_of_cClass {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hd : BRectangularMetric.IsRectangularBMetric s d) {T : X → X} {φ : X → ℝ}
    {ψ ϕ : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hT : IsCClassGeneralizedWeakContraction s d T φ ψ ϕ F) {z u : X}
    (hzT : T z = z) (hzφ : φ z = 0) (huT : T u = u) (huφ : φ u = 0) :
    z = u := by
  rcases hT with ⟨_, hψ, hϕ, hF, hcontr⟩
  by_contra hne
  have hdzu : 0 < d z u := hd.pos_of_ne hne
  have hs1 : 1 ≤ s := hd.one_le
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have hle1 : d z u ≤ s ^ 2 * d z u := le_mul_of_one_le_left hdzu.le hs2
  have hcontr_zu := hcontr z u
  simp only [hzT, huT, hzφ, huφ, add_zero, weakContractionMax_apply, hd.self, max_self,
    max_eq_left hdzu.le] at hcontr_zu
  have hself : ψ (d z u) ≤ F (ψ (d z u)) (ϕ (d z u)) :=
    (hψ.monotoneOn hdzu.le (mul_nonneg (sq_nonneg s) hdzu.le) hle1).trans hcontr_zu
  have hd0 : d z u = 0 := hψ.eq_zero_of_le_cClass_self hϕ hF hdzu.le hself
  linarith

/-- **Fixed-point theorem for $C$-class $F$-generalized weakly contractive mappings**: on a
nonempty complete rectangular $b$-metric space $(X, d)$ with parameter $s \ge 1$, every $C$-class
$F$-generalized weakly contractive mapping $T : X \to X$ possesses a unique fixed point $z \in X$,
and every fixed point satisfies $\varphi(z) = 0$. -/
theorem existsUnique_fixedPt_of_isCClassGeneralizedWeakContraction {X : Type*} [Nonempty X]
    {s : ℝ} {d : X → X → ℝ} {T : X → X} {φ : X → ℝ} {ψ ϕ : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hd : BRectangularMetric.IsRectangularBMetric s d)
    (hcomp : BRectangularMetric.IsComplete d)
    (hT : IsCClassGeneralizedWeakContraction s d T φ ψ ϕ F) :
    (∃! z : X, T z = z) ∧ ∀ z : X, T z = z → φ z = 0 := by
  have horbit := cClass_orbit_tendsto_zero hd hT
  rcases hT with ⟨hφ, hψ, hϕ, hF, hcontr⟩
  have hT_full : IsCClassGeneralizedWeakContraction s d T φ ψ ϕ F := ⟨hφ, hψ, hϕ, hF, hcontr⟩
  have hφ_of_fixed : ∀ u : X, T u = u → φ u = 0 := fun u huT ↦ by
    have h2nn : 0 ≤ 2 * φ u := by linarith [hφ.nonneg u]
    have hineq := hcontr u u
    simp only [huT, hd.self, mul_zero, zero_add, weakContractionMax_apply, max_self] at hineq
    rw [show φ u + φ u = 2 * φ u by ring] at hineq
    linarith [hψ.eq_zero_of_le_cClass_self hϕ hF h2nn hineq]
  have hs1 : 1 ≤ s := hd.one_le
  let x₀ : X := Classical.arbitrary X
  let x : ℕ → X := fun n ↦ (T^[n]) x₀
  have hTx : ∀ k, T (x k) = x (k + 1) := fun k ↦ (Function.iterate_succ_apply' T k x₀).symm
  by_cases hinj : Function.Injective x
  · let b : ℕ → ℝ := fun n ↦ d (x n) (x (n + 1)) + φ (x n) + φ (x (n + 1))
    have hb_tend : Tendsto b atTop (nhds 0) := (horbit x₀).1
    have hstep1 : Tendsto (fun n ↦ d (x n) (x (n + 1))) atTop (nhds 0) :=
      squeeze_zero (fun _ ↦ hd.nonneg _ _)
        (fun n ↦ by linarith [hφ.nonneg (x n), hφ.nonneg (x (n + 1))]) hb_tend
    have hφ_tend : Tendsto (fun n ↦ φ (x n)) atTop (nhds 0) :=
      squeeze_zero (fun n ↦ hφ.nonneg (x n))
        (fun n ↦ by linarith [hd.nonneg (x n) (x (n + 1)), hφ.nonneg (x (n + 1))]) hb_tend
    have hcauchy : BRectangularMetric.IsCauchySeq d x := by
      by_contra hnc
      rcases hd.exists_subseq_tendsto_of_not_isCauchySeq_of_injective hinj hstep1
          (horbit x₀).2 hnc with
        ⟨ε, m, n, L₁, _, _, L₄, hε, hm, hn, _, ht1, _, _, ht4, hL1, _, _, hL4⟩
      have hφm : Tendsto (fun k ↦ φ (x (m k))) atTop (nhds 0) := hφ_tend.comp hm.tendsto_atTop
      have hφm1 : Tendsto (fun k ↦ φ (x (m k + 1))) atTop (nhds 0) :=
        hφ_tend.comp ((tendsto_add_atTop_nat 1).comp hm.tendsto_atTop)
      have hφn : Tendsto (fun k ↦ φ (x (n k))) atTop (nhds 0) := hφ_tend.comp hn.tendsto_atTop
      have hφn1 : Tendsto (fun k ↦ φ (x (n k + 1))) atTop (nhds 0) :=
        hφ_tend.comp ((tendsto_add_atTop_nat 1).comp hn.tendsto_atTop)
      have hbm : Tendsto (fun k ↦ b (m k)) atTop (nhds 0) := hb_tend.comp hm.tendsto_atTop
      have hbn : Tendsto (fun k ↦ b (n k)) atTop (nhds 0) := hb_tend.comp hn.tendsto_atTop
      let u : ℕ → ℝ := fun k ↦
        s ^ 2 * d (x (m k + 1)) (x (n k + 1)) + φ (x (m k + 1)) + φ (x (n k + 1))
      let v : ℕ → ℝ := fun k ↦ weakContractionMax d T φ (x (m k)) (x (n k))
      have hL1_pos : 0 < L₁ := lt_of_lt_of_le hε hL1.1
      have hL1_le : L₁ ≤ s ^ 2 * L₄ := by
        have hmul := mul_le_mul_of_nonneg_left hL4.1 (sq_nonneg s)
        have heq : s ^ 2 * (ε / s) = s * ε := by field_simp [hd.pos.ne']
        linarith [hL1.2]
      have hL1_zero := eq_zero_of_tendsto_le_cClass (u := u) (v := v) hψ hϕ hF
        (fun _ ↦ add_nonneg (add_nonneg (mul_nonneg (sq_nonneg s) (hd.nonneg _ _))
          (hφ.nonneg _)) (hφ.nonneg _))
        (fun _ ↦ weakContractionMax_nonneg (hd.nonneg _ _) (hφ.nonneg _) (hφ.nonneg _))
        (by simpa only [u, add_zero] using ((ht4.const_mul (s ^ 2)).add hφm1).add hφn1)
        (by simpa only [v, weakContractionMax_apply, b, hTx, add_zero, max_self,
          max_eq_left hL1_pos.le] using ((ht1.add hφm).add hφn).max (hbm.max hbn))
        hL1_le fun k ↦ by simpa only [u, v, hTx] using hcontr (x (m k)) (x (n k))
      linarith
    obtain ⟨z, hz⟩ := hcomp x hcauchy
    have hφz : φ z = 0 := le_antisymm (hφ.le_of_tendsto hz hφ_tend) (hφ.nonneg z)
    have hzT : T z = z := by
      by_contra hne
      rcases hd.exists_subseq_tendsto_dist_of_isCauchySeq_of_injective (hcauchy.shift 1)
          (fun _ _ h ↦ by have := hinj h; omega) (hz.shift 1) (Ne.symm hne) with
        ⟨L, σ, hσ, htL, hL_lo, _⟩
      have hφ1 : Tendsto (fun k ↦ φ (x (σ k + 1))) atTop (nhds 0) :=
        hφ_tend.comp ((tendsto_add_atTop_nat 1).comp hσ.tendsto_atTop)
      have hφ0 : Tendsto (fun k ↦ φ (x (σ k))) atTop (nhds 0) := hφ_tend.comp hσ.tendsto_atTop
      have hbσ : Tendsto (fun k ↦ b (σ k)) atTop (nhds 0) := hb_tend.comp hσ.tendsto_atTop
      have hdxz : Tendsto (fun k ↦ d (x (σ k)) z) atTop (nhds 0) :=
        (hz.subseq_strictMono hσ : BRectangularMetric.ConvergesTo d (fun k ↦ x (σ k)) z)
      let u : ℕ → ℝ := fun k ↦ s ^ 2 * d (x (σ k + 1)) (T z) + φ (x (σ k + 1)) + φ (T z)
      let v : ℕ → ℝ := fun k ↦ weakContractionMax d T φ (x (σ k)) z
      let B : ℝ := d z (T z) + φ (T z)
      have hB_pos : 0 < B := add_pos_of_pos_of_nonneg (hd.pos_of_ne (Ne.symm hne)) (hφ.nonneg (T z))
      have hB_le : B ≤ s ^ 2 * L + φ (T z) := by
        have hmul := mul_le_mul_of_nonneg_left hL_lo (sq_nonneg s)
        have heq : s ^ 2 * (d z (T z) / s) = s * d z (T z) := by field_simp [hd.pos.ne']
        have hsd : d z (T z) ≤ s * d z (T z) := le_mul_of_one_le_left (hd.nonneg _ _) hs1
        linarith
      have hB_zero := eq_zero_of_tendsto_le_cClass (u := u) (v := v) hψ hϕ hF
        (fun _ ↦ add_nonneg (add_nonneg (mul_nonneg (sq_nonneg s) (hd.nonneg _ _))
          (hφ.nonneg _)) (hφ.nonneg _))
        (fun _ ↦ weakContractionMax_nonneg (hd.nonneg _ _) (hφ.nonneg _) (hφ.nonneg _))
        (by simpa only [u, add_zero] using
          ((htL.const_mul (s ^ 2)).add hφ1).add (tendsto_const_nhds (x := φ (T z))))
        (by
          have h1 : Tendsto (fun k ↦ d (x (σ k)) z + φ (x (σ k)) + φ z) atTop (nhds 0) := by
            simpa only [hφz, add_zero] using hdxz.add hφ0
          have h2 : Tendsto (fun k ↦ max (b (σ k)) B) atTop (nhds B) := by
            simpa only [max_eq_right hB_pos.le] using hbσ.max (tendsto_const_nhds (x := B))
          simpa only [v, weakContractionMax_apply, b, hTx, hφz, add_zero, B,
            max_eq_right hB_pos.le] using h1.max h2)
        hB_le fun k ↦ by simpa only [u, v, hTx] using hcontr (x (σ k)) z
      linarith
    exact ⟨⟨z, hzT, fun u huT ↦
      (fixedPt_unique_of_cClass hd hT_full hzT hφz huT (hφ_of_fixed u huT)).symm⟩, hφ_of_fixed⟩
  · rcases periodic_fixedPt_of_cClass hd hT_full hinj with ⟨z, hzT, hzφ⟩
    exact ⟨⟨z, hzT, fun u huT ↦
      (fixedPt_unique_of_cClass hd hT_full hzT hzφ huT (hφ_of_fixed u huT)).symm⟩, hφ_of_fixed⟩

end Theorem32

/-! ### Corollaries 3.3–3.8: Linear, Kannan, Reich, Convex, and Logarithmic/Rational Families -/

section Corollaries

/-- **Linear $C$-class weak contraction**: if $k \in (0, 1)$ and
$s^2 d(Tx, Ty) + \varphi(Tx) + \varphi(Ty) \le k\,M(x, y)$ for all $x, y \in X$, then $T$ has a
unique fixed point $z \in X$, and every fixed point satisfies $\varphi(z) = 0$. -/
theorem existsUnique_fixedPt_of_linear_cClass_contraction {X : Type*} [Nonempty X]
    {s k : ℝ} {d : X → X → ℝ} {T : X → X} {φ : X → ℝ}
    (hd : BRectangularMetric.IsRectangularBMetric s d)
    (hcomp : BRectangularMetric.IsComplete d)
    (hφ : BRectangularMetric.IsSeqLowerSemicontinuous d φ)
    (hk : k ∈ Set.Ioo 0 1)
    (hcontr : ∀ x y : X, s ^ 2 * d (T x) (T y) + φ (T x) + φ (T y) ≤
      k * weakContractionMax d T φ x y) :
    (∃! z : X, T z = z) ∧ ∀ z : X, T z = z → φ z = 0 :=
  existsUnique_fixedPt_of_isCClassGeneralizedWeakContraction hd hcomp
    ⟨hφ, isAlteringDistanceFun_id, isAlteringDistanceFun_id.isAnsariControlFun,
      isCClassFunction_mul_of_lt_one continuousOn_const fun _ _ ↦ hk.2,
      fun x y ↦ by simpa only [mul_comm k] using hcontr x y⟩

/-- **Kannan-type $C$-class weak contraction**: if $\alpha \in (0, 1 / 2)$ and
$s^2 d(Tx, Ty) + \varphi(Tx) + \varphi(Ty) \le \alpha\bigl((d(x, Tx) + \varphi(x) + \varphi(Tx)) +
(d(y, Ty) + \varphi(y) + \varphi(Ty))\bigr)$ for all $x, y \in X$, then $T$ has a unique fixed
point $z \in X$, and every fixed point satisfies $\varphi(z) = 0$. -/
theorem existsUnique_fixedPt_of_kannan_cClass_contraction {X : Type*} [Nonempty X]
    {s α : ℝ} {d : X → X → ℝ} {T : X → X} {φ : X → ℝ}
    (hd : BRectangularMetric.IsRectangularBMetric s d)
    (hcomp : BRectangularMetric.IsComplete d)
    (hφ : BRectangularMetric.IsSeqLowerSemicontinuous d φ)
    (hα : α ∈ Set.Ioo 0 (1 / 2))
    (hcontr : ∀ x y : X, s ^ 2 * d (T x) (T y) + φ (T x) + φ (T y) ≤
      α * ((d x (T x) + φ x + φ (T x)) + (d y (T y) + φ y + φ (T y)))) :
    (∃! z : X, T z = z) ∧ ∀ z : X, T z = z → φ z = 0 := by
  refine existsUnique_fixedPt_of_linear_cClass_contraction (k := 2 * α) hd hcomp hφ
    ⟨by linarith [hα.1], by linarith [hα.2]⟩ fun x y ↦ ?_
  have h1 : d x (T x) + φ x + φ (T x) ≤ weakContractionMax d T φ x y :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h2 : d y (T y) + φ y + φ (T y) ≤ weakContractionMax d T φ x y :=
    (le_max_right _ _).trans (le_max_right _ _)
  calc
    s ^ 2 * d (T x) (T y) + φ (T x) + φ (T y)
      ≤ α * ((d x (T x) + φ x + φ (T x)) + (d y (T y) + φ y + φ (T y))) := hcontr x y
    _ ≤ α * (2 * weakContractionMax d T φ x y) :=
      mul_le_mul_of_nonneg_left (by linarith) hα.1.le
    _ = 2 * α * weakContractionMax d T φ x y := by ring

/-- **Reich-type $C$-class weak contraction**: if $\lambda \in (0, 1 / 3)$ and
$s^2 d(Tx, Ty) + \varphi(Tx) + \varphi(Ty) \le \lambda\bigl((d(x, y) + \varphi(x) + \varphi(y)) +
(d(x, Tx) + \varphi(x) + \varphi(Tx)) + (d(y, Ty) + \varphi(y) + \varphi(Ty))\bigr)$ for all
$x, y \in X$, then $T$ has a unique fixed point $z \in X$, and every fixed point satisfies
$\varphi(z) = 0$. -/
theorem existsUnique_fixedPt_of_reich_cClass_contraction {X : Type*} [Nonempty X]
    {s lam : ℝ} {d : X → X → ℝ} {T : X → X} {φ : X → ℝ}
    (hd : BRectangularMetric.IsRectangularBMetric s d)
    (hcomp : BRectangularMetric.IsComplete d)
    (hφ : BRectangularMetric.IsSeqLowerSemicontinuous d φ)
    (hlam : lam ∈ Set.Ioo 0 (1 / 3))
    (hcontr : ∀ x y : X, s ^ 2 * d (T x) (T y) + φ (T x) + φ (T y) ≤
      lam * ((d x y + φ x + φ y) + (d x (T x) + φ x + φ (T x)) + (d y (T y) + φ y + φ (T y)))) :
    (∃! z : X, T z = z) ∧ ∀ z : X, T z = z → φ z = 0 := by
  refine existsUnique_fixedPt_of_linear_cClass_contraction (k := 3 * lam) hd hcomp hφ
    ⟨by linarith [hlam.1], by linarith [hlam.2]⟩ fun x y ↦ ?_
  have h1 : d x y + φ x + φ y ≤ weakContractionMax d T φ x y := le_max_left _ _
  have h2 : d x (T x) + φ x + φ (T x) ≤ weakContractionMax d T φ x y :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h3 : d y (T y) + φ y + φ (T y) ≤ weakContractionMax d T φ x y :=
    (le_max_right _ _).trans (le_max_right _ _)
  calc
    s ^ 2 * d (T x) (T y) + φ (T x) + φ (T y)
      ≤ lam * ((d x y + φ x + φ y) + (d x (T x) + φ x + φ (T x)) +
          (d y (T y) + φ y + φ (T y))) := hcontr x y
    _ ≤ lam * (3 * weakContractionMax d T φ x y) :=
      mul_le_mul_of_nonneg_left (by linarith) hlam.1.le
    _ = 3 * lam * weakContractionMax d T φ x y := by ring

/-- **Convex-combination $C$-class weak contraction**: if $k \in (0, 1)$,
$\beta_1, \beta_2, \beta_3 \ge 0$ with $\beta_1 + \beta_2 + \beta_3 \le 1$, and
$s^2 d(Tx, Ty) + \varphi(Tx) + \varphi(Ty) \le k\bigl(\beta_1(d(x, y) + \varphi(x) + \varphi(y)) +
\beta_2(d(x, Tx) + \varphi(x) + \varphi(Tx)) + \beta_3(d(y, Ty) + \varphi(y) + \varphi(Ty))\bigr)$
for all $x, y \in X$, then $T$ has a unique fixed point $z \in X$, and every fixed point satisfies
$\varphi(z) = 0$. -/
theorem existsUnique_fixedPt_of_convex_combination_cClass_contraction {X : Type*} [Nonempty X]
    {s k β₁ β₂ β₃ : ℝ} {d : X → X → ℝ} {T : X → X} {φ : X → ℝ}
    (hd : BRectangularMetric.IsRectangularBMetric s d)
    (hcomp : BRectangularMetric.IsComplete d)
    (hφ : BRectangularMetric.IsSeqLowerSemicontinuous d φ)
    (hk : k ∈ Set.Ioo 0 1)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hβ_sum : β₁ + β₂ + β₃ ≤ 1)
    (hcontr : ∀ x y : X, s ^ 2 * d (T x) (T y) + φ (T x) + φ (T y) ≤
      k * (β₁ * (d x y + φ x + φ y) + β₂ * (d x (T x) + φ x + φ (T x)) +
        β₃ * (d y (T y) + φ y + φ (T y)))) :
    (∃! z : X, T z = z) ∧ ∀ z : X, T z = z → φ z = 0 := by
  refine existsUnique_fixedPt_of_linear_cClass_contraction hd hcomp hφ hk fun x y ↦ ?_
  let M : ℝ := weakContractionMax d T φ x y
  have hM_nn : 0 ≤ M := weakContractionMax_nonneg (hd.nonneg x y) (hφ.nonneg x) (hφ.nonneg y)
  have h1 : d x y + φ x + φ y ≤ M := le_max_left _ _
  have h2 : d x (T x) + φ x + φ (T x) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : d y (T y) + φ y + φ (T y) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hcomb : β₁ * (d x y + φ x + φ y) + β₂ * (d x (T x) + φ x + φ (T x)) +
      β₃ * (d y (T y) + φ y + φ (T y)) ≤ M := by
    calc
      β₁ * (d x y + φ x + φ y) + β₂ * (d x (T x) + φ x + φ (T x)) +
          β₃ * (d y (T y) + φ y + φ (T y))
        ≤ β₁ * M + β₂ * M + β₃ * M := by
          gcongr
      _ = (β₁ + β₂ + β₃) * M := by ring
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right hβ_sum hM_nn
      _ = M := one_mul M
  exact (hcontr x y).trans (mul_le_mul_of_nonneg_left hcomb hk.1.le)

/-- **Variable-base logarithmic $C$-class weak contraction**: if $a > 1$, $\psi \in \Phi$,
$\phi \in \Phi_u$, and
$\psi(s^2 d(Tx, Ty) + \varphi(Tx) + \varphi(Ty)) \le \psi(M(x, y)) \log_{a + \phi(M(x, y))}(a)$
for all $x, y \in X$, then $T$ has a unique fixed point $z \in X$, and every fixed point satisfies
$\varphi(z) = 0$. -/
theorem existsUnique_fixedPt_of_logb_cClass_contraction {X : Type*} [Nonempty X]
    {s a : ℝ} {d : X → X → ℝ} {T : X → X} {φ : X → ℝ} {ψ ϕ : ℝ → ℝ}
    (hd : BRectangularMetric.IsRectangularBMetric s d)
    (hcomp : BRectangularMetric.IsComplete d)
    (hφ : BRectangularMetric.IsSeqLowerSemicontinuous d φ)
    (ha : 1 < a)
    (hψ : IsAlteringDistanceFun ψ)
    (hϕ : IsAnsariControlFun ϕ)
    (hcontr : ∀ x y : X, ψ (s ^ 2 * d (T x) (T y) + φ (T x) + φ (T y)) ≤
      ψ (weakContractionMax d T φ x y) * Real.logb (a + ϕ (weakContractionMax d T φ x y)) a) :
    (∃! z : X, T z = z) ∧ ∀ z : X, T z = z → φ z = 0 :=
  existsUnique_fixedPt_of_isCClassGeneralizedWeakContraction hd hcomp
    ⟨hφ, hψ, hϕ, isCClassFunction_mul_logb_add ha, fun x y ↦ by
      simpa only [add_comm a] using hcontr x y⟩

/-- **Rational $C$-class weak contraction**: if $\psi \in \Phi$, $\phi \in \Phi_u$, and
$\psi(s^2 d(Tx, Ty) + \varphi(Tx) + \varphi(Ty)) \le \psi(M(x, y)) / (1 + \phi(M(x, y)))$
for all $x, y \in X$, then $T$ has a unique fixed point $z \in X$, and every fixed point satisfies
$\varphi(z) = 0$. -/
theorem existsUnique_fixedPt_of_div_one_add_cClass_contraction {X : Type*} [Nonempty X]
    {s : ℝ} {d : X → X → ℝ} {T : X → X} {φ : X → ℝ} {ψ ϕ : ℝ → ℝ}
    (hd : BRectangularMetric.IsRectangularBMetric s d)
    (hcomp : BRectangularMetric.IsComplete d)
    (hφ : BRectangularMetric.IsSeqLowerSemicontinuous d φ)
    (hψ : IsAlteringDistanceFun ψ)
    (hϕ : IsAnsariControlFun ϕ)
    (hcontr : ∀ x y : X, ψ (s ^ 2 * d (T x) (T y) + φ (T x) + φ (T y)) ≤
      ψ (weakContractionMax d T φ x y) / (1 + ϕ (weakContractionMax d T φ x y))) :
    (∃! z : X, T z = z) ∧ ∀ z : X, T z = z → φ z = 0 :=
  existsUnique_fixedPt_of_isCClassGeneralizedWeakContraction hd hcomp
    ⟨hφ, hψ, hϕ,
      (isCClassFunction_div_one_add_rpow zero_lt_one).congr fun s _ t _ ↦ by rw [Real.rpow_one],
      hcontr⟩

end Corollaries

/-! ### Example 3.9: Fixed-Point Instantiation on `FourPointIntervalSpace` -/

section Example39

/-- `fourPointStepMap` is a $C$-class $(s - t)$-generalized weakly contractive mapping on
`(FourPointIntervalSpace, fourPointIntervalDist)` ($s = 3$) with potential `fourPointPotential`,
altering gauge `threeHalvesGauge`, and continuous Ansari control gauge `linearSixteenthGauge`. -/
theorem isCClassGeneralizedWeakContraction_fourPointStepMap_linear :
    IsCClassGeneralizedWeakContraction 3 fourPointIntervalDist fourPointStepMap
      fourPointPotential threeHalvesGauge linearSixteenthGauge (fun s t ↦ s - t) :=
  ⟨isSeqLowerSemicontinuous_fourPointPotential, isAlteringDistanceFun_threeHalvesGauge,
    isAnsariControlFun_linearSixteenthGauge, isCClassFunction_sub,
    fun x y ↦ fourPointStepMap_contraction_linear x y⟩

/-- Applying Theorem 3.2 to `fourPointStepMap` with `linearSixteenthGauge` yields existence and
uniqueness of the fixed point `fourPtZero` with vanishing potential. -/
theorem existsUnique_fixedPt_fourPointStepMap_linear :
    (∃! z : FourPointIntervalSpace, fourPointStepMap z = z) ∧
      ∀ z : FourPointIntervalSpace,
        fourPointStepMap z = z → z = fourPtZero ∧ fourPointPotential z = 0 :=
  have h := existsUnique_fixedPt_of_isCClassGeneralizedWeakContraction
    isRectangularBMetric_fourPointIntervalDist isComplete_fourPointIntervalDist
    isCClassGeneralizedWeakContraction_fourPointStepMap_linear
  ⟨h.1, fun z hz ↦ ⟨fourPointStepMap_eq_self_iff.mp hz, h.2 z hz⟩⟩

/-- Applying Theorem 2.15 to `fourPointStepMap` with the lower semicontinuous piecewise gauge
`piecewiseSixteenthGauge` yields existence and uniqueness of the fixed point `fourPtZero` with
vanishing potential. -/
theorem existsUnique_fixedPt_fourPointStepMap_piecewise :
    (∃! z : FourPointIntervalSpace, fourPointStepMap z = z) ∧
      ∀ z : FourPointIntervalSpace,
        fourPointStepMap z = z → z = fourPtZero ∧ fourPointPotential z = 0 :=
  have h := existsUnique_fixedPt_of_isGeneralizedWeakContraction
    isRectangularBMetric_fourPointIntervalDist isComplete_fourPointIntervalDist
    ⟨isSeqLowerSemicontinuous_fourPointPotential, isAlteringDistanceFun_threeHalvesGauge,
      mapsTo_piecewiseSixteenthGauge, lowerSemicontinuousOn_piecewiseSixteenthGauge,
      fun _ ht ↦ piecewiseSixteenthGauge_eq_zero_iff ht,
      fun x y ↦ fourPointStepMap_contraction_piecewise x y⟩
  ⟨h.1, fun z hz ↦ ⟨fourPointStepMap_eq_self_iff.mp hz, h.2 z hz⟩⟩

end Example39

end Papers.arxiv_2305_11925

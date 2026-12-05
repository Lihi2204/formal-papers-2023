module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bode, Eder L. Sanchez Quiceno,
   "Inner and Partial non-degeneracy of mixed functions", arXiv:2306.02905,
   https://arxiv.org/abs/2306.02905, DOI: https://doi.org/10.2996/kmj48301. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.02905/README.md.
-/

public import Papers.arxiv_2306_02905.PartialNonDegeneracy

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counterexamples and Strictness of Figure 1 Implications

This module formalizes all separating examples and Theorem 1.3 (`\label{teo:examples}`) of Bode
and Sánchez Quiceno, proving under standard Lean axioms that none of the ten forward implications
in Figure 1 is an equivalence, even when restricted to mixed polynomials vanishing and singular at
the origin.

## Main declarations

- `Papers.«arxiv-2306.02905».ex33Poly`, `Papers.«arxiv-2306.02905».ex33Poly_isPND`,
  `Papers.«arxiv-2306.02905».ex33Poly_not_isIND`,
  `Papers.«arxiv-2306.02905».ex33Poly_hasWeaklyIsolatedSingularity`: Example 3.3
  ($f = v\bar{v} - u\bar{u} + \bar{v}u^2$) is `PND` (and hence weakly isolated), yet not `IND`.
- `Papers.«arxiv-2306.02905».ex35Poly`, `Papers.«arxiv-2306.02905».ex35Poly_not_isSIND`,
  `Papers.«arxiv-2306.02905».ex35Poly_not_isSPND`: Example 3.5
  ($f = u^{10} + u^2 v + (v\bar{v})^n + \bar{u}v^{2n-1}$, $n > 1$) is not `SIND`, and in fact is
  not `SPND` for any $n > 1$ (refuting the printed claim via an explicit common zero on
  $(\mathbb{C}^*)^2$ at weight $Q_1 = (2n - 2, 1)$).
- `Papers.«arxiv-2306.02905».spndNotSindPoly`,
  `Papers.«arxiv-2306.02905».spndNotSindPoly_isSPND`,
  `Papers.«arxiv-2306.02905».spndNotSindPoly_not_isSIND`,
  `Papers.«arxiv-2306.02905».spndNotSindPoly_hasIsolatedSingularity`: genuine mixed polynomial
  $f = u^2 + v^2 + \bar{v}^2 + v^3 \bar{v}$ witnessing `IsSPND ∧ ¬ IsSIND` (and hence
  `HasIsolatedSingularity`).
- `Papers.«arxiv-2306.02905».holoNonConvPoly`,
  `Papers.«arxiv-2306.02905».holoNonConvPoly_isSIND`,
  `Papers.«arxiv-2306.02905».holoNonConvPoly_not_isConvenient`: the holomorphic polynomial
  $f = u(u^2 - v^2)$ is `SIND` (and `IND`) yet not convenient.
- `Papers.«arxiv-2306.02905».degIsolatedPoly`,
  `Papers.«arxiv-2306.02905».degIsolatedPoly_hasIsolatedSingularity`,
  `Papers.«arxiv-2306.02905».degIsolatedPoly_not_isPND`: the holomorphic polynomial
  $f = (u - v)^2 + u^4$ has an isolated singularity at the origin yet fails `PND` (and hence
  `SPND`, `IND`, and `SIND`).
- `Papers.«arxiv-2306.02905».theorem_1_3_diagram_irreversible`: Theorem 1.3 showing that all ten
  forward arrows across Figure 1(a) and Figure 1(b) fail to reverse.

## Source correspondence

Corresponds to `NecessaryCond_withoutsemi.tex`
(`arXiv:2306.02905v1`): Example 3.3 (`\label{ex1}`, lines 894–916), Example 3.5 (`\label{ex2}`,
lines 981–1027), and Theorem 1.3 (`\label{teo:examples}`, lines 441–443, proof lines 1057–1067).

## Formalization notes

In `arXiv:2306.02905v1`, Example 3.5 (`\label{ex2}`, lines 981–1027) claims that
$f(u, \bar{u}, v, \bar{v}) = u^{10} + u^2 v + (v\bar{v})^n + \bar{u}v^{2n-1}$ ($n > 1$) is
strongly partially non-degenerate (`SPND`). At line 1024, solving
$(s_{2,f})_{Q_1} = 4|u|^2|v|^2 - |v|^{4n-2} = 0$ yields $|u| = \frac{1}{2}|v|^{2n-2}$ rather than
$\frac{1}{4}|v|^{2n-2}$, so the two summands of $(s_{1,f})_{Q_1}$ have equal modulus
$n|v|^{4n-2}$ and cancel at $u = \frac{1}{2}\bar{v}^{2n}$, where $(s_{3,f})_{Q_1}$ also vanishes
at $v = e^{i\pi/(2(4n-1))}$; `ex35Poly_not_isSPND` proves `¬ IsSPND (ex35Poly n)` for all
`1 < n`. The paper's Theorem 1.3 remains true and is proved unconditionally via `spndNotSindPoly`.
-/

public section

open Filter Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2306_02905

/-! ### Reusable homogeneous-degree, power-derivative, and face-function helpers -/

private theorem pderivU_pow (g : MixedPolynomial) :
    ∀ k : ℕ, pderivU (g ^ k) = MvPolynomial.C (k : ℂ) * g ^ (k - 1) * pderivU g
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pderivU_mul, pderivU_pow g k]
    cases k with
    | zero => simp
    | succ m =>
      have hC : (MvPolynomial.C ((m + 1 + 1 : ℕ) : ℂ) : MixedPolynomial) =
          MvPolynomial.C ((m + 1 : ℕ) : ℂ) + 1 := by push_cast; simp
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hC, pow_succ]; ring

private theorem pderivUbar_pow (g : MixedPolynomial) :
    ∀ k : ℕ, pderivUbar (g ^ k) = MvPolynomial.C (k : ℂ) * g ^ (k - 1) * pderivUbar g
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pderivUbar_mul, pderivUbar_pow g k]
    cases k with
    | zero => simp
    | succ m =>
      have hC : (MvPolynomial.C ((m + 1 + 1 : ℕ) : ℂ) : MixedPolynomial) =
          MvPolynomial.C ((m + 1 : ℕ) : ℂ) + 1 := by push_cast; simp
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hC, pow_succ]; ring

private theorem pderivV_pow (g : MixedPolynomial) :
    ∀ k : ℕ, pderivV (g ^ k) = MvPolynomial.C (k : ℂ) * g ^ (k - 1) * pderivV g
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pderivV_mul, pderivV_pow g k]
    cases k with
    | zero => simp
    | succ m =>
      have hC : (MvPolynomial.C ((m + 1 + 1 : ℕ) : ℂ) : MixedPolynomial) =
          MvPolynomial.C ((m + 1 : ℕ) : ℂ) + 1 := by push_cast; simp
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hC, pow_succ]; ring

private theorem pderivVbar_pow (g : MixedPolynomial) :
    ∀ k : ℕ, pderivVbar (g ^ k) = MvPolynomial.C (k : ℂ) * g ^ (k - 1) * pderivVbar g
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pderivVbar_mul, pderivVbar_pow g k]
    cases k with
    | zero => simp
    | succ m =>
      have hC : (MvPolynomial.C ((m + 1 + 1 : ℕ) : ℂ) : MixedPolynomial) =
          MvPolynomial.C ((m + 1 : ℕ) : ℂ) + 1 := by push_cast; simp
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hC, pow_succ]; ring

private theorem mdeg_X (P : WeightVec) (i : Fin 4) :
    ∀ m ∈ (MvPolynomial.X i : MixedPolynomial).support, monomialRadialDeg P m = varWeight P i := by
  intro m hm
  rw [show (MvPolynomial.X i : MixedPolynomial) = MvPolynomial.monomial (Finsupp.single i 1) 1 by
    rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial],
    MvPolynomial.support_monomial] at hm
  simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hm
  rw [hm, monomialRadialDeg_single, one_mul]

private theorem mdeg_varU (P : WeightVec) :
    ∀ m ∈ varU.support, monomialRadialDeg P m = P.p1 := by
  simpa [varU_def] using mdeg_X P 0

private theorem mdeg_varUbar (P : WeightVec) :
    ∀ m ∈ varUbar.support, monomialRadialDeg P m = P.p1 := by
  simpa [varUbar_def] using mdeg_X P 1

private theorem mdeg_varV (P : WeightVec) :
    ∀ m ∈ varV.support, monomialRadialDeg P m = P.p2 := by
  simpa [varV_def] using mdeg_X P 2

private theorem mdeg_varVbar (P : WeightVec) :
    ∀ m ∈ varVbar.support, monomialRadialDeg P m = P.p2 := by
  simpa [varVbar_def] using mdeg_X P 3

private theorem mdeg_mul {P : WeightVec} {a b : MixedPolynomial} {da db : ℕ}
    (ha : ∀ m ∈ a.support, monomialRadialDeg P m = da)
    (hb : ∀ m ∈ b.support, monomialRadialDeg P m = db) :
    ∀ m ∈ (a * b).support, monomialRadialDeg P m = da + db := fun m hm ↦ by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [← Finset.mem_antidiagonal.mp hx, monomialRadialDeg_add,
    ha x.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)),
    hb x.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))]

private theorem mdeg_pow {P : WeightVec} {a : MixedPolynomial} {da : ℕ}
    (ha : ∀ m ∈ a.support, monomialRadialDeg P m = da) :
    ∀ (k : ℕ), ∀ m ∈ (a ^ k).support, monomialRadialDeg P m = k * da
  | 0 => fun m hm ↦ by
    have h1 : (1 : MixedPolynomial) = MvPolynomial.monomial 0 1 := by simp
    rw [pow_zero, h1, MvPolynomial.support_monomial] at hm
    simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hm
    rw [hm]; simp [monomialRadialDeg_def]
  | k + 1 => fun m hm ↦ by
    rw [pow_succ] at hm
    rw [mdeg_mul (mdeg_pow ha k) ha m hm, Nat.succ_mul]

private theorem mdeg_C_mul {P : WeightVec} (c : ℂ) {a : MixedPolynomial} {d : ℕ}
    (ha : ∀ m ∈ a.support, monomialRadialDeg P m = d) :
    ∀ m ∈ (MvPolynomial.C c * a).support, monomialRadialDeg P m = d := fun m hm ↦ by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm
  exact ha m (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm))

private theorem mdeg_neg {P : WeightVec} {a : MixedPolynomial} {d : ℕ}
    (ha : ∀ m ∈ a.support, monomialRadialDeg P m = d) :
    ∀ m ∈ (-a).support, monomialRadialDeg P m = d := fun m hm ↦ by
  rw [MvPolynomial.mem_support_iff, show (-a).coeff m = -(a.coeff m) by simp, neg_ne_zero] at hm
  exact ha m (MvPolynomial.mem_support_iff.mpr hm)

private theorem mdeg_add {P : WeightVec} {a b : MixedPolynomial} {d : ℕ}
    (ha : ∀ m ∈ a.support, monomialRadialDeg P m = d)
    (hb : ∀ m ∈ b.support, monomialRadialDeg P m = d) :
    ∀ m ∈ (a + b).support, monomialRadialDeg P m = d := fun m hm ↦
  (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (ha m) (hb m)

private theorem mdeg_sub {P : WeightVec} {a b : MixedPolynomial} {d : ℕ}
    (ha : ∀ m ∈ a.support, monomialRadialDeg P m = d)
    (hb : ∀ m ∈ b.support, monomialRadialDeg P m = d) :
    ∀ m ∈ (a - b).support, monomialRadialDeg P m = d := fun m hm ↦ by
  rw [sub_eq_add_neg] at hm
  exact mdeg_add ha (mdeg_neg hb) m hm

private theorem mdeg_gt_add {P : WeightVec} {a b : MixedPolynomial} {d : ℕ}
    (ha : ∀ m ∈ a.support, d < monomialRadialDeg P m)
    (hb : ∀ m ∈ b.support, d < monomialRadialDeg P m) :
    ∀ m ∈ (a + b).support, d < monomialRadialDeg P m := fun m hm ↦
  (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (ha m) (hb m)

private theorem mdeg_gt_sub {P : WeightVec} {a b : MixedPolynomial} {d : ℕ}
    (ha : ∀ m ∈ a.support, d < monomialRadialDeg P m)
    (hb : ∀ m ∈ b.support, d < monomialRadialDeg P m) :
    ∀ m ∈ (a - b).support, d < monomialRadialDeg P m := fun m hm ↦ by
  rw [sub_eq_add_neg] at hm
  exact mdeg_gt_add ha (fun m hm' ↦ by
    rw [MvPolynomial.mem_support_iff, show (-b).coeff m = -(b.coeff m) by simp, neg_ne_zero] at hm'
    exact hb m (MvPolynomial.mem_support_iff.mpr hm')) m hm

private theorem mdeg_cast {P : WeightVec} {a : MixedPolynomial} {d d' : ℕ}
    (ha : ∀ m ∈ a.support, monomialRadialDeg P m = d) (heq : d = d') :
    ∀ m ∈ a.support, monomialRadialDeg P m = d' := fun m hm ↦ (ha m hm).trans heq

private theorem mdeg_gt_of_eq {P : WeightVec} {a : MixedPolynomial} {d d' : ℕ}
    (ha : ∀ m ∈ a.support, monomialRadialDeg P m = d') (hlt : d < d') :
    ∀ m ∈ a.support, d < monomialRadialDeg P m := fun m hm ↦ by rw [ha m hm]; exact hlt

private theorem faceFunction_eq_of_homog_tail' {P : WeightVec} {f a b : MixedPolynomial} {d : ℕ}
    (hfab : f = a + b) (ha0 : a ≠ 0)
    (ha : ∀ m ∈ a.support, monomialRadialDeg P m = d)
    (hb : ∀ m ∈ b.support, d < monomialRadialDeg P m) :
    faceFunction P f = a := by
  have hmem : ∀ m ∈ f.support, d ≤ monomialRadialDeg P m := fun m hm ↦ by
    rw [hfab] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hma | hmb
    · exact (ha m hma).ge
    · exact (hb m hmb).le
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr ha0
  have hbm₀ : b.coeff m₀ = 0 := by
    by_contra hne
    have := hb m₀ (MvPolynomial.mem_support_iff.mpr hne); have := ha m₀ hm₀; omega
  have hm₀_f : m₀ ∈ f.support := by
    rw [MvPolynomial.mem_support_iff, hfab, show (a + b).coeff m₀ = a.coeff m₀ + b.coeff m₀ by simp,
      hbm₀, add_zero]
    exact MvPolynomial.mem_support_iff.mp hm₀
  have hmin : minRadialDegNat P f = d := by
    have hle : minRadialDegNat P f ≤ d := by
      have := minRadialDegNat_le_of_mem_radialSupport
        (mem_radialSupport_iff.mpr ⟨m₀, hm₀_f, rfl⟩) (P := P)
      rwa [← monomialRadialDeg_def, ha m₀ hm₀] at this
    have hge : d ≤ minRadialDegNat P f := by
      obtain ⟨w, hw⟩ :=
        (faceSupport_nonempty_iff (P := P)).mpr (MvPolynomial.support_nonempty.mp ⟨m₀, hm₀_f⟩)
      obtain ⟨hw_rs, hw_wt⟩ := mem_faceSupport_iff.mp hw
      obtain ⟨m, hm, rfl⟩ := mem_radialSupport_iff.mp hw_rs
      rw [← hw_wt, ← monomialRadialDeg_def]; exact hmem m hm
    omega
  ext m; rw [coeff_faceFunction, hmin, hfab, show (a + b).coeff m = a.coeff m + b.coeff m by simp]
  by_cases hmd : monomialRadialDeg P m = d
  · have hbm : b.coeff m = 0 := by
      by_contra hne; have := hb m (MvPolynomial.mem_support_iff.mpr hne); omega
    simp [hmd, hbm]
  · have ham : a.coeff m = 0 := by
      by_contra hne; exact hmd (ha m (MvPolynomial.mem_support_iff.mpr hne))
    simp [hmd, ham]

private theorem ne_zero_of_eval_ne_zero {a : MixedPolynomial} {z : C2} (h : evalMixed a z ≠ 0) :
    a ≠ 0 := fun h0 ↦ h (by rw [h0, evalMixed_zero])

private theorem faceFunction_eq_self_of_homog {P : WeightVec} {a : MixedPolynomial} {d : ℕ}
    (ha0 : a ≠ 0) (ha : ∀ m ∈ a.support, monomialRadialDeg P m = d) :
    faceFunction P a = a :=
  faceFunction_eq_of_homog_tail' (b := 0) (add_zero a).symm ha0 ha (by simp)

private theorem firstWeight_faceFunction_eq_of_mem_and_left {f : MixedPolynomial} {P : WeightVec}
    (hmem : P.toPrim ∈ oneFaceWeights f)
    (hleft : ∀ w ∈ radialSupport f, w.1 = 0 → w ∈ faceSupport P f)
    (hevx0 : (extremeVertexLeft f).1 = 0) :
    faceFunction (firstWeight f) f = faceFunction P f := by
  have hle : P.slope ≤ (firstWeight f).slope := by
    rw [← P.slope_toPrim]; exact slope_le_firstWeight_of_mem hmem
  have hge : (firstWeight f).slope ≤ P.slope := by
    by_contra hlt
    have hlt' : P.slope < (firstWeight f).slope := lt_of_not_ge hlt
    have hfw_mem := firstWeight_mem_of_ne_nil (List.ne_nil_of_mem hmem)
    have hfw_card := ((isOneFaceWeight_def _ _).mp (mem_oneFaceWeights_iff.mp hfw_mem)).2
    obtain ⟨w₁, hw₁, w₂, hw₂, h1, h2, hmul⟩ :=
      exists_ordered_pair_of_two_le_card_faceSupport hfw_card
    have hw₁_rs : w₁ ∈ radialSupport f := (mem_faceSupport_iff.mp hw₁).1
    have hw₂_rs : w₂ ∈ radialSupport f := (mem_faceSupport_iff.mp hw₂).1
    have hfne : f ≠ 0 := radialSupport_nonempty_iff.mp ⟨w₁, hw₁_rs⟩
    have hwL_rs : extremeVertexLeft f ∈ radialSupport f := extremeVertexLeft_mem hfne
    have hwL_mem := extremeVertexLeft_mem_faceSupport_firstWeight hfne
    have hP_le : radialWeight P (extremeVertexLeft f) ≤ radialWeight P w₂ :=
      (mem_faceSupport_iff_forall_le.mp (hleft _ hwL_rs hevx0)).2 w₂ hw₂_rs
    have heq_wL : radialWeight (firstWeight f) (extremeVertexLeft f) =
        radialWeight (firstWeight f) w₂ :=
      (mem_faceSupport_iff.mp hwL_mem).2.trans (mem_faceSupport_iff.mp hw₂).2.symm
    have hltL : (extremeVertexLeft f).1 < w₂.1 := by omega
    have hle_y : w₂.2 ≤ (extremeVertexLeft f).2 := by
      simp only [radialWeight_def] at heq_wL
      have hp1 := (firstWeight f).hp1; have hp2 := (firstWeight f).hp2; nlinarith
    have hmulL : (firstWeight f).p1 * (w₂.1 - (extremeVertexLeft f).1) =
        (firstWeight f).p2 * ((extremeVertexLeft f).2 - w₂.2) := by
      simp only [radialWeight_def] at heq_wL; zify [hltL.le, hle_y] at heq_wL ⊢; linarith
    have hP := WeightVec.slope_lt_iff.mp hlt'
    have h1p : 0 < w₂.1 - (extremeVertexLeft f).1 := by omega
    have hmul_lt : (firstWeight f).p2 * (P.p1 * (w₂.1 - (extremeVertexLeft f).1)) <
        (firstWeight f).p2 * (P.p2 * ((extremeVertexLeft f).2 - w₂.2)) := by
      calc (firstWeight f).p2 * (P.p1 * (w₂.1 - (extremeVertexLeft f).1))
          = P.p1 * (firstWeight f).p2 * (w₂.1 - (extremeVertexLeft f).1) := by ring
        _ < (firstWeight f).p1 * P.p2 * (w₂.1 - (extremeVertexLeft f).1) :=
            Nat.mul_lt_mul_of_pos_right hP h1p
        _ = P.p2 * ((firstWeight f).p1 * (w₂.1 - (extremeVertexLeft f).1)) := by ring
        _ = P.p2 * ((firstWeight f).p2 * ((extremeVertexLeft f).2 - w₂.2)) := by rw [hmulL]
        _ = (firstWeight f).p2 * (P.p2 * ((extremeVertexLeft f).2 - w₂.2)) := by ring
    have hsub := Nat.lt_of_mul_lt_mul_left hmul_lt
    simp only [radialWeight_def] at hP_le
    zify [hltL.le, hle_y] at hsub hP_le; linarith
  exact faceFunction_eq_of_slope_eq (le_antisymm hge hle) f

private theorem exists_mul_not_mem_singularSet_of_isSIND {f : MixedPolynomial} (h : IsSIND f) :
    ∀ z : C2, z 1 ≠ 0 → z ∉ singularSet (faceFunction (firstWeight f) f) :=
  fun z hz1 hzS ↦ Set.eq_empty_iff_forall_notMem.mp
    (isSIND_iff_effectiveWeights.mp h).1 z ⟨hzS, hz1⟩

/-! ### Example 3.3: `PND` (and weakly isolated) does not imply `IND` -/

/-- Example 3.3 (`\label{ex1}`, line 895): $f(u, \bar{u}, v, \bar{v}) = v\bar{v} - u\bar{u} +
\bar{v} u^2$. -/
noncomputable def ex33Poly : MixedPolynomial :=
  varV * varVbar - varU * varUbar + varVbar * varU ^ 2

theorem ex33Poly_def :
    ex33Poly = varV * varVbar - varU * varUbar + varVbar * varU ^ 2 := by rfl

theorem ex33Poly_eval_zero : evalMixed ex33Poly 0 = 0 := by
  simp [ex33Poly_def]

theorem ex33Poly_zero_mem_singularSet : (0 : C2) ∈ singularSet ex33Poly := by
  rw [mem_singularSet_iff_norm_sq]; simp [ex33Poly_def, sq]

/-- The Newton boundary of Example 3.3 has a single compact 1-face at $P = (1, 1)$ with face
function $f_P = v\bar{v} - u\bar{u}$, which is real-valued and hence singular everywhere, so
`ex33Poly` is not inner Newton non-degenerate. -/
theorem ex33Poly_not_isIND : ¬ IsIND ex33Poly := by
  intro hind
  let P11 : WeightVec := mkWeightVec 1 1
  have hP1 : P11.p1 = 1 := mkWeightVec_p1 1 1 (by decide) (by decide)
  have hP2 : P11.p2 = 1 := mkWeightVec_p2 1 1 (by decide) (by decide)
  have h11 : faceFunction P11 ex33Poly = varV * varVbar - varU * varUbar := by
    refine faceFunction_eq_of_homog_tail' (P := P11) (b := varVbar * varU ^ 2) (d := 2)
      rfl (ne_zero_of_eval_ne_zero (z := mkC2 0 1) (by simp))
      (mdeg_sub (mdeg_cast (mdeg_mul (mdeg_varV P11) (mdeg_varVbar P11)) (by omega))
        (mdeg_cast (mdeg_mul (mdeg_varU P11) (mdeg_varUbar P11)) (by omega)))
      (mdeg_gt_of_eq (mdeg_mul (mdeg_varVbar P11) (mdeg_pow (mdeg_varU P11) 2)) (by omega))
  have hvv : varV * varVbar =
      MvPolynomial.monomial (Finsupp.single 2 1 + Finsupp.single 3 1) (1 : ℂ) := by
    rw [varV_def, varVbar_def, ← pow_one (MvPolynomial.X 2), ← pow_one (MvPolynomial.X 3),
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
  have huu : varU * varUbar =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ℂ) := by
    rw [varU_def, varUbar_def, ← pow_one (MvPolynomial.X 0), ← pow_one (MvPolynomial.X 1),
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
  have hne : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1 ≠
      Finsupp.single 2 1 + Finsupp.single 3 1 := fun h ↦ by
    simpa using Finsupp.ext_iff.mp h 0
  have hcard : 2 ≤ (faceSupport P11 ex33Poly).card := by
    have hw02 : (0, 2) ∈ faceSupport P11 ex33Poly := by
      rw [← radialSupport_faceFunction, h11, mem_radialSupport_iff]
      set m02 : Fin 4 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 3 1
      refine ⟨m02, ?_, by ext <;> simp [m02]⟩
      rw [MvPolynomial.mem_support_iff,
        show (varV * varVbar - varU * varUbar).coeff m02 =
          (varV * varVbar).coeff m02 - (varU * varUbar).coeff m02 by simp,
        hvv, huu, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      simp [m02, hne]
    have hw20 : (2, 0) ∈ faceSupport P11 ex33Poly := by
      rw [← radialSupport_faceFunction, h11, mem_radialSupport_iff]
      set m20 : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
      refine ⟨m20, ?_, by ext <;> simp [m20]⟩
      rw [MvPolynomial.mem_support_iff,
        show (varV * varVbar - varU * varUbar).coeff m20 =
          (varV * varVbar).coeff m20 - (varU * varUbar).coeff m20 by simp,
        hvv, huu, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      simp [m20, hne.symm]
    exact Finset.one_lt_card.mpr ⟨(0, 2), hw02, (2, 0), hw20, by decide⟩
  have hmem : P11 ∈ oneFaceWeights ex33Poly :=
    mem_oneFaceWeights_iff.mpr ((isOneFaceWeight_def _ _).mpr
      ⟨(WeightVec.isPrimitive_def _).mpr (by simp [P11]), hcard⟩)
  have hnd := (isIND_iff_effectiveWeights.mp hind).2.2 P11
    (lastWeight_slope_le_of_mem hmem) (slope_le_firstWeight_of_mem hmem)
  rw [isFaceND_def, h11, Set.eq_empty_iff_forall_notMem] at hnd
  refine hnd (mkC2 1 1) ⟨⟨by simp [mem_zeroSet_iff], ?_⟩, by simp [mem_torusC2_iff]⟩
  rw [mem_singularSet_iff_norm_sq]; simp

/-- Example 3.3 (`\label{ex1}`, lines 894–916) is partially Newton non-degenerate (`IsPND`). -/
theorem ex33Poly_isPND : IsPND ex33Poly := by
  have hs1 : s1 ex33Poly =
      -varUbar ^ 3 + MvPolynomial.C 2 * (varU * varVbar ^ 2) +
        MvPolynomial.C 2 * (varU * varUbar ^ 2 * varVbar) := by
    apply evalMixed_injective; funext z
    simp [s1_def, ex33Poly_def, sq, evalMixed_def]; ring
  have hs2 : s2 ex33Poly =
      -(MvPolynomial.C 2 * (varU ^ 2 * varVbar + varUbar ^ 2 * varV)) +
        MvPolynomial.C 4 * (varU * varUbar * varV * varVbar) := by
    apply evalMixed_injective; funext z
    simp [s2_def, ex33Poly_def, sq, evalMixed_def]; ring
  have hru : restrictUZero ex33Poly = varV * varVbar := by
    apply evalMixed_injective; funext z; simp [ex33Poly_def, sq]
  have hrv : restrictVZero ex33Poly = -(varU * varUbar) := by
    apply evalMixed_injective; funext z; simp [ex33Poly_def, sq]
  rw [isPND_def]; intro P
  have hdu := mdeg_varU P; have hdub := mdeg_varUbar P
  have hdv := mdeg_varV P; have hdvb := mdeg_varVbar P
  have hp1 := P.hp1; have hp2 := P.hp2
  refine ⟨⟨Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzT, _, _, _, hf0⟩ ↦ ?_,
      Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzT, _, _, _, hf0⟩ ↦ ?_⟩,
    Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzT, h1, h2, _, _⟩ ↦ ?_⟩
  · have hff : faceFunction P (restrictUZero ex33Poly) = varV * varVbar := by
      rw [hru]
      exact faceFunction_eq_self_of_homog (d := P.p2 + P.p2)
        (ne_zero_of_eval_ne_zero (z := mkC2 0 1) (by simp)) (mdeg_mul hdv hdvb)
    rw [hff] at hf0; simp [(mem_torusC2_iff.mp hzT).2] at hf0
  · have hff : faceFunction P (restrictVZero ex33Poly) = -(varU * varUbar) := by
      rw [hrv]
      exact faceFunction_eq_self_of_homog (d := P.p1 + P.p1)
        (ne_zero_of_eval_ne_zero (z := mkC2 1 0) (by simp)) (mdeg_neg (mdeg_mul hdu hdub))
    rw [hff] at hf0; simp [(mem_torusC2_iff.mp hzT).1] at hf0
  · obtain ⟨hz0, hz1⟩ := mem_torusC2_iff.mp hzT
    have hd_ub3 := mdeg_neg (mdeg_pow hdub 3)
    have hd_uvb2 := mdeg_C_mul 2 (mdeg_mul hdu (mdeg_pow hdvb 2))
    have hd_tail1 := mdeg_cast (mdeg_C_mul 2 (mdeg_mul (mdeg_mul hdu (mdeg_pow hdub 2)) hdvb))
      (by omega : P.p1 + 2 * P.p1 + P.p2 = 3 * P.p1 + P.p2)
    rcases lt_trichotomy P.p1 P.p2 with hlt | heq | hgt
    · have hff1 : faceFunction P (s1 ex33Poly) = -varUbar ^ 3 :=
        faceFunction_eq_of_homog_tail' (d := 3 * P.p1) (by rw [hs1, add_assoc])
          (ne_zero_of_eval_ne_zero (z := mkC2 1 0) (by simp)) hd_ub3
          (mdeg_gt_add (mdeg_gt_of_eq hd_uvb2 (by omega)) (mdeg_gt_of_eq hd_tail1 (by omega)))
      rw [hff1] at h1; simp [hz0] at h1
    · have hff1 : faceFunction P (s1 ex33Poly) =
          -varUbar ^ 3 + MvPolynomial.C 2 * (varU * varVbar ^ 2) :=
        faceFunction_eq_of_homog_tail' (d := 3 * P.p1) hs1
          (ne_zero_of_eval_ne_zero (z := mkC2 1 1) (by simp; norm_num))
          (mdeg_add hd_ub3 (mdeg_cast hd_uvb2 (by omega)))
          (mdeg_gt_of_eq hd_tail1 (by omega))
      have hff2 : faceFunction P (s2 ex33Poly) =
          -(MvPolynomial.C 2 * (varU ^ 2 * varVbar + varUbar ^ 2 * varV)) :=
        faceFunction_eq_of_homog_tail' (d := 2 * P.p1 + P.p2) hs2
          (ne_zero_of_eval_ne_zero (z := mkC2 1 1) (by simp))
          (mdeg_neg (mdeg_C_mul 2 (mdeg_add (mdeg_mul (mdeg_pow hdu 2) hdvb)
            (mdeg_mul (mdeg_pow hdub 2) hdv))))
          (mdeg_gt_of_eq (mdeg_C_mul 4 (mdeg_mul (mdeg_mul (mdeg_mul hdu hdub) hdv) hdvb))
            (by omega))
      rw [hff1] at h1; rw [hff2] at h2
      simp only [evalMixed_add, evalMixed_neg, evalMixed_mul, evalMixed_pow, evalMixed_C,
        evalMixed_varU, evalMixed_varUbar, evalMixed_varV, evalMixed_varVbar] at h1 h2
      set w : ℂ := z 0 ^ 2 * conj (z 1)
      have hw_im : w + conj w = 0 := by
        have h2' : (2 : ℂ) * (w + conj w) = 0 := by
          have : -(2 * (z 0 ^ 2 * conj (z 1) + conj (z 0) ^ 2 * z 1)) = 0 := h2
          simp only [w, map_mul, map_pow, starRingEnd_self_apply]
          linear_combination -this
        exact (mul_eq_zero.mp h2').resolve_left (by norm_num)
      have hw_sq_neg : (w ^ 2).re ≤ 0 := by
        have hre : w.re = 0 := by
          have := congrArg Complex.re hw_im; simp at this; linarith
        simp [sq, Complex.mul_re, hre]; nlinarith [sq_nonneg w.im]
      have h2w2 : 2 * w ^ 2 = (z 0 * conj (z 0)) ^ 3 := by
        have h1' : 2 * (z 0 * conj (z 1) ^ 2) = conj (z 0) ^ 3 := by linear_combination h1
        calc 2 * w ^ 2 = z 0 ^ 3 * (2 * (z 0 * conj (z 1) ^ 2)) := by simp only [w]; ring
          _ = z 0 ^ 3 * conj (z 0) ^ 3 := by rw [h1']
          _ = (z 0 * conj (z 0)) ^ 3 := by ring
      have hpos : 0 < ((z 0 * conj (z 0)) ^ 3).re := by
        have hmul : z 0 * conj (z 0) = ((‖z 0‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hmul, ← Complex.ofReal_pow, Complex.ofReal_re]
        exact pow_pos (pow_pos (norm_pos_iff.mpr hz0) 2) 3
      have hle0 : ((z 0 * conj (z 0)) ^ 3).re ≤ 0 := by
        rw [← h2w2]; simp [Complex.mul_re]; linarith
      linarith
    · have hff1 : faceFunction P (s1 ex33Poly) = MvPolynomial.C 2 * (varU * varVbar ^ 2) :=
        faceFunction_eq_of_homog_tail' (d := P.p1 + 2 * P.p2)
          (by rw [hs1]; ring)
          (ne_zero_of_eval_ne_zero (z := mkC2 1 1) (by simp)) hd_uvb2
          (mdeg_gt_add (mdeg_gt_of_eq hd_ub3 (by omega)) (mdeg_gt_of_eq hd_tail1 (by omega)))
      rw [hff1] at h1; simp [hz0, hz1] at h1

theorem ex33Poly_hasWeaklyIsolatedSingularity : HasWeaklyIsolatedSingularity ex33Poly :=
  hasWeaklyIsolatedSingularity_of_isPND ex33Poly_isPND ex33Poly_eval_zero
    ex33Poly_zero_mem_singularSet

/-! ### Example 3.5 (and Erratum 2): `ex35Poly n` is neither `SIND` nor `SPND` for all `n > 1` -/

/-- Example 3.5 (`\label{ex2}`, line 982): $f_n(u, \bar{u}, v, \bar{v}) = u^{10} + u^2 v +
(v\bar{v})^n + \bar{u} v^{2n-1}$. -/
noncomputable def ex35Poly (n : ℕ) : MixedPolynomial :=
  varU ^ 10 + varU ^ 2 * varV + (varV * varVbar) ^ n + varUbar * varV ^ (2 * n - 1)

theorem ex35Poly_def (n : ℕ) :
    ex35Poly n =
      varU ^ 10 + varU ^ 2 * varV + (varV * varVbar) ^ n + varUbar * varV ^ (2 * n - 1) := by rfl

theorem ex35Poly_eval_zero {n : ℕ} (hn : 1 < n) : evalMixed (ex35Poly n) 0 = 0 := by
  have hn0 : n ≠ 0 := by omega
  have h2n : 2 * n - 1 ≠ 0 := by omega
  simp [ex35Poly_def, zero_pow hn0, zero_pow h2n]

theorem ex35Poly_zero_mem_singularSet {n : ℕ} (hn : 1 < n) :
    (0 : C2) ∈ singularSet (ex35Poly n) := by
  have hn1 : n - 1 ≠ 0 := by omega
  have h2n1 : 2 * n - 1 ≠ 0 := by omega
  have h2n2 : 2 * n - 1 - 1 ≠ 0 := by omega
  rw [mem_singularSet_iff_norm_sq]
  simp [ex35Poly_def, pderivU_pow, pderivUbar_pow, pderivV_pow, pderivVbar_pow,
    zero_pow hn1, zero_pow h2n1, zero_pow h2n2]

/-- Example 3.5 is not strongly inner non-degenerate for any `n > 1`: its steepest compact 1-face
$f_{P_1} = u^2 v + (v\bar{v})^n$ at $P_1 = (2n - 1, 2)$ is singular at $(0, 1)$. -/
theorem ex35Poly_not_isSIND {n : ℕ} (hn : 1 < n) : ¬ IsSIND (ex35Poly n) := by
  intro hsind
  let P1 : WeightVec := mkWeightVec (2 * n - 1) 2 (by omega) (by decide)
  have hP1 : P1.p1 = 2 * n - 1 := mkWeightVec_p1 (2 * n - 1) 2 (by omega) (by decide)
  have hP2 : P1.p2 = 2 := mkWeightVec_p2 (2 * n - 1) 2 (by omega) (by decide)
  have hdu : ∀ m ∈ varU.support, monomialRadialDeg P1 m = 2 * n - 1 :=
    mdeg_cast (mdeg_varU P1) hP1
  have hdub : ∀ m ∈ varUbar.support, monomialRadialDeg P1 m = 2 * n - 1 :=
    mdeg_cast (mdeg_varUbar P1) hP1
  have hdv : ∀ m ∈ varV.support, monomialRadialDeg P1 m = 2 := mdeg_cast (mdeg_varV P1) hP2
  have hdvb : ∀ m ∈ varVbar.support, monomialRadialDeg P1 m = 2 := mdeg_cast (mdeg_varVbar P1) hP2
  have hvv : ∀ m ∈ ((varV * varVbar) ^ n).support, monomialRadialDeg P1 m = 4 * n :=
    mdeg_cast (mdeg_pow (mdeg_mul hdv hdvb) n) (by omega)
  have hu2v : ∀ m ∈ (varU ^ 2 * varV).support, monomialRadialDeg P1 m = 4 * n :=
    mdeg_cast (mdeg_mul (mdeg_pow hdu 2) hdv) (by omega)
  have hff1 : faceFunction P1 (ex35Poly n) = varU ^ 2 * varV + (varV * varVbar) ^ n :=
    faceFunction_eq_of_homog_tail' (d := 4 * n)
      (by simp only [ex35Poly_def]; ring)
      (ne_zero_of_eval_ne_zero (z := mkC2 0 1) (by simp))
      (mdeg_add hu2v hvv)
      (mdeg_gt_add (mdeg_gt_of_eq (mdeg_pow hdu 10) (by omega))
        (mdeg_gt_of_eq (mdeg_mul hdub (mdeg_pow hdv (2 * n - 1))) (by omega)))
  have h1m : varU ^ 2 * varV =
      MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 2 1) (1 : ℂ) := by
    rw [varU_def, varV_def, ← pow_one (MvPolynomial.X 2), MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
  have h2m : (varV * varVbar) ^ n =
      MvPolynomial.monomial (Finsupp.single 2 n + Finsupp.single 3 n) (1 : ℂ) := by
    rw [mul_pow, varV_def, varVbar_def, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
  have hne : Finsupp.single (2 : Fin 4) n + Finsupp.single 3 n ≠
      Finsupp.single 0 2 + Finsupp.single 2 1 := fun h ↦ by
    simpa using Finsupp.ext_iff.mp h 0
  have hm1 : (2, 1) ∈ faceSupport P1 (ex35Poly n) := by
    rw [← radialSupport_faceFunction, hff1, mem_radialSupport_iff]
    set m1 : Fin 4 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 2 1
    refine ⟨m1, ?_, by ext <;> simp [m1]⟩
    rw [MvPolynomial.mem_support_iff,
      show (varU ^ 2 * varV + (varV * varVbar) ^ n).coeff m1 =
        (varU ^ 2 * varV).coeff m1 + ((varV * varVbar) ^ n).coeff m1 by simp,
      h1m, h2m, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    simp [m1, hne]
  have hm2 : (0, 2 * n) ∈ faceSupport P1 (ex35Poly n) := by
    rw [← radialSupport_faceFunction, hff1, mem_radialSupport_iff]
    set m2 : Fin 4 →₀ ℕ := Finsupp.single 2 n + Finsupp.single 3 n
    refine ⟨m2, ?_, by ext <;> simp [m2]; omega⟩
    rw [MvPolynomial.mem_support_iff,
      show (varU ^ 2 * varV + (varV * varVbar) ^ n).coeff m2 =
        (varU ^ 2 * varV).coeff m2 + ((varV * varVbar) ^ n).coeff m2 by simp,
      h1m, h2m, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    simp [m2, hne.symm]
  have hcard : 2 ≤ (faceSupport P1 (ex35Poly n)).card :=
    Finset.one_lt_card.mpr ⟨(2, 1), hm1, (0, 2 * n), hm2, by simp⟩
  have hmem_P1 : P1.toPrim ∈ oneFaceWeights (ex35Poly n) :=
    mem_oneFaceWeights_iff.mpr ((isOneFaceWeight_def _ _).mpr
      ⟨P1.isPrimitive_toPrim, by rwa [faceSupport_toPrim]⟩)
  have hleft : ∀ w ∈ radialSupport (ex35Poly n), w.1 = 0 → w ∈ faceSupport P1 (ex35Poly n) := by
    intro w hw hw0
    obtain ⟨m, hm, rfl⟩ := mem_radialSupport_iff.mp hw
    have hdeg_ex : ∀ m' ∈ (ex35Poly n).support,
        (radialExp m').1 = 0 → monomialRadialDeg P1 m' = 4 * n := fun m' hm' h0 ↦ by
      rw [ex35Poly_def] at hm'
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm') with h123 | h4
      · rcases Finset.mem_union.mp (MvPolynomial.support_add h123) with h12 | h3
        · rcases Finset.mem_union.mp (MvPolynomial.support_add h12) with h1 | h2
          · exfalso
            have h10 : varU ^ 10 = MvPolynomial.monomial (Finsupp.single 0 10) (1 : ℂ) := by
              rw [varU_def, MvPolynomial.X_pow_eq_monomial]
            rw [h10, MvPolynomial.support_monomial] at h1
            simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at h1
            rw [h1] at h0; simp at h0
          · exfalso
            rw [h1m, MvPolynomial.support_monomial] at h2
            simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at h2
            rw [h2] at h0; simp at h0
        · exact hvv m' h3
      · exfalso
        have h4m : varUbar * varV ^ (2 * n - 1) =
            MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 2 (2 * n - 1)) (1 : ℂ) := by
          rw [varUbar_def, varV_def, ← pow_one (MvPolynomial.X 1), MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
        rw [h4m, MvPolynomial.support_monomial] at h4
        simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at h4
        rw [h4] at h0; simp at h0
    have hmin_eq : minRadialDegNat P1 (ex35Poly n) = 4 * n := by
      have := (mem_faceSupport_iff.mp hm2).2
      rw [radialWeight_def, hP2] at this; omega
    exact mem_faceSupport_iff.mpr ⟨hw, by rw [← monomialRadialDeg_def, hdeg_ex m hm hw0, hmin_eq]⟩
  have hevx0 : (extremeVertexLeft (ex35Poly n)).1 = 0 := by
    rcases extremeVertexLeft_le (mem_faceSupport_iff.mp hm2).1 with h | ⟨h, _⟩ <;> omega
  have hfw_eq := firstWeight_faceFunction_eq_of_mem_and_left hmem_P1 hleft hevx0
  have hno := exists_mul_not_mem_singularSet_of_isSIND hsind (mkC2 0 1) (by simp)
  apply hno; rw [hfw_eq, hff1, mem_singularSet_iff_norm_sq]
  simp [pderivU_pow, pderivUbar_pow, pderivV_pow, pderivVbar_pow, sq]

/-- Erratum 2 (`arXiv:2306.02905v1`, Example 3.5, lines 981–1027): for every $n > 1$, the printed
polynomial `ex35Poly n` is **not** strongly partially non-degenerate (`¬ IsSPND`). At weight
$Q_1 = (2n - 2, 1)$, the point $v = e^{i\pi/(2(4n-1))}$, $u = \frac{1}{2}\bar{v}^{2n}$ lies in
$(\mathbb{C}^*)^2$ and simultaneously annihilates $(s_{1,f})_{Q_1}$, $(s_{2,f})_{Q_1}$, and
$(s_{3,f})_{Q_1}$. -/
theorem ex35Poly_not_isSPND {n : ℕ} (hn : 1 < n) : ¬ IsSPND (ex35Poly n) := by
  intro hspnd
  let Q1 : WeightVec := mkWeightVec (2 * n - 2) 1 (by omega) (by decide)
  have hQ1 : Q1.p1 = 2 * n - 2 := mkWeightVec_p1 (2 * n - 2) 1 (by omega) (by decide)
  have hQ2 : Q1.p2 = 1 := mkWeightVec_p2 (2 * n - 2) 1 (by omega) (by decide)
  have hdu : ∀ m ∈ varU.support, monomialRadialDeg Q1 m = 2 * n - 2 :=
    mdeg_cast (mdeg_varU Q1) hQ1
  have hdub : ∀ m ∈ varUbar.support, monomialRadialDeg Q1 m = 2 * n - 2 :=
    mdeg_cast (mdeg_varUbar Q1) hQ1
  have hdv : ∀ m ∈ varV.support, monomialRadialDeg Q1 m = 1 := mdeg_cast (mdeg_varV Q1) hQ2
  have hdvb : ∀ m ∈ varVbar.support, monomialRadialDeg Q1 m = 1 := mdeg_cast (mdeg_varVbar Q1) hQ2
  have hpU : pderivU (ex35Poly n) =
      MvPolynomial.C 10 * varU ^ 9 + MvPolynomial.C 2 * (varU * varV) := by
    apply evalMixed_injective; funext w
    simp [ex35Poly_def, pderivU_pow]; ring
  have hpUb : pderivUbar (ex35Poly n) = varV ^ (2 * n - 1) := by
    apply evalMixed_injective; funext w
    simp [ex35Poly_def, pderivUbar_pow]
  have hpV : pderivV (ex35Poly n) =
      varU ^ 2 + MvPolynomial.C (n : ℂ) * (varV ^ (n - 1) * varVbar ^ n) +
        MvPolynomial.C ((2 * n - 1 : ℕ) : ℂ) * (varUbar * varV ^ (2 * n - 2)) := by
    apply evalMixed_injective; funext w
    have hsub : 2 * n - 1 - 1 = 2 * n - 2 := by omega
    simp only [ex35Poly_def, pderivV_add, pderivV_mul, pderivV_pow, pderivV_varU, pderivV_varUbar,
      pderivV_varV, pderivV_varVbar, evalMixed_add, evalMixed_mul, evalMixed_pow, evalMixed_C,
      evalMixed_varU, evalMixed_varUbar, evalMixed_varV, evalMixed_varVbar, mul_zero, zero_mul,
      add_zero, zero_add, mul_one, hsub, mul_pow]
    have hv : conj (w 1) ^ (n - 1) * conj (w 1) = conj (w 1) ^ n := by
      rw [← pow_succ]; congr 1; omega
    rw [← hv]; ring
  have hpVb : pderivVbar (ex35Poly n) =
      MvPolynomial.C (n : ℂ) * (varV ^ n * varVbar ^ (n - 1)) := by
    apply evalMixed_injective; funext w
    simp only [ex35Poly_def, pderivVbar_add, pderivVbar_mul, pderivVbar_pow, pderivVbar_varU,
      pderivVbar_varUbar, pderivVbar_varV, pderivVbar_varVbar, evalMixed_mul, evalMixed_pow,
      evalMixed_C, evalMixed_varV, evalMixed_varVbar, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, mul_pow]
    have hv : w 1 ^ (n - 1) * w 1 = w 1 ^ n := by rw [← pow_succ]; congr 1; omega
    rw [← hv]; ring
  have hcn : (starRingEnd ℂ) (n : ℂ) = (n : ℂ) := by simp
  have hc2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  have hc10 : (starRingEnd ℂ) (10 : ℂ) = 10 := map_ofNat (starRingEnd ℂ) 10
  have hc2n1 : (starRingEnd ℂ) ((2 * n - 1 : ℕ) : ℂ) = ((2 * n - 1 : ℕ) : ℂ) := by simp
  set s1Main : MixedPolynomial :=
    MvPolynomial.C (2 * n : ℂ) * (varU * varV ^ n * varVbar ^ n) -
      MvPolynomial.C (n : ℂ) * (varV ^ (n - 1) * varVbar ^ (3 * n - 1))
  set s1Tail : MixedPolynomial :=
    MvPolynomial.C (10 * n : ℂ) * (varU ^ 9 * varV ^ (n - 1) * varVbar ^ n) -
      varU ^ 2 * varVbar ^ (2 * n - 1) -
      MvPolynomial.C ((2 * n - 1 : ℕ) : ℂ) *
        (varUbar * varV ^ (2 * n - 2) * varVbar ^ (2 * n - 1))
  have hs1_eq : s1 (ex35Poly n) = s1Main + s1Tail := by
    apply evalMixed_injective; funext w
    rw [s1_def, hpU, hpUb, hpV, hpVb]
    have h1 : n + (2 * n - 1) = 3 * n - 1 := by omega
    have h2 : (n - 1) + 1 = n := by omega
    simp only [s1Main, s1Tail, evalMixed_add, evalMixed_sub, evalMixed_mul, evalMixed_pow,
      evalMixed_C, evalMixed_conjMixed, evalMixed_varU, evalMixed_varUbar, evalMixed_varV,
      evalMixed_varVbar, map_mul, map_pow, starRingEnd_self_apply, hcn]
    have hv1 : w 1 ^ (n - 1) * w 1 = w 1 ^ n := by rw [← pow_succ, h2]
    have hv2 : conj (w 1) ^ (2 * n - 1) * conj (w 1) ^ n = conj (w 1) ^ (3 * n - 1) := by
      rw [← pow_add, add_comm, h1]
    calc (10 * w 0 ^ 9 + 2 * (w 0 * w 1)) * (↑n * (conj (w 1) ^ n * w 1 ^ (n - 1))) -
          conj (w 1) ^ (2 * n - 1) *
            (w 0 ^ 2 + ↑n * (w 1 ^ (n - 1) * conj (w 1) ^ n) +
              ↑(2 * n - 1) * (conj (w 0) * w 1 ^ (2 * n - 2)))
        = 2 * ↑n * (w 0 * (w 1 ^ (n - 1) * w 1) * conj (w 1) ^ n) -
            ↑n * (w 1 ^ (n - 1) * (conj (w 1) ^ (2 * n - 1) * conj (w 1) ^ n)) +
            (10 * ↑n * (w 0 ^ 9 * w 1 ^ (n - 1) * conj (w 1) ^ n) -
              w 0 ^ 2 * conj (w 1) ^ (2 * n - 1) -
              ↑(2 * n - 1) * (conj (w 0) * w 1 ^ (2 * n - 2) * conj (w 1) ^ (2 * n - 1))) := by ring
      _ = _ := by rw [hv1, hv2]
  have hff1 : faceFunction Q1 (s1 (ex35Poly n)) = s1Main :=
    faceFunction_eq_of_homog_tail' (d := 4 * n - 2) hs1_eq
      (ne_zero_of_eval_ne_zero (z := mkC2 1 1) (by
        simp only [s1Main, evalMixed_sub, evalMixed_mul, evalMixed_pow, evalMixed_C,
          evalMixed_varU, evalMixed_varV, evalMixed_varVbar, mkC2_zero, mkC2_one, map_one,
          one_pow, mul_one]
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        intro h; apply hn0; linear_combination h))
      (mdeg_sub
        (mdeg_cast (mdeg_C_mul (2 * n : ℂ) (mdeg_mul (mdeg_mul hdu (mdeg_pow hdv n))
          (mdeg_pow hdvb n))) (by omega))
        (mdeg_cast (mdeg_C_mul (n : ℂ) (mdeg_mul (mdeg_pow hdv (n - 1))
          (mdeg_pow hdvb (3 * n - 1)))) (by omega)))
      (mdeg_gt_sub (mdeg_gt_sub
        (mdeg_gt_of_eq (mdeg_C_mul (10 * n : ℂ) (mdeg_mul (mdeg_mul (mdeg_pow hdu 9)
          (mdeg_pow hdv (n - 1))) (mdeg_pow hdvb n))) (by omega))
        (mdeg_gt_of_eq (mdeg_mul (mdeg_pow hdu 2) (mdeg_pow hdvb (2 * n - 1))) (by omega)))
        (mdeg_gt_of_eq (mdeg_C_mul ((2 * n - 1 : ℕ) : ℂ) (mdeg_mul (mdeg_mul hdub
          (mdeg_pow hdv (2 * n - 2))) (mdeg_pow hdvb (2 * n - 1)))) (by omega)))
  set s2Main : MixedPolynomial :=
    MvPolynomial.C 4 * (varU * varUbar * varV * varVbar) -
      varV ^ (2 * n - 1) * varVbar ^ (2 * n - 1)
  set s2Tail : MixedPolynomial :=
    MvPolynomial.C 100 * (varU ^ 9 * varUbar ^ 9) +
      MvPolynomial.C 20 * (varU ^ 9 * varUbar * varVbar + varU * varUbar ^ 9 * varV)
  have hs2_eq : s2 (ex35Poly n) = s2Main + s2Tail := by
    apply evalMixed_injective; funext w
    rw [s2_def, hpU, hpUb]
    simp only [s2Main, s2Tail, evalMixed_add, evalMixed_sub, evalMixed_mul, evalMixed_pow,
      evalMixed_C, evalMixed_conjMixed, evalMixed_varU, evalMixed_varUbar, evalMixed_varV,
      evalMixed_varVbar, map_add, map_mul, map_pow, hc2, hc10]
    ring
  have hff2 : faceFunction Q1 (s2 (ex35Poly n)) = s2Main :=
    faceFunction_eq_of_homog_tail' (d := 4 * n - 2) hs2_eq
      (ne_zero_of_eval_ne_zero (z := mkC2 1 1) (by simp [s2Main]; norm_num))
      (mdeg_sub
        (mdeg_cast (mdeg_C_mul 4 (mdeg_mul (mdeg_mul (mdeg_mul hdu hdub) hdv) hdvb)) (by omega))
        (mdeg_cast (mdeg_mul (mdeg_pow hdv (2 * n - 1)) (mdeg_pow hdvb (2 * n - 1))) (by omega)))
      (mdeg_gt_add
        (mdeg_gt_of_eq (mdeg_C_mul 100 (mdeg_mul (mdeg_pow hdu 9) (mdeg_pow hdub 9))) (by omega))
        (mdeg_gt_of_eq (mdeg_C_mul 20 (mdeg_add
          (mdeg_cast (d' := 10 * (2 * n - 2) + 1)
            (mdeg_mul (mdeg_mul (mdeg_pow hdu 9) hdub) hdvb) (by omega))
          (mdeg_cast (mdeg_mul (mdeg_mul hdu (mdeg_pow hdub 9)) hdv) (by omega)))) (by omega)))
  set s3Main : MixedPolynomial :=
    MvPolynomial.C (n : ℂ) * (varU ^ 2 * varV ^ n * varVbar ^ (n - 1) +
        varUbar ^ 2 * varV ^ (n - 1) * varVbar ^ n) +
      MvPolynomial.C ((n * (2 * n - 1) : ℕ) : ℂ) *
        (varU * varV ^ (n - 1) * varVbar ^ (3 * n - 2) +
          varUbar * varV ^ (3 * n - 2) * varVbar ^ (n - 1))
  set B : MixedPolynomial :=
    varU ^ 2 + MvPolynomial.C ((2 * n - 1 : ℕ) : ℂ) * (varUbar * varV ^ (2 * n - 2))
  have hs3_eq : s3 (ex35Poly n) = s3Main + B * conjMixed B := by
    apply evalMixed_injective; funext w
    rw [s3_def, hpV, hpVb]
    have h1 : (2 * n - 2) + n = 3 * n - 2 := by omega
    simp only [s3Main, B, evalMixed_add, evalMixed_sub, evalMixed_mul, evalMixed_pow, evalMixed_C,
      evalMixed_conjMixed, evalMixed_varU, evalMixed_varUbar, evalMixed_varV, evalMixed_varVbar,
      map_add, map_mul, map_pow, starRingEnd_self_apply, hcn, hc2n1, Nat.cast_mul]
    have hv1 : w 1 ^ (2 * n - 2) * w 1 ^ n = w 1 ^ (3 * n - 2) := by rw [← pow_add, h1]
    have hv2 : conj (w 1) ^ (2 * n - 2) * conj (w 1) ^ n = conj (w 1) ^ (3 * n - 2) := by
      rw [← pow_add, h1]
    calc (w 0 ^ 2 + ↑n * (w 1 ^ (n - 1) * conj (w 1) ^ n) +
            ↑(2 * n - 1) * (conj (w 0) * w 1 ^ (2 * n - 2))) *
          (conj (w 0) ^ 2 + ↑n * (conj (w 1) ^ (n - 1) * w 1 ^ n) +
            ↑(2 * n - 1) * (w 0 * conj (w 1) ^ (2 * n - 2))) -
          ↑n * (w 1 ^ n * conj (w 1) ^ (n - 1)) * (↑n * (conj (w 1) ^ n * w 1 ^ (n - 1)))
        = ↑n * (w 0 ^ 2 * w 1 ^ n * conj (w 1) ^ (n - 1) +
              conj (w 0) ^ 2 * w 1 ^ (n - 1) * conj (w 1) ^ n) +
            ↑n * ↑(2 * n - 1) * (w 0 * w 1 ^ (n - 1) * (conj (w 1) ^ (2 * n - 2) * conj (w 1) ^ n) +
              conj (w 0) * (w 1 ^ (2 * n - 2) * w 1 ^ n) * conj (w 1) ^ (n - 1)) +
            (w 0 ^ 2 + ↑(2 * n - 1) * (conj (w 0) * w 1 ^ (2 * n - 2))) *
              (conj (w 0) ^ 2 + ↑(2 * n - 1) * (w 0 * conj (w 1) ^ (2 * n - 2))) := by ring
      _ = _ := by rw [hv1, hv2]
  have hB_deg : ∀ m ∈ B.support, monomialRadialDeg Q1 m = 4 * n - 4 :=
    mdeg_add (mdeg_cast (mdeg_pow hdu 2) (by omega))
      (mdeg_cast (mdeg_C_mul ((2 * n - 1 : ℕ) : ℂ) (mdeg_mul hdub (mdeg_pow hdv (2 * n - 2))))
        (by omega))
  have hBconj_deg : ∀ m ∈ (conjMixed B).support, monomialRadialDeg Q1 m = 4 * n - 4 := by
    have hconj : conjMixed B =
        varUbar ^ 2 + MvPolynomial.C ((2 * n - 1 : ℕ) : ℂ) * (varU * varVbar ^ (2 * n - 2)) := by
      apply evalMixed_injective; funext w
      simp only [B, evalMixed_conjMixed, evalMixed_add, evalMixed_mul, evalMixed_pow, evalMixed_C,
        evalMixed_varU, evalMixed_varUbar, evalMixed_varV, evalMixed_varVbar, map_add, map_mul,
        map_pow, starRingEnd_self_apply, hc2n1]
    rw [hconj]
    exact mdeg_add (mdeg_cast (mdeg_pow hdub 2) (by omega))
      (mdeg_cast (mdeg_C_mul ((2 * n - 1 : ℕ) : ℂ) (mdeg_mul hdu (mdeg_pow hdvb (2 * n - 2))))
        (by omega))
  have hff3 : faceFunction Q1 (s3 (ex35Poly n)) = s3Main :=
    faceFunction_eq_of_homog_tail' (d := 6 * n - 5) hs3_eq
      (ne_zero_of_eval_ne_zero (z := mkC2 1 1) (by
        simp only [s3Main, evalMixed_add, evalMixed_mul, evalMixed_pow, evalMixed_C,
          evalMixed_varU, evalMixed_varUbar, evalMixed_varV, evalMixed_varVbar, mkC2_zero,
          mkC2_one, map_one, one_pow, mul_one]
        have h1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have h2 : (0 : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        intro h; have hre := congrArg Complex.re h; simp at hre; nlinarith))
      (mdeg_add
        (mdeg_C_mul (n : ℂ) (mdeg_add
          (mdeg_cast (mdeg_mul (mdeg_mul (mdeg_pow hdu 2) (mdeg_pow hdv n))
            (mdeg_pow hdvb (n - 1))) (by omega))
          (mdeg_cast (mdeg_mul (mdeg_mul (mdeg_pow hdub 2) (mdeg_pow hdv (n - 1)))
            (mdeg_pow hdvb n)) (by omega))))
        (mdeg_C_mul ((n * (2 * n - 1) : ℕ) : ℂ) (mdeg_add
          (mdeg_cast (mdeg_mul (mdeg_mul hdu (mdeg_pow hdv (n - 1)))
            (mdeg_pow hdvb (3 * n - 2))) (by omega))
          (mdeg_cast (mdeg_mul (mdeg_mul hdub (mdeg_pow hdv (3 * n - 2)))
            (mdeg_pow hdvb (n - 1))) (by omega)))))
      (mdeg_gt_of_eq (mdeg_mul hB_deg hBconj_deg) (by omega))
  let θ : ℝ := Real.pi / (2 * (4 * (n : ℝ) - 1))
  let v : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let u : ℂ := (2 : ℂ)⁻¹ * conj v ^ (2 * n)
  have hv_ne : v ≠ 0 := Complex.exp_ne_zero _
  have hv_mul_conj : v * conj v = 1 := by
    rw [show conj v = Complex.exp (-(θ : ℂ) * Complex.I) by
      simp [v, ← Complex.exp_conj, neg_mul], ← Complex.exp_add]
    simp
  have hv_pow_mul : ∀ k : ℕ, v ^ k * conj v ^ k = 1 := fun k ↦ by
    rw [← mul_pow, hv_mul_conj, one_pow]
  have hu_ne : u ≠ 0 :=
    mul_ne_zero (inv_ne_zero (by norm_num)) (pow_ne_zero _ (by simpa using hv_ne))
  have h4n1_ne : (4 * (n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hv_4n1 : v ^ (4 * n - 1) = Complex.I := by
    rw [← Complex.exp_nat_mul]
    have hcast : ((4 * n - 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      have hnat : ((4 * n - 1 : ℕ) : ℝ) = 4 * (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hreal : ((4 * n - 1 : ℕ) : ℝ) * θ = Real.pi / 2 := by
        rw [hnat]; simp only [θ]; field_simp [h4n1_ne]
      rw [← mul_assoc]
      exact congrArg (· * Complex.I) (by exact_mod_cast hreal)
    rw [hcast, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hconj_4n1 : conj v ^ (4 * n - 1) = -Complex.I := by
    rw [← map_pow, hv_4n1]; simp
  have hu_conj : conj u = (2 : ℂ)⁻¹ * v ^ (2 * n) := by
    simp [u, map_inv₀, hc2]
  have htor := Set.eq_empty_iff_forall_notMem.mp ((isSPND_def _).mp hspnd Q1).2 (mkC2 u v)
  refine htor ⟨mkC2_mem_torusC2_iff.mpr ⟨hu_ne, hv_ne⟩, ?_, ?_, ?_⟩
  · rw [hff1]
    simp only [s1Main, evalMixed_sub, evalMixed_mul, evalMixed_pow, evalMixed_C,
      evalMixed_varU, evalMixed_varV, evalMixed_varVbar, mkC2_zero, mkC2_one]
    have h3n : conj v ^ (3 * n - 1) = conj v ^ (n - 1) * conj v ^ (2 * n) := by
      rw [← pow_add]; congr 1; omega
    rw [h3n, ← mul_assoc (v ^ (n - 1)), hv_pow_mul (n - 1), one_mul,
      mul_assoc u, hv_pow_mul n, mul_one]
    simp only [u]; ring
  · rw [hff2]
    simp only [s2Main, evalMixed_sub, evalMixed_mul, evalMixed_pow, evalMixed_C,
      evalMixed_varU, evalMixed_varUbar, evalMixed_varV, evalMixed_varVbar, mkC2_zero, mkC2_one]
    rw [hv_pow_mul (2 * n - 1), hu_conj]
    calc 4 * (u * ((2 : ℂ)⁻¹ * v ^ (2 * n)) * v * conj v) - 1
        = 4 * ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * (v ^ (2 * n) * conj v ^ (2 * n)) * (v * conj v)) - 1 := by
            simp only [u]; ring
      _ = 0 := by rw [hv_pow_mul (2 * n), hv_mul_conj]; norm_num
  · rw [hff3]
    simp only [s3Main, evalMixed_add, evalMixed_mul, evalMixed_pow, evalMixed_C,
      evalMixed_varU, evalMixed_varUbar, evalMixed_varV, evalMixed_varVbar, mkC2_zero, mkC2_one]
    have hv_n : v ^ n = v ^ (n - 1) * v := by rw [← pow_succ]; congr 1; omega
    have hcv_n : conj v ^ n = conj v ^ (n - 1) * conj v := by rw [← pow_succ]; congr 1; omega
    have hsplit2 : 2 * (2 * n) = (4 * n - 1) + 1 := by omega
    have hv_3n2 : v ^ (3 * n - 2) = v ^ (n - 1) * v ^ (2 * n - 1) := by
      rw [← pow_add]; congr 1; omega
    have hcv_3n2 : conj v ^ (3 * n - 2) = conj v ^ (n - 1) * conj v ^ (2 * n - 1) := by
      rw [← pow_add]; congr 1; omega
    have hsplit4 : 2 * n + (2 * n - 1) = 4 * n - 1 := by omega
    have ht1 : u ^ 2 * v ^ n * conj v ^ (n - 1) = (4 : ℂ)⁻¹ * conj v ^ (4 * n - 1) := by
      have h4 : (2 : ℂ)⁻¹ ^ 2 = (4 : ℂ)⁻¹ := by norm_num
      have hpow : (conj v ^ (2 * n)) ^ 2 = conj v ^ (4 * n - 1) * conj v := by
        rw [← pow_mul, mul_comm (2 * n) 2, hsplit2, pow_succ]
      calc u ^ 2 * v ^ n * conj v ^ (n - 1)
          = (2 : ℂ)⁻¹ ^ 2 * (conj v ^ (2 * n)) ^ 2 * (v ^ (n - 1) * v) * conj v ^ (n - 1) := by
              rw [hv_n]; simp only [u]; ring
        _ = (4 : ℂ)⁻¹ * conj v ^ (4 * n - 1) * (v ^ (n - 1) * conj v ^ (n - 1)) * (v * conj v) := by
              rw [h4, hpow]; ring
        _ = (4 : ℂ)⁻¹ * conj v ^ (4 * n - 1) := by rw [hv_pow_mul (n - 1), hv_mul_conj]; ring
    have ht2 : conj u ^ 2 * v ^ (n - 1) * conj v ^ n = (4 : ℂ)⁻¹ * v ^ (4 * n - 1) := by
      have h4 : (2 : ℂ)⁻¹ ^ 2 = (4 : ℂ)⁻¹ := by norm_num
      have hpow : (v ^ (2 * n)) ^ 2 = v ^ (4 * n - 1) * v := by
        rw [← pow_mul, mul_comm (2 * n) 2, hsplit2, pow_succ]
      calc conj u ^ 2 * v ^ (n - 1) * conj v ^ n
          = (2 : ℂ)⁻¹ ^ 2 * (v ^ (2 * n)) ^ 2 * v ^ (n - 1) * (conj v ^ (n - 1) * conj v) := by
              rw [hcv_n, hu_conj]; ring
        _ = (4 : ℂ)⁻¹ * v ^ (4 * n - 1) * (v ^ (n - 1) * conj v ^ (n - 1)) * (v * conj v) := by
              rw [h4, hpow]; ring
        _ = (4 : ℂ)⁻¹ * v ^ (4 * n - 1) := by rw [hv_pow_mul (n - 1), hv_mul_conj]; ring
    have ht3 : u * v ^ (n - 1) * conj v ^ (3 * n - 2) = (2 : ℂ)⁻¹ * conj v ^ (4 * n - 1) := by
      calc u * v ^ (n - 1) * conj v ^ (3 * n - 2)
          = (2 : ℂ)⁻¹ * (conj v ^ (2 * n) * conj v ^ (2 * n - 1)) *
              (v ^ (n - 1) * conj v ^ (n - 1)) := by
              rw [hcv_3n2]; simp only [u]; ring
        _ = (2 : ℂ)⁻¹ * conj v ^ (4 * n - 1) := by
              rw [← pow_add, hsplit4, hv_pow_mul (n - 1), mul_one]
    have ht4 : conj u * v ^ (3 * n - 2) * conj v ^ (n - 1) = (2 : ℂ)⁻¹ * v ^ (4 * n - 1) := by
      calc conj u * v ^ (3 * n - 2) * conj v ^ (n - 1)
          = (2 : ℂ)⁻¹ * (v ^ (2 * n) * v ^ (2 * n - 1)) *
              (v ^ (n - 1) * conj v ^ (n - 1)) := by
              rw [hv_3n2, hu_conj]; ring
        _ = (2 : ℂ)⁻¹ * v ^ (4 * n - 1) := by
              rw [← pow_add, hsplit4, hv_pow_mul (n - 1), mul_one]
    rw [ht1, ht2, ht3, ht4, hv_4n1, hconj_4n1]; ring

/-! ### Genuine `IsSPND ∧ ¬ IsSIND` witness (proving Theorem 1.3 unconditionally) -/

/-- A four-monomial mixed polynomial $f(u, \bar{u}, v, \bar{v}) = u^2 + v^2 + \bar{v}^2 +
v^3 \bar{v}$ that is strongly partially non-degenerate (`IsSPND`) yet not strongly inner
non-degenerate (`¬ IsSIND`), with $f(0) = 0$ and $0 \in \Sigma_f$. -/
noncomputable def spndNotSindPoly : MixedPolynomial :=
  varU ^ 2 + varV ^ 2 + varVbar ^ 2 + varV ^ 3 * varVbar

theorem spndNotSindPoly_def :
    spndNotSindPoly = varU ^ 2 + varV ^ 2 + varVbar ^ 2 + varV ^ 3 * varVbar := by rfl

theorem spndNotSindPoly_eval_zero : evalMixed spndNotSindPoly 0 = 0 := by
  simp [spndNotSindPoly_def]

theorem spndNotSindPoly_zero_mem_singularSet : (0 : C2) ∈ singularSet spndNotSindPoly := by
  rw [mem_singularSet_iff_norm_sq]
  simp [spndNotSindPoly_def, pderivU_pow, pderivUbar_pow, pderivV_pow, pderivVbar_pow, sq]

/-- `spndNotSindPoly` is not strongly inner non-degenerate: its unique compact 1-face at
$P = (1, 1)$ is $f_P = u^2 + v^2 + \bar{v}^2$, which has $(0, 1) \in \Sigma_{f_P}$. -/
theorem spndNotSindPoly_not_isSIND : ¬ IsSIND spndNotSindPoly := by
  intro hsind
  let P11 : WeightVec := mkWeightVec 1 1
  have hP1 : P11.p1 = 1 := mkWeightVec_p1 1 1 (by decide) (by decide)
  have hP2 : P11.p2 = 1 := mkWeightVec_p2 1 1 (by decide) (by decide)
  have h11 : faceFunction P11 spndNotSindPoly = varU ^ 2 + varV ^ 2 + varVbar ^ 2 :=
    faceFunction_eq_of_homog_tail' (P := P11) (b := varV ^ 3 * varVbar) (d := 2) rfl
      (ne_zero_of_eval_ne_zero (z := mkC2 1 0) (by simp))
      (mdeg_add (mdeg_add (mdeg_cast (mdeg_pow (mdeg_varU P11) 2) (by omega))
        (mdeg_cast (mdeg_pow (mdeg_varV P11) 2) (by omega)))
        (mdeg_cast (mdeg_pow (mdeg_varVbar P11) 2) (by omega)))
      (mdeg_gt_of_eq (mdeg_mul (mdeg_pow (mdeg_varV P11) 3) (mdeg_varVbar P11)) (by omega))
  have hu2 : varU ^ 2 = MvPolynomial.monomial (Finsupp.single 0 2) (1 : ℂ) := by
    rw [varU_def, MvPolynomial.X_pow_eq_monomial]
  have hv2 : varV ^ 2 = MvPolynomial.monomial (Finsupp.single 2 2) (1 : ℂ) := by
    rw [varV_def, MvPolynomial.X_pow_eq_monomial]
  have hvb2 : varVbar ^ 2 = MvPolynomial.monomial (Finsupp.single 3 2) (1 : ℂ) := by
    rw [varVbar_def, MvPolynomial.X_pow_eq_monomial]
  have h02 : Finsupp.single (0 : Fin 4) 2 ≠ Finsupp.single 2 2 := fun h ↦ by
    simpa using Finsupp.ext_iff.mp h 0
  have h03 : Finsupp.single (0 : Fin 4) 2 ≠ Finsupp.single 3 2 := fun h ↦ by
    simpa using Finsupp.ext_iff.mp h 0
  have h23 : Finsupp.single (2 : Fin 4) 2 ≠ Finsupp.single 3 2 := fun h ↦ by
    simpa using Finsupp.ext_iff.mp h 2
  have hw20 : (2, 0) ∈ faceSupport P11 spndNotSindPoly := by
    rw [← radialSupport_faceFunction, h11, mem_radialSupport_iff]
    set m20 : Fin 4 →₀ ℕ := Finsupp.single 0 2
    refine ⟨m20, ?_, by ext <;> simp [m20]⟩
    rw [MvPolynomial.mem_support_iff,
      show (varU ^ 2 + varV ^ 2 + varVbar ^ 2).coeff m20 =
        (varU ^ 2).coeff m20 + (varV ^ 2).coeff m20 + (varVbar ^ 2).coeff m20 by simp,
      hu2, hv2, hvb2, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial]
    simp [m20, h02.symm, h03.symm]
  have hw02 : (0, 2) ∈ faceSupport P11 spndNotSindPoly := by
    rw [← radialSupport_faceFunction, h11, mem_radialSupport_iff]
    set m02 : Fin 4 →₀ ℕ := Finsupp.single 2 2
    refine ⟨m02, ?_, by ext <;> simp [m02]⟩
    rw [MvPolynomial.mem_support_iff,
      show (varU ^ 2 + varV ^ 2 + varVbar ^ 2).coeff m02 =
        (varU ^ 2).coeff m02 + (varV ^ 2).coeff m02 + (varVbar ^ 2).coeff m02 by simp,
      hu2, hv2, hvb2, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial]
    simp [m02, h02, h23.symm]
  have hcard : 2 ≤ (faceSupport P11 spndNotSindPoly).card :=
    Finset.one_lt_card.mpr ⟨(2, 0), hw20, (0, 2), hw02, by decide⟩
  have hmem : P11 ∈ oneFaceWeights spndNotSindPoly :=
    mem_oneFaceWeights_iff.mpr ((isOneFaceWeight_def _ _).mpr
      ⟨(WeightVec.isPrimitive_def _).mpr (by simp [P11]), hcard⟩)
  have hfw_eq : faceFunction (firstWeight spndNotSindPoly) spndNotSindPoly =
      faceFunction P11 spndNotSindPoly := by
    have hle : P11.slope ≤ (firstWeight spndNotSindPoly).slope := slope_le_firstWeight_of_mem hmem
    have hge : (firstWeight spndNotSindPoly).slope ≤ P11.slope := by
      by_contra hlt
      have hlt' : P11.slope < (firstWeight spndNotSindPoly).slope := lt_of_not_ge hlt
      have hfw_mem := firstWeight_mem_of_ne_nil (List.ne_nil_of_mem hmem)
      have hfw_card := ((isOneFaceWeight_def _ _).mp (mem_oneFaceWeights_iff.mp hfw_mem)).2
      obtain ⟨w₁, hw₁, w₂, hw₂, h1, h2, hmul⟩ :=
        exists_ordered_pair_of_two_le_card_faceSupport hfw_card
      have hsupp : ∀ w ∈ radialSupport spndNotSindPoly, w = (2, 0) ∨ w = (0, 2) ∨ w = (0, 4) := by
        intro w hw; obtain ⟨m, hm, rfl⟩ := mem_radialSupport_iff.mp hw
        rw [spndNotSindPoly_def] at hm
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h123 | h4
        · rcases Finset.mem_union.mp (MvPolynomial.support_add h123) with h12 | h3
          · rcases Finset.mem_union.mp (MvPolynomial.support_add h12) with h1' | h2'
            · left; rw [hu2, MvPolynomial.support_monomial] at h1'
              simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at h1'
              rw [h1']; ext <;> simp
            · right; left; rw [hv2, MvPolynomial.support_monomial] at h2'
              simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at h2'
              rw [h2']; ext <;> simp
          · right; left; rw [hvb2, MvPolynomial.support_monomial] at h3
            simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at h3
            rw [h3]; ext <;> simp
        · right; right
          have hv3 : varV ^ 3 * varVbar =
              MvPolynomial.monomial (Finsupp.single 2 3 + Finsupp.single 3 1) (1 : ℂ) := by
            rw [varV_def, varVbar_def, ← pow_one (MvPolynomial.X 3), MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
          rw [hv3, MvPolynomial.support_monomial] at h4
          simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at h4
          rw [h4]; ext <;> simp
      have hP := WeightVec.slope_lt_iff.mp hlt'
      simp only [P11, mkWeightVec_p1, mkWeightVec_p2, one_mul, mul_one] at hP
      rcases hsupp w₁ (mem_faceSupport_iff.mp hw₁).1 with rfl | rfl | rfl <;>
        rcases hsupp w₂ (mem_faceSupport_iff.mp hw₂).1 with rfl | rfl | rfl <;> simp at h1 h2 hmul
      · omega
      · have h02_le := (mem_faceSupport_iff_forall_le.mp hw₁).2 (0, 2)
          (mem_faceSupport_iff.mp hw02).1
        simp only [radialWeight_def, mul_zero, zero_add] at h02_le
        have hp2 := (firstWeight spndNotSindPoly).hp2; omega
    exact faceFunction_eq_of_slope_eq (le_antisymm hge hle) spndNotSindPoly
  have hno := exists_mul_not_mem_singularSet_of_isSIND hsind (mkC2 0 1) (by simp)
  apply hno; rw [hfw_eq, h11, mem_singularSet_iff_norm_sq]; simp [sq]

/-- `spndNotSindPoly` is strongly partially non-degenerate (`IsSPND`): `s2 = 4 u ubar` never
vanishes on `torusC2` or `v = 0` for any weight `P`, while `s3(0, v)` has leading face
`12 |v|^4 - 2 v^4 - 2 vbar^4` whose real part is at least `8 |v|^4 > 0` on `ℂ*`. -/
theorem spndNotSindPoly_isSPND : IsSPND spndNotSindPoly := by
  have hs2 : s2 spndNotSindPoly = MvPolynomial.C 4 * (varU * varUbar) := by
    apply evalMixed_injective; funext w
    simp [s2_def, spndNotSindPoly_def, pderivU_pow, pderivUbar_pow, sq, evalMixed_def]; ring
  set s3Main : MixedPolynomial :=
    MvPolynomial.C 12 * (varV ^ 2 * varVbar ^ 2) - MvPolynomial.C 2 * varV ^ 4 -
      MvPolynomial.C 2 * varVbar ^ 4
  have hs3 : s3 spndNotSindPoly = s3Main + MvPolynomial.C 8 * (varV ^ 3 * varVbar ^ 3) := by
    have hc3 : (starRingEnd ℂ) (3 : ℂ) = 3 := map_ofNat (starRingEnd ℂ) 3
    apply evalMixed_injective; funext w
    simp [s3_def, s3Main, spndNotSindPoly_def, pderivV_pow, pderivVbar_pow, sq, evalMixed_def,
      hc3]; ring
  have hru3 : restrictUZero (s3 spndNotSindPoly) = s3 spndNotSindPoly := by
    apply evalMixed_injective; funext w; rw [hs3]; simp [s3Main]
  have hrv2 : restrictVZero (s2 spndNotSindPoly) = MvPolynomial.C 4 * (varU * varUbar) := by
    apply evalMixed_injective; funext w; rw [hs2]; simp
  rw [isSPND_def]; intro P
  have hdu := mdeg_varU P; have hdub := mdeg_varUbar P
  have hdv := mdeg_varV P; have hdvb := mdeg_varVbar P
  have hp2 := P.hp2
  have hff2 : faceFunction P (s2 spndNotSindPoly) = MvPolynomial.C 4 * (varU * varUbar) := by
    rw [hs2]
    exact faceFunction_eq_self_of_homog (d := P.p1 + P.p1)
      (ne_zero_of_eval_ne_zero (z := mkC2 1 0) (by simp)) (mdeg_C_mul 4 (mdeg_mul hdu hdub))
  have hff3 : faceFunction P (restrictUZero (s3 spndNotSindPoly)) = s3Main := by
    rw [hru3]
    refine faceFunction_eq_of_homog_tail' (d := 4 * P.p2) hs3
      (ne_zero_of_eval_ne_zero (z := mkC2 0 1) (by simp [s3Main]; norm_num))
      (mdeg_sub (mdeg_sub
        (mdeg_cast (mdeg_C_mul 12 (mdeg_mul (mdeg_pow hdv 2) (mdeg_pow hdvb 2))) (by omega))
        (mdeg_C_mul 2 (mdeg_pow hdv 4)))
        (mdeg_C_mul 2 (mdeg_pow hdvb 4)))
      (mdeg_gt_of_eq (mdeg_C_mul 8 (mdeg_mul (mdeg_pow hdv 3) (mdeg_pow hdvb 3))) (by omega))
  refine ⟨⟨Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzT, _, _, h3⟩ ↦ ?_,
      Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzT, _, h2, _⟩ ↦ ?_⟩,
    Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzT, _, h2, _⟩ ↦ ?_⟩
  · rw [hff3] at h3
    simp only [s3Main, evalMixed_sub, evalMixed_mul, evalMixed_pow, evalMixed_C,
      evalMixed_varV, evalMixed_varVbar] at h3
    have hv : z 1 ≠ 0 := (mem_torusC2_iff.mp hzT).2
    have hre := congrArg Complex.re h3
    have hmul : z 1 ^ 2 * conj (z 1) ^ 2 = ((‖z 1‖ ^ 4 : ℝ) : ℂ) := by
      have : z 1 * conj (z 1) = ((‖z 1‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc z 1 ^ 2 * conj (z 1) ^ 2 = (z 1 * conj (z 1)) ^ 2 := by ring
        _ = ((‖z 1‖ ^ 2 : ℝ) : ℂ) ^ 2 := by rw [this]
        _ = ((‖z 1‖ ^ 4 : ℝ) : ℂ) := by push_cast; ring
    have hre_conj : (conj (z 1) ^ 4).re = (z 1 ^ 4).re := by
      rw [← map_pow, Complex.conj_re]
    have hre_le : (z 1 ^ 4).re ≤ ‖z 1‖ ^ 4 := by
      calc (z 1 ^ 4).re ≤ ‖z 1 ^ 4‖ := Complex.re_le_norm _
        _ = ‖z 1‖ ^ 4 := norm_pow _ 4
    have hre_val : 12 * ‖z 1‖ ^ 4 - 4 * (z 1 ^ 4).re = 0 := by
      rw [hmul] at hre
      simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre_conj, Complex.zero_re] at hre
      linarith
    have hpos : 0 < ‖z 1‖ ^ 4 := pow_pos (norm_pos_iff.mpr hv) 4
    linarith
  · rw [hrv2, ← hs2, hff2] at h2
    simp [(mem_torusC2_iff.mp hzT).1] at h2
  · rw [hff2] at h2
    simp [(mem_torusC2_iff.mp hzT).1] at h2

theorem spndNotSindPoly_hasIsolatedSingularity : HasIsolatedSingularity spndNotSindPoly :=
  hasIsolatedSingularity_of_isSPND spndNotSindPoly_isSPND spndNotSindPoly_zero_mem_singularSet

/-! ### Non-convenient holomorphic `SIND` witness (`f = u(u^2 - v^2)`) -/

/-- Non-convenient holomorphic polynomial from the proof of Theorem 1.3 (line 1058):
$f(u, v) = u(u^2 - v^2)$. -/
noncomputable def holoNonConvPoly : MixedPolynomial := varU * (varU ^ 2 - varV ^ 2)

theorem holoNonConvPoly_def : holoNonConvPoly = varU * (varU ^ 2 - varV ^ 2) := by rfl

theorem holoNonConvPoly_eval_zero : evalMixed holoNonConvPoly 0 = 0 := by
  simp [holoNonConvPoly_def]

theorem holoNonConvPoly_zero_mem_singularSet : (0 : C2) ∈ singularSet holoNonConvPoly := by
  rw [mem_singularSet_iff_norm_sq]; simp [holoNonConvPoly_def, sq]

theorem holoNonConvPoly_not_isConvenient : ¬ IsConvenient holoNonConvPoly := by
  intro hc
  obtain ⟨_, hv⟩ := (isConvenient_def _).mp hc
  obtain ⟨b, _, hb_mem⟩ := (isVConvenient_def _).mp hv
  obtain ⟨m, hm, hre⟩ := mem_radialSupport_iff.mp hb_mem
  have hm0 : m 0 = 0 := by
    have := congrArg Prod.fst hre; simp only [radialExp_fst] at this; omega
  have hzero : holoNonConvPoly.coeff m = 0 := by
    have hmul_eq : holoNonConvPoly = MvPolynomial.X 0 * (varU ^ 2 - varV ^ 2) := by
      rw [holoNonConvPoly_def, varU_def]
    rw [hmul_eq, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hsum : x.1 0 + x.2 0 = 0 := by
      have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) (Finset.mem_antidiagonal.mp hx)
      simpa [hm0] using this
    have hx1 : x.1 0 = 0 := by omega
    have hX : (MvPolynomial.X 0 : MixedPolynomial).coeff x.1 = 0 := by
      rw [MvPolynomial.coeff_X]; split_ifs with h
      · exfalso; have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) h; simp [hx1] at this
      · rfl
    simp [hX]
  exact MvPolynomial.mem_support_iff.mp hm hzero

theorem holoNonConvPoly_isSIND : IsSIND holoNonConvPoly := by
  let P11 : WeightVec := mkWeightVec 1 1
  have hP1 : P11.p1 = 1 := mkWeightVec_p1 1 1 (by decide) (by decide)
  have hP2 : P11.p2 = 1 := mkWeightVec_p2 1 1 (by decide) (by decide)
  have hhom : faceFunction P11 holoNonConvPoly = holoNonConvPoly := by
    refine faceFunction_eq_self_of_homog (P := P11) (d := 3)
      (ne_zero_of_eval_ne_zero (z := mkC2 1 0) (by simp [holoNonConvPoly_def])) ?_
    have heq : holoNonConvPoly = varU ^ 3 - varU * varV ^ 2 := by
      simp [holoNonConvPoly_def]; ring
    rw [heq]
    exact mdeg_sub (mdeg_cast (mdeg_pow (mdeg_varU P11) 3) (by omega))
      (mdeg_cast (mdeg_mul (mdeg_varU P11) (mdeg_pow (mdeg_varV P11) 2)) (by omega))
  have hrad : IsRadiallyWeightedHomogeneous holoNonConvPoly :=
    (isRadiallyWeightedHomogeneous_def _).mpr ⟨P11, hhom⟩
  refine hrad.tfae_strong_punctured.1.mp ?_
  rw [isPuncturedIsolatedSingularity_iff_ball]
  refine ⟨1, zero_lt_one, fun z _ hzne hzS ↦ ?_⟩
  obtain ⟨_, hs2, hs3⟩ := mem_singularSet_iff_norm_sq.mp hzS
  have hpU : evalMixed (pderivU holoNonConvPoly) z = 3 * z 0 ^ 2 - z 1 ^ 2 := by
    simp [holoNonConvPoly_def, sq]; ring
  have hpV : evalMixed (pderivV holoNonConvPoly) z = -2 * z 0 * z 1 := by
    simp [holoNonConvPoly_def, sq]; ring
  have hpUb : evalMixed (pderivUbar holoNonConvPoly) z = 0 := by simp [holoNonConvPoly_def, sq]
  have hpVb : evalMixed (pderivVbar holoNonConvPoly) z = 0 := by simp [holoNonConvPoly_def, sq]
  rw [hpU, hpUb] at hs2; rw [hpV, hpVb] at hs3
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sq_eq_zero_iff,
    norm_eq_zero] at hs2 hs3
  rcases mul_eq_zero.mp hs3 with h0 | h1
  · have hz0 : z 0 = 0 := (mul_eq_zero.mp h0).resolve_left (by norm_num)
    have hz1 : z 1 = 0 := by simpa [hz0] using hs2
    exact hzne (ext_C2 hz0 hz1)
  · have hz0 : z 0 = 0 := by simpa [h1] using hs2
    exact hzne (ext_C2 hz0 h1)

theorem holoNonConvPoly_isIND : IsIND holoNonConvPoly := holoNonConvPoly_isSIND.isIND

/-! ### Isolated singularity that is not `PND` (`f = (u - v)^2 + u^4`) -/

/-- Holomorphic polynomial $f(u, v) = (u - v)^2 + u^4$ with an isolated singularity at the origin
that is not partially Newton non-degenerate (`¬ IsPND`). -/
noncomputable def degIsolatedPoly : MixedPolynomial := (varU - varV) ^ 2 + varU ^ 4

theorem degIsolatedPoly_def : degIsolatedPoly = (varU - varV) ^ 2 + varU ^ 4 := by rfl

theorem degIsolatedPoly_eval_zero : evalMixed degIsolatedPoly 0 = 0 := by
  simp [degIsolatedPoly_def]

theorem degIsolatedPoly_zero_mem_singularSet : (0 : C2) ∈ singularSet degIsolatedPoly := by
  rw [mem_singularSet_iff_norm_sq]
  simp [degIsolatedPoly_def, pderivU_pow, pderivUbar_pow, pderivV_pow, pderivVbar_pow, sq]

/-- `degIsolatedPoly` has an isolated (and hence weakly isolated) singularity at the origin: in
fact, $\Sigma_f = \{0\}$ globally. -/
theorem degIsolatedPoly_hasIsolatedSingularity : HasIsolatedSingularity degIsolatedPoly := by
  rw [hasIsolatedSingularity_iff_of_mem_singularSet degIsolatedPoly_zero_mem_singularSet,
    isPuncturedIsolatedSingularity_iff_ball]
  refine ⟨1, zero_lt_one, fun z _ hzne hzS ↦ ?_⟩
  obtain ⟨_, hs2, hs3⟩ := mem_singularSet_iff_norm_sq.mp hzS
  have hpU : evalMixed (pderivU degIsolatedPoly) z = 2 * (z 0 - z 1) + 4 * z 0 ^ 3 := by
    simp [degIsolatedPoly_def, pderivU_pow, sq]; ring
  have hpV : evalMixed (pderivV degIsolatedPoly) z = -2 * (z 0 - z 1) := by
    simp [degIsolatedPoly_def, pderivV_pow, sq]; ring
  have hpUb : evalMixed (pderivUbar degIsolatedPoly) z = 0 := by
    simp [degIsolatedPoly_def, pderivUbar_pow, sq]
  have hpVb : evalMixed (pderivVbar degIsolatedPoly) z = 0 := by
    simp [degIsolatedPoly_def, pderivVbar_pow, sq]
  rw [hpU, hpUb] at hs2; rw [hpV, hpVb] at hs3
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sq_eq_zero_iff,
    norm_eq_zero] at hs2 hs3
  have huv : z 0 - z 1 = 0 := (mul_eq_zero.mp hs3).resolve_left (by norm_num)
  have hz0 : z 0 = 0 := by simpa [huv] using hs2
  exact hzne (ext_C2 hz0 (sub_eq_zero.mp huv ▸ hz0))

theorem degIsolatedPoly_hasWeaklyIsolatedSingularity :
    HasWeaklyIsolatedSingularity degIsolatedPoly :=
  degIsolatedPoly_hasIsolatedSingularity.hasWeaklyIsolatedSingularity degIsolatedPoly_eval_zero

/-- `degIsolatedPoly` fails `IsPND` (and hence `IsSPND`, `IsIND`, and `IsSIND`) at $P = (1, 1)$
and $z = (1, 1) \in (\mathbb{C}^*)^2$. -/
theorem degIsolatedPoly_not_isPND : ¬ IsPND degIsolatedPoly := by
  intro hpnd
  let P : WeightVec := mkWeightVec 1 1
  have hP1 : P.p1 = 1 := mkWeightVec_p1 1 1 (by decide) (by decide)
  have hP2 : P.p2 = 1 := mkWeightVec_p2 1 1 (by decide) (by decide)
  have hdu : ∀ m ∈ varU.support, monomialRadialDeg P m = 1 := mdeg_cast (mdeg_varU P) hP1
  have hdub : ∀ m ∈ varUbar.support, monomialRadialDeg P m = 1 := mdeg_cast (mdeg_varUbar P) hP1
  have hdv : ∀ m ∈ varV.support, monomialRadialDeg P m = 1 := mdeg_cast (mdeg_varV P) hP2
  have hdvb : ∀ m ∈ varVbar.support, monomialRadialDeg P m = 1 := mdeg_cast (mdeg_varVbar P) hP2
  have hc4 : (starRingEnd ℂ) (4 : ℂ) = 4 := map_ofNat (starRingEnd ℂ) 4
  have hff_f : faceFunction P degIsolatedPoly = (varU - varV) ^ 2 :=
    faceFunction_eq_of_homog_tail' (d := 2) rfl
      (ne_zero_of_eval_ne_zero (z := mkC2 1 0) (by simp))
      (mdeg_pow (mdeg_sub hdu hdv) 2)
      (mdeg_gt_of_eq (mdeg_pow hdu 4) (by decide))
  have hs1 : s1 degIsolatedPoly = 0 := by
    apply evalMixed_injective; funext w
    simp [s1_def, degIsolatedPoly_def, pderivU_pow, pderivUbar_pow, pderivV_pow, pderivVbar_pow, sq]
  set s2Main : MixedPolynomial := MvPolynomial.C 4 * ((varU - varV) * (varUbar - varVbar))
  set s2Tail : MixedPolynomial :=
    MvPolynomial.C 8 * (varU ^ 3 * (varUbar - varVbar) + varUbar ^ 3 * (varU - varV)) +
      MvPolynomial.C 16 * (varU ^ 3 * varUbar ^ 3)
  have hs2 : s2 degIsolatedPoly = s2Main + s2Tail := by
    apply evalMixed_injective; funext w
    simp [s2_def, s2Main, s2Tail, degIsolatedPoly_def, pderivU_pow, pderivUbar_pow, sq,
      evalMixed_def, hc4]; ring
  have hff_s2 : faceFunction P (s2 degIsolatedPoly) = s2Main :=
    faceFunction_eq_of_homog_tail' (d := 2) hs2
      (ne_zero_of_eval_ne_zero (z := mkC2 1 0) (by simp [s2Main]))
      (mdeg_C_mul 4 (mdeg_mul (mdeg_sub hdu hdv) (mdeg_sub hdub hdvb)))
      (mdeg_gt_add
        (mdeg_gt_of_eq (mdeg_C_mul 8 (mdeg_add (mdeg_mul (mdeg_pow hdu 3) (mdeg_sub hdub hdvb))
          (mdeg_mul (mdeg_pow hdub 3) (mdeg_sub hdu hdv)))) (by decide))
        (mdeg_gt_of_eq (mdeg_C_mul 16 (mdeg_mul (mdeg_pow hdu 3) (mdeg_pow hdub 3))) (by decide)))
  have hs3 : s3 degIsolatedPoly = s2Main := by
    apply evalMixed_injective; funext w
    simp [s3_def, s2Main, degIsolatedPoly_def, pderivV_pow, pderivVbar_pow, sq,
      evalMixed_def]; ring
  have hff_s3 : faceFunction P (s3 degIsolatedPoly) = s2Main := by
    rw [hs3]
    exact faceFunction_eq_self_of_homog (d := 2)
      (ne_zero_of_eval_ne_zero (z := mkC2 1 0) (by simp [s2Main]))
      (mdeg_C_mul 4 (mdeg_mul (mdeg_sub hdu hdv) (mdeg_sub hdub hdvb)))
  have htor := Set.eq_empty_iff_forall_notMem.mp ((isPND_def _).mp hpnd P).2 (mkC2 1 1)
  refine htor ⟨mkC2_mem_torusC2_iff.mpr ⟨one_ne_zero, one_ne_zero⟩, ?_, ?_, ?_, ?_⟩
  · rw [hs1]; simp
  · rw [hff_s2]; simp [s2Main]
  · rw [hff_s3]; simp [s2Main]
  · rw [hff_f]; simp

/-! ### Theorem 1.3: None of the implications in Figure 1 is an equivalence -/

/-- Theorem 1.3 (`\label{teo:examples}`, line 441): none of the ten forward implications across
Figure 1(a) (weak diagram) and Figure 1(b) (strong diagram) is an equivalence, even when restricted
to mixed polynomials vanishing and singular at the origin. -/
theorem theorem_1_3_diagram_irreversible :
    (¬ ∀ f : MixedPolynomial, evalMixed f 0 = 0 → (0 : C2) ∈ singularSet f →
        IsIND f → IsConvenient f ∧ IsND f) ∧
    (¬ ∀ f : MixedPolynomial, evalMixed f 0 = 0 → (0 : C2) ∈ singularSet f →
        IsPND f → IsIND f) ∧
    (¬ ∀ f : MixedPolynomial, evalMixed f 0 = 0 → (0 : C2) ∈ singularSet f →
        HasWeaklyIsolatedSingularity f → IsPND f) ∧
    (¬ ∀ f : MixedPolynomial, evalMixed f 0 = 0 → (0 : C2) ∈ singularSet f →
        HasWeaklyIsolatedSingularity f → IsConvenient f ∧ IsND f) ∧
    (¬ ∀ f : MixedPolynomial, evalMixed f 0 = 0 → (0 : C2) ∈ singularSet f →
        HasWeaklyIsolatedSingularity f → IsIND f) ∧
    (¬ ∀ f : MixedPolynomial, evalMixed f 0 = 0 → (0 : C2) ∈ singularSet f →
        IsSIND f → IsConvenient f ∧ IsSND f) ∧
    (¬ ∀ f : MixedPolynomial, evalMixed f 0 = 0 → (0 : C2) ∈ singularSet f →
        IsSPND f → IsSIND f) ∧
    (¬ ∀ f : MixedPolynomial, evalMixed f 0 = 0 → (0 : C2) ∈ singularSet f →
        HasIsolatedSingularity f → IsSPND f) ∧
    (¬ ∀ f : MixedPolynomial, evalMixed f 0 = 0 → (0 : C2) ∈ singularSet f →
        HasIsolatedSingularity f → IsConvenient f ∧ IsSND f) ∧
    (¬ ∀ f : MixedPolynomial, evalMixed f 0 = 0 → (0 : C2) ∈ singularSet f →
        HasIsolatedSingularity f → IsSIND f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact holoNonConvPoly_not_isConvenient
      (h holoNonConvPoly holoNonConvPoly_eval_zero holoNonConvPoly_zero_mem_singularSet
        holoNonConvPoly_isIND).1
  · intro h
    exact ex33Poly_not_isIND
      (h ex33Poly ex33Poly_eval_zero ex33Poly_zero_mem_singularSet ex33Poly_isPND)
  · intro h
    exact degIsolatedPoly_not_isPND
      (h degIsolatedPoly degIsolatedPoly_eval_zero degIsolatedPoly_zero_mem_singularSet
        degIsolatedPoly_hasWeaklyIsolatedSingularity)
  · intro h
    exact holoNonConvPoly_not_isConvenient
      (h holoNonConvPoly holoNonConvPoly_eval_zero holoNonConvPoly_zero_mem_singularSet
        (hasWeaklyIsolatedSingularity_of_isPND (isPND_of_isIND holoNonConvPoly_isIND)
          holoNonConvPoly_eval_zero holoNonConvPoly_zero_mem_singularSet)).1
  · intro h
    exact ex33Poly_not_isIND
      (h ex33Poly ex33Poly_eval_zero ex33Poly_zero_mem_singularSet
        ex33Poly_hasWeaklyIsolatedSingularity)
  · intro h
    exact holoNonConvPoly_not_isConvenient
      (h holoNonConvPoly holoNonConvPoly_eval_zero holoNonConvPoly_zero_mem_singularSet
        holoNonConvPoly_isSIND).1
  · intro h
    exact spndNotSindPoly_not_isSIND
      (h spndNotSindPoly spndNotSindPoly_eval_zero spndNotSindPoly_zero_mem_singularSet
        spndNotSindPoly_isSPND)
  · intro h
    exact degIsolatedPoly_not_isPND
      (h degIsolatedPoly degIsolatedPoly_eval_zero degIsolatedPoly_zero_mem_singularSet
        degIsolatedPoly_hasIsolatedSingularity).isPND
  · intro h
    exact holoNonConvPoly_not_isConvenient
      (h holoNonConvPoly holoNonConvPoly_eval_zero holoNonConvPoly_zero_mem_singularSet
        (hasIsolatedSingularity_of_isSPND (isSPND_of_isSIND holoNonConvPoly_isSIND)
          holoNonConvPoly_zero_mem_singularSet)).1
  · intro h
    exact spndNotSindPoly_not_isSIND
      (h spndNotSindPoly spndNotSindPoly_eval_zero spndNotSindPoly_zero_mem_singularSet
        spndNotSindPoly_hasIsolatedSingularity)

end Papers.arxiv_2306_02905

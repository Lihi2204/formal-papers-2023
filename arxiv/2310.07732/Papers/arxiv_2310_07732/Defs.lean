module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shelby Cox, Mark Curiel, "The tropical
   polytope is the set of all weighted tropical Fermat-Weber points", arXiv:2310.07732v2,
   https://arxiv.org/abs/2310.07732. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Tropical.Hypersurface.Defs
public import PaperLib.Analysis.Convex.CenteredLogRatio
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Preliminaries for the Weighted Asymmetric Tropical Fermat–Weber Problem

This module formalizes Section 2 (`sec:background`) of Shelby Cox and Mark Curiel,
*The tropical polytope is the set of all weighted tropical Fermat–Weber points*
(`arXiv:2310.07732v2`, under standard Lean axioms):

1. **Tropical Projective Torus and Zero-Sum Hyperplane**:
   `onesSubmodule`, `TropProjTorus`, `toTropProjTorus`, the canonical linear equivalence
   `tropProjTorusEquivZeroSum` onto `Convexity.zeroSumHyperplane (Fin n)`, and `zeroSumRep`.
2. **Asymmetric Tropical Distance** (`defn:asym-dist`, `eqn:asym-dist-defn`,
   `eqn:asym-dist-H0-defn`): `asymTropDistVec` and its quotient descent `asymTropDist`,
   nonnegativity, self-vanishing, identity of indiscernibles for `0 < n`, and the triangle
   inequality.
3. **Weighted Asymmetric Tropical Fermat–Weber Set** (`defn:FW`, `eqn:fw-sum`):
   `IsPosWeights`, `IsWeightVector`, `fwObjective`, `fermatWeberSet`, `fermatWeberSetH0`,
   positive-scaling invariance `fermatWeberSet_smul_pos`, and weight normalization.
4. **Tropical Linear Forms, Weighted Signomials, and `prop:trop-sig`**:
   `tropLinearForm`, `newtonPolytope_tropLinearForm`, `weightedFWSignomialFun`, and the
   minimizer equivalence `prop_trop_sig`.
5. **Min-Tropical Convex Hull and Covector Cells** (`defn:tconv`, `eqn:tconv-defn`):
   `minTropConvVec`, `minTropConv`, `covectorCellVec`, `covectorCell`, representative
   independence, and the covering-covector characterization `mem_minTropConv_iff`.
6. **Running Example `ex:running-ex`**:
   two-point configuration `V = [(0, 0, 0), (1, -1, 0)]` with weights `(1/3, 2/3)`,
   nine-term expansion, dominance of the three redundant terms, and the corrected six-term
   max-plus formula (`weightedFWSignomialFun_runningEx`).
-/

public section

namespace Papers.arxiv_2310_07732

/-! ### 1. Tropical projective torus and zero-sum hyperplane -/

section TropProjTorus

/-- Lineality subspace $\mathbb{R}\mathbf{1}_n \le \mathbb{R}^n$. -/
def onesSubmodule (n : ℕ) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ {(1 : Fin n → ℝ)}

/-- Defining formula for `onesSubmodule`. -/
lemma onesSubmodule_def (n : ℕ) : onesSubmodule n = Submodule.span ℝ {(1 : Fin n → ℝ)} := by rfl

/-- Membership in `onesSubmodule n` holds iff `x = c • (1 : Fin n → ℝ)` for some `c : ℝ`. -/
@[simp, grind =] lemma mem_onesSubmodule_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ onesSubmodule n ↔ ∃ c : ℝ, x = c • (1 : Fin n → ℝ) := by
  rw [onesSubmodule_def, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

/-- `(1 : Fin n → ℝ)` belongs to `onesSubmodule n`. -/
lemma one_mem_onesSubmodule (n : ℕ) : (1 : Fin n → ℝ) ∈ onesSubmodule n :=
  mem_onesSubmodule_iff.mpr ⟨1, (one_smul ℝ (1 : Fin n → ℝ)).symm⟩

/-- Every scalar multiple `c • (1 : Fin n → ℝ)` belongs to `onesSubmodule n`. -/
lemma smul_one_mem_onesSubmodule (n : ℕ) (c : ℝ) : c • (1 : Fin n → ℝ) ∈ onesSubmodule n :=
  mem_onesSubmodule_iff.mpr ⟨c, rfl⟩

/-- The **tropical projective torus** $\mathbb{R}^n / \mathbb{R}\mathbf{1}_n$. -/
abbrev TropProjTorus (n : ℕ) : Type := (Fin n → ℝ) ⧸ onesSubmodule n

/-- Canonical quotient projection $\mathbb{R}^n \to \mathbb{R}^n / \mathbb{R}\mathbf{1}_n$. -/
def toTropProjTorus (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] TropProjTorus n :=
  (onesSubmodule n).mkQ

/-- Defining formula for `toTropProjTorus`. -/
lemma toTropProjTorus_def (n : ℕ) : toTropProjTorus n = (onesSubmodule n).mkQ := by rfl

/-- Pointwise evaluation of `toTropProjTorus n` as the submodule quotient map. -/
lemma toTropProjTorus_apply (n : ℕ) (x : Fin n → ℝ) :
    toTropProjTorus n x = Submodule.Quotient.mk x := by rfl

/-- `toTropProjTorus n` is surjective. -/
lemma toTropProjTorus_surjective (n : ℕ) : Function.Surjective (toTropProjTorus n) :=
  (onesSubmodule n).mkQ_surjective

/-- Two vectors in $\mathbb{R}^n$ have the same image in `TropProjTorus n` iff their difference is
a scalar multiple of `1 : Fin n → ℝ`. -/
lemma toTropProjTorus_eq_iff {n : ℕ} {x y : Fin n → ℝ} :
    toTropProjTorus n x = toTropProjTorus n y ↔ ∃ c : ℝ, x - y = c • (1 : Fin n → ℝ) := by
  rw [toTropProjTorus_apply, toTropProjTorus_apply, Submodule.Quotient.eq, mem_onesSubmodule_iff]

/-- Shifting by `c • (1 : Fin n → ℝ)` on the right preserves `toTropProjTorus`. -/
@[simp] lemma toTropProjTorus_add_smul_one {n : ℕ} (x : Fin n → ℝ) (c : ℝ) :
    toTropProjTorus n (x + c • (1 : Fin n → ℝ)) = toTropProjTorus n x :=
  toTropProjTorus_eq_iff.mpr ⟨c, by simp⟩

/-- Shifting by `c • (1 : Fin n → ℝ)` on the left preserves `toTropProjTorus`. -/
@[simp] lemma toTropProjTorus_smul_one_add {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    toTropProjTorus n (c • (1 : Fin n → ℝ) + x) = toTropProjTorus n x := by
  rw [add_comm, toTropProjTorus_add_smul_one]

private lemma onesSubmodule_le_ker_zeroSumProj {n : ℕ} [Nonempty (Fin n)] :
    onesSubmodule n ≤ LinearMap.ker (Convexity.zeroSumProj (Fin n)).toLinearMap := by
  intro x hx
  obtain ⟨c, rfl⟩ := mem_onesSubmodule_iff.mp hx
  rw [LinearMap.mem_ker]
  ext i
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ‹_›).ne'
  simp only [ContinuousLinearMap.coe_coe, Convexity.zeroSumProj_apply, Pi.smul_apply,
    Pi.one_apply, smul_eq_mul, mul_one, Fintype.card_fin, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, mul_div_cancel_left₀ _ hn0, sub_self, Submodule.coe_zero, Pi.zero_apply]

/-- Canonical linear equivalence `TropProjTorus n ≃ₗ[ℝ] Convexity.zeroSumHyperplane (Fin n)`
for `0 < n`, mapping `[x]` to `x - ((∑ i, x i) / n) • 1`. -/
noncomputable def tropProjTorusEquivZeroSum {n : ℕ} (hn : 0 < n) :
    TropProjTorus n ≃ₗ[ℝ] Convexity.zeroSumHyperplane (Fin n) :=
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  LinearEquiv.ofLinearMap
    ((onesSubmodule n).liftQ (Convexity.zeroSumProj (Fin n)).toLinearMap
      onesSubmodule_le_ker_zeroSumProj)
    ((toTropProjTorus n).comp (Convexity.zeroSumHyperplane (Fin n)).subtype)
    (by
      ext x i
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, toTropProjTorus_apply,
        Submodule.liftQ_apply, ContinuousLinearMap.coe_coe, Convexity.zeroSumProj_of_mem x.2,
        LinearMap.id_apply])
    (LinearMap.ext fun p ↦ Submodule.Quotient.induction_on _ p fun x ↦ by
      simp only [LinearMap.comp_apply, Submodule.liftQ_apply, Submodule.coe_subtype,
        ContinuousLinearMap.coe_coe, LinearMap.id_apply]
      have hsplit :
          ((Convexity.zeroSumProj (Fin n) x :
              Convexity.zeroSumHyperplane (Fin n)) : Fin n → ℝ) =
            x + (-((∑ i, x i) / (n : ℝ))) • (1 : Fin n → ℝ) := by
        ext i; simp [Convexity.zeroSumProj_apply, sub_eq_add_neg]
      change toTropProjTorus n _ = Submodule.Quotient.mk x
      rw [hsplit, toTropProjTorus_add_smul_one, toTropProjTorus_apply])

/-- Defining formula for `tropProjTorusEquivZeroSum`. -/
lemma tropProjTorusEquivZeroSum_def {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    (tropProjTorusEquivZeroSum hn (toTropProjTorus n x) : Fin n → ℝ) =
      x - ((∑ i, x i) / (n : ℝ)) • (1 : Fin n → ℝ) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  ext i
  simp [tropProjTorusEquivZeroSum, toTropProjTorus_apply, Convexity.zeroSumProj_apply]

/-- Underlying vector of `tropProjTorusEquivZeroSum hn` applied to a quotient class `[x]`. -/
@[simp, grind =] lemma coe_tropProjTorusEquivZeroSum_mk {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ((tropProjTorusEquivZeroSum hn (Submodule.Quotient.mk x) :
        Convexity.zeroSumHyperplane (Fin n)) : Fin n → ℝ) =
      x - ((∑ i, x i) / (n : ℝ)) • (1 : Fin n → ℝ) :=
  tropProjTorusEquivZeroSum_def hn x

/-- Evaluation of `(tropProjTorusEquivZeroSum hn).symm` on
`x : Convexity.zeroSumHyperplane (Fin n)`. -/
@[simp, grind =] lemma tropProjTorusEquivZeroSum_symm_apply {n : ℕ} (hn : 0 < n)
    (x : Convexity.zeroSumHyperplane (Fin n)) :
    (tropProjTorusEquivZeroSum hn).symm x = toTropProjTorus n (x : Fin n → ℝ) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rfl

/-- Unique representative of a point in `TropProjTorus n` inside
`Convexity.zeroSumHyperplane (Fin n)`. -/
noncomputable def zeroSumRep {n : ℕ} (hn : 0 < n) : TropProjTorus n →ₗ[ℝ] (Fin n → ℝ) :=
  (Convexity.zeroSumHyperplane (Fin n)).subtype.comp (tropProjTorusEquivZeroSum hn).toLinearMap

/-- Defining formula for `zeroSumRep`. -/
lemma zeroSumRep_def {n : ℕ} (hn : 0 < n) (x : TropProjTorus n) :
    zeroSumRep hn x = (tropProjTorusEquivZeroSum hn x : Fin n → ℝ) := by rfl

/-- Explicit formula for `zeroSumRep hn` on `toTropProjTorus n x`. -/
@[simp, grind =] lemma zeroSumRep_toTropProjTorus {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    zeroSumRep hn (toTropProjTorus n x) = x - ((∑ i, x i) / (n : ℝ)) • (1 : Fin n → ℝ) :=
  tropProjTorusEquivZeroSum_def hn x

/-- `zeroSumRep hn x` lies in `Convexity.zeroSumHyperplane (Fin n)`. -/
lemma zeroSumRep_mem_zeroSumHyperplane {n : ℕ} (hn : 0 < n) (x : TropProjTorus n) :
    zeroSumRep hn x ∈ Convexity.zeroSumHyperplane (Fin n) :=
  (tropProjTorusEquivZeroSum hn x).2

/-- On `x ∈ Convexity.zeroSumHyperplane (Fin n)`, `zeroSumRep hn (toTropProjTorus n x) = x`. -/
lemma zeroSumRep_toTropProjTorus_of_mem {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : x ∈ Convexity.zeroSumHyperplane (Fin n)) :
    zeroSumRep hn (toTropProjTorus n x) = x := by
  rw [zeroSumRep_toTropProjTorus, Convexity.mem_zeroSumHyperplane.mp hx, zero_div, zero_smul,
    sub_zero]

/-- Projecting `zeroSumRep hn x` back to `TropProjTorus n` recovers `x`. -/
@[simp] lemma toTropProjTorus_zeroSumRep {n : ℕ} (hn : 0 < n) (x : TropProjTorus n) :
    toTropProjTorus n (zeroSumRep hn x) = x := by
  change (tropProjTorusEquivZeroSum hn).symm (tropProjTorusEquivZeroSum hn x) = x
  simp

/-- `zeroSumRep hn` is injective. -/
lemma zeroSumRep_injective {n : ℕ} (hn : 0 < n) : Function.Injective (zeroSumRep hn) :=
  Subtype.coe_injective.comp (tropProjTorusEquivZeroSum hn).injective

end TropProjTorus

/-! ### 2. Asymmetric tropical distance (`defn:asym-dist`) -/

section AsymTropDist

/-- Vector-level asymmetric tropical distance
$d_\Delta(x, y) = n \max_{i} (x_i - y_i) + \sum_{i} (y_i - x_i)$ (`eqn:asym-dist-defn`). -/
noncomputable def asymTropDistVec (n : ℕ) (x y : Fin n → ℝ) : ℝ :=
  if h : 0 < n then
    (n : ℝ) * (Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun i ↦ x i - y i) +
      ∑ i, (y i - x i)
  else 0

/-- Defining formula for `asymTropDistVec`. -/
lemma asymTropDistVec_def (n : ℕ) (x y : Fin n → ℝ) :
    asymTropDistVec n x y =
      if h : 0 < n then
        (n : ℝ) * (Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun i ↦ x i - y i) +
          ∑ i, (y i - x i)
      else 0 := by rfl

/-- Formula for `asymTropDistVec` when `0 < n`. -/
lemma asymTropDistVec_of_pos {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) :
    asymTropDistVec n x y =
      (n : ℝ) * (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i ↦ x i - y i) +
        ∑ i, (y i - x i) := by
  rw [asymTropDistVec_def]
  split_ifs
  rfl

/-- In dimension `0`, `asymTropDistVec` vanishes. -/
@[simp] lemma asymTropDistVec_zero (x y : Fin 0 → ℝ) : asymTropDistVec 0 x y = 0 := by
  simp [asymTropDistVec_def]

private lemma finset_sup'_add_const {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (r : ℝ) :
    s.sup' hs (fun i ↦ f i + r) = s.sup' hs f + r := by
  refine le_antisymm (Finset.sup'_le hs _ fun i hi ↦ add_le_add_left (Finset.le_sup' f hi) r) ?_
  have hle : s.sup' hs f ≤ s.sup' hs (fun i ↦ f i + r) - r :=
    Finset.sup'_le hs _ fun i hi ↦ by linarith [Finset.le_sup' (fun j ↦ f j + r) hi]
  linarith

/-- `asymTropDistVec` is invariant under shifting either argument by a multiple of
`(1 : Fin n → ℝ)`. -/
lemma asymTropDistVec_add_smul_one (n : ℕ) (x y : Fin n → ℝ) (c d : ℝ) :
    asymTropDistVec n (x + c • (1 : Fin n → ℝ)) (y + d • (1 : Fin n → ℝ)) =
      asymTropDistVec n x y := by
  by_cases hn : 0 < n
  · rw [asymTropDistVec_of_pos hn, asymTropDistVec_of_pos hn]
    have hfun1 : (fun i ↦ (x + c • (1 : Fin n → ℝ)) i - (y + d • (1 : Fin n → ℝ)) i) =
        fun i ↦ (x i - y i) + (c - d) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]; ring
    have hsup :
        (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i ↦
          (x + c • (1 : Fin n → ℝ)) i - (y + d • (1 : Fin n → ℝ)) i) =
        (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i ↦ x i - y i) + (c - d) := by
      simpa only [hfun1] using
        finset_sup'_add_const Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ x i - y i) (c - d)
    have hfun2 : (fun i ↦ (y + d • (1 : Fin n → ℝ)) i - (x + c • (1 : Fin n → ℝ)) i) =
        fun i ↦ (y i - x i) - (c - d) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]; ring
    have hsum : ∑ i, ((y + d • (1 : Fin n → ℝ)) i - (x + c • (1 : Fin n → ℝ)) i) =
        ∑ i, (y i - x i) - (n : ℝ) * (c - d) := by
      simp_rw [hfun2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    rw [hsup, hsum]
    ring
  · simp [asymTropDistVec, hn]

/-- `asymTropDistVec` is invariant under replacing arguments by `onesSubmodule`-equivalent
representatives. -/
lemma asymTropDistVec_eq_of_sub_mem {n : ℕ} {x₁ x₂ y₁ y₂ : Fin n → ℝ}
    (hx : x₁ - x₂ ∈ onesSubmodule n) (hy : y₁ - y₂ ∈ onesSubmodule n) :
    asymTropDistVec n x₁ y₁ = asymTropDistVec n x₂ y₂ := by
  obtain ⟨c, hcx⟩ := mem_onesSubmodule_iff.mp hx
  obtain ⟨d, hcy⟩ := mem_onesSubmodule_iff.mp hy
  have hx1 : x₁ = x₂ + c • (1 : Fin n → ℝ) := eq_add_of_sub_eq' hcx
  have hy1 : y₁ = y₂ + d • (1 : Fin n → ℝ) := eq_add_of_sub_eq' hcy
  rw [hx1, hy1, asymTropDistVec_add_smul_one]

/-- The **asymmetric tropical distance** $d_\Delta(x, y)$ on `TropProjTorus n`
(`defn:asym-dist`, `eqn:asym-dist-defn`). -/
noncomputable def asymTropDist {n : ℕ} (x y : TropProjTorus n) : ℝ :=
  Quotient.lift₂ (asymTropDistVec n)
    (fun _x₁ _y₁ _x₂ _y₂ hx hy ↦ asymTropDistVec_eq_of_sub_mem
      ((Submodule.Quotient.eq (onesSubmodule n)).mp (Quotient.sound hx))
      ((Submodule.Quotient.eq (onesSubmodule n)).mp (Quotient.sound hy)))
    x y

/-- Defining formula for `asymTropDist`. -/
lemma asymTropDist_def {n : ℕ} (x y : TropProjTorus n) :
    asymTropDist x y = Quotient.lift₂ (asymTropDistVec n)
      (fun _x₁ _y₁ _x₂ _y₂ hx hy ↦ asymTropDistVec_eq_of_sub_mem
        ((Submodule.Quotient.eq (onesSubmodule n)).mp (Quotient.sound hx))
        ((Submodule.Quotient.eq (onesSubmodule n)).mp (Quotient.sound hy)))
      x y := by rfl

/-- Evaluation of `asymTropDist` on quotient classes `Submodule.Quotient.mk`. -/
@[simp, grind =] lemma asymTropDist_mk {n : ℕ} (x y : Fin n → ℝ) :
    asymTropDist (Submodule.Quotient.mk x : TropProjTorus n)
      (Submodule.Quotient.mk y : TropProjTorus n) = asymTropDistVec n x y := by rfl

/-- Evaluation of `asymTropDist` on projections `toTropProjTorus n`. -/
@[simp] lemma asymTropDist_toTropProjTorus {n : ℕ} (x y : Fin n → ℝ) :
    asymTropDist (toTropProjTorus n x) (toTropProjTorus n y) = asymTropDistVec n x y := by rfl

/-- Simplified formula `eqn:asym-dist-H0-defn` on `Convexity.zeroSumHyperplane (Fin n)`:
$d_\Delta(x, y) = n \max_{i} (x_i - y_i)$. -/
theorem asymTropDist_zeroSum {n : ℕ} (hn : 0 < n) {x y : Fin n → ℝ}
    (hx : x ∈ Convexity.zeroSumHyperplane (Fin n))
    (hy : y ∈ Convexity.zeroSumHyperplane (Fin n)) :
    asymTropDist (toTropProjTorus n x) (toTropProjTorus n y) =
      (n : ℝ) * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ x i - y i) := by
  rw [asymTropDist_toTropProjTorus, asymTropDistVec_of_pos hn]
  have hsum : ∑ i, (y i - x i) = 0 := by
    rw [Finset.sum_sub_distrib, Convexity.mem_zeroSumHyperplane.mp hy,
      Convexity.mem_zeroSumHyperplane.mp hx, sub_zero]
  rw [hsum, add_zero]

/-- Expression for `asymTropDist x y` in terms of the canonical
`Convexity.zeroSumHyperplane (Fin n)` representatives `zeroSumRep hn x` and `zeroSumRep hn y`. -/
theorem asymTropDist_eq_zeroSumRep {n : ℕ} (hn : 0 < n) (x y : TropProjTorus n) :
    asymTropDist x y =
      (n : ℝ) * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i ↦ zeroSumRep hn x i - zeroSumRep hn y i) := by
  have h := asymTropDist_zeroSum hn
    (zeroSumRep_mem_zeroSumHyperplane hn x) (zeroSumRep_mem_zeroSumHyperplane hn y)
  simpa only [toTropProjTorus_zeroSumRep] using h

/-- The asymmetric tropical distance is nonnegative. -/
theorem asymTropDist_nonneg {n : ℕ} (x y : TropProjTorus n) : 0 ≤ asymTropDist x y := by
  refine Submodule.Quotient.induction_on _ x fun a ↦
    Submodule.Quotient.induction_on _ y fun b ↦ ?_
  rw [asymTropDist_mk]
  by_cases hn : 0 < n
  · rw [asymTropDistVec_of_pos hn]
    set M := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ a i - b i)
    have hle : ∑ i : Fin n, (a i - b i) ≤ (n : ℝ) * M := by
      calc ∑ i : Fin n, (a i - b i)
          ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ ↦
            Finset.le_sup' (fun j ↦ a j - b j) (Finset.mem_univ i)
        _ = (n : ℝ) * M := by simp [nsmul_eq_mul]
    have hsum : ∑ i : Fin n, (b i - a i) = -∑ i : Fin n, (a i - b i) := by
      simp_rw [← Finset.sum_neg_distrib, neg_sub]
    linarith
  · simp [asymTropDistVec, hn]

/-- Self-distance vanishes: `asymTropDist x x = 0`. -/
@[simp] theorem asymTropDist_self {n : ℕ} (x : TropProjTorus n) : asymTropDist x x = 0 := by
  refine Submodule.Quotient.induction_on _ x fun a ↦ ?_
  rw [asymTropDist_mk]
  by_cases hn : 0 < n
  · rw [asymTropDistVec_of_pos hn]
    have hsup :
        Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ a i - a i) = 0 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (sub_self (a i)).le) ?_
      simpa [sub_self] using
        Finset.le_sup' (fun i : Fin n ↦ a i - a i) (Finset.mem_univ ⟨0, hn⟩)
    rw [hsup]
    simp
  · simp [asymTropDistVec, hn]

/-- For `0 < n`, `asymTropDist x y = 0` iff `x = y`. -/
theorem asymTropDist_eq_zero_iff {n : ℕ} (hn : 0 < n) {x y : TropProjTorus n} :
    asymTropDist x y = 0 ↔ x = y := by
  refine Submodule.Quotient.induction_on _ x fun a ↦
    Submodule.Quotient.induction_on _ y fun b ↦ ?_
  rw [asymTropDist_mk, asymTropDistVec_of_pos hn]
  let M := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ a i - b i)
  have hrewrite : (n : ℝ) * M + ∑ i : Fin n, (b i - a i) =
      ∑ i : Fin n, (M - (a i - b i)) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hneg : ∑ i : Fin n, (b i - a i) = -∑ i : Fin n, (a i - b i) := by
      simp_rw [← Finset.sum_neg_distrib, neg_sub]
    linarith
  rw [hrewrite, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    sub_nonneg.mpr (Finset.le_sup' (fun j ↦ a j - b j) (Finset.mem_univ i))]
  constructor
  · intro h
    rw [← toTropProjTorus_apply, ← toTropProjTorus_apply, toTropProjTorus_eq_iff]
    refine ⟨M, funext fun i ↦ ?_⟩
    have hi : M - (a i - b i) = 0 := h i (Finset.mem_univ i)
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    linarith
  · intro h i _
    rw [← toTropProjTorus_apply, ← toTropProjTorus_apply, toTropProjTorus_eq_iff] at h
    obtain ⟨c, hc⟩ := h
    have hconst : ∀ j, a j - b j = c := fun j ↦ by
      have := congrFun hc j
      simpa only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] using this
    have hM : M = c := by
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ (hconst j).le) ?_
      rw [← hconst ⟨0, hn⟩]
      exact Finset.le_sup' (fun j ↦ a j - b j) (Finset.mem_univ ⟨0, hn⟩)
    change M - (a i - b i) = 0
    rw [hM, hconst i, sub_self]

/-- Asymmetric triangle inequality: `asymTropDist x z ≤ asymTropDist x y + asymTropDist y z`. -/
theorem asymTropDist_triangle {n : ℕ} (x y z : TropProjTorus n) :
    asymTropDist x z ≤ asymTropDist x y + asymTropDist y z := by
  refine Submodule.Quotient.induction_on _ x fun a ↦
    Submodule.Quotient.induction_on _ y fun b ↦
    Submodule.Quotient.induction_on _ z fun c ↦ ?_
  simp only [asymTropDist_mk]
  by_cases hn : 0 < n
  · rw [asymTropDistVec_of_pos hn, asymTropDistVec_of_pos hn, asymTropDistVec_of_pos hn]
    have hsup : Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ a i - c i) ≤
        Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ a i - b i) +
        Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ b i - c i) := by
      refine Finset.sup'_le _ _ fun i hi ↦ ?_
      have hab := Finset.le_sup' (fun j ↦ a j - b j) hi
      have hbc := Finset.le_sup' (fun j ↦ b j - c j) hi
      linarith
    have hsum : ∑ i : Fin n, (c i - a i) =
        ∑ i : Fin n, (b i - a i) + ∑ i : Fin n, (c i - b i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  · simp [asymTropDistVec, hn]

end AsymTropDist

/-! ### 3. Weighted asymmetric tropical Fermat–Weber set (`defn:FW`) -/

section FermatWeber

/-- Predicate asserting that all weights `w i` are strictly positive. -/
def IsPosWeights {m : ℕ} (w : Fin m → ℝ) : Prop := ∀ i, 0 < w i

/-- Defining formula for `IsPosWeights`. -/
lemma isPosWeights_def {m : ℕ} (w : Fin m → ℝ) : IsPosWeights w = (∀ i, 0 < w i) := by rfl

/-- Equivalence unfolding `IsPosWeights`. -/
@[simp, grind =] lemma isPosWeights_iff {m : ℕ} {w : Fin m → ℝ} :
    IsPosWeights w ↔ ∀ i, 0 < w i := Iff.rfl

/-- Normalized weight vector predicate: membership in `Convexity.openSimplex (Fin m)`
(`(∀ i, 0 < w i) ∧ ∑ i, w i = 1`). -/
def IsWeightVector {m : ℕ} (w : Fin m → ℝ) : Prop := w ∈ Convexity.openSimplex (Fin m)

/-- Defining formula for `IsWeightVector`. -/
lemma isWeightVector_def {m : ℕ} (w : Fin m → ℝ) :
    IsWeightVector w = (w ∈ Convexity.openSimplex (Fin m)) := by rfl

/-- Equivalence unfolding `IsWeightVector`. -/
@[simp, grind =] lemma isWeightVector_iff {m : ℕ} {w : Fin m → ℝ} :
    IsWeightVector w ↔ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 :=
  Convexity.mem_openSimplex_iff

/-- Every normalized weight vector has strictly positive entries. -/
lemma IsWeightVector.isPosWeights {m : ℕ} {w : Fin m → ℝ} (hw : IsWeightVector w) :
    IsPosWeights w :=
  (isWeightVector_iff.mp hw).1

/-- Every normalized weight vector sums to `1`. -/
lemma IsWeightVector.sum_eq_one {m : ℕ} {w : Fin m → ℝ} (hw : IsWeightVector w) :
    ∑ i, w i = 1 :=
  (isWeightVector_iff.mp hw).2

/-- Weighted asymmetric tropical Fermat–Weber objective (`eqn:fw-sum`):
$\frac{1}{m} \sum_{i=1}^m w_i d_\Delta(x, v_i)$. -/
noncomputable def fwObjective {m n : ℕ} (V : Fin m → TropProjTorus n) (w : Fin m → ℝ)
    (x : TropProjTorus n) : ℝ :=
  ((m : ℝ)⁻¹) * ∑ i, w i * asymTropDist x (V i)

/-- Defining formula for `fwObjective`. -/
lemma fwObjective_def {m n : ℕ} (V : Fin m → TropProjTorus n) (w : Fin m → ℝ)
    (x : TropProjTorus n) :
    fwObjective V w x = ((m : ℝ)⁻¹) * ∑ i, w i * asymTropDist x (V i) := by rfl

/-- Evaluation formula for `fwObjective`. -/
@[simp, grind =] lemma fwObjective_apply {m n : ℕ} (V : Fin m → TropProjTorus n)
    (w : Fin m → ℝ) (x : TropProjTorus n) :
    fwObjective V w x = ((m : ℝ)⁻¹) * ∑ i, w i * asymTropDist x (V i) := by rfl

/-- Comparing `fwObjective` is equivalent to comparing the unscaled sum
`∑ i, w i * asymTropDist x (V i)`. -/
lemma fwObjective_le_iff_sum_le {m n : ℕ} (V : Fin m → TropProjTorus n) (w : Fin m → ℝ)
    (x y : TropProjTorus n) :
    fwObjective V w x ≤ fwObjective V w y ↔
      ∑ i, w i * asymTropDist x (V i) ≤ ∑ i, w i * asymTropDist y (V i) := by
  by_cases hm : m = 0
  · subst hm; simp [fwObjective]
  · have hpos : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))
    simp only [fwObjective_apply]
    exact mul_le_mul_iff_right₀ hpos

/-- `fwObjective` is homogeneous of degree `1` in the weight vector `w`. -/
lemma fwObjective_smul {m n : ℕ} (V : Fin m → TropProjTorus n) (w : Fin m → ℝ) (c : ℝ)
    (x : TropProjTorus n) :
    fwObjective V (c • w) x = c * fwObjective V w x := by
  simp only [fwObjective_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- The **weighted asymmetric tropical Fermat–Weber set** $\mathrm{FW}(V, \mathbf{w})$ on
`TropProjTorus n` (`defn:FW`, `eqn:fw-sum`). -/
noncomputable def fermatWeberSet {m n : ℕ} (V : Fin m → TropProjTorus n) (w : Fin m → ℝ) :
    Set (TropProjTorus n) :=
  {x | ∀ y, fwObjective V w x ≤ fwObjective V w y}

/-- Defining formula for `fermatWeberSet`. -/
lemma fermatWeberSet_def {m n : ℕ} (V : Fin m → TropProjTorus n) (w : Fin m → ℝ) :
    fermatWeberSet V w = {x | ∀ y, fwObjective V w x ≤ fwObjective V w y} := by rfl

/-- Membership characterization for `fermatWeberSet`. -/
@[simp, grind =] lemma mem_fermatWeberSet_iff {m n : ℕ} {V : Fin m → TropProjTorus n}
    {w : Fin m → ℝ} {x : TropProjTorus n} :
    x ∈ fermatWeberSet V w ↔ ∀ y, fwObjective V w x ≤ fwObjective V w y := Iff.rfl

/-- Unscaled sum characterization for `fermatWeberSet`. -/
lemma mem_fermatWeberSet_iff_sum_le {m n : ℕ} {V : Fin m → TropProjTorus n}
    {w : Fin m → ℝ} {x : TropProjTorus n} :
    x ∈ fermatWeberSet V w ↔
      ∀ y, ∑ i, w i * asymTropDist x (V i) ≤ ∑ i, w i * asymTropDist y (V i) :=
  forall_congr' fun y ↦ fwObjective_le_iff_sum_le V w x y

/-- Weighted asymmetric tropical Fermat–Weber set inside `Convexity.zeroSumHyperplane (Fin n)`. -/
noncomputable def fermatWeberSetH0 {m n : ℕ} (V : Fin m → Convexity.zeroSumHyperplane (Fin n))
    (w : Fin m → ℝ) : Set (Convexity.zeroSumHyperplane (Fin n)) :=
  {x : Convexity.zeroSumHyperplane (Fin n) | ∀ y : Convexity.zeroSumHyperplane (Fin n),
    fwObjective (fun i ↦ toTropProjTorus n (V i : Fin n → ℝ)) w
      (toTropProjTorus n (x : Fin n → ℝ)) ≤
    fwObjective (fun i ↦ toTropProjTorus n (V i : Fin n → ℝ)) w
      (toTropProjTorus n (y : Fin n → ℝ))}

/-- Defining formula for `fermatWeberSetH0`. -/
lemma fermatWeberSetH0_def {m n : ℕ} (V : Fin m → Convexity.zeroSumHyperplane (Fin n))
    (w : Fin m → ℝ) :
    fermatWeberSetH0 V w =
      {x : Convexity.zeroSumHyperplane (Fin n) | ∀ y : Convexity.zeroSumHyperplane (Fin n),
        fwObjective (fun i ↦ toTropProjTorus n (V i : Fin n → ℝ)) w
          (toTropProjTorus n (x : Fin n → ℝ)) ≤
        fwObjective (fun i ↦ toTropProjTorus n (V i : Fin n → ℝ)) w
          (toTropProjTorus n (y : Fin n → ℝ))} := by rfl

/-- Membership characterization for `fermatWeberSetH0`. -/
@[simp, grind =] lemma mem_fermatWeberSetH0_iff {m n : ℕ}
    {V : Fin m → Convexity.zeroSumHyperplane (Fin n)} {w : Fin m → ℝ}
    {x : Convexity.zeroSumHyperplane (Fin n)} :
    x ∈ fermatWeberSetH0 V w ↔ ∀ y : Convexity.zeroSumHyperplane (Fin n),
      fwObjective (fun i ↦ toTropProjTorus n (V i : Fin n → ℝ)) w
        (toTropProjTorus n (x : Fin n → ℝ)) ≤
      fwObjective (fun i ↦ toTropProjTorus n (V i : Fin n → ℝ)) w
        (toTropProjTorus n (y : Fin n → ℝ)) := Iff.rfl

/-- Preimage of `fermatWeberSetH0 V₀ w` under `tropProjTorusEquivZeroSum hn` coincides with
`fermatWeberSet` on the projected points. -/
theorem preimage_fermatWeberSetH0_tropProjTorusEquivZeroSum {m n : ℕ} (hn : 0 < n)
    (V₀ : Fin m → Convexity.zeroSumHyperplane (Fin n)) (w : Fin m → ℝ) :
    (tropProjTorusEquivZeroSum hn) ⁻¹' fermatWeberSetH0 V₀ w =
      fermatWeberSet (fun i ↦ toTropProjTorus n (V₀ i : Fin n → ℝ)) w := by
  ext x
  simp only [Set.mem_preimage, mem_fermatWeberSetH0_iff, mem_fermatWeberSet_iff]
  have hrep : ∀ z : TropProjTorus n,
      toTropProjTorus n
        ((tropProjTorusEquivZeroSum hn z : Convexity.zeroSumHyperplane (Fin n)) : Fin n → ℝ) =
        z := fun z ↦ toTropProjTorus_zeroSumRep hn z
  constructor
  · intro hx y
    simpa only [hrep] using hx (tropProjTorusEquivZeroSum hn y)
  · intro hx y
    simpa only [hrep] using hx (toTropProjTorus n (y : Fin n → ℝ))

/-- Image of `fermatWeberSet V w` under `tropProjTorusEquivZeroSum hn` is `fermatWeberSetH0` on
the `Convexity.zeroSumHyperplane (Fin n)` representatives. -/
theorem image_fermatWeberSet_tropProjTorusEquivZeroSum {m n : ℕ} (hn : 0 < n)
    (V : Fin m → TropProjTorus n) (w : Fin m → ℝ) :
    tropProjTorusEquivZeroSum hn '' fermatWeberSet V w =
      fermatWeberSetH0 (fun i ↦ tropProjTorusEquivZeroSum hn (V i)) w := by
  have hV : (fun i ↦ toTropProjTorus n ((tropProjTorusEquivZeroSum hn (V i) :
      Convexity.zeroSumHyperplane (Fin n)) : Fin n → ℝ)) = V :=
    funext fun i ↦ toTropProjTorus_zeroSumRep hn (V i)
  ext y
  simp only [Set.mem_image, mem_fermatWeberSet_iff, mem_fermatWeberSetH0_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ z
    have hx' := hx (toTropProjTorus n (z : Fin n → ℝ))
    simpa only [hV, ← zeroSumRep_def, toTropProjTorus_zeroSumRep] using hx'
  · intro hy
    refine ⟨toTropProjTorus n (y : Fin n → ℝ), fun z ↦ ?_, ?_⟩
    · have hz := hy (tropProjTorusEquivZeroSum hn z)
      simpa only [hV, ← zeroSumRep_def, toTropProjTorus_zeroSumRep] using hz
    · ext i
      change zeroSumRep hn (toTropProjTorus n (y : Fin n → ℝ)) i = (y : Fin n → ℝ) i
      rw [zeroSumRep_toTropProjTorus_of_mem hn y.2]

/-- Uniform positive rescaling of weights preserves the Fermat–Weber set. -/
theorem fermatWeberSet_smul_pos {m n : ℕ} (V : Fin m → TropProjTorus n) (w : Fin m → ℝ)
    {c : ℝ} (hc : 0 < c) : fermatWeberSet V (c • w) = fermatWeberSet V w := by
  ext x
  simp only [mem_fermatWeberSet_iff, fwObjective_smul]
  exact forall_congr' fun _ ↦ mul_le_mul_iff_right₀ hc

/-- Normalized weight vector `(∑ i, w i)⁻¹ • w`. -/
noncomputable def normalizeWeights {m : ℕ} (w : Fin m → ℝ) : Fin m → ℝ :=
  (∑ i, w i)⁻¹ • w

/-- Defining formula for `normalizeWeights`. -/
lemma normalizeWeights_def {m : ℕ} (w : Fin m → ℝ) :
    normalizeWeights w = (∑ i, w i)⁻¹ • w := by rfl

/-- Coordinatewise formula for `normalizeWeights`. -/
@[simp, grind =] lemma normalizeWeights_apply {m : ℕ} (w : Fin m → ℝ) (i : Fin m) :
    normalizeWeights w i = (∑ j, w j)⁻¹ * w i := by rfl

/-- When `0 < m` and `w` has positive entries, `normalizeWeights w` is a `IsWeightVector`. -/
lemma isWeightVector_normalizeWeights {m : ℕ} (hm : 0 < m) {w : Fin m → ℝ}
    (hw : IsPosWeights w) : IsWeightVector (normalizeWeights w) := by
  have hsum : 0 < ∑ i, w i :=
    Finset.sum_pos (fun i _ ↦ hw i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  rw [isWeightVector_iff]
  refine ⟨fun i ↦ mul_pos (inv_pos.mpr hsum) (hw i), ?_⟩
  simp only [normalizeWeights_apply, ← Finset.mul_sum, inv_mul_cancel₀ hsum.ne']

/-- Normalizing positive weights preserves `fermatWeberSet` when `0 < m`. -/
theorem fermatWeberSet_normalizeWeights {m n : ℕ} (hm : 0 < m)
    (V : Fin m → TropProjTorus n) {w : Fin m → ℝ} (hw : IsPosWeights w) :
    fermatWeberSet V (normalizeWeights w) = fermatWeberSet V w := by
  have hsum : 0 < ∑ i, w i :=
    Finset.sum_pos (fun i _ ↦ hw i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  exact fermatWeberSet_smul_pos V w (inv_pos.mpr hsum)

end FermatWeber

/-! ### 4. Tropical linear forms, weighted signomial, and `prop:trop-sig` -/

section TropSignomial

/-- The tropical linear form centered at $v \in \mathbb{R}^n$:
$f_v(x) = \bigoplus_{j=1}^n (-v_j) \odot x_j$ (`defn:f-V-w`). -/
noncomputable def tropLinearForm {n : ℕ} (v : Fin n → ℝ) : TropicalPolynomial n where
  support := by classical exact Finset.univ.image (fun j : Fin n ↦ Pi.single j (1 : ℝ))
  coeff a := by
    classical exact if h : ∃ j : Fin n, Pi.single j (1 : ℝ) = a
      then -(v (Classical.choose h)) else 0

private lemma pi_single_one_injective (n : ℕ) :
    Function.Injective (fun j : Fin n ↦ Pi.single j (1 : ℝ)) := by
  intro j₁ j₂ h
  have hj := congrFun h j₁
  by_contra hne
  simp [hne] at hj

/-- Support of `tropLinearForm v` as a `Set (Fin n → ℝ)` is the set of standard basis vectors. -/
lemma support_tropLinearForm {n : ℕ} (v : Fin n → ℝ) :
    ((tropLinearForm v).support : Set (Fin n → ℝ)) =
      Set.range (fun j : Fin n ↦ Pi.single j (1 : ℝ)) := by
  classical
  ext a
  simp only [tropLinearForm, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
    Set.mem_range]

/-- Membership characterization for `(tropLinearForm v).support`. -/
@[simp, grind =] lemma mem_support_tropLinearForm_iff {n : ℕ} (v w : Fin n → ℝ) :
    w ∈ (tropLinearForm v).support ↔ ∃ j : Fin n, Pi.single j (1 : ℝ) = w := by
  classical simp [tropLinearForm]

/-- Coefficient of `tropLinearForm v` at the `j`-th standard basis vector is `-v j`. -/
@[simp] lemma coeff_tropLinearForm_single {n : ℕ} (v : Fin n → ℝ) (j : Fin n) :
    (tropLinearForm v).coeff (Pi.single j (1 : ℝ)) = -v j := by
  classical
  have hex : ∃ k : Fin n, (Pi.single k (1 : ℝ) : Fin n → ℝ) = Pi.single j (1 : ℝ) :=
    ⟨j, rfl⟩
  simp only [tropLinearForm, dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg (fun k ↦ -v k) (pi_single_one_injective n (Classical.choose_spec hex))

private lemma dotProduct_single_one {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    dotProduct x (Pi.single j (1 : ℝ)) = x j := by
  simp [dotProduct, Pi.single_apply]

/-- Evaluation formula for `tropLinearForm v` when `0 < n`:
$(f_v)(x) = \max_{j} (x_j - v_j)$. -/
theorem eval_tropLinearForm {n : ℕ} (hn : 0 < n) (v x : Fin n → ℝ) :
    (tropLinearForm v).eval x =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j ↦ x j - v j) := by
  have hne : (tropLinearForm v).support.Nonempty :=
    ⟨Pi.single ⟨0, hn⟩ (1 : ℝ), (mem_support_tropLinearForm_iff v _).mpr ⟨⟨0, hn⟩, rfl⟩⟩
  rw [TropicalPolynomial.eval_eq_sup' hne]
  refine le_antisymm (Finset.sup'_le hne _ fun w hw ↦ ?_)
    (Finset.sup'_le _ _ fun j _ ↦ ?_)
  · obtain ⟨j, rfl⟩ := (mem_support_tropLinearForm_iff v w).mp hw
    rw [coeff_tropLinearForm_single, dotProduct_single_one, neg_add_eq_sub]
    exact Finset.le_sup' (fun k ↦ x k - v k) (Finset.mem_univ j)
  · have hj : (tropLinearForm v).coeff (Pi.single j (1 : ℝ)) +
        dotProduct x (Pi.single j (1 : ℝ)) = x j - v j := by
      rw [coeff_tropLinearForm_single, dotProduct_single_one, neg_add_eq_sub]
    rw [← hj]
    exact Finset.le_sup' (fun w ↦ (tropLinearForm v).coeff w + dotProduct x w)
      ((mem_support_tropLinearForm_iff v _).mpr ⟨j, rfl⟩)

/-- Shifting `x` by `c • (1 : Fin n → ℝ)` shifts `(tropLinearForm v).eval x` by `c` when `0 < n`. -/
lemma eval_tropLinearForm_add_smul_one {n : ℕ} (hn : 0 < n) (v x : Fin n → ℝ) (c : ℝ) :
    (tropLinearForm v).eval (x + c • (1 : Fin n → ℝ)) = (tropLinearForm v).eval x + c := by
  rw [eval_tropLinearForm hn, eval_tropLinearForm hn]
  have hfun : (fun j ↦ (x + c • (1 : Fin n → ℝ)) j - v j) = fun j ↦ (x j - v j) + c := by
    ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]; ring
  simpa only [hfun] using
    finset_sup'_add_const Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j ↦ x j - v j) c

/-- The Newton polytope of `tropLinearForm v` is the standard simplex
$\Delta^{n-1} = \mathrm{conv}(\mathbf{e}_1, \dots, \mathbf{e}_n)$. -/
theorem newtonPolytope_tropLinearForm {n : ℕ} (v : Fin n → ℝ) :
    (tropLinearForm v).newtonPolytope =
      convexHull ℝ (Set.range fun j : Fin n ↦ Pi.single j (1 : ℝ)) := by
  rw [TropicalPolynomial.newtonPolytope_eq, support_tropLinearForm]

/-- Coordinate characterization of the Newton polytope of `tropLinearForm v` as the
canonical standard simplex
`Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)`. -/
theorem newtonPolytope_tropLinearForm_eq_simplex {n : ℕ} (v : Fin n → ℝ) :
    (tropLinearForm v).newtonPolytope =
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights) := by
  rw [newtonPolytope_tropLinearForm]
  have himg : Set.range (fun j : Fin n ↦ Pi.single j (1 : ℝ)) =
      (fun j : Fin n ↦ Pi.single j (1 : ℝ)) '' Set.univ := by simp
  rw [himg]
  ext x
  rw [TauCeti.mem_convexHull_pi_single_iff,
    Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
  simp

/-- Real-valued evaluation of the weighted Fermat–Weber tropical signomial
$f_{V, \mathbf{w}}(x) = \sum_{i=1}^m w_i f_{v_i}(x)$ (`defn:f-V-w`). -/
noncomputable def weightedFWSignomialFun {m n : ℕ} (V : Fin m → Fin n → ℝ) (w : Fin m → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ i, w i * (tropLinearForm (V i)).eval x

/-- Defining formula for `weightedFWSignomialFun`. -/
lemma weightedFWSignomialFun_def {m n : ℕ} (V : Fin m → Fin n → ℝ) (w : Fin m → ℝ)
    (x : Fin n → ℝ) :
    weightedFWSignomialFun V w x = ∑ i, w i * (tropLinearForm (V i)).eval x := by rfl

/-- Evaluation formula for `weightedFWSignomialFun`. -/
@[simp, grind =] lemma weightedFWSignomialFun_apply {m n : ℕ} (V : Fin m → Fin n → ℝ)
    (w : Fin m → ℝ) (x : Fin n → ℝ) :
    weightedFWSignomialFun V w x = ∑ i, w i * (tropLinearForm (V i)).eval x := by rfl

/-- Explicit `Finset.sup'` formula for `weightedFWSignomialFun` when `0 < n`. -/
lemma weightedFWSignomialFun_eq_sum_sup' {m n : ℕ} (hn : 0 < n) (V : Fin m → Fin n → ℝ)
    (w : Fin m → ℝ) (x : Fin n → ℝ) :
    weightedFWSignomialFun V w x =
      ∑ i, w i * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j ↦ x j - V i j) := by
  simp_rw [weightedFWSignomialFun_apply, eval_tropLinearForm hn]

/-- Homogeneity shift of `weightedFWSignomialFun`: adding `c • (1 : Fin n → ℝ)` shifts the
value by `(∑ i, w i) * c` when `0 < n`. -/
lemma weightedFWSignomialFun_add_smul_one {m n : ℕ} (hn : 0 < n) (V : Fin m → Fin n → ℝ)
    (w : Fin m → ℝ) (x : Fin n → ℝ) (c : ℝ) :
    weightedFWSignomialFun V w (x + c • (1 : Fin n → ℝ)) =
      weightedFWSignomialFun V w x + (∑ i, w i) * c := by
  simp only [weightedFWSignomialFun_apply, eval_tropLinearForm_add_smul_one hn, mul_add,
    Finset.sum_add_distrib, Finset.sum_mul]

/-- Exact scaling identity between `weightedFWSignomialFun` and `fwObjective` on
`Convexity.zeroSumHyperplane (Fin n)`:
$f_{V,\mathbf{w}}(x) = \frac{m}{n} \mathrm{FW}_{\mathrm{obj}}(x)$. -/
theorem weightedFWSignomialFun_eq_div_mul_fwObjective {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (V : Fin m → Convexity.zeroSumHyperplane (Fin n)) (w : Fin m → ℝ) {x : Fin n → ℝ}
    (hx : x ∈ Convexity.zeroSumHyperplane (Fin n)) :
    weightedFWSignomialFun (fun i ↦ (V i : Fin n → ℝ)) w x =
      ((m : ℝ) / (n : ℝ)) *
        fwObjective (fun i ↦ toTropProjTorus n (V i : Fin n → ℝ)) w (toTropProjTorus n x) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [weightedFWSignomialFun_eq_sum_sup' hn, fwObjective_apply]
  have hterm : ∀ i : Fin m,
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j ↦ x j - (V i : Fin n → ℝ) j) =
      (n : ℝ)⁻¹ * asymTropDist (toTropProjTorus n x) (toTropProjTorus n (V i : Fin n → ℝ)) := by
    intro i
    rw [asymTropDist_zeroSum hn hx (V i).2, inv_mul_cancel_left₀ hn0]
  simp_rw [hterm, show ∀ i : Fin m, w i * ((n : ℝ)⁻¹ * asymTropDist (toTropProjTorus n x)
      (toTropProjTorus n (V i : Fin n → ℝ))) =
      (n : ℝ)⁻¹ * (w i * asymTropDist (toTropProjTorus n x)
        (toTropProjTorus n (V i : Fin n → ℝ))) from fun i ↦ by ring,
    ← Finset.mul_sum]
  field_simp

/-- Proposition (`prop:trop-sig`): for `0 < m`, `0 < n`,
data `V : Fin m → Convexity.zeroSumHyperplane (Fin n)`, weights `w : Fin m → ℝ`, and
`x ∈ Convexity.zeroSumHyperplane (Fin n)`, `toTropProjTorus n x` is a weighted Fermat–Weber point
iff `x` minimizes `weightedFWSignomialFun` over `Convexity.zeroSumHyperplane (Fin n)`. -/
theorem prop_trop_sig {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (V : Fin m → Convexity.zeroSumHyperplane (Fin n)) (w : Fin m → ℝ)
    {x : Fin n → ℝ} (hx : x ∈ Convexity.zeroSumHyperplane (Fin n)) :
    toTropProjTorus n x ∈ fermatWeberSet (fun i ↦ toTropProjTorus n (V i : Fin n → ℝ)) w ↔
      ∀ y ∈ Convexity.zeroSumHyperplane (Fin n),
        weightedFWSignomialFun (fun i ↦ (V i : Fin n → ℝ)) w x ≤
          weightedFWSignomialFun (fun i ↦ (V i : Fin n → ℝ)) w y := by
  have hpos : (0 : ℝ) < (m : ℝ) / (n : ℝ) :=
    div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)
  rw [mem_fermatWeberSet_iff]
  constructor
  · intro hfw y hy
    rw [weightedFWSignomialFun_eq_div_mul_fwObjective hm hn V w hx,
      weightedFWSignomialFun_eq_div_mul_fwObjective hm hn V w hy]
    exact mul_le_mul_of_nonneg_left (hfw (toTropProjTorus n y)) hpos.le
  · intro hmin y
    have hy0 := zeroSumRep_mem_zeroSumHyperplane hn y
    have hle := hmin (zeroSumRep hn y) hy0
    rw [weightedFWSignomialFun_eq_div_mul_fwObjective hm hn V w hx,
      weightedFWSignomialFun_eq_div_mul_fwObjective hm hn V w hy0,
      toTropProjTorus_zeroSumRep] at hle
    exact (mul_le_mul_iff_right₀ hpos).mp hle

end TropSignomial

/-! ### 5. Min-tropical convex hull and covector cells (`defn:tconv`) -/

section MinTropConv

/-- Vector-level min-tropical convex hull $\mathrm{tconv}^{\min}(V) \subseteq \mathbb{R}^n$
(`defn:tconv`, `eqn:tconv-defn`): all $\min$-tropical linear combinations
$\min_{i} (\lambda_i + v_{ij})$. Empty when `m = 0`. -/
noncomputable def minTropConvVec {m n : ℕ} (V : Fin m → Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ (hm : 0 < m) (lam : Fin m → ℝ),
    ∀ j, x j = Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ lam i + V i j)}

/-- Defining formula for `minTropConvVec`. -/
lemma minTropConvVec_def {m n : ℕ} (V : Fin m → Fin n → ℝ) :
    minTropConvVec V = {x | ∃ (hm : 0 < m) (lam : Fin m → ℝ),
      ∀ j, x j = Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ lam i + V i j)} := by
  rfl

/-- Membership characterization for `minTropConvVec`. -/
@[simp, grind =] lemma mem_minTropConvVec_iff_exists {m n : ℕ} {V : Fin m → Fin n → ℝ}
    {x : Fin n → ℝ} :
    x ∈ minTropConvVec V ↔ ∃ (hm : 0 < m) (lam : Fin m → ℝ),
      ∀ j, x j = Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ lam i + V i j) :=
  Iff.rfl

private lemma finset_inf'_add_const {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (r : ℝ) :
    s.inf' hs (fun i ↦ r + f i) = r + s.inf' hs f := by
  refine le_antisymm ?_ (Finset.le_inf' hs _ fun i hi ↦ add_le_add_right (Finset.inf'_le f hi) r)
  have hle : s.inf' hs (fun i ↦ r + f i) - r ≤ s.inf' hs f :=
    Finset.le_inf' hs _ fun i hi ↦ by linarith [Finset.inf'_le (fun j ↦ r + f j) hi]
  linarith

/-- `minTropConvVec V` is invariant under translating `x` by `c • (1 : Fin n → ℝ)`. -/
lemma minTropConvVec_add_smul_one_iff {m n : ℕ} (V : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (c : ℝ) :
    x + c • (1 : Fin n → ℝ) ∈ minTropConvVec V ↔ x ∈ minTropConvVec V := by
  constructor
  · rintro ⟨hm, lam, hlam⟩
    refine ⟨hm, fun i ↦ lam i - c, fun j ↦ ?_⟩
    have hj := hlam j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hj
    have hfun : (fun i ↦ lam i - c + V i j) = fun i ↦ (-c) + (lam i + V i j) := by
      ext i; ring
    have hinf := finset_inf'_add_const Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun i ↦ lam i + V i j) (-c)
    simpa only [hfun, ← hj] using by linarith
  · rintro ⟨hm, lam, hlam⟩
    refine ⟨hm, fun i ↦ c + lam i, fun j ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, hlam j]
    have hfun : (fun i ↦ c + lam i + V i j) = fun i ↦ c + (lam i + V i j) := by
      ext i; ring
    have hinf := finset_inf'_add_const Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun i ↦ lam i + V i j) c
    simpa only [hfun] using by linarith

/-- Representative independence of `minTropConvVec` (`eqn:diff-reps-equiv`): if `V₁ i` and
`V₂ i` project to the same point in `TropProjTorus n` for all `i`, then
`minTropConvVec V₁ = minTropConvVec V₂`. -/
theorem minTropConvVec_eq_of_toTropProjTorus_eq {m n : ℕ} {V₁ V₂ : Fin m → Fin n → ℝ}
    (hV : ∀ i, toTropProjTorus n (V₁ i) = toTropProjTorus n (V₂ i)) :
    minTropConvVec V₁ = minTropConvVec V₂ := by
  choose μ hμ using fun i ↦ toTropProjTorus_eq_iff.mp (hV i)
  have hrep : ∀ i j, V₁ i j = V₂ i j + μ i := fun i j ↦ by
    have hj := congrFun (hμ i) j
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hj
    linarith
  ext x
  simp only [mem_minTropConvVec_iff_exists]
  constructor
  · rintro ⟨hm, lam, hlam⟩
    refine ⟨hm, fun i ↦ lam i + μ i, fun j ↦ ?_⟩
    rw [hlam j]
    exact congrArg (Finset.univ.inf' _) (funext fun i ↦ by rw [hrep i j]; ring)
  · rintro ⟨hm, lam, hlam⟩
    refine ⟨hm, fun i ↦ lam i - μ i, fun j ↦ ?_⟩
    rw [hlam j]
    exact congrArg (Finset.univ.inf' _) (funext fun i ↦ by rw [hrep i j]; ring)

/-- The **min-tropical convex hull** $\mathrm{tconv}^{\min}(V) \subseteq \mathbb{R}^n /
\mathbb{R}\mathbf{1}_n$ (`defn:tconv`). -/
noncomputable def minTropConv {m n : ℕ} (V : Fin m → TropProjTorus n) : Set (TropProjTorus n) :=
  {p | ∃ Vrep : Fin m → Fin n → ℝ, (∀ i, toTropProjTorus n (Vrep i) = V i) ∧
    p ∈ toTropProjTorus n '' minTropConvVec Vrep}

/-- Defining formula for `minTropConv`. -/
lemma minTropConv_def {m n : ℕ} (V : Fin m → TropProjTorus n) :
    minTropConv V = {p | ∃ Vrep : Fin m → Fin n → ℝ,
      (∀ i, toTropProjTorus n (Vrep i) = V i) ∧
        p ∈ toTropProjTorus n '' minTropConvVec Vrep} := by rfl

/-- `minTropConv V` equals the quotient image of `minTropConvVec Vrep` for any choice of
representatives `Vrep`. -/
theorem minTropConv_eq_image {m n : ℕ} {V : Fin m → TropProjTorus n}
    {Vrep : Fin m → Fin n → ℝ} (hV : ∀ i, toTropProjTorus n (Vrep i) = V i) :
    minTropConv V = toTropProjTorus n '' minTropConvVec Vrep := by
  ext p
  constructor
  · rintro ⟨Vrep', hV', hp⟩
    rwa [minTropConvVec_eq_of_toTropProjTorus_eq fun i ↦ (hV' i).trans (hV i).symm] at hp
  · intro hp
    exact ⟨Vrep, hV, hp⟩

/-- `minTropConv V` expressed using the canonical zero-sum representatives `zeroSumRep hn`. -/
theorem minTropConv_eq_image_zeroSumRep {m n : ℕ} (hn : 0 < n)
    (V : Fin m → TropProjTorus n) :
    minTropConv V = toTropProjTorus n '' minTropConvVec (fun i ↦ zeroSumRep hn (V i)) :=
  minTropConv_eq_image fun i ↦ toTropProjTorus_zeroSumRep hn (V i)

/-- A projected vector `toTropProjTorus n x` belongs to `minTropConv V` iff `x ∈ minTropConvVec
Vrep` for any lift `Vrep`. -/
theorem toTropProjTorus_mem_minTropConv_iff {m n : ℕ} {V : Fin m → TropProjTorus n}
    {Vrep : Fin m → Fin n → ℝ} (hV : ∀ i, toTropProjTorus n (Vrep i) = V i)
    (x : Fin n → ℝ) :
    toTropProjTorus n x ∈ minTropConv V ↔ x ∈ minTropConvVec Vrep := by
  rw [minTropConv_eq_image hV]
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨c, hc⟩ := toTropProjTorus_eq_iff.mp hxy.symm
    have hx : x = y + c • (1 : Fin n → ℝ) := eq_add_of_sub_eq' hc
    rwa [hx, minTropConvVec_add_smul_one_iff]
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- Vector-level covector cell associated to data `V` and bipartite index assignment `B`:
$\{x \in \mathbb{R}^n \mid \forall i,\, \forall j \in B_i,\, \forall k,\,
x_k - V_{ik} \le x_j - V_{ij}\}$. -/
def covectorCellVec {m n : ℕ} (V : Fin m → Fin n → ℝ) (B : Fin m → Finset (Fin n)) :
    Set (Fin n → ℝ) :=
  {x | ∀ i, ∀ j ∈ B i, ∀ k, x k - V i k ≤ x j - V i j}

/-- Defining formula for `covectorCellVec`. -/
lemma covectorCellVec_def {m n : ℕ} (V : Fin m → Fin n → ℝ) (B : Fin m → Finset (Fin n)) :
    covectorCellVec V B = {x | ∀ i, ∀ j ∈ B i, ∀ k, x k - V i k ≤ x j - V i j} := by rfl

/-- Membership characterization for `covectorCellVec`. -/
@[simp, grind =] lemma mem_covectorCellVec_iff {m n : ℕ} {V : Fin m → Fin n → ℝ}
    {B : Fin m → Finset (Fin n)} {x : Fin n → ℝ} :
    x ∈ covectorCellVec V B ↔ ∀ i, ∀ j ∈ B i, ∀ k, x k - V i k ≤ x j - V i j := Iff.rfl

/-- `covectorCellVec` is invariant under translating `x` by `c • (1 : Fin n → ℝ)`. -/
lemma covectorCellVec_add_smul_one_iff {m n : ℕ} (V : Fin m → Fin n → ℝ)
    (B : Fin m → Finset (Fin n)) (x : Fin n → ℝ) (c : ℝ) :
    x + c • (1 : Fin n → ℝ) ∈ covectorCellVec V B ↔ x ∈ covectorCellVec V B := by
  simp only [mem_covectorCellVec_iff, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
    mul_one]
  exact forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun _ ↦
    forall_congr' fun k ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Representative independence of `covectorCellVec`: if `V₁ i` and `V₂ i` project to the same
point in `TropProjTorus n` for all `i`, then `covectorCellVec V₁ B = covectorCellVec V₂ B`. -/
theorem covectorCellVec_eq_of_toTropProjTorus_eq {m n : ℕ} {V₁ V₂ : Fin m → Fin n → ℝ}
    (hV : ∀ i, toTropProjTorus n (V₁ i) = toTropProjTorus n (V₂ i))
    (B : Fin m → Finset (Fin n)) :
    covectorCellVec V₁ B = covectorCellVec V₂ B := by
  choose μ hμ using fun i ↦ toTropProjTorus_eq_iff.mp (hV i)
  have hrep : ∀ i j, V₁ i j = V₂ i j + μ i := fun i j ↦ by
    have hj := congrFun (hμ i) j
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hj
    linarith
  ext x
  simp only [mem_covectorCellVec_iff]
  exact forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun _ ↦
    forall_congr' fun k ↦ by simp only [hrep]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Covector cell in `TropProjTorus n` associated to data `V` and bipartite assignment `B`. -/
def covectorCell {m n : ℕ} (V : Fin m → TropProjTorus n) (B : Fin m → Finset (Fin n)) :
    Set (TropProjTorus n) :=
  {p | ∃ Vrep : Fin m → Fin n → ℝ, (∀ i, toTropProjTorus n (Vrep i) = V i) ∧
    p ∈ toTropProjTorus n '' covectorCellVec Vrep B}

/-- Defining formula for `covectorCell`. -/
lemma covectorCell_def {m n : ℕ} (V : Fin m → TropProjTorus n) (B : Fin m → Finset (Fin n)) :
    covectorCell V B = {p | ∃ Vrep : Fin m → Fin n → ℝ,
      (∀ i, toTropProjTorus n (Vrep i) = V i) ∧
        p ∈ toTropProjTorus n '' covectorCellVec Vrep B} := by rfl

/-- `covectorCell V B` equals the quotient image of `covectorCellVec Vrep B` for any lift
`Vrep`. -/
theorem covectorCell_eq_image {m n : ℕ} {V : Fin m → TropProjTorus n}
    {Vrep : Fin m → Fin n → ℝ} (hV : ∀ i, toTropProjTorus n (Vrep i) = V i)
    (B : Fin m → Finset (Fin n)) :
    covectorCell V B = toTropProjTorus n '' covectorCellVec Vrep B := by
  ext p
  constructor
  · rintro ⟨Vrep', hV', hp⟩
    rwa [covectorCellVec_eq_of_toTropProjTorus_eq (fun i ↦ (hV' i).trans (hV i).symm) B] at hp
  · intro hp
    exact ⟨Vrep, hV, hp⟩

/-- `covectorCell V B` expressed using the canonical zero-sum representatives `zeroSumRep hn`. -/
theorem covectorCell_eq_image_zeroSumRep {m n : ℕ} (hn : 0 < n)
    (V : Fin m → TropProjTorus n) (B : Fin m → Finset (Fin n)) :
    covectorCell V B =
      toTropProjTorus n '' covectorCellVec (fun i ↦ zeroSumRep hn (V i)) B :=
  covectorCell_eq_image (fun i ↦ toTropProjTorus_zeroSumRep hn (V i)) B

/-- A projected vector `toTropProjTorus n x` belongs to `covectorCell V B` iff
`x ∈ covectorCellVec Vrep B` for any lift `Vrep`. -/
theorem toTropProjTorus_mem_covectorCell_iff {m n : ℕ} {V : Fin m → TropProjTorus n}
    {Vrep : Fin m → Fin n → ℝ} (hV : ∀ i, toTropProjTorus n (Vrep i) = V i)
    (B : Fin m → Finset (Fin n)) (x : Fin n → ℝ) :
    toTropProjTorus n x ∈ covectorCell V B ↔ x ∈ covectorCellVec Vrep B := by
  rw [covectorCell_eq_image hV]
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨c, hc⟩ := toTropProjTorus_eq_iff.mp hxy.symm
    have hx : x = y + c • (1 : Fin n → ℝ) := eq_add_of_sub_eq' hc
    rwa [hx, covectorCellVec_add_smul_one_iff]
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- Bridge identifying `covectorCellVec V B` with the polyhedral `intersectionCell` of the
tropical linear forms `tropLinearForm (V i)` at the standard basis sets `B i`. -/
theorem covectorCellVec_eq_intersectionCell {m n : ℕ} (V : Fin m → Fin n → ℝ)
    (B : Fin m → Finset (Fin n)) :
    covectorCellVec V B = TropicalPolynomial.intersectionCell (fun i ↦ tropLinearForm (V i))
      (fun i ↦ (B i).image (fun j ↦ Pi.single j (1 : ℝ))) := by
  ext x
  simp only [mem_covectorCellVec_iff, TropicalPolynomial.mem_intersectionCell,
    TropicalPolynomial.mem_closedCell, Finset.mem_image, mem_support_tropLinearForm_iff]
  constructor
  · rintro h i _ ⟨j, hj, rfl⟩ _ ⟨k, rfl⟩
    have hj' := h i j hj k
    rw [coeff_tropLinearForm_single, coeff_tropLinearForm_single,
      dotProduct_single_one, dotProduct_single_one]
    linarith
  · rintro h i j hj k
    have hle := h i (Pi.single j 1) ⟨j, hj, rfl⟩ (Pi.single k 1) ⟨k, rfl⟩
    rw [coeff_tropLinearForm_single, coeff_tropLinearForm_single,
      dotProduct_single_one, dotProduct_single_one] at hle
    linarith

/-- Vector-level covector characterization of `minTropConvVec`: for `0 < m` and `0 < n`,
`x ∈ minTropConvVec V` iff every coordinate `j : Fin n` attains the maximum of `x k - V i k`
for at least one data index `i : Fin m`. -/
theorem mem_minTropConvVec_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (V : Fin m → Fin n → ℝ) (x : Fin n → ℝ) :
    x ∈ minTropConvVec V ↔ ∀ j : Fin n, ∃ i : Fin m, ∀ k : Fin n, x k - V i k ≤ x j - V i j := by
  constructor
  · rintro ⟨_, lam, hlam⟩ j
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i ↦ lam i + V i j)
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hxj : x j = lam i + V i j := by
      rw [hlam j]
      refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ i)) ?_
      exact Finset.le_inf' _ _ fun i' hi' ↦ hi i' hi'
    refine ⟨i, fun k ↦ ?_⟩
    have hxk : x k ≤ lam i + V i k := by
      rw [hlam k]
      exact Finset.inf'_le _ (Finset.mem_univ i)
    linarith
  · intro hcov
    let lam : Fin m → ℝ := fun i ↦
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun k ↦ x k - V i k)
    refine ⟨hm, lam, fun j ↦ le_antisymm ?_ ?_⟩
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      have hle : x j - V i j ≤ lam i := Finset.le_sup' (fun k ↦ x k - V i k) (Finset.mem_univ j)
      linarith
    · obtain ⟨i, hi⟩ := hcov j
      have hlam_i : lam i ≤ x j - V i j := Finset.sup'_le _ _ fun k _ ↦ hi k
      exact (Finset.inf'_le (fun i' ↦ lam i' + V i' j) (Finset.mem_univ i)).trans (by linarith)

/-- Covector characterization of `minTropConv` via canonical zero-sum representatives:
for `0 < m`, `0 < n`, `x : Fin n → ℝ`, `toTropProjTorus n x ∈ minTropConv V` iff for every
`j : Fin n` there exists `i : Fin m` with `∀ k, x k - zeroSumRep hn (V i) k ≤ x j -
zeroSumRep hn (V i) j`. -/
theorem mem_minTropConv_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (V : Fin m → TropProjTorus n) (x : Fin n → ℝ) :
    toTropProjTorus n x ∈ minTropConv V ↔
      ∀ j : Fin n, ∃ i : Fin m, ∀ k : Fin n,
        x k - zeroSumRep hn (V i) k ≤ x j - zeroSumRep hn (V i) j := by
  rw [toTropProjTorus_mem_minTropConv_iff (fun i ↦ toTropProjTorus_zeroSumRep hn (V i)) x]
  exact mem_minTropConvVec_iff hm hn _ x

/-- For `0 < m` and `0 < n`, `minTropConv V` is the union of all covector cells `covectorCell V B`
whose bipartite covector `B` covers every coordinate `j : Fin n`. -/
theorem minTropConv_eq_iUnion_covectorCell {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (V : Fin m → TropProjTorus n) :
    minTropConv V =
      ⋃ (B : Fin m → Finset (Fin n)) (_ : ∀ j : Fin n, ∃ i : Fin m, j ∈ B i),
        covectorCell V B := by
  classical
  ext p
  obtain ⟨x, rfl⟩ := toTropProjTorus_surjective n p
  simp only [Set.mem_iUnion, exists_prop]
  rw [mem_minTropConv_iff hm hn V x]
  constructor
  · intro hcov
    let B : Fin m → Finset (Fin n) := fun i ↦
      Finset.univ.filter fun j ↦ ∀ k : Fin n,
        x k - zeroSumRep hn (V i) k ≤ x j - zeroSumRep hn (V i) j
    refine ⟨B, fun j ↦ ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hcov j
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi⟩⟩
    · rw [toTropProjTorus_mem_covectorCell_iff (fun i ↦ toTropProjTorus_zeroSumRep hn (V i))]
      intro i j hj k
      exact (Finset.mem_filter.mp hj).2 k
  · rintro ⟨B, hBcov, hxB⟩ j
    rw [toTropProjTorus_mem_covectorCell_iff (fun i ↦ toTropProjTorus_zeroSumRep hn (V i))] at hxB
    obtain ⟨i, hi⟩ := hBcov j
    exact ⟨i, fun k ↦ hxB i j hi k⟩

end MinTropConv

/-! ### 6. Running example (`ex:running-ex`) -/

section RunningExample

/-- Data points $v_1 = (0, 0, 0)$ and $v_2 = (1, -1, 0)$ from `ex:running-ex`. -/
def runningExData : Fin 2 → Fin 3 → ℝ :=
  ![ ![0, 0, 0], ![1, -1, 0] ]

/-- Defining formula for `runningExData`. -/
lemma runningExData_def : runningExData = ![ ![0, 0, 0], ![1, -1, 0] ] := by rfl

/-- Every point of `runningExData` lies in `Convexity.zeroSumHyperplane (Fin 3)`. -/
lemma runningExData_mem_zeroSumHyperplane (i : Fin 2) :
    runningExData i ∈ Convexity.zeroSumHyperplane (Fin 3) := by
  rw [Convexity.mem_zeroSumHyperplane]
  fin_cases i <;> simp [runningExData, Fin.sum_univ_three]

/-- Weight vector $w = (1/3, 2/3)$ from `ex:running-ex`. -/
noncomputable def runningExWeights : Fin 2 → ℝ :=
  ![1 / 3, 2 / 3]

/-- Defining formula for `runningExWeights`. -/
lemma runningExWeights_def : runningExWeights = ![1 / 3, 2 / 3] := by rfl

/-- `runningExWeights` is a normalized weight vector (`IsWeightVector`). -/
lemma isWeightVector_runningExWeights : IsWeightVector runningExWeights := by
  rw [isWeightVector_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [runningExWeights]
  · simp [runningExWeights, Fin.sum_univ_two]; norm_num

private lemma sup'_fin3_eq {f : Fin 3 → ℝ} :
    Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ f =
      max (f 0) (max (f 1) (f 2)) := by
  refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
  · fin_cases j <;> simp [le_max_iff]
  · simp only [max_le_iff]
    exact ⟨Finset.le_sup' f (Finset.mem_univ 0),
      Finset.le_sup' f (Finset.mem_univ 1), Finset.le_sup' f (Finset.mem_univ 2)⟩

private lemma max3_cases (a b c : ℝ) :
    max a (max b c) = a ∨ max a (max b c) = b ∨ max a (max b c) = c := by
  rcases le_total b c with hbc | hbc <;> rcases le_total a (max b c) with ha | ha
  · right; right; rw [max_eq_right ha, max_eq_right hbc]
  · left; rw [max_eq_left ha]
  · right; left; rw [max_eq_right ha, max_eq_left hbc]
  · left; rw [max_eq_left ha]

private lemma le_max_of_le_avg {a b c : ℝ} (h : a ≤ (b + c) / 2) : a ≤ max b c := by
  rcases le_total b c with hbc | hbc
  · exact h.trans (le_max_of_le_right (by linarith))
  · exact h.trans (le_max_of_le_left (by linarith))

/-- Unsimplified nine-term max-plus expansion of `weightedFWSignomialFun` for `ex:running-ex`. -/
theorem weightedFWSignomialFun_runningEx_nine_terms (x : Fin 3 → ℝ) :
    weightedFWSignomialFun runningExData runningExWeights x =
      max (-(2 / 3 : ℝ) + x 0)
        (max (-(2 / 3 : ℝ) + (2 / 3 : ℝ) * x 0 + (1 / 3 : ℝ) * x 1)
          (max (-(2 / 3 : ℝ) + (2 / 3 : ℝ) * x 0 + (1 / 3 : ℝ) * x 2)
            (max ((2 / 3 : ℝ) + (1 / 3 : ℝ) * x 0 + (2 / 3 : ℝ) * x 1)
              (max ((2 / 3 : ℝ) + x 1)
                (max ((2 / 3 : ℝ) + (2 / 3 : ℝ) * x 1 + (1 / 3 : ℝ) * x 2)
                  (max ((1 / 3 : ℝ) * x 0 + (2 / 3 : ℝ) * x 2)
                    (max ((1 / 3 : ℝ) * x 1 + (2 / 3 : ℝ) * x 2) (x 2)))))))) := by
  rw [weightedFWSignomialFun_eq_sum_sup' (by decide : 0 < 3), Fin.sum_univ_two]
  have hv0 : Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
      (fun j : Fin 3 ↦ x j - runningExData 0 j) = max (x 0) (max (x 1) (x 2)) := by
    rw [sup'_fin3_eq]
    have h00 : runningExData 0 0 = 0 := by rfl
    have h01 : runningExData 0 1 = 0 := by rfl
    have h02 : runningExData 0 2 = 0 := by rfl
    rw [h00, h01, h02]; simp only [sub_zero]
  have hv1 : Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
      (fun j : Fin 3 ↦ x j - runningExData 1 j) =
      max (x 0 - 1) (max (x 1 + 1) (x 2)) := by
    rw [sup'_fin3_eq]
    have h10 : runningExData 1 0 = 1 := by rfl
    have h11 : runningExData 1 1 = -1 := by rfl
    have h12 : runningExData 1 2 = 0 := by rfl
    rw [h10, h11, h12]; simp only [sub_neg_eq_add, sub_zero]
  have hw0 : runningExWeights 0 = 1 / 3 := by rfl
  have hw1 : runningExWeights 1 = 2 / 3 := by rfl
  rw [hv0, hv1, hw0, hw1]
  set A := max (x 0) (max (x 1) (x 2))
  set B := max (x 0 - 1) (max (x 1 + 1) (x 2))
  have hle0 : x 0 ≤ A := le_max_left _ _
  have hle1 : x 1 ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
  have hle2 : x 2 ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  have hre0 : x 0 - 1 ≤ B := le_max_left _ _
  have hre1 : x 1 + 1 ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hre2 : x 2 ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  refine le_antisymm ?_ ?_
  · rcases max3_cases (x 0) (x 1) (x 2) with ha | ha | ha <;>
      rcases max3_cases (x 0 - 1) (x 1 + 1) (x 2) with hb | hb | hb <;>
      dsimp only [A, B] at ha hb ⊢ <;> rw [ha, hb] <;>
      simp only [le_max_iff]
    · left; linarith
    · right; right; right; left; linarith
    · right; right; right; right; right; right; left; linarith
    · right; left; linarith
    · right; right; right; right; left; linarith
    · right; right; right; right; right; right; right; left; linarith
    · right; right; left; linarith
    · right; right; right; right; right; left; linarith
    · right; right; right; right; right; right; right; right; linarith
  · simp only [max_le_iff]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩

/-- Corrected six-term max-plus formula for `ex:running-ex`:
$-\frac{2}{3} \odot x_1 \oplus \frac{2}{3} \odot x_1^{1/3} x_2^{2/3} \oplus
x_1^{1/3} x_3^{2/3} \oplus \frac{2}{3} \odot x_2 \oplus
\frac{2}{3} \odot x_2^{2/3} x_3^{1/3} \oplus x_3$.
(Note: the simplified display at the end of `ex:running-ex` in the source contains two
exponent typos, writing $x_1^{2/3} x_3^{1/3}$ instead of $x_1^{1/3} x_3^{2/3}$ and
$x_2^{2/3} x_3^{2/3}$ instead of $x_2^{2/3} x_3^{1/3}$; both corrected terms already appear in the
preceding nine-term expansion.) -/
theorem weightedFWSignomialFun_runningEx (x : Fin 3 → ℝ) :
    weightedFWSignomialFun runningExData runningExWeights x =
      max (-(2 / 3 : ℝ) + x 0)
        (max ((2 / 3 : ℝ) + (1 / 3 : ℝ) * x 0 + (2 / 3 : ℝ) * x 1)
          (max ((1 / 3 : ℝ) * x 0 + (2 / 3 : ℝ) * x 2)
            (max ((2 / 3 : ℝ) + x 1)
              (max ((2 / 3 : ℝ) + (2 / 3 : ℝ) * x 1 + (1 / 3 : ℝ) * x 2) (x 2))))) := by
  rw [weightedFWSignomialFun_runningEx_nine_terms]
  set t1 := -(2 / 3 : ℝ) + x 0
  set t2 := -(2 / 3 : ℝ) + (2 / 3 : ℝ) * x 0 + (1 / 3 : ℝ) * x 1
  set t3 := -(2 / 3 : ℝ) + (2 / 3 : ℝ) * x 0 + (1 / 3 : ℝ) * x 2
  set t4 := (2 / 3 : ℝ) + (1 / 3 : ℝ) * x 0 + (2 / 3 : ℝ) * x 1
  set t5 := (2 / 3 : ℝ) + x 1
  set t6 := (2 / 3 : ℝ) + (2 / 3 : ℝ) * x 1 + (1 / 3 : ℝ) * x 2
  set t7 := (1 / 3 : ℝ) * x 0 + (2 / 3 : ℝ) * x 2
  set t8 := (1 / 3 : ℝ) * x 1 + (2 / 3 : ℝ) * x 2
  set t9 := x 2
  have ht2 : t2 ≤ max t1 t4 := le_max_of_le_avg (by dsimp [t1, t2, t4]; linarith)
  have ht3 : t3 ≤ max t1 t7 := le_max_of_le_avg (by dsimp [t1, t3, t7]; linarith)
  have ht8 : t8 ≤ max t6 t9 := le_max_of_le_avg (by dsimp [t6, t8, t9]; linarith)
  refine le_antisymm ?_ ?_
  · simp only [max_le_iff]
    refine ⟨?_, ht2.trans (max_le ?_ ?_), ht3.trans (max_le ?_ ?_), ?_, ?_, ?_, ?_,
        ht8.trans (max_le ?_ ?_), ?_⟩ <;>
      simp only [le_max_iff, le_refl, true_or, or_true]
  · simp only [max_le_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [le_max_iff, le_refl, true_or, or_true]

private noncomputable def runningExExps : Fin 6 → Fin 3 → ℝ
  | 0 => ![1, 0, 0]
  | 1 => ![1 / 3, 2 / 3, 0]
  | 2 => ![1 / 3, 0, 2 / 3]
  | 3 => ![0, 1, 0]
  | 4 => ![0, 2 / 3, 1 / 3]
  | 5 => ![0, 0, 1]

private noncomputable def runningExCoeffs : Fin 6 → ℝ
  | 0 => -(2 / 3)
  | 1 => 2 / 3
  | 2 => 0
  | 3 => 2 / 3
  | 4 => 2 / 3
  | 5 => 0

private lemma runningExExps_injective : Function.Injective runningExExps := by
  intro i j h
  have h01 : runningExExps i 0 = runningExExps j 0 ∧
      runningExExps i 1 = runningExExps j 1 := ⟨congrFun h 0, congrFun h 1⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | (simp only [runningExExps, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h01
       norm_num at h01)

/-- Six-term `TropicalPolynomial 3` representing the corrected tropical signomial of
`ex:running-ex`. -/
noncomputable def runningExPoly : TropicalPolynomial 3 where
  support := by classical exact Finset.univ.image runningExExps
  coeff w := by
    classical exact if h : ∃ i : Fin 6, runningExExps i = w
      then runningExCoeffs (Classical.choose h) else 0

private lemma coeff_runningExPoly (i : Fin 6) :
    runningExPoly.coeff (runningExExps i) = runningExCoeffs i := by
  classical
  have hex : ∃ k : Fin 6, runningExExps k = runningExExps i := ⟨i, rfl⟩
  simp only [runningExPoly, dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg runningExCoeffs (runningExExps_injective (Classical.choose_spec hex))

/-- Evaluation of the six-term tropical polynomial `runningExPoly` agrees with
`weightedFWSignomialFun runningExData runningExWeights` on all of $\mathbb{R}^3$. -/
theorem eval_runningExPoly_eq_weightedFWSignomialFun (x : Fin 3 → ℝ) :
    runningExPoly.eval x = weightedFWSignomialFun runningExData runningExWeights x := by
  classical
  have hne : runningExPoly.support.Nonempty :=
    ⟨runningExExps 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  rw [TropicalPolynomial.eval_eq_sup' hne, weightedFWSignomialFun_runningEx]
  have hterm : ∀ i : Fin 6,
      runningExPoly.coeff (runningExExps i) + dotProduct x (runningExExps i) =
      runningExCoeffs i + dotProduct x (runningExExps i) := fun i ↦ by
    rw [coeff_runningExPoly]
  have h0 : runningExCoeffs 0 + dotProduct x (runningExExps 0) = -(2 / 3 : ℝ) + x 0 := by
    simp [runningExCoeffs, runningExExps, dotProduct, Fin.sum_univ_three]
  have h1 : runningExCoeffs 1 + dotProduct x (runningExExps 1) =
      (2 / 3 : ℝ) + (1 / 3 : ℝ) * x 0 + (2 / 3 : ℝ) * x 1 := by
    simp [runningExCoeffs, runningExExps, dotProduct, Fin.sum_univ_three]; ring
  have h2 : runningExCoeffs 2 + dotProduct x (runningExExps 2) =
      (1 / 3 : ℝ) * x 0 + (2 / 3 : ℝ) * x 2 := by
    simp [runningExCoeffs, runningExExps, dotProduct, Fin.sum_univ_three]; ring
  have h3 : runningExCoeffs 3 + dotProduct x (runningExExps 3) = (2 / 3 : ℝ) + x 1 := by
    simp [runningExCoeffs, runningExExps, dotProduct, Fin.sum_univ_three]
  have h4 : runningExCoeffs 4 + dotProduct x (runningExExps 4) =
      (2 / 3 : ℝ) + (2 / 3 : ℝ) * x 1 + (1 / 3 : ℝ) * x 2 := by
    simp [runningExCoeffs, runningExExps, dotProduct, Fin.sum_univ_three]; ring
  have h5 : runningExCoeffs 5 + dotProduct x (runningExExps 5) = x 2 := by
    simp [runningExCoeffs, runningExExps, dotProduct, Fin.sum_univ_three]
  refine le_antisymm (Finset.sup'_le hne _ fun w hw ↦ ?_) ?_
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
    rw [hterm]
    fin_cases i <;> dsimp
    · rw [h0]; exact le_max_left _ _
    · rw [h1]; simp only [le_max_iff, le_refl, true_or, or_true]
    · rw [h2]; simp only [le_max_iff, le_refl, true_or, or_true]
    · rw [h3]; simp only [le_max_iff, le_refl, true_or, or_true]
    · rw [h4]; simp only [le_max_iff, le_refl, true_or, or_true]
    · rw [h5]; simp only [le_max_iff, le_refl, or_true]
  · simp only [max_le_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← h0, ← hterm 0]
      exact Finset.le_sup' (fun w ↦ runningExPoly.coeff w + dotProduct x w)
        (Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin 6)))
    · rw [← h1, ← hterm 1]
      exact Finset.le_sup' (fun w ↦ runningExPoly.coeff w + dotProduct x w)
        (Finset.mem_image_of_mem _ (Finset.mem_univ (1 : Fin 6)))
    · rw [← h2, ← hterm 2]
      exact Finset.le_sup' (fun w ↦ runningExPoly.coeff w + dotProduct x w)
        (Finset.mem_image_of_mem _ (Finset.mem_univ (2 : Fin 6)))
    · rw [← h3, ← hterm 3]
      exact Finset.le_sup' (fun w ↦ runningExPoly.coeff w + dotProduct x w)
        (Finset.mem_image_of_mem _ (Finset.mem_univ (3 : Fin 6)))
    · rw [← h4, ← hterm 4]
      exact Finset.le_sup' (fun w ↦ runningExPoly.coeff w + dotProduct x w)
        (Finset.mem_image_of_mem _ (Finset.mem_univ (4 : Fin 6)))
    · rw [← h5, ← hterm 5]
      exact Finset.le_sup' (fun w ↦ runningExPoly.coeff w + dotProduct x w)
        (Finset.mem_image_of_mem _ (Finset.mem_univ (5 : Fin 6)))

end RunningExample

end Papers.arxiv_2310_07732

module

/- Source paper attribution (adapted work):
   Adapted from: Alessandro Neri and Mima Stanojkovski, "A proof of the Etzion-Silberstein
   conjecture for monotone and MDS-constructible Ferrers diagrams", arXiv:2306.16407,
   https://arxiv.org/abs/2306.16407 (J. Combin. Theory Ser. A, 2024;
   https://doi.org/10.1016/j.jcta.2024.105937). Copyright © 2024 Alessandro Neri and Mima
   Stanojkovski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.InformationTheory.Coding.FerrersDiagram
public import Mathlib.Algebra.Field.Rat
public import Mathlib.FieldTheory.Finite.Extension
public import Papers.arxiv_2306_16407.ModularFlag
public import Papers.arxiv_2306_16407.MonotoneConvex

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Modular Skew-Algebra Representations and MFD Codes for Monotone and Convex Diagrams

This module establishes the skew-algebra representation of $p$-monotone Ferrers matrix spaces and
constructs Maximum Ferrers Diagram (MFD) rank-metric codes resolving the Etzion--Silberstein
conjecture for $p$-monotone, $p$-convex, strictly $p$-monotone, initially $p$-convex, strictly
monotone, and initially convex Ferrers diagrams over finite fields and over $\mathbb{Q}$.

## Main declarations

* `RankMetric.map_toMatrix_ferrersSkewSpace_eq_matrixSpace`,
  `RankMetric.ferrersSkewSpaceEquivMatrixSpace`: for a $p$-monotone Ferrers diagram $D$ of order
  $p^m$ and a cyclic Galois extension $L / F$ of degree $p^m$ in characteristic $p$ with generator
  $\sigma$, the matrix representation in an $\mathcal{F}$-compatible basis maps $L[\sigma; D]$
  isomorphically onto $D.\mathrm{matrixSpace}\ F$.
* `RankMetric.isMFDCode_map_toMatrix_ferrersSkewDegSpace_of_zpowers_eq_top`,
  `RankMetric.isMFDCode_map_toMatrix_ferrersSkewDegSpace`: the image of the degree-bounded Ferrers
  skew-algebra subspace $L[\sigma; D]_{p^m - d}$ is an MFD code for $(D, d)$, both for general
  cyclic Galois extensions of degree $p^m$ and specialized to the $q$-Frobenius automorphism of a
  finite field extension.
* `RankMetric.erratum_construction_monotone_index`,
  `RankMetric.erratum_construction_monotone_index_five`: concrete witnesses showing that the
  direct-sum decomposition of $L[\sigma; D]_{n - d}$ ranges over the $n - d + 1$ exponents
  $0 \le i \le n - d$ rather than $n - d$ terms.
* `RankMetric.etzionSilbersteinConjectureFor_of_isPMonotone`,
  `RankMetric.etzionSilbersteinConjectureFor_of_isPConvex`: the Etzion--Silberstein conjecture for
  $p$-monotone and $p$-convex Ferrers diagrams of order $p^m$ over finite fields of
  characteristic $p$.
* `RankMetric.topRightSubmatrix`, `RankMetric.topRightSubmatrixLinearMap`,
  `RankMetric.rank_topRightSubmatrix_of_mem_padLeft`,
  `RankMetric.etzionSilbersteinConjectureFor_of_padLeft`: rank-preserving top-right $n \times n$
  submatrix projection from $(D.\mathrm{padLeft}\ t).\mathrm{matrixSpace}\ F$ onto
  $D.\mathrm{matrixSpace}\ F$ and descent of MFD codes.
* `RankMetric.etzionSilbersteinConjectureFor_of_isStrictlyPMonotone`,
  `RankMetric.etzionSilbersteinConjectureFor_of_isInitiallyPConvex`,
  `RankMetric.etzionSilbersteinConjectureFor_of_isStrictlyMonotone`,
  `RankMetric.etzionSilbersteinConjectureFor_of_isInitiallyConvex`,
  `RankMetric.etzionSilbersteinConjectureFor_upperTriangular`,
  `RankMetric.etzionSilbersteinConjectureFor_of_pContraction_eq_upperTriangular`: the
  Etzion--Silberstein conjecture for strictly $p$-monotone and initially $p$-convex diagrams in
  characteristic $p$, and for strictly monotone, initially convex, and upper-triangular diagrams
  over arbitrary finite fields.
* `RankMetric.etzionSilbersteinConjectureFor_rat_of_zmod`,
  `RankMetric.etzionSilbersteinConjectureFor_rat_of_isPMonotone`,
  `RankMetric.etzionSilbersteinConjectureFor_rat_of_isPConvex`,
  `RankMetric.etzionSilbersteinConjectureFor_rat_of_isStrictlyPMonotone`,
  `RankMetric.etzionSilbersteinConjectureFor_rat_of_isInitiallyPConvex`,
  `RankMetric.etzionSilbersteinConjectureFor_rat_of_isStrictlyMonotone`,
  `RankMetric.etzionSilbersteinConjectureFor_rat_of_isInitiallyConvex`: lifting MFD codes from
  $\mathbb{Z}/p\mathbb{Z}$ to $\mathbb{Q}$ and consequences for monotone and convex families.

## Source correspondence

* `main.tex`:
  `\label{thm:monotone_representation}`, `\label{rmk:Q}`.

## Formalization Notes

* In `\label{thm:monotone_representation}`, the proof text reduces $j \in \{1, \ldots, n\}$ to
  block endpoints $j = b p^h$ when checking flag inclusions for $\lambda_j \bar{\sigma}^{j - 1}$,
  whereas shifting by $\bar{\sigma}^{j - 1}$ shrinks $\mathcal{F}_i$ monotonically downward as $j$
  increases (so the largest image in block $b$ occurs at the start $j = 1 + (b - 1) p^h$ rather
  than $j = b p^h$). Moreover, at $a = b$ with $j < i$ inside the same block of size $p^h > 1$,
  $\bar{\sigma}^{j - 1}(\mathcal{F}_i) = \mathcal{F}_{i - j + 1}$ need not vanish, but is absorbed
  into $\mathcal{F}_{c_i}$ via $\mathcal{F}_{d p^h} \cdot \mathcal{F}_{p^h} \subseteq
  \mathcal{F}_{d p^h}$. Both cases $b = a$ and $b < a$ are handled uniformly without reducing $j$
  in `map_toMatrix_ferrersSkewSpace_eq_matrixSpace`.
* In Section 4.1, the displayed direct-sum decomposition of
  $L[\sigma; D]_{n - d} = L[\sigma]_{n - d} \cap L[\sigma; D]$ and its dimension sum are written
  with upper index $n - d$ ($1 \le i \le n - d$, having $n - d$ summands $\bar{\sigma}^0, \ldots,
  \bar{\sigma}^{n - d - 1}$), whereas operators of degree at most $n - d$ include
  $\bar{\sigma}^{n - d}$, giving $n - d + 1$ summands ($0 \le i \le n - d$ in $0$-indexed columns)
  whose column-height sum equals $\nu_{\min}(D, d)$ (`erratum_construction_monotone_index`,
  `erratum_construction_monotone_index_five`).
-/

@[expose] public section

open scoped Matrix

namespace RankMetric

/-! ### 1. Skew-Algebra Representation of `p`-Monotone Matrix Spaces -/

/-- **Skew-algebra representation of `p`-monotone Ferrers matrix spaces**: if `L / F` is a
cyclic Galois extension of degree `p ^ m`
in prime characteristic `p` with Galois generator `σ`, `B` is an `F`-compatible basis of `L`, and
`D` is a `p`-monotone Ferrers diagram of order `p ^ m`, then `LinearMap.toMatrix B B` maps
`ferrersSkewSpace F σ D` onto `D.matrixSpace F`. -/
theorem map_toMatrix_ferrersSkewSpace_eq_matrixSpace {p m : ℕ} (hp : p.Prime)
    {F L : Type*} [Field F] [CharP F p] [Field L] [Algebra F L] [FiniteDimensional F L]
    [IsGalois F L] (hdeg : Module.finrank F L = p ^ m) (σ : L ≃ₐ[F] L)
    (hgen : Subgroup.zpowers σ = ⊤) {B : Module.Basis (Fin (p ^ m)) F L}
    (hB : IsFlagCompatibleBasis F σ B) {D : FerrersDiagram (p ^ m)} (hD : D.IsPMonotone p) :
    Submodule.map (LinearMap.toMatrix B B).toLinearMap (ferrersSkewSpace F σ D) =
      D.matrixSpace F := by
  have hfix := fixedPoints_eq_range_of_zpowers_eq_top σ hgen
  have hord := aut_pow_eq_one_of_finrank_eq σ hdeg
  have hS := D.hasBlockScale_pow_pHeight p
  set P := p ^ D.pHeight p
  have hP : 1 ≤ P := hS.1
  have hle : Submodule.map (LinearMap.toMatrix B B).toLinearMap (ferrersSkewSpace F σ D) ≤
      D.matrixSpace F := by
    rintro _ ⟨f, hf, rfl⟩
    rw [LinearEquiv.coe_toLinearMap, toMatrix_mem_matrixSpace_iff_map_flag σ hB D f]
    obtain ⟨c, hc, rfl⟩ := (mem_ferrersSkewSpace_iff F σ D f).mp hf
    intro i
    rintro _ ⟨x, hx, rfl⟩
    rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [LinearMap.smul_apply, smul_eq_mul]
    set a := i.val / P
    set b := j.val / P
    have ha_lt : a * P < p ^ m := lt_of_le_of_lt (Nat.div_mul_le_self i.val P) i.isLt
    have hb_lt : b * P < p ^ m := lt_of_le_of_lt (Nat.div_mul_le_self j.val P) j.isLt
    have hi_le : i.val + 1 ≤ (a + 1) * P :=
      (Nat.div_lt_iff_lt_mul hP).mp (Nat.lt_succ_self a)
    have hj_ge : b * P ≤ j.val := Nat.div_mul_le_self j.val P
    have hx_a : x ∈ modularFlag F σ ((a + 1) * P) :=
      modularFlag_mono F σ hi_le hx
    have hshift : ((sigmaBar F σ) ^ j.val) x ∈ modularFlag F σ ((a + 1) * P - j.val) :=
      map_sigmaBar_pow_modularFlag_le F σ ((a + 1) * P) j.val ⟨x, hx_a, rfl⟩
    by_cases hab : a < b
    · have hzero_idx : (a + 1) * P - j.val = 0 := by
        have h1 : (a + 1) * P ≤ b * P := Nat.mul_le_mul_right P hab
        omega
      rw [hzero_idx, modularFlag_zero, Submodule.mem_bot] at hshift
      rw [hshift, mul_zero]
      exact Submodule.zero_mem _
    · by_cases hcj0 : D.colHeight j = 0
      · have hc0 : c j = 0 := by
          have hmem := hc j
          rwa [hcj0, modularFlag_zero, Submodule.mem_bot] at hmem
        rw [hc0, zero_mul]
        exact Submodule.zero_mem _
      · by_cases hci_top : D.colHeight i = p ^ m
        · rw [hci_top, modularFlag_eq_top F hp σ hord le_rfl]
          exact Submodule.mem_top
        · have hba : b ≤ a := Nat.le_of_not_gt hab
          have hcol_i : D.colHeight ⟨a * P, ha_lt⟩ = D.colHeight i :=
            hS.2.2.2 _ i (by dsimp; exact Nat.mul_div_cancel a hP)
          have hcol_j : D.colHeight ⟨b * P, hb_lt⟩ = D.colHeight j :=
            hS.2.2.2 _ j (by dsimp; exact Nat.mul_div_cancel b hP)
          have hpos_b : 0 < D.colHeight ⟨b * P, hb_lt⟩ := by omega
          have hlt_a : D.colHeight ⟨a * P, ha_lt⟩ < p ^ m := by
            have := D.colHeight_le i; omega
          have hstep : D.colHeight ⟨b * P, hb_lt⟩ + (a - b) * P ≤
              D.colHeight ⟨a * P, ha_lt⟩ :=
            hD.block_colHeight_add_le hba hb_lt ha_lt hpos_b fun k _ hka hk ↦
              lt_of_le_of_lt
                (D.colHeight_mono (Fin.le_def.mpr (Nat.mul_le_mul_right P (le_of_lt hka)))) hlt_a
          obtain ⟨db, hdb⟩ := hS.2.2.1 j
          obtain ⟨ca, hca⟩ := hS.2.2.1 i
          have hshift' : ((sigmaBar F σ) ^ j.val) x ∈ modularFlag F σ (P * (a - b + 1)) := by
            refine modularFlag_mono F σ ?_ hshift
            have h1 : (a + 1) * P - j.val ≤ (a + 1) * P - b * P := Nat.sub_le_sub_left hj_ge _
            have h2 : (a + 1) * P - b * P = P * (a - b + 1) := by
              rw [show a - b + 1 = a + 1 - b by omega, ← Nat.mul_sub_right_distrib, mul_comm]
            exact h1.trans_eq h2
          have hcj_mem : c j ∈ modularFlag F σ (P * db) := hdb ▸ hc j
          have hprod := mul_mem_modularFlag_of_mem hp σ db (a - b + 1) (D.pHeight p)
            hcj_mem hshift'
          rw [hca]
          refine modularFlag_mono F σ ?_ hprod
          have hdba : P * db + (a - b) * P ≤ P * ca := by
            rw [← hdb, ← hcol_j, ← hca, ← hcol_i]
            exact hstep
          have heq : P * (db + (a - b + 1) - 1) = P * db + (a - b) * P := by
            rw [show db + (a - b + 1) - 1 = db + (a - b) by omega, mul_add, mul_comm P (a - b)]
          exact heq.le.trans hdba
  have hdim : Module.finrank F
      (Submodule.map (LinearMap.toMatrix B B).toLinearMap (ferrersSkewSpace F σ D)) =
      Module.finrank F (D.matrixSpace F) := by
    rw [LinearEquiv.finrank_map_eq, finrank_ferrersSkewSpace hp σ hdeg hfix hord D,
      D.finrank_matrixSpace F]
  exact Submodule.eq_of_le_of_finrank_eq hle hdim

/-- Bundled `F`-linear equivalence between `ferrersSkewSpace F σ D` and `D.matrixSpace F` induced
by `LinearMap.toMatrix B B` for a `p`-monotone Ferrers diagram `D` of order `p ^ m`. -/
noncomputable def ferrersSkewSpaceEquivMatrixSpace {p m : ℕ} (hp : p.Prime)
    {F L : Type*} [Field F] [CharP F p] [Field L] [Algebra F L] [FiniteDimensional F L]
    [IsGalois F L] (hdeg : Module.finrank F L = p ^ m) (σ : L ≃ₐ[F] L)
    (hgen : Subgroup.zpowers σ = ⊤) {B : Module.Basis (Fin (p ^ m)) F L}
    (hB : IsFlagCompatibleBasis F σ B) {D : FerrersDiagram (p ^ m)} (hD : D.IsPMonotone p) :
    ferrersSkewSpace F σ D ≃ₗ[F] D.matrixSpace F :=
  (LinearMap.toMatrix B B).ofSubmodules (ferrersSkewSpace F σ D) (D.matrixSpace F)
    (map_toMatrix_ferrersSkewSpace_eq_matrixSpace hp hdeg σ hgen hB hD)

@[simp, grind =] lemma ferrersSkewSpaceEquivMatrixSpace_apply {p m : ℕ} (hp : p.Prime)
    {F L : Type*} [Field F] [CharP F p] [Field L] [Algebra F L] [FiniteDimensional F L]
    [IsGalois F L] (hdeg : Module.finrank F L = p ^ m) (σ : L ≃ₐ[F] L)
    (hgen : Subgroup.zpowers σ = ⊤) {B : Module.Basis (Fin (p ^ m)) F L}
    (hB : IsFlagCompatibleBasis F σ B) {D : FerrersDiagram (p ^ m)} (hD : D.IsPMonotone p)
    (f : ferrersSkewSpace F σ D) :
    (ferrersSkewSpaceEquivMatrixSpace hp hdeg σ hgen hB hD f :
      Matrix (Fin (p ^ m)) (Fin (p ^ m)) F) = LinearMap.toMatrix B B f.1 := rfl

@[simp, grind =] lemma ferrersSkewSpaceEquivMatrixSpace_symm_apply {p m : ℕ} (hp : p.Prime)
    {F L : Type*} [Field F] [CharP F p] [Field L] [Algebra F L] [FiniteDimensional F L]
    [IsGalois F L] (hdeg : Module.finrank F L = p ^ m) (σ : L ≃ₐ[F] L)
    (hgen : Subgroup.zpowers σ = ⊤) {B : Module.Basis (Fin (p ^ m)) F L}
    (hB : IsFlagCompatibleBasis F σ B) {D : FerrersDiagram (p ^ m)} (hD : D.IsPMonotone p)
    (A : D.matrixSpace F) :
    ((ferrersSkewSpaceEquivMatrixSpace hp hdeg σ hgen hB hD).symm A : Module.End F L) =
      Matrix.toLin B B A.1 := rfl

/-! ### 2. Construction of MFD Codes for `p`-Monotone and `p`-Convex Diagrams -/

/-- **General cyclic Galois MFD code construction**: for any cyclic Galois extension `L / F` of
degree `p ^ m` in prime characteristic `p` with Galois generator `σ`, any `F`-compatible basis `B`
of `L`, any `p`-monotone Ferrers diagram `D` of order `p ^ m`, and any `1 ≤ d ≤ p ^ m`, the image
of `ferrersSkewDegSpace F σ D (p ^ m - d)` under `LinearMap.toMatrix B B` is an MFD code for
`(D, d)`. -/
theorem isMFDCode_map_toMatrix_ferrersSkewDegSpace_of_zpowers_eq_top {p m d : ℕ} (hp : p.Prime)
    (hd : 1 ≤ d) (hdn : d ≤ p ^ m) {F L : Type*} [Field F] [CharP F p] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] (hdeg : Module.finrank F L = p ^ m) (σ : L ≃ₐ[F] L)
    (hgen : Subgroup.zpowers σ = ⊤) {B : Module.Basis (Fin (p ^ m)) F L}
    (hB : IsFlagCompatibleBasis F σ B) {D : FerrersDiagram (p ^ m)} (hD : D.IsPMonotone p) :
    IsMFDCode F D d
      (Submodule.map (LinearMap.toMatrix B B).toLinearMap
        (ferrersSkewDegSpace F σ D (p ^ m - d))) := by
  have hfix := fixedPoints_eq_range_of_zpowers_eq_top σ hgen
  have hord := aut_pow_eq_one_of_finrank_eq σ hdeg
  rw [isMFDCode_iff_rank_ge hd]
  refine ⟨?_, ?_, ?_⟩
  · calc Submodule.map (LinearMap.toMatrix B B).toLinearMap
          (ferrersSkewDegSpace F σ D (p ^ m - d))
        ≤ Submodule.map (LinearMap.toMatrix B B).toLinearMap (ferrersSkewSpace F σ D) :=
          Submodule.map_mono (ferrersSkewDegSpace_le_ferrersSkewSpace F σ D (p ^ m - d))
      _ = D.matrixSpace F :=
          map_toMatrix_ferrersSkewSpace_eq_matrixSpace hp hdeg σ hgen hB hD
  · rw [LinearEquiv.finrank_map_eq,
      finrank_ferrersSkewDegSpace_sub hp σ hdeg hfix hord D hd hdn,
      hD.nuMin_eq_nuAt_pred hd hdn]
  · rintro _ ⟨f, hf, rfl⟩ hne
    have hf0 : f ≠ 0 := fun h0 ↦ hne (by simp [h0])
    exact le_rank_toMatrix_of_mem_ferrersSkewDegSpace σ hfix hdn D B hf hf0

private lemma zpowers_frobeniusAlgEquivOfAlgebraic_eq_top (F L : Type*) [Field F] [Fintype F]
    [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L] :
    Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic F L) = ⊤ := by
  have : Finite L := Module.finite_of_finite F
  rw [Subgroup.eq_top_iff']
  intro g
  obtain ⟨i, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F L).2 g
  exact Subgroup.mem_zpowers_iff.mpr ⟨i.val, zpow_natCast _ i.val⟩

/-- **Explicit MFD code construction via the `q`-Frobenius automorphism**: over a finite field
`F` of prime characteristic `p` with
extension `L / F` of degree `p ^ m`, let `σ = FiniteField.frobeniusAlgEquivOfAlgebraic F L` be the
`#F`-Frobenius automorphism of `L` and `B` an `F`-compatible basis of `L`. For any `p`-monotone
Ferrers diagram `D` of order `p ^ m` and `1 ≤ d ≤ p ^ m`, the image of
`ferrersSkewDegSpace F σ D (p ^ m - d)` under `LinearMap.toMatrix B B` is an MFD code for
`(D, d)`. -/
theorem isMFDCode_map_toMatrix_ferrersSkewDegSpace {p m d : ℕ} (hp : p.Prime)
    (hd : 1 ≤ d) (hdn : d ≤ p ^ m) {F L : Type*} [Field F] [Fintype F] [CharP F p]
    [Field L] [Algebra F L] [FiniteDimensional F L] (hdeg : Module.finrank F L = p ^ m)
    {B : Module.Basis (Fin (p ^ m)) F L}
    (hB : IsFlagCompatibleBasis F (FiniteField.frobeniusAlgEquivOfAlgebraic F L) B)
    {D : FerrersDiagram (p ^ m)} (hD : D.IsPMonotone p) :
    IsMFDCode F D d
      (Submodule.map (LinearMap.toMatrix B B).toLinearMap
        (ferrersSkewDegSpace F (FiniteField.frobeniusAlgEquivOfAlgebraic F L) D (p ^ m - d))) := by
  have : Finite L := Module.finite_of_finite F
  exact isMFDCode_map_toMatrix_ferrersSkewDegSpace_of_zpowers_eq_top hp hd hdn hdeg
    (FiniteField.frobeniusAlgEquivOfAlgebraic F L)
    (zpowers_frobeniusAlgEquivOfAlgebraic_eq_top F L) hB hD

private lemma zpowers_extension_frob_eq_top (F : Type*) [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (n : ℕ) [NeZero n] :
    Subgroup.zpowers (FiniteField.Extension.frob F p n) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  obtain ⟨i, _, rfl⟩ := FiniteField.Extension.exists_frob_pow_eq F p n g
  exact Subgroup.mem_zpowers_iff.mpr ⟨i, zpow_natCast _ i⟩

private lemma finrank_ferrersSkewDegSpace_galoisField
    {p m d : ℕ} (hp : p.Prime) [Fact p.Prime]
    (D : FerrersDiagram (p ^ m)) (hd : 1 ≤ d) (hdn : d ≤ p ^ m) :
    Module.finrank (ZMod p)
      (ferrersSkewDegSpace (ZMod p)
        (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p (p ^ m)))
        D (p ^ m - d)) = D.nuAt d (d - 1) := by
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p (p ^ m))
  have hdeg : Module.finrank (ZMod p) (GaloisField p (p ^ m)) = p ^ m :=
    GaloisField.finrank p (pow_pos hp.pos m).ne'
  have hgen : Subgroup.zpowers σ = ⊤ :=
    zpowers_frobeniusAlgEquivOfAlgebraic_eq_top (ZMod p) (GaloisField p (p ^ m))
  have hfix := fixedPoints_eq_range_of_zpowers_eq_top σ hgen
  have hord := aut_pow_eq_one_of_finrank_eq σ hdeg
  exact finrank_ferrersSkewDegSpace_sub hp σ hdeg hfix hord D hd hdn

/-- Off-by-one witness for the summation bound in `\label{thm:construction_monotone}` on
`D = upperTriangular 2` at `p = 2, m = 1, d = 2`: `ferrersSkewDegSpace` at degree `2 - 2 = 0` has
dimension `D.nuMin 2 = 1`, whereas truncating at `i < 2 - 2` yields `0 ≠ D.nuMin 2`. -/
theorem erratum_construction_monotone_index :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let D := FerrersDiagram.upperTriangular 2
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) (GaloisField 2 (2 ^ 1))
    D.IsPMonotone 2 ∧
      Module.finrank (ZMod 2) (ferrersSkewDegSpace (ZMod 2) σ D (2 ^ 1 - 2)) = D.nuMin 2 ∧
      D.nuMin 2 = 1 ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ i.val < 2 - 2), D.colHeight i) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set D := FerrersDiagram.upperTriangular 2
  have hD : D.IsPMonotone 2 :=
    (FerrersDiagram.isStrictlyMonotone_upperTriangular 2).isMonotone.isPMonotone 2
  have hnu : D.nuMin 2 = 1 := by
    rw [FerrersDiagram.nuMin_upperTriangular (by omega) (by omega)]
  have hdim :
      Module.finrank (ZMod 2)
        (ferrersSkewDegSpace (ZMod 2)
          (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) (GaloisField 2 (2 ^ 1)))
          D (2 ^ 1 - 2)) = D.nuMin 2 := by
    rw [finrank_ferrersSkewDegSpace_galoisField (p := 2) (m := 1) Nat.prime_two D
      (by omega) (by omega), hD.nuMin_eq_nuAt_pred (by omega) (by omega)]
  exact ⟨hD, hdim, hnu, by simp⟩

/-- Off-by-one witness for `p = 5, n = 5, d = 4` and `D = (1, 3, 4, 5, 5)` over `𝔽₅`:
`ferrersSkewDegSpace` at degree `5 - 4 = 1` has dimension `D.nuMin 4 = 4` (`c_0 + c_1 = 1 + 3`),
whereas summing only `n - d = 1` column height gives `1 ≠ 4`. -/
theorem erratum_construction_monotone_index_five :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ D : FerrersDiagram 5,
      let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 5) (GaloisField 5 (5 ^ 1))
      D.IsMonotone ∧ D.IsPMonotone 5 ∧
        Module.finrank (ZMod 5) (ferrersSkewDegSpace (ZMod 5) σ D (5 ^ 1 - 4)) = D.nuMin 4 ∧
        D.nuMin 4 = 4 ∧
        (∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ i.val < 5 - 4), D.colHeight i) = 1 := by
  have hp5 : Nat.Prime 5 := by decide
  have : Fact (Nat.Prime 5) := ⟨hp5⟩
  let c : Fin 5 → ℕ := ![1, 3, 4, 5, 5]
  have hmono : Monotone c := by decide
  let D : FerrersDiagram 5 := FerrersDiagram.ofColHeight c hmono
  have hcol : ∀ j : Fin 5, D.colHeight j = c j := fun j ↦
    FerrersDiagram.colHeight_ofColHeight c hmono (by decide) j
  have hDmono : D.IsMonotone := by
    intro i hi hpos hlt
    rw [hcol i] at hpos hlt ⊢
    rw [hcol ⟨i.val + 1, hi⟩]
    fin_cases i <;> simp [c] at hpos hlt hi ⊢
  have hDp : D.IsPMonotone 5 := hDmono.isPMonotone 5
  have hnu : D.nuMin 4 = 4 := by
    rw [hDp.nuMin_eq_sum_colHeight (by omega) (by omega)]
    simp only [hcol]
    decide
  have hdim :
      Module.finrank (ZMod 5)
        (ferrersSkewDegSpace (ZMod 5)
          (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 5) (GaloisField 5 (5 ^ 1)))
          D (5 ^ 1 - 4)) = D.nuMin 4 := by
    rw [finrank_ferrersSkewDegSpace_galoisField (p := 5) (m := 1) hp5 D
      (by omega) (by omega), hDp.nuMin_eq_nuAt_pred (by omega) (by omega)]
  refine ⟨D, hDmono, hDp, hdim, hnu, ?_⟩
  simp only [hcol]
  decide

/-- **Etzion--Silberstein conjecture for `p`-monotone Ferrers diagrams of order `p ^ m`**
(`\label{thm:MFD-monotone}`, part 1): for every finite field `F` of prime characteristic `p`,
every `p`-monotone Ferrers diagram `D` of order `p ^ m`, and every `1 ≤ d ≤ p ^ m`, there exists an
MFD code over `F` for `(D, d)`. -/
theorem etzionSilbersteinConjectureFor_of_isPMonotone {p m d : ℕ} (hp : p.Prime)
    (hd : 1 ≤ d) (hdn : d ≤ p ^ m) (F : Type*) [Field F] [Finite F] [CharP F p]
    {D : FerrersDiagram (p ^ m)} (hD : D.IsPMonotone p) :
    EtzionSilbersteinConjectureFor F D d := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  let σ := FiniteField.Extension.frob F p (p ^ m)
  have hdeg : Module.finrank F (FiniteField.Extension F p (p ^ m)) = p ^ m :=
    FiniteField.finrank_extension F p (p ^ m)
  have hgen : Subgroup.zpowers σ = ⊤ := zpowers_extension_frob_eq_top F p (p ^ m)
  have hfix := fixedPoints_eq_range_of_zpowers_eq_top σ hgen
  have hord := aut_pow_eq_one_of_finrank_eq σ hdeg
  obtain ⟨B, hB⟩ := exists_isFlagCompatibleBasis hp σ hdeg hfix hord
  exact ⟨_, isMFDCode_map_toMatrix_ferrersSkewDegSpace_of_zpowers_eq_top hp hd hdn hdeg σ hgen
    hB hD⟩

/-- **Etzion--Silberstein conjecture for `p`-convex Ferrers diagrams of order `p ^ m`**
(`\label{thm:MFD-monotone}`, part 2): for every finite field `F` of prime characteristic `p`,
every `p`-convex Ferrers diagram `D` of order `p ^ m`, and every `1 ≤ d ≤ p ^ m`, there exists an
MFD code over `F` for `(D, d)`. -/
theorem etzionSilbersteinConjectureFor_of_isPConvex {p m d : ℕ} (hp : p.Prime)
    (hd : 1 ≤ d) (hdn : d ≤ p ^ m) (F : Type*) [Field F] [Finite F] [CharP F p]
    {D : FerrersDiagram (p ^ m)} (hD : D.IsPConvex p) :
    EtzionSilbersteinConjectureFor F D d := by
  rw [← etzionSilbersteinConjectureFor_adjoint_iff]
  exact etzionSilbersteinConjectureFor_of_isPMonotone hp hd hdn F
    ((D.isPConvex_iff_isPMonotone_adjoint p).mp hD)

/-! ### 3. Top-Right Submatrix Projection and Strictly Monotone / Initially Convex Diagrams -/

private lemma etzionSilbersteinConjectureFor_congr {F : Type*} [Field F] {m n : ℕ} (h : m = n)
    (D : FerrersDiagram m) (d : ℕ) :
    EtzionSilbersteinConjectureFor F (D.congr h) d ↔ EtzionSilbersteinConjectureFor F D d := by
  subst h; rfl

private lemma isPMonotone_congr {m n p : ℕ} (h : m = n) (D : FerrersDiagram m) :
    (D.congr h).IsPMonotone p ↔ D.IsPMonotone p := by
  subst h; rfl

/-- The top-right `n × n` submatrix of a `(t + n) × (t + n)` matrix, keeping the first `n` rows and
the last `n` columns. -/
def topRightSubmatrix {R : Type*} {n t : ℕ} (A : Matrix (Fin (t + n)) (Fin (t + n)) R) :
    Matrix (Fin n) (Fin n) R :=
  fun i j ↦ A ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_left n t)⟩
    ⟨t + j.val, Nat.add_lt_add_left j.isLt t⟩

/-- Unfolding characterization of `RankMetric.topRightSubmatrix`. -/
lemma topRightSubmatrix_def {R : Type*} {n t : ℕ} (A : Matrix (Fin (t + n)) (Fin (t + n)) R) :
    topRightSubmatrix A =
      fun i j ↦ A ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_left n t)⟩
        ⟨t + j.val, Nat.add_lt_add_left j.isLt t⟩ := rfl

@[simp, grind =] lemma topRightSubmatrix_apply {R : Type*} {n t : ℕ}
    (A : Matrix (Fin (t + n)) (Fin (t + n)) R) (i j : Fin n) :
    topRightSubmatrix A i j = A ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_left n t)⟩
      ⟨t + j.val, Nat.add_lt_add_left j.isLt t⟩ := rfl

/-- The top-right `n × n` submatrix projection as an `R`-linear map. -/
def topRightSubmatrixLinearMap (R : Type*) [Semiring R] (n t : ℕ) :
    Matrix (Fin (t + n)) (Fin (t + n)) R →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun := topRightSubmatrix
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl

/-- Unfolding characterization of `RankMetric.topRightSubmatrixLinearMap`. -/
lemma topRightSubmatrixLinearMap_def (R : Type*) [Semiring R] (n t : ℕ)
    (A : Matrix (Fin (t + n)) (Fin (t + n)) R) :
    topRightSubmatrixLinearMap R n t A = topRightSubmatrix A := rfl

@[simp, grind =] lemma topRightSubmatrixLinearMap_apply (R : Type*) [Semiring R] (n t : ℕ)
    (A : Matrix (Fin (t + n)) (Fin (t + n)) R) :
    topRightSubmatrixLinearMap R n t A = topRightSubmatrix A := rfl

/-- `topRightSubmatrix` maps `(D.padLeft t).matrixSpace R` into `D.matrixSpace R`. -/
theorem topRightSubmatrix_mem_matrixSpace {R : Type*} [Semiring R] {n t : ℕ}
    {D : FerrersDiagram n} {A : Matrix (Fin (t + n)) (Fin (t + n)) R}
    (hA : A ∈ (D.padLeft t).matrixSpace R) :
    topRightSubmatrix A ∈ D.matrixSpace R := by
  rw [FerrersDiagram.mem_matrixSpace_iff_colHeight] at hA ⊢
  intro i j hij
  rw [topRightSubmatrix_apply]
  refine hA _ _ ?_
  rw [D.colHeight_padLeft_add t j]
  exact hij

private lemma eq_zero_of_mem_padLeft_matrixSpace {R : Type*} [Semiring R] {n t : ℕ}
    {D : FerrersDiagram n} {A : Matrix (Fin (t + n)) (Fin (t + n)) R}
    (hA : A ∈ (D.padLeft t).matrixSpace R) (i j : Fin (t + n))
    (h : n ≤ i.val ∨ j.val < t) : A i j = 0 := by
  have hA' := (FerrersDiagram.mem_matrixSpace_iff_colHeight (D.padLeft t) A).mp hA i j
  rcases h with hi | hj
  · refine hA' ?_
    rw [D.colHeight_padLeft t j]
    split_ifs with htj
    · exact (D.colHeight_le _).trans hi
    · exact Nat.zero_le _
  · refine hA' ?_
    rw [D.colHeight_padLeft_lt t j hj]
    exact Nat.zero_le _

/-- `topRightSubmatrix` is injective on `(D.padLeft t).matrixSpace R`: two matrices supported on
`D.padLeft t` with equal top-right `n × n` blocks are equal. -/
theorem topRightSubmatrix_eq_of_mem_padLeft {R : Type*} [Ring R] {n t : ℕ}
    {D : FerrersDiagram n} {A B : Matrix (Fin (t + n)) (Fin (t + n)) R}
    (hA : A ∈ (D.padLeft t).matrixSpace R) (hB : B ∈ (D.padLeft t).matrixSpace R)
    (heq : topRightSubmatrix A = topRightSubmatrix B) : A = B := by
  ext i j
  by_cases hi : i.val < n
  · by_cases hj : t ≤ j.val
    · have h := congr_fun (congr_fun heq ⟨i.val, hi⟩) ⟨j.val - t, by omega⟩
      simpa [topRightSubmatrix_apply, show t + (j.val - t) = j.val by omega] using h
    · rw [eq_zero_of_mem_padLeft_matrixSpace hA i j (Or.inr (by omega)),
        eq_zero_of_mem_padLeft_matrixSpace hB i j (Or.inr (by omega))]
  · rw [eq_zero_of_mem_padLeft_matrixSpace hA i j (Or.inl (by omega)),
      eq_zero_of_mem_padLeft_matrixSpace hB i j (Or.inl (by omega))]

/-- `topRightSubmatrix` preserves matrix rank on `(D.padLeft t).matrixSpace F`. -/
theorem rank_topRightSubmatrix_of_mem_padLeft {F : Type*} [Field F] {n t : ℕ}
    {D : FerrersDiagram n} {A : Matrix (Fin (t + n)) (Fin (t + n)) F}
    (hA : A ∈ (D.padLeft t).matrixSpace F) :
    (topRightSubmatrix A).rank = A.rank := by
  let ιRow : (Fin n → F) →ₗ[F] (Fin (t + n) → F) :=
    { toFun := fun v i ↦ if hi : i.val < n then v ⟨i.val, hi⟩ else 0
      map_add' := fun u v ↦ by ext i; dsimp; split_ifs <;> simp
      map_smul' := fun c v ↦ by ext i; dsimp; split_ifs <;> simp }
  have hιRow_inj : Function.Injective ιRow := fun u v huv ↦ by
    ext i
    have h := congr_fun huv ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_left n t)⟩
    simpa [ιRow, i.isLt] using h
  have hrange : LinearMap.range A.mulVecLin =
      Submodule.map ιRow (LinearMap.range (topRightSubmatrix A).mulVecLin) := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨w, rfl⟩
      let w' : Fin n → F := fun j ↦ w ⟨t + j.val, Nat.add_lt_add_left j.isLt t⟩
      refine ⟨(topRightSubmatrix A).mulVecLin w', ⟨w', rfl⟩, ?_⟩
      ext i
      simp only [ιRow, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct]
      split_ifs with hi
      · symm
        have hsplit : ∑ j : Fin (t + n), A i j * w j =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (t + n) ↦ t ≤ j.val), A i j * w j := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
          have hlt : j.val < t := by simpa using hj
          rw [eq_zero_of_mem_padLeft_matrixSpace hA i j (Or.inr hlt), zero_mul]
        rw [hsplit]
        refine Finset.sum_bij (fun j _ ↦ (⟨j.val - t, by
            have := (Finset.mem_filter.mp ‹_›).2; omega⟩ : Fin n))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a ha b hb hab ↦ Fin.ext (by
            have := (Finset.mem_filter.mp ha).2
            have := (Finset.mem_filter.mp hb).2
            have hval := congrArg Fin.val hab; dsimp at hval; omega))
          (fun k _ ↦ ⟨⟨t + k.val, Nat.add_lt_add_left k.isLt t⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
          (fun j hj ↦ ?_)
        have htj : t ≤ j.val := (Finset.mem_filter.mp hj).2
        simp only [topRightSubmatrix_apply, w']
        have hij : (⟨i.val, lt_of_lt_of_le hi (Nat.le_add_left n t)⟩ : Fin (t + n)) = i :=
          Fin.ext rfl
        have hjj : (⟨t + (j.val - t), by omega⟩ : Fin (t + n)) = j :=
          Fin.ext (by dsimp; omega)
        rw [hij, hjj]
      · symm
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [eq_zero_of_mem_padLeft_matrixSpace hA i j (Or.inl (by omega)), zero_mul]
    · rintro ⟨_, ⟨w', rfl⟩, rfl⟩
      let w : Fin (t + n) → F := fun j ↦
        if hj : t ≤ j.val then w' ⟨j.val - t, by omega⟩ else 0
      refine ⟨w, ?_⟩
      ext i
      simp only [ιRow, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct]
      split_ifs with hi
      · have hsplit : ∑ j : Fin (t + n), A i j * w j =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (t + n) ↦ t ≤ j.val), A i j * w j := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
          have hlt : j.val < t := by simpa using hj
          simp [w, show ¬ t ≤ j.val by omega]
        rw [hsplit]
        refine Finset.sum_bij (fun j _ ↦ (⟨j.val - t, by
            have := (Finset.mem_filter.mp ‹_›).2; omega⟩ : Fin n))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a ha b hb hab ↦ Fin.ext (by
            have := (Finset.mem_filter.mp ha).2
            have := (Finset.mem_filter.mp hb).2
            have hval := congrArg Fin.val hab; dsimp at hval; omega))
          (fun k _ ↦ ⟨⟨t + k.val, Nat.add_lt_add_left k.isLt t⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
          (fun j hj ↦ ?_)
        have htj : t ≤ j.val := (Finset.mem_filter.mp hj).2
        simp only [w, htj, ↓reduceDIte, topRightSubmatrix_apply]
        have hij : (⟨i.val, lt_of_lt_of_le hi (Nat.le_add_left n t)⟩ : Fin (t + n)) = i :=
          Fin.ext rfl
        have hjj : (⟨t + (j.val - t), by omega⟩ : Fin (t + n)) = j :=
          Fin.ext (by dsimp; omega)
        rw [hij, hjj]
      · exact Finset.sum_eq_zero fun j _ ↦ by
          rw [eq_zero_of_mem_padLeft_matrixSpace hA i j (Or.inl (by omega)), zero_mul]
  change Module.finrank F (LinearMap.range (topRightSubmatrix A).mulVecLin) =
    Module.finrank F (LinearMap.range A.mulVecLin)
  rw [hrange]
  exact (Submodule.equivMapOfInjective ιRow hιRow_inj
    (LinearMap.range (topRightSubmatrix A).mulVecLin)).finrank_eq

/-- Descent of MFD codes along `topRightSubmatrix`: if `C` is an MFD code for `(D.padLeft t, d)`
with `1 ≤ d`, then `C.map (topRightSubmatrixLinearMap F n t)` is an MFD code for `(D, d)`. -/
theorem IsMFDCode.map_topRightSubmatrix {F : Type*} [Field F] {n t d : ℕ} (hd : 1 ≤ d)
    {D : FerrersDiagram n} {C : Submodule F (Matrix (Fin (t + n)) (Fin (t + n)) F)}
    (hC : IsMFDCode F (D.padLeft t) d C) :
    IsMFDCode F D d (C.map (topRightSubmatrixLinearMap F n t)) := by
  rcases (isMFDCode_iff_rank_ge hd).mp hC with ⟨hsub, hdim, hrank⟩
  rw [isMFDCode_iff_rank_ge hd]
  let res : C →ₗ[F] Matrix (Fin n) (Fin n) F :=
    (topRightSubmatrixLinearMap F n t).comp C.subtype
  have hres_inj : Function.Injective res := by
    intro u v huv
    apply Subtype.ext
    exact topRightSubmatrix_eq_of_mem_padLeft (hsub u.2) (hsub v.2) huv
  have hres_range : LinearMap.range res = C.map (topRightSubmatrixLinearMap F n t) := by
    ext B; simp [res, Submodule.mem_map]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨A, hAC, rfl⟩
    exact topRightSubmatrix_mem_matrixSpace (hsub hAC)
  · rw [← hres_range, LinearMap.finrank_range_of_inj hres_inj, hdim, D.nuMin_padLeft]
  · rintro _ ⟨A, hAC, rfl⟩ hne
    have hA0 : A ≠ 0 := fun h0 ↦ hne (by rw [h0, map_zero])
    rw [topRightSubmatrixLinearMap_apply, rank_topRightSubmatrix_of_mem_padLeft (hsub hAC)]
    exact hrank A hAC hA0

/-- Descent of the Etzion--Silberstein conjecture from `D.padLeft t` to `D` (`1 ≤ d`). -/
theorem etzionSilbersteinConjectureFor_of_padLeft {F : Type*} [Field F] {n t d : ℕ}
    (hd : 1 ≤ d) {D : FerrersDiagram n}
    (hES : EtzionSilbersteinConjectureFor F (D.padLeft t) d) :
    EtzionSilbersteinConjectureFor F D d := by
  obtain ⟨C, hC⟩ := hES
  exact ⟨_, hC.map_topRightSubmatrix hd⟩

/-- **Etzion--Silberstein conjecture for strictly `p`-monotone Ferrers diagrams**
(`\label{th:strictly-p-monotone}`, part 1): for every finite field `F` of prime characteristic `p`,
every strictly `p`-monotone Ferrers diagram `D` of order `n`, and every `1 ≤ d ≤ n`, there exists
an MFD code over `F` for `(D, d)`. -/
theorem etzionSilbersteinConjectureFor_of_isStrictlyPMonotone {p n d : ℕ} (hp : p.Prime)
    (hd : 1 ≤ d) (hdn : d ≤ n) (F : Type*) [Field F] [Finite F] [CharP F p]
    {D : FerrersDiagram n} (hD : D.IsStrictlyPMonotone p) :
    EtzionSilbersteinConjectureFor F D d := by
  have hn_pos : 1 ≤ n := hd.trans hdn
  have hS := D.hasBlockScale_pow_pHeight p
  set h := D.pHeight p
  have hn_le_pow : n ≤ p ^ n :=
    (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_left hp.two_le n)
  have hh_le : h ≤ n := by
    by_contra hgt
    have h1 : p ^ (n + 1) ≤ p ^ h := Nat.pow_le_pow_right hp.one_lt.le (by omega)
    have h2 : p ^ h ≤ n := Nat.le_of_dvd hn_pos hS.2.1
    have h3 : p ^ n * 2 ≤ p ^ (n + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_left (p ^ n) hp.two_le
    omega
  have hdvd_pow : p ^ h ∣ p ^ n := Nat.pow_dvd_pow p hh_le
  have hdvd_sub : p ^ h ∣ p ^ n - n := Nat.dvd_sub hdvd_pow hS.2.1
  obtain ⟨q, hq⟩ := hdvd_sub
  have hqn : q * p ^ h + n = p ^ n := by
    rw [mul_comm, ← hq, Nat.sub_add_cancel hn_le_pow]
  have hpad_strict : (D.padLeft (q * p ^ h)).IsStrictlyPMonotone p :=
    hD.padLeft_mul_pow_pHeight hp q
  have hcongr_p : ((D.padLeft (q * p ^ h)).congr hqn).IsPMonotone p :=
    (isPMonotone_congr hqn (D.padLeft (q * p ^ h))).mpr hpad_strict.isPMonotone
  have hES_pow : EtzionSilbersteinConjectureFor F ((D.padLeft (q * p ^ h)).congr hqn) d :=
    etzionSilbersteinConjectureFor_of_isPMonotone hp hd (hdn.trans hn_le_pow) F hcongr_p
  have hES_pad : EtzionSilbersteinConjectureFor F (D.padLeft (q * p ^ h)) d :=
    (etzionSilbersteinConjectureFor_congr hqn (D.padLeft (q * p ^ h)) d).mp hES_pow
  exact etzionSilbersteinConjectureFor_of_padLeft hd hES_pad

/-- **Etzion--Silberstein conjecture for initially `p`-convex Ferrers diagrams**
(`\label{th:strictly-p-monotone}`, part 2): for every finite field `F` of prime characteristic `p`,
every initially `p`-convex Ferrers diagram `D` of order `n`, and every `1 ≤ d ≤ n`, there exists
an MFD code over `F` for `(D, d)`. -/
theorem etzionSilbersteinConjectureFor_of_isInitiallyPConvex {p n d : ℕ} (hp : p.Prime)
    (hd : 1 ≤ d) (hdn : d ≤ n) (F : Type*) [Field F] [Finite F] [CharP F p]
    {D : FerrersDiagram n} (hD : D.IsInitiallyPConvex p) :
    EtzionSilbersteinConjectureFor F D d := by
  rw [← etzionSilbersteinConjectureFor_adjoint_iff]
  exact etzionSilbersteinConjectureFor_of_isStrictlyPMonotone hp hd hdn F
    ((D.isInitiallyPConvex_iff_isStrictlyPMonotone_adjoint p).mp hD)

/-- **Etzion--Silberstein conjecture for strictly monotone Ferrers diagrams over any finite field**
(`\label{th:strictly-monotone}`, part 1): for every finite field `F`, every strictly monotone
Ferrers diagram `D` of order `n`, and every `1 ≤ d ≤ n`, there exists an MFD code over `F` for
`(D, d)`. -/
theorem etzionSilbersteinConjectureFor_of_isStrictlyMonotone {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (F : Type*) [Field F] [Finite F] {D : FerrersDiagram n} (hD : D.IsStrictlyMonotone) :
    EtzionSilbersteinConjectureFor F D d := by
  obtain ⟨p, _⟩ := CharP.exists F
  have hp : p.Prime := CharP.char_is_prime F p
  exact etzionSilbersteinConjectureFor_of_isStrictlyPMonotone hp hd hdn F
    (hD.isStrictlyPMonotone hp)

/-- **Etzion--Silberstein conjecture for initially convex Ferrers diagrams over any finite field**
(`\label{th:strictly-monotone}`, part 2): for every finite field `F`, every initially convex
Ferrers diagram `D` of order `n`, and every `1 ≤ d ≤ n`, there exists an MFD code over `F` for
`(D, d)`. -/
theorem etzionSilbersteinConjectureFor_of_isInitiallyConvex {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (F : Type*) [Field F] [Finite F] {D : FerrersDiagram n} (hD : D.IsInitiallyConvex) :
    EtzionSilbersteinConjectureFor F D d := by
  rw [← etzionSilbersteinConjectureFor_adjoint_iff]
  exact etzionSilbersteinConjectureFor_of_isStrictlyMonotone hd hdn F
    ((D.isInitiallyConvex_iff_isStrictlyMonotone_adjoint).mp hD)

/-- **Etzion--Silberstein conjecture for upper-triangular Ferrers diagrams over any finite
field**: for every finite field `F`, every order `n`, and every
`1 ≤ d ≤ n`, there exists an MFD code over `F` for `(FerrersDiagram.upperTriangular n, d)`. -/
theorem etzionSilbersteinConjectureFor_upperTriangular {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (F : Type*) [Field F] [Finite F] :
    EtzionSilbersteinConjectureFor F (FerrersDiagram.upperTriangular n) d :=
  etzionSilbersteinConjectureFor_of_isStrictlyMonotone hd hdn F
    (FerrersDiagram.isStrictlyMonotone_upperTriangular n)

/-- **Etzion--Silberstein conjecture for Ferrers diagrams with upper-triangular
`p`-contraction**: for every finite field `F` of prime characteristic `p`, every Ferrers
diagram `D` of order `n` whose `p`-contraction equals `upperTriangular (n / p ^ D.pHeight p)`, and
every `1 ≤ d ≤ n`, there exists an MFD code over `F` for `(D, d)`. -/
theorem etzionSilbersteinConjectureFor_of_pContraction_eq_upperTriangular {p n d : ℕ}
    (hp : p.Prime) (hd : 1 ≤ d) (hdn : d ≤ n) (F : Type*) [Field F] [Finite F] [CharP F p]
    {D : FerrersDiagram n}
    (hcontr : D.pContraction p = FerrersDiagram.upperTriangular (n / p ^ D.pHeight p)) :
    EtzionSilbersteinConjectureFor F D d := by
  have hD : D.IsStrictlyPMonotone p := by
    rw [FerrersDiagram.isStrictlyPMonotone_iff, hcontr]
    exact FerrersDiagram.isStrictlyMonotone_upperTriangular _
  exact etzionSilbersteinConjectureFor_of_isStrictlyPMonotone hp hd hdn F hD

/-! ### 4. Lifting MFD Codes from `ZMod p` to `ℚ` -/

private lemma exists_cols_linearIndependent_of_rank_eq {F : Type*} [Field F] {d n : ℕ}
    (A : Matrix (Fin d) (Fin n) F) (hrank : A.rank = d) :
    ∃ c : Fin d → Fin n, LinearIndependent F (A.submatrix id c).col := by
  classical
  have hspan : Module.finrank F (Submodule.span F (Set.range A.col)) = d :=
    (Matrix.rank_eq_finrank_span_cols A).symm.trans hrank
  obtain ⟨s, hs_range, hspan_s, hli⟩ := exists_linearIndependent F (Set.range A.col)
  have hs_fin : s.Finite := Set.Finite.subset (Set.finite_range A.col) hs_range
  have hS_card : hs_fin.toFinset.card = d := by
    let _ : Fintype s := hs_fin.fintype
    have h1 := finrank_span_set_eq_card hli
    rw [hspan_s, hspan, Set.toFinset_card] at h1
    exact hs_fin.card_toFinset.trans h1.symm
  let eS : Fin d ≃ hs_fin.toFinset := (Finset.equivFinOfCardEq hS_card).symm
  choose c hc using fun j : Fin d ↦ hs_range (hs_fin.mem_toFinset.mp (eS j).2)
  refine ⟨c, ?_⟩
  have heq : (A.submatrix id c).col = fun j : Fin d ↦ (eS j).1 :=
    funext fun j ↦ funext fun i ↦ congr_fun (hc j) i
  rw [heq]
  let eSub : Fin d ≃ s := eS.trans
    { toFun := fun x ↦ ⟨x.1, hs_fin.mem_toFinset.mp x.2⟩
      invFun := fun x ↦ ⟨x.1, hs_fin.mem_toFinset.mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact hli.comp eSub eSub.injective

private lemma exists_submatrix_det_ne_zero_of_le_rank {F : Type*} [Field F] {n d : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (hd : d ≤ M.rank) :
    ∃ (r c : Fin d → Fin n), (M.submatrix r c).det ≠ 0 := by
  classical
  obtain ⟨V, U, e, _, _, hnorm⟩ := Matrix.exists_rank_normal_form M
  let ι : Fin d → Fin M.rank ⊕ Fin (Fintype.card (Fin n) - M.rank) :=
    fun i ↦ Sum.inl ⟨i.val, lt_of_lt_of_le i.isLt hd⟩
  have hId : (V * M * U).submatrix (e.symm ∘ ι) (e.symm ∘ ι) = 1 := by
    rw [hnorm]; ext i j
    simp [ι, Matrix.fromBlocks, Matrix.submatrix_apply, Matrix.one_apply, Fin.ext_iff]
  have hsub_mul : (V * M * U).submatrix (e.symm ∘ ι) (e.symm ∘ ι) =
      (V.submatrix (e.symm ∘ ι) id * M) * U.submatrix id (e.symm ∘ ι) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Function.comp_apply, id_eq,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hsub_mul] at hId
  have hrank_prod : ((V.submatrix (e.symm ∘ ι) id * M) * U.submatrix id (e.symm ∘ ι)).rank = d := by
    rw [hId, Matrix.rank_one, Fintype.card_fin]
  have hrank_VM : (V.submatrix (e.symm ∘ ι) id * M).rank = d := by
    refine le_antisymm (Matrix.rank_le_height _) ?_
    have hle := Matrix.rank_mul_le_left (V.submatrix (e.symm ∘ ι) id * M)
      (U.submatrix id (e.symm ∘ ι))
    omega
  obtain ⟨c, hA_li⟩ :=
    exists_cols_linearIndependent_of_rank_eq (V.submatrix (e.symm ∘ ι) id * M) hrank_VM
  have hAc_rank : ((V.submatrix (e.symm ∘ ι) id * M).submatrix id c).rank = d := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hA_li, Fintype.card_fin]
  have hMc_ge : d ≤ (M.submatrix id c).rank := by
    have hmul_c : (V.submatrix (e.symm ∘ ι) id * M).submatrix id c =
        V.submatrix (e.symm ∘ ι) id * M.submatrix id c := by
      ext i j; simp [Matrix.mul_apply, Matrix.submatrix_apply]
    have hle := Matrix.rank_mul_le_right (V.submatrix (e.symm ∘ ι) id) (M.submatrix id c)
    rwa [← hmul_c, hAc_rank] at hle
  have hBt_rank : (M.submatrix id c)ᵀ.rank = d := by
    rw [Matrix.rank_transpose]
    exact le_antisymm (Matrix.rank_le_width (M.submatrix id c)) hMc_ge
  obtain ⟨r, hBt_li⟩ := exists_cols_linearIndependent_of_rank_eq (M.submatrix id c)ᵀ hBt_rank
  have hu : IsUnit (M.submatrix r c) := Matrix.linearIndependent_row_iff_isUnit.mp hBt_li
  exact ⟨r, c, (Matrix.isUnit_iff_isUnit_det (M.submatrix r c)).mp hu |>.ne_zero⟩

private lemma exists_coprime_int_weights_of_ne_zero {p k : ℕ} (hp : p.Prime)
    {c : Fin k → ℚ} (hc0 : c ≠ 0) :
    ∃ (denom g : ℕ) (w : Fin k → ℤ),
      0 < denom ∧ 0 < g ∧
      (∀ r : Fin k, (denom : ℚ) / (g : ℚ) * c r = (w r : ℚ)) ∧
      ∃ r₀ : Fin k, ¬ ((p : ℤ) ∣ w r₀) := by
  let denom : ℕ := ∏ r : Fin k, (c r).den
  have hdenom_pos : 0 < denom := Finset.prod_pos fun r _ ↦ (c r).pos
  let z : Fin k → ℤ := fun r ↦
    (c r).num * ((∏ s ∈ Finset.univ.erase r, (c s).den : ℕ) : ℤ)
  have hz_eq : ∀ r : Fin k, (denom : ℚ) * c r = (z r : ℚ) := fun r ↦ by
    have hprod : denom = (c r).den * ∏ s ∈ Finset.univ.erase r, (c s).den :=
      (Finset.mul_prod_erase Finset.univ (fun s ↦ (c s).den) (Finset.mem_univ r)).symm
    calc (denom : ℚ) * c r
        = ((c r).den : ℚ) * (∏ s ∈ Finset.univ.erase r, ((c s).den : ℚ)) * c r := by
          rw [hprod]; push_cast; ring
      _ = c r * ((c r).den : ℚ) * (∏ s ∈ Finset.univ.erase r, ((c s).den : ℚ)) := by ring
      _ = ((c r).num : ℚ) * (∏ s ∈ Finset.univ.erase r, ((c s).den : ℚ)) := by
          rw [Rat.mul_den_eq_num]
      _ = (z r : ℚ) := by simp [z]
  obtain ⟨r₁, hr₁⟩ : ∃ r : Fin k, c r ≠ 0 := Function.ne_iff.mp hc0
  have hzr₁ : z r₁ ≠ 0 := by
    intro hz0
    have h1 := hz_eq r₁
    rw [hz0, Int.cast_zero, mul_eq_zero] at h1
    rcases h1 with hd0 | hcr0
    · exact (Nat.cast_ne_zero.mpr hdenom_pos.ne') hd0
    · exact hr₁ hcr0
  let g : ℕ := Finset.univ.gcd (fun r : Fin k ↦ (z r).natAbs)
  have hg_dvd_abs : ∀ r : Fin k, g ∣ (z r).natAbs := fun r ↦
    Finset.gcd_dvd (Finset.mem_univ r)
  have hg_pos : 0 < g := by
    refine Nat.pos_of_ne_zero fun hg0 ↦ hzr₁ ?_
    have hdvd := hg_dvd_abs r₁
    rw [hg0, zero_dvd_iff, Int.natAbs_eq_zero] at hdvd
    exact hdvd
  have hg_dvd : ∀ r : Fin k, (g : ℤ) ∣ z r := fun r ↦
    Int.natCast_dvd.mpr (hg_dvd_abs r)
  let w : Fin k → ℤ := fun r ↦ z r / (g : ℤ)
  have hw_mul : ∀ r : Fin k, (g : ℤ) * w r = z r := fun r ↦
    Int.mul_ediv_cancel' (hg_dvd r)
  have hg_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  refine ⟨denom, g, w, hdenom_pos, hg_pos, fun r ↦ ?_, ?_⟩
  · rw [div_mul_eq_mul_div, hz_eq r, ← hw_mul r, Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ hg_ne]
  · by_contra hall
    push Not at hall
    have hp_g : p * g ∣ g := by
      refine Finset.dvd_gcd fun r _ ↦ ?_
      obtain ⟨u, hu⟩ := hall r
      have hz_u : z r = ((p * g : ℕ) : ℤ) * u := by
        push_cast
        calc z r = (g : ℤ) * w r := (hw_mul r).symm
          _ = (g : ℤ) * ((p : ℤ) * u) := by rw [hu]
          _ = (p : ℤ) * (g : ℤ) * u := by ring
      exact Int.natCast_dvd.mp ⟨u, hz_u⟩
    have hle := Nat.le_of_dvd hg_pos hp_g
    have hp2 := hp.two_le
    nlinarith

/-- **Lifting MFD codes from `ZMod p` to `ℚ`**: for a prime `p` (`[Fact p.Prime]`)
and `1 ≤ d`, if there exists an MFD code over `ZMod p` for `(D, d)`, then there exists an MFD code
over `ℚ` for `(D, d)`. -/
theorem etzionSilbersteinConjectureFor_rat_of_zmod {p n d : ℕ} [hp_fact : Fact p.Prime]
    (hd : 1 ≤ d) {D : FerrersDiagram n}
    (hES : EtzionSilbersteinConjectureFor (ZMod p) D d) :
    EtzionSilbersteinConjectureFor ℚ D d := by
  have hp : p.Prime := hp_fact.out
  obtain ⟨C, hC⟩ := hES
  rcases (isMFDCode_iff_rank_ge hd).mp hC with ⟨hsub, hdim, hrank⟩
  set k := D.nuMin d
  by_cases hk0 : k = 0
  · exact etzionSilbersteinConjectureFor_of_nuMin_eq_zero ℚ D hk0
  · let bC : Module.Basis (Fin k) (ZMod p) C :=
      Module.finBasisOfFinrankEq (ZMod p) C hdim
    let A : Fin k → Matrix (Fin n) (Fin n) (ZMod p) := fun r ↦ (bC r).1
    let B : Fin k → Matrix (Fin n) (Fin n) ℤ := fun r ↦ Matrix.of fun i j ↦ ((A r i j).val : ℤ)
    let Q : Fin k → Matrix (Fin n) (Fin n) ℚ := fun r ↦ (B r).map (Int.castRingHom ℚ)
    have hQ_mem : ∀ r : Fin k, Q r ∈ D.matrixSpace ℚ := fun r i j hij ↦ by
      have h0 : A r i j = 0 := hsub (bC r).2 i j hij
      change ((B r i j : ℤ) : ℚ) = 0
      simp only [B, Matrix.of_apply, h0, ZMod.val_zero, Nat.cast_zero, Int.cast_zero]
    have hmain : ∀ c : Fin k → ℚ, c ≠ 0 → d ≤ (∑ r : Fin k, c r • Q r).rank := by
      intro c hc0
      obtain ⟨denom, g, w, hdenom_pos, hg_pos, hcoeff, r₀, hr₀⟩ :=
        exists_coprime_int_weights_of_ne_zero hp hc0
      let MZ : Matrix (Fin n) (Fin n) ℤ := ∑ r : Fin k, w r • B r
      let MQ : Matrix (Fin n) (Fin n) ℚ := MZ.map (Int.castRingHom ℚ)
      let Mp : Matrix (Fin n) (Fin n) (ZMod p) := MZ.map (Int.castRingHom (ZMod p))
      have hMp_eq : Mp = ∑ r : Fin k, (w r : ZMod p) • A r := by
        ext i j
        change ((MZ i j : ℤ) : ZMod p) = (∑ r : Fin k, (w r : ZMod p) • A r) i j
        simp only [MZ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum,
          Int.cast_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [B, Matrix.of_apply, Int.cast_natCast, ZMod.natCast_zmod_val]
      have hMp_mem : Mp ∈ C := by
        rw [hMp_eq]
        exact Submodule.sum_mem C fun r _ ↦ Submodule.smul_mem C (w r : ZMod p) (bC r).2
      have hMp_ne : Mp ≠ 0 := by
        intro h0
        have hsub_eq : (∑ r : Fin k, (w r : ZMod p) • bC r : C) = 0 := by
          apply Subtype.ext
          rw [Submodule.coe_sum, Submodule.coe_zero]
          have hcoe : ∑ r : Fin k, ↑((w r : ZMod p) • bC r) = ∑ r : Fin k, (w r : ZMod p) • A r :=
            Finset.sum_congr rfl fun r _ ↦ rfl
          rw [hcoe, ← hMp_eq, h0]
        have hw0 : (w r₀ : ZMod p) = 0 :=
          Fintype.linearIndependent_iff.mp bC.linearIndependent _ hsub_eq r₀
        exact hr₀ ((ZMod.intCast_zmod_eq_zero_iff_dvd (w r₀) p).mp hw0)
      have hMp_rank : d ≤ Mp.rank := hrank Mp hMp_mem hMp_ne
      obtain ⟨rows, cols, hdet_p⟩ := exists_submatrix_det_ne_zero_of_le_rank Mp hMp_rank
      have hdet_Z : (MZ.submatrix rows cols).det ≠ 0 := fun h0 ↦
        hdet_p (by
          rw [← RingHom.map_det_submatrix (Int.castRingHom (ZMod p)) MZ rows cols, h0, map_zero])
      have hdet_Q : (MQ.submatrix rows cols).det ≠ 0 := by
        rw [← RingHom.map_det_submatrix (Int.castRingHom ℚ) MZ rows cols]
        exact Int.cast_ne_zero.mpr hdet_Z
      have hMQ_rank : d ≤ MQ.rank := by
        have hsub_rank : (MQ.submatrix rows cols).rank = d := by
          rw [Matrix.rank_of_det_ne_zero hdet_Q, Fintype.card_fin]
        have hle := Matrix.rank_submatrix_le MQ rows cols
        omega
      have hscale : ((denom : ℚ) / (g : ℚ)) • (∑ r : Fin k, c r • Q r) = MQ := by
        ext i j
        change ((denom : ℚ) / (g : ℚ)) * (∑ r : Fin k, c r • Q r) i j = ((MZ i j : ℤ) : ℚ)
        simp only [MZ, Q, Matrix.map_apply, Int.coe_castRingHom, Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [← mul_assoc, hcoeff r]
      have hscalar_ne : ((denom : ℚ) / (g : ℚ)) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr hdenom_pos.ne') (Nat.cast_ne_zero.mpr hg_pos.ne')
      have hrank_eq : ((((denom : ℚ) / (g : ℚ)) • ∑ r : Fin k, c r • Q r)).rank =
          (∑ r : Fin k, c r • Q r).rank :=
        Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hscalar_ne)
      rw [hscale] at hrank_eq
      omega
    have hQ_li : LinearIndependent ℚ Q := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_contra hc_ne
      have hne : c ≠ 0 := fun h0 ↦ hc_ne (by simp [h0])
      have hge := hmain c hne
      rw [hc, Matrix.rank_zero] at hge
      omega
    refine ⟨Submodule.span ℚ (Set.range Q), ?_⟩
    rw [isMFDCode_iff_rank_ge hd]
    refine ⟨Submodule.span_le.mpr ?_, finrank_span_eq_card hQ_li |>.trans (Fintype.card_fin k), ?_⟩
    · rintro _ ⟨r, rfl⟩
      exact hQ_mem r
    · intro M hM hM0
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hM
      exact hmain c fun h0 ↦ hM0 (by simp [h0])

/-- **Etzion--Silberstein conjecture over `ℚ` for `p`-monotone diagrams of order `p ^ m`**. -/
theorem etzionSilbersteinConjectureFor_rat_of_isPMonotone {p m d : ℕ} (hp : p.Prime)
    (hd : 1 ≤ d) (hdn : d ≤ p ^ m) {D : FerrersDiagram (p ^ m)} (hD : D.IsPMonotone p) :
    EtzionSilbersteinConjectureFor ℚ D d := by
  have : Fact p.Prime := ⟨hp⟩
  exact etzionSilbersteinConjectureFor_rat_of_zmod hd
    (etzionSilbersteinConjectureFor_of_isPMonotone hp hd hdn (ZMod p) hD)

/-- **Etzion--Silberstein conjecture over `ℚ` for `p`-convex diagrams of order `p ^ m`**. -/
theorem etzionSilbersteinConjectureFor_rat_of_isPConvex {p m d : ℕ} (hp : p.Prime)
    (hd : 1 ≤ d) (hdn : d ≤ p ^ m) {D : FerrersDiagram (p ^ m)} (hD : D.IsPConvex p) :
    EtzionSilbersteinConjectureFor ℚ D d := by
  have : Fact p.Prime := ⟨hp⟩
  exact etzionSilbersteinConjectureFor_rat_of_zmod hd
    (etzionSilbersteinConjectureFor_of_isPConvex hp hd hdn (ZMod p) hD)

/-- **Etzion--Silberstein conjecture over `ℚ` for strictly `p`-monotone diagrams**. -/
theorem etzionSilbersteinConjectureFor_rat_of_isStrictlyPMonotone {p n d : ℕ} (hp : p.Prime)
    (hd : 1 ≤ d) (hdn : d ≤ n) {D : FerrersDiagram n} (hD : D.IsStrictlyPMonotone p) :
    EtzionSilbersteinConjectureFor ℚ D d := by
  have : Fact p.Prime := ⟨hp⟩
  exact etzionSilbersteinConjectureFor_rat_of_zmod hd
    (etzionSilbersteinConjectureFor_of_isStrictlyPMonotone hp hd hdn (ZMod p) hD)

/-- **Etzion--Silberstein conjecture over `ℚ` for initially `p`-convex diagrams**. -/
theorem etzionSilbersteinConjectureFor_rat_of_isInitiallyPConvex {p n d : ℕ} (hp : p.Prime)
    (hd : 1 ≤ d) (hdn : d ≤ n) {D : FerrersDiagram n} (hD : D.IsInitiallyPConvex p) :
    EtzionSilbersteinConjectureFor ℚ D d := by
  have : Fact p.Prime := ⟨hp⟩
  exact etzionSilbersteinConjectureFor_rat_of_zmod hd
    (etzionSilbersteinConjectureFor_of_isInitiallyPConvex hp hd hdn (ZMod p) hD)

/-- **Etzion--Silberstein conjecture over `ℚ` for strictly monotone diagrams**. -/
theorem etzionSilbersteinConjectureFor_rat_of_isStrictlyMonotone {n d : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) {D : FerrersDiagram n} (hD : D.IsStrictlyMonotone) :
    EtzionSilbersteinConjectureFor ℚ D d :=
  etzionSilbersteinConjectureFor_rat_of_isStrictlyPMonotone Nat.prime_two hd hdn
    (hD.isStrictlyPMonotone Nat.prime_two)

/-- **Etzion--Silberstein conjecture over `ℚ` for initially convex diagrams**. -/
theorem etzionSilbersteinConjectureFor_rat_of_isInitiallyConvex {n d : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) {D : FerrersDiagram n} (hD : D.IsInitiallyConvex) :
    EtzionSilbersteinConjectureFor ℚ D d := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact etzionSilbersteinConjectureFor_rat_of_zmod hd
    (etzionSilbersteinConjectureFor_of_isInitiallyConvex hd hdn (ZMod 2) hD)

end RankMetric

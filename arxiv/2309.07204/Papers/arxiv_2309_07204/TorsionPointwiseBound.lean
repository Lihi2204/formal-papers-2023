module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Koymans, Jesse Thorner, "Bounds for
   moments of $$\ell $$-torsion in class groups", arXiv:2309.07204,
   https://arxiv.org/abs/2309.07204, DOI: https://doi.org/10.1007/s00208-024-02839-3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.MinkowskiBasis
public import Papers.arxiv_2309_07204.Basic

import PaperLib.NumberTheory.Unit.SRegulator
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.QuasiFinite.Basic
import Papers.arxiv_2309_07204.HeightPrerequisites
import TauCeti.NumberTheory.EffectiveBounds.Regulator
import TauCeti.NumberTheory.Height.SInteger
import TauCeti.NumberTheory.NumberField.Quadratic.Basic
import TauCeti.NumberTheory.NumberField.Units.Log.Covolume
import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Invariants
import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Splitting
import TauCeti.NumberTheory.RamificationInertia.Splitting
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.RingTheory.DedekindDomain.Factorization

/-!
# Pointwise $\ell$-Torsion Class Group Bound via Minkowski Unit-Log Cells

This module formalizes Section 3 (Definition 3.1, Lemma 3.2 `\label{lMinkowski}`, and Theorem 3.3
`\label{tFW}`) of Peter Koymans and Jesse Thorner, *Bounds for moments of $\ell$-torsion in class
groups* (`TorsionV7.tex`, lines 316–418):

1. **Minkowski-reduced lattice bases (Definition 3.1 & Lemma 3.2 `\label{lMinkowski}`) and
   bounded-diameter unit-log cell partition**:
   Re-exporting `PaperLib.NumberTheory.GeometryOfNumbers.MinkowskiBasis` provides
   `ZLattice.IsMinkowskiBasis` and `ZLattice.exists_isMinkowskiBasis_of_discrete` (specialized on
   $\mathbb{R}^n$ in `exists_isMinkowskiBasis_euclidean` for arbitrary rank-$m \le n$ discrete
   subgroups). Transporting `TauCeti.euclideanUnitLattice K` to
   `EuclideanSpace ℝ (Fin (Units.rank K))` via an orthonormal basis of `TauCeti.euclideanLogSpace K`
   yields a Minkowski-reduced `ℤ`-basis `b` (`ZLattice.exists_isMinkowskiBasis`) whose basis vectors
   satisfy a uniform degree-only lower bound `c_low(D) ≤ ‖b j‖` (equation `(3.4)` /
   `\label{eLowerui}`). Partitioning the fundamental parallelepiped `[0, 1)^{Units.rank K}` into
   `n = ∏ i, max 1 ⌈‖b i‖⌉` equal boxes gives `1 ≤ n ≤ C_reg(D) * Units.regulator K` cells of
   coordinatewise difference at most `D = [K : ℚ]`.
2. **Cauchy–Schwarz fiber bound and off-diagonal injection into
   $S_\ell(K, c_{\mathrm{tFW}} Z^\ell)$**:
   Mapping relative degree-one primes $\mathfrak{P} \in \mathcal{P}_{K/k}^{(1)}$ of norm at most
   `Z` to `(quotient class in Cl_K / Cl_K[ℓ], cell index of a generator of 𝔟_j * 𝔓^ℓ)` and
   applying Cauchy–Schwarz across finite fibers yields an injective map from off-diagonal fiber
   pairs `(𝔓₁, 𝔓₂)` into `relDegOnePowerGenSet k K ℓ (Real.exp (D ^ 2) * Z ^ ℓ)`. This proves
   the regulator-quotient lower bound analogous to equations `(3.2)` (`\label{eClaim}`) and
   `(3.6)` (`\label{eqn:final_sum}`).
3. **Theorem 3.3 (`\label{tFW}`) and intended-domain quadratic witness ($d = 2, \ell = 2$)**:
   Combining the regulator-quotient bound with the uniform class-number-regulator upper bound
   `exists_classNumber_mul_regulator_le_discr_rpow` establishes both the general field-extension
   statement (`exists_classGroupTorsionCard_le_of_relDegOnePrimeCount_pos`) and the verbatim
   extension-family specialization (`exists_classGroupTorsionCard_le_of_mem_extFamily`), together
   with `gaussianRationals_torsionPointwiseBound_witness` on $K = \mathbb{Q}(i) \subseteq
   \mathbb{C}$ ($d = 2, \ell = 2, Z = 5$, exhibiting $\pi_{K/\mathbb{Q}}^{(1)}(5) > 0$,
   $(S_2(K, 25)).\mathrm{Nonempty}$, and Theorem 3.3).

## Main declarations

- `Papers.arxiv_2309_07204.exists_isMinkowskiBasis_euclidean`: Lemma 3.2 (`\label{lMinkowski}`)
  on `Submodule ℤ (EuclideanSpace ℝ (Fin n))` for arbitrary discrete subgroups of rank $m \le n$.
- `Papers.arxiv_2309_07204.exists_unitLogCellPartition`: existence of a degree-only constant
  `C_reg > 0` such that every number field `K` of degree `D` admits a finite cell index type `ι`
  with `1 ≤ Fintype.card ι ≤ C_reg * Units.regulator K` and unit-reduction assignment
  `α ↦ (g_α, y_α, idx_α)` on `Kˣ` guaranteeing `w (g₁ α₁ / (g₂ α₂)) ^ w.mult ≤ exp D` whenever
  `idx_1 = idx_2` and `y_1 ≤ y_2`.
- `Papers.arxiv_2309_07204.exists_quotientCard_mul_regulator_ge_of_relDegOnePrimeCount_pos`:
  Cauchy–Schwarz fiber and off-diagonal $S_\ell$-injection bound (equations `(3.2)` and `(3.6)`).
- `Papers.arxiv_2309_07204.exists_classGroupTorsionCard_le_of_relDegOnePrimeCount_pos`:
  general pointwise $\ell$-torsion bound over any number field `k` for `d ≥ 1`, `ℓ ≥ 1`.
- `Papers.arxiv_2309_07204.exists_classGroupTorsionCard_le_of_mem_extFamily`:
  Theorem 3.3 (`\label{tFW}`) for any subfamily `S ⊆ NumberField.extFamily k Ω d` with
  `2 ≤ d`, `2 ≤ ℓ`.
- `Papers.arxiv_2309_07204.gaussianRationals_torsionPointwiseBound_witness`: intended-domain
  quadratic ($d = 2, \ell = 2$) witness on $\mathbb{Q}(i) \subseteq \mathbb{C}$ inhabiting
  `extFamily ℚ ℂ 2`, `0 < relDegOnePrimeCount ℚ K.1 5`,
  `(relDegOnePowerGenSet ℚ K.1 2 25).Nonempty`, and
  `exists_classGroupTorsionCard_le_of_mem_extFamily`.

## Source correspondence

- `TorsionV7.tex`:
  - Section 3, lines 316–327 (Definition 3.1, Lemma 3.2 `\label{lMinkowski}`):
    `ZLattice.IsMinkowskiBasis`, `ZLattice.exists_isMinkowskiBasis_of_discrete`,
    `exists_isMinkowskiBasis_euclidean`.
  - Section 3, lines 359–390 (`\label{eOrthogonal}`, `\label{eLowerui}`, `\label{eqn:upper_prod}`):
    `exists_unitLogCellPartition`.
  - Section 3, lines 354–357 and 392–418 (`\label{eClaim}`, `\label{eqn:final_sum}`):
    `exists_quotientCard_mul_regulator_ge_of_relDegOnePrimeCount_pos`.
  - Section 3, lines 340–346 (Theorem 3.3, `\label{tFW}`):
    `exists_classGroupTorsionCard_le_of_relDegOnePrimeCount_pos`,
    `exists_classGroupTorsionCard_le_of_mem_extFamily`.

## Formalization notes

In `TorsionV7.tex` lines 385–390, the paper quotes Friedman's
universal bound $R_K \ge 0.205$ to obtain $\lceil R_K \rceil < 5 R_K$ and partitions $\mathcal{F}$
into $n \in [1, 5 R_K)$ cells of diameter $\le c_{\mathrm{cell}}(d, k, \ell)$. Our formalization
uses the unconditional degree-only regulator lower bound
`TauCeti.NumberField.Units.regulatorLowerBound` and partitions the Minkowski-basis fundamental
parallelepiped directly into
$n = \prod_i \max(1, \lceil \|\mathbf{u}_i\| \rceil) \le C_{\mathrm{reg}}(D) \cdot R_K$ boxes of
Euclidean diameter at most `Units.rank K ≤ D`, yielding an explicit constant $c_{\mathrm{tFW}} =
\exp(D^2)$ depending only on $D = d[k : \mathbb{Q}]$ (in particular independent of $\epsilon$,
unlike the typo on line 417 writing `c_{tFW}(d, k, ℓ, ε)`).
-/

public section

open Filter Height Ideal IsDedekindDomain MeasureTheory Module NumberField
  NumberField.InfinitePlace NumberField.Units TauCeti TauCeti.NumberField.Units
open scoped NumberField nonZeroDivisors

namespace Papers.arxiv_2309_07204

/-! ### 1. Unit Log-Lattice Minkowski Basis and Bounded-Diameter Cell Partition -/

section UnitLogCells

/-- **Lemma 3.2 (`\label{lMinkowski}` of `TorsionV7.tex`)**: every discrete $\mathbb{Z}$-submodule
$\mathcal{L} \subseteq \mathbb{R}^n$ (of arbitrary rank
$m = \dim_{\mathbb{R}} \mathrm{span}_{\mathbb{R}}(\mathcal{L}) \le n$, without assuming full rank)
admits a Minkowski-reduced $\mathbb{Z}$-basis (`ZLattice.IsMinkowskiBasis`). -/
theorem exists_isMinkowskiBasis_euclidean {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] :
    ∃ b : Module.Basis
        (Fin (Module.finrank ℝ (Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin n)))))) ℤ L,
      ZLattice.IsMinkowskiBasis b :=
  ZLattice.exists_isMinkowskiBasis_of_discrete L

/-- Uniform positive lower bound on `Units.regulator K` depending only on `D = [K : ℚ]`. -/
private lemma exists_uniform_regulator_lower_bound (D : ℕ) :
    ∃ rmin > (0 : ℝ), ∀ (K : Type*) [Field K] [NumberField K],
      Module.finrank ℚ K = D → rmin ≤ Units.regulator K := by
  have hne : (Finset.image (regulatorLowerBound D) (Finset.range (D + 1))).Nonempty :=
    Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ D)⟩
  set rmin : ℝ := (Finset.image (regulatorLowerBound D) (Finset.range (D + 1))).min' hne
  have hrmin_pos : 0 < rmin := by
    have hmem : rmin ∈ Finset.image (regulatorLowerBound D) (Finset.range (D + 1)) :=
      Finset.min'_mem _ hne
    obtain ⟨y, -, hy_eq⟩ := Finset.mem_image.mp hmem
    exact hy_eq ▸ regulatorLowerBound_pos D y
  refine ⟨rmin, hrmin_pos, fun K _ _ hfin ↦ ?_⟩
  have hrank_le : Units.rank K < D + 1 := by
    have hcard := card_add_two_mul_card_eq_rank K
    have hf : Fintype.card (InfinitePlace K) = nrRealPlaces K + nrComplexPlaces K :=
      card_eq_nrRealPlaces_add_nrComplexPlaces K
    change Fintype.card (InfinitePlace K) - 1 < D + 1
    omega
  calc rmin
      ≤ regulatorLowerBound D (Units.rank K) :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hrank_le, rfl⟩)
    _ = regulatorLowerBound (Module.finrank ℚ K) (Units.rank K) := by rw [hfin]
    _ ≤ Units.regulator K := regulatorLowerBound_le_regulator K

/-- Every nonzero vector `v ∈ TauCeti.euclideanUnitLattice K` has Euclidean norm at least
`PaperLib.algRelHeightLowerBound [K : ℚ] / Real.sqrt [K : ℚ]`
(equation `(3.4)` / `\label{eLowerui}`). -/
private lemma algRelHeightLowerBound_div_sqrt_le_norm_of_mem_euclideanUnitLattice
    (K : Type*) [Field K] [NumberField K] {v : TauCeti.euclideanLogSpace K}
    (hvL : v ∈ TauCeti.euclideanUnitLattice K) (hv0 : v ≠ 0) :
    PaperLib.algRelHeightLowerBound (Module.finrank ℚ K) /
      Real.sqrt (Module.finrank ℚ K) ≤ ‖v‖ := by
  have hvfull : TauCeti.euclideanLogSpaceEquiv K v ∈ TauCeti.fullUnitLattice K :=
    (TauCeti.mem_euclideanUnitLattice_iff K v).mp hvL
  obtain ⟨u_add, hu_eq⟩ := (TauCeti.mem_fullUnitLattice K _).mp hvfull
  set u : (𝓞 K)ˣ := u_add.toMul
  have hu_nt : u ∉ NumberField.Units.torsion K := by
    intro htor
    apply hv0
    apply (TauCeti.euclideanLogSpaceEquiv K).injective
    rw [map_zero, ← hu_eq]
    exact (TauCeti.unitLogEmbedding_eq_zero_iff K u_add).mpr htor
  have hu_not_fin : ¬ IsOfFinOrder ((u : 𝓞 K) : K) := by
    intro hfin
    apply hu_nt
    rw [NumberField.Units.torsion, CommGroup.mem_torsion]
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
    apply Units.ext
    apply NumberField.RingOfIntegers.coe_injective
    rw [← NumberField.RingOfIntegers.coe_eq_algebraMap,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap]
    simpa using hpow
  have hu0 : ((u : 𝓞 K) : K) ≠ 0 := by
    simp [NumberField.RingOfIntegers.coe_eq_algebraMap]
  have hrel : PaperLib.algRelHeightLowerBound (Module.finrank ℚ K) ≤
      Height.logHeight₁ ((u : 𝓞 K) : K) :=
    PaperLib.algRelHeightLowerBound_le_logHeight₁ hu0 hu_not_fin
  have hcoord : ∀ w : InfinitePlace K,
      v.1 w = (w.mult : ℝ) * Real.log (w ((u : 𝓞 K) : K)) := fun w ↦ by
    have h1 := congrArg (fun x : singleParityCheckCode ℝ (InfinitePlace K) ↦ x.val w) hu_eq
    simpa [u, TauCeti.euclideanLogSpaceEquiv_apply, TauCeti.unitLogEmbedding_apply] using h1.symm
  have h2h : 2 * Height.logHeight₁ ((u : 𝓞 K) : K) = ∑ w : InfinitePlace K, |v.1 w| := by
    rw [TauCeti.NumberField.Units.two_mul_logHeight₁_eq_sum_mult_mul_abs_log u]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hcoord w, abs_mul, Nat.abs_cast]
  have hcs : (∑ w : InfinitePlace K, |v.1 w|) ^ 2 ≤
      (Fintype.card (InfinitePlace K) : ℝ) * ∑ w : InfinitePlace K, (v.1 w) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (InfinitePlace K))
      (fun _ ↦ (1 : ℝ)) (fun w ↦ |v.1 w|)
    simpa [sq_abs] using h
  have hnorm_sq : ∑ w : InfinitePlace K, (v.1 w) ^ 2 = ‖v‖ ^ 2 := by
    change ∑ w : InfinitePlace K, (v.1 w) ^ 2 = ‖v.1‖ ^ 2
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun w _ ↦ by positivity)]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hcard_le : (Fintype.card (InfinitePlace K) : ℝ) ≤ Module.finrank ℚ K := by
    have h1 := card_add_two_mul_card_eq_rank K
    have h2 : Fintype.card (InfinitePlace K) = nrRealPlaces K + nrComplexPlaces K :=
      card_eq_nrRealPlaces_add_nrComplexPlaces K
    exact_mod_cast (show Fintype.card (InfinitePlace K) ≤ Module.finrank ℚ K by omega)
  have hD_pos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hsum_le : ∑ w : InfinitePlace K, |v.1 w| ≤ Real.sqrt (Module.finrank ℚ K) * ‖v‖ := by
    have hsq : (∑ w : InfinitePlace K, |v.1 w|) ^ 2 ≤
        (Real.sqrt (Module.finrank ℚ K) * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hD_pos.le, ← hnorm_sq]
      exact hcs.trans (mul_le_mul_of_nonneg_right hcard_le
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hnonneg : 0 ≤ Real.sqrt (Module.finrank ℚ K) * ‖v‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [sq_nonneg ((∑ w : InfinitePlace K, |v.1 w|) - Real.sqrt (Module.finrank ℚ K) * ‖v‖),
      Finset.sum_nonneg (s := (Finset.univ : Finset (InfinitePlace K)))
        (fun w _ ↦ abs_nonneg (v.1 w))]
  have hdiv_pos : 0 < Real.sqrt (Module.finrank ℚ K) := Real.sqrt_pos.mpr hD_pos
  rw [div_le_iff₀' hdiv_pos]
  have hhh : 0 ≤ Height.logHeight₁ ((u : 𝓞 K) : K) := Height.zero_le_logHeight₁ _
  linarith

/-- The real dimension of `TauCeti.euclideanLogSpace K` equals `Units.rank K`. -/
private lemma finrank_euclideanLogSpace (K : Type*) [Field K] [NumberField K] :
    Module.finrank ℝ (TauCeti.euclideanLogSpace K) = Units.rank K := by
  classical
  rw [Module.finrank_eq_card_basis (TauCeti.euclideanLogBasis K)]
  simp [NumberField.Units.rank]

/-- **Minkowski unit-log cell partition**: for every degree `D ≥ 1`, there exists `C_reg > 0`
depending only on `D` such that every number field `K` of degree `[K : ℚ] = D` admits a finite
index type `ι` of cells with `1 ≤ Fintype.card ι` and `(Fintype.card ι : ℝ) ≤ C_reg * regulator K`,
together with an assignment on nonzero elements `α : K` of a unit `g_α : (𝓞 K)ˣ`, average weighted
log `y_α : ℝ`, and cell index `idx_α : ι` such that whenever `idx_{α₁} = idx_{α₂}` and
`y_{α₁} ≤ y_{α₂}`, every infinite place `w : InfinitePlace K` satisfies
`w ((g₁ : K) * α₁ / ((g₂ : K) * α₂)) ^ w.mult ≤ Real.exp D`. -/
theorem exists_unitLogCellPartition {D : ℕ} (hD : 1 ≤ D) :
    ∃ C_reg > (0 : ℝ), ∀ (K : Type*) [Field K] [NumberField K],
      Module.finrank ℚ K = D →
      ∃ (ι : Type) (_ : Fintype ι),
        1 ≤ Fintype.card ι ∧
        (Fintype.card ι : ℝ) ≤ C_reg * Units.regulator K ∧
        ∃ (g : {α : K // α ≠ 0} → (𝓞 K)ˣ) (y : {α : K // α ≠ 0} → ℝ)
          (idx : {α : K // α ≠ 0} → ι),
          ∀ a b : {α : K // α ≠ 0},
            idx a = idx b → y a ≤ y b →
            ∀ w : InfinitePlace K,
              w ((((g a : 𝓞 K) : K) * a.1) / (((g b : 𝓞 K) : K) * b.1)) ^ w.mult ≤
                Real.exp (D : ℝ) := by
  classical
  obtain ⟨rmin, hrmin_pos, hrmin⟩ := exists_uniform_regulator_lower_bound D
  let c_low : ℝ := PaperLib.algRelHeightLowerBound D / Real.sqrt (D : ℝ)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hc_low_pos : 0 < c_low :=
    div_pos (PaperLib.algRelHeightLowerBound_pos D) (Real.sqrt_pos.mpr hD_pos)
  let M_fac : ℝ := (1 + 1 / c_low) ^ D * ((3 / 2 : ℝ) ^ (D * (D - 1) / 2) *
    (Real.sqrt (D : ℝ)) ^ D) * Real.sqrt ((D : ℝ) + 1)
  let C_reg : ℝ := max (1 / rmin) M_fac
  have hC_reg_pos : 0 < C_reg := lt_of_lt_of_le (div_pos one_pos hrmin_pos) (le_max_left _ _)
  refine ⟨C_reg, hC_reg_pos, fun K _ _ hfin ↦ ?_⟩
  set r : ℕ := Units.rank K
  have hr_le : r ≤ D := by
    have h1 := card_add_two_mul_card_eq_rank K
    have h2 : Fintype.card (InfinitePlace K) = nrRealPlaces K + nrComplexPlaces K :=
      card_eq_nrRealPlaces_add_nrComplexPlaces K
    change Fintype.card (InfinitePlace K) - 1 ≤ D
    omega
  have hfin_log : Module.finrank ℝ (TauCeti.euclideanLogSpace K) = r :=
    finrank_euclideanLogSpace K
  let onb : OrthonormalBasis (Fin r) ℝ (TauCeti.euclideanLogSpace K) :=
    (stdOrthonormalBasis ℝ (TauCeti.euclideanLogSpace K)).reindex (finCongr hfin_log)
  let e : TauCeti.euclideanLogSpace K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) := onb.repr
  let L_euc : Submodule ℤ (EuclideanSpace ℝ (Fin r)) :=
    ZLattice.comap ℝ (TauCeti.euclideanUnitLattice K) e.symm.toLinearEquiv.toLinearMap
  have : DiscreteTopology L_euc := by
    dsimp only [L_euc]
    infer_instance
  have : IsZLattice ℝ L_euc := by
    dsimp only [L_euc]
    infer_instance
  have hcov : ZLattice.covolume L_euc volume = Real.sqrt (r + 1) * Units.regulator K := by
    have hmp : MeasurePreserving e.symm.toContinuousLinearEquiv volume volume :=
      e.symm.measurePreserving
    have hcomap := ZLattice.covolume_comap (TauCeti.euclideanUnitLattice K) volume volume hmp
    exact hcomap.trans (TauCeti.covolume_euclideanUnitLattice K)
  obtain ⟨b_raw, hb_raw⟩ := ZLattice.exists_isMinkowskiBasis L_euc
  have hfin_euc : Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = r := finrank_euclideanSpace_fin
  let b : Module.Basis (Fin r) ℤ L_euc := b_raw.reindex (finCongr hfin_euc)
  have hb : ZLattice.IsMinkowskiBasis b :=
    (ZLattice.isMinkowskiBasis_reindex_finCongr b_raw hfin_euc).mpr hb_raw
  have hb_low : ∀ i : Fin r, c_low ≤ ‖(b i : EuclideanSpace ℝ (Fin r))‖ := fun i ↦ by
    have hmem : e.symm (b i : EuclideanSpace ℝ (Fin r)) ∈ TauCeti.euclideanUnitLattice K :=
      (b i).2
    have hne : e.symm (b i : EuclideanSpace ℝ (Fin r)) ≠ 0 := by
      intro h0
      exact ZLattice.coe_basis_ne_zero b i (e.symm.injective (by simpa using h0))
    have hlow := algRelHeightLowerBound_div_sqrt_le_norm_of_mem_euclideanUnitLattice K hmem hne
    rw [e.symm.norm_map, hfin] at hlow
    exact hlow
  let m : Fin r → ℕ := fun i ↦ max 1 ⌈‖(b i : EuclideanSpace ℝ (Fin r))‖⌉₊
  have hm_pos : ∀ i : Fin r, 1 ≤ m i := fun i ↦ le_max_left _ _
  have hm_ge : ∀ i : Fin r, ‖(b i : EuclideanSpace ℝ (Fin r))‖ ≤ (m i : ℝ) := fun i ↦
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈‖(b i : EuclideanSpace ℝ (Fin r))‖⌉₊)
  have hm_le : ∀ i : Fin r, (m i : ℝ) ≤ (1 + 1 / c_low) * ‖(b i : EuclideanSpace ℝ (Fin r))‖ := by
    intro i
    have hnorm_pos : 0 < ‖(b i : EuclideanSpace ℝ (Fin r))‖ := lt_of_lt_of_le hc_low_pos (hb_low i)
    have hceil_lt : (⌈‖(b i : EuclideanSpace ℝ (Fin r))‖⌉₊ : ℝ) ≤
        ‖(b i : EuclideanSpace ℝ (Fin r))‖ + 1 :=
      (Nat.ceil_lt_add_one (norm_nonneg _)).le
    have h1 : (m i : ℝ) ≤ ‖(b i : EuclideanSpace ℝ (Fin r))‖ + 1 := by
      dsimp only [m]
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith) hceil_lt
    have h2 : (1 : ℝ) ≤ (1 / c_low) * ‖(b i : EuclideanSpace ℝ (Fin r))‖ := by
      rw [one_div, inv_mul_eq_div, one_le_div hc_low_pos]
      exact hb_low i
    linarith
  let ι : Type := ∀ i : Fin r, Fin (m i)
  have hcard_eq : Fintype.card ι = ∏ i : Fin r, m i := by
    simp [ι, Fintype.card_pi, Fintype.card_fin]
  have hcard_ge : 1 ≤ Fintype.card ι := by
    rw [hcard_eq]
    exact Finset.one_le_prod fun i _ ↦ hm_pos i
  have hcard_le : (Fintype.card ι : ℝ) ≤ C_reg * Units.regulator K := by
    rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
    · have hcard1 : Fintype.card ι = 1 := by
        rw [hcard_eq]
        exact Finset.prod_eq_one fun i _ ↦ absurd i.isLt (by omega)
      rw [hcard1, Nat.cast_one]
      calc (1 : ℝ) = (1 / rmin) * rmin := by field_simp [hrmin_pos.ne']
        _ ≤ C_reg * Units.regulator K :=
            mul_le_mul (le_max_left _ _) (hrmin K hfin) hrmin_pos.le hC_reg_pos.le
    · have hprod_bound := hb.prod_norm_le_mul_covolume
      rw [hcov] at hprod_bound
      have hr_le_R : (r : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hr_le
      have hfac1 : (1 + 1 / c_low) ^ r ≤ (1 + 1 / c_low) ^ D :=
        pow_le_pow_right₀ (by linarith [div_pos one_pos hc_low_pos]) hr_le
      have hfac2 : (3 / 2 : ℝ) ^ (r * (r - 1) / 2) ≤ (3 / 2 : ℝ) ^ (D * (D - 1) / 2) := by
        refine pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) ?_
        exact Nat.div_le_div_right (Nat.mul_le_mul hr_le (Nat.sub_le_sub_right hr_le 1))
      have hfac3 : (Real.sqrt (r : ℝ)) ^ r ≤ (Real.sqrt (D : ℝ)) ^ D := by
        have h1_le_sqD : (1 : ℝ) ≤ Real.sqrt (D : ℝ) := by
          rw [Real.one_le_sqrt]; exact_mod_cast hD
        calc (Real.sqrt (r : ℝ)) ^ r
            ≤ (Real.sqrt (D : ℝ)) ^ r :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hr_le_R) r
          _ ≤ (Real.sqrt (D : ℝ)) ^ D := pow_le_pow_right₀ h1_le_sqD hr_le
      have hfac4 : Real.sqrt ((r : ℝ) + 1) ≤ Real.sqrt ((D : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by linarith)
      calc (Fintype.card ι : ℝ)
          = ∏ i : Fin r, (m i : ℝ) := by rw [hcard_eq, Nat.cast_prod]
        _ ≤ ∏ i : Fin r, ((1 + 1 / c_low) * ‖(b i : EuclideanSpace ℝ (Fin r))‖) :=
            Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) fun i _ ↦ hm_le i
        _ = (1 + 1 / c_low) ^ r * ∏ i : Fin r, ‖(b i : EuclideanSpace ℝ (Fin r))‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ (1 + 1 / c_low) ^ r *
              (((3 / 2 : ℝ) ^ (r * (r - 1) / 2) * (Real.sqrt (r : ℝ)) ^ r) *
                (Real.sqrt ((r : ℝ) + 1) * Units.regulator K)) :=
            mul_le_mul_of_nonneg_left hprod_bound (by positivity)
        _ = ((1 + 1 / c_low) ^ r * ((3 / 2 : ℝ) ^ (r * (r - 1) / 2) *
              (Real.sqrt (r : ℝ)) ^ r) * Real.sqrt ((r : ℝ) + 1)) * Units.regulator K := by ring
        _ ≤ M_fac * Units.regulator K := by
            refine mul_le_mul_of_nonneg_right ?_ (Units.regulator_pos K).le
            dsimp only [M_fac]
            gcongr
        _ ≤ C_reg * Units.regulator K :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Units.regulator_pos K).le
  -- Now construct `bR : Basis (Fin r) ℝ (EuclideanSpace ℝ (Fin r))` from `b`, reduce any `α ≠ 0`.
  let bR : Module.Basis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)) := b.ofZLatticeBasis ℝ L_euc
  have hbR_apply : ∀ i : Fin r, bR i = (b i : EuclideanSpace ℝ (Fin r)) :=
    b.ofZLatticeBasis_apply ℝ L_euc
  let y : {α : K // α ≠ 0} → ℝ := fun a ↦
    (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w a.1)) / (D : ℝ)
  have hsum_mult : ∑ w : InfinitePlace K, (w.mult : ℝ) = (D : ℝ) := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq, hfin]
  let proj : {α : K // α ≠ 0} → TauCeti.euclideanLogSpace K := fun a ↦
    ⟨WithLp.toLp 2 (fun w : InfinitePlace K ↦
      (w.mult : ℝ) * Real.log (w a.1) - y a * (w.mult : ℝ)), by
      change (fun w : InfinitePlace K ↦
        (w.mult : ℝ) * Real.log (w a.1) - y a * (w.mult : ℝ)) ∈
        singleParityCheckCode ℝ (InfinitePlace K)
      rw [mem_singleParityCheckCode, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_mult]
      dsimp only [y]
      rw [div_mul_cancel₀ _ hD_pos.ne', sub_self]⟩
  -- For each `a`, let `k_i = ⌊(bR.repr (e (proj a))) i⌋`, so `∑ k_i • b i ∈ L_euc`.
  have hex_unit : ∀ a : {α : K // α ≠ 0},
      ∃ g_a : (𝓞 K)ˣ,
        TauCeti.euclideanLogSpaceEquiv K
          (e.symm (∑ i : Fin r,
            (⌊bR.repr (e (proj a)) i⌋ : ℤ) • (b i : EuclideanSpace ℝ (Fin r)))) =
        TauCeti.unitLogEmbedding K (Additive.ofMul g_a⁻¹) := fun a ↦ by
    have hmem_Leuc :
        (∑ i : Fin r, (⌊bR.repr (e (proj a)) i⌋ : ℤ) • (b i : EuclideanSpace ℝ (Fin r))) ∈ L_euc :=
      L_euc.sum_mem fun i _ ↦ L_euc.smul_mem _ (b i).2
    have hmem_full :
        TauCeti.euclideanLogSpaceEquiv K
          (e.symm (∑ i : Fin r,
            (⌊bR.repr (e (proj a)) i⌋ : ℤ) • (b i : EuclideanSpace ℝ (Fin r))))
          ∈ TauCeti.fullUnitLattice K :=
      (TauCeti.mem_euclideanUnitLattice_iff K _).mp hmem_Leuc
    obtain ⟨u_add, hu_eq⟩ := (TauCeti.mem_fullUnitLattice K _).mp hmem_full
    refine ⟨u_add.toMul⁻¹, ?_⟩
    simpa [inv_inv] using hu_eq.symm
  choose g hg using hex_unit
  let frac : {α : K // α ≠ 0} → Fin r → ℝ := fun a i ↦ Int.fract (bR.repr (e (proj a)) i)
  have hfrac_mem : ∀ a i, 0 ≤ frac a i ∧ frac a i < 1 := fun a i ↦
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  let idx : {α : K // α ≠ 0} → ι := fun a i ↦
    ⟨⌊(m i : ℝ) * frac a i⌋₊, by
      have h1 : (m i : ℝ) * frac a i < (m i : ℝ) := by
        have hm0 : (0 : ℝ) < (m i : ℝ) := Nat.cast_pos.mpr (hm_pos i)
        nlinarith [(hfrac_mem a i).2]
      exact (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (hfrac_mem a i).1)).mpr h1⟩
  refine ⟨ι, inferInstance, hcard_ge, hcard_le, g, y, idx, fun a b_elt hidx hy_le w ↦ ?_⟩
  -- Compute `e (proj a) - ∑ ⌊...⌋ • b i = ∑ frac a i • bR i`.
  have hrem : ∀ c : {α : K // α ≠ 0},
      ∀ v : InfinitePlace K,
        (v.mult : ℝ) * Real.log (v (((g c : 𝓞 K) : K) * c.1)) =
          (e.symm (∑ i : Fin r, frac c i • (b i : EuclideanSpace ℝ (Fin r)))).1 v +
            y c * (v.mult : ℝ) := fun c v ↦ by
    have hunit_coord :
        (e.symm (∑ i : Fin r,
          (⌊bR.repr (e (proj c)) i⌋ : ℤ) • (b i : EuclideanSpace ℝ (Fin r)))).1 v =
          -((v.mult : ℝ) * Real.log (v ((g c : 𝓞 K) : K))) := by
      have h1 := congrArg (fun x : singleParityCheckCode ℝ (InfinitePlace K) ↦ x.val v) (hg c)
      rw [TauCeti.euclideanLogSpaceEquiv_apply, TauCeti.unitLogEmbedding_apply,
        toMul_ofMul] at h1
      have hinv : algebraMap (𝓞 K) K (((g c)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = (((g c : 𝓞 K) : K))⁻¹ := by
        have hmul : (((g c : 𝓞 K) : K)) * algebraMap (𝓞 K) K (((g c)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
          simp [NumberField.RingOfIntegers.coe_eq_algebraMap]
        exact eq_inv_of_mul_eq_one_right hmul
      rw [hinv, map_inv₀, Real.log_inv, mul_neg] at h1
      exact h1
    have hdiff :
        e (proj c) -
          ∑ i : Fin r, (⌊bR.repr (e (proj c)) i⌋ : ℤ) • (b i : EuclideanSpace ℝ (Fin r)) =
          ∑ i : Fin r, frac c i • (b i : EuclideanSpace ℝ (Fin r)) := by
      have hrepr := (bR.sum_repr (e (proj c))).symm
      calc e (proj c) -
              ∑ i : Fin r, (⌊bR.repr (e (proj c)) i⌋ : ℤ) • (b i : EuclideanSpace ℝ (Fin r))
          = (∑ i : Fin r, bR.repr (e (proj c)) i • bR i) -
              ∑ i : Fin r, (⌊bR.repr (e (proj c)) i⌋ : ℤ) • (b i : EuclideanSpace ℝ (Fin r)) := by
            rw [← hrepr]
        _ = ∑ i : Fin r, (bR.repr (e (proj c)) i • bR i -
              (⌊bR.repr (e (proj c)) i⌋ : ℤ) • (b i : EuclideanSpace ℝ (Fin r))) :=
            (Finset.sum_sub_distrib _ _).symm
        _ = ∑ i : Fin r, frac c i • (b i : EuclideanSpace ℝ (Fin r)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hbR_apply i, ← Int.cast_smul_eq_zsmul ℝ, ← sub_smul]
            rfl
    have hsymm_eq :
        e.symm (∑ i : Fin r, frac c i • (b i : EuclideanSpace ℝ (Fin r))) =
          proj c - e.symm (∑ i : Fin r, (⌊bR.repr (e (proj c)) i⌋ : ℤ) •
            (b i : EuclideanSpace ℝ (Fin r))) := by
      rw [← hdiff, map_sub, e.symm_apply_apply]
    have hcoord_v := congrArg (fun x : TauCeti.euclideanLogSpace K ↦ x.1 v) hsymm_eq
    change (e.symm (∑ i : Fin r, frac c i • (b i : EuclideanSpace ℝ (Fin r)))).1 v =
      ((v.mult : ℝ) * Real.log (v c.1) - y c * (v.mult : ℝ)) -
        (e.symm (∑ i : Fin r, (⌊bR.repr (e (proj c)) i⌋ : ℤ) •
          (b i : EuclideanSpace ℝ (Fin r)))).1 v at hcoord_v
    rw [hunit_coord] at hcoord_v
    have hg0 : ((g c : 𝓞 K) : K) ≠ 0 := by
      simp [NumberField.RingOfIntegers.coe_eq_algebraMap]
    have hv_pos1 : v ((g c : 𝓞 K) : K) ≠ 0 := (map_ne_zero v).mpr hg0
    have hv_pos2 : v c.1 ≠ 0 := (map_ne_zero v).mpr c.2
    rw [map_mul, Real.log_mul hv_pos1 hv_pos2, mul_add]
    linarith
  -- Bound the Euclidean norm of the difference between the remainders of `a` and `b_elt`.
  set diff_euc : EuclideanSpace ℝ (Fin r) :=
    ∑ i : Fin r, (frac a i - frac b_elt i) • (b i : EuclideanSpace ℝ (Fin r))
  have hdiff_norm : ‖diff_euc‖ ≤ (D : ℝ) := by
    have hcell : ∀ i : Fin r, |frac a i - frac b_elt i| ≤ 1 / (m i : ℝ) := fun i ↦ by
      have hi_eq : ⌊(m i : ℝ) * frac a i⌋₊ = ⌊(m i : ℝ) * frac b_elt i⌋₊ :=
        congrArg Fin.val (congrFun hidx i)
      have hm_posR : (0 : ℝ) < (m i : ℝ) := Nat.cast_pos.mpr (hm_pos i)
      have ha1 := Nat.floor_le (mul_nonneg hm_posR.le (hfrac_mem a i).1)
      have ha2 := Nat.lt_floor_add_one ((m i : ℝ) * frac a i)
      have hb1 := Nat.floor_le (mul_nonneg hm_posR.le (hfrac_mem b_elt i).1)
      have hb2 := Nat.lt_floor_add_one ((m i : ℝ) * frac b_elt i)
      rw [hi_eq] at ha1 ha2
      have hmul_abs : (m i : ℝ) * |frac a i - frac b_elt i| ≤ 1 := by
        rw [← abs_of_pos hm_posR, ← abs_mul, mul_sub]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rwa [le_div_iff₀' hm_posR]
    calc ‖diff_euc‖
        ≤ ∑ i : Fin r, ‖(frac a i - frac b_elt i) • (b i : EuclideanSpace ℝ (Fin r))‖ :=
          norm_sum_le _ _
      _ = ∑ i : Fin r, |frac a i - frac b_elt i| * ‖(b i : EuclideanSpace ℝ (Fin r))‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin r, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hm_posR : (0 : ℝ) < (m i : ℝ) := Nat.cast_pos.mpr (hm_pos i)
          calc |frac a i - frac b_elt i| * ‖(b i : EuclideanSpace ℝ (Fin r))‖
              ≤ (1 / (m i : ℝ)) * (m i : ℝ) :=
                mul_le_mul (hcell i) (hm_ge i) (norm_nonneg _) (by positivity)
            _ = 1 := one_div_mul_cancel hm_posR.ne'
      _ = (r : ℝ) := by simp
      _ ≤ (D : ℝ) := Nat.cast_le.mpr hr_le
  have hcoord_diff :
      (e.symm (∑ i : Fin r, frac a i • (b i : EuclideanSpace ℝ (Fin r)))).1 w -
        (e.symm (∑ i : Fin r, frac b_elt i • (b i : EuclideanSpace ℝ (Fin r)))).1 w ≤ (D : ℝ) := by
    have hsub :
        e.symm (∑ i : Fin r, frac a i • (b i : EuclideanSpace ℝ (Fin r))) -
          e.symm (∑ i : Fin r, frac b_elt i • (b i : EuclideanSpace ℝ (Fin r))) =
        e.symm diff_euc := by
      rw [← map_sub]
      congr 1
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
    have hval_le : |(e.symm diff_euc).1 w| ≤ ‖e.symm diff_euc‖ := by
      have h1 : ‖(e.symm diff_euc).1 w‖ ≤ ‖(e.symm diff_euc).1‖ :=
        PiLp.norm_apply_le (e.symm diff_euc).1 w
      rw [Real.norm_eq_abs] at h1
      exact h1
    have hcoord_eq :
        (e.symm (∑ i : Fin r, frac a i • (b i : EuclideanSpace ℝ (Fin r)))).1 w -
          (e.symm (∑ i : Fin r, frac b_elt i • (b i : EuclideanSpace ℝ (Fin r)))).1 w =
        (e.symm diff_euc).1 w :=
      congrArg (fun x : TauCeti.euclideanLogSpace K ↦ x.1 w) hsub
    rw [hcoord_eq]
    calc (e.symm diff_euc).1 w
        ≤ |(e.symm diff_euc).1 w| := le_abs_self _
      _ ≤ ‖e.symm diff_euc‖ := hval_le
      _ = ‖diff_euc‖ := e.symm.norm_map diff_euc
      _ ≤ (D : ℝ) := hdiff_norm
  have hga0 : ((g a : 𝓞 K) : K) * a.1 ≠ 0 :=
    mul_ne_zero (by simp [NumberField.RingOfIntegers.coe_eq_algebraMap]) a.2
  have hgb0 : ((g b_elt : 𝓞 K) : K) * b_elt.1 ≠ 0 :=
    mul_ne_zero (by simp [NumberField.RingOfIntegers.coe_eq_algebraMap]) b_elt.2
  have hq_pos : 0 < w ((((g a : 𝓞 K) : K) * a.1) / (((g b_elt : 𝓞 K) : K) * b_elt.1)) :=
    lt_of_le_of_ne (apply_nonneg w _) (Ne.symm ((map_ne_zero w).mpr (div_ne_zero hga0 hgb0)))
  have hlog_le :
      Real.log (w ((((g a : 𝓞 K) : K) * a.1) / (((g b_elt : 𝓞 K) : K) * b_elt.1)) ^ w.mult) ≤
        (D : ℝ) := by
    rw [Real.log_pow, map_div₀, Real.log_div ((map_ne_zero w).mpr hga0) ((map_ne_zero w).mpr hgb0),
      mul_sub, hrem a w, hrem b_elt w]
    have hw_nn : (0 : ℝ) ≤ (w.mult : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hy_le hw_nn]
  have hpow_pos :
      0 < w ((((g a : 𝓞 K) : K) * a.1) / (((g b_elt : 𝓞 K) : K) * b_elt.1)) ^ w.mult :=
    pow_pos hq_pos w.mult
  calc w ((((g a : 𝓞 K) : K) * a.1) / (((g b_elt : 𝓞 K) : K) * b_elt.1)) ^ w.mult
      = Real.exp (Real.log
          (w ((((g a : 𝓞 K) : K) * a.1) / (((g b_elt : 𝓞 K) : K) * b_elt.1)) ^ w.mult)) :=
        (Real.exp_log hpow_pos).symm
    _ ≤ Real.exp (D : ℝ) := Real.exp_le_exp.mpr hlog_le

end UnitLogCells

/-! ### 2. Cauchy–Schwarz Fiber Bound and Off-Diagonal $S_\ell$-Injection -/

section FiberBound

/-- Finite-place contribution to `Height.mulHeight₁ β` when
`spanSingleton (𝓞 K)⁰ β = (𝔓₁ * 𝔓₂⁻¹) ^ ℓ` for distinct height-one primes `𝔓₁, 𝔓₂`:
the finite part of the multiplicative height is at most `(Ideal.absNorm 𝔓₂.asIdeal) ^ ℓ`. -/
private lemma mulHeight₁_le_of_spanSingleton_eq_prime_div_pow
    {K : Type*} [Field K] [NumberField K] {ℓ : ℕ}
    {𝔓₁ 𝔓₂ : HeightOneSpectrum (𝓞 K)} (hne : 𝔓₁ ≠ 𝔓₂) {β : K}
    (hspan : FractionalIdeal.spanSingleton (𝓞 K)⁰ β =
      ((𝔓₁.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
        (𝔓₂.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹) ^ ℓ)
    {M : ℝ} (hM : 1 ≤ M)
    (hinf : ∀ w : InfinitePlace K, w β ^ w.mult ≤ M) :
    Height.mulHeight₁ β ≤ M ^ (Module.finrank ℚ K) * (Ideal.absNorm 𝔓₂.asIdeal : ℝ) ^ ℓ := by
  classical
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [map_zero] at hspan
    have h1 : (𝔓₁.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.mpr 𝔓₁.ne_bot
    have h2 : ((𝔓₂.asIdeal : FractionalIdeal (𝓞 K)⁰ K))⁻¹ ≠ 0 :=
      inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr 𝔓₂.ne_bot)
    exact pow_ne_zero ℓ (mul_ne_zero h1 h2) hspan.symm
  have hcount : ∀ v : HeightOneSpectrum (𝓞 K),
      -WithZero.log (v.valuation K β) =
        (ℓ : ℤ) * ((if 𝔓₁ = v then (1 : ℤ) else 0) - (if 𝔓₂ = v then 1 else 0)) := fun v ↦ by
    have hpr := FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation K v (Units.mk0 β hβ0)
    rw [coe_toPrincipalIdeal, Units.val_mk0, hspan, FractionalIdeal.count_pow,
      FractionalIdeal.count_mul K v (FractionalIdeal.coeIdeal_ne_zero.mpr 𝔓₁.ne_bot)
        (inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr 𝔓₂.ne_bot)),
      FractionalIdeal.count_inv, FractionalIdeal.count_maximal K v 𝔓₁,
      FractionalIdeal.count_maximal K v 𝔓₂] at hpr
    linarith
  have hmem_int : β ∈ ({𝔓₂} : Set (HeightOneSpectrum (𝓞 K))).integer K := by
    rw [Set.mem_integer_iff_finitePlace]
    intro v hv
    have hv_ne : 𝔓₂ ≠ v := fun h ↦ hv (Set.mem_singleton_iff.mpr h.symm)
    rw [FinitePlace.mk_apply_le_one_iff]
    have hc := hcount v
    simp only [hv_ne, ↓reduceIte, sub_zero] at hc
    have hlog_le : WithZero.log (v.valuation K β) ≤ 0 := by
      split_ifs at hc <;> omega
    exact WithZero.le_exp_of_log_le hlog_le
  have hheight_eq := NumberField.mulHeight₁_eq_prod_of_mem_integer ({𝔓₂} : Finset _)
    (by simpa using hmem_int)
  rw [hheight_eq, Finset.prod_singleton]
  have hfp2 : FinitePlace.mk 𝔓₂ β = (Ideal.absNorm 𝔓₂.asIdeal : ℝ) ^ ℓ := by
    rw [FinitePlace.apply_eq_absNorm_zpow (FinitePlace.mk 𝔓₂) hβ0, FinitePlace.maximalIdeal_mk]
    have hc := hcount 𝔓₂
    simp only [hne, ↓reduceIte, zero_sub] at hc
    have hlog_eq : WithZero.log (𝔓₂.valuation K β) = (ℓ : ℤ) := by omega
    rw [hlog_eq, zpow_natCast]
  have hmax2 : max (FinitePlace.mk 𝔓₂ β) 1 = (Ideal.absNorm 𝔓₂.asIdeal : ℝ) ^ ℓ := by
    rw [hfp2]
    exact max_eq_left (one_le_pow₀ (by
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm 𝔓₂).le))
  rw [hmax2]
  have hinf_prod :
      ∏ w : InfinitePlace K, max (w β) 1 ^ w.mult ≤ M ^ Module.finrank ℚ K := by
    have hcard_le : Fintype.card (InfinitePlace K) ≤ Module.finrank ℚ K := by
      have h1 := card_add_two_mul_card_eq_rank K
      have h2 : Fintype.card (InfinitePlace K) = nrRealPlaces K + nrComplexPlaces K :=
        card_eq_nrRealPlaces_add_nrComplexPlaces K
      omega
    calc ∏ w : InfinitePlace K, max (w β) 1 ^ w.mult
        ≤ ∏ _w : InfinitePlace K, M := by
          refine Finset.prod_le_prod₀ (fun w _ ↦ by positivity) fun w _ ↦ ?_
          rw [max_pow_of_nonneg (apply_nonneg w β) zero_le_one, one_pow]
          exact max_le (hinf w) hM
      _ = M ^ Fintype.card (InfinitePlace K) := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ M ^ Module.finrank ℚ K := pow_le_pow_right₀ hM hcard_le
  exact mul_le_mul_of_nonneg_right hinf_prod (by positivity)

/-- Two pairs `(𝔓₁, 𝔓₂)` and `(𝔔₁, 𝔔₂)` of height-one primes with `𝔓₁ ≠ 𝔓₂` and the same
positive `ℓ`-th power quotient `(𝔓₁ * 𝔓₂⁻¹) ^ ℓ = (𝔔₁ * 𝔔₂⁻¹) ^ ℓ` must be equal. -/
private lemma prime_pair_eq_of_div_pow_eq {K : Type*} [Field K] [NumberField K] {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {𝔓₁ 𝔓₂ 𝔔₁ 𝔔₂ : HeightOneSpectrum (𝓞 K)} (hPne : 𝔓₁ ≠ 𝔓₂)
    (heq :
      ((𝔓₁.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
        (𝔓₂.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹) ^ ℓ =
      ((𝔔₁.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
        (𝔔₂.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹) ^ ℓ) :
    𝔓₁ = 𝔔₁ ∧ 𝔓₂ = 𝔔₂ := by
  classical
  have hcnt : ∀ v : HeightOneSpectrum (𝓞 K),
      (ℓ : ℤ) * ((if 𝔓₁ = v then (1 : ℤ) else 0) - (if 𝔓₂ = v then 1 else 0)) =
      (ℓ : ℤ) * ((if 𝔔₁ = v then (1 : ℤ) else 0) - (if 𝔔₂ = v then 1 else 0)) := fun v ↦ by
    have h := congrArg (FractionalIdeal.count K v) heq
    rw [FractionalIdeal.count_pow, FractionalIdeal.count_pow,
      FractionalIdeal.count_mul K v (FractionalIdeal.coeIdeal_ne_zero.mpr 𝔓₁.ne_bot)
        (inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr 𝔓₂.ne_bot)),
      FractionalIdeal.count_mul K v (FractionalIdeal.coeIdeal_ne_zero.mpr 𝔔₁.ne_bot)
        (inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr 𝔔₂.ne_bot)),
      FractionalIdeal.count_inv, FractionalIdeal.count_inv,
      FractionalIdeal.count_maximal K v 𝔓₁, FractionalIdeal.count_maximal K v 𝔓₂,
      FractionalIdeal.count_maximal K v 𝔔₁, FractionalIdeal.count_maximal K v 𝔔₂] at h
    linarith
  have hℓz : (ℓ : ℤ) ≠ 0 := by omega
  have h1 := mul_left_cancel₀ hℓz (hcnt 𝔓₁)
  have h2 := mul_left_cancel₀ hℓz (hcnt 𝔓₂)
  simp only [↓reduceIte, hPne.symm, sub_zero] at h1
  simp only [↓reduceIte, hPne, zero_sub] at h2
  constructor
  · by_contra hne
    have hne' : 𝔔₁ ≠ 𝔓₁ := Ne.symm hne
    simp only [hne', ↓reduceIte] at h1
    split_ifs at h1 <;> omega
  · by_contra hne
    have hne' : 𝔔₂ ≠ 𝔓₂ := Ne.symm hne
    simp only [hne', ↓reduceIte] at h2
    split_ifs at h2 <;> omega

/-- Abstract Cauchy–Schwarz fiber bound splitting `{(a, b) ∈ s × s | f a = f b}` into diagonal
and off-diagonal pairs. -/
private lemma sq_card_le_card_target_mul_card_add_offDiag {α β : Type*} [DecidableEq α]
    [Fintype β] [DecidableEq β] (s : Finset α) (f : α → β) :
    (s.card : ℝ) ^ 2 ≤ (Fintype.card β : ℝ) *
      ((s.card : ℝ) + (((s ×ˢ s).filter (fun p ↦ f p.1 = f p.2 ∧ p.1 ≠ p.2)).card : ℝ)) := by
  let sameFiber : Finset (α × α) := (s ×ˢ s).filter (fun p ↦ f p.1 = f p.2)
  have hsum_card : (s.card : ℝ) = ∑ t : β, ((s.filter (fun a ↦ f a = t)).card : ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise
      (f := f) (s := s) (t := (Finset.univ : Finset β)) (fun _ _ ↦ Finset.mem_univ _))
  have hcs : (s.card : ℝ) ^ 2 ≤
      (Fintype.card β : ℝ) * ∑ t : β, ((s.filter (fun a ↦ f a = t)).card : ℝ) ^ 2 := by
    rw [hsum_card]
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset β)
      (fun _ ↦ (1 : ℝ)) (fun t ↦ ((s.filter (fun a ↦ f a = t)).card : ℝ))
    simpa using h
  have hsum_sq : ∑ t : β, (s.filter (fun a ↦ f a = t)).card ^ 2 = sameFiber.card := by
    have hfib : sameFiber.card = ∑ t : β, (sameFiber.filter (fun p ↦ f p.1 = t)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun p ↦ f p.1) (s := sameFiber)
        (t := (Finset.univ : Finset β)) (fun _ _ ↦ Finset.mem_univ _)
    rw [hfib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [sq, ← Finset.card_product]
    congr 1
    ext ⟨a₁, a₂⟩
    simp only [Finset.mem_product, Finset.mem_filter, sameFiber]
    exact ⟨fun ⟨⟨h1, ht1⟩, ⟨h2, ht2⟩⟩ ↦ ⟨⟨⟨h1, h2⟩, ht1.trans ht2.symm⟩, ht1⟩,
      fun ⟨⟨⟨h1, h2⟩, h12⟩, ht1⟩ ↦ ⟨⟨h1, ht1⟩, ⟨h2, h12.symm.trans ht1⟩⟩⟩
  have hsplit : sameFiber.card =
      (sameFiber.filter (fun p ↦ p.1 = p.2)).card +
        (sameFiber.filter (fun p ↦ p.1 ≠ p.2)).card := by
    simpa using (Finset.card_filter_add_card_filter_not (s := sameFiber)
      (p := fun p : α × α ↦ p.1 = p.2)).symm
  have hdiag : (sameFiber.filter (fun p ↦ p.1 = p.2)).card = s.card := by
    refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun a ha ↦ ⟨(a, a), ?_, rfl⟩)
    · simp only [sameFiber, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1.1
    · simp only [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext h (hp₁.2.symm.trans (h.trans hp₂.2))
    · simp [sameFiber, ha]
  have hoff_eq : sameFiber.filter (fun p ↦ p.1 ≠ p.2) =
      (s ×ˢ s).filter (fun p ↦ f p.1 = f p.2 ∧ p.1 ≠ p.2) := by
    ext p
    simp [sameFiber, and_assoc]
  have hsum_sq_R : ∑ t : β, ((s.filter (fun a ↦ f a = t)).card : ℝ) ^ 2 =
      (s.card : ℝ) + (((s ×ˢ s).filter (fun p ↦ f p.1 = f p.2 ∧ p.1 ≠ p.2)).card : ℝ) := by
    exact_mod_cast (hsum_sq.trans (by rw [hsplit, hdiag, hoff_eq]))
  rwa [hsum_sq_R] at hcs

/-- **Regulator-quotient lower bound** (analogous to equations `(3.2)` `\label{eClaim}` and
`(3.6)` `\label{eqn:final_sum}` of `TorsionV7.tex`): for every number field `k` and degrees
`d ≥ 1`, `ℓ ≥ 1`, with `D = d * [k : ℚ]` and `c_tFW = Real.exp (D ^ 2)`, there exists
`C_reg > 0` depending only on `D` such that every extension `K / k` of degree `d` and every
`Z > 0` with `0 < relDegOnePrimeCount k K Z` satisfy
`(relDegOnePrimeCount k K Z) ^ 2 ≤ (C_reg * |Cl_K / Cl_K[ℓ]| * R_K) *
  (relDegOnePrimeCount k K Z + |S_ℓ(K, c_tFW * Z^ℓ)|)`. -/
theorem exists_quotientCard_mul_regulator_ge_of_relDegOnePrimeCount_pos
    (k : Type*) [Field k] [NumberField k] {d ℓ : ℕ} (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) :
    ∃ C_reg > (0 : ℝ), ∀ (K : Type*) [Field K] [NumberField K] [Algebra k K],
      Module.finrank k K = d → ∀ {Z : ℝ}, 0 < Z → 0 < NumberField.relDegOnePrimeCount k K Z →
      (NumberField.relDegOnePrimeCount k K Z) ^ 2 ≤
        (C_reg * (Nat.card (ClassGroup (𝓞 K) ⧸ classGroupTorsion K ℓ) : ℝ) * Units.regulator K) *
          (NumberField.relDegOnePrimeCount k K Z +
            ((relDegOnePowerGenSet k K ℓ
              (Real.exp (((d * Module.finrank ℚ k : ℕ) : ℝ) ^ 2) * Z ^ ℓ)).ncard : ℝ)) := by
  classical
  set D : ℕ := d * Module.finrank ℚ k
  have hD : 1 ≤ D := Nat.mul_pos hd Module.finrank_pos
  obtain ⟨C_reg, hC_reg_pos, hpart⟩ := exists_unitLogCellPartition hD
  refine ⟨C_reg, hC_reg_pos, fun K _ _ _ hdeg {Z} hZ hπ_pos ↦ ?_⟩
  have hfinK : Module.finrank ℚ K = D := by
    rw [← Module.finrank_mul_finrank ℚ k K, hdeg, mul_comm]
  obtain ⟨ι, _, hι_ge, hι_le, g, y, idx, hcell⟩ := hpart K hfinK
  obtain ⟨b_rep, hb0, hbbij⟩ := exists_integral_classGroup_reps K
  -- Set `P_Z` of relative degree-one primes of norm `≤ Z`.
  let P_Z : Finset (HeightOneSpectrum (𝓞 K)) :=
    (TauCeti.primesLE K Z).filter (· ∈ NumberField.relDegOnePrimeSet k K)
  have hPZ_card : (P_Z.card : ℝ) = NumberField.relDegOnePrimeCount k K Z := by
    rw [NumberField.relDegOnePrimeCount_def, TauCeti.primeCount_eq_card]
  -- Choose for each `c : ClassGroup (𝓞 K)` its unique integral representative index `j c`.
  have hrep_surj : ∀ c : ClassGroup (𝓞 K),
      ∃ j : Fin (NumberField.classNumber K),
        ClassGroup.mk0 ⟨b_rep j, mem_nonZeroDivisors_of_ne_zero (hb0 j)⟩ = c :=
    hbbij.surjective
  choose jRep hjRep using hrep_surj
  -- For each prime `𝔓`, pick a generator `α_𝔓 ≠ 0` of `b_rep (jRep (mk0 𝔓^ℓ)⁻¹) * 𝔓^ℓ`.
  have hgen : ∀ 𝔓 : HeightOneSpectrum (𝓞 K),
      ∃ α : {x : K // x ≠ 0},
        FractionalIdeal.spanSingleton (𝓞 K)⁰ α.1 =
          (b_rep (jRep ((ClassGroup.mk0 ⟨𝔓.asIdeal,
              mem_nonZeroDivisors_of_ne_zero 𝔓.ne_bot⟩) ^ ℓ)⁻¹) : FractionalIdeal (𝓞 K)⁰ K) *
            (𝔓.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ ℓ := fun 𝔓 ↦ by
    let P_nz : (Ideal (𝓞 K))⁰ := ⟨𝔓.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔓.ne_bot⟩
    let j := jRep ((ClassGroup.mk0 P_nz) ^ ℓ)⁻¹
    let B_nz : (Ideal (𝓞 K))⁰ := ⟨b_rep j, mem_nonZeroDivisors_of_ne_zero (hb0 j)⟩
    have hprinc : (b_rep j * 𝔓.asIdeal ^ ℓ).IsPrincipal := by
      refine (ClassGroup.mk0_eq_one_iff (B_nz * P_nz ^ ℓ).2).mp ?_
      rw [map_mul, map_pow, hjRep, inv_mul_cancel]
    obtain ⟨x, hx⟩ := hprinc.principal
    have hx0 : x ≠ 0 := by
      rintro rfl
      have hbot : b_rep j * 𝔓.asIdeal ^ ℓ = ⊥ := by
        simpa using hx
      exact mul_ne_zero (hb0 j) (pow_ne_zero ℓ 𝔓.ne_bot) hbot
    have hxK : (x : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hx0
    have hx_span : Ideal.span {x} = b_rep j * 𝔓.asIdeal ^ ℓ := hx.symm
    refine ⟨⟨(x : K), hxK⟩, ?_⟩
    rw [← FractionalIdeal.coeIdeal_span_singleton, hx_span, FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.coeIdeal_pow]
  choose α hα using hgen
  -- Define the map `f : P_Z → (Cl_K ⧸ Cl_K[ℓ]) × ι`.
  let qMap : ClassGroup (𝓞 K) →* (ClassGroup (𝓞 K) ⧸ classGroupTorsion K ℓ) :=
    QuotientGroup.mk' (classGroupTorsion K ℓ)
  let f : HeightOneSpectrum (𝓞 K) → (ClassGroup (𝓞 K) ⧸ classGroupTorsion K ℓ) × ι :=
    fun 𝔓 ↦ (qMap (ClassGroup.mk0 ⟨𝔓.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔓.ne_bot⟩),
      idx (α 𝔓))
  -- Apply the abstract Cauchy–Schwarz fiber bound.
  let T : Type _ := (ClassGroup (𝓞 K) ⧸ classGroupTorsion K ℓ) × ι
  let offDiag : Finset (HeightOneSpectrum (𝓞 K) × HeightOneSpectrum (𝓞 K)) :=
    (P_Z ×ˢ P_Z).filter (fun p ↦ f p.1 = f p.2 ∧ p.1 ≠ p.2)
  have hcs : (P_Z.card : ℝ) ^ 2 ≤
      (Fintype.card T : ℝ) * ((P_Z.card : ℝ) + (offDiag.card : ℝ)) :=
    sq_card_le_card_target_mul_card_add_offDiag P_Z f
  -- Map off-diagonal pairs `(𝔓₁, 𝔓₂)` injectively into `S_ℓ(K, exp(D^2) * Z^ℓ)`.
  let c_tFW : ℝ := Real.exp ((D : ℝ) ^ 2)
  let γ : HeightOneSpectrum (𝓞 K) → K := fun 𝔓 ↦ ((g (α 𝔓) : 𝓞 K) : K) * (α 𝔓).1
  let ψ : HeightOneSpectrum (𝓞 K) × HeightOneSpectrum (𝓞 K) → K := fun p ↦ γ p.1 / γ p.2
  have hγ_span : ∀ 𝔓 : HeightOneSpectrum (𝓞 K),
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (γ 𝔓) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (α 𝔓).1 := fun 𝔓 ↦ by
    dsimp only [γ]
    rw [map_mul, ← FractionalIdeal.coeIdeal_span_singleton (g (α 𝔓) : 𝓞 K),
      Ideal.span_singleton_eq_top.mpr (g (α 𝔓)).isUnit, FractionalIdeal.coeIdeal_top, one_mul]
  have hψ_span : ∀ p ∈ offDiag,
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (ψ p) =
        ((p.1.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
          (p.2.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹) ^ ℓ := fun p hp ↦ by
    simp only [offDiag, Finset.mem_filter, Finset.mem_product] at hp
    have hf_eq : f p.1 = f p.2 := hp.2.1
    have hq_eq : qMap (ClassGroup.mk0 ⟨p.1.asIdeal, mem_nonZeroDivisors_of_ne_zero p.1.ne_bot⟩) =
        qMap (ClassGroup.mk0 ⟨p.2.asIdeal, mem_nonZeroDivisors_of_ne_zero p.2.ne_bot⟩) :=
      congrArg Prod.fst hf_eq
    have hdiv_mem :
        ClassGroup.mk0 ⟨p.1.asIdeal, mem_nonZeroDivisors_of_ne_zero p.1.ne_bot⟩ *
          (ClassGroup.mk0 ⟨p.2.asIdeal, mem_nonZeroDivisors_of_ne_zero p.2.ne_bot⟩)⁻¹ ∈
        classGroupTorsion K ℓ := by
      have hker :
          ClassGroup.mk0 ⟨p.1.asIdeal, mem_nonZeroDivisors_of_ne_zero p.1.ne_bot⟩ *
            (ClassGroup.mk0 ⟨p.2.asIdeal, mem_nonZeroDivisors_of_ne_zero p.2.ne_bot⟩)⁻¹ ∈
          qMap.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hq_eq, mul_inv_cancel]
      simpa [qMap, QuotientGroup.ker_mk'] using hker
    have hpow_eq :
        (ClassGroup.mk0 ⟨p.1.asIdeal, mem_nonZeroDivisors_of_ne_zero p.1.ne_bot⟩) ^ ℓ =
        (ClassGroup.mk0 ⟨p.2.asIdeal, mem_nonZeroDivisors_of_ne_zero p.2.ne_bot⟩) ^ ℓ := by
      have h1 := mem_classGroupTorsion_iff.mp hdiv_mem
      rw [mul_pow, inv_pow, mul_inv_eq_one] at h1
      exact h1
    set j : Fin (NumberField.classNumber K) :=
      jRep ((ClassGroup.mk0 ⟨p.1.asIdeal, mem_nonZeroDivisors_of_ne_zero p.1.ne_bot⟩) ^ ℓ)⁻¹
    have hj_eq : jRep ((ClassGroup.mk0 ⟨p.2.asIdeal,
        mem_nonZeroDivisors_of_ne_zero p.2.ne_bot⟩) ^ ℓ)⁻¹ = j := by
      dsimp only [j]; rw [hpow_eq]
    have hB0 : (b_rep j : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.mpr (hb0 j)
    dsimp only [ψ]
    rw [div_eq_mul_inv, map_mul, ← FractionalIdeal.spanSingleton_inv, hγ_span, hγ_span,
      hα p.1, hα p.2, hj_eq, mul_inv, mul_pow, inv_pow]
    change (b_rep j : FractionalIdeal (𝓞 K)⁰ K) * (p.1.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ ℓ *
        ((b_rep j : FractionalIdeal (𝓞 K)⁰ K)⁻¹ *
          ((p.2.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ ℓ)⁻¹) =
      (p.1.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ ℓ *
        ((p.2.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ ℓ)⁻¹
    calc (b_rep j : FractionalIdeal (𝓞 K)⁰ K) * (p.1.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ ℓ *
            ((b_rep j : FractionalIdeal (𝓞 K)⁰ K)⁻¹ *
              ((p.2.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ ℓ)⁻¹)
        = ((b_rep j : FractionalIdeal (𝓞 K)⁰ K) * (b_rep j : FractionalIdeal (𝓞 K)⁰ K)⁻¹) *
            ((p.1.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ ℓ *
              ((p.2.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ ℓ)⁻¹) := by ring
      _ = (p.1.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ ℓ *
            ((p.2.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ ℓ)⁻¹ := by
            rw [mul_inv_cancel₀ hB0, one_mul]
  have hψ_mem : ∀ p ∈ offDiag, ψ p ∈ relDegOnePowerGenSet k K ℓ (c_tFW * Z ^ ℓ) := fun p hp ↦ by
    have hsp := hψ_span p hp
    simp only [offDiag, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hp1, hp2⟩, hf_eq, hne⟩ := hp
    have hp1_mem : p.1 ∈ NumberField.relDegOnePrimeSet k K := (Finset.mem_filter.mp hp1).2
    have hp2_mem : p.2 ∈ NumberField.relDegOnePrimeSet k K := (Finset.mem_filter.mp hp2).2
    have hp1_norm : (Ideal.absNorm p.1.asIdeal : ℝ) ≤ Z :=
      (TauCeti.mem_normLE (fun v : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm v.asIdeal)).mp
        (Finset.mem_filter.mp hp1).1
    have hp2_norm : (Ideal.absNorm p.2.asIdeal : ℝ) ≤ Z :=
      (TauCeti.mem_normLE (fun v : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm v.asIdeal)).mp
        (Finset.mem_filter.mp hp2).1
    have hidx_eq : idx (α p.1) = idx (α p.2) := congrArg Prod.snd hf_eq
    have hM1 : (1 : ℝ) ≤ Real.exp (D : ℝ) := Real.one_le_exp (Nat.cast_nonneg D)
    have hexp_pow : (Real.exp (D : ℝ)) ^ Module.finrank ℚ K = c_tFW := by
      rw [hfinK, ← Real.exp_nat_mul]
      congr 1; ring
    have hH_le : Height.mulHeight₁ (ψ p) ≤ c_tFW * Z ^ ℓ := by
      rcases le_total (y (α p.1)) (y (α p.2)) with hy12 | hy21
      · have hbound := mulHeight₁_le_of_spanSingleton_eq_prime_div_pow hne hsp hM1
          (fun w ↦ hcell (α p.1) (α p.2) hidx_eq hy12 w)
        rw [hexp_pow] at hbound
        exact hbound.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hp2_norm ℓ) (Real.exp_pos _).le)
      · have hinv_span :
            FractionalIdeal.spanSingleton (𝓞 K)⁰ (ψ p)⁻¹ =
              ((p.2.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
                (p.1.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹) ^ ℓ := by
          rw [← FractionalIdeal.spanSingleton_inv, hsp, ← inv_pow, mul_inv, inv_inv, mul_comm]
        have hinv_eq : (ψ p)⁻¹ = γ p.2 / γ p.1 := inv_div (γ p.1) (γ p.2)
        have hbound := mulHeight₁_le_of_spanSingleton_eq_prime_div_pow hne.symm hinv_span hM1
          (fun w ↦ by rw [hinv_eq]; exact hcell (α p.2) (α p.1) hidx_eq.symm hy21 w)
        rw [Height.mulHeight₁_inv, hexp_pow] at hbound
        exact hbound.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hp1_norm ℓ) (Real.exp_pos _).le)
    exact mem_relDegOnePowerGenSet_iff.mpr ⟨hH_le, p.1, hp1_mem, p.2, hp2_mem, hne, hsp⟩
  have hψ_inj : Set.InjOn ψ (offDiag : Set _) := fun p₁ hp₁ p₂ hp₂ hEq ↦ by
    have hsp1 := hψ_span p₁ hp₁
    have hsp2 := hψ_span p₂ hp₂
    rw [hEq] at hsp1
    have hp1_ne : p₁.1 ≠ p₁.2 := (Finset.mem_filter.mp hp₁).2.2
    obtain ⟨h1, h2⟩ := prime_pair_eq_of_div_pow_eq hℓ hp1_ne (hsp1.symm.trans hsp2)
    exact Prod.ext h1 h2
  have hoff_le : offDiag.card ≤ (relDegOnePowerGenSet k K ℓ (c_tFW * Z ^ ℓ)).ncard := by
    have hfinS := finite_relDegOnePowerGenSet k K ℓ (c_tFW * Z ^ ℓ)
    have hsub : (offDiag.image ψ : Set K) ⊆ relDegOnePowerGenSet k K ℓ (c_tFW * Z ^ ℓ) := by
      rintro _ hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact hψ_mem p hp
    have himg_card : (offDiag.image ψ).card = offDiag.card :=
      Finset.card_image_of_injOn hψ_inj
    calc offDiag.card
        = (offDiag.image ψ).card := himg_card.symm
      _ = (offDiag.image ψ : Set K).ncard := (Set.ncard_coe_finset (offDiag.image ψ)).symm
      _ ≤ (relDegOnePowerGenSet k K ℓ (c_tFW * Z ^ ℓ)).ncard := Set.ncard_le_ncard hsub hfinS
  have hT_le : (Fintype.card T : ℝ) ≤
      C_reg * (Nat.card (ClassGroup (𝓞 K) ⧸ classGroupTorsion K ℓ) : ℝ) * Units.regulator K := by
    have hcardT : (Fintype.card T : ℝ) =
        (Nat.card (ClassGroup (𝓞 K) ⧸ classGroupTorsion K ℓ) : ℝ) * (Fintype.card ι : ℝ) := by
      dsimp only [T]
      rw [Fintype.card_prod, Nat.cast_mul, Nat.card_eq_fintype_card]
    rw [hcardT]
    calc (Nat.card (ClassGroup (𝓞 K) ⧸ classGroupTorsion K ℓ) : ℝ) * (Fintype.card ι : ℝ)
        ≤ (Nat.card (ClassGroup (𝓞 K) ⧸ classGroupTorsion K ℓ) : ℝ) *
            (C_reg * Units.regulator K) :=
          mul_le_mul_of_nonneg_left hι_le (Nat.cast_nonneg _)
      _ = C_reg * (Nat.card (ClassGroup (𝓞 K) ⧸ classGroupTorsion K ℓ) : ℝ) *
            Units.regulator K := by ring
  have hsum_le : (P_Z.card : ℝ) + (offDiag.card : ℝ) ≤
      NumberField.relDegOnePrimeCount k K Z +
        ((relDegOnePowerGenSet k K ℓ (c_tFW * Z ^ ℓ)).ncard : ℝ) := by
    rw [hPZ_card]
    gcongr
  have hCAR_nn : 0 ≤ C_reg * (Nat.card (ClassGroup (𝓞 K) ⧸ classGroupTorsion K ℓ) : ℝ) *
      Units.regulator K :=
    mul_nonneg (mul_nonneg hC_reg_pos.le (Nat.cast_nonneg _)) (Units.regulator_pos K).le
  calc (NumberField.relDegOnePrimeCount k K Z) ^ 2
      = (P_Z.card : ℝ) ^ 2 := by rw [hPZ_card]
    _ ≤ (Fintype.card T : ℝ) * ((P_Z.card : ℝ) + (offDiag.card : ℝ)) := hcs
    _ ≤ (C_reg * (Nat.card (ClassGroup (𝓞 K) ⧸ classGroupTorsion K ℓ) : ℝ) * Units.regulator K) *
          (NumberField.relDegOnePrimeCount k K Z +
            ((relDegOnePowerGenSet k K ℓ (c_tFW * Z ^ ℓ)).ncard : ℝ)) :=
        mul_le_mul hT_le hsum_le (by positivity) hCAR_nn

end FiberBound

/-! ### 3. Theorem 3.3 (`\label{tFW}`): Pointwise Bound on $|\mathrm{Cl}_K[\ell]|$ -/

section Theorem33

/-- **Pointwise $\ell$-torsion bound** (Theorem 3.3, `\label{tFW}`, general extension form):
for every base number field `k`, extension degree `d ≥ 1`, and torsion exponent `ℓ ≥ 1`, there
exists an explicit constant `c_tFW > 0` (namely `Real.exp ((d * [k : ℚ]) ^ 2)`) such that for
every `ε > 0`, there exists `C > 0` depending only on `k`, `d`, `ε` such that every degree-`d`
number-field extension `K / k` and every `Z > 0` with `0 < relDegOnePrimeCount k K Z` satisfy
$$|\mathrm{Cl}_K[\ell]| \le C \left(\frac{|d_K|^{1/2 + \varepsilon}}{\pi_{K/k}^{(1)}(Z)} +
  \frac{|d_K|^{1/2 + \varepsilon}\, |S_\ell(K, c_{\mathrm{tFW}} Z^\ell)|}
    {(\pi_{K/k}^{(1)}(Z))^2}\right).$$ -/
theorem exists_classGroupTorsionCard_le_of_relDegOnePrimeCount_pos
    (k : Type*) [Field k] [NumberField k] {d ℓ : ℕ} (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) :
    ∃ c_tFW > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ∃ C > (0 : ℝ),
      ∀ (K : Type*) [Field K] [NumberField K] [Algebra k K],
        Module.finrank k K = d → ∀ {Z : ℝ}, 0 < Z → 0 < NumberField.relDegOnePrimeCount k K Z →
        (classGroupTorsionCard K ℓ : ℝ) ≤
          C * (|(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / 2 + ε) /
                NumberField.relDegOnePrimeCount k K Z +
              |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / 2 + ε) *
                ((relDegOnePowerGenSet k K ℓ (c_tFW * Z ^ ℓ)).ncard : ℝ) /
                (NumberField.relDegOnePrimeCount k K Z) ^ 2) := by
  set D : ℕ := d * Module.finrank ℚ k
  set c_tFW : ℝ := Real.exp ((D : ℝ) ^ 2)
  obtain ⟨C_reg, hC_reg_pos, hfib⟩ :=
    exists_quotientCard_mul_regulator_ge_of_relDegOnePrimeCount_pos k hd hℓ
  refine ⟨c_tFW, Real.exp_pos _, fun {ε} hε ↦ ?_⟩
  obtain ⟨C_cl, hC_cl_pos, hcl⟩ := exists_classNumber_mul_regulator_le_discr_rpow D hε
  refine ⟨C_cl * C_reg, mul_pos hC_cl_pos hC_reg_pos, fun K _ _ _ hdeg {Z} hZ hπ_pos ↦ ?_⟩
  have hfinK : Module.finrank ℚ K = D := by
    rw [← Module.finrank_mul_finrank ℚ k K, hdeg, mul_comm]
  obtain ⟨hlag, hcl_le⟩ := hcl K ℓ hfinK
  have hfib_K := hfib K hdeg hZ hπ_pos
  set π : ℝ := NumberField.relDegOnePrimeCount k K Z
  set S_card : ℝ := ((relDegOnePowerGenSet k K ℓ (c_tFW * Z ^ ℓ)).ncard : ℝ)
  set A_card : ℝ := (Nat.card (ClassGroup (𝓞 K) ⧸ classGroupTorsion K ℓ) : ℝ)
  set R_K : ℝ := Units.regulator K
  have hAR_pos : 0 < A_card * R_K := by
    have hA_pos : 0 < Nat.card (ClassGroup (𝓞 K) ⧸ classGroupTorsion K ℓ) := Nat.card_pos
    exact mul_pos (Nat.cast_pos.mpr hA_pos) (Units.regulator_pos K)
  have hmul : (classGroupTorsionCard K ℓ : ℝ) * (C_reg * A_card * R_K) * π ^ 2 ≤
      (C_cl * C_reg * |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / 2 + ε)) *
        ((C_reg * A_card * R_K) * (π + S_card)) := by
    calc (classGroupTorsionCard K ℓ : ℝ) * (C_reg * A_card * R_K) * π ^ 2
        = C_reg * ((classGroupTorsionCard K ℓ : ℝ) * A_card * R_K) * π ^ 2 := by ring
      _ ≤ C_reg * (C_cl * |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / 2 + ε)) * π ^ 2 := by
          rw [hlag]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcl_le hC_reg_pos.le) (sq_nonneg π)
      _ = (C_cl * C_reg * |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / 2 + ε)) * π ^ 2 := by ring
      _ ≤ (C_cl * C_reg * |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / 2 + ε)) *
            ((C_reg * A_card * R_K) * (π + S_card)) := by
          refine mul_le_mul_of_nonneg_left hfib_K ?_
          have hD_nn : 0 ≤ |(NumberField.discr K : ℝ)| := abs_nonneg _
          exact mul_nonneg (mul_nonneg hC_cl_pos.le hC_reg_pos.le) (Real.rpow_nonneg hD_nn _)
  have hCAR_pos : 0 < C_reg * A_card * R_K := by
    have : C_reg * A_card * R_K = C_reg * (A_card * R_K) := by ring
    rw [this]; exact mul_pos hC_reg_pos hAR_pos
  have hcancel : (classGroupTorsionCard K ℓ : ℝ) * π ^ 2 ≤
      C_cl * C_reg * |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / 2 + ε) * (π + S_card) := by
    refine le_of_mul_le_mul_left ?_ hCAR_pos
    calc (C_reg * A_card * R_K) * ((classGroupTorsionCard K ℓ : ℝ) * π ^ 2)
        = (classGroupTorsionCard K ℓ : ℝ) * (C_reg * A_card * R_K) * π ^ 2 := by ring
      _ ≤ (C_cl * C_reg * |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / 2 + ε)) *
            ((C_reg * A_card * R_K) * (π + S_card)) := hmul
      _ = (C_reg * A_card * R_K) *
            (C_cl * C_reg * |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / 2 + ε) * (π + S_card)) := by
          ring
  have hdiv := (le_div_iff₀ (sq_pos_of_pos hπ_pos)).mpr hcancel
  refine hdiv.trans_eq ?_
  field_simp [hπ_pos.ne']

/-- **Theorem 3.3 (`\label{tFW}`)** of Koymans–Thorner for a subfamily
`S ⊆ NumberField.extFamily k Ω d`: for every base number field `k`, ambient field `Ω / k`,
`d ≥ 2`, `ℓ ≥ 2`, and `S ⊆ NumberField.extFamily k Ω d`, there exists `c_tFW > 0` such that for
every `ε > 0`, there exists `C > 0` such that for every `K ∈ S` and every `Z > 0` with
`0 < relDegOnePrimeCount k K.1 Z`,
$$|\mathrm{Cl}_K[\ell]| \le C \left(\frac{|d_K|^{1/2 + \varepsilon}}{\pi_{K/k}^{(1)}(Z)} +
  \frac{|d_K|^{1/2 + \varepsilon}\, |S_\ell(K, c_{\mathrm{tFW}} Z^\ell)|}
    {(\pi_{K/k}^{(1)}(Z))^2}\right).$$ -/
theorem exists_classGroupTorsionCard_le_of_mem_extFamily
    (k Ω : Type*) [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    {d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : 2 ≤ ℓ)
    {S : Set {F : IntermediateField k Ω // FiniteDimensional k F}}
    (hS : S ⊆ NumberField.extFamily k Ω d) :
    ∃ c_tFW > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ∃ C > (0 : ℝ),
      ∀ K ∈ S, ∀ {Z : ℝ}, 0 < Z → 0 < NumberField.relDegOnePrimeCount k K.1 Z →
        (classGroupTorsionCard K.1 ℓ : ℝ) ≤
          C * (|(NumberField.discr K.1 : ℝ)| ^ ((1 : ℝ) / 2 + ε) /
                NumberField.relDegOnePrimeCount k K.1 Z +
              |(NumberField.discr K.1 : ℝ)| ^ ((1 : ℝ) / 2 + ε) *
                ((relDegOnePowerGenSet k K.1 ℓ (c_tFW * Z ^ ℓ)).ncard : ℝ) /
                (NumberField.relDegOnePrimeCount k K.1 Z) ^ 2) := by
  obtain ⟨c_tFW, hc_pos, hbound⟩ := exists_classGroupTorsionCard_le_of_relDegOnePrimeCount_pos k
    (by omega : 1 ≤ d) (by omega : 1 ≤ ℓ)
  refine ⟨c_tFW, hc_pos, fun {ε} hε ↦ ?_⟩
  obtain ⟨C, hC_pos, hC⟩ := hbound hε
  refine ⟨C, hC_pos, fun K hK {Z} hZ hπ_pos ↦ ?_⟩
  exact hC K.1 (NumberField.mem_extFamily_iff.mp (hS hK)) hZ hπ_pos

end Theorem33

/-! ### 4. Concrete `[Nontrivial]` Non-Vacuity Witness -/

section Witness

/-- Concrete `[Nontrivial]` non-vacuity witness for
`exists_classGroupTorsionCard_le_of_relDegOnePrimeCount_pos` on `K = k = ℚ`, `d = 1`, `ℓ = 2`,
`Z = 3`: `0 < relDegOnePrimeCount ℚ ℚ 3` (witnessed by the prime `(2)` of absolute norm `2 ≤ 3`)
and the pointwise bound holds with `classGroupTorsionCard ℚ 2 = 1`. -/
theorem rat_torsionPointwiseBound_witness :
    Nontrivial ℚ ∧
      0 < NumberField.relDegOnePrimeCount ℚ ℚ 3 ∧
      ∃ c_tFW > (0 : ℝ), ∃ C > (0 : ℝ),
        (classGroupTorsionCard ℚ 2 : ℝ) ≤
          C * (|(NumberField.discr ℚ : ℝ)| ^ ((1 : ℝ) / 2 + 1) /
                NumberField.relDegOnePrimeCount ℚ ℚ 3 +
              |(NumberField.discr ℚ : ℝ)| ^ ((1 : ℝ) / 2 + 1) *
                ((relDegOnePowerGenSet ℚ ℚ 2 (c_tFW * (3 : ℝ) ^ 2)).ncard : ℝ) /
                (NumberField.relDegOnePrimeCount ℚ ℚ 3) ^ 2) := by
  classical
  have hπ_pos : 0 < NumberField.relDegOnePrimeCount ℚ ℚ 3 := by
    rw [NumberField.relDegOnePrimeCount_def, TauCeti.primeCount_eq_card]
    have hne :
        ((TauCeti.primesLE ℚ 3).filter (· ∈ NumberField.relDegOnePrimeSet ℚ ℚ)).Nonempty := by
      let eZ : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
      have h2Z : (Ideal.span {(2 : ℤ)}).IsPrime :=
        (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
      have h2p : (Ideal.span {(2 : 𝓞 ℚ)}).IsPrime := by
        have hmap :
            Ideal.span {(2 : 𝓞 ℚ)} = Ideal.map eZ.symm.toRingHom (Ideal.span {(2 : ℤ)}) := by
          simp [Ideal.map_span]
        rw [hmap]
        exact Ideal.map_isPrime_of_equiv eZ.symm
      have h20 : Ideal.span {(2 : 𝓞 ℚ)} ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot]; norm_num
      let 𝔓 : HeightOneSpectrum (𝓞 ℚ) := ⟨Ideal.span {(2 : 𝓞 ℚ)}, h2p, h20⟩
      refine ⟨𝔓, Finset.mem_filter.mpr ⟨(TauCeti.mem_normLE _).mpr ?_,
        by simp [NumberField.relDegOnePrimeSet_self]⟩⟩
      have hnorm : Ideal.absNorm 𝔓.asIdeal = 2 := by
        dsimp only [𝔓]
        rw [Ideal.absNorm_span_singleton]
        have h2int : (2 : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) 2 := by simp
        rw [h2int, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, Module.finrank_self]
        norm_num
      rw [hnorm]; norm_num
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  obtain ⟨c_tFW, hc_pos, hbound⟩ :=
    exists_classGroupTorsionCard_le_of_relDegOnePrimeCount_pos ℚ (d := 1) (ℓ := 2) le_rfl (by omega)
  obtain ⟨C, hC_pos, hC⟩ := hbound (ε := 1) one_pos
  exact ⟨inferInstance, hπ_pos, c_tFW, hc_pos, C, hC_pos,
    hC ℚ (Module.finrank_self ℚ) (by norm_num : (0 : ℝ) < 3) hπ_pos⟩

/-- Intended-domain quadratic ($d = 2, \ell = 2$) joint witness on
$K = \mathbb{Q}(i) \subseteq \mathbb{C}$: exhibits $K \in \mathscr{F}_{\mathbb{Q}}^2(\mathbb{C})$
with $\pi_{K/\mathbb{Q}}^{(1)}(5) > 0$, $(S_2(K, 25)).\mathrm{Nonempty}$ (witnessed by
$\beta = ((2 + i)/(2 - i))^2$), and instantiates Theorem 3.3
(`exists_classGroupTorsionCard_le_of_mem_extFamily`) at $Z = 5$, $\varepsilon = 1$. -/
theorem gaussianRationals_torsionPointwiseBound_witness :
    Nontrivial ℚ ∧
      Nontrivial ℂ ∧
      ∃ K : {F : IntermediateField ℚ ℂ // FiniteDimensional ℚ F},
        K ∈ NumberField.extFamily ℚ ℂ 2 ∧
        0 < NumberField.relDegOnePrimeCount ℚ K.1 5 ∧
        (relDegOnePowerGenSet ℚ K.1 2 25).Nonempty ∧
        ∃ c_tFW > (0 : ℝ), ∃ C > (0 : ℝ),
          (classGroupTorsionCard K.1 2 : ℝ) ≤
            C * (|(NumberField.discr K.1 : ℝ)| ^ ((1 : ℝ) / 2 + 1) /
                  NumberField.relDegOnePrimeCount ℚ K.1 5 +
                |(NumberField.discr K.1 : ℝ)| ^ ((1 : ℝ) / 2 + 1) *
                  ((relDegOnePowerGenSet ℚ K.1 2 (c_tFW * (5 : ℝ) ^ 2)).ncard : ℝ) /
                  (NumberField.relDegOnePrimeCount ℚ K.1 5) ^ 2) := by
  classical
  have hI_int : IsIntegral ℚ Complex.I :=
    ⟨Polynomial.X ^ 2 + 1, (Polynomial.monic_X_pow_add_C 1 two_ne_zero), by simp⟩
  let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)
  have _ : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hI_int
  let K : {E : IntermediateField ℚ ℂ // FiniteDimensional ℚ E} := ⟨F, inferInstance⟩
  have _ : NumberField K.1 := NumberField.instNumberFieldSubtypeVal K
  let z0 : K.1 := ⟨Complex.I, IntermediateField.mem_adjoin_simple_self ℚ Complex.I⟩
  have hz0_sq : z0 ^ 2 = ((-1 : ℤ) : K.1) := by
    apply Subtype.ext; push_cast; simp [z0]
  have hz0_not_rat : z0 ∉ Set.range (algebraMap ℚ K.1) := by
    rintro ⟨q, hq⟩
    have him := congrArg (fun x : ℂ ↦ x.im) (congrArg Subtype.val hq)
    change (q : ℂ).im = Complex.I.im at him
    simp at him
  have hdegK : Module.finrank ℚ K.1 = 2 := by
    change Module.finrank ℚ F = 2
    rw [IntermediateField.adjoin.finrank hI_int]
    have hmon : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).Monic :=
      Polynomial.monic_X_pow_add_C 1 two_ne_zero
    have hdvd : minpoly ℚ Complex.I ∣ Polynomial.X ^ 2 + 1 := minpoly.dvd ℚ Complex.I (by simp)
    have hle : (minpoly ℚ Complex.I).natDegree ≤ 2 :=
      (Polynomial.natDegree_le_of_dvd hdvd hmon.ne_zero).trans_eq Polynomial.natDegree_X_pow_add_C
    have hpos : 0 < (minpoly ℚ Complex.I).natDegree := minpoly.natDegree_pos hI_int
    have hne1 : (minpoly ℚ Complex.I).natDegree ≠ 1 := fun h1 ↦ by
      obtain ⟨q, hq⟩ := minpoly.natDegree_eq_one_iff.mp h1
      have him := congrArg Complex.im hq
      simp at him
    omega
  have _ : Algebra.IsQuadraticExtension ℚ K.1 := ⟨hdegK⟩
  obtain ⟨θ, hmin_sub, hgen⟩ := NumberField.exists_gen_of_sq_eq_intCast hz0_sq hz0_not_rat
  have hmin : minpoly ℤ θ = Polynomial.X ^ 2 + 1 := by
    rw [hmin_sub, map_neg, map_one, sub_neg_eq_add]
  have hK_ext : K ∈ NumberField.extFamily ℚ ℂ 2 := NumberField.mem_extFamily_iff.mpr hdegK
  have hn1 : Ideal.absNorm (Ideal.span {2 + θ}) = 5 :=
    TauCeti.NumberField.GaussianRationals.absNorm_span_two_add hmin hgen
  have hn2 : Ideal.absNorm (Ideal.span {2 - θ}) = 5 :=
    TauCeti.NumberField.GaussianRationals.absNorm_span_two_sub hmin hgen
  have hirr5 : Irreducible (5 : ℕ) := (Nat.irreducible_iff_nat_prime 5).mpr Nat.prime_five
  have hp1 : (Ideal.span {2 + θ}).IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (hn1 ▸ hirr5)
  have hp2 : (Ideal.span {2 - θ}).IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (hn2 ▸ hirr5)
  have hb1 : Ideal.span {2 + θ} ≠ ⊥ := fun h ↦ by simp [h] at hn1
  have hb2 : Ideal.span {2 - θ} ≠ ⊥ := fun h ↦ by simp [h] at hn2
  let 𝔓₁ : HeightOneSpectrum (𝓞 K.1) := ⟨Ideal.span {2 + θ}, hp1, hb1⟩
  let 𝔓₂ : HeightOneSpectrum (𝓞 K.1) := ⟨Ideal.span {2 - θ}, hp2, hb2⟩
  have hP_ne : 𝔓₁ ≠ 𝔓₂ := fun h ↦
    TauCeti.NumberField.GaussianRationals.span_two_add_ne_span_two_sub hmin
      (congrArg HeightOneSpectrum.asIdeal h)
  have h5_prod : (2 + θ) * (2 - θ) = (5 : 𝓞 K.1) :=
    TauCeti.NumberField.GaussianRationals.two_add_mul_two_sub_eq_five hmin
  have _ : (Ideal.span {(5 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide : (5 : ℤ) ≠ 0)).mpr
      (Nat.prime_iff_prime_int.mp Nat.prime_five)
  have h5_max : (Ideal.span {(5 : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp Nat.prime_five).irreducible
  have hover5 : ∀ I : Ideal (𝓞 K.1), I.IsPrime → (5 : 𝓞 K.1) ∈ I →
      I ∈ Ideal.primesOver (Ideal.span {(5 : ℤ)}) (𝓞 K.1) := fun I hIp h5I ↦ by
    have _ : I.IsPrime := hIp
    refine ⟨hIp, ⟨?_⟩⟩
    have hle : Ideal.span {(5 : ℤ)} ≤ I.under ℤ :=
      (Ideal.span_singleton_le_iff_mem _).mpr (by simpa [Ideal.mem_comap] using h5I)
    exact h5_max.eq_of_le (Ideal.IsPrime.ne_top (Ideal.IsPrime.under ℤ I)) hle
  have hmem_over1 : 𝔓₁.asIdeal ∈ Ideal.primesOver (Ideal.span {(5 : ℤ)}) (𝓞 K.1) :=
    hover5 _ hp1 (h5_prod ▸ Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  have hmem_over2 : 𝔓₂.asIdeal ∈ Ideal.primesOver (Ideal.span {(5 : ℤ)}) (𝓞 K.1) :=
    hover5 _ hp2 (h5_prod ▸ Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  have hdegZ : Module.finrank ℤ (𝓞 K.1) = 2 := by
    rw [← IsFractionRing.finrank_eq ℤ ℚ (𝓞 K.1) K.1]; exact hdegK
  have hcard_over : (Ideal.primesOver (Ideal.span {(5 : ℤ)}) (𝓞 K.1)).ncard = 2 := by
    have hfin_over : (Ideal.primesOver (Ideal.span {(5 : ℤ)}) (𝓞 K.1)).Finite :=
      Algebra.QuasiFinite.finite_primesOver (Ideal.span {(5 : ℤ)})
    have hsub : ({𝔓₁.asIdeal, 𝔓₂.asIdeal} : Set (Ideal (𝓞 K.1))) ⊆
        Ideal.primesOver (Ideal.span {(5 : ℤ)}) (𝓞 K.1) := by
      intro I hI
      rcases Set.mem_insert_iff.mp hI with rfl | hI2
      · exact hmem_over1
      · rw [Set.mem_singleton_iff.mp hI2]; exact hmem_over2
    have h2_le : 2 ≤ (Ideal.primesOver (Ideal.span {(5 : ℤ)}) (𝓞 K.1)).ncard := by
      have hpair : ({𝔓₁.asIdeal, 𝔓₂.asIdeal} : Set (Ideal (𝓞 K.1))).ncard = 2 :=
        Set.ncard_pair fun h ↦ hP_ne (HeightOneSpectrum.ext h)
      exact hpair ▸ Set.ncard_le_ncard hsub hfin_over
    have hle_2 : (Ideal.primesOver (Ideal.span {(5 : ℤ)}) (𝓞 K.1)).ncard ≤ 2 :=
      (TauCeti.RamificationInertia.ncard_primesOver_le_finrank
        (Ideal.span {(5 : ℤ)})).trans hdegZ.le
    omega
  have hforall_ef :=
    (Ideal.ncard_primesOver_eq_finrank_iff_forall_ramificationIdx_eq_one_and_inertiaDeg_eq_one
      (P := Ideal.span {(5 : ℤ)}) (S := 𝓞 K.1)).mp (hcard_over.trans hdegZ.symm)
  have hrel : ∀ 𝔓 : HeightOneSpectrum (𝓞 K.1),
      𝔓.asIdeal ∈ Ideal.primesOver (Ideal.span {(5 : ℤ)}) (𝓞 K.1) →
      𝔓 ∈ NumberField.relDegOnePrimeSet ℚ K.1 := fun 𝔓 h𝔓m ↦ by
    obtain ⟨heZ, hfZ⟩ := hforall_ef 𝔓.asIdeal ⟨h𝔓m.1, h𝔓m.2⟩
    have _ : 𝔓.asIdeal.LiesOver (𝔓.under (𝓞 ℚ)).asIdeal := ⟨HeightOneSpectrum.under_asIdeal _ 𝔓⟩
    have hte := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 ℚ)
      (𝔓.under (𝓞 ℚ)).asIdeal 𝔓.asIdeal
    have htf := Ideal.inertiaDeg_tower (R := ℤ) (S := 𝓞 ℚ)
      (𝔓.under (𝓞 ℚ)).asIdeal 𝔓.asIdeal
    rw [heZ] at hte; rw [hfZ] at htf
    exact NumberField.mem_relDegOnePrimeSet_iff.mpr
      ⟨(mul_eq_one.mp hte.symm).2, (mul_eq_one.mp htf.symm).2⟩
  have hP1_rel : 𝔓₁ ∈ NumberField.relDegOnePrimeSet ℚ K.1 := hrel 𝔓₁ hmem_over1
  have hP2_rel : 𝔓₂ ∈ NumberField.relDegOnePrimeSet ℚ K.1 := hrel 𝔓₂ hmem_over2
  have hπ_pos : 0 < NumberField.relDegOnePrimeCount ℚ K.1 5 := by
    rw [NumberField.relDegOnePrimeCount_def, TauCeti.primeCount_eq_card]
    refine Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨𝔓₁, Finset.mem_filter.mpr ⟨?_, hP1_rel⟩⟩)
    rw [TauCeti.mem_normLE, show Ideal.absNorm 𝔓₁.asIdeal = 5 from hn1]
    norm_num
  let a1 : K.1 := ((2 + θ : 𝓞 K.1) : K.1)
  let a2 : K.1 := ((2 - θ : 𝓞 K.1) : K.1)
  have ha2_ne : a2 ≠ 0 := fun h0 ↦ hb2 <| by
    rw [Ideal.span_singleton_eq_bot]
    exact FaithfulSMul.algebraMap_injective (𝓞 K.1) K.1 (by simpa [a2] using h0)
  let β : K.1 := (a1 / a2) ^ 2
  have hβ_span : FractionalIdeal.spanSingleton (𝓞 K.1)⁰ β =
      ((𝔓₁.asIdeal : FractionalIdeal (𝓞 K.1)⁰ K.1) *
        (𝔓₂.asIdeal : FractionalIdeal (𝓞 K.1)⁰ K.1)⁻¹) ^ 2 := by
    have hs1 : (𝔓₁.asIdeal : FractionalIdeal (𝓞 K.1)⁰ K.1) =
        FractionalIdeal.spanSingleton (𝓞 K.1)⁰ a1 := by
      dsimp [𝔓₁, a1]
      rw [FractionalIdeal.coeIdeal_span_singleton]
    have hs2 : (𝔓₂.asIdeal : FractionalIdeal (𝓞 K.1)⁰ K.1) =
        FractionalIdeal.spanSingleton (𝓞 K.1)⁰ a2 := by
      dsimp [𝔓₂, a2]
      rw [FractionalIdeal.coeIdeal_span_singleton]
    rw [hs1, hs2, FractionalIdeal.spanSingleton_inv, ← map_mul, ← div_eq_mul_inv, ← map_pow]
  have hβ_inf : ∀ w : InfinitePlace K.1, w β = 1 := fun w ↦ by
    rw [← InfinitePlace.norm_embedding_eq w]
    let zc : ℂ := w.embedding (θ : K.1)
    have hzc_sq : zc ^ 2 = -1 := by
      have hθ_sq : (θ : K.1) ^ 2 = -1 := by
        exact_mod_cast TauCeti.NumberField.GaussianRationals.sq_eq_neg_one hmin
      calc zc ^ 2 = w.embedding ((θ : K.1) ^ 2) := (map_pow w.embedding _ 2).symm
        _ = -1 := by rw [hθ_sq, map_neg, map_one]
    have hzc_eq : zc = Complex.I ∨ zc = -Complex.I :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hzc_sq, Complex.I_sq])
    have hn_eq : ‖w.embedding a1‖ = ‖w.embedding a2‖ := by
      have ha1_eq : a1 = 2 + (θ : K.1) := by push_cast [a1]; rfl
      have ha2_eq : a2 = 2 - (θ : K.1) := by push_cast [a2]; rfl
      have he1 : w.embedding a1 = 2 + zc := by rw [ha1_eq, map_add, map_ofNat]
      have he2 : w.embedding a2 = 2 - zc := by rw [ha2_eq, map_sub, map_ofNat]
      have hconj : (starRingEnd ℂ) (2 + Complex.I) = 2 - Complex.I := by
        rw [map_add, map_ofNat, Complex.conj_I, sub_eq_add_neg]
      rw [he1, he2]
      rcases hzc_eq with hzc | hzc
      · rw [hzc, ← hconj, Complex.norm_conj]
      · rw [hzc, sub_neg_eq_add, show (2 : ℂ) + -Complex.I = 2 - Complex.I by ring, ← hconj,
          Complex.norm_conj]
    have hw2_ne : ‖w.embedding a2‖ ≠ 0 :=
      norm_ne_zero_iff.mpr ((map_ne_zero w.embedding).mpr ha2_ne)
    simp only [β, map_pow, map_div₀, norm_pow, norm_div, hn_eq, div_self hw2_ne, one_pow]
  have hβ_H : Height.mulHeight₁ β ≤ 25 := by
    have h1 := mulHeight₁_le_of_spanSingleton_eq_prime_div_pow hP_ne hβ_span le_rfl
      (fun w ↦ by rw [hβ_inf w, one_pow])
    rw [one_pow, one_mul, show Ideal.absNorm 𝔓₂.asIdeal = 5 from hn2] at h1
    norm_num at h1
    exact h1
  have hS_ne : (relDegOnePowerGenSet ℚ K.1 2 25).Nonempty :=
    ⟨β, mem_relDegOnePowerGenSet_iff.mpr ⟨hβ_H, 𝔓₁, hP1_rel, 𝔓₂, hP2_rel, hP_ne, hβ_span⟩⟩
  obtain ⟨c_tFW, hc_pos, hbound⟩ := exists_classGroupTorsionCard_le_of_mem_extFamily ℚ ℂ
    (d := 2) (ℓ := 2) le_rfl le_rfl Set.Subset.rfl
  obtain ⟨C, hC_pos, hC⟩ := hbound (ε := 1) one_pos
  exact ⟨inferInstance, inferInstance, K, hK_ext, hπ_pos, hS_ne, c_tFW, hc_pos, C, hC_pos,
    hC K hK_ext (by norm_num : (0 : ℝ) < 5) hπ_pos⟩

end Witness

end Papers.arxiv_2309_07204

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads Stehr, Anders Rønn-Nielsen, "Extremes
   of regularly varying stochastic volatility fields", arXiv:2301.10113v1,
   https://arxiv.org/abs/2301.10113v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Coordinatewise Scaling, Strong Mixing, and Grid-Box Geometry on `ℤ^d`

Formalizes the coordinatewise scaling, discrete cube, strong-mixing, and grid-box approximation
infrastructure from Sections 2 and 3 (and Appendix C) of Mads Stehr and Anders Rønn-Nielsen,
*Extremes of regularly varying stochastic volatility fields* (`arXiv:2301.10113v1`).

## Main declarations

* **Coordinatewise scaling and vector asymptotics**: `coordScale`, `coordProd`, `coordProdNat`,
  `volume_coordScale`, `TendstoCoordAtTop`, `IsLittleOCoord`.
* **Discrete cubes and strong mixing**: `latticeCube`, `fieldSigma`, `AreCoordSeparated`,
  `AreAllCoordSeparated`, `IsStrongMixingField`, `IsMDependentField`.
* **Grid boxes, approximations, shrunk boxes, and margin strips**: `gridBox`, `gridBoxIndex`,
  `outerBoxIndices`, `innerBoxIndices`, `innerApprox`, `outerApprox`, `shrunkGridBox`,
  `neighborBoxIndices`, `neighborBoxUnion`, `twoSidedShrunkGridBox`, `innerMarginStrip`,
  `outerMarginStrip`, and their separation and asymptotic cardinality bounds.

## Source correspondence

Corresponds to `StehrRonnNielsenStochasticVol.tex`:
- Section 2 (`\label{sec:prelim}`, lines 294–346): coordinatewise scaling, discrete cubes
  `B_v^{(m)}`, coordinate separation, and strong mixing.
- Section 3 (`\label{sec:mainresults}`, lines 359–384): grid boxes `J_z^{t,x}` and inner/outer
  approximations `D_n^-` and `D_n^+`.
- Appendix C (lines 1971–1979, 2133–2145, 2243–2303): shrunk boxes `H_z^n`, neighbor box unions
  `\overline B_z^n`, and margin strips `E_{z,n}^-`, `E_{z,n}^+`.

## Formalization Notes

- Section 2 (line 332): `h`-separation is stated with `\forall l` (`AreAllCoordSeparated`) rather
  than `\exists l` (`AreCoordSeparated`), which fails for adjacent boxes when `d ≥ 2`. Both
  predicates and a `d = 2` separation witness are formalized here.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Pointwise Topology

namespace Papers.arxiv_2301_10113

/-! ### 1. Coordinatewise Scaling, Product, and Asymptotics -/

section CoordScaling

variable {d : ℕ}

/-- Coordinatewise scaling `r A = {(r₁ a₁, ..., r_d a_d) : a ∈ A}` on `Fin d → ℝ`. -/
def coordScale (r : Fin d → ℝ) (A : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  (fun a i ↦ r i * a i) '' A

/-- Definitional unfolding of `coordScale`. -/
lemma coordScale_def (r : Fin d → ℝ) (A : Set (Fin d → ℝ)) :
    coordScale r A = (fun a i ↦ r i * a i) '' A := by rfl

@[simp, grind =]
lemma mem_coordScale_iff {r : Fin d → ℝ} {A : Set (Fin d → ℝ)} {y : Fin d → ℝ} :
    y ∈ coordScale r A ↔ ∃ a ∈ A, (fun i ↦ r i * a i) = y := by rfl

/-- Membership in `coordScale r A` when all coordinates of `r` are nonzero. -/
lemma mem_coordScale_iff_of_ne_zero {r : Fin d → ℝ} (hr : ∀ i, r i ≠ 0)
    {A : Set (Fin d → ℝ)} {y : Fin d → ℝ} :
    y ∈ coordScale r A ↔ (fun i ↦ y i / r i) ∈ A := by
  refine ⟨?_, fun hy ↦ ⟨fun i ↦ y i / r i, hy, funext fun i ↦ mul_div_cancel₀ (y i) (hr i)⟩⟩
  rintro ⟨a, ha, rfl⟩
  convert ha using 2 with i; exact mul_div_cancel_left₀ (a i) (hr i)

/-- Monotonicity of `coordScale` in the set argument. -/
lemma coordScale_mono {r : Fin d → ℝ} {A B : Set (Fin d → ℝ)} (h : A ⊆ B) :
    coordScale r A ⊆ coordScale r B := Set.image_mono h

@[simp]
lemma coordScale_empty (r : Fin d → ℝ) : coordScale r ∅ = ∅ := Set.image_empty _

/-- Composition of two coordinatewise scalings. -/
lemma coordScale_comp (r s : Fin d → ℝ) (A : Set (Fin d → ℝ)) :
    coordScale r (coordScale s A) = coordScale (fun i ↦ r i * s i) A := by
  ext y; simp only [mem_coordScale_iff]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, funext fun i ↦ mul_assoc (r i) (s i) (a i)⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun i ↦ s i * a i, ⟨a, ha, rfl⟩, funext fun i ↦ (mul_assoc (r i) (s i) (a i)).symm⟩

/-- Measurability of `coordScale r A` when every entry of `r` is nonzero. -/
lemma measurableSet_coordScale {r : Fin d → ℝ} (hr : ∀ i, r i ≠ 0) {A : Set (Fin d → ℝ)}
    (hA : MeasurableSet A) : MeasurableSet (coordScale r A) := by
  have heq : coordScale r A = (fun y i ↦ y i / r i) ⁻¹' A := by
    ext y; exact mem_coordScale_iff_of_ne_zero hr
  rw [heq]; exact hA.preimage (by fun_prop)

/-- Product `r* = ∏ i, r i` of the entries of `r : Fin d → ℝ`. -/
def coordProd (r : Fin d → ℝ) : ℝ := ∏ i : Fin d, r i

/-- Definitional unfolding of `coordProd`. -/
lemma coordProd_def (r : Fin d → ℝ) : coordProd r = ∏ i : Fin d, r i := by rfl

/-- Nonnegativity of `coordProd r` when all coordinates of `r` are nonnegative. -/
lemma coordProd_nonneg {r : Fin d → ℝ} (hr : ∀ i, 0 ≤ r i) : 0 ≤ coordProd r :=
  Finset.prod_nonneg fun i _ ↦ hr i

/-- Positivity of `coordProd r` when all coordinates of `r` are positive. -/
lemma coordProd_pos {r : Fin d → ℝ} (hr : ∀ i, 0 < r i) : 0 < coordProd r :=
  Finset.prod_pos fun i _ ↦ hr i

/-- Nonvanishing of `coordProd r` when all coordinates of `r` are nonzero. -/
lemma coordProd_ne_zero {r : Fin d → ℝ} (hr : ∀ i, r i ≠ 0) : coordProd r ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ hr i

/-- Multiplicativity of `coordProd`. -/
lemma coordProd_mul (r s : Fin d → ℝ) :
    coordProd (fun i ↦ r i * s i) = coordProd r * coordProd s := Finset.prod_mul_distrib

/-- Reciprocal identity for `coordProd`. -/
lemma coordProd_inv (r : Fin d → ℝ) : coordProd (fun i ↦ (r i)⁻¹) = (coordProd r)⁻¹ := by
  rw [coordProd_def, coordProd_def, Finset.prod_inv_distrib]

/-- Absolute value of `coordProd`. -/
lemma coordProd_abs (r : Fin d → ℝ) : |coordProd r| = coordProd (fun i ↦ |r i|) :=
  Finset.abs_prod _ _

/-- Product `t* = ∏ i, t i` of the entries of `t : Fin d → ℕ`. -/
def coordProdNat (t : Fin d → ℕ) : ℕ := ∏ i : Fin d, t i

/-- Definitional unfolding of `coordProdNat`. -/
lemma coordProdNat_def (t : Fin d → ℕ) : coordProdNat t = ∏ i : Fin d, t i := by rfl

/-- Positivity of `coordProdNat t` when all coordinates of `t` are positive. -/
lemma coordProdNat_pos {t : Fin d → ℕ} (ht : ∀ i, 0 < t i) : 0 < coordProdNat t :=
  Finset.prod_pos fun i _ ↦ ht i

/-- Coercion of `coordProdNat t` to `ℝ`. -/
lemma coordProdNat_cast_real (t : Fin d → ℕ) :
    (coordProdNat t : ℝ) = coordProd (fun i ↦ (t i : ℝ)) := by
  simp [coordProdNat_def, coordProd_def]

/-- Lebesgue measure of a coordinatewise scaled set `coordScale r A`. -/
theorem volume_coordScale (r : Fin d → ℝ) (A : Set (Fin d → ℝ)) :
    volume (coordScale r A) = ENNReal.ofReal |coordProd r| * volume A := by
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin' (Matrix.diagonal r)
  have hL : coordScale r A = L '' A := by
    ext y; simp only [mem_coordScale_iff, Set.mem_image]
    constructor <;> rintro ⟨a, ha, rfl⟩ <;> refine ⟨a, ha, ?_⟩ <;> ext i <;>
      simp [L, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  rw [hL, Measure.addHaar_image_linearMap volume L A, LinearMap.det_toLin', Matrix.det_diagonal,
    coordProd_def]

/-- Coordinatewise divergence `r_n → ∞` (every coordinate diverges to `+∞`). -/
def TendstoCoordAtTop (r : ℕ → Fin d → ℝ) : Prop :=
  ∀ i : Fin d, Tendsto (fun n ↦ r n i) atTop atTop

/-- Definitional unfolding of `TendstoCoordAtTop`. -/
lemma tendstoCoordAtTop_def (r : ℕ → Fin d → ℝ) :
    TendstoCoordAtTop r = ∀ i : Fin d, Tendsto (fun n ↦ r n i) atTop atTop := by rfl

@[simp, grind =]
lemma tendstoCoordAtTop_iff {r : ℕ → Fin d → ℝ} :
    TendstoCoordAtTop r ↔ ∀ i : Fin d, Tendsto (fun n ↦ r n i) atTop atTop := by rfl

/-- `TendstoCoordAtTop r` as convergence into the product filter `Filter.pi fun _ ↦ atTop`. -/
lemma TendstoCoordAtTop.tendsto_pi_atTop {r : ℕ → Fin d → ℝ} (hr : TendstoCoordAtTop r) :
    Tendsto r atTop (Filter.pi fun _ ↦ atTop) := Filter.tendsto_pi.mpr hr

/-- When `0 < d`, coordinatewise divergence `r_n → ∞` implies `r_n* → ∞`. -/
theorem TendstoCoordAtTop.tendsto_coordProd [NeZero d] {r : ℕ → Fin d → ℝ}
    (hr : TendstoCoordAtTop r) :
    Tendsto (fun n ↦ coordProd (r n)) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_all.mpr fun i ↦ (hr i).eventually_ge_atTop (max M 1))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : ∀ i : Fin d, (1 : ℝ) ≤ r n i := fun i ↦ (le_max_right M 1).trans (hN n hn i)
  have hprod_ge : r n 0 ≤ coordProd (r n) := by
    rw [coordProd_def, ← Finset.mul_prod_erase Finset.univ (r n) (Finset.mem_univ (0 : Fin d))]
    exact le_mul_of_one_le_right (by linarith [hle 0]) (Finset.one_le_prod₀ fun i _ ↦ hle i)
  exact (le_max_left M 1).trans ((hN n hn 0).trans hprod_ge)

/-- Coordinatewise little-o condition `r_n = o(s_n)` (`r_{n,i} / s_{n,i} → 0` for each `i`). -/
def IsLittleOCoord (r s : ℕ → Fin d → ℝ) : Prop :=
  ∀ i : Fin d, Tendsto (fun n ↦ r n i / s n i) atTop (𝓝 0)

/-- Definitional unfolding of `IsLittleOCoord`. -/
lemma isLittleOCoord_def (r s : ℕ → Fin d → ℝ) :
    IsLittleOCoord r s = ∀ i : Fin d, Tendsto (fun n ↦ r n i / s n i) atTop (𝓝 0) := by rfl

@[simp, grind =]
lemma isLittleOCoord_iff {r s : ℕ → Fin d → ℝ} :
    IsLittleOCoord r s ↔ ∀ i : Fin d, Tendsto (fun n ↦ r n i / s n i) atTop (𝓝 0) := by rfl

/-- When `0 < d`, `r_n = o(s_n)` implies `r_n* / s_n* → 0`. -/
theorem IsLittleOCoord.tendsto_coordProd_div [NeZero d] {r s : ℕ → Fin d → ℝ}
    (h : IsLittleOCoord r s) :
    Tendsto (fun n ↦ coordProd (r n) / coordProd (s n)) atTop (𝓝 0) := by
  have heq : (fun n ↦ coordProd (r n) / coordProd (s n)) = fun n ↦ ∏ i : Fin d, r n i / s n i :=
    funext fun n ↦ by simp [coordProd_def, Finset.prod_div_distrib]
  rw [heq]; simpa [zero_pow (NeZero.ne d)] using tendsto_finsetProd Finset.univ (fun i _ ↦ h i)

end CoordScaling

/-! ### 2. Discrete Cubes `B_v^{(m)}` -/

section LatticeCube

variable {d : ℕ}

private lemma card_pi_Icc_eq {a b : Fin d → ℤ} {c : Fin d → ℕ}
    (h : ∀ i, b i + 1 - a i = (c i : ℤ)) : (Finset.Icc a b).card = ∏ i : Fin d, c i := by
  rw [Pi.card_Icc]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [Int.card_Icc, h i, Int.toNat_natCast]

/-- Discrete cube `B_v^{(m)} = (v + [-m, m]^d) ∩ ℤ^d`. -/
def latticeCube (v : Fin d → ℤ) (m : ℕ) : Finset (Fin d → ℤ) :=
  Finset.Icc (fun i ↦ v i - (m : ℤ)) (fun i ↦ v i + (m : ℤ))

/-- Definitional unfolding of `latticeCube`. -/
lemma latticeCube_def (v : Fin d → ℤ) (m : ℕ) :
    latticeCube v m = Finset.Icc (fun i ↦ v i - (m : ℤ)) (fun i ↦ v i + (m : ℤ)) := by rfl

/-- Bounds characterization of `latticeCube`. -/
lemma mem_latticeCube_iff_le_sub_le {v z : Fin d → ℤ} {m : ℕ} :
    z ∈ latticeCube v m ↔ ∀ i, v i - (m : ℤ) ≤ z i ∧ z i ≤ v i + (m : ℤ) := by
  simp only [latticeCube_def, Finset.mem_Icc, Pi.le_def, forall_and]

@[simp, grind =]
lemma mem_latticeCube_iff {v z : Fin d → ℤ} {m : ℕ} :
    z ∈ latticeCube v m ↔ ∀ i, |z i - v i| ≤ (m : ℤ) := by
  rw [mem_latticeCube_iff_le_sub_le]; refine forall_congr' fun i ↦ ?_; rw [abs_le]; omega

/-- Translation equivariance of `latticeCube`. -/
lemma latticeCube_eq_image_zero (v : Fin d → ℤ) (m : ℕ) :
    latticeCube v m = (latticeCube 0 m).image (· + v) := by
  ext z; simp only [Finset.mem_image, mem_latticeCube_iff]
  exact ⟨fun hz ↦ ⟨z - v, fun i ↦ by simpa using hz i, sub_add_cancel z v⟩,
    fun ⟨_, hw, hwz⟩ i ↦ by rw [← hwz]; simpa using hw i⟩

/-- Cardinality `|B_v^{(m)}| = (2m + 1)^d`. -/
@[simp]
theorem card_latticeCube (v : Fin d → ℤ) (m : ℕ) :
    (latticeCube v m).card = (2 * m + 1) ^ d := by
  rw [latticeCube_def, card_pi_Icc_eq (c := fun _ ↦ 2 * m + 1) fun _ ↦ by push_cast; ring]; simp

/-- `latticeCube v m` is always nonempty. -/
lemma latticeCube_nonempty (v : Fin d → ℤ) (m : ℕ) : (latticeCube v m).Nonempty :=
  ⟨v, mem_latticeCube_iff.mpr fun _ ↦ by simp⟩

/-- The center `v` lies in `latticeCube v m`. -/
lemma self_mem_latticeCube (v : Fin d → ℤ) (m : ℕ) : v ∈ latticeCube v m :=
  mem_latticeCube_iff.mpr fun _ ↦ by simp

/-- The origin lies in `latticeCube 0 0`. -/
lemma zero_mem_latticeCube_zero : (0 : Fin d → ℤ) ∈ latticeCube (0 : Fin d → ℤ) 0 :=
  self_mem_latticeCube 0 0

/-- Monotonicity of `latticeCube` in the radius `m`. -/
lemma latticeCube_mono {v : Fin d → ℤ} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    latticeCube v m₁ ⊆ latticeCube v m₂ := fun _ hz ↦
  mem_latticeCube_iff.mpr fun i ↦ (mem_latticeCube_iff.mp hz i).trans (Int.ofNat_le.mpr hm)

end LatticeCube

/-! ### 3. Strong Mixing and Coordinate Separation on `ℤ^d` -/

section Mixing

variable {Ω : Type*} {d : ℕ}

/-- The `σ`-algebra `σ_R(A) = σ(R_v : v ∈ A)` generated by field coordinates indexed by `A`. -/
@[instance_reducible]
def fieldSigma (R : (Fin d → ℤ) → Ω → ℝ) (A : Set (Fin d → ℤ)) : MeasurableSpace Ω :=
  ⨆ v ∈ A, MeasurableSpace.comap (R v) inferInstance

/-- Definitional unfolding of `fieldSigma`. -/
lemma fieldSigma_def (R : (Fin d → ℤ) → Ω → ℝ) (A : Set (Fin d → ℤ)) :
    fieldSigma R A = ⨆ v ∈ A, MeasurableSpace.comap (R v) inferInstance := by rfl

/-- Monotonicity of `fieldSigma` in the index set `A`. -/
lemma fieldSigma_mono {R : (Fin d → ℤ) → Ω → ℝ} {A B : Set (Fin d → ℤ)} (h : A ⊆ B) :
    fieldSigma R A ≤ fieldSigma R B := iSup₂_mono' fun v hv ↦ ⟨v, h hv, le_rfl⟩

/-- `fieldSigma R A` is coarser than the ambient `σ`-algebra when each `R v` is measurable. -/
lemma fieldSigma_le [mΩ : MeasurableSpace Ω] {R : (Fin d → ℤ) → Ω → ℝ}
    (hR : ∀ v, Measurable (R v)) (A : Set (Fin d → ℤ)) : fieldSigma R A ≤ mΩ :=
  iSup₂_le fun v _ ↦ (hR v).comap_le

/-- Each coordinate `R v` with `v ∈ A` is measurable with respect to `fieldSigma R A`. -/
lemma measurable_coord_fieldSigma {R : (Fin d → ℤ) → Ω → ℝ} {A : Set (Fin d → ℤ)} {v : Fin d → ℤ}
    (hv : v ∈ A) : Measurable[fieldSigma R A] (R v) :=
  (comap_measurable (R v)).mono
    (le_iSup₂ (f := fun w _ ↦ MeasurableSpace.comap (R w) inferInstance) v hv) le_rfl

/-- Coordinatewise `h`-separation of index sets `A, B ⊆ ℤ^d` (max-metric separation: every pair
`a ∈ A, b ∈ B` differs by strictly more than `h l` in at least one coordinate `l`). -/
def AreCoordSeparated (h : Fin d → ℝ) (A B : Set (Fin d → ℤ)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∃ l : Fin d, h l < |(b l - a l : ℝ)|

/-- Definitional unfolding of `AreCoordSeparated`. -/
lemma areCoordSeparated_def (h : Fin d → ℝ) (A B : Set (Fin d → ℤ)) :
    AreCoordSeparated h A B = ∀ a ∈ A, ∀ b ∈ B, ∃ l : Fin d, h l < |(b l - a l : ℝ)| := by rfl

@[simp, grind =]
lemma areCoordSeparated_iff {h : Fin d → ℝ} {A B : Set (Fin d → ℤ)} :
    AreCoordSeparated h A B ↔ ∀ a ∈ A, ∀ b ∈ B, ∃ l : Fin d, h l < |(b l - a l : ℝ)| := by rfl

/-- Symmetry of `AreCoordSeparated`. -/
lemma AreCoordSeparated.symm {h : Fin d → ℝ} {A B : Set (Fin d → ℤ)}
    (hab : AreCoordSeparated h A B) : AreCoordSeparated h B A := fun b hb a ha ↦
  let ⟨l, hl⟩ := hab a ha b hb; ⟨l, by simpa [abs_sub_comm] using hl⟩

/-- Subset monotonicity of `AreCoordSeparated`. -/
lemma AreCoordSeparated.mono {h : Fin d → ℝ} {A₁ A₂ B₁ B₂ : Set (Fin d → ℤ)}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (hsep : AreCoordSeparated h A₂ B₂) :
    AreCoordSeparated h A₁ B₁ := fun a ha b hb ↦ hsep a (hA ha) b (hB hb)

/-- Antitonicity of `AreCoordSeparated` in the separation vector `h`. -/
lemma AreCoordSeparated.of_le {h₁ h₂ : Fin d → ℝ} (hle : ∀ l, h₁ l ≤ h₂ l)
    {A B : Set (Fin d → ℤ)} (hsep : AreCoordSeparated h₂ A B) : AreCoordSeparated h₁ A B :=
  fun a ha b hb ↦ let ⟨l, hl⟩ := hsep a ha b hb; ⟨l, (hle l).trans_lt hl⟩

/-- Sets separated by a nonnegative vector `h` are disjoint. -/
lemma AreCoordSeparated.disjoint {h : Fin d → ℝ} (hh : ∀ l, 0 ≤ h l)
    {A B : Set (Fin d → ℤ)} (hsep : AreCoordSeparated h A B) : Disjoint A B := by
  rw [Set.disjoint_left]; intro a ha hb
  obtain ⟨l, hl⟩ := hsep a ha a hb; simp only [sub_self, abs_zero] at hl; linarith [hh l]

/-- Literal all-coordinate `h`-separation (`∀ l, h l < |b l - a l|`) from the source paper's
preliminaries; agrees with `AreCoordSeparated` when `d = 1` but is strictly stronger for `d ≥ 2`. -/
def AreAllCoordSeparated (h : Fin d → ℝ) (A B : Set (Fin d → ℤ)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ l : Fin d, h l < |(b l - a l : ℝ)|

/-- Definitional unfolding of `AreAllCoordSeparated`. -/
lemma areAllCoordSeparated_def (h : Fin d → ℝ) (A B : Set (Fin d → ℤ)) :
    AreAllCoordSeparated h A B = ∀ a ∈ A, ∀ b ∈ B, ∀ l : Fin d, h l < |(b l - a l : ℝ)| := by rfl

@[simp, grind =]
lemma areAllCoordSeparated_iff {h : Fin d → ℝ} {A B : Set (Fin d → ℤ)} :
    AreAllCoordSeparated h A B ↔ ∀ a ∈ A, ∀ b ∈ B, ∀ l : Fin d, h l < |(b l - a l : ℝ)| := by
  rfl

/-- For `0 < d`, `AreAllCoordSeparated` implies `AreCoordSeparated`. -/
lemma AreAllCoordSeparated.areCoordSeparated [NeZero d] {h : Fin d → ℝ} {A B : Set (Fin d → ℤ)}
    (hsep : AreAllCoordSeparated h A B) : AreCoordSeparated h A B :=
  fun a ha b hb ↦ ⟨0, hsep a ha b hb 0⟩

/-- In dimension `d = 1`, `AreAllCoordSeparated` and `AreCoordSeparated` coincide. -/
lemma areAllCoordSeparated_iff_areCoordSeparated_one {h : Fin 1 → ℝ} {A B : Set (Fin 1 → ℤ)} :
    AreAllCoordSeparated h A B ↔ AreCoordSeparated h A B := by
  refine ⟨fun hsep ↦ hsep.areCoordSeparated, fun hsep a ha b hb l ↦ ?_⟩
  obtain ⟨l', hl'⟩ := hsep a ha b hb
  have h0 : h 0 < |(b 0 - a 0 : ℝ)| := by simpa [Fin.eq_zero l'] using hl'
  simpa [Fin.eq_zero l] using h0

/-- In dimension `d = 2`, there exist positive separation thresholds and singletons that are
`AreCoordSeparated` without being `AreAllCoordSeparated`. -/
theorem exists_areCoordSeparated_not_areAllCoordSeparated :
    ∃ (h : Fin 2 → ℝ) (A B : Set (Fin 2 → ℤ)),
      (∀ l, 0 < h l) ∧ AreCoordSeparated h A B ∧ ¬ AreAllCoordSeparated h A B := by
  refine ⟨fun _ ↦ 1, {0}, {![2, 0]}, fun _ ↦ zero_lt_one, ?_, ?_⟩
  · intro a ha b hb
    rcases Set.mem_singleton_iff.mp ha with rfl; rcases Set.mem_singleton_iff.mp hb with rfl
    exact ⟨0, by norm_num⟩
  · intro hbad; have h1 := hbad 0 rfl ![2, 0] rfl 1; norm_num at h1

section MixingMeasure

variable [MeasurableSpace Ω]

/-- Strong mixing (`α`-mixing) of a random field `R : (Fin d → ℤ) → Ω → ℝ` with respect to
coordinatewise separation `AreCoordSeparated` and mixing coefficients `αMix`. -/
def IsStrongMixingField (P : Measure Ω) (R : (Fin d → ℤ) → Ω → ℝ)
    (αMix : (Fin d → ℝ) → ℝ) : Prop :=
  (∀ h : Fin d → ℝ, (∀ l, 0 < h l) → 0 ≤ αMix h) ∧
  (∀ h : Fin d → ℝ, (∀ l, 0 < h l) → ∀ A B : Set (Fin d → ℤ), AreCoordSeparated h A B →
    ∀ s, MeasurableSet[fieldSigma R A] s → ∀ t, MeasurableSet[fieldSigma R B] t →
      |P.real (s ∩ t) - P.real s * P.real t| ≤ αMix h) ∧
  Tendsto αMix (Filter.pi fun _ ↦ atTop) (𝓝 0)

/-- Definitional unfolding of `IsStrongMixingField`. -/
lemma isStrongMixingField_def (P : Measure Ω) (R : (Fin d → ℤ) → Ω → ℝ)
    (αMix : (Fin d → ℝ) → ℝ) :
    IsStrongMixingField P R αMix =
      ((∀ h : Fin d → ℝ, (∀ l, 0 < h l) → 0 ≤ αMix h) ∧
       (∀ h : Fin d → ℝ, (∀ l, 0 < h l) → ∀ A B : Set (Fin d → ℤ), AreCoordSeparated h A B →
         ∀ s, MeasurableSet[fieldSigma R A] s → ∀ t, MeasurableSet[fieldSigma R B] t →
           |P.real (s ∩ t) - P.real s * P.real t| ≤ αMix h) ∧
       Tendsto αMix (Filter.pi fun _ ↦ atTop) (𝓝 0)) := by rfl

@[simp, grind =]
lemma isStrongMixingField_iff {P : Measure Ω} {R : (Fin d → ℤ) → Ω → ℝ}
    {αMix : (Fin d → ℝ) → ℝ} :
    IsStrongMixingField P R αMix ↔
      (∀ h : Fin d → ℝ, (∀ l, 0 < h l) → 0 ≤ αMix h) ∧
      (∀ h : Fin d → ℝ, (∀ l, 0 < h l) → ∀ A B : Set (Fin d → ℤ), AreCoordSeparated h A B →
        ∀ s, MeasurableSet[fieldSigma R A] s → ∀ t, MeasurableSet[fieldSigma R B] t →
          |P.real (s ∩ t) - P.real s * P.real t| ≤ αMix h) ∧
      Tendsto αMix (Filter.pi fun _ ↦ atTop) (𝓝 0) := by rfl

/-- Composing strong-mixing coefficients `αMix` with `γ_n → ∞` gives `αMix (γ_n) → 0`. -/
theorem IsStrongMixingField.tendsto_comp {P : Measure Ω} {R : (Fin d → ℤ) → Ω → ℝ}
    {αMix : (Fin d → ℝ) → ℝ} (hmix : IsStrongMixingField P R αMix)
    {γ : ℕ → Fin d → ℝ} (hγ : TendstoCoordAtTop γ) :
    Tendsto (fun n ↦ αMix (γ n)) atTop (𝓝 0) := hmix.2.2.comp hγ.tendsto_pi_atTop

/-- `m`-dependence of a random field `R` on `ℤ^d`: `σ`-algebras on `m`-separated sets are
independent under `P`. -/
def IsMDependentField (P : Measure Ω) (R : (Fin d → ℤ) → Ω → ℝ) (m : ℕ) : Prop :=
  ∀ A B : Set (Fin d → ℤ), AreCoordSeparated (fun _ ↦ (m : ℝ)) A B →
    Indep (fieldSigma R A) (fieldSigma R B) P

/-- Definitional unfolding of `IsMDependentField`. -/
lemma isMDependentField_def (P : Measure Ω) (R : (Fin d → ℤ) → Ω → ℝ) (m : ℕ) :
    IsMDependentField P R m =
      ∀ A B : Set (Fin d → ℤ), AreCoordSeparated (fun _ ↦ (m : ℝ)) A B →
        Indep (fieldSigma R A) (fieldSigma R B) P := by rfl

@[simp, grind =]
lemma isMDependentField_iff {P : Measure Ω} {R : (Fin d → ℤ) → Ω → ℝ} {m : ℕ} :
    IsMDependentField P R m ↔
      ∀ A B : Set (Fin d → ℤ), AreCoordSeparated (fun _ ↦ (m : ℝ)) A B →
        Indep (fieldSigma R A) (fieldSigma R B) P := by rfl

/-- Every `m`-dependent random field on a probability space is strongly mixing with cutoff rate
`h ↦ if ∀ l, (m : ℝ) < h l then 0 else 1`. -/
theorem IsMDependentField.isStrongMixingField {P : Measure Ω} [IsProbabilityMeasure P]
    {R : (Fin d → ℤ) → Ω → ℝ} {m : ℕ} (hm : IsMDependentField P R m) :
    IsStrongMixingField P R (fun h ↦ if ∀ l, (m : ℝ) < h l then 0 else 1) := by
  classical
  refine ⟨fun h _ ↦ by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
  · intro h _ A B hsep s hs t ht
    by_cases hm_lt : ∀ l, (m : ℝ) < h l
    · dsimp only; rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hm_lt).elim]
      have hmeas := (Indep_iff _ _ P).mp (hm A B (hsep.of_le fun l ↦ (hm_lt l).le)) s t hs ht
      rw [Measure.real, hmeas, ENNReal.toReal_mul]; simp [Measure.real]
    · dsimp only; rw [ite_eq_right_iff.mpr fun hgood ↦ (hm_lt hgood).elim]
      have hle1 : ∀ u : Set Ω, P.real u ≤ 1 := fun u ↦ ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using measure_mono (μ := P) (Set.subset_univ u))
      have hs0 : 0 ≤ P.real s := ENNReal.toReal_nonneg
      have ht0 : 0 ≤ P.real t := ENNReal.toReal_nonneg
      have hst0 : 0 ≤ P.real (s ∩ t) := ENNReal.toReal_nonneg
      have hs1 := hle1 s; have ht1 := hle1 t; have hst1 := hle1 (s ∩ t)
      rw [abs_le]; constructor <;> nlinarith
  · rw [tendsto_nhds]; intro U hU h0U
    filter_upwards [Filter.eventually_pi fun _ ↦ eventually_gt_atTop (m : ℝ)] with h hh
    change (if ∀ l, (m : ℝ) < h l then (0 : ℝ) else 1) ∈ U
    rwa [ite_eq_left_iff.mpr fun hnot ↦ (hnot hh).elim]

end MixingMeasure

end Mixing

/-! ### 4. Grid Boxes `J_z^{t,x}`, Approximations, Shrunk Boxes, and Neighbor Unions -/

section GridBoxes

variable {d : ℕ}

/-- Shifted lattice box `J_z^{t, x} = (x + t (z + [0, 1)^d)) ∩ ℤ^d`. -/
noncomputable def gridBox (t : Fin d → ℕ) (x : Fin d → ℝ) (z : Fin d → ℤ) :
    Finset (Fin d → ℤ) :=
  Finset.Icc (fun l ↦ ⌈x l⌉ + (t l : ℤ) * z l) (fun l ↦ ⌈x l⌉ + (t l : ℤ) * (z l + 1) - 1)

/-- Definitional unfolding of `gridBox`. -/
lemma gridBox_def (t : Fin d → ℕ) (x : Fin d → ℝ) (z : Fin d → ℤ) :
    gridBox t x z = Finset.Icc (fun l ↦ ⌈x l⌉ + (t l : ℤ) * z l)
      (fun l ↦ ⌈x l⌉ + (t l : ℤ) * (z l + 1) - 1) := by rfl

/-- Integer-bounds characterization of `gridBox`. -/
lemma mem_gridBox_iff_int {t : Fin d → ℕ} {x : Fin d → ℝ} {z u : Fin d → ℤ} :
    u ∈ gridBox t x z ↔
      ∀ l, ⌈x l⌉ + (t l : ℤ) * z l ≤ u l ∧ u l ≤ ⌈x l⌉ + (t l : ℤ) * (z l + 1) - 1 := by
  simp only [gridBox_def, Finset.mem_Icc, Pi.le_def, forall_and]

@[simp, grind =]
lemma mem_gridBox_iff {t : Fin d → ℕ} {x : Fin d → ℝ} {z u : Fin d → ℤ} :
    u ∈ gridBox t x z ↔
      ∀ l, x l + (t l : ℝ) * (z l : ℝ) ≤ (u l : ℝ) ∧
        (u l : ℝ) < x l + (t l : ℝ) * ((z l : ℝ) + 1) := by
  rw [mem_gridBox_iff_int]; refine forall_congr' fun l ↦ and_congr ?_ ?_
  · rw [show (⌈x l⌉ + (t l : ℤ) * z l ≤ u l) ↔ ⌈x l⌉ ≤ u l - (t l : ℤ) * z l by omega, Int.ceil_le]
    push_cast; constructor <;> intro h <;> linarith
  · rw [show (u l ≤ ⌈x l⌉ + (t l : ℤ) * (z l + 1) - 1) ↔
        u l - (t l : ℤ) * (z l + 1) < ⌈x l⌉ by omega, Int.lt_ceil]
    push_cast; constructor <;> intro h <;> linarith

/-- Any two points in the same grid box `gridBox t x z` differ by strictly less than `t l` in
each coordinate `l`. -/
lemma abs_sub_lt_of_mem_gridBox {t : Fin d → ℕ} {x : Fin d → ℝ} {z u v : Fin d → ℤ}
    (hu : u ∈ gridBox t x z) (hv : v ∈ gridBox t x z) (l : Fin d) :
    |(u l : ℝ) - (v l : ℝ)| < (t l : ℝ) := by
  have hul := mem_gridBox_iff.mp hu l; have hvl := mem_gridBox_iff.mp hv l
  rw [abs_lt]; constructor <;> linarith

/-- Cardinality `|J_z^{t, x}| = ∏ l, t l = coordProdNat t`. -/
@[simp]
theorem card_gridBox (t : Fin d → ℕ) (x : Fin d → ℝ) (z : Fin d → ℤ) :
    (gridBox t x z).card = coordProdNat t := by
  rw [gridBox_def, coordProdNat_def]; exact card_pi_Icc_eq fun l ↦ by ring

/-- Each box `gridBox t x z` is nonempty when every `t l > 0`. -/
lemma gridBox_nonempty {t : Fin d → ℕ} (ht : ∀ l, 0 < t l) (x : Fin d → ℝ) (z : Fin d → ℤ) :
    (gridBox t x z).Nonempty := by
  rw [← Finset.card_pos, card_gridBox]; exact coordProdNat_pos ht

/-- Distinct indices `z₁ ≠ z₂` produce disjoint grid boxes `gridBox t x z₁` and `gridBox t x z₂`. -/
theorem pairwise_disjoint_gridBox (t : Fin d → ℕ) (x : Fin d → ℝ) :
    Pairwise fun z₁ z₂ ↦ Disjoint (gridBox t x z₁) (gridBox t x z₂) := by
  intro z₁ z₂ hne; rw [Finset.disjoint_left]; intro u hu₁ hu₂; apply hne; ext l
  have h1 := (mem_gridBox_iff.mp hu₁) l; have h2 := (mem_gridBox_iff.mp hu₂) l
  have htpos : (0 : ℝ) < (t l : ℝ) := by linarith [h1.1, h1.2]
  have hz₁ : z₁ l < z₂ l + 1 := by exact_mod_cast (by nlinarith : (z₁ l : ℝ) < (z₂ l : ℝ) + 1)
  have hz₂ : z₂ l < z₁ l + 1 := by exact_mod_cast (by nlinarith : (z₂ l : ℝ) < (z₁ l : ℝ) + 1)
  omega

/-- Index of the unique grid box containing `u : Fin d → ℤ`. -/
noncomputable def gridBoxIndex (t : Fin d → ℕ) (x : Fin d → ℝ) (u : Fin d → ℤ) : Fin d → ℤ :=
  fun l ↦ ⌊((u l : ℝ) - x l) / (t l : ℝ)⌋

/-- Definitional unfolding of `gridBoxIndex`. -/
lemma gridBoxIndex_def (t : Fin d → ℕ) (x : Fin d → ℝ) (u : Fin d → ℤ) :
    gridBoxIndex t x u = fun l ↦ ⌊((u l : ℝ) - x l) / (t l : ℝ)⌋ := by rfl

/-- When `∀ l, 0 < t l`, `u ∈ gridBox t x z` iff `z = gridBoxIndex t x u`. -/
lemma mem_gridBox_iff_eq_gridBoxIndex {t : Fin d → ℕ} (ht : ∀ l, 0 < t l)
    {x : Fin d → ℝ} {z u : Fin d → ℤ} :
    u ∈ gridBox t x z ↔ z = gridBoxIndex t x u := by
  rw [mem_gridBox_iff, funext_iff]; refine forall_congr' fun l ↦ ?_
  have ht_pos : (0 : ℝ) < (t l : ℝ) := Nat.cast_pos.mpr (ht l)
  rw [eq_comm, gridBoxIndex_def, Int.floor_eq_iff, le_div_iff₀ ht_pos, div_lt_iff₀ ht_pos]
  exact and_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- When `∀ l, 0 < t l`, the grid boxes `gridBox t x z` (`z ∈ ℤ^d`) partition `ℤ^d`. -/
theorem existsUnique_mem_gridBox {t : Fin d → ℕ} (ht : ∀ l, 0 < t l) (x : Fin d → ℝ)
    (u : Fin d → ℤ) : ∃! z : Fin d → ℤ, u ∈ gridBox t x z :=
  ⟨gridBoxIndex t x u, (mem_gridBox_iff_eq_gridBoxIndex ht).mpr rfl,
    fun _ hz ↦ (mem_gridBox_iff_eq_gridBoxIndex ht).mp hz⟩

/-- Outer box index set `Q_n = {z ∈ ℤ^d : (J_z^{t, x} ∩ D).Nonempty}`. -/
noncomputable def outerBoxIndices (t : Fin d → ℕ) (x : Fin d → ℝ)
    (D : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) := by
  classical exact if ∀ l, 0 < t l then D.image (gridBoxIndex t x) else ∅

/-- Definitional unfolding of `outerBoxIndices`. -/
lemma outerBoxIndices_def (t : Fin d → ℕ) (x : Fin d → ℝ) (D : Finset (Fin d → ℤ)) :
    outerBoxIndices t x D =
      (by classical exact if ∀ l, 0 < t l then D.image (gridBoxIndex t x) else ∅) := by rfl

@[simp, grind =]
lemma mem_outerBoxIndices_iff {t : Fin d → ℕ} {x : Fin d → ℝ} {D : Finset (Fin d → ℤ)}
    {z : Fin d → ℤ} : z ∈ outerBoxIndices t x D ↔ (gridBox t x z ∩ D).Nonempty := by
  classical
  by_cases ht : ∀ l, 0 < t l
  · rw [outerBoxIndices_def, ite_eq_left_iff.mpr fun h ↦ (h ht).elim, Finset.mem_image]
    refine ⟨fun ⟨u, huD, huz⟩ ↦ ⟨u, Finset.mem_inter.mpr
      ⟨(mem_gridBox_iff_eq_gridBoxIndex ht).mpr huz.symm, huD⟩⟩,
      fun ⟨u, hu⟩ ↦ let ⟨huJ, huD⟩ := Finset.mem_inter.mp hu
        ⟨u, huD, ((mem_gridBox_iff_eq_gridBoxIndex ht).mp huJ).symm⟩⟩
  · push Not at ht; obtain ⟨l, hl⟩ := ht; have htl : t l = 0 := Nat.eq_zero_of_le_zero hl
    have hempty : gridBox t x z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
      have := (mem_gridBox_iff.mp hu) l; simp [htl] at this; linarith
    rw [outerBoxIndices_def, ite_eq_right_iff.mpr fun h ↦ absurd (h l) (by omega), hempty]; simp

/-- Inner box index set `P_n = {z ∈ ℤ^d : J_z^{t, x} ⊆ D}`. -/
noncomputable def innerBoxIndices (t : Fin d → ℕ) (x : Fin d → ℝ)
    (D : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) := by
  classical exact (outerBoxIndices t x D).filter fun z ↦ gridBox t x z ⊆ D

/-- Definitional unfolding of `innerBoxIndices`. -/
lemma innerBoxIndices_def (t : Fin d → ℕ) (x : Fin d → ℝ) (D : Finset (Fin d → ℤ)) :
    innerBoxIndices t x D =
      (by classical exact (outerBoxIndices t x D).filter fun z ↦ gridBox t x z ⊆ D) := by rfl

@[simp, grind =]
lemma mem_innerBoxIndices_iff {t : Fin d → ℕ} (ht : ∀ l, 0 < t l) {x : Fin d → ℝ}
    {D : Finset (Fin d → ℤ)} {z : Fin d → ℤ} :
    z ∈ innerBoxIndices t x D ↔ gridBox t x z ⊆ D := by
  classical
  simp only [innerBoxIndices_def, Finset.mem_filter, mem_outerBoxIndices_iff]
  refine ⟨fun h ↦ h.2, fun hsub ↦ ⟨?_, hsub⟩⟩
  obtain ⟨u, hu⟩ := gridBox_nonempty ht x z; exact ⟨u, Finset.mem_inter.mpr ⟨hu, hsub hu⟩⟩

/-- `innerBoxIndices t x D ⊆ outerBoxIndices t x D`. -/
lemma innerBoxIndices_subset_outerBoxIndices (t : Fin d → ℕ) (x : Fin d → ℝ)
    (D : Finset (Fin d → ℤ)) : innerBoxIndices t x D ⊆ outerBoxIndices t x D := by
  classical exact Finset.filter_subset _ _

/-- Inner grid-box approximation `D_n^- = ⋃_{z ∈ P_n} J_z^{t, x}`. -/
noncomputable def innerApprox (t : Fin d → ℕ) (x : Fin d → ℝ)
    (D : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  (innerBoxIndices t x D).biUnion (gridBox t x)

/-- Definitional unfolding of `innerApprox`. -/
lemma innerApprox_def (t : Fin d → ℕ) (x : Fin d → ℝ) (D : Finset (Fin d → ℤ)) :
    innerApprox t x D = (innerBoxIndices t x D).biUnion (gridBox t x) := by rfl

@[simp, grind =]
lemma mem_innerApprox_iff {t : Fin d → ℕ} {x : Fin d → ℝ} {D : Finset (Fin d → ℤ)}
    {u : Fin d → ℤ} :
    u ∈ innerApprox t x D ↔ ∃ z ∈ innerBoxIndices t x D, u ∈ gridBox t x z := Finset.mem_biUnion

/-- `D_n^- ⊆ D`. -/
lemma innerApprox_subset (t : Fin d → ℕ) (x : Fin d → ℝ) (D : Finset (Fin d → ℤ)) :
    innerApprox t x D ⊆ D := by
  intro u hu; rcases mem_innerApprox_iff.mp hu with ⟨z, hz, huJ⟩
  classical exact (Finset.mem_filter.mp hz).2 huJ

/-- Cardinality `|D_n^-| = |P_n| * t*`. -/
theorem card_innerApprox (t : Fin d → ℕ) (x : Fin d → ℝ) (D : Finset (Fin d → ℤ)) :
    (innerApprox t x D).card = (innerBoxIndices t x D).card * coordProdNat t := by
  rw [innerApprox_def, Finset.card_biUnion fun z₁ _ z₂ _ h ↦ pairwise_disjoint_gridBox t x h]
  simp [card_gridBox]

/-- Outer grid-box approximation `D_n^+ = ⋃_{z ∈ Q_n} J_z^{t, x}`. -/
noncomputable def outerApprox (t : Fin d → ℕ) (x : Fin d → ℝ)
    (D : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  (outerBoxIndices t x D).biUnion (gridBox t x)

/-- Definitional unfolding of `outerApprox`. -/
lemma outerApprox_def (t : Fin d → ℕ) (x : Fin d → ℝ) (D : Finset (Fin d → ℤ)) :
    outerApprox t x D = (outerBoxIndices t x D).biUnion (gridBox t x) := by rfl

@[simp, grind =]
lemma mem_outerApprox_iff {t : Fin d → ℕ} {x : Fin d → ℝ} {D : Finset (Fin d → ℤ)}
    {u : Fin d → ℤ} :
    u ∈ outerApprox t x D ↔ ∃ z ∈ outerBoxIndices t x D, u ∈ gridBox t x z := Finset.mem_biUnion

/-- `D ⊆ D_n^+` whenever every side length `t l > 0`. -/
lemma subset_outerApprox {t : Fin d → ℕ} (ht : ∀ l, 0 < t l) (x : Fin d → ℝ)
    (D : Finset (Fin d → ℤ)) : D ⊆ outerApprox t x D := fun u hu ↦
  mem_outerApprox_iff.mpr ⟨gridBoxIndex t x u, mem_outerBoxIndices_iff.mpr
    ⟨u, Finset.mem_inter.mpr ⟨(mem_gridBox_iff_eq_gridBoxIndex ht).mpr rfl, hu⟩⟩,
    (mem_gridBox_iff_eq_gridBoxIndex ht).mpr rfl⟩

/-- Cardinality `|D_n^+| = |Q_n| * t*`. -/
theorem card_outerApprox (t : Fin d → ℕ) (x : Fin d → ℝ) (D : Finset (Fin d → ℤ)) :
    (outerApprox t x D).card = (outerBoxIndices t x D).card * coordProdNat t := by
  rw [outerApprox_def, Finset.card_biUnion fun z₁ _ z₂ _ h ↦ pairwise_disjoint_gridBox t x h]
  simp [card_gridBox]

/-- `D_n^- ⊆ D_n^+`. -/
lemma innerApprox_subset_outerApprox (t : Fin d → ℕ) (x : Fin d → ℝ) (D : Finset (Fin d → ℤ)) :
    innerApprox t x D ⊆ outerApprox t x D :=
  Finset.biUnion_subset_biUnion_of_subset_left _ (innerBoxIndices_subset_outerBoxIndices t x D)

/-- Set difference `D_n^+ \ D_n^-` decomposes as the union over `Q_n \ P_n` of `J_z^{t, x}`. -/
lemma outerApprox_sdiff_innerApprox (t : Fin d → ℕ) (x : Fin d → ℝ) (D : Finset (Fin d → ℤ)) :
    outerApprox t x D \ innerApprox t x D =
      (outerBoxIndices t x D \ innerBoxIndices t x D).biUnion (gridBox t x) := by
  ext u; simp only [Finset.mem_sdiff, mem_outerApprox_iff, mem_innerApprox_iff, Finset.mem_biUnion]
  refine ⟨fun ⟨⟨z, hzQ, huJ⟩, hnot⟩ ↦ ⟨z, ⟨hzQ, fun hzP ↦ hnot ⟨z, hzP, huJ⟩⟩, huJ⟩,
    fun ⟨z, ⟨hzQ, hznotP⟩, huJ⟩ ↦ ⟨⟨z, hzQ, huJ⟩, fun ⟨z', hzP', huJ'⟩ ↦ hznotP ?_⟩⟩
  have hzz' : z = z' := by
    by_contra hne; exact (pairwise_disjoint_gridBox t x hne).notMem_of_mem_left_finset huJ huJ'
  exact hzz' ▸ hzP'

/-- Cardinality difference `|D_n^+| - |D_n^-| = (|Q_n| - |P_n|) * t*`. -/
lemma card_outerApprox_sub_innerApprox (t : Fin d → ℕ) (x : Fin d → ℝ)
    (D : Finset (Fin d → ℤ)) : (outerApprox t x D).card - (innerApprox t x D).card =
      ((outerBoxIndices t x D).card - (innerBoxIndices t x D).card) * coordProdNat t := by
  rw [card_outerApprox, card_innerApprox, Nat.sub_mul]

/-- Interior shrunk box `H_z^n ⊆ J_z^{t, x}` trimmed by `γ` along each upper boundary. -/
noncomputable def shrunkGridBox (t : Fin d → ℕ) (x γ : Fin d → ℝ) (z : Fin d → ℤ) :
    Finset (Fin d → ℤ) :=
  Finset.Icc (fun l ↦ ⌈x l⌉ + (t l : ℤ) * z l)
    (fun l ↦ ⌈x l⌉ + (t l : ℤ) * (z l + 1) - 1 - ⌈γ l⌉)

/-- Definitional unfolding of `shrunkGridBox`. -/
lemma shrunkGridBox_def (t : Fin d → ℕ) (x γ : Fin d → ℝ) (z : Fin d → ℤ) :
    shrunkGridBox t x γ z = Finset.Icc (fun l ↦ ⌈x l⌉ + (t l : ℤ) * z l)
      (fun l ↦ ⌈x l⌉ + (t l : ℤ) * (z l + 1) - 1 - ⌈γ l⌉) := by rfl

@[simp, grind =]
lemma mem_shrunkGridBox_iff {t : Fin d → ℕ} {x γ : Fin d → ℝ} {z u : Fin d → ℤ} :
    u ∈ shrunkGridBox t x γ z ↔
      ∀ l, ⌈x l⌉ + (t l : ℤ) * z l ≤ u l ∧
        u l ≤ ⌈x l⌉ + (t l : ℤ) * (z l + 1) - 1 - ⌈γ l⌉ := by
  simp only [shrunkGridBox_def, Finset.mem_Icc, Pi.le_def, forall_and]

/-- When `0 ≤ γ l` for all `l`, `shrunkGridBox t x γ z ⊆ gridBox t x z`. -/
lemma shrunkGridBox_subset_gridBox {t : Fin d → ℕ} {x γ : Fin d → ℝ} (hγ : ∀ l, 0 ≤ γ l)
    (z : Fin d → ℤ) : shrunkGridBox t x γ z ⊆ gridBox t x z := fun _ hu ↦
  mem_gridBox_iff_int.mpr fun l ↦
    ⟨(mem_shrunkGridBox_iff.mp hu l).1,
      by have := (mem_shrunkGridBox_iff.mp hu l).2; have := Int.ceil_nonneg (hγ l); omega⟩

private lemma abs_sub_gt_of_int_gap {u v : ℤ} {g : ℝ} (hgap : ⌈g⌉ + 1 ≤ |v - u|) :
    g < |(v - u : ℝ)| := by
  have hg : g ≤ (⌈g⌉ : ℝ) := Int.le_ceil g
  have h1 : (⌈g⌉ : ℝ) + 1 ≤ (|(v - u : ℤ)| : ℝ) := by exact_mod_cast hgap
  have h2 : (|(v - u : ℤ)| : ℝ) = |(v - u : ℝ)| := by push_cast; rfl
  linarith

/-- Distinct shrunk boxes `H_{z₁}^n` and `H_{z₂}^n` (`z₁ ≠ z₂`) are `γ`-separated. -/
theorem areCoordSeparated_shrunkGridBox (t : Fin d → ℕ) (x γ : Fin d → ℝ)
    {z₁ z₂ : Fin d → ℤ} (hne : z₁ ≠ z₂) :
    AreCoordSeparated γ (shrunkGridBox t x γ z₁) (shrunkGridBox t x γ z₂) := by
  intro u hu v hv
  obtain ⟨l, hl⟩ : ∃ l, z₁ l ≠ z₂ l := by by_contra hall; push Not at hall; exact hne (funext hall)
  have hu_l := mem_shrunkGridBox_iff.mp hu l; have hv_l := mem_shrunkGridBox_iff.mp hv l
  refine ⟨l, abs_sub_gt_of_int_gap ?_⟩
  rcases lt_or_gt_of_ne hl with hlt | hlt
  · have hmul : (t l : ℤ) * (z₁ l + 1) ≤ (t l : ℤ) * z₂ l :=
      mul_le_mul_of_nonneg_left hlt (Int.natCast_nonneg _)
    exact (by omega : ⌈γ l⌉ + 1 ≤ v l - u l).trans (le_abs_self _)
  · have hmul : (t l : ℤ) * (z₂ l + 1) ≤ (t l : ℤ) * z₁ l :=
      mul_le_mul_of_nonneg_left hlt (Int.natCast_nonneg _)
    exact (by omega : ⌈γ l⌉ + 1 ≤ -(v l - u l)).trans (neg_le_abs _)

/-- Cardinality of `shrunkGridBox t x γ z` when `0 ≤ γ l` and `⌈γ l⌉ ≤ t l` for all `l`. -/
theorem card_shrunkGridBox {t : Fin d → ℕ} {x γ : Fin d → ℝ}
    (hγ0 : ∀ l, 0 ≤ γ l) (hγt : ∀ l, ⌈γ l⌉ ≤ (t l : ℤ)) (z : Fin d → ℤ) :
    (shrunkGridBox t x γ z).card = ∏ l : Fin d, (t l - ⌈γ l⌉.toNat) := by
  refine card_pi_Icc_eq fun l ↦ ?_
  have h1 : (⌈γ l⌉.toNat : ℤ) = ⌈γ l⌉ := Int.toNat_of_nonneg (Int.ceil_nonneg (hγ0 l))
  have hle : ⌈γ l⌉.toNat ≤ t l := by rw [← Int.ofNat_le, h1]; exact hγt l
  rw [Int.ofNat_sub hle, h1]; ring

private lemma tendsto_ceil_div_zero {t : ℕ → Fin d → ℕ} {γ : ℕ → Fin d → ℝ}
    (ht : TendstoCoordAtTop (fun n l ↦ (t n l : ℝ)))
    (hγ0 : ∀ n l, 0 ≤ γ n l) (hγo : IsLittleOCoord γ (fun n l ↦ (t n l : ℝ))) (l : Fin d) :
    Tendsto (fun n ↦ (⌈γ n l⌉ : ℝ) / (t n l : ℝ)) atTop (𝓝 0) := by
  have hev_t : ∀ᶠ n in atTop, 1 ≤ t n l :=
    (ht l).eventually_ge_atTop 1 |>.mono fun _ hn ↦ Nat.one_le_cast.mp hn
  have hsum : Tendsto (fun n ↦ (γ n l + 1) / (t n l : ℝ)) atTop (𝓝 0) := by
    simpa [add_div] using (hγo l).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (ht l))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [hev_t] with n _
    exact div_nonneg (by exact_mod_cast Int.ceil_nonneg (hγ0 n l)) (Nat.cast_nonneg _)
  · filter_upwards [hev_t] with n _
    exact div_le_div_of_nonneg_right (Int.ceil_lt_add_one (γ n l)).le (Nat.cast_nonneg _)

private lemma eventually_mul_ceil_le {t : ℕ → Fin d → ℕ} {γ : ℕ → Fin d → ℝ}
    (ht : TendstoCoordAtTop (fun n l ↦ (t n l : ℝ)))
    (hγ0 : ∀ n l, 0 ≤ γ n l) (hγo : IsLittleOCoord γ (fun n l ↦ (t n l : ℝ))) (k : ℕ) :
    ∀ᶠ n in atTop, ∀ l, (k : ℤ) * ⌈γ n l⌉ ≤ (t n l : ℤ) := by
  rw [eventually_all]; intro l
  have hmul : Tendsto (fun n ↦ (k : ℝ) * ((⌈γ n l⌉ : ℝ) / (t n l : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (k : ℝ))).mul (tendsto_ceil_div_zero ht hγ0 hγo l)
  filter_upwards [hmul.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    (ht l).eventually_ge_atTop 1] with n hn htn
  have h1 : ((k : ℝ) * (⌈γ n l⌉ : ℝ)) / (t n l : ℝ) < 1 / 2 := by simpa [mul_div_assoc] using hn
  have h2 := (div_lt_iff₀ (by linarith : (0 : ℝ) < (t n l : ℝ))).mp h1
  exact_mod_cast (by linarith : (k : ℝ) * (⌈γ n l⌉ : ℝ) ≤ (t n l : ℝ))

private lemma tendsto_prod_sub_mul_ceil_div {t : ℕ → Fin d → ℕ} {γ : ℕ → Fin d → ℝ}
    (ht : TendstoCoordAtTop (fun n l ↦ (t n l : ℝ)))
    (hγ0 : ∀ n l, 0 ≤ γ n l) (hγo : IsLittleOCoord γ (fun n l ↦ (t n l : ℝ))) (k : ℕ) :
    Tendsto (fun n ↦ ((∏ l : Fin d, (t n l - k * ⌈γ n l⌉.toNat) : ℕ) : ℝ) /
      (coordProdNat (t n) : ℝ)) atTop (𝓝 1) := by
  have hev_t : ∀ᶠ n in atTop, ∀ l, 1 ≤ t n l :=
    eventually_all.mpr fun l ↦ (ht l).eventually_ge_atTop 1 |>.mono fun _ hn ↦
      Nat.one_le_cast.mp hn
  have hev_k := eventually_mul_ceil_le ht hγ0 hγo k
  have hprod : Tendsto (fun n ↦ ∏ l : Fin d, (1 - (k : ℝ) * ((⌈γ n l⌉ : ℝ) / (t n l : ℝ))))
      atTop (𝓝 1) := by
    have hc : ∀ l : Fin d,
        Tendsto (fun n ↦ 1 - (k : ℝ) * ((⌈γ n l⌉ : ℝ) / (t n l : ℝ))) atTop (𝓝 1) := fun l ↦ by
      simpa using tendsto_const_nhds.sub
        ((tendsto_const_nhds (x := (k : ℝ))).mul (tendsto_ceil_div_zero ht hγ0 hγo l))
    simpa using tendsto_finsetProd Finset.univ (fun l _ ↦ hc l)
  refine hprod.congr' ?_
  filter_upwards [hev_t, hev_k] with n htn hkn
  rw [coordProdNat_def]; push_cast; rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have h1 : (⌈γ n l⌉.toNat : ℤ) = ⌈γ n l⌉ := Int.toNat_of_nonneg (Int.ceil_nonneg (hγ0 n l))
  have hle : k * ⌈γ n l⌉.toNat ≤ t n l := by rw [← Int.ofNat_le, Nat.cast_mul, h1]; exact hkn l
  have htp : (t n l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := htn l; omega)
  rw [Nat.cast_sub hle, Nat.cast_mul,
    show ((⌈γ n l⌉.toNat : ℕ) : ℝ) = (⌈γ n l⌉ : ℝ) by exact_mod_cast h1,
    sub_div, div_self htp, mul_div_assoc]

/-- When `t_n → ∞`, `0 ≤ γ_n`, and `γ_n = o(t_n)`, `|H_z^n| / |J_z^n| → 1`. -/
theorem tendsto_card_shrunkGridBox_div {t : ℕ → Fin d → ℕ} {x γ : ℕ → Fin d → ℝ}
    (ht : TendstoCoordAtTop (fun n l ↦ (t n l : ℝ)))
    (hγ0 : ∀ n l, 0 ≤ γ n l) (hγo : IsLittleOCoord γ (fun n l ↦ (t n l : ℝ))) (z : Fin d → ℤ) :
    Tendsto (fun n ↦ ((shrunkGridBox (t n) (x n) (γ n) z).card : ℝ) /
      ((gridBox (t n) (x n) z).card : ℝ)) atTop (𝓝 1) := by
  refine (tendsto_prod_sub_mul_ceil_div ht hγ0 hγo 1).congr' ?_
  filter_upwards [eventually_mul_ceil_le ht hγ0 hγo 1] with n hgn
  rw [card_shrunkGridBox (hγ0 n) (fun l ↦ by simpa using hgn l) z, card_gridBox]; simp

/-- Indices of the `3^d - 1` neighboring boxes around `z` (`latticeCube z 1 \ {z}`). -/
def neighborBoxIndices (z : Fin d → ℤ) : Finset (Fin d → ℤ) := (latticeCube z 1).erase z

/-- Definitional unfolding of `neighborBoxIndices`. -/
lemma neighborBoxIndices_def (z : Fin d → ℤ) :
    neighborBoxIndices z = (latticeCube z 1).erase z := by rfl

@[simp, grind =]
lemma mem_neighborBoxIndices_iff {z w : Fin d → ℤ} :
    w ∈ neighborBoxIndices z ↔ w ≠ z ∧ ∀ l, |w l - z l| ≤ 1 := by simp [neighborBoxIndices_def]

/-- Cardinality of `neighborBoxIndices z` is `3^d - 1`. -/
@[simp]
theorem card_neighborBoxIndices (z : Fin d → ℤ) : (neighborBoxIndices z).card = 3 ^ d - 1 := by
  rw [neighborBoxIndices_def, Finset.card_erase_of_mem (self_mem_latticeCube z 1), card_latticeCube]

/-- Union `\overline B_z^n` of the `3^d - 1` neighboring grid boxes of `J_z^{t, x}`. -/
noncomputable def neighborBoxUnion (t : Fin d → ℕ) (x : Fin d → ℝ) (z : Fin d → ℤ) :
    Finset (Fin d → ℤ) := (neighborBoxIndices z).biUnion (gridBox t x)

/-- Definitional unfolding of `neighborBoxUnion`. -/
lemma neighborBoxUnion_def (t : Fin d → ℕ) (x : Fin d → ℝ) (z : Fin d → ℤ) :
    neighborBoxUnion t x z = (neighborBoxIndices z).biUnion (gridBox t x) := by rfl

@[simp, grind =]
lemma mem_neighborBoxUnion_iff {t : Fin d → ℕ} {x : Fin d → ℝ} {z u : Fin d → ℤ} :
    u ∈ neighborBoxUnion t x z ↔ ∃ w ∈ neighborBoxIndices z, u ∈ gridBox t x w := Finset.mem_biUnion

/-- `gridBox t x z` and `neighborBoxUnion t x z` are disjoint. -/
theorem disjoint_gridBox_neighborBoxUnion (t : Fin d → ℕ) (x : Fin d → ℝ) (z : Fin d → ℤ) :
    Disjoint (gridBox t x z) (neighborBoxUnion t x z) := by
  rw [Finset.disjoint_left]; intro u hu hbu
  rcases mem_neighborBoxUnion_iff.mp hbu with ⟨w, hw, huw⟩
  exact (pairwise_disjoint_gridBox t x
    (mem_neighborBoxIndices_iff.mp hw).1).notMem_of_mem_left_finset huw hu

/-- Cardinality `|\overline B_z^n| = (3^d - 1) * t*`. -/
theorem card_neighborBoxUnion (t : Fin d → ℕ) (x : Fin d → ℝ) (z : Fin d → ℤ) :
    (neighborBoxUnion t x z).card = (3 ^ d - 1) * coordProdNat t := by
  rw [neighborBoxUnion_def, Finset.card_biUnion fun z₁ _ z₂ _ h ↦ pairwise_disjoint_gridBox t x h]
  simp [card_gridBox]

/-- Any lattice point within `t`-box distance of `v ∈ J_z^{t, x}` lies in `J_z^{t, x}` or
`\overline B_z^n`. -/
theorem mem_gridBox_or_neighborBoxUnion_of_norm_le {t : Fin d → ℕ} (ht : ∀ l, 0 < t l)
    {x : Fin d → ℝ} {z v u : Fin d → ℤ} (hv : v ∈ gridBox t x z)
    (huv : ∀ l, |u l - v l| ≤ (t l : ℤ)) : u ∈ gridBox t x z ∪ neighborBoxUnion t x z := by
  let w := gridBoxIndex t x u
  have huw : u ∈ gridBox t x w := (mem_gridBox_iff_eq_gridBoxIndex ht).mpr rfl
  by_cases hwz : w = z
  · exact Finset.mem_union_left _ (hwz ▸ huw)
  · refine Finset.mem_union_right _ (mem_neighborBoxUnion_iff.mpr ⟨w, ?_, huw⟩)
    rw [mem_neighborBoxIndices_iff]; refine ⟨hwz, fun l ↦ ?_⟩
    have hv_l := (mem_gridBox_iff.mp hv) l; have hu_l := (mem_gridBox_iff.mp huw) l
    have ht_pos : (0 : ℝ) < (t l : ℝ) := Nat.cast_pos.mpr (ht l)
    have hdiff : |(u l : ℝ) - (v l : ℝ)| ≤ (t l : ℝ) := by exact_mod_cast huv l
    rw [abs_le] at hdiff ⊢
    have hwz1 : w l - z l < 2 := by exact_mod_cast (by nlinarith : (w l : ℝ) - (z l : ℝ) < 2)
    have hwz2 : -2 < w l - z l := by exact_mod_cast (by nlinarith : -2 < (w l : ℝ) - (z l : ℝ))
    omega

/-- Two-sided shrunk interior box `J_z^{t, x} \ E_{z,n}^-`. -/
noncomputable def twoSidedShrunkGridBox (t : Fin d → ℕ) (x γ : Fin d → ℝ) (z : Fin d → ℤ) :
    Finset (Fin d → ℤ) :=
  Finset.Icc (fun l ↦ ⌈x l⌉ + (t l : ℤ) * z l + ⌈γ l⌉)
    (fun l ↦ ⌈x l⌉ + (t l : ℤ) * (z l + 1) - 1 - ⌈γ l⌉)

/-- Definitional unfolding of `twoSidedShrunkGridBox`. -/
lemma twoSidedShrunkGridBox_def (t : Fin d → ℕ) (x γ : Fin d → ℝ) (z : Fin d → ℤ) :
    twoSidedShrunkGridBox t x γ z = Finset.Icc (fun l ↦ ⌈x l⌉ + (t l : ℤ) * z l + ⌈γ l⌉)
      (fun l ↦ ⌈x l⌉ + (t l : ℤ) * (z l + 1) - 1 - ⌈γ l⌉) := by rfl

@[simp, grind =]
lemma mem_twoSidedShrunkGridBox_iff {t : Fin d → ℕ} {x γ : Fin d → ℝ} {z u : Fin d → ℤ} :
    u ∈ twoSidedShrunkGridBox t x γ z ↔
      ∀ l, ⌈x l⌉ + (t l : ℤ) * z l + ⌈γ l⌉ ≤ u l ∧
        u l ≤ ⌈x l⌉ + (t l : ℤ) * (z l + 1) - 1 - ⌈γ l⌉ := by
  simp only [twoSidedShrunkGridBox_def, Finset.mem_Icc, Pi.le_def, forall_and]

/-- When `0 ≤ γ l` for all `l`, `twoSidedShrunkGridBox t x γ z ⊆ gridBox t x z`. -/
lemma twoSidedShrunkGridBox_subset_gridBox {t : Fin d → ℕ} {x γ : Fin d → ℝ}
    (hγ : ∀ l, 0 ≤ γ l) (z : Fin d → ℤ) : twoSidedShrunkGridBox t x γ z ⊆ gridBox t x z :=
  fun _ hu ↦ mem_gridBox_iff_int.mpr fun l ↦
    let h := mem_twoSidedShrunkGridBox_iff.mp hu l; have hceil : 0 ≤ ⌈γ l⌉ := Int.ceil_nonneg (hγ l)
    ⟨by omega, by omega⟩

/-- Inner boundary strip `E_{z,n}^- = J_z^{t, x} \ twoSidedShrunkGridBox t x γ z`. -/
noncomputable def innerMarginStrip (t : Fin d → ℕ) (x γ : Fin d → ℝ) (z : Fin d → ℤ) :
    Finset (Fin d → ℤ) := gridBox t x z \ twoSidedShrunkGridBox t x γ z

/-- Definitional unfolding of `innerMarginStrip`. -/
lemma innerMarginStrip_def (t : Fin d → ℕ) (x γ : Fin d → ℝ) (z : Fin d → ℤ) :
    innerMarginStrip t x γ z = gridBox t x z \ twoSidedShrunkGridBox t x γ z := by rfl

@[simp, grind =]
lemma mem_innerMarginStrip_iff {t : Fin d → ℕ} {x γ : Fin d → ℝ} {z u : Fin d → ℤ} :
    u ∈ innerMarginStrip t x γ z ↔
      u ∈ gridBox t x z ∧ u ∉ twoSidedShrunkGridBox t x γ z := Finset.mem_sdiff

/-- Outer boundary strip `E_{z,n}^+` inside `\overline B_z^n` within `⌈γ⌉` of `J_z^{t, x}`. -/
noncomputable def outerMarginStrip (t : Fin d → ℕ) (x γ : Fin d → ℝ) (z : Fin d → ℤ) :
    Finset (Fin d → ℤ) :=
  (neighborBoxUnion t x z).filter fun v ↦
    ∀ l, ⌈x l⌉ + (t l : ℤ) * z l - ⌈γ l⌉ ≤ v l ∧
      v l ≤ ⌈x l⌉ + (t l : ℤ) * (z l + 1) - 1 + ⌈γ l⌉

/-- Definitional unfolding of `outerMarginStrip`. -/
lemma outerMarginStrip_def (t : Fin d → ℕ) (x γ : Fin d → ℝ) (z : Fin d → ℤ) :
    outerMarginStrip t x γ z =
      (neighborBoxUnion t x z).filter fun v ↦
        ∀ l, ⌈x l⌉ + (t l : ℤ) * z l - ⌈γ l⌉ ≤ v l ∧
          v l ≤ ⌈x l⌉ + (t l : ℤ) * (z l + 1) - 1 + ⌈γ l⌉ := by rfl

@[simp, grind =]
lemma mem_outerMarginStrip_iff {t : Fin d → ℕ} {x γ : Fin d → ℝ} {z v : Fin d → ℤ} :
    v ∈ outerMarginStrip t x γ z ↔
      v ∈ neighborBoxUnion t x z ∧
        ∀ l, ⌈x l⌉ + (t l : ℤ) * z l - ⌈γ l⌉ ≤ v l ∧
          v l ≤ ⌈x l⌉ + (t l : ℤ) * (z l + 1) - 1 + ⌈γ l⌉ := Finset.mem_filter

/-- `J_z^{t, x}` and `\overline B_z^n \ E_{z,n}^+` are `γ`-separated. -/
theorem areCoordSeparated_gridBox_neighborBoxUnion_sdiff (t : Fin d → ℕ) (x γ : Fin d → ℝ)
    (z : Fin d → ℤ) :
    AreCoordSeparated γ (gridBox t x z) (neighborBoxUnion t x z \ outerMarginStrip t x γ z) := by
  intro u hu v hv
  rw [Set.mem_sdiff, Finset.mem_coe, Finset.mem_coe, mem_outerMarginStrip_iff] at hv
  have hv_not : ¬ ∀ l, ⌈x l⌉ + (t l : ℤ) * z l - ⌈γ l⌉ ≤ v l ∧
      v l ≤ ⌈x l⌉ + (t l : ℤ) * (z l + 1) - 1 + ⌈γ l⌉ := fun hall ↦ hv.2 ⟨hv.1, hall⟩
  push Not at hv_not; obtain ⟨l, hl⟩ := hv_not; have hu_l := mem_gridBox_iff_int.mp hu l
  refine ⟨l, abs_sub_gt_of_int_gap ?_⟩
  by_cases hlow : v l < ⌈x l⌉ + (t l : ℤ) * z l - ⌈γ l⌉
  · exact (by omega : ⌈γ l⌉ + 1 ≤ -(v l - u l)).trans (neg_le_abs _)
  · push Not at hlow; have := hl hlow
    exact (by omega : ⌈γ l⌉ + 1 ≤ v l - u l).trans (le_abs_self _)

/-- `J_z^{t, x} \ E_{z,n}^-` and `\overline B_z^n` are `γ`-separated. -/
theorem areCoordSeparated_twoSidedShrunkGridBox_neighborBoxUnion (t : Fin d → ℕ) (x γ : Fin d → ℝ)
    (z : Fin d → ℤ) :
    AreCoordSeparated γ (twoSidedShrunkGridBox t x γ z) (neighborBoxUnion t x z) := by
  intro u hu v hv
  have hv_not : v ∉ gridBox t x z :=
    Finset.disjoint_right.mp (disjoint_gridBox_neighborBoxUnion t x z) hv
  rw [mem_gridBox_iff_int] at hv_not; push Not at hv_not; obtain ⟨l, hl⟩ := hv_not
  have hu_l := mem_twoSidedShrunkGridBox_iff.mp hu l; refine ⟨l, abs_sub_gt_of_int_gap ?_⟩
  by_cases hlow : v l < ⌈x l⌉ + (t l : ℤ) * z l
  · exact (by omega : ⌈γ l⌉ + 1 ≤ -(v l - u l)).trans (neg_le_abs _)
  · push Not at hlow; have := hl hlow
    exact (by omega : ⌈γ l⌉ + 1 ≤ v l - u l).trans (le_abs_self _)

/-- Cardinality of `twoSidedShrunkGridBox` when `0 ≤ γ l` and `2 * ⌈γ l⌉ ≤ t l` for all `l`. -/
theorem card_twoSidedShrunkGridBox {t : Fin d → ℕ} {x γ : Fin d → ℝ}
    (hγ0 : ∀ l, 0 ≤ γ l) (hγt : ∀ l, 2 * ⌈γ l⌉ ≤ (t l : ℤ)) (z : Fin d → ℤ) :
    (twoSidedShrunkGridBox t x γ z).card = ∏ l : Fin d, (t l - 2 * ⌈γ l⌉.toNat) := by
  refine card_pi_Icc_eq fun l ↦ ?_
  have h1 : (⌈γ l⌉.toNat : ℤ) = ⌈γ l⌉ := Int.toNat_of_nonneg (Int.ceil_nonneg (hγ0 l))
  have hle : 2 * ⌈γ l⌉.toNat ≤ t l := by rw [← Int.ofNat_le, Nat.cast_mul, h1]; exact hγt l
  rw [Int.ofNat_sub hle, Nat.cast_mul, Nat.cast_ofNat, h1]; ring

/-- Cardinality upper bound for `outerMarginStrip` when `0 ≤ γ l`. -/
lemma card_outerMarginStrip_le (t : Fin d → ℕ) {x γ : Fin d → ℝ} (hγ0 : ∀ l, 0 ≤ γ l)
    (z : Fin d → ℤ) : (outerMarginStrip t x γ z).card ≤
      (∏ l : Fin d, (t l + 2 * ⌈γ l⌉.toNat)) - coordProdNat t := by
  let box : Finset (Fin d → ℤ) := Finset.Icc (fun l ↦ ⌈x l⌉ + (t l : ℤ) * z l - ⌈γ l⌉)
    (fun l ↦ ⌈x l⌉ + (t l : ℤ) * (z l + 1) - 1 + ⌈γ l⌉)
  have hsub1 : outerMarginStrip t x γ z ⊆ box \ gridBox t x z := fun v hv ↦ by
    rw [mem_outerMarginStrip_iff] at hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨fun l ↦ (hv.2 l).1, fun l ↦ (hv.2 l).2⟩,
      Finset.disjoint_right.mp (disjoint_gridBox_neighborBoxUnion t x z) hv.1⟩
  have hsub2 : gridBox t x z ⊆ box := fun u hu ↦ by
    rw [mem_gridBox_iff_int] at hu; have hc : ∀ l, 0 ≤ ⌈γ l⌉ := fun l ↦ Int.ceil_nonneg (hγ0 l)
    exact Finset.mem_Icc.mpr ⟨fun l ↦ by linarith [(hu l).1, hc l],
      fun l ↦ by linarith [(hu l).2, hc l]⟩
  have hcard_box : box.card = ∏ l : Fin d, (t l + 2 * ⌈γ l⌉.toNat) := card_pi_Icc_eq fun l ↦ by
    have h1 : (⌈γ l⌉.toNat : ℤ) = ⌈γ l⌉ := Int.toNat_of_nonneg (Int.ceil_nonneg (hγ0 l))
    push_cast; rw [h1]; ring
  calc (outerMarginStrip t x γ z).card ≤ (box \ gridBox t x z).card := Finset.card_le_card hsub1
    _ = box.card - (gridBox t x z).card := Finset.card_sdiff_of_subset hsub2
    _ = (∏ l : Fin d, (t l + 2 * ⌈γ l⌉.toNat)) - coordProdNat t := by rw [hcard_box, card_gridBox]

/-- When `t_n → ∞`, `0 ≤ γ_n`, and `γ_n = o(t_n)`, `|E_{z,n}^-| / |J_z^n| → 0`. -/
theorem tendsto_card_innerMarginStrip_div {t : ℕ → Fin d → ℕ} {x γ : ℕ → Fin d → ℝ}
    (ht : TendstoCoordAtTop (fun n l ↦ (t n l : ℝ)))
    (hγ0 : ∀ n l, 0 ≤ γ n l) (hγo : IsLittleOCoord γ (fun n l ↦ (t n l : ℝ))) (z : Fin d → ℤ) :
    Tendsto (fun n ↦ ((innerMarginStrip (t n) (x n) (γ n) z).card : ℝ) /
      ((gridBox (t n) (x n) z).card : ℝ)) atTop (𝓝 0) := by
  have hev_t : ∀ᶠ n in atTop, ∀ l, 0 < t n l :=
    eventually_all.mpr fun l ↦ (ht l).eventually_gt_atTop 0 |>.mono fun _ hn ↦ Nat.cast_pos.mp hn
  have h1 : Tendsto (fun n ↦ 1 - ((∏ l : Fin d, (t n l - 2 * ⌈γ n l⌉.toNat) : ℕ) : ℝ) /
      (coordProdNat (t n) : ℝ)) atTop (𝓝 ((1 : ℝ) - 1)) :=
    tendsto_const_nhds.sub (tendsto_prod_sub_mul_ceil_div ht hγ0 hγo 2)
  rw [sub_self] at h1; refine h1.congr' ?_
  filter_upwards [hev_t, eventually_mul_ceil_le ht hγ0 hγo 2] with n htn hgn
  rw [innerMarginStrip_def,
    Finset.card_sdiff_of_subset (twoSidedShrunkGridBox_subset_gridBox (hγ0 n) z),
    card_gridBox, card_twoSidedShrunkGridBox (hγ0 n) (by simpa using hgn) z]
  have hle : ∏ l : Fin d, (t n l - 2 * ⌈γ n l⌉.toNat) ≤ coordProdNat (t n) := by
    rw [coordProdNat_def]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun _ _ ↦ Nat.sub_le _ _
  have hpos : (coordProdNat (t n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (coordProdNat_pos htn).ne'
  rw [Nat.cast_sub hle, sub_div, div_self hpos]

/-- When `t_n → ∞`, `0 ≤ γ_n`, and `γ_n = o(t_n)`, `|E_{z,n}^+| / |J_z^n| → 0`. -/
theorem tendsto_card_outerMarginStrip_div {t : ℕ → Fin d → ℕ} {x γ : ℕ → Fin d → ℝ}
    (ht : TendstoCoordAtTop (fun n l ↦ (t n l : ℝ)))
    (hγ0 : ∀ n l, 0 ≤ γ n l) (hγo : IsLittleOCoord γ (fun n l ↦ (t n l : ℝ))) (z : Fin d → ℤ) :
    Tendsto (fun n ↦ ((outerMarginStrip (t n) (x n) (γ n) z).card : ℝ) /
      ((gridBox (t n) (x n) z).card : ℝ)) atTop (𝓝 0) := by
  have hev_t : ∀ᶠ n in atTop, ∀ l, 0 < t n l :=
    eventually_all.mpr fun l ↦ (ht l).eventually_gt_atTop 0 |>.mono fun _ hn ↦ Nat.cast_pos.mp hn
  have hupper : Tendsto (fun n ↦ (∏ l : Fin d, (1 + 2 * ((⌈γ n l⌉ : ℝ) / (t n l : ℝ)))) - 1)
      atTop (𝓝 0) := by
    have hc : ∀ l : Fin d,
        Tendsto (fun n ↦ 1 + 2 * ((⌈γ n l⌉ : ℝ) / (t n l : ℝ))) atTop (𝓝 1) := fun l ↦ by
      simpa using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_ceil_div_zero ht hγ0 hγo l))
    simpa [sub_self] using (tendsto_finsetProd Finset.univ (fun l _ ↦ hc l)).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  filter_upwards [hev_t] with n htn
  have hden : (0 : ℝ) < (coordProdNat (t n) : ℝ) := Nat.cast_pos.mpr (coordProdNat_pos htn)
  have hge : coordProdNat (t n) ≤ ∏ l : Fin d, (t n l + 2 * ⌈γ n l⌉.toNat) := by
    rw [coordProdNat_def]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun _ _ ↦ Nat.le_add_right _ _
  have hle_real : ((outerMarginStrip (t n) (x n) (γ n) z).card : ℝ) ≤
      ((∏ l : Fin d, (t n l + 2 * ⌈γ n l⌉.toNat) : ℕ) : ℝ) - (coordProdNat (t n) : ℝ) := by
    have h1 : ((outerMarginStrip (t n) (x n) (γ n) z).card : ℝ) ≤
        (((∏ l : Fin d, (t n l + 2 * ⌈γ n l⌉.toNat)) - coordProdNat (t n) : ℕ) : ℝ) := by
      exact_mod_cast card_outerMarginStrip_le (t n) (hγ0 n) z
    rwa [Nat.cast_sub hge] at h1
  rw [card_gridBox]
  calc ((outerMarginStrip (t n) (x n) (γ n) z).card : ℝ) / (coordProdNat (t n) : ℝ)
      ≤ (((∏ l : Fin d, (t n l + 2 * ⌈γ n l⌉.toNat) : ℕ) : ℝ) - (coordProdNat (t n) : ℝ)) /
          (coordProdNat (t n) : ℝ) := div_le_div_of_nonneg_right hle_real hden.le
    _ = (∏ l : Fin d, (1 + 2 * ((⌈γ n l⌉ : ℝ) / (t n l : ℝ)))) - 1 := by
        rw [sub_div, div_self hden.ne', coordProdNat_def]; push_cast; rw [← Finset.prod_div_distrib]
        congr 1; refine Finset.prod_congr rfl fun l _ ↦ ?_
        have h1 : (⌈γ n l⌉.toNat : ℤ) = ⌈γ n l⌉ := Int.toNat_of_nonneg (Int.ceil_nonneg (hγ0 n l))
        rw [show ((⌈γ n l⌉.toNat : ℕ) : ℝ) = (⌈γ n l⌉ : ℝ) by exact_mod_cast h1, add_div,
          div_self (Nat.cast_ne_zero.mpr (htn l).ne'), mul_div_assoc]

end GridBoxes

end Papers.arxiv_2301_10113

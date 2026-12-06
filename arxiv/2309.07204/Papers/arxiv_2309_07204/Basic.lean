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

public import PaperLib.NumberTheory.Chebotarev.ExtensionFamily
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.NumberField.Units.Regulator
public import TauCeti.NumberTheory.NumberField.WorkedExamples.SqrtNegFive.ClassNumber

import PaperLib.NumberTheory.ClassFieldHecke.SiegelLowerBound
import PaperLib.NumberTheory.NumberField.SelmerResidue
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.Height.Rat
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.RingTheory.FractionalIdeal.Operations

/-!
# Class Group $\ell$-Torsion, Relative Degree-One Power Generators, and Landau–Louboutin Bounds

This module establishes the foundational definitions and unconditional class-group/residue upper
bounds shared across the formalization of Koymans and Thorner, *Bounds for moments of
$\ell$-torsion in class groups* (`TorsionV7.tex`):

1. **Class group $\ell$-torsion**: `Papers.arxiv_2309_07204.classGroupTorsion K ℓ` models
   $\mathrm{Cl}_K[\ell] = \{c \in \mathrm{Cl}_K : c^\ell = 1\}$ as a subgroup of
   `ClassGroup (𝓞 K)`, with cardinality `classGroupTorsionCard K ℓ = |\mathrm{Cl}_K[\ell]|` and
   Lagrange quotient identity
   $|\mathrm{Cl}_K[\ell]| \cdot |\mathrm{Cl}_K / \mathrm{Cl}_K[\ell]| = |\mathrm{Cl}_K|$.
2. **Bounded-height $\ell$-th power prime-quotient generators $S_\ell(K, Z)$**:
   `Papers.arxiv_2309_07204.relDegOnePowerGenSet k K ℓ Z` models
   $$S_\ell(K, Z) = \{\beta \in K : H_K(\beta) \le Z,\;
     \exists \mathfrak{P}_1 \ne \mathfrak{P}_2 \in \mathcal{P}_{K/k}^{(1)},\;
     \beta \mathcal{O}_K = (\mathfrak{P}_1 \mathfrak{P}_2^{-1})^\ell\}$$
   together with Northcott finiteness, nonvanishing, monotonicity, and invariance under
   $k$-algebra equivalences.
3. **Landau–Louboutin bounds on $\mathrm{Res}_{s=1}\zeta_K(s)$, $|\mathrm{Cl}_K| R_K$, and
   $|\mathrm{Cl}_K[\ell]|$**: both the sharp logarithmic-power bounds
   $$\mathrm{Res}_{s=1}\zeta_K(s) \ll_{[K:\mathbb{Q}]} (\log |d_K|)^{[K:\mathbb{Q}] - 1}, \qquad
     |\mathrm{Cl}_K[\ell]| \le |\mathrm{Cl}_K| \ll_{[K:\mathbb{Q}]}
       |d_K|^{1/2} (\log |d_K|)^{[K:\mathbb{Q}] - 1}$$
   for $[K : \mathbb{Q}] \ge 2$ and the uniform $\varepsilon$-power envelopes
   $|\mathrm{Cl}_K| R_K \ll_{[K:\mathbb{Q}], \varepsilon} |d_K|^{1/2 + \varepsilon}$ and
   $|\mathrm{Cl}_K[\ell]| \le |\mathrm{Cl}_K|
     \ll_{[K:\mathbb{Q}], \varepsilon} |d_K|^{1/2 + \varepsilon}$
   for all $[K : \mathbb{Q}] \ge 1$ and $\varepsilon > 0$.
4. **Concrete non-vacuity witnesses**: evaluations on $\mathbb{Q}$ (showing
   $(4 / 9 : \mathbb{Q}) \in S_2(\mathbb{Q}, 9)$) and $\mathbb{Q}(\sqrt{-5})$ (showing
   $|\mathrm{Cl}_{\mathbb{Q}(\sqrt{-5})}[2]| = 2$).

## Main declarations

- `Papers.arxiv_2309_07204.classGroupTorsion`,
  `Papers.arxiv_2309_07204.classGroupTorsionCard`,
  `Papers.arxiv_2309_07204.classGroupTorsionCard_mul_quotientCard_eq_classNumber`,
  `Papers.arxiv_2309_07204.classGroupTorsionCard_eq_of_ringEquiv`.
- `Papers.arxiv_2309_07204.relDegOnePowerGenSet`,
  `Papers.arxiv_2309_07204.ne_zero_of_mem_relDegOnePowerGenSet`,
  `Papers.arxiv_2309_07204.finite_relDegOnePowerGenSet`,
  `Papers.arxiv_2309_07204.ncard_relDegOnePowerGenSet_eq_of_algEquiv`.
- `Papers.arxiv_2309_07204.exists_dedekindZeta_residue_le_max_log_pow`,
  `Papers.arxiv_2309_07204.exists_dedekindZeta_residue_le_log_pow_of_two_le_finrank`,
  `Papers.arxiv_2309_07204.exists_classNumber_mul_regulator_le_sqrt_discr_mul_log_pow`,
  `Papers.arxiv_2309_07204.exists_classGroupTorsionCard_le_sqrt_discr_mul_log_pow`,
  `Papers.arxiv_2309_07204.exists_classNumber_mul_regulator_le_discr_rpow`,
  `Papers.arxiv_2309_07204.exists_classGroupTorsionCard_le_discr_rpow`.
- `Papers.arxiv_2309_07204.sqrtNegFive_classGroupTorsionCard_two`,
  `Papers.arxiv_2309_07204.rat_relDegOnePowerGenSet_witness`.

## Source correspondence

- `TorsionV7.tex`:
  - Section 1, `\label{eqn:trivial_minkowski}` (lines 145, 169–171):
    `classGroupTorsion`, `classGroupTorsionCard`,
    `exists_classGroupTorsionCard_le_sqrt_discr_mul_log_pow`,
    `exists_classGroupTorsionCard_le_discr_rpow`.
  - Section 3, `\label{eqn:S_def}` (lines 333–337) and lines 349–353:
    `relDegOnePowerGenSet`, `classGroupTorsionCard_mul_quotientCard_eq_classNumber`,
    `exists_dedekindZeta_residue_le_log_pow_of_two_le_finrank`,
    `exists_classNumber_mul_regulator_le_discr_rpow`.

## Formalization notes

None in the foundational definitions and Landau–Louboutin bounds formalized here.
-/

public section

open Filter Height Ideal IsDedekindDomain Module NumberField NumberField.BrauerSiegel
  NumberField.Hecke NumberField.InfinitePlace NumberField.Units TauCeti.NumberField.Units
open scoped NumberField QuadraticAlgebra nonZeroDivisors

namespace Papers.arxiv_2309_07204

/-! ### 1. Ideal class group $\ell$-torsion subgroup and cardinality -/

section ClassGroupTorsion

/-- The $\ell$-torsion subgroup $\mathrm{Cl}_K[\ell] = \{c \in \mathrm{Cl}_K : c^\ell = 1\}$ of
the ideal class group `ClassGroup (𝓞 K)`. -/
noncomputable def classGroupTorsion (K : Type*) [Field K] (ℓ : ℕ) :
    Subgroup (ClassGroup (𝓞 K)) :=
  (powMonoidHom ℓ : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).ker

/-- Defining equation for `classGroupTorsion`. -/
theorem classGroupTorsion_def (K : Type*) [Field K] (ℓ : ℕ) :
    classGroupTorsion K ℓ = (powMonoidHom ℓ : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).ker := by
  rw [classGroupTorsion]

/-- An ideal class `c` belongs to `classGroupTorsion K ℓ` if and only if `c ^ ℓ = 1`. -/
@[simp, grind =]
theorem mem_classGroupTorsion_iff {K : Type*} [Field K] {ℓ : ℕ} {c : ClassGroup (𝓞 K)} :
    c ∈ classGroupTorsion K ℓ ↔ c ^ ℓ = 1 := by
  rw [classGroupTorsion_def]
  exact MonoidHom.mem_ker

/-- For `ℓ = 0`, every ideal class satisfies `c ^ 0 = 1`. -/
@[simp]
theorem classGroupTorsion_zero (K : Type*) [Field K] : classGroupTorsion K 0 = ⊤ := by
  ext c; simp

/-- For `ℓ = 1`, only the trivial ideal class satisfies `c ^ 1 = 1`. -/
@[simp]
theorem classGroupTorsion_one (K : Type*) [Field K] : classGroupTorsion K 1 = ⊥ := by
  ext c; simp

/-- Cardinality $|\mathrm{Cl}_K[\ell]|$ of the $\ell$-torsion subgroup of `ClassGroup (𝓞 K)`. -/
noncomputable def classGroupTorsionCard (K : Type*) [Field K] (ℓ : ℕ) : ℕ :=
  Nat.card (classGroupTorsion K ℓ)

/-- Defining equation for `classGroupTorsionCard`. -/
theorem classGroupTorsionCard_def (K : Type*) [Field K] (ℓ : ℕ) :
    classGroupTorsionCard K ℓ = Nat.card (classGroupTorsion K ℓ) := by
  rw [classGroupTorsionCard]

/-- `|\mathrm{Cl}_K[\ell]|` is strictly positive since the identity class lies in
`classGroupTorsion K ℓ`. -/
theorem classGroupTorsionCard_pos (K : Type*) [Field K] [NumberField K] (ℓ : ℕ) :
    0 < classGroupTorsionCard K ℓ := by
  rw [classGroupTorsionCard_def]
  exact Nat.card_pos

/-- `1 ≤ |\mathrm{Cl}_K[\ell]|` for every number field `K` and exponent `ℓ`. -/
theorem one_le_classGroupTorsionCard (K : Type*) [Field K] [NumberField K] (ℓ : ℕ) :
    1 ≤ classGroupTorsionCard K ℓ :=
  classGroupTorsionCard_pos K ℓ

/-- Lagrange index identity $|\mathrm{Cl}_K[\ell]| \cdot [\mathrm{Cl}_K : \mathrm{Cl}_K[\ell]] =
|\mathrm{Cl}_K|$. -/
theorem classGroupTorsionCard_mul_index_eq_classNumber (K : Type*) [Field K] [NumberField K]
    (ℓ : ℕ) :
    classGroupTorsionCard K ℓ * (classGroupTorsion K ℓ).index = NumberField.classNumber K := by
  rw [classGroupTorsionCard_def, Subgroup.card_mul_index, NumberField.classNumber,
    Nat.card_eq_fintype_card]

/-- Quotient cardinality form of Lagrange's theorem for $A := \mathrm{Cl}_K / \mathrm{Cl}_K[\ell]$:
$|\mathrm{Cl}_K[\ell]| \cdot |A| = |\mathrm{Cl}_K|$. -/
theorem classGroupTorsionCard_mul_quotientCard_eq_classNumber (K : Type*) [Field K]
    [NumberField K] (ℓ : ℕ) :
    classGroupTorsionCard K ℓ * Nat.card (ClassGroup (𝓞 K) ⧸ classGroupTorsion K ℓ) =
      NumberField.classNumber K := by
  rw [← Subgroup.index, classGroupTorsionCard_mul_index_eq_classNumber]

/-- `|\mathrm{Cl}_K[\ell]|` divides `NumberField.classNumber K`. -/
theorem classGroupTorsionCard_dvd_classNumber (K : Type*) [Field K] [NumberField K] (ℓ : ℕ) :
    classGroupTorsionCard K ℓ ∣ NumberField.classNumber K :=
  ⟨(classGroupTorsion K ℓ).index, (classGroupTorsionCard_mul_index_eq_classNumber K ℓ).symm⟩

/-- `|\mathrm{Cl}_K[\ell]| ≤ |\mathrm{Cl}_K|` for every number field `K` and exponent `ℓ`. -/
theorem classGroupTorsionCard_le_classNumber (K : Type*) [Field K] [NumberField K] (ℓ : ℕ) :
    classGroupTorsionCard K ℓ ≤ NumberField.classNumber K :=
  Nat.le_of_dvd (NumberField.classNumber_pos K) (classGroupTorsionCard_dvd_classNumber K ℓ)

/-- At `ℓ = 0`, `classGroupTorsionCard K 0 = NumberField.classNumber K`. -/
@[simp]
theorem classGroupTorsionCard_zero (K : Type*) [Field K] [NumberField K] :
    classGroupTorsionCard K 0 = NumberField.classNumber K := by
  rw [classGroupTorsionCard_def, classGroupTorsion_zero, Subgroup.card_top,
    NumberField.classNumber, Nat.card_eq_fintype_card]

/-- At `ℓ = 1`, `classGroupTorsionCard K 1 = 1`. -/
@[simp]
theorem classGroupTorsionCard_one (K : Type*) [Field K] :
    classGroupTorsionCard K 1 = 1 := by
  rw [classGroupTorsionCard_def, classGroupTorsion_one, Subgroup.card_bot]

/-- When `NumberField.classNumber K = 1`, every $\ell$-torsion count equals `1`. -/
theorem classGroupTorsionCard_eq_one_of_classNumber_eq_one {K : Type*} [Field K] [NumberField K]
    (h : NumberField.classNumber K = 1) (ℓ : ℕ) :
    classGroupTorsionCard K ℓ = 1 :=
  Nat.le_antisymm ((classGroupTorsionCard_le_classNumber K ℓ).trans_eq h)
    (one_le_classGroupTorsionCard K ℓ)

/-- Ring-isomorphic fields have equal $\ell$-torsion class group cardinalities. -/
theorem classGroupTorsionCard_eq_of_ringEquiv {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) (ℓ : ℕ) :
    classGroupTorsionCard K ℓ = classGroupTorsionCard L ℓ := by
  rw [classGroupTorsionCard_def, classGroupTorsionCard_def]
  let eCl : ClassGroup (𝓞 K) ≃* ClassGroup (𝓞 L) := e.classGroupEquiv
  refine Nat.card_congr
    { toFun := fun c ↦ ⟨eCl c.1, ?_⟩
      invFun := fun d ↦ ⟨eCl.symm d.1, ?_⟩
      left_inv := fun c ↦ Subtype.ext (eCl.symm_apply_apply c.1)
      right_inv := fun d ↦ Subtype.ext (eCl.apply_symm_apply d.1) }
  · rw [mem_classGroupTorsion_iff, ← map_pow, mem_classGroupTorsion_iff.mp c.2, map_one]
  · rw [mem_classGroupTorsion_iff, ← map_pow, mem_classGroupTorsion_iff.mp d.2, map_one]

end ClassGroupTorsion

/-! ### 2. Bounded-height $\ell$-th power prime-quotient generators $S_\ell(K, Z)$ -/

section RelDegOnePowerGenSet

/-- The set $S_\ell(K, Z)$ (`\label{eqn:S_def}`) of elements $\beta \in K$ of multiplicative Weil
height $H_K(\beta) \le Z$ admitting distinct relative degree-one primes
$\mathfrak{P}_1, \mathfrak{P}_2 \in \mathcal{P}_{K/k}^{(1)}$ such that
$\beta \mathcal{O}_K = (\mathfrak{P}_1 \mathfrak{P}_2^{-1})^\ell$. -/
def relDegOnePowerGenSet (k K : Type*) [Field k] [Field K] [NumberField K] [Algebra k K]
    (ℓ : ℕ) (Z : ℝ) : Set K :=
  {β : K | Height.mulHeight₁ β ≤ Z ∧
    ∃ 𝔓₁ ∈ NumberField.relDegOnePrimeSet k K,
      ∃ 𝔓₂ ∈ NumberField.relDegOnePrimeSet k K,
        𝔓₁ ≠ 𝔓₂ ∧
        FractionalIdeal.spanSingleton (𝓞 K)⁰ β =
          ((𝔓₁.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
            (𝔓₂.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹) ^ ℓ}

/-- Defining equation for `relDegOnePowerGenSet`. -/
theorem relDegOnePowerGenSet_def (k K : Type*) [Field k] [Field K] [NumberField K] [Algebra k K]
    (ℓ : ℕ) (Z : ℝ) :
    relDegOnePowerGenSet k K ℓ Z =
      {β : K | Height.mulHeight₁ β ≤ Z ∧
        ∃ 𝔓₁ ∈ NumberField.relDegOnePrimeSet k K,
          ∃ 𝔓₂ ∈ NumberField.relDegOnePrimeSet k K,
            𝔓₁ ≠ 𝔓₂ ∧
            FractionalIdeal.spanSingleton (𝓞 K)⁰ β =
              ((𝔓₁.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
                (𝔓₂.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹) ^ ℓ} := by
  rw [relDegOnePowerGenSet]

/-- Membership characterization for `relDegOnePowerGenSet`. -/
@[simp, grind =]
theorem mem_relDegOnePowerGenSet_iff {k K : Type*} [Field k] [Field K] [NumberField K]
    [Algebra k K] {ℓ : ℕ} {Z : ℝ} {β : K} :
    β ∈ relDegOnePowerGenSet k K ℓ Z ↔
      Height.mulHeight₁ β ≤ Z ∧
      ∃ 𝔓₁ ∈ NumberField.relDegOnePrimeSet k K,
        ∃ 𝔓₂ ∈ NumberField.relDegOnePrimeSet k K,
          𝔓₁ ≠ 𝔓₂ ∧
          FractionalIdeal.spanSingleton (𝓞 K)⁰ β =
            ((𝔓₁.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
              (𝔓₂.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹) ^ ℓ := by
  rw [relDegOnePowerGenSet_def]; rfl

/-- Every element of `relDegOnePowerGenSet k K ℓ Z` has multiplicative Weil height at most `Z`. -/
theorem mulHeight₁_le_of_mem_relDegOnePowerGenSet {k K : Type*} [Field k] [Field K]
    [NumberField K] [Algebra k K] {ℓ : ℕ} {Z : ℝ} {β : K}
    (hβ : β ∈ relDegOnePowerGenSet k K ℓ Z) :
    Height.mulHeight₁ β ≤ Z :=
  (mem_relDegOnePowerGenSet_iff.mp hβ).1

/-- Every element of `relDegOnePowerGenSet k K ℓ Z` is nonzero, because a power of a product of
nonzero fractional ideals cannot be the zero fractional ideal. -/
theorem ne_zero_of_mem_relDegOnePowerGenSet {k K : Type*} [Field k] [Field K]
    [NumberField K] [Algebra k K] {ℓ : ℕ} {Z : ℝ} {β : K}
    (hβ : β ∈ relDegOnePowerGenSet k K ℓ Z) :
    β ≠ 0 := by
  obtain ⟨-, 𝔓₁, -, 𝔓₂, -, -, hspan⟩ := mem_relDegOnePowerGenSet_iff.mp hβ
  rintro rfl
  rw [map_zero] at hspan
  have h1 : (𝔓₁.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr 𝔓₁.ne_bot
  have h2 : ((𝔓₂.asIdeal : FractionalIdeal (𝓞 K)⁰ K))⁻¹ ≠ 0 :=
    inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr 𝔓₂.ne_bot)
  exact pow_ne_zero ℓ (mul_ne_zero h1 h2) hspan.symm

/-- When `Z < 1`, `relDegOnePowerGenSet k K ℓ Z` is empty since `1 ≤ Height.mulHeight₁ β`. -/
theorem eq_empty_relDegOnePowerGenSet_of_lt_one {k K : Type*} [Field k] [Field K]
    [NumberField K] [Algebra k K] (ℓ : ℕ) {Z : ℝ} (hZ : Z < 1) :
    relDegOnePowerGenSet k K ℓ Z = ∅ := by
  ext β
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hβ
  linarith [Height.one_le_mulHeight₁ β, mulHeight₁_le_of_mem_relDegOnePowerGenSet hβ]

/-- Monotonicity of `relDegOnePowerGenSet` in the height cutoff `Z`. -/
theorem relDegOnePowerGenSet_mono {k K : Type*} [Field k] [Field K] [NumberField K]
    [Algebra k K] (ℓ : ℕ) {Z₁ Z₂ : ℝ} (hZ : Z₁ ≤ Z₂) :
    relDegOnePowerGenSet k K ℓ Z₁ ⊆ relDegOnePowerGenSet k K ℓ Z₂ := fun _ hβ ↦ by
  obtain ⟨hH, hex⟩ := mem_relDegOnePowerGenSet_iff.mp hβ
  exact mem_relDegOnePowerGenSet_iff.mpr ⟨hH.trans hZ, hex⟩

/-- **Northcott finiteness of $S_\ell(K, Z)$**: `relDegOnePowerGenSet k K ℓ Z` is finite for every
number field `K`, exponent `ℓ`, and real bound `Z`. -/
theorem finite_relDegOnePowerGenSet (k K : Type*) [Field k] [Field K] [NumberField K]
    [Algebra k K] (ℓ : ℕ) (Z : ℝ) :
    (relDegOnePowerGenSet k K ℓ Z).Finite :=
  (NumberField.finite_setOfPred_mulHeight₁_le K Z).subset
    fun _ hβ ↦ mulHeight₁_le_of_mem_relDegOnePowerGenSet hβ

/-- `k`-algebra equivalences preserve membership in `relDegOnePowerGenSet` and hence its
cardinality. -/
theorem ncard_relDegOnePowerGenSet_eq_of_algEquiv {k K L : Type*} [Field k] [Field K]
    [NumberField K] [Algebra k K] [Field L] [NumberField L] [Algebra k L]
    (e : K ≃ₐ[k] L) (ℓ : ℕ) (Z : ℝ) :
    (relDegOnePowerGenSet k K ℓ Z).ncard = (relDegOnePowerGenSet k L ℓ Z).ncard := by
  let fO : 𝓞 K ≃+* 𝓞 L := RingOfIntegers.mapRingEquiv e.toRingEquiv
  let eO : 𝓞 K ≃ₐ[𝓞 k] 𝓞 L :=
    { fO with
      commutes' := fun x ↦ by
        apply RingOfIntegers.ext
        change e ((algebraMap (𝓞 k) (𝓞 K) x : 𝓞 K) : K) =
          ((algebraMap (𝓞 k) (𝓞 L) x : 𝓞 L) : L)
        have hK : ((algebraMap (𝓞 k) (𝓞 K) x : 𝓞 K) : K) = algebraMap k K (x : k) := rfl
        have hL : ((algebraMap (𝓞 k) (𝓞 L) x : 𝓞 L) : L) = algebraMap k L (x : k) := rfl
        rw [hK, hL]
        exact e.commutes (x : k) }
  let eP : HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 L) :=
    { toFun := fun v ↦ ⟨Ideal.map fO.toRingHom v.asIdeal, Ideal.map_isPrime_of_equiv fO,
        fun h ↦ v.ne_bot (by
          simpa [Ideal.map_map] using congrArg (Ideal.map fO.symm.toRingHom) h)⟩
      invFun := fun w ↦ ⟨Ideal.map fO.symm.toRingHom w.asIdeal,
        Ideal.map_isPrime_of_equiv fO.symm,
        fun h ↦ w.ne_bot (by
          simpa [Ideal.map_map] using congrArg (Ideal.map fO.toRingHom) h)⟩
      left_inv := fun _ ↦ HeightOneSpectrum.ext (by simp [Ideal.map_map])
      right_inv := fun _ ↦ HeightOneSpectrum.ext (by simp [Ideal.map_map]) }
  have hrel : ∀ v : HeightOneSpectrum (𝓞 K),
      eP v ∈ NumberField.relDegOnePrimeSet k L ↔ v ∈ NumberField.relDegOnePrimeSet k K := by
    intro v
    rw [NumberField.mem_relDegOnePrimeSet_iff, NumberField.mem_relDegOnePrimeSet_iff]
    let p := v.asIdeal.under (𝓞 k)
    have hmap_eq : (eP v).asIdeal = Ideal.map eO v.asIdeal := rfl
    have hlo_map : ((eP v).asIdeal).LiesOver p := by
      refine ⟨?_⟩
      rw [hmap_eq]
      change p = Ideal.comap (algebraMap (𝓞 k) (𝓞 L)) (Ideal.map eO v.asIdeal)
      have hcomp : algebraMap (𝓞 k) (𝓞 L) = eO.toAlgHom.toRingHom.comp (algebraMap (𝓞 k) (𝓞 K)) :=
        eO.toAlgHom.comp_algebraMap.symm
      rw [hcomp, ← Ideal.comap_comap]
      have hbij : Ideal.comap eO.toAlgHom.toRingHom (Ideal.map eO v.asIdeal) = v.asIdeal :=
        Ideal.comap_map_of_bijective eO eO.bijective
      rw [hbij]
    have hram : (eP v).asIdeal.ramificationIdx (𝓞 k) = v.asIdeal.ramificationIdx (𝓞 k) := by
      have hvZ : v.asIdeal.under ℤ ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot v.ne_bot
      obtain ⟨m, hm_mem, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hvZ
      have hm_p : (m : 𝓞 k) ∈ p := by
        change algebraMap (𝓞 k) (𝓞 K) (m : 𝓞 k) ∈ v.asIdeal
        simpa using hm_mem
      have hpK : p.map (algebraMap (𝓞 k) (𝓞 K)) ≠ ⊥ := by
        intro hbot
        have hmK : (m : 𝓞 K) ∈ p.map (algebraMap (𝓞 k) (𝓞 K)) := by
          simpa using Ideal.mem_map_of_mem (algebraMap (𝓞 k) (𝓞 K)) hm_p
        rw [hbot, Submodule.mem_bot, Int.cast_eq_zero] at hmK
        exact hm0 hmK
      have hpL : p.map (algebraMap (𝓞 k) (𝓞 L)) ≠ ⊥ := by
        intro hbot
        have hmL : (m : 𝓞 L) ∈ p.map (algebraMap (𝓞 k) (𝓞 L)) := by
          simpa using Ideal.mem_map_of_mem (algebraMap (𝓞 k) (𝓞 L)) hm_p
        rw [hbot, Submodule.mem_bot, Int.cast_eq_zero] at hmL
        exact hm0 hmL
      rw [← Ideal.ramificationIdx'_eq_ramificationIdx' p (eP v).asIdeal hpL,
        ← Ideal.ramificationIdx'_eq_ramificationIdx' p v.asIdeal hpK,
        hmap_eq, Ideal.ramificationIdx'_map_eq p v.asIdeal eO]
    have hinert : (eP v).asIdeal.inertiaDeg (𝓞 k) = v.asIdeal.inertiaDeg (𝓞 k) := by
      let := Localization.AtPrime.algebraOfLiesOver p v.asIdeal
      let := Localization.AtPrime.algebraOfLiesOver p (eP v).asIdeal
      rw [Ideal.inertiaDeg_eq p (eP v).asIdeal, Ideal.inertiaDeg_eq p v.asIdeal]
      have hcomap_symm : (eP v).asIdeal = Ideal.comap eO.symm v.asIdeal := by
        rw [hmap_eq]
        exact (Ideal.comap_symm fO).symm
      let eRes := Ideal.residueFieldAlgEquiv' p (eP v).asIdeal v.asIdeal eO.symm hcomap_symm
      exact eRes.toLinearEquiv.finrank_eq
    rw [hram, hinert]
  let eF : FractionalIdeal (𝓞 K)⁰ K ≃+* FractionalIdeal (𝓞 L)⁰ L :=
    FractionalIdeal.ringEquivOfRingEquiv K L fO
  have hcoe : ∀ I : Ideal (𝓞 K),
      eF (I : FractionalIdeal (𝓞 K)⁰ K) =
        (Ideal.map fO.toRingHom I : FractionalIdeal (𝓞 L)⁰ L) :=
    FractionalIdeal.ringEquivOfRingEquiv_coeIdeal K L fO
  have hspan : ∀ x : K,
      eF (FractionalIdeal.spanSingleton (𝓞 K)⁰ x) =
        FractionalIdeal.spanSingleton (𝓞 L)⁰ (e x) := by
    intro x
    let : RingHomInvPair (fO : 𝓞 K →+* 𝓞 L) (fO.symm : 𝓞 L →+* 𝓞 K) :=
      RingHomInvPair.of_ringEquiv fO
    let : RingHomInvPair (fO.symm : 𝓞 L →+* 𝓞 K) (fO : 𝓞 K →+* 𝓞 L) :=
      RingHomInvPair.of_ringEquiv fO.symm
    ext y
    have hfe : IsFractionRing.ringEquivOfRingEquiv (K := K) (L := L) fO = e.toRingEquiv :=
      RingOfIntegers.ringEquivOfRingEquiv_mapRingEquiv e.toRingEquiv
    erw [FractionalIdeal.ringEquivOfRingEquiv_apply]
    change y ∈ Submodule.map
        (IsFractionRing.semilinearEquivOfRingEquiv K L fO).toLinearMap
          (FractionalIdeal.spanSingleton (𝓞 K)⁰ x).val ↔
      y ∈ FractionalIdeal.spanSingleton (𝓞 L)⁰ (e x)
    rw [Submodule.mem_map, FractionalIdeal.mem_spanSingleton (S := (𝓞 L)⁰)]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton (S := (𝓞 K)⁰)).mp hz
      refine ⟨fO r, ?_⟩
      have hsemi : (IsFractionRing.semilinearEquivOfRingEquiv K L fO).toLinearMap (r • x) =
          IsFractionRing.ringEquivOfRingEquiv (K := K) (L := L) fO (r • x) := by
        erw [LinearEquiv.coe_toLinearMap, IsFractionRing.semilinearEquivOfRingEquiv_apply,
          IsFractionRing.ringEquivOfRingEquiv_apply]
      rw [hsemi, hfe]
      change (fO r : L) * e x = e ((r : K) * x)
      rw [map_mul]
      congr 1
    · rintro ⟨s, rfl⟩
      refine ⟨(fO.symm s : 𝓞 K) • x,
        (FractionalIdeal.mem_spanSingleton (S := (𝓞 K)⁰)).mpr ⟨fO.symm s, rfl⟩, ?_⟩
      have hsemi :
          (IsFractionRing.semilinearEquivOfRingEquiv K L fO).toLinearMap
            ((fO.symm s : 𝓞 K) • x) =
          IsFractionRing.ringEquivOfRingEquiv (K := K) (L := L) fO ((fO.symm s : 𝓞 K) • x) := by
        erw [LinearEquiv.coe_toLinearMap, IsFractionRing.semilinearEquivOfRingEquiv_apply,
          IsFractionRing.ringEquivOfRingEquiv_apply]
      rw [hsemi, hfe]
      change e (((fO.symm s : 𝓞 K) : K) * x) = (s : L) * e x
      rw [map_mul]
      congr 1
      have hsymm : e ((fO.symm s : 𝓞 K) : K) = ((fO (fO.symm s) : 𝓞 L) : L) :=
        (RingOfIntegers.mapRingEquiv_apply e.toRingEquiv (fO.symm s)).symm
      rw [hsymm, fO.apply_symm_apply]
  have himg : e '' relDegOnePowerGenSet k K ℓ Z = relDegOnePowerGenSet k L ℓ Z := by
    ext γ
    constructor
    · rintro ⟨β, hβ_mem, rfl⟩
      obtain ⟨hH, 𝔓₁, h𝔓₁, 𝔓₂, h𝔓₂, hne, hβ⟩ := mem_relDegOnePowerGenSet_iff.mp hβ_mem
      refine mem_relDegOnePowerGenSet_iff.mpr ⟨?_, eP 𝔓₁, (hrel 𝔓₁).mpr h𝔓₁,
        eP 𝔓₂, (hrel 𝔓₂).mpr h𝔓₂, fun h ↦ hne (eP.injective h), ?_⟩
      · have hHe : Height.mulHeight₁ (e β) = Height.mulHeight₁ β :=
          NumberField.mulHeight₁_ringEquiv e.toRingEquiv β
        rwa [hHe]
      · have hmap := congrArg eF hβ
        rwa [hspan, map_pow, map_mul, map_inv₀, hcoe 𝔓₁.asIdeal, hcoe 𝔓₂.asIdeal] at hmap
    · intro hγ_mem
      obtain ⟨hH, 𝔔₁, h𝔔₁, 𝔔₂, h𝔔₂, hne, hγ⟩ := mem_relDegOnePowerGenSet_iff.mp hγ_mem
      refine ⟨e.symm γ, mem_relDegOnePowerGenSet_iff.mpr ⟨?_, eP.symm 𝔔₁, ?_, eP.symm 𝔔₂, ?_,
        fun h ↦ hne (eP.symm.injective h), ?_⟩, e.apply_symm_apply γ⟩
      · have hHe : Height.mulHeight₁ (e.symm γ) = Height.mulHeight₁ γ :=
          NumberField.mulHeight₁_ringEquiv e.symm.toRingEquiv γ
        rwa [hHe]
      · have h1 := hrel (eP.symm 𝔔₁)
        rw [eP.apply_symm_apply] at h1
        exact h1.mp h𝔔₁
      · have h2 := hrel (eP.symm 𝔔₂)
        rw [eP.apply_symm_apply] at h2
        exact h2.mp h𝔔₂
      · apply eF.injective
        rw [hspan, e.apply_symm_apply, hγ, map_pow, map_mul, map_inv₀,
          hcoe (eP.symm 𝔔₁).asIdeal, hcoe (eP.symm 𝔔₂).asIdeal]
        have heP1 : Ideal.map fO.toRingHom (eP.symm 𝔔₁).asIdeal = 𝔔₁.asIdeal :=
          congrArg HeightOneSpectrum.asIdeal (eP.apply_symm_apply 𝔔₁)
        have heP2 : Ideal.map fO.toRingHom (eP.symm 𝔔₂).asIdeal = 𝔔₂.asIdeal :=
          congrArg HeightOneSpectrum.asIdeal (eP.apply_symm_apply 𝔔₂)
        rw [heP1, heP2]
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

end RelDegOnePowerGenSet

/-! ### 3. Landau–Louboutin bounds on $\mathrm{Res}_{s=1}\zeta_K(s)$, $|\mathrm{Cl}_K| R_K$,
and $|\mathrm{Cl}_K[\ell]|$ -/

section LandauLouboutin

/-- Auxiliary dominance bound: `(max 1 (log B)) ^ k ≤ M * B ^ ε` on `B ≥ 1` for every `ε > 0`. -/
private lemma exists_max_log_pow_le_rpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M > (0 : ℝ), ∀ {B : ℝ}, 1 ≤ B → (max 1 (Real.log B)) ^ k ≤ M * B ^ ε := by
  rcases k.eq_zero_or_pos with rfl | hk
  · refine ⟨1, one_pos, fun {B} hB ↦ ?_⟩
    rw [pow_zero, one_mul]
    exact Real.one_le_rpow hB hε.le
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    let η : ℝ := ε / (k : ℝ)
    have hη : 0 < η := div_pos hε hk_pos
    let κ : ℝ := max 1 η⁻¹
    have hκ : 0 < κ := lt_of_lt_of_le one_pos (le_max_left 1 η⁻¹)
    refine ⟨κ ^ k, pow_pos hκ k, fun {B} hB ↦ ?_⟩
    have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
    have hexp : Real.log B * η + 1 ≤ B ^ η := by
      rw [Real.rpow_def_of_pos hBpos]
      exact Real.add_one_le_exp (Real.log B * η)
    have hbase : max 1 (Real.log B) ≤ κ * B ^ η := by
      refine max_le ?_ ?_
      · exact one_le_mul_of_one_le_of_one_le (le_max_left 1 η⁻¹)
          (Real.one_le_rpow hB hη.le)
      · have hlog_nn : 0 ≤ Real.log B := Real.log_nonneg hB
        calc Real.log B
            = η⁻¹ * (Real.log B * η) := by field_simp [hη.ne']
          _ ≤ κ * (Real.log B * η + 1) :=
              mul_le_mul (le_max_right 1 η⁻¹) (by linarith) (mul_nonneg hlog_nn hη.le) hκ.le
          _ ≤ κ * B ^ η := mul_le_mul_of_nonneg_left hexp hκ.le
    calc (max 1 (Real.log B)) ^ k
        ≤ (κ * B ^ η) ^ k := pow_le_pow_left₀ (by positivity) hbase k
      _ = κ ^ k * (B ^ η) ^ k := mul_pow κ (B ^ η) k
      _ = κ ^ k * B ^ ε := by
          rw [← Real.rpow_natCast (B ^ η) k, ← Real.rpow_mul hBpos.le,
            div_mul_cancel₀ ε hk_pos.ne']

/-- **Louboutin–Landau residue bound with exponent `[K : ℚ] - 1`**: for every degree `D : ℕ`,
there exists `C > 0` depending only on `D` such that every number field `K` of degree
`Module.finrank ℚ K = D` satisfies
`dedekindZeta_residue K ≤ C * (max 1 (Real.log |(discr K : ℝ)|)) ^ (D - 1)`. -/
theorem exists_dedekindZeta_residue_le_max_log_pow (D : ℕ) :
    ∃ C > (0 : ℝ), ∀ (K : Type*) [Field K] [NumberField K],
      Module.finrank ℚ K = D →
      dedekindZeta_residue K ≤ C * (max 1 (Real.log |(discr K : ℝ)|)) ^ (D - 1) := by
  have hgamma_cont : ∀ {t : ℝ}, 0 < t → ContinuousAt Real.Gamma t := fun {t} ht ↦ by
    have hC : ContinuousAt (fun x : ℝ ↦ (Complex.Gamma (x : ℂ)).re) t :=
      Complex.continuous_re.continuousAt.comp
        ((Complex.differentiableAt_Gamma (t : ℂ) fun m hm ↦ by
          have hre := congrArg Complex.re hm
          simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
          have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          linarith).continuousAt.comp Complex.continuous_ofReal.continuousAt)
    refine hC.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.Gamma_ofReal, Complex.ofReal_re]
  have hcontR :
      ContinuousOn (fun x : ℝ ↦ Real.pi ^ (-x / 2) * Real.Gamma (x / 2)) (Set.Icc 1 2) := by
    intro x hx
    have h1 : ContinuousAt (fun t : ℝ ↦ Real.pi ^ (-t / 2)) x :=
      continuousAt_const.rpow (continuousAt_id.neg.div_const 2) (Or.inl Real.pi_pos.ne')
    have h2 : ContinuousAt (fun t : ℝ ↦ Real.Gamma (t / 2)) x :=
      (hgamma_cont (by linarith [hx.1])).comp (continuousAt_id.div_const 2)
    exact (h1.mul h2).continuousWithinAt
  have hcontC : ContinuousOn
      (fun x : ℝ ↦ Real.pi * (2 * (2 * Real.pi) ^ (-x) * Real.Gamma x)) (Set.Icc 1 2) := by
    intro x hx
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h1 : ContinuousAt (fun t : ℝ ↦ (2 * Real.pi) ^ (-t)) x :=
      continuousAt_const.rpow continuousAt_id.neg (Or.inl h2pi)
    have h2 : ContinuousAt Real.Gamma x := hgamma_cont (by linarith [hx.1])
    exact (continuousAt_const.mul ((continuousAt_const.mul h1).mul h2)).continuousWithinAt
  obtain ⟨MR, hMR⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontR
  obtain ⟨MC, hMC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontC
  let M₁ : ℝ := max 1 (max MR MC)
  have hM₁_one : 1 ≤ M₁ := le_max_left _ _
  have hMR_le : MR ≤ M₁ := (le_max_left MR MC).trans (le_max_right 1 _)
  have hMC_le : MC ≤ M₁ := (le_max_right MR MC).trans (le_max_right 1 _)
  let C : ℝ := 4 * Real.exp (1 / 2) * M₁ ^ D * (2 : ℝ) ^ (D - 1)
  refine ⟨C, by positivity, fun K _ _ hD ↦ ?_⟩
  subst hD
  set L : ℝ := max 1 (Real.log |(discr K : ℝ)|)
  have hL1 : 1 ≤ L := le_max_left _ _
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  set α : ℝ := 1 / L
  have hα : 0 < α := one_div_pos.mpr hLpos
  have hα1 : α ≤ 1 := div_le_one_of_le₀ hL1 hLpos.le
  have hσ : 1 < 1 + α := by linarith
  have hσ_mem : 1 + α ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hD_nat_pos : 1 ≤ (discr K).natAbs :=
    Nat.succ_le_of_lt (Int.natAbs_pos.mpr (discr_ne_zero K))
  have hD_eq : ((discr K).natAbs : ℝ) = |(discr K : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hD_one : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← hD_eq]
    exact_mod_cast hD_nat_pos
  have hD_pos : (0 : ℝ) < ((discr K).natAbs : ℝ) := by linarith
  have hpoles : (2 * zetaKernelConst K) / (α * (1 + α)) ≤
      (completedDedekindZeta K ((1 + α : ℝ) : ℂ)).re := by
    have hadd :=
      congrArg Complex.re (completedDedekindZeta_eq_add_poles (K := K) ((1 + α : ℝ) : ℂ))
    have h0 := (completedDedekindZeta₀_real_nonneg (K := K) (1 + α)).2
    have hdiv1 : ((2 * (zetaKernelConst K : ℂ)) / ((1 + α : ℝ) : ℂ)).re =
        2 * zetaKernelConst K / (1 + α) := by
      have : (2 * (zetaKernelConst K : ℂ)) / ((1 + α : ℝ) : ℂ) =
          (((2 * zetaKernelConst K / (1 + α) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    have hdiv2 : ((2 * (zetaKernelConst K : ℂ)) / (((1 + α : ℝ) : ℂ) - 1)).re =
        2 * zetaKernelConst K / α := by
      have : (2 * (zetaKernelConst K : ℂ)) / (((1 + α : ℝ) : ℂ) - 1) =
          (((2 * zetaKernelConst K / α : ℝ) : ℝ) : ℂ) := by
        have hsub : ((1 + α : ℝ) : ℂ) - 1 = (α : ℂ) := by push_cast; ring
        rw [hsub]; push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [Complex.add_re, Complex.sub_re, hdiv1, hdiv2] at hadd
    have halg : 2 * zetaKernelConst K / (α * (1 + α)) =
        -(2 * zetaKernelConst K / (1 + α)) + 2 * zetaKernelConst K / α := by
      field_simp [hα.ne', (show (1 + α : ℝ) ≠ 0 by linarith)]
      ring
    linarith
  have hres_eq : dedekindZeta_residue K =
      2 * zetaKernelConst K * Real.pi ^ nrComplexPlaces K /
        Real.sqrt ((discr K).natAbs : ℝ) := by
    rw [two_mul_zetaKernelConst_mul_pi_pow]
    field_simp [(Real.sqrt_pos.mpr hD_pos).ne']
  have hreal_eq : (completedDedekindZeta K ((1 + α : ℝ) : ℂ)).re =
      ((discr K).natAbs : ℝ) ^ ((1 + α) / 2) *
        (Real.pi ^ (-(1 + α) / 2) * Real.Gamma ((1 + α) / 2)) ^ nrRealPlaces K *
        (2 * (2 * Real.pi) ^ (-(1 + α)) * Real.Gamma (1 + α)) ^ nrComplexPlaces K *
        (dedekindZeta K ((1 + α : ℝ) : ℂ)).re := by
    have hs : 1 < ((1 + α : ℝ) : ℂ).re := by simpa using hσ
    have hζ := dedekindZeta_real_ge_one (K := K) hσ
    have hζeq : dedekindZeta K ((1 + α : ℝ) : ℂ) =
        (((dedekindZeta K ((1 + α : ℝ) : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext rfl (by rw [Complex.ofReal_im]; exact hζ.1)
    have hDpow : (((discr K).natAbs : ℝ) : ℂ) ^ (((1 + α : ℝ) : ℂ) / 2) =
        ((((discr K).natAbs : ℝ) ^ ((1 + α) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hD_pos.le]; push_cast; rfl
    have hGR_eq : Complex.Gammaℝ ((1 + α : ℝ) : ℂ) =
        ((Real.pi ^ (-(1 + α) / 2) * Real.Gamma ((1 + α) / 2) : ℝ) : ℂ) := by
      rw [Complex.Gammaℝ_def, Complex.ofReal_mul, Complex.ofReal_cpow Real.pi_pos.le,
        ← Complex.Gamma_ofReal]
      congr 2 <;> push_cast <;> ring
    have hGC_eq : Complex.Gammaℂ ((1 + α : ℝ) : ℂ) =
        ((2 * (2 * Real.pi) ^ (-(1 + α)) * Real.Gamma (1 + α) : ℝ) : ℂ) := by
      rw [Complex.Gammaℂ_def, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ← Complex.Gamma_ofReal]
      push_cast; rfl
    rw [completedDedekindZeta_eq_of_one_lt_re hs, hDpow, hGR_eq, hGC_eq, hζeq]
    norm_cast
  have hGR_pos : 0 ≤ Real.pi ^ (-(1 + α) / 2) * Real.Gamma ((1 + α) / 2) :=
    mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.Gamma_pos_of_pos (by linarith)).le
  have hGC_pos : 0 ≤ Real.pi * (2 * (2 * Real.pi) ^ (-(1 + α)) * Real.Gamma (1 + α)) :=
    mul_nonneg Real.pi_pos.le (mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg (by positivity) _)) (Real.Gamma_pos_of_pos (by linarith)).le)
  have hGR_le : Real.pi ^ (-(1 + α) / 2) * Real.Gamma ((1 + α) / 2) ≤ M₁ := by
    have hb := hMR (1 + α) hσ_mem
    rw [Real.norm_of_nonneg hGR_pos] at hb
    exact hb.trans hMR_le
  have hGC_le : Real.pi * (2 * (2 * Real.pi) ^ (-(1 + α)) * Real.Gamma (1 + α)) ≤ M₁ := by
    have hb := hMC (1 + α) hσ_mem
    rw [Real.norm_of_nonneg hGC_pos] at hb
    exact hb.trans hMC_le
  have hζ_le : (dedekindZeta K ((1 + α : ℝ) : ℂ)).re ≤ (2 / α) ^ Module.finrank ℚ K := by
    calc (dedekindZeta K ((1 + α : ℝ) : ℂ)).re
        ≤ (riemannZeta ((1 + α : ℝ) : ℂ)).re ^ Module.finrank ℚ K :=
          dedekindZeta_real_le_riemannZeta_pow hσ
      _ ≤ (1 + 1 / α) ^ Module.finrank ℚ K :=
          pow_le_pow_left₀ (riemannZeta_real_pos hσ).2.le (riemannZeta_real_le hα) _
      _ ≤ (2 / α) ^ Module.finrank ℚ K := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have : 1 ≤ 1 / α := (one_le_div hα).mpr hα1
          linarith [show (2 : ℝ) / α = 1 / α + 1 / α by ring]
  have hD_ratio : ((discr K).natAbs : ℝ) ^ ((1 + α) / 2) /
      Real.sqrt ((discr K).natAbs : ℝ) = ((discr K).natAbs : ℝ) ^ (α / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hD_pos]
    congr 1; ring
  have hD_alpha : ((discr K).natAbs : ℝ) ^ (α / 2) ≤ Real.exp (1 / 2) := by
    rw [hD_eq, Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hD_one)]
    refine Real.exp_le_exp.mpr ?_
    have hlog_le : Real.log |(discr K : ℝ)| ≤ L := le_max_right _ _
    have hmul : Real.log |(discr K : ℝ)| * α ≤ 1 := by
      dsimp [α]
      rw [mul_one_div]
      exact div_le_one_of_le₀ hlog_le hLpos.le
    linarith
  have hrank : nrRealPlaces K + nrComplexPlaces K ≤ Module.finrank ℚ K := by
    have h := card_add_two_mul_card_eq_rank K
    omega
  have hfin_pos : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hcancel : α * (1 + α) * (2 / α) ^ Module.finrank ℚ K ≤
      4 * (2 * L) ^ (Module.finrank ℚ K - 1) := by
    have hsplit : Module.finrank ℚ K = (Module.finrank ℚ K - 1) + 1 :=
      (Nat.sub_add_cancel hfin_pos).symm
    have h2α : 2 / α = 2 * L := by
      dsimp [α]
      field_simp [hLpos.ne']
    rw [hsplit, pow_succ, h2α]
    have hprod : α * (1 + α) * ((2 * L) ^ (Module.finrank ℚ K - 1) * (2 * L)) =
        (2 * (1 + α)) * (2 * L) ^ (Module.finrank ℚ K - 1) := by
      have hαL : α * L = 1 := one_div_mul_cancel hLpos.ne'
      calc α * (1 + α) * ((2 * L) ^ (Module.finrank ℚ K - 1) * (2 * L))
          = 2 * (α * L) * (1 + α) * (2 * L) ^ (Module.finrank ℚ K - 1) := by ring
        _ = (2 * (1 + α)) * (2 * L) ^ (Module.finrank ℚ K - 1) := by rw [hαL]; ring
    rw [hprod]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hscale : 0 < α * (1 + α) * Real.pi ^ nrComplexPlaces K /
      Real.sqrt ((discr K).natAbs : ℝ) := by
    have hsq := Real.sqrt_pos.mpr hD_pos
    positivity
  calc dedekindZeta_residue K
      = (2 * zetaKernelConst K / (α * (1 + α))) *
          (α * (1 + α) * Real.pi ^ nrComplexPlaces K / Real.sqrt ((discr K).natAbs : ℝ)) := by
        rw [hres_eq]
        field_simp [hα.ne', (show (1 + α : ℝ) ≠ 0 by linarith),
          (Real.sqrt_pos.mpr hD_pos).ne']
    _ ≤ (completedDedekindZeta K ((1 + α : ℝ) : ℂ)).re *
          (α * (1 + α) * Real.pi ^ nrComplexPlaces K / Real.sqrt ((discr K).natAbs : ℝ)) :=
        mul_le_mul_of_nonneg_right hpoles hscale.le
    _ = ((discr K).natAbs : ℝ) ^ (α / 2) *
          ((Real.pi ^ (-(1 + α) / 2) * Real.Gamma ((1 + α) / 2)) ^ nrRealPlaces K *
          (Real.pi * (2 * (2 * Real.pi) ^ (-(1 + α)) * Real.Gamma (1 + α))) ^ nrComplexPlaces K) *
          (α * (1 + α) * (dedekindZeta K ((1 + α : ℝ) : ℂ)).re) := by
        rw [hreal_eq, ← hD_ratio, mul_pow]
        ring
    _ ≤ Real.exp (1 / 2) * (M₁ ^ nrRealPlaces K * M₁ ^ nrComplexPlaces K) *
          (α * (1 + α) * (2 / α) ^ Module.finrank ℚ K) := by
        have h1 : (Real.pi ^ (-(1 + α) / 2) * Real.Gamma ((1 + α) / 2)) ^ nrRealPlaces K ≤
            M₁ ^ nrRealPlaces K := pow_le_pow_left₀ hGR_pos hGR_le _
        have h2 : (Real.pi * (2 * (2 * Real.pi) ^ (-(1 + α)) * Real.Gamma (1 + α))) ^
            nrComplexPlaces K ≤ M₁ ^ nrComplexPlaces K := pow_le_pow_left₀ hGC_pos hGC_le _
        have h4 : α * (1 + α) * (dedekindZeta K ((1 + α : ℝ) : ℂ)).re ≤
            α * (1 + α) * (2 / α) ^ Module.finrank ℚ K :=
          mul_le_mul_of_nonneg_left hζ_le (by positivity)
        have h12 : (Real.pi ^ (-(1 + α) / 2) * Real.Gamma ((1 + α) / 2)) ^ nrRealPlaces K *
            (Real.pi * (2 * (2 * Real.pi) ^ (-(1 + α)) * Real.Gamma (1 + α))) ^ nrComplexPlaces K ≤
            M₁ ^ nrRealPlaces K * M₁ ^ nrComplexPlaces K :=
          mul_le_mul h1 h2 (pow_nonneg hGC_pos _) (pow_nonneg (by positivity) _)
        have h3 : (0 : ℝ) ≤ (dedekindZeta K ((1 + α : ℝ) : ℂ)).re :=
          le_trans zero_le_one (dedekindZeta_real_ge_one (K := K) hσ).2
        exact mul_le_mul
          (mul_le_mul hD_alpha h12 (mul_nonneg (pow_nonneg hGR_pos _) (pow_nonneg hGC_pos _))
            (Real.exp_pos _).le)
          h4 (by positivity) (by positivity)
    _ ≤ Real.exp (1 / 2) * M₁ ^ Module.finrank ℚ K *
          (4 * (2 * L) ^ (Module.finrank ℚ K - 1)) := by
        rw [← pow_add]
        have hpow : M₁ ^ (nrRealPlaces K + nrComplexPlaces K) ≤ M₁ ^ Module.finrank ℚ K :=
          pow_le_pow_right₀ hM₁_one hrank
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le)
          hcancel (by positivity) (by positivity)
    _ = C * L ^ (Module.finrank ℚ K - 1) := by
        dsimp [C]
        rw [mul_pow]
        ring

/-- **Louboutin's bound
`\mathrm{Res}_{s=1}\zeta_K(s) \ll_{[K:\mathbb{Q}]} (\log D_K)^{[K:\mathbb{Q}]-1}`**
(cited on line 353 of `TorsionV7.tex`): for every degree `D ≥ 2`, there exists `C > 0` depending
only on `D` such that every number field `K` of degree `D` satisfies
`dedekindZeta_residue K ≤ C * (Real.log |(discr K : ℝ)|) ^ (D - 1)`. -/
theorem exists_dedekindZeta_residue_le_log_pow_of_two_le_finrank {D : ℕ} (hD : 2 ≤ D) :
    ∃ C > (0 : ℝ), ∀ (K : Type*) [Field K] [NumberField K],
      Module.finrank ℚ K = D →
      dedekindZeta_residue K ≤ C * (Real.log |(discr K : ℝ)|) ^ (D - 1) := by
  obtain ⟨C, hC, hres⟩ := exists_dedekindZeta_residue_le_max_log_pow D
  refine ⟨C, hC, fun K _ _ hfin ↦ ?_⟩
  have hfK : 1 < Module.finrank ℚ K := by omega
  have hgt : (2 : ℤ) < |NumberField.discr K| := NumberField.abs_discr_gt_two hfK
  have h3 : (3 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    exact_mod_cast (show (3 : ℤ) ≤ |NumberField.discr K| by omega)
  have hexp3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog1 : 1 ≤ Real.log |(NumberField.discr K : ℝ)| :=
    ((Real.lt_log_iff_exp_lt (by linarith)).mpr (lt_of_lt_of_le hexp3 h3)).le
  rw [← max_eq_right hlog1]
  exact hres K hfin

/-- **Class-number-regulator upper bound with logarithmic power**: for every `D ≥ 2`, there exists
`C > 0` depending only on `D` such that every number field `K` of degree `D` satisfies
`(classNumber K : ℝ) * Units.regulator K ≤ C * |(discr K : ℝ)| ^ (1 / 2) *
  (Real.log |(discr K : ℝ)|) ^ (D - 1)`. -/
theorem exists_classNumber_mul_regulator_le_sqrt_discr_mul_log_pow {D : ℕ} (hD : 2 ≤ D) :
    ∃ C > (0 : ℝ), ∀ (K : Type*) [Field K] [NumberField K],
      Module.finrank ℚ K = D →
      (NumberField.classNumber K : ℝ) * Units.regulator K ≤
        C * |(discr K : ℝ)| ^ ((1 : ℝ) / 2) * (Real.log |(discr K : ℝ)|) ^ (D - 1) := by
  obtain ⟨C₀, hC₀, hres⟩ := exists_dedekindZeta_residue_le_log_pow_of_two_le_finrank hD
  refine ⟨2 * (D : ℝ) ^ 2 * C₀, by positivity, fun K _ _ hfin ↦ ?_⟩
  have hreg_pos : 0 < Units.regulator K := Units.regulator_pos K
  have hc_one : (1 : ℝ) ≤ (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K := by
    refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) ?_
    exact one_le_pow₀ (by linarith [Real.pi_gt_three])
  have hc_pos : 0 < (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K :=
    lt_of_lt_of_le zero_lt_one hc_one
  have hw : (Units.torsionOrder K : ℝ) ≤ 2 * (D : ℝ) ^ 2 := by
    rw [← hfin]
    exact_mod_cast PaperLib.NumberField.Units.torsionOrder_le_two_mul_finrank_sq K
  have hsq : Real.sqrt |(discr K : ℝ)| = |(discr K : ℝ)| ^ ((1 : ℝ) / 2) :=
    Real.sqrt_eq_rpow |(discr K : ℝ)|
  have hprod : (NumberField.classNumber K : ℝ) * Units.regulator K =
      (Units.torsionOrder K : ℝ) * Real.sqrt |(discr K : ℝ)| * dedekindZeta_residue K /
        ((2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K) := by
    rw [PaperLib.NumberField.classNumber_eq_of_dedekindZeta_residue K]
    field_simp [hc_pos.ne', hreg_pos.ne']
  rw [hprod]
  calc (Units.torsionOrder K : ℝ) * Real.sqrt |(discr K : ℝ)| * dedekindZeta_residue K /
          ((2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K)
      ≤ (Units.torsionOrder K : ℝ) * Real.sqrt |(discr K : ℝ)| * dedekindZeta_residue K :=
        div_le_self (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
          (dedekindZeta_residue_pos K).le) hc_one
    _ ≤ (2 * (D : ℝ) ^ 2) * |(discr K : ℝ)| ^ ((1 : ℝ) / 2) *
          (C₀ * (Real.log |(discr K : ℝ)|) ^ (D - 1)) := by
        rw [← hsq]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg _)) (hres K hfin)
          (dedekindZeta_residue_pos K).le (by positivity)
    _ = 2 * (D : ℝ) ^ 2 * C₀ * |(discr K : ℝ)| ^ ((1 : ℝ) / 2) *
          (Real.log |(discr K : ℝ)|) ^ (D - 1) := by ring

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
    change Fintype.card (InfinitePlace K) - 1 < D + 1; omega
  calc rmin
      ≤ regulatorLowerBound D (Units.rank K) :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hrank_le, rfl⟩)
    _ = regulatorLowerBound (Module.finrank ℚ K) (Units.rank K) := by rw [hfin]
    _ ≤ Units.regulator K := regulatorLowerBound_le_regulator K

/-- **Landau's class-number and $\ell$-torsion bound `\label{eqn:trivial_minkowski}` (log-power
form)**: for every `D ≥ 2`, there exists `C > 0` depending only on `D` such that every number
field `K` of degree `D` and every `ℓ : ℕ` satisfy
`classGroupTorsionCard K ℓ ≤ classNumber K ≤ C * |d_K| ^ (1 / 2) * (log |d_K|) ^ (D - 1)`. -/
theorem exists_classGroupTorsionCard_le_sqrt_discr_mul_log_pow {D : ℕ} (hD : 2 ≤ D) :
    ∃ C > (0 : ℝ), ∀ (K : Type*) [Field K] [NumberField K] (ℓ : ℕ),
      Module.finrank ℚ K = D →
      (classGroupTorsionCard K ℓ : ℝ) ≤ (NumberField.classNumber K : ℝ) ∧
      (NumberField.classNumber K : ℝ) ≤
        C * |(discr K : ℝ)| ^ ((1 : ℝ) / 2) * (Real.log |(discr K : ℝ)|) ^ (D - 1) := by
  obtain ⟨C₀, hC₀, hclreg⟩ := exists_classNumber_mul_regulator_le_sqrt_discr_mul_log_pow hD
  obtain ⟨rmin, hrmin_pos, hrmin⟩ := exists_uniform_regulator_lower_bound D
  refine ⟨C₀ / rmin, div_pos hC₀ hrmin_pos, fun K _ _ ℓ hfin ↦
    ⟨by exact_mod_cast classGroupTorsionCard_le_classNumber K ℓ, ?_⟩⟩
  have hle : (NumberField.classNumber K : ℝ) * rmin ≤
      C₀ * |(discr K : ℝ)| ^ ((1 : ℝ) / 2) * (Real.log |(discr K : ℝ)|) ^ (D - 1) :=
    (mul_le_mul_of_nonneg_left (hrmin K hfin) (Nat.cast_nonneg _)).trans (hclreg K hfin)
  exact ((le_div_iff₀ hrmin_pos).mpr hle).trans_eq (by ring)

/-- **Uniform $\varepsilon$-power class-number-regulator bound** (Section 3, lines 350–352
of `TorsionV7.tex`): for every degree `D : ℕ` and every `ε > 0`, there exists `C > 0` depending
only on `D` and `ε` such that every number field `K` of degree `D` and every `ℓ : ℕ` satisfy
`classGroupTorsionCard K ℓ * Nat.card (ClassGroup (𝓞 K) ⧸ classGroupTorsion K ℓ) * regulator K =
  classNumber K * regulator K ≤ C * |d_K| ^ (1 / 2 + ε)`. -/
theorem exists_classNumber_mul_regulator_le_discr_rpow (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (K : Type*) [Field K] [NumberField K] (ℓ : ℕ),
      Module.finrank ℚ K = D →
      (classGroupTorsionCard K ℓ : ℝ) *
          (Nat.card (ClassGroup (𝓞 K) ⧸ classGroupTorsion K ℓ) : ℝ) * Units.regulator K =
        (NumberField.classNumber K : ℝ) * Units.regulator K ∧
      (NumberField.classNumber K : ℝ) * Units.regulator K ≤
        C * |(discr K : ℝ)| ^ ((1 : ℝ) / 2 + ε) := by
  obtain ⟨C₀, hC₀, hres⟩ := exists_dedekindZeta_residue_le_max_log_pow D
  obtain ⟨M, hM, hlog⟩ := exists_max_log_pow_le_rpow (D - 1) hε
  refine ⟨2 * ((D : ℝ) ^ 2 + 1) * C₀ * M, by positivity, fun K _ _ ℓ hfin ↦ ⟨?_, ?_⟩⟩
  · have hl := classGroupTorsionCard_mul_quotientCard_eq_classNumber K ℓ
    exact_mod_cast congrArg (fun n : ℕ ↦ (n : ℝ) * Units.regulator K) hl
  · have hreg_pos : 0 < Units.regulator K := Units.regulator_pos K
    have hc_one : (1 : ℝ) ≤ (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (one_le_pow₀ (by linarith [Real.pi_gt_three]))
    have hc_pos : 0 < (2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K :=
      lt_of_lt_of_le zero_lt_one hc_one
    have hw : (Units.torsionOrder K : ℝ) ≤ 2 * ((D : ℝ) ^ 2 + 1) := by
      have hw0 : (Units.torsionOrder K : ℝ) ≤ 2 * (D : ℝ) ^ 2 := by
        rw [← hfin]; exact_mod_cast PaperLib.NumberField.Units.torsionOrder_le_two_mul_finrank_sq K
      linarith
    have hD_one : (1 : ℝ) ≤ |(discr K : ℝ)| := by
      have hpos : 1 ≤ (discr K).natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr (discr_ne_zero K))
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]; exact_mod_cast hpos
    have hD_pos : 0 < |(discr K : ℝ)| := lt_of_lt_of_le zero_lt_one hD_one
    have hsq : Real.sqrt |(discr K : ℝ)| = |(discr K : ℝ)| ^ ((1 : ℝ) / 2) :=
      Real.sqrt_eq_rpow |(discr K : ℝ)|
    have hprod : (NumberField.classNumber K : ℝ) * Units.regulator K =
        (Units.torsionOrder K : ℝ) * Real.sqrt |(discr K : ℝ)| * dedekindZeta_residue K /
          ((2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K) := by
      rw [PaperLib.NumberField.classNumber_eq_of_dedekindZeta_residue K]
      field_simp [hc_pos.ne', hreg_pos.ne']
    rw [hprod]
    calc (Units.torsionOrder K : ℝ) * Real.sqrt |(discr K : ℝ)| * dedekindZeta_residue K /
            ((2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K)
        ≤ (Units.torsionOrder K : ℝ) * Real.sqrt |(discr K : ℝ)| * dedekindZeta_residue K :=
          div_le_self (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
            (dedekindZeta_residue_pos K).le) hc_one
      _ ≤ (2 * ((D : ℝ) ^ 2 + 1)) * |(discr K : ℝ)| ^ ((1 : ℝ) / 2) *
            (C₀ * (M * |(discr K : ℝ)| ^ ε)) := by
          rw [← hsq]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg _))
            ((hres K hfin).trans (mul_le_mul_of_nonneg_left (hlog hD_one) hC₀.le))
            (dedekindZeta_residue_pos K).le (by positivity)
      _ = 2 * ((D : ℝ) ^ 2 + 1) * C₀ * M *
            (|(discr K : ℝ)| ^ ((1 : ℝ) / 2) * |(discr K : ℝ)| ^ ε) := by ring
      _ = 2 * ((D : ℝ) ^ 2 + 1) * C₀ * M * |(discr K : ℝ)| ^ ((1 : ℝ) / 2 + ε) := by
          rw [← Real.rpow_add hD_pos]

/-- **Landau's $\varepsilon$-power class-number and $\ell$-torsion bound
`\label{eqn:trivial_minkowski}`**: for every degree `D : ℕ` and every `ε > 0`, there exists
`C > 0` depending only on `D` and `ε` such that every number field `K` of degree `D` and every
`ℓ : ℕ` satisfy
`classGroupTorsionCard K ℓ ≤ classNumber K ≤ C * |d_K| ^ (1 / 2 + ε)`. -/
theorem exists_classGroupTorsionCard_le_discr_rpow (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (K : Type*) [Field K] [NumberField K] (ℓ : ℕ),
      Module.finrank ℚ K = D →
      (classGroupTorsionCard K ℓ : ℝ) ≤ (NumberField.classNumber K : ℝ) ∧
      (NumberField.classNumber K : ℝ) ≤ C * |(discr K : ℝ)| ^ ((1 : ℝ) / 2 + ε) := by
  obtain ⟨C₀, hC₀, hclreg⟩ := exists_classNumber_mul_regulator_le_discr_rpow D hε
  obtain ⟨rmin, hrmin_pos, hrmin⟩ := exists_uniform_regulator_lower_bound D
  refine ⟨C₀ / rmin, div_pos hC₀ hrmin_pos, fun K _ _ ℓ hfin ↦
    ⟨by exact_mod_cast classGroupTorsionCard_le_classNumber K ℓ, ?_⟩⟩
  have hle : (NumberField.classNumber K : ℝ) * rmin ≤
      C₀ * |(discr K : ℝ)| ^ ((1 : ℝ) / 2 + ε) :=
    (mul_le_mul_of_nonneg_left (hrmin K hfin) (Nat.cast_nonneg _)).trans (hclreg K ℓ hfin).2
  exact ((le_div_iff₀ hrmin_pos).mpr hle).trans_eq (by ring)

end LandauLouboutin

/-! ### 4. Concrete `[Nontrivial]` witnesses on `ℚ(√-5)` and `ℚ` -/

section Witnesses

/-- Non-vacuity witness on `ℚ(√-5)`: the `2`-torsion class group has cardinality `2 > 1`. -/
theorem sqrtNegFive_classGroupTorsionCard_two :
    Nontrivial (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) ∧
      classGroupTorsionCard (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) 2 = 2 := by
  let K := QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0
  have hcl : NumberField.classNumber K = 2 := TauCeti.NumberField.SqrtNegFive.classNumber_eq_two
  have htop : classGroupTorsion K 2 = ⊤ := by
    ext c
    simp only [mem_classGroupTorsion_iff, Subgroup.mem_top, iff_true]
    have hcard : Fintype.card (ClassGroup (𝓞 K)) = 2 := hcl
    rw [← hcard]
    exact pow_card_eq_one
  refine ⟨inferInstance, ?_⟩
  rw [classGroupTorsionCard_def, htop, Subgroup.card_top, ← hcl,
    NumberField.classNumber, Nat.card_eq_fintype_card]

/-- Non-vacuity witness on `ℚ`: `(4 / 9 : ℚ) ∈ relDegOnePowerGenSet ℚ ℚ 2 9` with distinct
primes `(2)` and `(3)`, and `classGroupTorsionCard ℚ 2 = 1`. -/
theorem rat_relDegOnePowerGenSet_witness :
    Nontrivial ℚ ∧
      classGroupTorsionCard ℚ 2 = 1 ∧
      (4 / 9 : ℚ) ∈ relDegOnePowerGenSet ℚ ℚ 2 9 := by
  refine ⟨inferInstance, classGroupTorsionCard_eq_one_of_classNumber_eq_one Rat.classNumber_eq 2,
    ?_⟩
  rw [mem_relDegOnePowerGenSet_iff]
  refine ⟨?_, ?_⟩
  · have h49 : Height.mulHeight₁ (4 / 9 : ℚ) = 9 := by
      have hdiv : (4 / 9 : ℚ) = ((4 : ℤ) : ℚ) / ((9 : ℤ) : ℚ) := by norm_num
      have hcop : IsCoprime (4 : ℤ) (9 : ℤ) := by decide
      rw [hdiv, Rat.mulHeight₁_intCast_div_of_isCoprime hcop]
      norm_num
    linarith
  · let eZ : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
    have h2Z : (Ideal.span {(2 : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
    have h3Z : (Ideal.span {(3 : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by decide : (3 : ℤ) ≠ 0)).mpr Int.prime_three
    have h2p : (Ideal.span {(2 : 𝓞 ℚ)}).IsPrime := by
      have hmap : Ideal.span {(2 : 𝓞 ℚ)} = Ideal.map eZ.symm.toRingHom (Ideal.span {(2 : ℤ)}) := by
        simp [Ideal.map_span]
      rw [hmap]
      exact Ideal.map_isPrime_of_equiv eZ.symm
    have h3p : (Ideal.span {(3 : 𝓞 ℚ)}).IsPrime := by
      have hmap : Ideal.span {(3 : 𝓞 ℚ)} = Ideal.map eZ.symm.toRingHom (Ideal.span {(3 : ℤ)}) := by
        simp [Ideal.map_span]
      rw [hmap]
      exact Ideal.map_isPrime_of_equiv eZ.symm
    have h20 : Ideal.span {(2 : 𝓞 ℚ)} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; norm_num
    have h30 : Ideal.span {(3 : 𝓞 ℚ)} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; norm_num
    let 𝔓₁ : HeightOneSpectrum (𝓞 ℚ) := ⟨Ideal.span {(2 : 𝓞 ℚ)}, h2p, h20⟩
    let 𝔓₂ : HeightOneSpectrum (𝓞 ℚ) := ⟨Ideal.span {(3 : 𝓞 ℚ)}, h3p, h30⟩
    have hne : 𝔓₁ ≠ 𝔓₂ := by
      intro h
      have hmem : (2 : 𝓞 ℚ) ∈ Ideal.span {(3 : 𝓞 ℚ)} := by
        have heq := congrArg HeightOneSpectrum.asIdeal h
        dsimp [𝔓₁, 𝔓₂] at heq
        rw [← heq]
        exact Ideal.subset_span (Set.mem_singleton _)
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
      have hqZ : (2 : ℤ) = 3 * eZ q := by
        have hmap := congrArg eZ hq
        rwa [map_ofNat, map_mul, map_ofNat] at hmap
      omega
    refine ⟨𝔓₁, by simp [NumberField.relDegOnePrimeSet_self],
      𝔓₂, by simp [NumberField.relDegOnePrimeSet_self], hne, ?_⟩
    have hc1 : (𝔓₁.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
        FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (2 : ℚ) := by
      dsimp [𝔓₁]
      rw [FractionalIdeal.coeIdeal_span_singleton, map_ofNat]
    have hc2 : (𝔓₂.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
        FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (3 : ℚ) := by
      dsimp [𝔓₂]
      rw [FractionalIdeal.coeIdeal_span_singleton, map_ofNat]
    rw [hc1, hc2, FractionalIdeal.spanSingleton_inv, ← map_mul, ← map_pow]
    congr 1
    norm_num

end Witnesses

end Papers.arxiv_2309_07204

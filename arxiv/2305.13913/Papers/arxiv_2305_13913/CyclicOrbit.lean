module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Li, Hongwei Liu, Sihem Mesnager,
   "Constructions of Constant Dimension Subspace Codes", arXiv:2305.13913 (v1),
   https://arxiv.org/abs/2305.13913. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import PaperLib.InformationTheory.Coding.ConstantDimCode
public import PaperLib.InformationTheory.Coding.SubspaceCode

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Cyclic Subspace Codes and Stabilizer Subfields

This module formalizes the foundational definitions of Section 1 and Proposition 2.1 of Li, Liu,
and Mesnager (`arXiv:2305.13913v1`), building directly on
`SubspaceCode` and `IntermediateField.frobeniusPow`:

1. **Cyclic shifts, orbits, and minimum subspace distance**:
   `cyclicShift`, `cyclicOrbit`, `IsCyclicSubspaceCode`, and `HasMinSubspaceDist` (minimum
   subspace distance with attainment).
2. **Stabilizer subfields and orbit cardinality**:
   `stabilizerSubfield F K U` is the largest intermediate field `E : IntermediateField F K` over
   which `U` is linear, and `E` is that largest subfield if and only if
   `|\mathrm{orb}(U)| = (q^n - 1) / (q^d - 1)` where `d = [E : F]`.

## Main declarations

* `Papers.arxiv_2305_13913.cyclicShift`, `Papers.arxiv_2305_13913.cyclicOrbit`,
  `Papers.arxiv_2305_13913.IsCyclicSubspaceCode`,
  `Papers.arxiv_2305_13913.HasMinSubspaceDist`: cyclic subspace code definitions.
* `Papers.arxiv_2305_13913.stabilizerSubfield`,
  `Papers.arxiv_2305_13913.card_cyclicOrbit_mul_sub_one_eq`,
  `Papers.arxiv_2305_13913.card_cyclicOrbit_eq_iff_isLargestSubfieldLinear`:
  stabilizer intermediate field and Proposition 2.1.

## Source correspondence

* `main.tex` (`arXiv:2305.13913v1`):
  * Section 1 (`lines 82–92`): `cyclicShift`, `cyclicOrbit`, `IsCyclicSubspaceCode`,
    `HasMinSubspaceDist`.
  * `\label{prop2.1}`: `stabilizerSubfield`, `card_cyclicOrbit_mul_sub_one_eq`,
    `card_cyclicOrbit_eq_iff_isLargestSubfieldLinear`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_13913

section CyclicDefinitions

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The cyclic shift $\alpha U = \{\alpha u \mid u \in U\}$ of an $F$-subspace $U \le K$ by
$\alpha \in K$. -/
def cyclicShift (α : K) (U : Submodule F K) : Submodule F K :=
  U.map (Algebra.lmul F K α)

/-- Definitional unfolding of `cyclicShift`. -/
lemma cyclicShift_def (α : K) (U : Submodule F K) :
    cyclicShift α U = U.map (Algebra.lmul F K α) := rfl

/-- Membership in `cyclicShift α U`. -/
@[simp, grind =] lemma mem_cyclicShift {α : K} {U : Submodule F K} {x : K} :
    x ∈ cyclicShift α U ↔ ∃ u ∈ U, α * u = x := by
  simp [cyclicShift_def]

/-- Membership in `cyclicShift (α : K) U` for a unit `α : Kˣ`. -/
lemma mem_cyclicShift_units {α : Kˣ} {U : Submodule F K} {x : K} :
    x ∈ cyclicShift (α : K) U ↔ (α⁻¹ : K) * x ∈ U := by
  rw [mem_cyclicShift]
  refine ⟨?_, fun hx ↦ ⟨(α⁻¹ : K) * x, hx, by simp⟩⟩
  rintro ⟨u, hu, rfl⟩
  simpa using hu

/-- Cyclic shift by `1` is the identity. -/
@[simp] lemma cyclicShift_one (U : Submodule F K) : cyclicShift (1 : K) U = U := by
  ext x; simp

/-- Composition of cyclic shifts. -/
lemma cyclicShift_mul (α β : K) (U : Submodule F K) :
    cyclicShift (α * β) U = cyclicShift α (cyclicShift β U) := by
  ext x
  simp only [mem_cyclicShift]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨β * u, ⟨u, hu, rfl⟩, (mul_assoc α β u).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, mul_assoc α β u⟩

/-- Cyclic shift by `α⁻¹` inverts cyclic shift by `α` for `α : Kˣ`. -/
@[simp] lemma cyclicShift_inv_cyclicShift (α : Kˣ) (U : Submodule F K) :
    cyclicShift (α⁻¹ : K) (cyclicShift (α : K) U) = U := by
  rw [← cyclicShift_mul, inv_mul_cancel₀ (Units.ne_zero α), cyclicShift_one]

/-- Cyclic shift by `α` inverts cyclic shift by `α⁻¹` for `α : Kˣ`. -/
@[simp] lemma cyclicShift_cyclicShift_inv (α : Kˣ) (U : Submodule F K) :
    cyclicShift (α : K) (cyclicShift (α⁻¹ : K) U) = U := by
  rw [← cyclicShift_mul, mul_inv_cancel₀ (Units.ne_zero α), cyclicShift_one]

/-- Cyclic shift by a nonzero element preserves $F$-dimension. -/
lemma finrank_cyclicShift {α : K} (hα : α ≠ 0) (U : Submodule F K) :
    Module.finrank F ↥(cyclicShift α U) = Module.finrank F U := by
  rw [cyclicShift_def]
  exact (U.equivMapOfInjective (Algebra.lmul F K α)
    (fun x y hxy ↦ mul_left_cancel₀ hα (by simpa using hxy))).finrank_eq.symm

/-- Cyclic shift by a nonzero element preserves Grassmann subspace distance. -/
lemma subspaceDist_cyclicShift {α : K} (hα : α ≠ 0) (U V : Submodule F K) :
    SubspaceCode.subspaceDist (cyclicShift α U) (cyclicShift α V) =
      SubspaceCode.subspaceDist U V := by
  have hinj : Function.Injective (Algebra.lmul F K α) :=
    fun x y hxy ↦ mul_left_cancel₀ hα (by simpa using hxy)
  have hsup : cyclicShift α U ⊔ cyclicShift α V = cyclicShift α (U ⊔ V) := by
    rw [cyclicShift_def, cyclicShift_def, cyclicShift_def, Submodule.map_sup]
  have hinf : cyclicShift α U ⊓ cyclicShift α V = cyclicShift α (U ⊓ V) := by
    rw [cyclicShift_def, cyclicShift_def, cyclicShift_def, Submodule.map_inf _ hinj]
  rw [SubspaceCode.subspaceDist_def, SubspaceCode.subspaceDist_def, hsup, hinf,
    finrank_cyclicShift hα (U ⊔ V), finrank_cyclicShift hα (U ⊓ V)]

/-- Intersection dimension of two shifted subspaces reduces to a single shift:
$\dim_F(\alpha U \cap \beta V) = \dim_F(U \cap (\alpha^{-1}\beta) V)$. -/
lemma finrank_inf_cyclicShift_eq {α β : Kˣ} (U V : Submodule F K) :
    Module.finrank F ↥(cyclicShift (α : K) U ⊓ cyclicShift (β : K) V) =
      Module.finrank F ↥(U ⊓ cyclicShift ((α⁻¹ * β : Kˣ) : K) V) := by
  have h1 : cyclicShift (α⁻¹ : K) (cyclicShift (α : K) U ⊓ cyclicShift (β : K) V) =
      U ⊓ cyclicShift ((α⁻¹ * β : Kˣ) : K) V := by
    ext x
    simp only [Submodule.mem_inf, mem_cyclicShift, Units.val_mul, Units.val_inv_eq_inv_val]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, ⟨⟨u, hu, rfl⟩, ⟨v, hv, hv_eq⟩⟩, rfl⟩
      exact ⟨by simpa [inv_mul_cancel_left₀ (Units.ne_zero α)] using hu,
        v, hv, by rw [mul_assoc, hv_eq, inv_mul_cancel_left₀ (Units.ne_zero α)]⟩
    · rintro ⟨hxU, v, hv, rfl⟩
      refine ⟨(α : K) * ((α : K)⁻¹ * (β : K) * v), ⟨⟨(α : K)⁻¹ * (β : K) * v, ?_, rfl⟩,
        ⟨v, hv, ?_⟩⟩, inv_mul_cancel_left₀ (Units.ne_zero α) _⟩
      · exact hxU
      · rw [mul_assoc, mul_inv_cancel_left₀ (Units.ne_zero α)]
  rw [← h1, finrank_cyclicShift (inv_ne_zero (Units.ne_zero α))]

variable (F K) in
/-- The cyclic orbit $\mathrm{orb}(U) = \{\alpha U \mid \alpha \in K^\times\}$ of an
$F$-subspace $U \le K$. -/
def cyclicOrbit (U : Submodule F K) : Set (Submodule F K) :=
  Set.range fun α : Kˣ ↦ cyclicShift (α : K) U

/-- Definitional unfolding of `cyclicOrbit`. -/
lemma cyclicOrbit_def (U : Submodule F K) :
    cyclicOrbit F K U = Set.range fun α : Kˣ ↦ cyclicShift (α : K) U := rfl

/-- Membership characterization of `cyclicOrbit`. -/
@[simp, grind =] lemma mem_cyclicOrbit_iff {U W : Submodule F K} :
    W ∈ cyclicOrbit F K U ↔ ∃ α : Kˣ, cyclicShift (α : K) U = W := Iff.rfl

/-- Every subspace belongs to its own cyclic orbit. -/
lemma self_mem_cyclicOrbit (U : Submodule F K) : U ∈ cyclicOrbit F K U :=
  ⟨1, cyclicShift_one U⟩

/-- Any element of `cyclicOrbit F K U` generates the same orbit. -/
lemma cyclicOrbit_eq_of_mem {U W : Submodule F K} (hW : W ∈ cyclicOrbit F K U) :
    cyclicOrbit F K W = cyclicOrbit F K U := by
  rcases hW with ⟨α, rfl⟩
  ext Z
  simp only [mem_cyclicOrbit_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨β, rfl⟩
    exact ⟨β * α, by rw [Units.val_mul, cyclicShift_mul]⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨γ * α⁻¹, by push_cast; rw [cyclicShift_mul, cyclicShift_inv_cyclicShift]⟩

/-- Two cyclic orbits are either equal or disjoint. -/
lemma disjoint_cyclicOrbit_of_not_mem {U V : Submodule F K} (h : U ∉ cyclicOrbit F K V) :
    Disjoint (cyclicOrbit F K U) (cyclicOrbit F K V) := by
  rw [Set.disjoint_left]
  intro W hWU hWV
  apply h
  rw [← cyclicOrbit_eq_of_mem hWV, cyclicOrbit_eq_of_mem hWU]
  exact self_mem_cyclicOrbit U

/-- Every subspace in `cyclicOrbit F K U` has the same dimension as `U`. -/
lemma isConstantDimCode_cyclicOrbit {k : ℕ} {U : Submodule F K} (hU : Module.finrank F U = k) :
    SubspaceCode.IsConstantDimCode k (cyclicOrbit F K U) := by
  rintro _ ⟨α, rfl⟩
  rw [finrank_cyclicShift (Units.ne_zero α), hU]

variable (F K) in
/-- A subspace code $\mathcal{C}$ in $K$ is *cyclic* if it is closed under multiplication by all
$\alpha \in K^\times$. -/
def IsCyclicSubspaceCode (C : Set (Submodule F K)) : Prop :=
  ∀ U ∈ C, ∀ α : Kˣ, cyclicShift (α : K) U ∈ C

/-- Definitional unfolding of `IsCyclicSubspaceCode`. -/
lemma isCyclicSubspaceCode_def (C : Set (Submodule F K)) :
    IsCyclicSubspaceCode F K C ↔ ∀ U ∈ C, ∀ α : Kˣ, cyclicShift (α : K) U ∈ C := Iff.rfl

/-- A subspace code is cyclic if and only if it is a union of cyclic orbits. -/
theorem isCyclicSubspaceCode_iff_exists_biUnion_cyclicOrbit (C : Set (Submodule F K)) :
    IsCyclicSubspaceCode F K C ↔ ∃ I : Set (Submodule F K), C = ⋃ U ∈ I, cyclicOrbit F K U := by
  refine ⟨fun hC ↦ ⟨C, ?_⟩, ?_⟩
  · ext W
    simp only [Set.mem_iUnion, mem_cyclicOrbit_iff]
    refine ⟨fun hW ↦ ⟨W, hW, 1, cyclicShift_one W⟩, ?_⟩
    rintro ⟨U, hU, α, rfl⟩
    exact hC U hU α
  · rintro ⟨I, rfl⟩ W hW α
    simp only [Set.mem_iUnion, mem_cyclicOrbit_iff] at hW ⊢
    rcases hW with ⟨U, hU, β, rfl⟩
    exact ⟨U, hU, α * β, by rw [Units.val_mul, cyclicShift_mul]⟩

/-- Any indexed union of cyclic orbits is a cyclic subspace code. -/
lemma isCyclicSubspaceCode_iUnion {ι : Type*} (f : ι → Submodule F K) :
    IsCyclicSubspaceCode F K (⋃ i, cyclicOrbit F K (f i)) := by
  intro W hW α
  simp only [Set.mem_iUnion, mem_cyclicOrbit_iff] at hW ⊢
  rcases hW with ⟨i, β, rfl⟩
  exact ⟨i, α * β, by rw [Units.val_mul, cyclicShift_mul]⟩

/-- A subspace code $\mathcal{C}$ has *exact minimum subspace distance* $d$ if every pair of
distinct codewords has distance at least $d$ and some distinct pair attains distance $d$. -/
def HasMinSubspaceDist (d : ℕ) (C : Set (Submodule F K)) : Prop :=
  SubspaceCode.IsMinDistCode d C ∧
    ∃ U ∈ C, ∃ V ∈ C, U ≠ V ∧ SubspaceCode.subspaceDist U V = d

/-- Definitional unfolding of `HasMinSubspaceDist`. -/
lemma hasMinSubspaceDist_def (d : ℕ) (C : Set (Submodule F K)) :
    HasMinSubspaceDist d C ↔
      SubspaceCode.IsMinDistCode d C ∧
        ∃ U ∈ C, ∃ V ∈ C, U ≠ V ∧ SubspaceCode.subspaceDist U V = d := Iff.rfl

end CyclicDefinitions

section Proposition2_1

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- An $F$-subspace $U \le K$ is linear over an intermediate field
$E : \mathrm{IntermediateField}\; F\; K$ if $E \cdot U \subseteq U$. -/
def IsSubfieldLinear (E : IntermediateField F K) (U : Submodule F K) : Prop :=
  ∀ c ∈ E, ∀ u ∈ U, c * u ∈ U

/-- Definitional unfolding of `IsSubfieldLinear`. -/
lemma isSubfieldLinear_def (E : IntermediateField F K) (U : Submodule F K) :
    IsSubfieldLinear E U ↔ ∀ c ∈ E, ∀ u ∈ U, c * u ∈ U := Iff.rfl

/-- $E$ is the largest intermediate field over which $U$ is linear. -/
def IsLargestSubfieldLinear (E : IntermediateField F K) (U : Submodule F K) : Prop :=
  IsSubfieldLinear E U ∧ ∀ E' : IntermediateField F K, IsSubfieldLinear E' U → E' ≤ E

variable (F K) in
/-- The stabilizer subfield $\{\alpha \in K \mid \alpha U \subseteq U\}$ of an $F$-subspace
$U \le K$ over a finite field extension $K / F$. -/
def stabilizerSubfield [Finite K] (U : Submodule F K) : IntermediateField F K where
  carrier := {α : K | ∀ u ∈ U, α * u ∈ U}
  mul_mem' {α β} hα hβ u hu := by
    rw [mul_assoc]
    exact hα (β * u) (hβ u hu)
  one_mem' u hu := by simpa using hu
  add_mem' {α β} hα hβ u hu := by
    rw [add_mul]
    exact U.add_mem (hα u hu) (hβ u hu)
  zero_mem' u _ := by simp
  algebraMap_mem' r u hu := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact U.smul_mem r hu
  inv_mem' {α} hα u hu := by
    rcases eq_or_ne α 0 with rfl | hα0
    · simp
    · have _ : Finite U := Subtype.finite
      let f : U → U := fun x ↦ ⟨α * x.1, hα x.1 x.2⟩
      have hfinj : Function.Injective f := by
        intro x y hxy
        exact Subtype.ext (mul_left_cancel₀ hα0 (Subtype.ext_iff.mp hxy))
      obtain ⟨v, hv⟩ := Finite.surjective_of_injective hfinj ⟨u, hu⟩
      have hv_eq : α * v.1 = u := Subtype.ext_iff.mp hv
      have hinv : α⁻¹ * u = v.1 := by
        rw [← hv_eq, inv_mul_cancel_left₀ hα0]
      exact hinv ▸ v.2

/-- Membership in `stabilizerSubfield F K U`. -/
@[simp, grind =] lemma mem_stabilizerSubfield [Finite K] {U : Submodule F K} {α : K} :
    α ∈ stabilizerSubfield F K U ↔ ∀ u ∈ U, α * u ∈ U := Iff.rfl

/-- An intermediate field $E$ makes $U$ $E$-linear iff
$E \le \mathrm{stabilizerSubfield}\; F\; K\; U$. -/
lemma isSubfieldLinear_iff_le_stabilizerSubfield [Finite K] (E : IntermediateField F K)
    (U : Submodule F K) :
    IsSubfieldLinear E U ↔ E ≤ stabilizerSubfield F K U := Iff.rfl

/-- `stabilizerSubfield F K U` is the unique largest intermediate field over which $U$ is linear. -/
lemma isLargestSubfieldLinear_iff_eq [Finite K] (E : IntermediateField F K)
    (U : Submodule F K) :
    IsLargestSubfieldLinear E U ↔ E = stabilizerSubfield F K U := by
  refine ⟨fun ⟨hE, hmax⟩ ↦ le_antisymm hE (hmax _ fun _ hc _ hu ↦ hc _ hu), ?_⟩
  rintro rfl
  exact ⟨fun _ hc _ hu ↦ hc _ hu, fun _ hE' ↦ hE'⟩

/-- A unit $\alpha \in K^\times$ fixes $U$ under `cyclicShift` iff
$\alpha \in \mathrm{stabilizerSubfield}\; F\; K\; U$. -/
lemma cyclicShift_eq_self_iff_mem_stabilizerSubfield [Finite K] (U : Submodule F K) (α : Kˣ) :
    cyclicShift (α : K) U = U ↔ (α : K) ∈ stabilizerSubfield F K U := by
  refine ⟨fun h u hu ↦ ?_, fun h ↦ ?_⟩
  · rw [← h]
    exact mem_cyclicShift.mpr ⟨u, hu, rfl⟩
  · refine Submodule.eq_of_le_of_finrank_eq ?_ (finrank_cyclicShift (Units.ne_zero α) U)
    rintro _ ⟨u, hu, rfl⟩
    exact h u hu

/-- **Proposition 2.1 (exact orbit size formula)**: for any $F$-subspace $U \le K$ of a finite
field extension $K / F$ with $q = |F|$, $n = [K : F]$, and
$d_0 = [\mathrm{stabilizerSubfield}\; F\; K\; U : F]$,
$$|\mathrm{orb}(U)| \cdot (q^{d_0} - 1) = q^n - 1.$$ -/
theorem card_cyclicOrbit_mul_sub_one_eq [Finite F] [Finite K] (U : Submodule F K) :
    (cyclicOrbit F K U).ncard *
        (Nat.card F ^ Module.finrank F (stabilizerSubfield F K U) - 1) =
      Nat.card F ^ Module.finrank F K - 1 := by
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite F
  let _ : Fintype Kˣ := Fintype.ofFinite Kˣ
  let _ : DecidableEq Kˣ := Classical.decEq Kˣ
  let S := stabilizerSubfield F K U
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype Sˣ := Fintype.ofFinite Sˣ
  have hfin_orb : (cyclicOrbit F K U).Finite := Set.toFinite _
  let orbFin : Finset (Submodule F K) := hfin_orb.toFinset
  have hmaps : ∀ α ∈ (Finset.univ : Finset Kˣ), cyclicShift (α : K) U ∈ orbFin := by
    intro α _
    exact hfin_orb.mem_toFinset.mpr ⟨α, rfl⟩
  have hcard_K : Fintype.card Kˣ = Nat.card F ^ Module.finrank F K - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units,
      Module.natCard_eq_pow_finrank (K := F) (V := K)]
  have hcard_S : Fintype.card Sˣ = Nat.card F ^ Module.finrank F S - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units,
      Module.natCard_eq_pow_finrank (K := F) (V := S)]
  have hfiber : ∀ W ∈ orbFin,
      ((Finset.univ : Finset Kˣ).filter fun α : Kˣ ↦ cyclicShift (α : K) U = W).card =
        Fintype.card Sˣ := by
    intro W hW
    rcases hfin_orb.mem_toFinset.mp hW with ⟨α₀, rfl⟩
    have heq_set :
        ((Finset.univ : Finset Kˣ).filter fun α : Kˣ ↦
          cyclicShift (α : K) U = cyclicShift (α₀ : K) U) =
          Finset.univ.image (fun u : Sˣ ↦ α₀ * Units.map S.subtype.toMonoidHom u) := by
      ext α
      rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and]
      refine ⟨fun hα ↦ ?_, ?_⟩
      · have hfix : cyclicShift ((α₀⁻¹ * α : Kˣ) : K) U = U := by
          rw [Units.val_mul, cyclicShift_mul, hα, Units.val_inv_eq_inv_val,
            cyclicShift_inv_cyclicShift]
        have hmemS : ((α₀⁻¹ * α : Kˣ) : K) ∈ S :=
          (cyclicShift_eq_self_iff_mem_stabilizerSubfield U (α₀⁻¹ * α)).mp hfix
        have hinvS : (((α₀⁻¹ * α)⁻¹ : Kˣ) : K) ∈ S := by
          rw [Units.val_inv_eq_inv_val]
          exact S.inv_mem hmemS
        let u : Sˣ :=
          ⟨⟨((α₀⁻¹ * α : Kˣ) : K), hmemS⟩,
           ⟨(((α₀⁻¹ * α)⁻¹ : Kˣ) : K), hinvS⟩,
           Subtype.ext (by
             change ((α₀⁻¹ * α : Kˣ) : K) * (((α₀⁻¹ * α)⁻¹ : Kˣ) : K) = 1
             rw [← Units.val_mul, mul_inv_cancel, Units.val_one]),
           Subtype.ext (by
             change (((α₀⁻¹ * α)⁻¹ : Kˣ) : K) * ((α₀⁻¹ * α : Kˣ) : K) = 1
             rw [← Units.val_mul, inv_mul_cancel, Units.val_one])⟩
        refine ⟨u, Units.ext ?_⟩
        change (α₀ : K) * ((α₀⁻¹ * α : Kˣ) : K) = (α : K)
        rw [← Units.val_mul, mul_inv_cancel_left]
      · rintro ⟨u, rfl⟩
        rw [Units.val_mul, cyclicShift_mul]
        have huU : cyclicShift ((Units.map S.subtype.toMonoidHom u : Kˣ) : K) U = U :=
          (cyclicShift_eq_self_iff_mem_stabilizerSubfield U
            (Units.map S.subtype.toMonoidHom u)).mpr u.1.2
        rw [huU]
    rw [heq_set, Finset.card_image_of_injective]
    · simp
    · intro u₁ u₂ hu
      have hu' : (α₀ * Units.map S.subtype.toMonoidHom u₁ : Kˣ) =
          α₀ * Units.map S.subtype.toMonoidHom u₂ := hu
      have hmap := mul_left_cancel hu'
      ext
      exact congrArg (fun x : Kˣ ↦ (x : K)) hmap
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_univ, hcard_K, Finset.sum_const_nat hfiber, hcard_S,
    ← Set.ncard_eq_toFinset_card _ hfin_orb] at hsum
  exact hsum.symm

/-- **Proposition 2.1**: for any $F$-subspace $U \le K$ and intermediate field
$E : \mathrm{IntermediateField}\; F\; K$ of degree $d = [E : F]$, $E$ is the largest intermediate
field over which $U$ is linear if and only if
$$|\mathrm{orb}(U)| = \frac{q^n - 1}{q^d - 1}.$$ -/
theorem card_cyclicOrbit_eq_iff_isLargestSubfieldLinear [Finite F] [Finite K]
    (U : Submodule F K) (E : IntermediateField F K) :
    IsLargestSubfieldLinear E U ↔
      (cyclicOrbit F K U).ncard =
        (Nat.card F ^ Module.finrank F K - 1) / (Nat.card F ^ Module.finrank F E - 1) := by
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite F
  let S := stabilizerSubfield F K U
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hd_pos : 0 < Module.finrank F E := Module.finrank_pos
  have hd0_pos : 0 < Module.finrank F S := Module.finrank_pos
  have hsub_pos : 0 < Nat.card F ^ Module.finrank F E - 1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ hq (Nat.ne_of_gt hd_pos))
  have hsub0_pos : 0 < Nat.card F ^ Module.finrank F S - 1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ hq (Nat.ne_of_gt hd0_pos))
  have horb_eq := card_cyclicOrbit_mul_sub_one_eq U
  rw [isLargestSubfieldLinear_iff_eq]
  refine ⟨?_, ?_⟩
  · rintro rfl
    rw [← horb_eq, Nat.mul_div_cancel _ hsub0_pos]
  · intro hcard
    have hdvd : (Nat.card F ^ Module.finrank F E - 1) ∣
        (Nat.card F ^ Module.finrank F K - 1) := by
      have hdiv_n : Module.finrank F E ∣ Module.finrank F K := by
        have := Module.finrank_mul_finrank F E K
        exact Dvd.intro (Module.finrank E K) this
      exact Nat.pow_sub_one_dvd_pow_sub_one (Nat.card F) hdiv_n
    have hmul : (cyclicOrbit F K U).ncard * (Nat.card F ^ Module.finrank F E - 1) =
        Nat.card F ^ Module.finrank F K - 1 := by
      rw [hcard, Nat.div_mul_cancel hdvd]
    have heq_sub : Nat.card F ^ Module.finrank F E - 1 =
        Nat.card F ^ Module.finrank F S - 1 := by
      have horb_pos : 0 < (cyclicOrbit F K U).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨U, self_mem_cyclicOrbit U⟩
      exact Nat.eq_of_mul_eq_mul_left horb_pos (hmul.trans horb_eq.symm)
    have hpow_eq : Nat.card F ^ Module.finrank F E = Nat.card F ^ Module.finrank F S := by
      have h1 : 1 ≤ Nat.card F ^ Module.finrank F E :=
        Nat.one_le_pow _ _ (Nat.zero_lt_of_lt hq)
      have h2 : 1 ≤ Nat.card F ^ Module.finrank F S :=
        Nat.one_le_pow _ _ (Nat.zero_lt_of_lt hq)
      omega
    have hfin_eq : Module.finrank F E = Module.finrank F S :=
      Nat.pow_right_injective hq hpow_eq
    exact IntermediateField.finrank_injective hfin_eq

end Proposition2_1

end Papers.arxiv_2305_13913

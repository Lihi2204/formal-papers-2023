module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Buican, Rajath Radhakrishnan,
   "Qudit Stabilizer Codes, CFTs, and Topological Surfaces", arXiv:2311.13680 (v1),
   https://arxiv.org/abs/2311.13680v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13680.QuditCodes
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clifford Group, Explicit Generators, Erratum 2, and PEG Reductions

Formalization of Section 5.2 (`Qudit_codes_and_CFTs_arXiv.tex`, lines 1427–1565) and Erratum 2
of Matthew Buican and Rajath Radhakrishnan, *Qudit Stabilizer Codes, CFTs, and Topological
Surfaces* (`arXiv:2311.13680v1`), proved from standard Lean axioms.

- Clifford group `cliffordGroup`, conjugation `cliffordConjMulAut`, symplectic action
  `cliffordSymplecticEquiv`, `CodeEquivalent`, and `codeEquivalent_of_clifford_abelian_eq`.
- Explicit unitary generators: DFT Hadamard `hadamardMatrix`, multiplier `mulMatrix`, quadratic
  phase `phaseMatrix` (via `pauliQuadHalf`), site lifts (`siteHadamard`, `siteMul`, `sitePhase`),
  and two-qudit controlled gate `ctrlUnitary`.
- Erratum 2 (`printedCtrlMatrix` vs `repairedCtrlMatrix`): `det = 0` vs `det = 1` and action check.
- PEG (`pegs_single`) and Generalized PEG (`generalized_peg` and normalized `I^{⊗(n-1)} ⊗ Z`).
-/

public section

namespace Papers.arxiv_2311_13680

open scoped Matrix

/-! ### 1. Clifford group, symplectic action, and code equivalence -/

section CliffordGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unitary Clifford group `cliffordGroup d`: unitaries normalizing `pauliGroup d`. -/
def cliffordGroup (d : ι → ℕ) [∀ i, NeZero (d i)] :
    Subgroup (Matrix.unitaryGroup (QuditBasis d) ℂ) where
  carrier := {U | ∀ g ∈ pauliGroup d, U * g * U⁻¹ ∈ pauliGroup d}
  one_mem' _ hg := by simpa using hg
  mul_mem' hU hV g hg := by simpa [mul_assoc] using hU _ (hV g hg)
  inv_mem' {U} hU h hh := by
    let φ : pauliGroup d → pauliGroup d := fun g ↦ ⟨U * g.1 * U⁻¹, hU g.1 g.2⟩
    have hinj : Function.Injective φ := fun g₁ g₂ heq ↦ Subtype.ext <| by
      simpa [φ, mul_assoc] using congrArg (fun z ↦ U⁻¹ * z * U) (congrArg Subtype.val heq)
    obtain ⟨g, hg⟩ := Finite.surjective_of_injective hinj ⟨h, hh⟩
    have hg' : U * g.1 * U⁻¹ = h := congrArg (fun p : pauliGroup d ↦ p.1) hg
    have hconj : U⁻¹ * h * U = g.1 := by
      rw [← hg']; simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
    rw [inv_inv]; exact hconj ▸ g.2

theorem cliffordGroup_def (d : ι → ℕ) [∀ i, NeZero (d i)] :
    (cliffordGroup d : Set (Matrix.unitaryGroup (QuditBasis d) ℂ)) =
      {U | ∀ g ∈ pauliGroup d, U * g * U⁻¹ ∈ pauliGroup d} := by rfl

@[simp]
theorem mem_cliffordGroup_iff (d : ι → ℕ) [∀ i, NeZero (d i)]
    {U : Matrix.unitaryGroup (QuditBasis d) ℂ} :
    U ∈ cliffordGroup d ↔ ∀ g ∈ pauliGroup d, U * g * U⁻¹ ∈ pauliGroup d := by rfl

theorem pauliGroup_le_cliffordGroup (d : ι → ℕ) [∀ i, NeZero (d i)] :
    pauliGroup d ≤ cliffordGroup d :=
  fun _ hp _ hg ↦ mul_mem (mul_mem hp hg) (inv_mem hp)

/-- Conjugation automorphism of `pauliGroup d` induced by `U : cliffordGroup d`. -/
def cliffordConjMulAut (d : ι → ℕ) [∀ i, NeZero (d i)] (U : cliffordGroup d) :
    MulAut (pauliGroup d) where
  toFun g := ⟨U.1 * g.1 * U.1⁻¹, (mem_cliffordGroup_iff d).mp U.2 g.1 g.2⟩
  invFun g := ⟨U.1⁻¹ * g.1 * U.1, by simpa using (mem_cliffordGroup_iff d).mp (inv_mem U.2) g.1 g.2⟩
  left_inv g := Subtype.ext (by simp [mul_assoc])
  right_inv g := Subtype.ext (by simp [mul_assoc])
  map_mul' _ _ := Subtype.ext (by simp [mul_assoc])

@[simp]
theorem coe_cliffordConjMulAut_apply (d : ι → ℕ) [∀ i, NeZero (d i)]
    (U : cliffordGroup d) (g : pauliGroup d) :
    (cliffordConjMulAut d U g).1 = U.1 * g.1 * U.1⁻¹ := by rfl

private lemma cliffordConjMulAut_mem_ker_iff (d : ι → ℕ) [∀ i, NeZero (d i)]
    (U : cliffordGroup d) (g : pauliGroup d) :
    cliffordConjMulAut d U g ∈ (pauliProj d).ker ↔ g ∈ (pauliProj d).ker := by
  rw [mem_ker_pauliProj_iff, mem_ker_pauliProj_iff]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 : (U.1.1)ᴴ * U.1.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.1.2
    have hm : U.1.1 * g.1.1 * (U.1.1)ᴴ = (c : ℂ) • 1 := by
      simpa [coe_cliffordConjMulAut_apply, Matrix.star_eq_conjTranspose] using h
    calc g.1.1 = (U.1.1)ᴴ * (U.1.1 * g.1.1 * (U.1.1)ᴴ) * U.1.1 := by
          simp only [← mul_assoc, h2, one_mul]; simp only [mul_assoc, h2, mul_one]
      _ = (c : ℂ) • 1 := by rw [hm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h2]
  · change U.1.1 * g.1.1 * (U.1.1)ᴴ = (c : ℂ) • 1
    rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp U.1.2]

private lemma pauliProj_cliffordConjMulAut_eq_of_eq (d : ι → ℕ) [∀ i, NeZero (d i)]
    (U : cliffordGroup d) {g₁ g₂ : pauliGroup d} (h : pauliProj d g₁ = pauliProj d g₂) :
    pauliProj d (cliffordConjMulAut d U g₁) = pauliProj d (cliffordConjMulAut d U g₂) := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, ← map_inv, ← map_mul,
    cliffordConjMulAut_mem_ker_iff, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]

private lemma cliffordSymplectic_roundtrip (d : ι → ℕ) [∀ i, NeZero (d i)]
    (U V : cliffordGroup d) (hUV : U * V = 1) (x : AbelianPauli d) :
    let y := Multiplicative.toAdd (pauliProj d (cliffordConjMulAut d V (mkPauli d 1 (one_mem _)
      x.1 x.2)))
    Multiplicative.toAdd (pauliProj d (cliffordConjMulAut d U (mkPauli d 1 (one_mem _) y.1 y.2))) =
      x := by
  dsimp only; let g := cliffordConjMulAut d V (mkPauli d 1 (one_mem _) x.1 x.2)
  have h2 := pauliProj_cliffordConjMulAut_eq_of_eq d U (by simp : pauliProj d (mkPauli d 1
    (one_mem _) (Multiplicative.toAdd (pauliProj d g)).1
    (Multiplicative.toAdd (pauliProj d g)).2) = pauliProj d g)
  have h1 : cliffordConjMulAut d U g = mkPauli d 1 (one_mem _) x.1 x.2 := Subtype.ext <| by
    have hU : U.1 * V.1 = 1 := congrArg Subtype.val hUV
    have hV : V.1⁻¹ * U.1⁻¹ = 1 := by rw [← mul_inv_rev, hU, inv_one]
    calc (cliffordConjMulAut d U g).1 = (U.1 * V.1) * (mkPauli d 1 (one_mem _) x.1 x.2).1 *
          (V.1⁻¹ * U.1⁻¹) := by simp [g, mul_assoc]
      _ = (mkPauli d 1 (one_mem _) x.1 x.2).1 := by rw [hU, hV, one_mul, mul_one]
  rw [h2, h1, pauliProj_mkPauli, toAdd_ofAdd]

/-- Induced symplectic additive automorphism of `AbelianPauli d`. -/
noncomputable def cliffordSymplecticEquiv (d : ι → ℕ) [∀ i, NeZero (d i)]
    (U : cliffordGroup d) : AbelianPauli d ≃+ AbelianPauli d where
  toFun x := Multiplicative.toAdd
    (pauliProj d (cliffordConjMulAut d U (mkPauli d 1 (one_mem _) x.1 x.2)))
  invFun x := Multiplicative.toAdd
    (pauliProj d (cliffordConjMulAut d U⁻¹ (mkPauli d 1 (one_mem _) x.1 x.2)))
  left_inv := cliffordSymplectic_roundtrip d U⁻¹ U (inv_mul_cancel U)
  right_inv := cliffordSymplectic_roundtrip d U U⁻¹ (mul_inv_cancel U)
  map_add' x y := by
    have hxy : pauliProj d (mkPauli d 1 (one_mem _) (x + y).1 (x + y).2) =
        pauliProj d (mkPauli d 1 (one_mem _) x.1 x.2 * mkPauli d 1 (one_mem _) y.1 y.2) := by
      rw [map_mul, pauliProj_mkPauli, pauliProj_mkPauli, pauliProj_mkPauli, ← ofAdd_add]
    have hcon := pauliProj_cliffordConjMulAut_eq_of_eq d U hxy
    rw [map_mul, map_mul] at hcon; exact congrArg Multiplicative.toAdd hcon

theorem pauliProj_cliffordConjMulAut (d : ι → ℕ) [∀ i, NeZero (d i)]
    (U : cliffordGroup d) (g : pauliGroup d) :
    Multiplicative.toAdd (pauliProj d (cliffordConjMulAut d U g)) =
      cliffordSymplecticEquiv d U (Multiplicative.toAdd (pauliProj d g)) := by
  let x := Multiplicative.toAdd (pauliProj d g)
  exact congrArg Multiplicative.toAdd (pauliProj_cliffordConjMulAut_eq_of_eq d U
    (by simp [x] : pauliProj d g = pauliProj d (mkPauli d 1 (one_mem _) x.1 x.2)))

@[simp]
theorem cliffordSymplecticEquiv_one (d : ι → ℕ) [∀ i, NeZero (d i)] (x : AbelianPauli d) :
    cliffordSymplecticEquiv d 1 x = x := by
  have h1 : cliffordConjMulAut d 1 (mkPauli d 1 (one_mem _) x.1 x.2) =
      mkPauli d 1 (one_mem _) x.1 x.2 := Subtype.ext (by simp)
  change Multiplicative.toAdd
    (pauliProj d (cliffordConjMulAut d 1 (mkPauli d 1 (one_mem _) x.1 x.2))) = x
  rw [h1, pauliProj_mkPauli, toAdd_ofAdd]

@[simp]
theorem cliffordSymplecticEquiv_mul (d : ι → ℕ) [∀ i, NeZero (d i)]
    (U V : cliffordGroup d) (x : AbelianPauli d) :
    cliffordSymplecticEquiv d (U * V) x =
      cliffordSymplecticEquiv d U (cliffordSymplecticEquiv d V x) := by
  have hmul : cliffordConjMulAut d (U * V) (mkPauli d 1 (one_mem _) x.1 x.2) =
      cliffordConjMulAut d U (cliffordConjMulAut d V (mkPauli d 1 (one_mem _) x.1 x.2)) :=
    Subtype.ext (by simp [mul_assoc])
  change Multiplicative.toAdd
    (pauliProj d (cliffordConjMulAut d (U * V) (mkPauli d 1 (one_mem _) x.1 x.2))) = _
  rw [hmul, pauliProj_cliffordConjMulAut, pauliProj_cliffordConjMulAut, pauliProj_mkPauli,
    toAdd_ofAdd]

theorem cliffordSymplecticEquiv_inv (d : ι → ℕ) [∀ i, NeZero (d i)] (U : cliffordGroup d) :
    cliffordSymplecticEquiv d U⁻¹ = (cliffordSymplecticEquiv d U).symm :=
  AddEquiv.ext fun _ ↦ rfl

theorem cliffordSymplecticEquiv_apply_eq_of_conj (d : ι → ℕ) [∀ i, NeZero (d i)]
    (U : cliffordGroup d) {c : ℂ} {α β α' β' : ∀ i, ZMod (d i)}
    (h : U.1.1 * multiWeyl d α β * (U.1.1)ᴴ = c • multiWeyl d α' β') :
    cliffordSymplecticEquiv d U (α, β) = (α', β') := by
  let g := cliffordConjMulAut d U (mkPauli d 1 (one_mem _) α β)
  obtain ⟨c₀, _, hg₀⟩ := exists_circle_smul_multiWeyl_of_pauliProj d g
  have hproj : Multiplicative.toAdd (pauliProj d g) = cliffordSymplecticEquiv d U (α, β) := by
    rw [pauliProj_cliffordConjMulAut]; simp
  have hg1 : g.1.1 = c • multiWeyl d α' β' := by
    simpa [g, coe_cliffordConjMulAut_apply, Matrix.star_eq_conjTranspose] using h
  obtain ⟨_, hα, hβ⟩ :=
    (smul_multiWeyl_eq_iff d (Circle.coe_ne_zero c₀) _ _ α' β').mp (hg₀.symm.trans hg1)
  rw [← hproj]; exact Prod.ext hα hβ

theorem cliffordConj_multiWeyl_of_symplectic (d : ι → ℕ) [∀ i, NeZero (d i)]
    (U : cliffordGroup d) (α β : ∀ i, ZMod (d i)) :
    ∃ c ∈ pauliScalarSubgroup d, U.1.1 * multiWeyl d α β * (U.1.1)ᴴ = (c : ℂ) • multiWeyl d
      (cliffordSymplecticEquiv d U (α, β)).1 (cliffordSymplecticEquiv d U (α, β)).2 := by
  let g := cliffordConjMulAut d U (mkPauli d 1 (one_mem _) α β)
  obtain ⟨c, hc, hg⟩ := exists_circle_smul_multiWeyl_of_pauliProj d g
  have hproj : Multiplicative.toAdd (pauliProj d g) = cliffordSymplecticEquiv d U (α, β) := by
    rw [pauliProj_cliffordConjMulAut]; simp
  refine ⟨c, hc, ?_⟩
  rw [← hproj]; simpa [g, coe_cliffordConjMulAut_apply, Matrix.star_eq_conjTranspose] using hg

theorem mem_cliffordGroup_of_conj_multiWeyl (d : ι → ℕ) [∀ i, NeZero (d i)]
    (U : Matrix.unitaryGroup (QuditBasis d) ℂ)
    (hconj : ∀ α β : ∀ i, ZMod (d i), ∃ c ∈ pauliScalarSubgroup d, ∃ α' β',
      U.1 * multiWeyl d α β * (U.1)ᴴ = (c : ℂ) • multiWeyl d α' β') :
    U ∈ cliffordGroup d := by
  rw [mem_cliffordGroup_iff]; intro g hg_mem
  obtain ⟨c₀, hc₀, α, β, hg⟩ := (mem_pauliGroup_iff d).mp hg_mem
  obtain ⟨c, hc, α', β', h⟩ := hconj α β
  rw [mem_pauliGroup_iff]; refine ⟨c₀ * c, mul_mem hc₀ hc, α', β', ?_⟩
  change U.1 * g.1 * (U.1)ᴴ = _
  rw [hg, Matrix.mul_smul, Matrix.smul_mul, h, smul_smul, Circle.coe_mul]

theorem isStabilizerSubgroup_map_cliffordConjMulAut (d : ι → ℕ) [∀ i, NeZero (d i)]
    (U : cliffordGroup d) {S : Subgroup (pauliGroup d)} (hS : IsStabilizerSubgroup d S) :
    IsStabilizerSubgroup d (S.map (cliffordConjMulAut d U).toMonoidHom) := by
  obtain ⟨hcomm, hker⟩ := (isStabilizerSubgroup_def d S).mp hS
  rw [isStabilizerSubgroup_def]; refine ⟨?_, ?_⟩
  · rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩
    exact (hcomm g₁ hg₁ g₂ hg₂).map (cliffordConjMulAut d U).toMonoidHom
  · rintro _ ⟨g, hg, rfl⟩ hk; rw [hker g hg ((cliffordConjMulAut_mem_ker_iff d U g).mp hk), map_one]

theorem stabilizerAbelianSubgroup_map_cliffordConjMulAut (d : ι → ℕ) [∀ i, NeZero (d i)]
    (U : cliffordGroup d) (S : Subgroup (pauliGroup d)) :
    stabilizerAbelianSubgroup d (S.map (cliffordConjMulAut d U).toMonoidHom) =
      (stabilizerAbelianSubgroup d S).map (cliffordSymplecticEquiv d U).toAddMonoidHom := by
  ext w; rw [mem_stabilizerAbelianSubgroup_iff, AddSubgroup.mem_map]; constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨Multiplicative.toAdd (pauliProj d s),
      (mem_stabilizerAbelianSubgroup_iff d S).mpr ⟨s, hs, rfl⟩,
      (pauliProj_cliffordConjMulAut d U s).symm⟩
  · rintro ⟨v, hv, rfl⟩; obtain ⟨s, hs, rfl⟩ := (mem_stabilizerAbelianSubgroup_iff d S).mp hv
    exact ⟨cliffordConjMulAut d U s, ⟨s, hs, rfl⟩, pauliProj_cliffordConjMulAut d U s⟩

/-- Clifford equivalence of stabilizer codes `S₁, S₂ ≤ pauliGroup d`. -/
def CodeEquivalent (d : ι → ℕ) [∀ i, NeZero (d i)]
    (S₁ S₂ : Subgroup (pauliGroup d)) : Prop :=
  ∃ U : cliffordGroup d, ∀ x : Matrix.unitaryGroup (QuditBasis d) ℂ,
    x ∈ S₁.map (pauliGroup d).subtype ↔
      (U : Matrix.unitaryGroup (QuditBasis d) ℂ) * x *
        (U : Matrix.unitaryGroup (QuditBasis d) ℂ)⁻¹ ∈ S₂.map (pauliGroup d).subtype

theorem codeEquivalent_def (d : ι → ℕ) [∀ i, NeZero (d i)]
    (S₁ S₂ : Subgroup (pauliGroup d)) :
    CodeEquivalent d S₁ S₂ ↔ ∃ U : cliffordGroup d,
      ∀ x : Matrix.unitaryGroup (QuditBasis d) ℂ, x ∈ S₁.map (pauliGroup d).subtype ↔
        (U : Matrix.unitaryGroup (QuditBasis d) ℂ) * x *
          (U : Matrix.unitaryGroup (QuditBasis d) ℂ)⁻¹ ∈ S₂.map (pauliGroup d).subtype := by rfl

theorem codeEquivalent_iff_exists_map_eq (d : ι → ℕ) [∀ i, NeZero (d i)]
    (S₁ S₂ : Subgroup (pauliGroup d)) :
    CodeEquivalent d S₁ S₂ ↔
      ∃ U : cliffordGroup d, S₁.map (cliffordConjMulAut d U).toMonoidHom = S₂ := by
  refine exists_congr fun U ↦ ⟨fun hU ↦ ?_, fun hU x ↦ ?_⟩
  · ext g; rw [Subgroup.mem_map]; refine ⟨?_, fun hg ↦ ?_⟩
    · rintro ⟨s, hs, rfl⟩; obtain ⟨t, ht, hteq⟩ := (hU s.1).mp ⟨s, hs, rfl⟩
      exact (Subtype.ext hteq : t = cliffordConjMulAut d U s) ▸ ht
    · let s : pauliGroup d := ⟨U.1⁻¹ * g.1 * U.1,
        by simpa using (mem_cliffordGroup_iff d).mp (inv_mem U.2) g.1 g.2⟩
      have hs1 : U.1 * s.1 * U.1⁻¹ = g.1 := by simp [s, mul_assoc]
      obtain ⟨s', hs', hs'eq⟩ := (hU s.1).mpr (hs1 ▸ ⟨g, hg, rfl⟩)
      exact ⟨s, (Subtype.ext hs'eq.symm : s = s') ▸ hs', Subtype.ext hs1⟩
  · refine ⟨?_, fun ⟨t, ht, hteq⟩ ↦ ?_⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨cliffordConjMulAut d U s, hU ▸ ⟨s, hs, rfl⟩, rfl⟩
    · have hteq' : t.1 = U.1 * x * U.1⁻¹ := hteq
      have htx : x = U.1⁻¹ * t.1 * U.1 := by rw [hteq']; simp [mul_assoc]
      let s : pauliGroup d := ⟨x,
        by rw [htx]; simpa using (mem_cliffordGroup_iff d).mp (inv_mem U.2) t.1 t.2⟩
      obtain ⟨s', hs', hs'eq⟩ :=
        hU.symm ▸ (Subtype.ext hteq'.symm : cliffordConjMulAut d U s = t) ▸ ht
      exact ⟨s, (cliffordConjMulAut d U).injective hs'eq.symm ▸ hs', rfl⟩

theorem codeEquivalent_refl (d : ι → ℕ) [∀ i, NeZero (d i)] (S : Subgroup (pauliGroup d)) :
    CodeEquivalent d S S := ⟨1, fun _ ↦ by simp⟩

theorem codeEquivalent_symm (d : ι → ℕ) [∀ i, NeZero (d i)] {S₁ S₂ : Subgroup (pauliGroup d)}
    (h : CodeEquivalent d S₁ S₂) : CodeEquivalent d S₂ S₁ := by
  obtain ⟨U, hU⟩ := h; refine ⟨U⁻¹, fun y ↦ ?_⟩
  have h1 := hU (U.1⁻¹ * y * U.1)
  rw [show U.1 * (U.1⁻¹ * y * U.1) * U.1⁻¹ = y by simp [mul_assoc]] at h1
  simpa [mul_assoc] using h1.symm

theorem codeEquivalent_trans (d : ι → ℕ) [∀ i, NeZero (d i)] {S₁ S₂ S₃ : Subgroup (pauliGroup d)}
    (h₁₂ : CodeEquivalent d S₁ S₂) (h₂₃ : CodeEquivalent d S₂ S₃) :
    CodeEquivalent d S₁ S₃ := by
  obtain ⟨U, hU⟩ := h₁₂; obtain ⟨V, hV⟩ := h₂₃
  refine ⟨V * U, fun x ↦ ?_⟩; rw [hU x, hV (U.1 * x * U.1⁻¹)]; simp [mul_assoc]

/-- Matching `stabilizerAbelianSubgroup` via any Clifford unitary implies `CodeEquivalent`. -/
theorem codeEquivalent_of_clifford_abelian_eq (d : ι → ℕ) [∀ i, NeZero (d i)]
    {S₁ S₂ : Subgroup (pauliGroup d)}
    (hS₁ : IsStabilizerSubgroup d S₁) (hS₂ : IsStabilizerSubgroup d S₂) (U : cliffordGroup d)
    (hW : (stabilizerAbelianSubgroup d S₁).map
      (cliffordSymplecticEquiv d U).toAddMonoidHom = stabilizerAbelianSubgroup d S₂) :
    CodeEquivalent d S₁ S₂ := by
  rw [← stabilizerAbelianSubgroup_map_cliffordConjMulAut] at hW
  obtain ⟨p, hp⟩ := exists_pauli_conj_of_stabilizerAbelianSubgroup_eq d
    (isStabilizerSubgroup_map_cliffordConjMulAut d U hS₁) hS₂ hW
  let P : cliffordGroup d := ⟨p.1, pauliGroup_le_cliffordGroup d p.2⟩
  rw [codeEquivalent_iff_exists_map_eq]; refine ⟨P * U, ?_⟩
  have hhom : (cliffordConjMulAut d (P * U)).toMonoidHom =
      (MulAut.conj p).toMonoidHom.comp (cliffordConjMulAut d U).toMonoidHom := by
    ext g; simp [P, mul_assoc]
  rw [hhom, ← Subgroup.map_map]; exact hp

end CliffordGroup

/-! ### 2. Explicit single-qudit Clifford unitaries and site lifts -/

section SingleQuditGates

private lemma sum_rootOfUnity_mul (d₀ : ℕ) [NeZero d₀] (x : ZMod d₀) :
    ∑ l : ZMod d₀, WeylHeisenberg.rootOfUnity (l * x) = if x = 0 then (d₀ : ℂ) else 0 := by
  classical
  let χ : CharacterModule (ZMod d₀) := (ZMod.toRatAddCircle d₀).comp (AddMonoidHom.mulRight x)
  have hχ : χ = 0 ↔ x = 0 := by
    rw [CharacterModule.ext_iff]; refine ⟨fun h ↦ ?_, fun h l ↦ ?_⟩
    · have h1 := h 1; change ZMod.toRatAddCircle d₀ (1 * x) = 0 at h1
      rw [one_mul] at h1; exact (ZMod.toRatAddCircle_eq_zero d₀).mp h1
    · change ZMod.toRatAddCircle d₀ (l * x) = 0; subst h; simp
  have hsum : ∑ l : ZMod d₀, WeylHeisenberg.rootOfUnity (l * x) =
      ∑ l : ZMod d₀, TauCeti.expCircle (χ l) :=
    Finset.sum_congr rfl fun l _ ↦ by rw [rootOfUnity_eq_expCircle]; rfl
  rw [hsum, CharacterModule.sum_expCircle, ZMod.card d₀]; exact if_congr hχ rfl rfl

private lemma permMatrix_conj_entry {α : Type*} [Fintype α] [DecidableEq α]
    {f g : α → α} (hgf : Function.LeftInverse g f) (hfg : Function.RightInverse g f)
    (M : Matrix α α ℂ) (τ₁ τ₂ : α) :
    ((Matrix.of fun τ σ ↦ if τ = f σ then (1 : ℂ) else 0) * M *
      (Matrix.of fun τ σ ↦ if τ = f σ then (1 : ℂ) else 0)ᴴ) τ₁ τ₂ = M (g τ₁) (g τ₂) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (g τ₁)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (g τ₂)]
    · simp [hfg τ₁, hfg τ₂]
    · intro σ _ hσ; have hne : τ₂ ≠ f σ := fun h ↦ hσ (h ▸ (hgf σ).symm); simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro σ _ hσ; have hne : τ₁ ≠ f σ := fun h ↦ hσ (h ▸ (hgf σ).symm); simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma permMatrix_mul_conjTranspose_self {α : Type*} [Fintype α] [DecidableEq α]
    {f g : α → α} (hgf : Function.LeftInverse g f) (hfg : Function.RightInverse g f) :
    (Matrix.of fun τ σ ↦ if τ = f σ then (1 : ℂ) else 0) *
      (Matrix.of fun τ σ ↦ if τ = f σ then (1 : ℂ) else 0)ᴴ = 1 := by
  ext τ₁ τ₂
  simpa [Matrix.one_apply, hfg.injective.eq_iff] using
    permMatrix_conj_entry hgf hfg (1 : Matrix α α ℂ) τ₁ τ₂

/-- Single-qudit DFT Hadamard matrix `F` on `ZMod d₀`. -/
noncomputable def hadamardMatrix (d₀ : ℕ) : Matrix (ZMod d₀) (ZMod d₀) ℂ :=
  Matrix.of fun j k ↦ (Real.sqrt d₀ : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (-(j * k))

theorem hadamardMatrix_def (d₀ : ℕ) :
    hadamardMatrix d₀ =
      Matrix.of fun j k ↦ (Real.sqrt d₀ : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (-(j * k)) := by rfl

@[simp]
theorem hadamardMatrix_apply (d₀ : ℕ) (j k : ZMod d₀) :
    hadamardMatrix d₀ j k = (Real.sqrt d₀ : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (-(j * k)) := by rfl

theorem hadamardMatrix_conj_weylHeisenberg (d₀ : ℕ) [NeZero d₀] (α β : ZMod d₀) :
    hadamardMatrix d₀ * Matrix.weylHeisenberg α β * (hadamardMatrix d₀)ᴴ =
      WeylHeisenberg.rootOfUnity (-(α * β)) • Matrix.weylHeisenberg β (-α) := by
  ext j k
  rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.smul_apply, Matrix.weylHeisenberg_apply,
    smul_eq_mul]
  have hstar : star ((Real.sqrt d₀ : ℂ)⁻¹) = (Real.sqrt d₀ : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hsq : (Real.sqrt d₀ : ℂ)⁻¹ * (Real.sqrt d₀ : ℂ)⁻¹ = (d₀ : ℂ)⁻¹ := by
    rw [← mul_inv, show (Real.sqrt d₀ : ℂ) * (Real.sqrt d₀ : ℂ) = (d₀ : ℂ) by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg d₀)]
  have hterms : ∀ l : ZMod d₀, hadamardMatrix d₀ j l *
      (Matrix.weylHeisenberg α β * (hadamardMatrix d₀)ᴴ) l k =
        (d₀ : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (-(α * β) - α * k) *
          WeylHeisenberg.rootOfUnity (l * (k - j + β)) := fun l ↦ by
    have hinner : (Matrix.weylHeisenberg α β * (hadamardMatrix d₀)ᴴ) l k =
        (Real.sqrt d₀ : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (β * (l - α) + k * (l - α)) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (l - α)]
      · simp only [Matrix.weylHeisenberg_apply, sub_add_cancel, ↓reduceIte,
          Matrix.conjTranspose_apply, hadamardMatrix_apply, star_mul, hstar,
          WeylHeisenberg.rootOfUnity_star, neg_neg]
        rw [← mul_assoc, mul_comm _ (Real.sqrt d₀ : ℂ)⁻¹, ← WeylHeisenberg.rootOfUnity_add]
      · intro m _ hm; simp [Matrix.weylHeisenberg_apply, show l ≠ m + α from fun h ↦ hm (by
          linear_combination -h)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hinner, hadamardMatrix_apply]
    calc ((Real.sqrt d₀ : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (-(j * l))) *
          ((Real.sqrt d₀ : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (β * (l - α) + k * (l - α)))
        = ((Real.sqrt d₀ : ℂ)⁻¹ * (Real.sqrt d₀ : ℂ)⁻¹) *
            (WeylHeisenberg.rootOfUnity (-(j * l)) *
              WeylHeisenberg.rootOfUnity (β * (l - α) + k * (l - α))) := by ring
      _ = (d₀ : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (-(α * β) - α * k) *
            WeylHeisenberg.rootOfUnity (l * (k - j + β)) := by
          rw [hsq, mul_assoc, ← WeylHeisenberg.rootOfUnity_add, ← WeylHeisenberg.rootOfUnity_add]
          congr 2; ring
  simp_rw [hterms, ← Finset.mul_sum, sum_rootOfUnity_mul]
  have hd : (d₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d₀)
  by_cases hj : j = k + β
  · subst hj; simp only [show k - (k + β) + β = 0 by ring, ↓reduceIte]
    rw [mul_assoc, mul_comm _ (d₀ : ℂ), ← mul_assoc, inv_mul_cancel₀ hd, one_mul,
      ← WeylHeisenberg.rootOfUnity_add]
    congr 1; ring
  · simp [show k - j + β ≠ 0 from fun h ↦ hj (by linear_combination -h), hj]

theorem hadamardMatrix_mul_conjTranspose_self (d₀ : ℕ) [NeZero d₀] :
    hadamardMatrix d₀ * (hadamardMatrix d₀)ᴴ = 1 := by
  simpa using hadamardMatrix_conj_weylHeisenberg d₀ 0 0

theorem hadamardMatrix_mem_unitaryGroup (d₀ : ℕ) [NeZero d₀] :
    hadamardMatrix d₀ ∈ Matrix.unitaryGroup (ZMod d₀) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (hadamardMatrix_mul_conjTranspose_self d₀)

theorem hadamardMatrix_conjTranspose_mul_self (d₀ : ℕ) [NeZero d₀] :
    (hadamardMatrix d₀)ᴴ * hadamardMatrix d₀ = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (hadamardMatrix_mem_unitaryGroup d₀)

/-- Single-qudit DFT Hadamard unitary `F ∈ unitaryGroup (ZMod d₀) ℂ`. -/
noncomputable def hadamardUnitary (d₀ : ℕ) [NeZero d₀] : Matrix.unitaryGroup (ZMod d₀) ℂ :=
  ⟨hadamardMatrix d₀, hadamardMatrix_mem_unitaryGroup d₀⟩

@[simp]
theorem coe_hadamardUnitary (d₀ : ℕ) [NeZero d₀] :
    (hadamardUnitary d₀).1 = hadamardMatrix d₀ := by rfl

/-- Single-qudit multiplier matrix `M_γ` on `ZMod d₀` for `γ : (ZMod d₀)ˣ`. -/
def mulMatrix (d₀ : ℕ) (γ : (ZMod d₀)ˣ) : Matrix (ZMod d₀) (ZMod d₀) ℂ :=
  Matrix.of fun j k ↦ if j = ((γ⁻¹ : (ZMod d₀)ˣ) : ZMod d₀) * k then 1 else 0

theorem mulMatrix_def (d₀ : ℕ) (γ : (ZMod d₀)ˣ) :
    mulMatrix d₀ γ =
      Matrix.of fun j k ↦ if j = ((γ⁻¹ : (ZMod d₀)ˣ) : ZMod d₀) * k then 1 else 0 := by rfl

@[simp]
theorem mulMatrix_apply (d₀ : ℕ) (γ : (ZMod d₀)ˣ) (j k : ZMod d₀) :
    mulMatrix d₀ γ j k = if j = ((γ⁻¹ : (ZMod d₀)ˣ) : ZMod d₀) * k then 1 else 0 := by rfl

private lemma mulPerm_leftInverse {d₀ : ℕ} (γ : (ZMod d₀)ˣ) :
    Function.LeftInverse (fun j : ZMod d₀ ↦ (γ : ZMod d₀) * j)
      (fun k ↦ ((γ⁻¹ : (ZMod d₀)ˣ) : ZMod d₀) * k) := fun k ↦ by
  dsimp only; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

private lemma mulPerm_rightInverse {d₀ : ℕ} (γ : (ZMod d₀)ˣ) :
    Function.RightInverse (fun j : ZMod d₀ ↦ (γ : ZMod d₀) * j)
      (fun k ↦ ((γ⁻¹ : (ZMod d₀)ˣ) : ZMod d₀) * k) := fun j ↦ by
  dsimp only; rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

theorem mulMatrix_mul_conjTranspose_self (d₀ : ℕ) [NeZero d₀] (γ : (ZMod d₀)ˣ) :
    mulMatrix d₀ γ * (mulMatrix d₀ γ)ᴴ = 1 :=
  permMatrix_mul_conjTranspose_self (mulPerm_leftInverse γ) (mulPerm_rightInverse γ)

theorem mulMatrix_mem_unitaryGroup (d₀ : ℕ) [NeZero d₀] (γ : (ZMod d₀)ˣ) :
    mulMatrix d₀ γ ∈ Matrix.unitaryGroup (ZMod d₀) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (mulMatrix_mul_conjTranspose_self d₀ γ)

/-- Single-qudit multiplier unitary `M_γ ∈ unitaryGroup (ZMod d₀) ℂ`. -/
def mulUnitary (d₀ : ℕ) [NeZero d₀] (γ : (ZMod d₀)ˣ) : Matrix.unitaryGroup (ZMod d₀) ℂ :=
  ⟨mulMatrix d₀ γ, mulMatrix_mem_unitaryGroup d₀ γ⟩

@[simp]
theorem coe_mulUnitary (d₀ : ℕ) [NeZero d₀] (γ : (ZMod d₀)ˣ) :
    (mulUnitary d₀ γ).1 = mulMatrix d₀ γ := by rfl

theorem mulMatrix_conj_weylHeisenberg (d₀ : ℕ) [NeZero d₀] (γ : (ZMod d₀)ˣ) (α β : ZMod d₀) :
    mulMatrix d₀ γ * Matrix.weylHeisenberg α β * (mulMatrix d₀ γ)ᴴ =
      Matrix.weylHeisenberg (((γ⁻¹ : (ZMod d₀)ˣ) : ZMod d₀) * α) ((γ : ZMod d₀) * β) := by
  ext j k
  rw [mulMatrix_def, permMatrix_conj_entry (mulPerm_leftInverse γ) (mulPerm_rightInverse γ)]
  simp only [Matrix.weylHeisenberg_apply]
  have hcond : (γ : ZMod d₀) * j = (γ : ZMod d₀) * k + α ↔
      j = k + ((γ⁻¹ : (ZMod d₀)ˣ) : ZMod d₀) * α := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa [mul_add, mulPerm_rightInverse γ _] using
        congrArg (fun x ↦ ((γ⁻¹ : (ZMod d₀)ˣ) : ZMod d₀) * x) h
    · simpa [mul_add, mulPerm_leftInverse γ _] using congrArg (fun x ↦ (γ : ZMod d₀) * x) h
  split_ifs with h1 h2 h2
  · congr 1; ring
  · exact (h2 (hcond.mp h1)).elim
  · exact (h1 (hcond.mpr h2)).elim
  · rfl

/-- Uniform quadratic phase half-root `pauliQuadHalf d₀` with `^ 2 = rootOfUnity 1`. -/
noncomputable def pauliQuadHalf (d₀ : ℕ) : ℂ :=
  if Even d₀ then pauliHalfRoot d₀ else pauliHalfRoot d₀ ^ ((d₀ + 1) / 2)

theorem pauliQuadHalf_def (d₀ : ℕ) :
    pauliQuadHalf d₀ =
      if Even d₀ then pauliHalfRoot d₀ else pauliHalfRoot d₀ ^ ((d₀ + 1) / 2) := by rfl

@[simp]
theorem norm_pauliQuadHalf (d₀ : ℕ) : ‖pauliQuadHalf d₀‖ = 1 := by
  rw [pauliQuadHalf_def]; split_ifs <;> simp

theorem pauliQuadHalf_mem_circle (d₀ : ℕ) : pauliQuadHalf d₀ ∈ Submonoid.unitSphere ℂ :=
  mem_sphere_zero_iff_norm.mpr (norm_pauliQuadHalf d₀)

/-- `pauliQuadHalf d₀` packaged as an element of `Circle`. -/
noncomputable def pauliQuadHalfCircle (d₀ : ℕ) : Circle :=
  ⟨pauliQuadHalf d₀, pauliQuadHalf_mem_circle d₀⟩

@[simp]
theorem coe_pauliQuadHalfCircle (d₀ : ℕ) :
    (pauliQuadHalfCircle d₀ : ℂ) = pauliQuadHalf d₀ := by rfl

theorem pauliQuadHalfCircle_eq_pow (d₀ : ℕ) :
    pauliQuadHalfCircle d₀ = pauliHalfRootCircle d₀ ^ (if Even d₀ then 1 else (d₀ + 1) / 2) := by
  ext; rw [coe_pauliQuadHalfCircle, pauliQuadHalf_def]; split_ifs <;> simp

private lemma star_mul_pauliQuadHalf (d₀ : ℕ) :
    star (pauliQuadHalf d₀) * pauliQuadHalf d₀ = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pauliQuadHalf]
  simp

theorem pauliQuadHalf_sq (d₀ : ℕ) [NeZero d₀] :
    pauliQuadHalf d₀ ^ 2 = WeylHeisenberg.rootOfUnity (1 : ZMod d₀) := by
  rw [pauliQuadHalf_def]; rcases Nat.even_or_odd d₀ with he | ho
  · rw [ite_eq_left_iff.mpr fun h ↦ (h he).elim]; exact pauliHalfRoot_sq_of_even d₀ he
  · rw [ite_eq_right_iff.mpr fun h ↦ (Nat.not_even_iff_odd.mpr ho h).elim, ← pow_mul]
    obtain ⟨m, rfl⟩ := ho
    rw [show ((2 * m + 1 + 1) / 2) * 2 = (2 * m + 1) + 1 by omega, pow_succ,
      pauliHalfRoot_of_odd ⟨m, rfl⟩, WeylHeisenberg.rootOfUnity_pow, mul_one]
    simp

theorem pauliQuadHalf_pow_two_mul (d₀ : ℕ) [NeZero d₀] : pauliQuadHalf d₀ ^ (2 * d₀) = 1 := by
  rw [pow_mul, pauliQuadHalf_sq, WeylHeisenberg.rootOfUnity_pow, mul_one]; simp

theorem pauliQuadHalf_pow_sq_self (d₀ : ℕ) [NeZero d₀] : pauliQuadHalf d₀ ^ (d₀ ^ 2) = 1 := by
  rw [pauliQuadHalf_def]; rcases Nat.even_or_odd d₀ with ⟨m, rfl⟩ | ho
  · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨m, rfl⟩).elim, show (m + m) ^ 2 =
      pauliPhaseOrder (m + m) * m by rw [pauliPhaseOrder_of_even ⟨m, rfl⟩]; ring, pow_mul,
      pauliHalfRoot_pow_phaseOrder, one_pow]
  · rw [ite_eq_right_iff.mpr fun h ↦ (Nat.not_even_iff_odd.mpr ho h).elim, sq, ← pow_mul,
      mul_comm ((d₀ + 1) / 2), pow_mul, pow_mul, pauliHalfRoot_of_odd ho,
      WeylHeisenberg.rootOfUnity_pow, mul_one]
    simp

private lemma pauliQuadHalf_pow_sq_congr (d₀ : ℕ) [NeZero d₀] {a b : ℕ}
    (h : (a : ZMod d₀) = (b : ZMod d₀)) :
    pauliQuadHalf d₀ ^ (a ^ 2) = pauliQuadHalf d₀ ^ (b ^ 2) := by
  suffices hmod : ∀ n : ℕ, pauliQuadHalf d₀ ^ ((n % d₀) ^ 2) = pauliQuadHalf d₀ ^ (n ^ 2) by
    rw [← hmod a, ← hmod b,
      show a % d₀ = b % d₀ by simpa [ZMod.val_natCast] using congrArg ZMod.val h]
  intro n; conv_rhs => rw [(Nat.mod_add_div n d₀).symm]
  rw [show (n % d₀ + d₀ * (n / d₀)) ^ 2 =
      (n % d₀) ^ 2 + (2 * d₀) * (n % d₀ * (n / d₀)) + (d₀ ^ 2) * ((n / d₀) ^ 2) by ring,
    pow_add, pow_add, pow_mul, pauliQuadHalf_pow_two_mul, one_pow, mul_one, pow_mul,
    pauliQuadHalf_pow_sq_self, one_pow, mul_one]

/-- Generator quadratic phase matrix `P₁ = diag(pauliQuadHalf d₀ ^ (k.val ^ 2))` on `ZMod d₀`. -/
noncomputable def phaseMatrix₁ (d₀ : ℕ) : Matrix (ZMod d₀) (ZMod d₀) ℂ :=
  Matrix.diagonal fun k : ZMod d₀ ↦ pauliQuadHalf d₀ ^ (k.val ^ 2)

theorem phaseMatrix₁_def (d₀ : ℕ) :
    phaseMatrix₁ d₀ = Matrix.diagonal fun k : ZMod d₀ ↦ pauliQuadHalf d₀ ^ (k.val ^ 2) := by rfl

@[simp]
theorem phaseMatrix₁_apply (d₀ : ℕ) (j k : ZMod d₀) :
    phaseMatrix₁ d₀ j k = if j = k then pauliQuadHalf d₀ ^ (k.val ^ 2) else 0 := by
  rw [phaseMatrix₁_def]; by_cases h : j = k <;> simp [h]

/-- Quadratic phase matrix `P_γ = P₁ ^ γ.val` on `ZMod d₀`. -/
noncomputable def phaseMatrix (d₀ : ℕ) [NeZero d₀] (γ : ZMod d₀) : Matrix (ZMod d₀) (ZMod d₀) ℂ :=
  phaseMatrix₁ d₀ ^ γ.val

theorem phaseMatrix_def (d₀ : ℕ) [NeZero d₀] (γ : ZMod d₀) :
    phaseMatrix d₀ γ = phaseMatrix₁ d₀ ^ γ.val := by rfl

theorem phaseMatrix_eq_diagonal (d₀ : ℕ) [NeZero d₀] (γ : ZMod d₀) :
    phaseMatrix d₀ γ =
      Matrix.diagonal fun k : ZMod d₀ ↦ pauliQuadHalf d₀ ^ (γ.val * k.val ^ 2) := by
  rw [phaseMatrix_def, phaseMatrix₁_def, Matrix.diagonal_pow]
  congr 1; funext k; rw [Pi.pow_apply, ← pow_mul, mul_comm (k.val ^ 2)]

@[simp]
theorem phaseMatrix_apply (d₀ : ℕ) [NeZero d₀] (γ j k : ZMod d₀) :
    phaseMatrix d₀ γ j k = if j = k then pauliQuadHalf d₀ ^ (γ.val * k.val ^ 2) else 0 := by
  rw [phaseMatrix_eq_diagonal]; by_cases h : j = k <;> simp [h]

theorem phaseMatrix₁_mem_unitaryGroup (d₀ : ℕ) [NeZero d₀] :
    phaseMatrix₁ d₀ ∈ Matrix.unitaryGroup (ZMod d₀) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, phaseMatrix₁_def,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext j k; by_cases hjk : j = k
  · subst hjk; simp only [Matrix.diagonal_apply_eq, Pi.star_apply, star_pow, Matrix.one_apply_eq]
    rw [← mul_pow, mul_comm (pauliQuadHalf d₀), star_mul_pauliQuadHalf, one_pow]
  · simp [hjk]

theorem phaseMatrix_mem_unitaryGroup (d₀ : ℕ) [NeZero d₀] (γ : ZMod d₀) :
    phaseMatrix d₀ γ ∈ Matrix.unitaryGroup (ZMod d₀) ℂ := by
  rw [phaseMatrix_def]; exact pow_mem (phaseMatrix₁_mem_unitaryGroup d₀) γ.val

/-- Single-qudit quadratic phase unitary `P_γ ∈ unitaryGroup (ZMod d₀) ℂ`. -/
noncomputable def phaseUnitary (d₀ : ℕ) [NeZero d₀] (γ : ZMod d₀) :
    Matrix.unitaryGroup (ZMod d₀) ℂ :=
  ⟨phaseMatrix d₀ γ, phaseMatrix_mem_unitaryGroup d₀ γ⟩

@[simp]
theorem coe_phaseUnitary (d₀ : ℕ) [NeZero d₀] (γ : ZMod d₀) :
    (phaseUnitary d₀ γ).1 = phaseMatrix d₀ γ := by rfl

theorem phaseMatrix_conj_weylHeisenberg (d₀ : ℕ) [NeZero d₀] (γ α β : ZMod d₀) :
    phaseMatrix d₀ γ * Matrix.weylHeisenberg α β * (phaseMatrix d₀ γ)ᴴ =
      pauliQuadHalf d₀ ^ (γ.val * α.val ^ 2) • Matrix.weylHeisenberg α (γ * α + β) := by
  ext j k
  rw [phaseMatrix_eq_diagonal, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.weylHeisenberg_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.weylHeisenberg_apply]
  by_cases hj : j = k + α
  · subst hj; simp only [↓reduceIte, Pi.star_apply, star_pow]
    have hcon : pauliQuadHalf d₀ ^ (γ.val * (k + α).val ^ 2) =
        pauliQuadHalf d₀ ^ (γ.val * k.val ^ 2) * WeylHeisenberg.rootOfUnity (γ * α * k) *
          pauliQuadHalf d₀ ^ (γ.val * α.val ^ 2) := by
      have hcast : ((k + α).val : ZMod d₀) = ((k.val + α.val : ℕ) : ZMod d₀) := by push_cast; simp
      rw [mul_comm γ.val, pow_mul, pauliQuadHalf_pow_sq_congr d₀ hcast, ← pow_mul,
        mul_comm _ γ.val, show γ.val * (k.val + α.val) ^ 2 =
          γ.val * k.val ^ 2 + 2 * (γ.val * α.val * k.val) + γ.val * α.val ^ 2 by ring,
        pow_add, pow_add, pow_mul (pauliQuadHalf d₀) 2, pauliQuadHalf_sq,
        WeylHeisenberg.rootOfUnity_pow, mul_one]
      push_cast; simp [mul_assoc]
    have hcancel : pauliQuadHalf d₀ ^ (γ.val * k.val ^ 2) *
        (star (pauliQuadHalf d₀)) ^ (γ.val * k.val ^ 2) = 1 := by
      rw [← mul_pow, mul_comm (pauliQuadHalf d₀), star_mul_pauliQuadHalf, one_pow]
    rw [hcon]
    calc (pauliQuadHalf d₀ ^ (γ.val * k.val ^ 2) * WeylHeisenberg.rootOfUnity (γ * α * k) *
            pauliQuadHalf d₀ ^ (γ.val * α.val ^ 2)) *
          WeylHeisenberg.rootOfUnity (β * k) * (star (pauliQuadHalf d₀)) ^ (γ.val * k.val ^ 2)
        = (pauliQuadHalf d₀ ^ (γ.val * k.val ^ 2) *
            (star (pauliQuadHalf d₀)) ^ (γ.val * k.val ^ 2)) *
            pauliQuadHalf d₀ ^ (γ.val * α.val ^ 2) *
            (WeylHeisenberg.rootOfUnity (γ * α * k) * WeylHeisenberg.rootOfUnity (β * k)) := by ring
      _ = pauliQuadHalf d₀ ^ (γ.val * α.val ^ 2) *
            WeylHeisenberg.rootOfUnity ((γ * α + β) * k) := by
          rw [hcancel, one_mul, ← WeylHeisenberg.rootOfUnity_add]; congr 2; ring
  · simp [hj]

theorem phaseMatrix₁_conj_quditShift (d₀ : ℕ) [NeZero d₀] :
    phaseMatrix₁ d₀ * Matrix.quditShift d₀ * (phaseMatrix₁ d₀)ᴴ =
      pauliQuadHalf d₀ • (Matrix.quditShift d₀ * Matrix.quditPhase d₀) := by
  rcases eq_or_ne d₀ 1 with rfl | hd1
  · ext j k; have h0 : ∀ x : ZMod 1, x = 0 := fun x ↦ Subsingleton.elim x 0
    have h1 : pauliHalfRoot 1 = 1 := by
      rw [pauliHalfRoot_of_odd (by decide : Odd 1), h0 1, WeylHeisenberg.rootOfUnity_zero]
    have hq : pauliQuadHalf 1 = 1 := by
      rw [pauliQuadHalf_def, ite_eq_right_iff.mpr (by decide)]; simp [h1]
    rw [h0 j, h0 k]; simp [hq, Matrix.mul_apply, h0]
  · have : Fact (1 < d₀) := ⟨by have := NeZero.ne d₀; omega⟩
    have h1val : (1 : ZMod d₀).val = 1 := ZMod.val_one d₀
    have h := phaseMatrix_conj_weylHeisenberg d₀ 1 1 0
    rw [phaseMatrix_def, h1val, pow_one, one_mul, one_pow, pow_one, mul_one, add_zero,
      Matrix.weylHeisenberg_one_zero] at h
    rw [h, Matrix.weylHeisenberg_def, h1val, pow_one, pow_one]

theorem phaseMatrix₁_conj_quditPhase (d₀ : ℕ) [NeZero d₀] :
    phaseMatrix₁ d₀ * Matrix.quditPhase d₀ * (phaseMatrix₁ d₀)ᴴ = Matrix.quditPhase d₀ := by
  rw [phaseMatrix₁_def, Matrix.quditPhase_def, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext k; rw [Pi.star_apply, star_pow]
  rw [mul_assoc, mul_comm (WeylHeisenberg.rootOfUnity k), ← mul_assoc, ← mul_pow,
    mul_comm (pauliQuadHalf d₀), star_mul_pauliQuadHalf, one_pow, one_mul]

end SingleQuditGates

section SiteLifts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private lemma eq_of_sitePerm_eq (d : ι → ℕ) (i : ι)
    {X Y : Matrix (QuditBasis d) (QuditBasis d) ℂ} (h : Matrix.sitePerm i X = Matrix.sitePerm i Y) :
    X = Y := by
  ext σ τ
  simpa only [Matrix.sitePerm_apply, Equiv.symm_apply_apply] using congr_fun₂ h
    (Matrix.piSplitRight i (fun j ↦ ZMod (d j)) σ)
    (Matrix.piSplitRight i (fun j ↦ ZMod (d j)) τ)

/-- Lift a single-site unitary `U₀` on site `i` into `Matrix.unitaryGroup (QuditBasis d) ℂ`. -/
noncomputable def liftSiteUnitary (d : ι → ℕ) [∀ j, NeZero (d j)] (i : ι)
    (U₀ : Matrix.unitaryGroup (ZMod (d i)) ℂ) : Matrix.unitaryGroup (QuditBasis d) ℂ :=
  ⟨Matrix.subsystemLift (α := fun j ↦ ZMod (d j)) i U₀.1, by
    rw [Matrix.mem_unitaryGroup_iff]
    change Matrix.subsystemLift (α := fun j ↦ ZMod (d j)) i U₀.1 *
        (Matrix.subsystemLift (α := fun j ↦ ZMod (d j)) i U₀.1)ᴴ = 1
    rw [← Matrix.subsystemLift_conjTranspose, ← Matrix.subsystemLift_mul,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp U₀.2,
      Matrix.subsystemLift_one]⟩

@[simp]
theorem coe_liftSiteUnitary (d : ι → ℕ) [∀ j, NeZero (d j)] (i : ι)
    (U₀ : Matrix.unitaryGroup (ZMod (d i)) ℂ) :
    (liftSiteUnitary d i U₀).1 = Matrix.subsystemLift (α := fun j ↦ ZMod (d j)) i U₀.1 := by rfl

theorem liftSiteUnitary_conj_multiWeyl (d : ι → ℕ) [∀ j, NeZero (d j)] (i : ι)
    (U₀ : Matrix.unitaryGroup (ZMod (d i)) ℂ) (α β : ∀ j, ZMod (d j)) {c : ℂ} {a' b' : ZMod (d i)}
    (h0 : U₀.1 * Matrix.weylHeisenberg (α i) (β i) * (U₀.1)ᴴ = c • Matrix.weylHeisenberg a' b') :
    (liftSiteUnitary d i U₀).1 * multiWeyl d α β * ((liftSiteUnitary d i U₀).1)ᴴ =
      c • multiWeyl d (Function.update α i a') (Function.update β i b') := by
  apply eq_of_sitePerm_eq d i
  rw [coe_liftSiteUnitary, ← Matrix.subsystemLift_conjTranspose, Matrix.sitePerm_mul,
    Matrix.sitePerm_mul, Matrix.sitePerm_smul, Matrix.sitePerm_subsystemLift_self,
    Matrix.sitePerm_subsystemLift_self, multiWeyl_def, Matrix.sitePerm_piKronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, h0,
    Matrix.kronecker_smul, multiWeyl_def, Matrix.sitePerm_piKronecker]
  simp only [Function.update_self]
  have hother : (fun j : {j : ι // j ≠ i} ↦ Matrix.weylHeisenberg (α j.1) (β j.1)) =
      fun j : {j : ι // j ≠ i} ↦
        Matrix.weylHeisenberg (Function.update α i a' j.1) (Function.update β i b' j.1) := by
    funext j; simp [Function.update_of_ne j.2]
  rw [hother]

/-- Single-site DFT Hadamard gate `Fᵢ ∈ cliffordGroup d`. -/
noncomputable def siteHadamard (d : ι → ℕ) [∀ j, NeZero (d j)] (i : ι) : cliffordGroup d :=
  ⟨liftSiteUnitary d i (hadamardUnitary (d i)),
    mem_cliffordGroup_of_conj_multiWeyl d _ fun α β ↦
      ⟨rootOfUnityCircle (-(α i * β i)), rootOfUnityCircle_mem_pauliScalarSubgroup d i _,
        Function.update α i (β i), Function.update β i (-α i),
        liftSiteUnitary_conj_multiWeyl d i (hadamardUnitary (d i)) α β (by
          rw [coe_hadamardUnitary, coe_rootOfUnityCircle]
          exact hadamardMatrix_conj_weylHeisenberg (d i) (α i) (β i))⟩⟩

@[simp]
theorem coe_siteHadamard (d : ι → ℕ) [∀ j, NeZero (d j)] (i : ι) :
    (siteHadamard d i).1 = liftSiteUnitary d i (hadamardUnitary (d i)) := by rfl

@[simp]
theorem cliffordSymplecticEquiv_siteHadamard (d : ι → ℕ) [∀ j, NeZero (d j)] (i : ι)
    (α β : ∀ j, ZMod (d j)) :
    cliffordSymplecticEquiv d (siteHadamard d i) (α, β) =
      (Function.update α i (β i), Function.update β i (-α i)) :=
  cliffordSymplecticEquiv_apply_eq_of_conj d (siteHadamard d i) <|
    liftSiteUnitary_conj_multiWeyl d i (hadamardUnitary (d i)) α β <| by
      rw [coe_hadamardUnitary]; exact hadamardMatrix_conj_weylHeisenberg (d i) (α i) (β i)

@[simp]
theorem cliffordSymplecticEquiv_siteHadamard_inv (d : ι → ℕ) [∀ j, NeZero (d j)] (i : ι)
    (α β : ∀ j, ZMod (d j)) :
    cliffordSymplecticEquiv d (siteHadamard d i)⁻¹ (α, β) =
      (Function.update α i (-β i), Function.update β i (α i)) := by
  rw [cliffordSymplecticEquiv_inv]
  exact (cliffordSymplecticEquiv d (siteHadamard d i)).symm_apply_eq.mpr (by
    rw [cliffordSymplecticEquiv_siteHadamard, Function.update_idem, Function.update_idem,
      Function.update_self, Function.update_self, neg_neg]
    exact Prod.ext (Function.update_eq_self i α).symm (Function.update_eq_self i β).symm)

/-- Single-site multiplier gate `M_{γ, i} ∈ cliffordGroup d`. -/
noncomputable def siteMul (d : ι → ℕ) [∀ j, NeZero (d j)] (i : ι) (γ : (ZMod (d i))ˣ) :
    cliffordGroup d :=
  ⟨liftSiteUnitary d i (mulUnitary (d i) γ),
    mem_cliffordGroup_of_conj_multiWeyl d _ fun α β ↦
      ⟨1, one_mem _, Function.update α i (((γ⁻¹ : (ZMod (d i))ˣ) : ZMod (d i)) * α i),
        Function.update β i ((γ : ZMod (d i)) * β i), by
        rw [Circle.coe_one]
        exact liftSiteUnitary_conj_multiWeyl d i (mulUnitary (d i) γ) α β (by
          rw [coe_mulUnitary, one_smul]; exact mulMatrix_conj_weylHeisenberg (d i) γ (α i) (β i))⟩⟩

@[simp]
theorem coe_siteMul (d : ι → ℕ) [∀ j, NeZero (d j)] (i : ι) (γ : (ZMod (d i))ˣ) :
    (siteMul d i γ).1 = liftSiteUnitary d i (mulUnitary (d i) γ) := by rfl

@[simp]
theorem cliffordSymplecticEquiv_siteMul (d : ι → ℕ) [∀ j, NeZero (d j)] (i : ι)
    (γ : (ZMod (d i))ˣ) (α β : ∀ j, ZMod (d j)) :
    cliffordSymplecticEquiv d (siteMul d i γ) (α, β) =
      (Function.update α i (((γ⁻¹ : (ZMod (d i))ˣ) : ZMod (d i)) * α i),
        Function.update β i ((γ : ZMod (d i)) * β i)) :=
  cliffordSymplecticEquiv_apply_eq_of_conj d (siteMul d i γ) <|
    liftSiteUnitary_conj_multiWeyl d i (mulUnitary (d i) γ) α β <| by
      rw [coe_mulUnitary, one_smul]; exact mulMatrix_conj_weylHeisenberg (d i) γ (α i) (β i)

/-- Single-site quadratic phase gate `P_{γ, i} ∈ cliffordGroup d`. -/
noncomputable def sitePhase (d : ι → ℕ) [∀ j, NeZero (d j)] (i : ι) (γ : ZMod (d i)) :
    cliffordGroup d :=
  ⟨liftSiteUnitary d i (phaseUnitary (d i) γ),
    mem_cliffordGroup_of_conj_multiWeyl d _ fun α β ↦
      ⟨pauliQuadHalfCircle (d i) ^ (γ.val * (α i).val ^ 2),
        by rw [pauliQuadHalfCircle_eq_pow]
           exact pow_mem (pow_mem (pauliHalfRootCircle_mem_pauliScalarSubgroup d i) _) _,
        Function.update α i (α i), Function.update β i (γ * α i + β i),
        liftSiteUnitary_conj_multiWeyl d i (phaseUnitary (d i) γ) α β (by
          rw [coe_phaseUnitary, Circle.coe_pow, coe_pauliQuadHalfCircle]
          exact phaseMatrix_conj_weylHeisenberg (d i) γ (α i) (β i))⟩⟩

@[simp]
theorem coe_sitePhase (d : ι → ℕ) [∀ j, NeZero (d j)] (i : ι) (γ : ZMod (d i)) :
    (sitePhase d i γ).1 = liftSiteUnitary d i (phaseUnitary (d i) γ) := by rfl

@[simp]
theorem cliffordSymplecticEquiv_sitePhase (d : ι → ℕ) [∀ j, NeZero (d j)] (i : ι)
    (γ : ZMod (d i)) (α β : ∀ j, ZMod (d j)) :
    cliffordSymplecticEquiv d (sitePhase d i γ) (α, β) =
      (α, Function.update β i (γ * α i + β i)) := by
  have h := cliffordSymplecticEquiv_apply_eq_of_conj d (sitePhase d i γ) <|
    liftSiteUnitary_conj_multiWeyl d i (phaseUnitary (d i) γ) α β <| by
      rw [coe_phaseUnitary]; exact phaseMatrix_conj_weylHeisenberg (d i) γ (α i) (β i)
  simpa [Function.update_eq_self] using h

end SiteLifts

/-! ### 3. Two-qudit controlled gate `D_{i,j}` and Erratum 2 -/

section ControlledGate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Canonical ring isomorphism `ZMod m ≃+* ZMod n` induced by `m = n`. -/
def castZMod {m n : ℕ} (h : m = n) : ZMod m ≃+* ZMod n := h ▸ RingEquiv.refl (ZMod m)

@[simp]
theorem castZMod_rfl {m : ℕ} (x : ZMod m) : castZMod (rfl : m = m) x = x := by rfl

private lemma castZMod_symm_eq {m n : ℕ} (h : m = n) :
    (castZMod h).symm = castZMod h.symm := by subst h; rfl

private lemma toRatAddCircle_castZMod {m n : ℕ} (h : m = n) (x : ZMod m) :
    ZMod.toRatAddCircle n (castZMod h x) = ZMod.toRatAddCircle m x := by subst h; rfl

/-- Permutation matrix of the two-qudit controlled shift `|σ⟩ ↦ |update σ j (σ j - σ i)⟩`. -/
def ctrlMatrix (d : ι → ℕ) (i j : ι) (heq : d i = d j) :
    Matrix (QuditBasis d) (QuditBasis d) ℂ :=
  Matrix.of fun τ σ ↦ if τ = Function.update σ j (σ j - castZMod heq (σ i)) then 1 else 0

theorem ctrlMatrix_def (d : ι → ℕ) (i j : ι) (heq : d i = d j) :
    ctrlMatrix d i j heq = Matrix.of fun τ σ ↦
      if τ = Function.update σ j (σ j - castZMod heq (σ i)) then 1 else 0 := by rfl

@[simp]
theorem ctrlMatrix_apply (d : ι → ℕ) (i j : ι) (heq : d i = d j) (τ σ : QuditBasis d) :
    ctrlMatrix d i j heq τ σ =
      if τ = Function.update σ j (σ j - castZMod heq (σ i)) then 1 else 0 := by rfl

omit [Fintype ι] in
private lemma ctrlPerm_leftInverse (d : ι → ℕ) {i j : ι} (hij : i ≠ j) (heq : d i = d j) :
    Function.LeftInverse (fun τ : QuditBasis d ↦ Function.update τ j (τ j + castZMod heq (τ i)))
      (fun σ ↦ Function.update σ j (σ j - castZMod heq (σ i))) := fun σ ↦ by
  ext k; by_cases hk : k = j <;> simp [hk, Function.update_of_ne hij]

omit [Fintype ι] in
private lemma ctrlPerm_rightInverse (d : ι → ℕ) {i j : ι} (hij : i ≠ j) (heq : d i = d j) :
    Function.RightInverse (fun τ : QuditBasis d ↦ Function.update τ j (τ j + castZMod heq (τ i)))
      (fun σ ↦ Function.update σ j (σ j - castZMod heq (σ i))) := fun τ ↦ by
  ext k; by_cases hk : k = j <;> simp [hk, Function.update_of_ne hij]

theorem ctrlMatrix_mul_conjTranspose_self (d : ι → ℕ) [∀ k, NeZero (d k)] (i j : ι) (hij : i ≠ j)
    (heq : d i = d j) : ctrlMatrix d i j heq * (ctrlMatrix d i j heq)ᴴ = 1 :=
  permMatrix_mul_conjTranspose_self (ctrlPerm_leftInverse d hij heq)
    (ctrlPerm_rightInverse d hij heq)

theorem ctrlMatrix_mem_unitaryGroup (d : ι → ℕ) [∀ k, NeZero (d k)] (i j : ι) (hij : i ≠ j)
    (heq : d i = d j) : ctrlMatrix d i j heq ∈ Matrix.unitaryGroup (QuditBasis d) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (ctrlMatrix_mul_conjTranspose_self d i j hij heq)

/-- Two-qudit controlled unitary `D_{i,j} ∈ unitaryGroup (QuditBasis d) ℂ`. -/
def ctrlUnitary (d : ι → ℕ) [∀ k, NeZero (d k)] (i j : ι) (hij : i ≠ j) (heq : d i = d j) :
    Matrix.unitaryGroup (QuditBasis d) ℂ :=
  ⟨ctrlMatrix d i j heq, ctrlMatrix_mem_unitaryGroup d i j hij heq⟩

@[simp]
theorem coe_ctrlUnitary (d : ι → ℕ) [∀ k, NeZero (d k)] (i j : ι) (hij : i ≠ j)
    (heq : d i = d j) : (ctrlUnitary d i j hij heq).1 = ctrlMatrix d i j heq := by rfl

theorem ctrlMatrix_conj_multiWeyl (d : ι → ℕ) [∀ k, NeZero (d k)] (i j : ι) (hij : i ≠ j)
    (heq : d i = d j) (α β : ∀ k, ZMod (d k)) :
    ctrlMatrix d i j heq * multiWeyl d α β * (ctrlMatrix d i j heq)ᴴ =
      multiWeyl d (Function.update α j (α j - castZMod heq (α i)))
        (Function.update β i (β i + castZMod heq.symm (β j))) := by
  ext τ₁ τ₂
  let g := fun τ : QuditBasis d ↦ Function.update τ j (τ j + castZMod heq (τ i))
  rw [ctrlMatrix_def, permMatrix_conj_entry (ctrlPerm_leftInverse d hij heq)
    (ctrlPerm_rightInverse d hij heq)]
  simp only [multiWeyl_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hother : ∏ k ∈ (Finset.univ.erase i).erase j,
        Matrix.weylHeisenberg (α k) (β k) (g τ₁ k) (g τ₂ k) =
      ∏ k ∈ (Finset.univ.erase i).erase j, Matrix.weylHeisenberg
        (Function.update α j (α j - castZMod heq (α i)) k)
        (Function.update β i (β i + castZMod heq.symm (β j)) k) (τ₁ k) (τ₂ k) :=
    Finset.prod_congr rfl fun k hk ↦ by
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      simp [g, Function.update_of_ne hki, Function.update_of_ne hkj]
  rw [hother, ← mul_assoc, ← mul_assoc]
  congr 1
  simp only [Function.update_of_ne hij, Function.update_of_ne hij.symm, Function.update_self,
    Matrix.weylHeisenberg_apply]
  by_cases hi : τ₁ i = τ₂ i + α i
  · have hj_iff : τ₁ j + castZMod heq (τ₁ i) = τ₂ j + castZMod heq (τ₂ i) + α j ↔
        τ₁ j = τ₂ j + (α j - castZMod heq (α i)) := by
      rw [hi, map_add]; constructor <;> intro h <;> linear_combination h
    by_cases hj : τ₁ j = τ₂ j + (α j - castZMod heq (α i))
    · rw [hj_iff.mpr hj]
      simp only [hi, ↓reduceIte, hj, rootOfUnity_eq_expCircle, ← TauCeti.expCircle.map_add_eq_mul]
      have hcast : ZMod.toRatAddCircle (d j) (β j * castZMod heq (τ₂ i)) =
          ZMod.toRatAddCircle (d i) (castZMod heq.symm (β j) * τ₂ i) := by
        rw [← toRatAddCircle_castZMod heq, map_mul (castZMod heq), ← castZMod_symm_eq heq,
          RingEquiv.apply_symm_apply]
      congr 1; rw [mul_add, map_add, add_mul, map_add, hcast]; abel
    · have hnj : ¬ τ₁ j + castZMod heq (τ₂ i + α i) = τ₂ j + castZMod heq (τ₂ i) + α j := by
        rw [← hi]; exact mt hj_iff.mp hj
      simp only [hi, hj, hnj, ↓reduceIte, mul_zero]
  · simp [hi]

/-- Two-qudit controlled gate `D_{i,j}` in `cliffordGroup d`. -/
def ctrlClifford (d : ι → ℕ) [∀ k, NeZero (d k)] (i j : ι) (hij : i ≠ j)
    (heq : d i = d j) : cliffordGroup d :=
  ⟨ctrlUnitary d i j hij heq,
    mem_cliffordGroup_of_conj_multiWeyl d _ fun α β ↦
      ⟨1, one_mem _, Function.update α j (α j - castZMod heq (α i)),
        Function.update β i (β i + castZMod heq.symm (β j)), by
        rw [Circle.coe_one, one_smul]; exact ctrlMatrix_conj_multiWeyl d i j hij heq α β⟩⟩

@[simp]
theorem coe_ctrlClifford (d : ι → ℕ) [∀ k, NeZero (d k)] (i j : ι) (hij : i ≠ j)
    (heq : d i = d j) : (ctrlClifford d i j hij heq).1 = ctrlUnitary d i j hij heq := by rfl

@[simp]
theorem cliffordSymplecticEquiv_ctrlClifford (d : ι → ℕ) [∀ k, NeZero (d k)] (i j : ι)
    (hij : i ≠ j) (heq : d i = d j) (α β : ∀ k, ZMod (d k)) :
    cliffordSymplecticEquiv d (ctrlClifford d i j hij heq) (α, β) =
      (Function.update α j (α j - castZMod heq (α i)),
        Function.update β i (β i + castZMod heq.symm (β j))) :=
  cliffordSymplecticEquiv_apply_eq_of_conj d (ctrlClifford d i j hij heq) <| by
    rw [coe_ctrlClifford, coe_ctrlUnitary, one_smul]
    exact ctrlMatrix_conj_multiWeyl d i j hij heq α β

@[simp]
theorem cliffordSymplecticEquiv_ctrlClifford_inv (d : ι → ℕ) [∀ k, NeZero (d k)] (i j : ι)
    (hij : i ≠ j) (heq : d i = d j) (α β : ∀ k, ZMod (d k)) :
    cliffordSymplecticEquiv d (ctrlClifford d i j hij heq)⁻¹ (α, β) =
      (Function.update α j (α j + castZMod heq (α i)),
        Function.update β i (β i - castZMod heq.symm (β j))) := by
  rw [cliffordSymplecticEquiv_inv]
  exact (cliffordSymplecticEquiv d (ctrlClifford d i j hij heq)).symm_apply_eq.mpr (by
    rw [cliffordSymplecticEquiv_ctrlClifford, Function.update_idem, Function.update_idem,
      Function.update_of_ne hij, Function.update_of_ne hij.symm, Function.update_self,
      Function.update_self, add_sub_cancel_right, sub_add_cancel]
    exact Prod.ext (Function.update_eq_self j α).symm (Function.update_eq_self i β).symm)

/-! #### Erratum 2: `D_{i,j}` symplectic matrix in L1510 -/

/-- Printed symplectic matrix `D_{i,j}` from `Qudit_codes_and_CFTs_arXiv.tex` (L1510). -/
def printedCtrlMatrix (d₀ : ℕ) : Matrix (Fin 4) (Fin 4) (ZMod d₀) :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 1]]

theorem printedCtrlMatrix_def (d₀ : ℕ) :
    printedCtrlMatrix d₀ =
      Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 1]] := by rfl

/-- Repaired symplectic matrix `D_{i,j}` matching `X^α₁ ⊗ X^α₂ ∘ Z^β₁ ⊗ Z^β₂` (L1506). -/
def repairedCtrlMatrix (d₀ : ℕ) : Matrix (Fin 4) (Fin 4) (ZMod d₀) :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 1], ![-1, 0, 1, 0], ![0, 0, 0, 1]]

theorem repairedCtrlMatrix_def (d₀ : ℕ) :
    repairedCtrlMatrix d₀ =
      Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 1], ![-1, 0, 1, 0], ![0, 0, 0, 1]] := by rfl

/-- Erratum 2 (singularity): `printedCtrlMatrix d₀` has rows 1 and 3 equal, hence `det = 0`. -/
theorem det_printedCtrlMatrix (d₀ : ℕ) : (printedCtrlMatrix d₀).det = 0 := by
  rw [printedCtrlMatrix_def, Matrix.det_succ_column_zero]
  simp [Matrix.submatrix, Matrix.det_fin_three]

/-- Repaired `repairedCtrlMatrix d₀` is unimodular (`det = 1`) for every `d₀`. -/
theorem det_repairedCtrlMatrix (d₀ : ℕ) : (repairedCtrlMatrix d₀).det = 1 := by
  rw [repairedCtrlMatrix_def, Matrix.det_succ_column_zero]
  simp [Fin.sum_univ_four, Matrix.submatrix, Matrix.det_fin_three]

/-- `repairedCtrlMatrix d₀` agrees with `ctrlClifford` on `(α₁, β₁, α₂, β₂)`. -/
theorem repairedCtrlMatrix_mulVec_eq_ctrlUnitary (d₀ : ℕ) [NeZero d₀] (α₁ β₁ α₂ β₂ : ZMod d₀) :
    let out := cliffordSymplecticEquiv (fun _ : Fin 2 ↦ d₀)
      (ctrlClifford (fun _ : Fin 2 ↦ d₀) 0 1 (by decide) rfl) (![α₁, α₂], ![β₁, β₂])
    (repairedCtrlMatrix d₀).mulVec ![α₁, β₁, α₂, β₂] =
      ![out.1 0, out.2 0, out.1 1, out.2 1] := by
  dsimp only; rw [cliffordSymplecticEquiv_ctrlClifford]
  ext k; fin_cases k <;>
    simp [repairedCtrlMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

/-- Erratum 2 (action mismatch): for `2 ≤ d₀`, `printedCtrlMatrix d₀` disagrees
with `ctrlClifford`. -/
theorem printedCtrlMatrix_mulVec_ne_ctrlUnitary {d₀ : ℕ} (hd : 2 ≤ d₀) :
    have : NeZero d₀ := ⟨by omega⟩
    let out := cliffordSymplecticEquiv (fun _ : Fin 2 ↦ d₀)
      (ctrlClifford (fun _ : Fin 2 ↦ d₀) 0 1 (by decide) rfl) (![1, 0], ![0, 0])
    (printedCtrlMatrix d₀).mulVec ![1, 0, 0, 0] ≠ ![out.1 0, out.2 0, out.1 1, out.2 1] := by
  have : NeZero d₀ := ⟨by omega⟩
  dsimp only; rw [cliffordSymplecticEquiv_ctrlClifford]; intro h
  have h2 := congrFun h 2
  have hlhs : (printedCtrlMatrix d₀).mulVec ![1, 0, 0, 0] 2 = 0 := by
    rw [printedCtrlMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp [Fin.isValue]
  have hrhs :
      (![Function.update (![1, 0] : Fin 2 → ZMod d₀) 1
          (![1, 0] 1 - castZMod (rfl : d₀ = d₀) (![1, 0] 0)) 0,
        Function.update (![0, 0] : Fin 2 → ZMod d₀) 0
          (![0, 0] 0 + castZMod (rfl : d₀ = d₀).symm (![0, 0] 1)) 0,
        Function.update (![1, 0] : Fin 2 → ZMod d₀) 1
          (![1, 0] 1 - castZMod (rfl : d₀ = d₀) (![1, 0] 0)) 1,
        Function.update (![0, 0] : Fin 2 → ZMod d₀) 0
          (![0, 0] 0 + castZMod (rfl : d₀ = d₀).symm (![0, 0] 1)) 1] : Fin 4 → ZMod d₀) 2 = -1 := by
    simp [Fin.isValue]
  have h1 : (1 : ZMod d₀) = 0 := by linear_combination hlhs.symm.trans (h2.trans hrhs)
  exact ((@ZMod.one_eq_zero_iff d₀).not.mpr (by omega)) h1

end ControlledGate

/-! ### 4. PEG and Generalized PEG lemmas -/

section PEG

private lemma pegs_at_site_nat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) [∀ j, NeZero (d j)] (i : ι) :
    ∀ s a b : ℕ, a < d i → b < d i → a + b = s →
      ∀ α β : ∀ j, ZMod (d j), α i = (a : ZMod (d i)) → β i = (b : ZMod (d i)) →
        ∃ U : cliffordGroup d, cliffordSymplecticEquiv d U (α, β) =
          (Function.update α i 0, Function.update β i (Nat.gcd a b : ZMod (d i))) := by
  intro s; induction s using Nat.strong_induction_on with | ind s ih =>
  intro a b ha hb hs α β hα hβ
  rcases eq_or_ne a 0 with rfl | ha0
  · refine ⟨1, Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)⟩ <;>
      · rcases eq_or_ne j i with rfl | hj
        · simp [hα, hβ]
        · simp [hj]
  · rcases eq_or_ne b 0 with rfl | hb0
    · refine ⟨(siteHadamard d i)⁻¹, Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)⟩ <;>
        · rcases eq_or_ne j i with rfl | hj
          · simp [hα, hβ]
          · simp [hj]
    · by_cases hle : a ≤ b
      · let q := b / a; let r := b % a
        have hr : r < a := Nat.mod_lt b (Nat.pos_of_ne_zero ha0)
        let P := sitePhase d i (-(q : ZMod (d i)))
        have hP : cliffordSymplecticEquiv d P (α, β) =
            (α, Function.update β i (r : ZMod (d i))) := by
          refine Prod.ext (by simp [P]) (funext fun j ↦ ?_)
          rcases eq_or_ne j i with rfl | hj
          · simp only [P, cliffordSymplecticEquiv_sitePhase, Function.update_self, hα, hβ]
            have hdiv :
                (b : ZMod (d j)) = (q : ZMod (d j)) * (a : ZMod (d j)) + (r : ZMod (d j)) := by
              have hnat : (b : ZMod (d j)) = ((q * a + r : ℕ) : ZMod (d j)) :=
                congrArg Nat.cast (by rw [Nat.mul_comm, Nat.div_add_mod])
              simpa [Nat.cast_add, Nat.cast_mul] using hnat
            rw [hdiv]; ring
          · simp [P, hj]
        obtain ⟨V, hV⟩ := ih (a + r) (by omega) a r ha (lt_trans hr ha) rfl α
          (Function.update β i (r : ZMod (d i))) hα (Function.update_self i _ β)
        exact ⟨V * P, by rw [cliffordSymplecticEquiv_mul, hP, hV, Function.update_idem,
          Nat.gcd_comm a r, ← Nat.gcd_rec a b]⟩
      · let q := a / b; let r := a % b
        have hr : r < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb0)
        let Q := (siteHadamard d i)⁻¹ * sitePhase d i (q : ZMod (d i)) * siteHadamard d i
        have hQ : cliffordSymplecticEquiv d Q (α, β) =
            (Function.update α i (r : ZMod (d i)), β) := by
          simp only [Q, cliffordSymplecticEquiv_mul, cliffordSymplecticEquiv_siteHadamard,
            cliffordSymplecticEquiv_sitePhase, cliffordSymplecticEquiv_siteHadamard_inv]
          refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ by by_cases hj : j = i <;> simp [hj])
          rcases eq_or_ne j i with rfl | hj
          · simp only [Function.update_self, hα, hβ]
            have hdiv :
                (a : ZMod (d j)) = (q : ZMod (d j)) * (b : ZMod (d j)) + (r : ZMod (d j)) := by
              have hnat : (a : ZMod (d j)) = ((q * b + r : ℕ) : ZMod (d j)) :=
                congrArg Nat.cast (by rw [Nat.mul_comm, Nat.div_add_mod])
              simpa [Nat.cast_add, Nat.cast_mul] using hnat
            rw [hdiv]; ring
          · simp [hj]
        obtain ⟨V, hV⟩ := ih (r + b) (by omega) r b (lt_trans hr hb) hb rfl
          (Function.update α i (r : ZMod (d i))) β (Function.update_self i _ α) hβ
        exact ⟨V * Q, by rw [cliffordSymplecticEquiv_mul, hQ, hV, Function.update_idem,
          ← Nat.gcd_rec b a, Nat.gcd_comm]⟩

theorem pegs_at_site {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) [∀ j, NeZero (d j)] (i : ι) (α β : ∀ j, ZMod (d j)) :
    ∃ U : cliffordGroup d, cliffordSymplecticEquiv d U (α, β) =
      (Function.update α i 0, Function.update β i (Nat.gcd (α i).val (β i).val : ZMod (d i))) :=
  pegs_at_site_nat d i ((α i).val + (β i).val) (α i).val (β i).val
    (ZMod.val_lt _) (ZMod.val_lt _) rfl α β (ZMod.natCast_zmod_val _).symm
    (ZMod.natCast_zmod_val _).symm

/-- Single-qudit PEG Lemma (`Qudit_codes_and_CFTs_arXiv.tex`, L1490). -/
theorem pegs_single (d₀ : ℕ) [NeZero d₀] (α β : ZMod d₀) :
    ∃ U : cliffordGroup (fun _ : Unit ↦ d₀),
      cliffordSymplecticEquiv (fun _ : Unit ↦ d₀) U (fun _ ↦ α, fun _ ↦ β) =
        (0, fun _ ↦ (Nat.gcd α.val β.val : ZMod d₀)) := by
  obtain ⟨U, hU⟩ := pegs_at_site (fun _ : Unit ↦ d₀) () (fun _ ↦ α) (fun _ ↦ β)
  exact ⟨U, hU.trans (by ext x <;> simp)⟩

/-- Matrix-conjugation form of `pegs_single` up to a Pauli phase scalar. -/
theorem pegs_single_conj (d₀ : ℕ) [NeZero d₀] (α β : ZMod d₀) :
    ∃ U : cliffordGroup (fun _ : Unit ↦ d₀), ∃ c ∈ pauliScalarSubgroup (fun _ : Unit ↦ d₀),
      U.1.1 * multiWeyl (fun _ : Unit ↦ d₀) (fun _ ↦ α) (fun _ ↦ β) * (U.1.1)ᴴ =
        (c : ℂ) • multiWeyl (fun _ : Unit ↦ d₀) 0 (fun _ ↦ (Nat.gcd α.val β.val : ZMod d₀)) := by
  obtain ⟨U, hU⟩ := pegs_single d₀ α β
  obtain ⟨c, hc, hconj⟩ := cliffordConj_multiWeyl_of_symplectic _ U (fun _ ↦ α) (fun _ ↦ β)
  exact ⟨U, c, hc, by simpa [hU] using hconj⟩

private lemma gcd_sub_right {a b : ℕ} (h : b ≤ a) : Nat.gcd (a - b) b = Nat.gcd a b := by
  refine Nat.dvd_antisymm (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
    (Nat.dvd_gcd (Nat.dvd_sub (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
      (Nat.gcd_dvd_right _ _))
  have hdvd := (Nat.dvd_add_left (Nat.gcd_dvd_right (a - b) b)).mpr (Nat.gcd_dvd_left (a - b) b)
  rwa [Nat.sub_add_cancel h] at hdvd

private lemma twoSite_reduce_Z {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d₀ : ℕ) [NeZero d₀] {i₀ j : ι} (hji : j ≠ i₀) :
    ∀ s a b : ℕ, a < d₀ → b < d₀ → a + b = s →
      ∀ β : ι → ZMod d₀, β j = (a : ZMod d₀) → β i₀ = (b : ZMod d₀) →
        ∃ U : cliffordGroup (fun _ : ι ↦ d₀),
          cliffordSymplecticEquiv (fun _ : ι ↦ d₀) U (0, β) =
            (0, Function.update (Function.update β j 0) i₀ (Nat.gcd a b : ZMod d₀)) := by
  intro s; induction s using Nat.strong_induction_on with | ind s ih =>
  intro a b ha hb hs β hβj hβi; let d : ι → ℕ := fun _ ↦ d₀
  rcases eq_or_ne a 0 with rfl | ha0
  · refine ⟨1, Prod.ext (by simp) (funext fun k ↦ ?_)⟩
    by_cases hki : k = i₀
    · simp [hki, hβi]
    · by_cases hkj : k = j
      · simp [hkj, hji, hβj]
      · simp [hki, hkj]
  · rcases eq_or_ne b 0 with rfl | hb0
    · refine ⟨(ctrlClifford d j i₀ hji rfl)⁻¹ * ctrlClifford d i₀ j hji.symm rfl, ?_⟩
      dsimp only [d]
      rw [cliffordSymplecticEquiv_mul, cliffordSymplecticEquiv_ctrlClifford,
        cliffordSymplecticEquiv_ctrlClifford_inv]
      refine Prod.ext (by ext k; simp) (funext fun k ↦ ?_)
      by_cases hki : k = i₀ <;> by_cases hkj : k = j <;> simp [hki, hkj, hji, hji.symm, hβi, hβj]
    · by_cases hle : b ≤ a
      · let D := (ctrlClifford d j i₀ hji rfl)⁻¹
        have hD : cliffordSymplecticEquiv d D (0, β) =
            (0, Function.update β j ((a - b : ℕ) : ZMod d₀)) := by
          refine Prod.ext (by ext k; simp [D]) (funext fun k ↦ ?_)
          by_cases hkj : k = j <;> simp [D, hkj, hβj, hβi, Nat.cast_sub hle]
        obtain ⟨V, hV⟩ := ih ((a - b) + b) (by omega) (a - b) b
          (lt_of_le_of_lt (Nat.sub_le a b) ha) hb rfl
          (Function.update β j ((a - b : ℕ) : ZMod d₀)) (Function.update_self _ _ _)
          (by rw [Function.update_of_ne hji.symm, hβi])
        exact ⟨V * D, by rw [cliffordSymplecticEquiv_mul, hD, hV, Function.update_idem,
          gcd_sub_right hle]⟩
      · have hlt : a < b := Nat.lt_of_not_le hle
        let D := (ctrlClifford d i₀ j hji.symm rfl)⁻¹
        have hD : cliffordSymplecticEquiv d D (0, β) =
            (0, Function.update β i₀ ((b - a : ℕ) : ZMod d₀)) := by
          refine Prod.ext (by ext k; simp [D]) (funext fun k ↦ ?_)
          by_cases hki : k = i₀ <;> simp [D, hki, hβi, hβj, Nat.cast_sub hlt.le]
        obtain ⟨V, hV⟩ := ih (a + (b - a)) (by omega) a (b - a) ha
          (lt_of_le_of_lt (Nat.sub_le b a) hb) rfl
          (Function.update β i₀ ((b - a : ℕ) : ZMod d₀))
          (by rw [Function.update_of_ne hji, hβj]) (Function.update_self _ _ _)
        exact ⟨V * D, by rw [cliffordSymplecticEquiv_mul, hD, hV, Function.update_comm hji.symm,
          Function.update_idem, Nat.gcd_comm a (b - a), gcd_sub_right hlt.le, Nat.gcd_comm]⟩

/-- Greatest common divisor of all `(α j).val` and `(β j).val` over `j : Fin n`. -/
def abelianPauliGcd (d₀ : ℕ) {n : ℕ} (α β : Fin n → ZMod d₀) : ℕ :=
  (List.ofFn fun j ↦ Nat.gcd (α j).val (β j).val).foldr Nat.gcd 0

theorem abelianPauliGcd_def (d₀ : ℕ) {n : ℕ} (α β : Fin n → ZMod d₀) :
    abelianPauliGcd d₀ α β = (List.ofFn fun j ↦ Nat.gcd (α j).val (β j).val).foldr Nat.gcd 0 := by
  rfl

private lemma dvd_foldr_gcd_iff (k : ℕ) : ∀ l : List ℕ, k ∣ l.foldr Nat.gcd 0 ↔ ∀ x ∈ l, k ∣ x
  | [] => by simp
  | a :: l => by rw [List.foldr_cons, Nat.dvd_gcd_iff, dvd_foldr_gcd_iff k l]; simp

theorem abelianPauliGcd_dvd_iff (d₀ : ℕ) {n : ℕ} (α β : Fin n → ZMod d₀) (k : ℕ) :
    k ∣ abelianPauliGcd d₀ α β ↔ ∀ j : Fin n, k ∣ (α j).val ∧ k ∣ (β j).val := by
  rw [abelianPauliGcd_def, dvd_foldr_gcd_iff]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, Nat.dvd_gcd_iff]

private lemma gcd_val_lt {d₀ : ℕ} [NeZero d₀] (x y : ZMod d₀) : Nat.gcd x.val y.val < d₀ := by
  rcases eq_or_ne x.val 0 with h0 | h0
  · simp [h0, ZMod.val_lt]
  · exact lt_of_le_of_lt (Nat.gcd_le_left _ (Nat.pos_of_ne_zero h0)) (ZMod.val_lt _)

/-- Generalized PEG Lemma (`Qudit_codes_and_CFTs_arXiv.tex`, L1545). -/
theorem generalized_peg {n : ℕ} (d₀ : ℕ) [NeZero d₀]
    (α β : Fin n → ZMod d₀) (i₀ : Fin n) :
    ∃ U : cliffordGroup (fun _ : Fin n ↦ d₀),
      cliffordSymplecticEquiv (fun _ : Fin n ↦ d₀) U (α, β) =
        (0, Pi.single i₀ (abelianPauliGcd d₀ α β : ZMod d₀)) := by
  classical
  let d : Fin n → ℕ := fun _ ↦ d₀
  have hstep1 : ∀ s : Finset (Fin n), ∃ U : cliffordGroup d,
      cliffordSymplecticEquiv d U (α, β) =
        (fun j ↦ if j ∈ s then 0 else α j,
          fun j ↦ if j ∈ s then (Nat.gcd (α j).val (β j).val : ZMod d₀) else β j) := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert j s hjs ih =>
      obtain ⟨U, hU⟩ := ih; obtain ⟨V, hV⟩ := pegs_at_site d j _ _
      refine ⟨V * U, ?_⟩; rw [cliffordSymplecticEquiv_mul, hU, hV]
      ext k <;> by_cases hkj : k = j <;> simp [hkj, hjs]
  obtain ⟨U₁, hU₁⟩ := hstep1 Finset.univ
  let β₁ : Fin n → ZMod d₀ := fun j ↦ (Nat.gcd (α j).val (β j).val : ZMod d₀)
  have hU₁' : cliffordSymplecticEquiv d U₁ (α, β) = (0, β₁) :=
    hU₁.trans (Prod.ext (funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ _)).elim)
      (funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ _)).elim))
  have hβ₁_val : ∀ j : Fin n, (β₁ j).val = Nat.gcd (α j).val (β j).val := fun j ↦ by
    simp [β₁, ZMod.val_natCast, Nat.mod_eq_of_lt (gcd_val_lt _ _)]
  have hstep2 : ∀ s : Finset (Fin n), i₀ ∉ s → ∀ γ : Fin n → ZMod d₀,
      ∃ U : cliffordGroup d, ∃ g : ℕ, g < d₀ ∧
        (∀ k, k ∣ g ↔ k ∣ (γ i₀).val ∧ ∀ j ∈ s, k ∣ (γ j).val) ∧
        cliffordSymplecticEquiv d U (0, γ) =
          (0, fun m ↦ if m = i₀ then (g : ZMod d₀) else if m ∈ s then 0 else γ m) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      intro _ γ
      refine ⟨1, (γ i₀).val, ZMod.val_lt _, by simp, Prod.ext (by simp) (funext fun m ↦ ?_)⟩
      by_cases h : m = i₀
      · subst h; simp
      · simp [h]
    | insert j s hjs ih =>
      intro hi₀ γ
      have hji : j ≠ i₀ := fun h ↦ hi₀ (h ▸ Finset.mem_insert_self j s)
      obtain ⟨U, g, hgd, hg_dvd, hU⟩ := ih (fun h ↦ hi₀ (Finset.mem_insert_of_mem h)) γ
      let γ' : Fin n → ZMod d₀ :=
        fun m ↦ if m = i₀ then (g : ZMod d₀) else if m ∈ s then 0 else γ m
      have hγ'i : γ' i₀ = (g : ZMod d₀) := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
      have hγ'j : γ' j = γ j := by simp [γ', hji, hjs]
      obtain ⟨V, hV⟩ := twoSite_reduce_Z d₀ hji ((γ' j).val + (γ' i₀).val) (γ' j).val (γ' i₀).val
        (ZMod.val_lt _) (ZMod.val_lt _) rfl γ' (ZMod.natCast_zmod_val _).symm
        (ZMod.natCast_zmod_val _).symm
      refine ⟨V * U, Nat.gcd (γ' j).val (γ' i₀).val, gcd_val_lt _ _, ?_, ?_⟩
      · intro k; rw [Nat.dvd_gcd_iff, hγ'j, hγ'i, ZMod.val_natCast, Nat.mod_eq_of_lt hgd, hg_dvd k]
        simp only [Finset.mem_insert, forall_eq_or_imp]; tauto
      · rw [cliffordSymplecticEquiv_mul, hU, hV]; refine Prod.ext rfl (funext fun m ↦ ?_)
        by_cases hmi : m = i₀ <;> by_cases hmj : m = j <;> simp [γ', hmi, hmj, hji]
  obtain ⟨U₂, g, _, hg_dvd, hU₂⟩ :=
    hstep2 (Finset.univ.erase i₀) (Finset.notMem_erase i₀ Finset.univ) β₁
  have hg_dvd_g : g ∣ abelianPauliGcd d₀ α β := (abelianPauliGcd_dvd_iff d₀ α β g).mpr fun j ↦ by
    rw [← Nat.dvd_gcd_iff, ← hβ₁_val j]; by_cases hji : j = i₀
    · subst hji; exact ((hg_dvd g).mp dvd_rfl).1
    · exact ((hg_dvd g).mp dvd_rfl).2 j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  have hg_dvd_gcd : abelianPauliGcd d₀ α β ∣ g := (hg_dvd _).mpr
    ⟨by rw [hβ₁_val, Nat.dvd_gcd_iff]; exact (abelianPauliGcd_dvd_iff d₀ α β _).mp dvd_rfl i₀,
     fun j _ ↦ by
       rw [hβ₁_val, Nat.dvd_gcd_iff]; exact (abelianPauliGcd_dvd_iff d₀ α β _).mp dvd_rfl j⟩
  have hg_eq : g = abelianPauliGcd d₀ α β := Nat.dvd_antisymm hg_dvd_g hg_dvd_gcd
  refine ⟨U₂ * U₁, ?_⟩; rw [cliffordSymplecticEquiv_mul, hU₁', hU₂]
  refine Prod.ext rfl (funext fun j ↦ ?_)
  by_cases hji : j = i₀ <;> simp [hji, hg_eq]

/-- Matrix-conjugation form of `generalized_peg` up to a Pauli phase scalar. -/
theorem generalized_peg_conj {n : ℕ} (d₀ : ℕ) [NeZero d₀]
    (α β : Fin n → ZMod d₀) (i₀ : Fin n) :
    ∃ U : cliffordGroup (fun _ : Fin n ↦ d₀),
      ∃ c ∈ pauliScalarSubgroup (fun _ : Fin n ↦ d₀),
        U.1.1 * multiWeyl (fun _ : Fin n ↦ d₀) α β * (U.1.1)ᴴ =
          (c : ℂ) • multiWeyl (fun _ : Fin n ↦ d₀) 0
            (Pi.single i₀ (abelianPauliGcd d₀ α β : ZMod d₀)) := by
  obtain ⟨U, hU⟩ := generalized_peg d₀ α β i₀
  obtain ⟨c, hc, hconj⟩ := cliffordConj_multiWeyl_of_symplectic _ U α β
  exact ⟨U, c, hc, by simpa [hU] using hconj⟩

/-- Normalized Generalized PEG (`Qudit_codes_and_CFTs_arXiv.tex`, Eq. 1556): when
`Nat.Coprime (abelianPauliGcd d₀ α β) d₀`, conjugates `(α, β)` to `singleSiteZ _ i₀`. -/
theorem generalized_peg_normalized {n : ℕ} (d₀ : ℕ) [NeZero d₀]
    (α β : Fin n → ZMod d₀) (i₀ : Fin n) (hcop : Nat.Coprime (abelianPauliGcd d₀ α β) d₀) :
    ∃ U : cliffordGroup (fun _ : Fin n ↦ d₀),
      cliffordSymplecticEquiv (fun _ : Fin n ↦ d₀) U (α, β) = (0, Pi.single i₀ 1) ∧
      ∃ c ∈ pauliScalarSubgroup (fun _ : Fin n ↦ d₀),
        U.1.1 * multiWeyl (fun _ : Fin n ↦ d₀) α β * (U.1.1)ᴴ =
          (c : ℂ) • (singleSiteZ (fun _ : Fin n ↦ d₀) i₀).1 := by
  obtain ⟨U₀, hU₀⟩ := generalized_peg d₀ α β i₀
  let U : cliffordGroup (fun _ : Fin n ↦ d₀) :=
    siteMul (fun _ : Fin n ↦ d₀) i₀ (ZMod.unitOfCoprime (abelianPauliGcd d₀ α β) hcop)⁻¹ * U₀
  have hsymp : cliffordSymplecticEquiv (fun _ : Fin n ↦ d₀) U (α, β) = (0, Pi.single i₀ 1) := by
    rw [cliffordSymplecticEquiv_mul, hU₀, cliffordSymplecticEquiv_siteMul]
    refine Prod.ext (by ext j; simp) (funext fun j ↦ ?_)
    by_cases hji : j = i₀ <;> simp [hji, ZMod.coe_unitOfCoprime]
  obtain ⟨c, hc, hconj⟩ := cliffordConj_multiWeyl_of_symplectic _ U α β
  rw [hsymp] at hconj
  have hsingle : multiWeyl (fun _ : Fin n ↦ d₀) 0 (Pi.single i₀ 1) =
      (singleSiteZ (fun _ : Fin n ↦ d₀) i₀).1 := by
    rw [coe_singleSiteZ, ← Matrix.weylHeisenberg_zero_one,
      subsystemLift_weylHeisenberg (fun _ : Fin n ↦ d₀) i₀ 0 1, Pi.single_zero]
  exact ⟨U, hsymp, c, hc, hsingle ▸ hconj⟩

/-- Additive-order variant of `generalized_peg_normalized`: `addOrderOf (α, β) = d₀` implies
Clifford conjugation to `singleSiteZ _ i₀`. -/
theorem generalized_peg_normalized_of_addOrderOf {n : ℕ} (d₀ : ℕ) [NeZero d₀]
    (α β : Fin n → ZMod d₀) (i₀ : Fin n) (hord : addOrderOf (α, β) = d₀) :
    ∃ U : cliffordGroup (fun _ : Fin n ↦ d₀),
      cliffordSymplecticEquiv (fun _ : Fin n ↦ d₀) U (α, β) = (0, Pi.single i₀ 1) ∧
      ∃ c ∈ pauliScalarSubgroup (fun _ : Fin n ↦ d₀),
        U.1.1 * multiWeyl (fun _ : Fin n ↦ d₀) α β * (U.1.1)ᴴ =
          (c : ℂ) • (singleSiteZ (fun _ : Fin n ↦ d₀) i₀).1 := by
  let g := abelianPauliGcd d₀ α β; let k := Nat.gcd g d₀
  have hkd : k ∣ d₀ := Nat.gcd_dvd_right g d₀
  have hkpos : 0 < k := Nat.gcd_pos_of_pos_right g (Nat.pos_of_ne_zero (NeZero.ne d₀))
  have hqpos : 0 < d₀ / k :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne d₀)) hkd) hkpos
  have hsmul : (d₀ / k) • (α, β) = 0 := by
    have hk_dvd := (abelianPauliGcd_dvd_iff d₀ α β k).mp (Nat.gcd_dvd_left g d₀)
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · obtain ⟨m, hm⟩ := (hk_dvd j).1
      change (d₀ / k) • α j = 0
      rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val (α j), hm, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact ⟨m, by rw [← mul_assoc, Nat.div_mul_cancel hkd]⟩
    · obtain ⟨m, hm⟩ := (hk_dvd j).2
      change (d₀ / k) • β j = 0
      rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val (β j), hm, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact ⟨m, by rw [← mul_assoc, Nat.div_mul_cancel hkd]⟩
  have hdvd : d₀ ∣ d₀ / k := by
    have h := addOrderOf_dvd_of_nsmul_eq_zero hsmul; rwa [hord] at h
  have hle : d₀ ≤ d₀ / k := Nat.le_of_dvd hqpos hdvd
  have hkd1 : k * (d₀ / k) = d₀ := Nat.mul_div_cancel' hkd
  exact generalized_peg_normalized d₀ α β i₀ (by change k = 1; nlinarith)

end PEG

end Papers.arxiv_2311_13680

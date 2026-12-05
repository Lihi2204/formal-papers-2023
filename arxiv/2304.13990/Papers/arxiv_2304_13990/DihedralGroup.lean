module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed Sadegh Gholami, Yousef Zamani,
   "Cartesian symmetry classes associated with certain subgroups of S_m", arXiv:2304.13990,
   https://arxiv.org/abs/2304.13990. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Papers.arxiv_2304_13990.DihedralCharacters
public import Papers.arxiv_2304_13990.OrthogonalBasis

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Dihedral Cartesian Symmetry Classes: Dimensions and O-Bases

Develops Section 4 of Gholami and Zamani (`arXiv:2304.13990`), determining the dimensions and
the existence of orthogonal bases of standard symmetrized vectors ($O$-bases) for Cartesian
symmetry classes associated with the dihedral group $D_{2m} \le S_m$ ($m \ge 3$).

## Main declarations

- `dihedralSubgroupChar` and `charInner_stabilizer_dihedralZero`: character transfer and stabilizer
  inner-product formula $[\chi, 1_{G_0}] = \frac{1}{2}(\chi(1) + \chi(s))$ (Equation (4)).
- `finrank_cartesianSymmetryClass_dihedral_even` and `finrank_cartesianSymmetryClass_dihedral_odd`:
  dimensions of $V^\chi(D_{2m})$ for all irreducible characters $\chi$ in the even and odd cases
  (Theorem 4.1).
- `hasOBasis_dihedralTwoDimChar_iff`: necessary and sufficient $2$-adic divisibility condition
  $4 \cdot 2^{v_2(h)} \mid m$ for $V^{\psi_h}(D_{2m})$ ($0 < h < m/2$) to admit an $O$-basis
  (Theorem 4.2).
- `ambientHasOBasis_dihedral_iff`: $\times^m V$ ($\dim V \ge 2$) admits an $O$-basis for $D_{2m}$
  ($m \ge 3$) if and only if $m$ is a power of $2$ (Corollary 4.3).
- `remark_dihedralEight_sharpness` and `example_dihedralPrime_converse_false`: sharpness of the
  norm lower bound $\sqrt{2}/2$ at $D_8 \le S_4$ (Remark 4.4) and counterexamples
  $D_{2q} \le S_q$ ($q > 3$ prime) showing that $\|f_{i0}^{\psi_h}\| < \sqrt{2}/2$ does not imply
  existence of an $O$-basis (Example 4.5).

## Source correspondence

- Section 4 (`Cartesian_Symmetry_Classes_1402_09_10.tex`, lines 472–551): Equation (4), Theorem
  4.1, Theorem 4.2, Corollary 4.3, Remark 4.4,
  and Example 4.5.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_13990

open scoped InnerProductSpace BigOperators

noncomputable section

/-- Local `Fintype` instance on subgroups of permutations of a finite type. -/
local instance instFintypeSubgroupPermDihedral {α : Type*} [Finite α]
    (H : Subgroup (Equiv.Perm α)) : Fintype H :=
  Fintype.ofFinite H

local instance instFactPrimeTwoDihedral : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

/-! ### Dimensions of Dihedral Cartesian Symmetry Classes -/

section DihedralDimension

variable {ι : Type*} [Fintype ι]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Transfer a character of `DihedralGroup m` along `dihedralMulEquivSubgroup hm` to a character
of `dihedralPermSubgroup m`. -/
def dihedralSubgroupChar {m : ℕ} (hm : 3 ≤ m) (χ : DihedralGroup m → ℂ) :
    dihedralPermSubgroup m → ℂ :=
  fun g ↦ χ ((dihedralMulEquivSubgroup hm).symm g)

@[simp]
theorem dihedralSubgroupChar_apply {m : ℕ} (hm : 3 ≤ m) (χ : DihedralGroup m → ℂ)
    (d : DihedralGroup m) :
    dihedralSubgroupChar hm χ (dihedralMulEquivSubgroup hm d) = χ d := by
  simp [dihedralSubgroupChar]

private lemma isIrreducible_comp_mulEquiv {G H W : Type*} [Group G] [Group H]
    [AddCommGroup W] [Module ℂ W] (e : G ≃* H) (ρ : Representation ℂ H W)
    (hirr : Representation.IsIrreducible ρ) :
    Representation.IsIrreducible (ρ.comp e.toMonoidHom) := by
  let ρ' : Representation ℂ G W := ρ.comp e.toMonoidHom
  have hnt : Nontrivial (Subrepresentation ρ') := by
    refine ⟨⟨⊥, ⊤, fun heq ↦ ?_⟩⟩
    have hnt0 : Nontrivial (Subrepresentation ρ) := hirr.toNontrivial
    have hsub : Subsingleton (Subrepresentation ρ') := subsingleton_of_bot_eq_top heq
    obtain ⟨A, B, hAB⟩ := exists_pair_ne (Subrepresentation ρ)
    apply hAB
    let lift (S : Subrepresentation ρ) : Subrepresentation ρ' :=
      { toSubmodule := S.toSubmodule
        apply_mem_toSubmodule := fun g _ hv ↦ S.apply_mem_toSubmodule (e g) hv }
    have hbot : lift A = ⊥ := Subsingleton.elim _ _
    have htop : lift B = ⊥ := Subsingleton.elim _ _
    exact Subrepresentation.toSubmodule_injective
      ((congrArg Subrepresentation.toSubmodule hbot).trans
        (congrArg Subrepresentation.toSubmodule htop).symm)
  refine ⟨fun S ↦ ?_⟩
  let S' : Subrepresentation ρ :=
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule := fun h _ hv ↦ by
        simpa [ρ'] using S.apply_mem_toSubmodule (e.symm h) hv }
  rcases hirr.eq_bot_or_eq_top S' with hbot | htop
  · have hbot' : S'.toSubmodule = (⊥ : Subrepresentation ρ).toSubmodule := congrArg _ hbot
    exact Or.inl (Subrepresentation.toSubmodule_injective hbot')
  · have htop' : S'.toSubmodule = (⊤ : Subrepresentation ρ).toSubmodule := congrArg _ htop
    exact Or.inr (Subrepresentation.toSubmodule_injective htop')

/-- Pulling back or pushing forward along `dihedralMulEquivSubgroup hm` preserves irreducibility
of complex characters. -/
theorem isIrreducibleCharacter_dihedralSubgroupChar_iff {m : ℕ} (hm : 3 ≤ m)
    (χ : DihedralGroup m → ℂ) :
    IsIrreducibleCharacter (dihedralPermSubgroup m) (dihedralSubgroupChar hm χ) ↔
      IsIrreducibleCharacter (DihedralGroup m) χ := by
  let e := dihedralMulEquivSubgroup hm
  constructor
  · rintro ⟨W, _, _, _, ρ, hirr, hchar⟩
    refine ⟨W, inferInstance, inferInstance, inferInstance, ρ.comp e.toMonoidHom,
      isIrreducible_comp_mulEquiv e ρ hirr, funext fun d ↦ ?_⟩
    have h := congrFun hchar (e d)
    simpa only [dihedralSubgroupChar_apply, e, Representation.character, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom] using h
  · rintro ⟨W, _, _, _, ρ, hirr, hchar⟩
    refine ⟨W, inferInstance, inferInstance, inferInstance, ρ.comp e.symm.toMonoidHom,
      isIrreducible_comp_mulEquiv e.symm ρ hirr, funext fun g ↦ ?_⟩
    have h := congrFun hchar (e.symm g)
    simpa only [dihedralSubgroupChar, e, Representation.character, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom] using h

private theorem charInner_stabilizer_smul {G α : Type*} [Group G] [Finite G] [MulAction G α]
    {χ : G → ℂ} (hχ : IsIrreducibleCharacter G χ) (σ : G) (x : α)
    [Fintype (MulAction.stabilizer G x)] [Fintype (MulAction.stabilizer G (σ • x))] :
    charInner (MulAction.stabilizer G (σ • x)) (fun g ↦ χ g.1) 1 =
      charInner (MulAction.stabilizer G x) (fun g ↦ χ g.1) 1 := by
  have := Fintype.ofFinite G
  let φ : MulAction.stabilizer G x ≃ MulAction.stabilizer G (σ • x) :=
    { toFun := fun g ↦ ⟨σ * g.1 * σ⁻¹, by
        rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul,
          MulAction.mem_stabilizer_iff.mp g.2]⟩
      invFun := fun g ↦ ⟨σ⁻¹ * g.1 * σ, by
        rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul,
          MulAction.mem_stabilizer_iff.mp g.2, inv_smul_smul]⟩
      left_inv := fun g ↦ Subtype.ext (by group)
      right_inv := fun g ↦ Subtype.ext (by group) }
  rw [charInner_one, charInner_one, Fintype.card_congr φ]
  exact congrArg _ (Fintype.sum_equiv φ (fun g ↦ χ g.1) (fun g ↦ χ g.1)
    fun g ↦ (hχ.conj g.1 σ).symm).symm

/-- Character inner product $[\chi, 1_{G_0}] = \frac{1}{2}(\chi(1) + \chi(s))$ for the stabilizer
$G_0 = \{1, s\}$ of $0$ in $D_{2m}$ ($m \ge 3$). -/
theorem charInner_stabilizer_dihedralZero {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {χ : dihedralPermSubgroup m → ℂ} :
    charInner (MulAction.stabilizer (dihedralPermSubgroup m) (0 : ZMod m))
      (fun g ↦ χ g.1) 1 =
      (2 : ℂ)⁻¹ * (χ 1 + χ (dihedralMulEquivSubgroup hm (.sr 0))) := by
  rw [charInner_one, sum_stabilizerDihedralZero hm,
    Fintype.card_congr (stabilizerDihedralZeroEquiv hm), Fintype.card_bool, Nat.cast_ofNat]
  change (2 : ℂ)⁻¹ * (χ (dihedralMulEquivSubgroup hm (.r 0)) +
    χ (dihedralMulEquivSubgroup hm (.sr 0))) = _
  rw [← DihedralGroup.one_def, map_one]

/-- Dimension formula $\dim V^\chi(D_{2m}) = (\dim V)\frac{\chi(1)}{2}(\chi(1) + \chi(s))$ for any
irreducible character $\chi$ of $D_{2m}$ ($m \ge 3$). -/
theorem finrank_cartesianSymmetryClass_dihedral {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {χ : dihedralPermSubgroup m → ℂ} (hχ : IsIrreducibleCharacter (dihedralPermSubgroup m) χ)
    (f : OrthonormalBasis ι ℂ V) [FiniteDimensional ℂ V] :
    (Module.finrank ℂ (cartesianSymmetryClass (V := V) (dihedralPermSubgroup m) χ) : ℂ) =
      (Module.finrank ℂ V : ℂ) * (χ 1 / 2) *
        (χ 1 + χ (dihedralMulEquivSubgroup hm (.sr 0))) := by
  let _ := uniqueOrbitQuotientDihedralPermSubgroup m
  rw [finrank_cartesianSymmetryClass (dihedralPermSubgroup m) hχ f, Fintype.sum_unique]
  let q₀ : MulAction.orbitRel.Quotient (dihedralPermSubgroup m) (ZMod m) := default
  obtain ⟨σ, hσ⟩ := (dihedralPermSubgroup_isPretransitive m).exists_smul_eq (0 : ZMod m) q₀.out
  have hstab_eq :
      charInner (MulAction.stabilizer (dihedralPermSubgroup m) q₀.out) (fun g ↦ χ g.1) 1 =
      charInner (MulAction.stabilizer (dihedralPermSubgroup m) (0 : ZMod m)) (fun g ↦ χ g.1) 1 := by
    rw [← hσ]; exact charInner_stabilizer_smul hχ σ (0 : ZMod m)
  rw [hstab_eq, charInner_stabilizer_dihedralZero hm]; ring

private lemma finrank_cartesianSymmetryClass_dihedral_linear {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (χ : DihedralGroup m →* ℂ) (f : OrthonormalBasis ι ℂ V) [FiniteDimensional ℂ V] :
    Module.finrank ℂ (cartesianSymmetryClass (V := V) (dihedralPermSubgroup m)
      (dihedralSubgroupChar hm χ)) =
      if χ (.sr 0) = 1 then Module.finrank ℂ V else 0 := by
  have hχ : IsIrreducibleCharacter (dihedralPermSubgroup m) (dihedralSubgroupChar hm χ) :=
    (isIrreducibleCharacter_dihedralSubgroupChar_iff hm _).mpr
      (IsIrreducibleCharacter.of_monoidHom χ)
  have hc := finrank_cartesianSymmetryClass_dihedral hm hχ f
  have hone : (1 : dihedralPermSubgroup m) = dihedralMulEquivSubgroup hm (.r 0) :=
    (dihedralMulEquivSubgroup hm).map_one.symm
  rw [hone, dihedralSubgroupChar_apply, dihedralSubgroupChar_apply, ← DihedralGroup.one_def,
    map_one] at hc
  split_ifs with hsr
  · rw [hsr] at hc
    exact Nat.cast_injective (hc.trans (by ring : (Module.finrank ℂ V : ℂ) * (1 / 2) * (1 + 1) = _))
  · have hsq : χ (.sr 0) * χ (.sr 0) = 1 := by rw [← map_mul, DihedralGroup.sr_mul_self, map_one]
    have hneg1 : χ (.sr 0) = -1 := by
      rcases mul_eq_zero.mp (by linear_combination hsq : (χ (.sr 0) - 1) * (χ (.sr 0) + 1) = 0)
        with h1 | h2
      · exact absurd (sub_eq_zero.mp h1) hsr
      · exact eq_neg_of_add_eq_zero_left h2
    rw [hneg1, add_neg_cancel, mul_zero] at hc
    exact Nat.cast_injective (hc.trans Nat.cast_zero.symm)

private lemma finrank_cartesianSymmetryClass_dihedral_twoDim {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {h : ℕ} (hh0 : 0 < h) (hhm : 2 * h < m)
    (f : OrthonormalBasis ι ℂ V) [FiniteDimensional ℂ V] :
    Module.finrank ℂ (cartesianSymmetryClass (V := V) (dihedralPermSubgroup m)
      (dihedralSubgroupChar hm (dihedralTwoDimChar m h))) = 2 * Module.finrank ℂ V := by
  have hψ : IsIrreducibleCharacter (dihedralPermSubgroup m)
      (dihedralSubgroupChar hm (dihedralTwoDimChar m h)) :=
    (isIrreducibleCharacter_dihedralSubgroupChar_iff hm _).mpr
      (isIrreducibleCharacter_dihedralTwoDimChar hh0 hhm)
  have hc := finrank_cartesianSymmetryClass_dihedral hm hψ f
  have hone : (1 : dihedralPermSubgroup m) = dihedralMulEquivSubgroup hm (.r 0) :=
    (dihedralMulEquivSubgroup hm).map_one.symm
  rw [hone, dihedralSubgroupChar_apply, dihedralSubgroupChar_apply,
    ← DihedralGroup.one_def, dihedralTwoDimChar_one, dihedralTwoDimChar_sr] at hc
  exact Nat.cast_injective (hc.trans (by push_cast; ring : _ = ((2 * Module.finrank ℂ V : ℕ) : ℂ)))

/-- Dimensions of the Cartesian symmetry classes $V^\chi(D_{2m})$ for even $m \ge 3$:
$\dim V^{\lambda_1} = \dim V^{\lambda_3} = \dim V$,
$\dim V^{\lambda_2} = \dim V^{\lambda_4} = 0$, and
$\dim V^{\psi_h} = 2 \dim V$ ($0 < h < m/2$). -/
theorem finrank_cartesianSymmetryClass_dihedral_even {m : ℕ} [NeZero m] (hm : 3 ≤ m) (he : Even m)
    (f : OrthonormalBasis ι ℂ V) [FiniteDimensional ℂ V] :
    Module.finrank ℂ (cartesianSymmetryClass (V := V) (dihedralPermSubgroup m)
      (dihedralSubgroupChar hm (dihedralLinearChar1 m))) = Module.finrank ℂ V ∧
    Module.finrank ℂ (cartesianSymmetryClass (V := V) (dihedralPermSubgroup m)
      (dihedralSubgroupChar hm (dihedralLinearChar3 he))) = Module.finrank ℂ V ∧
    Module.finrank ℂ (cartesianSymmetryClass (V := V) (dihedralPermSubgroup m)
      (dihedralSubgroupChar hm (dihedralLinearChar2 m))) = 0 ∧
    Module.finrank ℂ (cartesianSymmetryClass (V := V) (dihedralPermSubgroup m)
      (dihedralSubgroupChar hm (dihedralLinearChar4 he))) = 0 ∧
    ∀ (h : ℕ), 0 < h → 2 * h < m →
      Module.finrank ℂ (cartesianSymmetryClass (V := V) (dihedralPermSubgroup m)
        (dihedralSubgroupChar hm (dihedralTwoDimChar m h))) = 2 * Module.finrank ℂ V :=
  ⟨by rw [finrank_cartesianSymmetryClass_dihedral_linear hm _ f]; simp,
   by have hsr3 : dihedralLinearChar3 he (.sr 0) = 1 := by
        rw [dihedralLinearChar3_sr, ZMod.val_zero, pow_zero]
      rw [finrank_cartesianSymmetryClass_dihedral_linear hm _ f, ite_eq_left hsr3],
   by have hsr2 : dihedralLinearChar2 m (.sr 0) ≠ 1 := by rw [dihedralLinearChar2_sr]; norm_num
      rw [finrank_cartesianSymmetryClass_dihedral_linear hm _ f, ite_eq_right hsr2],
   by have hsr4 : dihedralLinearChar4 he (.sr 0) ≠ 1 := by
        rw [dihedralLinearChar4_sr, ZMod.val_zero, pow_zero]; norm_num
      rw [finrank_cartesianSymmetryClass_dihedral_linear hm _ f, ite_eq_right hsr4],
   fun _ hh0 hhm ↦ finrank_cartesianSymmetryClass_dihedral_twoDim hm hh0 hhm f⟩

/-- Dimensions of the Cartesian symmetry classes $V^\chi(D_{2m})$ for odd $m \ge 3$:
$\dim V^{\lambda_1} = \dim V$, $\dim V^{\lambda_2} = 0$, and
$\dim V^{\psi_h} = 2 \dim V$ ($0 < h < m/2$), covering all irreducible characters of $D_{2m}$. -/
theorem finrank_cartesianSymmetryClass_dihedral_odd {m : ℕ} [NeZero m] (hm : 3 ≤ m) (ho : Odd m)
    (f : OrthonormalBasis ι ℂ V) [FiniteDimensional ℂ V] :
    Module.finrank ℂ (cartesianSymmetryClass (V := V) (dihedralPermSubgroup m)
      (dihedralSubgroupChar hm (dihedralLinearChar1 m))) = Module.finrank ℂ V ∧
    Module.finrank ℂ (cartesianSymmetryClass (V := V) (dihedralPermSubgroup m)
      (dihedralSubgroupChar hm (dihedralLinearChar2 m))) = 0 ∧
    (∀ (h : ℕ), 0 < h → 2 * h < m →
      Module.finrank ℂ (cartesianSymmetryClass (V := V) (dihedralPermSubgroup m)
        (dihedralSubgroupChar hm (dihedralTwoDimChar m h))) = 2 * Module.finrank ℂ V) ∧
    (∀ χ : DihedralGroup m → ℂ, IsIrreducibleCharacter (DihedralGroup m) χ →
      χ = dihedralLinearChar1 m ∨ χ = dihedralLinearChar2 m ∨
        ∃ h : ℕ, 0 < h ∧ 2 * h < m ∧ χ = dihedralTwoDimChar m h) :=
  ⟨by rw [finrank_cartesianSymmetryClass_dihedral_linear hm _ f]; simp,
   by have hsr2 : dihedralLinearChar2 m (.sr 0) ≠ 1 := by rw [dihedralLinearChar2_sr]; norm_num
      rw [finrank_cartesianSymmetryClass_dihedral_linear hm _ f, ite_eq_right hsr2],
   fun _ hh0 hhm ↦ finrank_cartesianSymmetryClass_dihedral_twoDim hm hh0 hhm f,
   fun χ hχ ↦ by
     rcases (isIrreducibleCharacter_dihedralGroup_iff hm χ).mp hχ with
       h1 | h2 | ⟨he, -⟩ | h2d
     · exact Or.inl h1
     · exact Or.inr (Or.inl h2)
     · exact absurd he (Nat.not_even_iff_odd.mpr ho)
     · exact Or.inr (Or.inr h2d)⟩

end DihedralDimension

/-! ### Existence of O-Bases for Dihedral Symmetry Classes -/

section DihedralOBasis

variable {ι : Type*} [Fintype ι]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private lemma cos_two_pi_neg_zmod {m : ℕ} [NeZero m] (h : ℕ) (d : ZMod m) :
    Real.cos (2 * Real.pi * ((-d).val : ℝ) * (h : ℝ) / (m : ℝ)) =
      Real.cos (2 * Real.pi * (d.val : ℝ) * (h : ℝ) / (m : ℝ)) := by
  by_cases hd : d = 0
  · subst hd; simp
  · have : NeZero d := ⟨hd⟩
    rw [ZMod.val_neg_of_ne_zero d]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hcast : (((m - d.val : ℕ) : ℝ)) = (m : ℝ) - (d.val : ℝ) := Nat.cast_sub d.val_lt.le
    rw [hcast]
    have harg : 2 * Real.pi * ((m : ℝ) - (d.val : ℝ)) * (h : ℝ) / (m : ℝ) =
        -(2 * Real.pi * (d.val : ℝ) * (h : ℝ) / (m : ℝ)) + (h : ℤ) * (2 * Real.pi) := by
      push_cast; field_simp [hm_ne]; ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]

/-- Inner product formula between standard $\psi_h$-symmetrized vectors in $V^{\psi_h}(D_{2m})$:
$\langle f_{ix}^{\psi_h}, f_{iy}^{\psi_h} \rangle = \frac{2}{m} \cos\frac{2\pi (y - x) h}{m}$. -/
theorem inner_symmBasisVec_dihedralTwoDimChar {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {h : ℕ} (hh0 : 0 < h) (hhm : 2 * h < m)
    (f : OrthonormalBasis ι ℂ V) (i : ι) (x y : ZMod m) :
    ⟪symmBasisVec (dihedralPermSubgroup m)
        (dihedralSubgroupChar hm (dihedralTwoDimChar m h)) f i x,
      symmBasisVec (dihedralPermSubgroup m)
        (dihedralSubgroupChar hm (dihedralTwoDimChar m h)) f i y⟫_ℂ =
      ((2 / (m : ℝ) * Real.cos (2 * Real.pi * ((y - x).val : ℝ) * (h : ℝ) / (m : ℝ)) : ℝ) : ℂ) := by
  let G := dihedralPermSubgroup m
  let e := dihedralMulEquivSubgroup hm
  let ψ := dihedralSubgroupChar hm (dihedralTwoDimChar m h)
  have hψ : IsIrreducibleCharacter G ψ :=
    (isIrreducibleCharacter_dihedralSubgroupChar_iff hm _).mpr
      (isIrreducibleCharacter_dihedralTwoDimChar hh0 hhm)
  let d : ZMod m := y - x
  let τ₀ : G := e (.r d)
  have hτ₀x : τ₀.1 x = y := by simp [τ₀, e, d]
  conv_lhs => rw [← hτ₀x]
  rw [inner_symmBasisVec_of_smul G hψ f i x τ₀]
  let σ : G := e (.r x)
  have hσ0 : σ • (0 : ZMod m) = x := by change dihedralToPerm m (.r x) 0 = x; simp
  let φ : MulAction.stabilizer G (0 : ZMod m) ≃ MulAction.stabilizer G x :=
    { toFun := fun g ↦ ⟨σ * g.1 * σ⁻¹, by
        rw [← hσ0, MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul,
          MulAction.mem_stabilizer_iff.mp g.2]⟩
      invFun := fun g ↦ ⟨σ⁻¹ * g.1 * σ, by
        rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hσ0,
          MulAction.mem_stabilizer_iff.mp g.2, ← hσ0, inv_smul_smul]⟩
      left_inv := fun g ↦ Subtype.ext (by group)
      right_inv := fun g ↦ Subtype.ext (by group) }
  have hsum_conj :
      ∑ g : MulAction.stabilizer G x, ψ (g.1 * τ₀⁻¹) =
      ∑ g₀ : MulAction.stabilizer G (0 : ZMod m), ψ (g₀.1 * e (.r (-d))) := by
    rw [← Fintype.sum_equiv φ
      (fun g₀ : MulAction.stabilizer G (0 : ZMod m) ↦ ψ ((φ g₀).1 * τ₀⁻¹))
      (fun g : MulAction.stabilizer G x ↦ ψ (g.1 * τ₀⁻¹)) (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun g₀ _ ↦ ?_
    have hconj := hψ.conj (g₀.1 * (σ⁻¹ * τ₀⁻¹ * σ)) σ
    have hgrp : σ * (g₀.1 * (σ⁻¹ * τ₀⁻¹ * σ)) * σ⁻¹ = (φ g₀).1 * τ₀⁻¹ := by dsimp [φ]; group
    have hr_inv : ∀ a : ZMod m, (DihedralGroup.r a)⁻¹ = DihedralGroup.r (-a) := fun a ↦
      inv_eq_of_mul_eq_one_right
        (by rw [DihedralGroup.r_mul_r, add_neg_cancel, DihedralGroup.r_zero])
    have hτ_conj : σ⁻¹ * τ₀⁻¹ * σ = e (.r (-d)) := by
      dsimp [σ, τ₀]
      rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, hr_inv, hr_inv,
        DihedralGroup.r_mul_r, DihedralGroup.r_mul_r]
      congr 2; ring
    rw [← hgrp, hconj, hτ_conj]
  rw [hsum_conj, sum_stabilizerDihedralZero hm]
  have hcardG : (Fintype.card G : ℂ) = 2 * (m : ℂ) := by
    rw [← Fintype.card_congr e.toEquiv, DihedralGroup.card]; push_cast; ring
  have hone : (1 : G) = e (.r 0) := e.map_one.symm
  have hψ1 : ψ 1 = 2 := by
    rw [hone]
    simp only [ψ, e, dihedralSubgroupChar_apply, DihedralGroup.r_zero, dihedralTwoDimChar_one]
  have hterm0 : ψ (((stabilizerDihedralZeroEquiv hm).symm false).1 * e (.r (-d))) =
      2 * Real.cos (2 * Real.pi * ((-d).val : ℝ) * (h : ℝ) / (m : ℝ)) := by
    change ψ (e (.r 0) * e (.r (-d))) = _
    rw [← map_mul, DihedralGroup.r_mul_r, zero_add]; simp [ψ, e]
  have hterm1 : ψ (((stabilizerDihedralZeroEquiv hm).symm true).1 * e (.r (-d))) = 0 := by
    change ψ (e (.sr 0) * e (.r (-d))) = _
    rw [← map_mul, DihedralGroup.sr_mul_r, zero_add]; simp [ψ, e]
  rw [hcardG, hψ1, hterm0, hterm1, cos_two_pi_neg_zmod h d]
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; rw [show (d.val : ℂ) = ((y - x).val : ℂ) by rfl]; field_simp [hm_ne]; ring

/-- Squared norm $\|f_{ix}^{\psi_h}\|^2 = \frac{2}{m}$ in $V^{\psi_h}(D_{2m})$ ($m \ge 3$,
$0 < h < m/2$). -/
theorem norm_sq_symmBasisVec_dihedralTwoDimChar {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {h : ℕ} (hh0 : 0 < h) (hhm : 2 * h < m)
    (f : OrthonormalBasis ι ℂ V) (i : ι) (x : ZMod m) :
    ‖symmBasisVec (dihedralPermSubgroup m)
      (dihedralSubgroupChar hm (dihedralTwoDimChar m h)) f i x‖ ^ 2 = 2 / (m : ℝ) := by
  have hinner := inner_symmBasisVec_dihedralTwoDimChar hm hh0 hhm f i x x
  simp only [sub_self, ZMod.val_zero, CharP.cast_eq_zero, mul_zero, zero_mul, zero_div,
    Real.cos_zero, mul_one, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap,
    ← Complex.ofReal_pow] at hinner
  exact Complex.ofReal_injective hinner

private lemma finrank_cyclicSubspace_dihedralTwoDimChar {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {h : ℕ} (hh0 : 0 < h) (hhm : 2 * h < m)
    (f : OrthonormalBasis ι ℂ V) [FiniteDimensional ℂ V] (i : ι) :
    Module.finrank ℂ (cyclicSubspace (dihedralPermSubgroup m)
      (dihedralSubgroupChar hm (dihedralTwoDimChar m h)) f i (0 : ZMod m)) = 2 := by
  let G := dihedralPermSubgroup m
  let ψ := dihedralSubgroupChar hm (dihedralTwoDimChar m h)
  have hψ : IsIrreducibleCharacter G ψ :=
    (isIrreducibleCharacter_dihedralSubgroupChar_iff hm _).mpr
      (isIrreducibleCharacter_dihedralTwoDimChar hh0 hhm)
  have hfin := finrank_cyclicSubspace G hψ f i (0 : ZMod m)
  rw [charInner_stabilizer_dihedralZero hm] at hfin
  have hone : (1 : G) = dihedralMulEquivSubgroup hm (.r 0) :=
    (dihedralMulEquivSubgroup hm).map_one.symm
  rw [hone] at hfin
  simp only [ψ, dihedralSubgroupChar_apply, ← DihedralGroup.one_def, dihedralTwoDimChar_one,
    dihedralTwoDimChar_sr, add_zero] at hfin
  have h2 : (Module.finrank ℂ (cyclicSubspace G ψ f i 0) : ℂ) = (2 : ℕ) := by
    calc (Module.finrank ℂ (cyclicSubspace G ψ f i 0) : ℂ) = 2 * ((2 : ℂ)⁻¹ * 2) := hfin
      _ = (2 : ℕ) := by norm_num
  exact Nat.cast_injective h2

/-- Necessary and sufficient condition for $V^{\psi_h}(D_{2m})$ ($m \ge 3$, $0 < h < m/2$) to
admit an $O$-basis: $4 h_2 \mid m$, where $h_2 = 2^{v_2(h)}$ is the $2$-part of $h$. -/
theorem hasOBasis_dihedralTwoDimChar_iff {m : ℕ} [NeZero m] (hm : 3 ≤ m) [Nonempty ι]
    {h : ℕ} (hh0 : 0 < h) (hhm : 2 * h < m)
    (f : OrthonormalBasis ι ℂ V) [FiniteDimensional ℂ V] :
    HasOBasis (dihedralPermSubgroup m)
      (dihedralSubgroupChar hm (dihedralTwoDimChar m h)) f ↔
      4 * 2 ^ padicValNat 2 h ∣ m := by
  classical
  let G := dihedralPermSubgroup m
  let ψ := dihedralSubgroupChar hm (dihedralTwoDimChar m h)
  have hψ : IsIrreducibleCharacter G ψ :=
    (isIrreducibleCharacter_dihedralSubgroupChar_iff hm _).mpr
      (isIrreducibleCharacter_dihedralTwoDimChar hh0 hhm)
  constructor
  · rintro ⟨S, hS_li, hS_span, hS_orth⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let S₀ : Finset (ZMod m) := Finset.univ.filter fun x : ZMod m ↦ (i₀, x) ∈ S
    let ι₀ : S₀ → S := fun x ↦ ⟨(i₀, x.1), (Finset.mem_filter.mp x.2).2⟩
    have hι₀_inj : Function.Injective ι₀ := fun x₁ x₂ h_eq ↦
      Subtype.ext (congrArg (fun p : S ↦ p.1.2) h_eq)
    have hS₀_span :
        Submodule.span ℂ (Set.range fun x : S₀ ↦ symmBasisVec G ψ f i₀ x.1) =
          cyclicSubspace G ψ f i₀ (0 : ZMod m) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨x, rfl⟩
        obtain ⟨σ, hσ⟩ := (dihedralPermSubgroup_isPretransitive m).exists_smul_eq (0 : ZMod m) x.1
        change symmBasisVec G ψ f i₀ x.1 ∈ cyclicSubspace G ψ f i₀ 0
        rw [← hσ]; exact symmBasisVec_smul_mem_cyclicSubspace G ψ f i₀ 0 σ
      · rintro _ ⟨σ, rfl⟩
        let bS : Module.Basis S ℂ (cartesianSymmetryClass (V := V) G ψ) :=
          (Module.Basis.span hS_li).map (LinearEquiv.ofEq _ _ hS_span)
        have hbS_apply : ∀ p : S,
            (bS p : CartesianSpace (ZMod m) V) = symmBasisVec G ψ f p.1.1 p.1.2 := fun p ↦ by
          simp [bS, Module.Basis.span_apply, G, ψ]
        let v : cartesianSymmetryClass (V := V) G ψ :=
          ⟨symmBasisVec G ψ f i₀ (σ.1 0), symmBasisVec_mem G ψ f i₀ (σ.1 0)⟩
        have hv_eq : (v : CartesianSpace (ZMod m) V) =
            ∑ p : S, (bS.repr v) p • symmBasisVec G ψ f p.1.1 p.1.2 := by
          have hsum := congrArg Subtype.val (bS.sum_repr v).symm
          simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower, hbS_apply] using hsum
        have hcoeff_zero : ∀ p : S, p ∉ Finset.univ.image ι₀ → (bS.repr v) p = 0 := by
          intro p hp_not
          by_cases hi : p.1.1 = i₀
          · exfalso
            exact hp_not <| Finset.mem_image.mpr
              ⟨⟨p.1.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi ▸ p.2⟩⟩,
                Finset.mem_univ _, Subtype.ext (Prod.ext hi.symm rfl)⟩
          · have hinner_p := congrArg (fun w ↦ ⟪symmBasisVec G ψ f p.1.1 p.1.2, w⟫_ℂ) hv_eq
            rw [inner_symmBasisVec_of_ne_left G hψ f hi p.1.2 (σ.1 0)] at hinner_p
            simp only [inner_sum, inner_smul_right] at hinner_p
            have hsingle :
                ∑ q : S, (bS.repr v) q *
                  ⟪symmBasisVec G ψ f p.1.1 p.1.2, symmBasisVec G ψ f q.1.1 q.1.2⟫_ℂ =
                (bS.repr v) p *
                  ⟪symmBasisVec G ψ f p.1.1 p.1.2, symmBasisVec G ψ f p.1.1 p.1.2⟫_ℂ := by
              refine Finset.sum_eq_single p (fun q _ hqp ↦ ?_)
                (fun hp_univ ↦ (hp_univ (Finset.mem_univ p)).elim)
              rw [hS_orth hqp.symm, mul_zero]
            rw [hsingle] at hinner_p
            exact (mul_eq_zero.mp hinner_p.symm).resolve_right
              (inner_self_ne_zero.mpr (hS_li.ne_zero p))
        have hv_restrict :
            (v : CartesianSpace (ZMod m) V) =
              ∑ x : S₀, (bS.repr v) (ι₀ x) • symmBasisVec G ψ f i₀ x.1 := by
          rw [hv_eq, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι₀))
            (fun p _ hp_not ↦ by rw [hcoeff_zero p hp_not, zero_smul]),
            Finset.sum_image (fun x₁ _ x₂ _ h_eq ↦ hι₀_inj h_eq)]
        change (v : CartesianSpace (ZMod m) V) ∈ _
        rw [hv_restrict]
        exact Submodule.sum_mem _ fun x _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
    let bS₀ : Module.Basis S₀ ℂ (cyclicSubspace G ψ f i₀ (0 : ZMod m)) :=
      (Module.Basis.span (hS_li.comp ι₀ hι₀_inj)).map (LinearEquiv.ofEq _ _ hS₀_span)
    have hcard_S₀ : S₀.card = 2 := by
      rw [← Fintype.card_coe, ← Module.finrank_eq_card_basis bS₀]
      exact finrank_cyclicSubspace_dihedralTwoDimChar hm hh0 hhm f i₀
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S₀.card)
    have hne_pair : (⟨(i₀, x), (Finset.mem_filter.mp hx).2⟩ : S) ≠
        ⟨(i₀, y), (Finset.mem_filter.mp hy).2⟩ := fun h_eq ↦
      hxy (congrArg (fun p : S ↦ p.1.2) h_eq)
    have horth_xy : ⟪symmBasisVec G ψ f i₀ x, symmBasisVec G ψ f i₀ y⟫_ℂ = 0 :=
      hS_orth hne_pair
    rw [inner_symmBasisVec_dihedralTwoDimChar hm hh0 hhm f i₀ x y] at horth_xy
    have hreal_zero :
        2 / (m : ℝ) * Real.cos (2 * Real.pi * ((y - x).val : ℝ) * (h : ℝ) / (m : ℝ)) = 0 :=
      Complex.ofReal_eq_zero.mp horth_xy
    have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcos_zero :
        Real.cos (2 * Real.pi * ((y - x).val : ℝ) * (h : ℝ) / (m : ℝ)) = 0 :=
      (mul_eq_zero.mp hreal_zero).resolve_left (by positivity)
    obtain ⟨t, ht⟩ := Real.cos_eq_zero_iff.mp hcos_zero
    set d : ℕ := (y - x).val
    have hd_pos : 0 < d := ZMod.val_pos.mpr (sub_ne_zero.mpr hxy.symm)
    have hlin_real : 4 * (d : ℝ) * (h : ℝ) = (2 * (t : ℝ) + 1) * (m : ℝ) := by
      have ht' : Real.pi * (4 * (d : ℝ) * (h : ℝ)) = Real.pi * ((2 * (t : ℝ) + 1) * (m : ℝ)) := by
        calc Real.pi * (4 * (d : ℝ) * (h : ℝ))
            = (2 * Real.pi * (d : ℝ) * (h : ℝ) / (m : ℝ)) * (2 * (m : ℝ)) := by
              field_simp [hm_r.ne']; ring
          _ = ((2 * (t : ℝ) + 1) * Real.pi / 2) * (2 * (m : ℝ)) := by rw [ht]
          _ = Real.pi * ((2 * (t : ℝ) + 1) * (m : ℝ)) := by ring
      exact mul_left_cancel₀ Real.pi_ne_zero ht'
    have hlin_int : (4 * (d : ℤ) * (h : ℤ)) = (2 * t + 1) * (m : ℤ) := by exact_mod_cast hlin_real
    have ht_nonneg : 0 ≤ t := by
      have : (0 : ℤ) < 4 * (d : ℤ) * (h : ℤ) := by positivity
      have : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr (by omega)
      nlinarith
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le ht_nonneg
    have hlin_nat : 4 * d * h = (2 * k + 1) * m := by exact_mod_cast hlin_int
    have hval_eq := congrArg (padicValNat 2) hlin_nat
    simp only [Nat.padicValNat_def] at hval_eq
    have h4_eq : (4 : ℕ) = 2 ^ 2 := by decide
    rw [h4_eq, Nat.multiplicity_mul (mul_ne_zero (by decide) hd_pos.ne') hh0.ne',
      Nat.multiplicity_mul (by decide : (2 ^ 2 : ℕ) ≠ 0) hd_pos.ne',
      Nat.multiplicity_mul (by omega : 2 * k + 1 ≠ 0) (by omega : m ≠ 0),
      multiplicity_base_pow (by decide) 2,
      multiplicity_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2 * k + 1), zero_add] at hval_eq
    rw [Nat.padicValNat_def, h4_eq, ← pow_add, multiplicity_dvd_iff_le (by omega : m ≠ 0)]
    omega
  · rintro ⟨c, hm_eq⟩
    have hc_pos : 0 < c := by by_contra hc0; rw [show c = 0 by omega, mul_zero] at hm_eq; omega
    have hc_lt : c < m := by
      have : 1 ≤ 2 ^ padicValNat 2 h := Nat.one_le_pow _ 2 (by decide); nlinarith
    let S : Finset (ι × ZMod m) :=
      (Finset.univ : Finset ι) ×ˢ ({(0 : ZMod m), (c : ZMod m)} : Finset (ZMod m))
    have hc_ne0 : (c : ZMod m) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hc_pos hc_lt
    have hS_card : S.card = 2 * Module.finrank ℂ V := by
      dsimp [S]
      rw [Finset.card_product, Finset.card_univ, Finset.card_pair hc_ne0.symm,
        Module.finrank_eq_card_basis f.toBasis]
      ring
    have hne : ∀ p : S, symmBasisVec G ψ f p.1.1 p.1.2 ≠ 0 := by
      intro p hzero
      have hsq := norm_sq_symmBasisVec_dihedralTwoDimChar hm hh0 hhm f p.1.1 p.1.2
      rw [hzero, norm_zero, sq, zero_mul] at hsq
      have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith [show (0 : ℝ) < 2 / (m : ℝ) by positivity]
    have horth : Pairwise (fun p₁ p₂ : S ↦
        ⟪symmBasisVec G ψ f p₁.1.1 p₁.1.2, symmBasisVec G ψ f p₂.1.1 p₂.1.2⟫_ℂ = 0) := by
      intro p₁ p₂ hne_p
      by_cases hi : p₁.1.1 = p₂.1.1
      · have hj : p₁.1.2 ≠ p₂.1.2 := fun hj ↦ hne_p (Subtype.ext (Prod.ext hi hj))
        have hmem1 := (Finset.mem_product.mp p₁.2).2
        have hmem2 := (Finset.mem_product.mp p₂.2).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
        have hdiff_cos :
            Real.cos (2 * Real.pi * ((p₂.1.2 - p₁.1.2).val : ℝ) * (h : ℝ) / (m : ℝ)) =
            Real.cos (2 * Real.pi * (c : ℝ) * (h : ℝ) / (m : ℝ)) := by
          rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hj
          · rw [h1, h2, sub_zero, ZMod.val_natCast_of_lt hc_lt]
          · rw [h1, h2, zero_sub]
            simpa [ZMod.val_natCast_of_lt hc_lt] using cos_two_pi_neg_zmod h (c : ZMod m)
          · exact absurd (h1.trans h2.symm) hj
        rw [hi, inner_symmBasisVec_dihedralTwoDimChar hm hh0 hhm f p₂.1.1 p₁.1.2 p₂.1.2,
          hdiff_cos]
        have hodd_div : ¬ 2 ∣ h.divMaxPow 2 := Nat.not_dvd_divMaxPow (by decide) hh0.ne'
        obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp (fun he ↦ hodd_div (even_iff_two_dvd.mp he))
        have hh_eq : h = (2 * q + 1) * 2 ^ padicValNat 2 h := by
          rw [← hq]; exact (Nat.divMaxPow_mul_pow_padicValNat 2 h).symm
        have harg : 2 * Real.pi * (c : ℝ) * (h : ℝ) / (m : ℝ) =
            (2 * (q : ℝ) + 1) * Real.pi / 2 := by
          rw [(by exact_mod_cast hm_eq : (m : ℝ) = 4 * (2 : ℝ) ^ padicValNat 2 h * (c : ℝ)),
            (by exact_mod_cast hh_eq : (h : ℝ) = (2 * (q : ℝ) + 1) * (2 : ℝ) ^ padicValNat 2 h)]
          field_simp [Nat.cast_ne_zero.mpr hc_pos.ne',
            (pow_ne_zero (padicValNat 2 h) two_ne_zero : ((2 : ℝ) ^ padicValNat 2 h) ≠ 0)]
          ring
        rw [harg, (Real.cos_eq_zero_iff).mpr ⟨(q : ℤ), by push_cast; rfl⟩,
          mul_zero, Complex.ofReal_zero]
      · exact inner_symmBasisVec_of_ne_left G hψ f hi p₁.1.2 p₂.1.2
    have hli : LinearIndependent ℂ (fun p : S ↦ symmBasisVec G ψ f p.1.1 p.1.2) :=
      linearIndependent_of_ne_zero_of_inner_eq_zero hne horth
    have hle :
        Submodule.span ℂ (Set.range fun p : S ↦ symmBasisVec G ψ f p.1.1 p.1.2) ≤
          cartesianSymmetryClass (V := V) G ψ :=
      Submodule.span_le.mpr (by rintro _ ⟨p, rfl⟩; exact symmBasisVec_mem G ψ f p.1.1 p.1.2)
    have hfin_span :
        Module.finrank ℂ
          (Submodule.span ℂ (Set.range fun p : S ↦ symmBasisVec G ψ f p.1.1 p.1.2)) =
        Module.finrank ℂ (cartesianSymmetryClass (V := V) G ψ) := by
      rw [finrank_span_eq_card hli, Fintype.card_coe, hS_card]
      exact (finrank_cartesianSymmetryClass_dihedral_twoDim hm hh0 hhm f).symm
    exact HasOBasis.of_pairwise_orthogonal_ne_zero G ψ f S hne horth
      (Submodule.eq_of_le_of_finrank_eq hle hfin_span)

/-- For $m \ge 3$ and $\dim V \ge 2$, the ambient Cartesian space $\times^m V$ admits an $O$-basis
for $D_{2m}$ if and only if $m$ is a power of $2$. -/
theorem ambientHasOBasis_dihedral_iff {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (f : OrthonormalBasis ι ℂ V) [FiniteDimensional ℂ V] (hV : 2 ≤ Module.finrank ℂ V) :
    AmbientHasOBasis (dihedralPermSubgroup m) f ↔ ∃ a : ℕ, m = 2 ^ a := by
  have hι_ne : Nonempty ι := by
    rw [← Fintype.card_pos_iff, ← Module.finrank_eq_card_basis f.toBasis]; omega
  let G := dihedralPermSubgroup m
  let e := dihedralMulEquivSubgroup hm
  constructor
  · intro hamb
    by_contra hnot_pow
    let h₀ := 2 ^ padicValNat 2 m
    have hh₀_pos : 0 < h₀ := pow_pos (by decide) _
    have hh₀_dvd : h₀ ∣ m := by dsimp [h₀]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 m
    obtain ⟨u, hu_eq⟩ := hh₀_dvd
    have hu_ne1 : u ≠ 1 := fun hu1 ↦ by
      rw [hu1, mul_one] at hu_eq; exact hnot_pow ⟨padicValNat 2 m, hu_eq⟩
    have hu_not_even : ¬ 2 ∣ u := by
      rintro ⟨v, rfl⟩
      have hdvd_succ : 2 ^ (padicValNat 2 m + 1) ∣ m :=
        ⟨v, by calc m = h₀ * (2 * v) := hu_eq
          _ = 2 ^ (padicValNat 2 m + 1) * v := by dsimp [h₀]; rw [pow_succ]; ring⟩
      rw [Nat.padicValNat_def] at hdvd_succ
      exact pow_succ_multiplicity_not_dvd (p := 2) (by omega : m ≠ 0) hdvd_succ
    have hu_ge3 : 3 ≤ u := by
      have hu_ne0 : u ≠ 0 := fun hu0 ↦ by rw [hu0, mul_zero] at hu_eq; omega
      omega
    have hh₀_lt : 2 * h₀ < m := by
      calc 2 * h₀ < 3 * h₀ := by omega
        _ ≤ u * h₀ := Nat.mul_le_mul_right h₀ hu_ge3
        _ = m := by rw [mul_comm, hu_eq]
    have hob := hamb _ ((isIrreducibleCharacter_dihedralSubgroupChar_iff hm _).mpr
      (isIrreducibleCharacter_dihedralTwoDimChar hh₀_pos hh₀_lt))
    rw [hasOBasis_dihedralTwoDimChar_iff hm hh₀_pos hh₀_lt f] at hob
    have hval_h₀ : padicValNat 2 h₀ = padicValNat 2 m := by
      dsimp [h₀]; rw [Nat.padicValNat_def, multiplicity_base_pow (by decide)]
    rw [hval_h₀] at hob
    have hdvd_succ : 2 ^ (padicValNat 2 m + 1) ∣ m := by
      refine dvd_trans ?_ hob
      rw [pow_add, pow_one, mul_comm]; exact Nat.mul_dvd_mul_right (by decide : 2 ∣ 4) _
    rw [Nat.padicValNat_def] at hdvd_succ
    exact pow_succ_multiplicity_not_dvd (p := 2) (by omega : m ≠ 0) hdvd_succ
  · rintro ⟨a, ha⟩ χ hχ
    subst ha
    let _ := uniqueOrbitQuotientDihedralPermSubgroup (2 ^ a)
    let χ₀ : DihedralGroup (2 ^ a) → ℂ := fun d ↦ χ (e d)
    have hχ_eq : χ = dihedralSubgroupChar hm χ₀ := by ext g; simp [χ₀, dihedralSubgroupChar, e]
    have hχ₀ : IsIrreducibleCharacter (DihedralGroup (2 ^ a)) χ₀ := by
      rwa [hχ_eq, isIrreducibleCharacter_dihedralSubgroupChar_iff] at hχ
    have hdeg1 : ∀ (ψ : DihedralGroup (2 ^ a) →* ℂ), χ₀ = ψ →
        HasOBasis (dihedralPermSubgroup (2 ^ a)) χ f := by
      intro ψ hψ_eq
      have hχ' : IsIrreducibleCharacter (dihedralPermSubgroup (2 ^ a))
          (dihedralSubgroupChar hm ψ) := by rwa [← hψ_eq, ← hχ_eq]
      have hdeg : dihedralSubgroupChar hm ψ 1 = 1 := by
        rw [← e.map_one, dihedralSubgroupChar_apply, map_one]
      rw [hχ_eq, hψ_eq]
      exact (hasOBasis_and_finrank_of_degree_one (dihedralPermSubgroup (2 ^ a)) hχ' hdeg f).1
    rcases (isIrreducibleCharacter_dihedralGroup_iff hm χ₀).mp hχ₀ with
      h1 | h2 | ⟨he, h3 | h4⟩ | ⟨h, hh0, hha, h2d⟩
    · exact hdeg1 _ h1
    · exact hdeg1 _ h2
    · exact hdeg1 _ h3
    · exact hdeg1 _ h4
    · rw [hχ_eq, h2d, hasOBasis_dihedralTwoDimChar_iff hm hh0 hha f]
      have hpow_le : 2 ^ padicValNat 2 h ≤ h := by
        rw [Nat.padicValNat_def]; exact Nat.le_of_dvd hh0 (pow_multiplicity_dvd 2 h)
      have hpow_lt : 2 ^ (padicValNat 2 h + 1) < 2 ^ a := by rw [pow_succ]; linarith
      have hexp_lt : padicValNat 2 h + 1 < a :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
      rw [show 4 * 2 ^ padicValNat 2 h = 2 ^ (padicValNat 2 h + 2) by rw [pow_add]; ring]
      exact pow_dvd_pow 2 (by omega)

/-- Sharpness of the $\frac{\sqrt{2}}{2}$ norm bound: for $D_8 \le S_4$ ($m = 4$), its unique
non-linear irreducible character is $\psi_1$, $V^{\psi_1}(D_8)$ admits an $O$-basis, and
$\|f_{i0}^{\psi_1}\| = \frac{\sqrt{2}}{2}$. -/
theorem remark_dihedralEight_sharpness [Nonempty ι]
    (f : OrthonormalBasis ι ℂ V) [FiniteDimensional ℂ V] (i : ι) :
    let hm4 : 3 ≤ 4 := Nat.le_succ_of_le (Nat.le_refl 3)
    (∀ χ : DihedralGroup 4 → ℂ, IsIrreducibleCharacter (DihedralGroup 4) χ →
      χ 1 ≠ 1 → χ = dihedralTwoDimChar 4 1) ∧
    HasOBasis (dihedralPermSubgroup 4)
      (dihedralSubgroupChar hm4 (dihedralTwoDimChar 4 1)) f ∧
    ‖symmBasisVec (dihedralPermSubgroup 4)
      (dihedralSubgroupChar hm4 (dihedralTwoDimChar 4 1)) f i (0 : ZMod 4)‖ =
      Real.sqrt 2 / 2 := by
  intro hm4
  set v := symmBasisVec (dihedralPermSubgroup 4)
    (dihedralSubgroupChar hm4 (dihedralTwoDimChar 4 1)) f i (0 : ZMod 4)
  refine ⟨?_, ?_, ?_⟩
  · intro χ hχ hnonlin
    rcases (isIrreducibleCharacter_dihedralGroup_iff hm4 χ).mp hχ with
      rfl | rfl | ⟨_, rfl | rfl⟩ | ⟨h, hh0, hh4, rfl⟩
    · exact absurd (map_one _) hnonlin
    · exact absurd (map_one _) hnonlin
    · exact absurd (map_one _) hnonlin
    · exact absurd (map_one _) hnonlin
    · have hh1 : h = 1 := by omega
      subst hh1
      rfl
  · rw [hasOBasis_dihedralTwoDimChar_iff hm4 Nat.zero_lt_one (by norm_num) f,
      Nat.padicValNat_def, multiplicity_one_right]
    norm_num
  · have hsq := norm_sq_symmBasisVec_dihedralTwoDimChar hm4 Nat.zero_lt_one (by norm_num) f i 0
    have hsq2 : ‖v‖ ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
      rw [hsq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [norm_nonneg v, show (0 : ℝ) ≤ Real.sqrt 2 / 2 by positivity]

/-- Counterexample showing the converse of the norm-interval obstruction fails: for any prime
$q > 3$ and $0 < h < q/2$, $V^{\psi_h}(D_{2q})$ has no $O$-basis even though
$\|f_{i0}^{\psi_h}\|^2 = \frac{2}{q} < \frac{1}{2}$ (so $\|f_{i0}^{\psi_h}\| < \frac{\sqrt{2}}{2}$).
-/
theorem example_dihedralPrime_converse_false {q : ℕ} [NeZero q] (hq : Nat.Prime q) (hq3 : 3 < q)
    [Nonempty ι] (f : OrthonormalBasis ι ℂ V) [FiniteDimensional ℂ V] (i : ι)
    {h : ℕ} (hh0 : 0 < h) (hhq : 2 * h < q) :
    let hmq : 3 ≤ q := Nat.le_of_lt hq3
    ¬ HasOBasis (dihedralPermSubgroup q)
        (dihedralSubgroupChar hmq (dihedralTwoDimChar q h)) f ∧
      ‖symmBasisVec (dihedralPermSubgroup q)
        (dihedralSubgroupChar hmq (dihedralTwoDimChar q h)) f i (0 : ZMod q)‖ ^ 2 =
        2 / (q : ℝ) ∧
      ‖symmBasisVec (dihedralPermSubgroup q)
        (dihedralSubgroupChar hmq (dihedralTwoDimChar q h)) f i (0 : ZMod q)‖ <
        Real.sqrt 2 / 2 := by
  intro hmq
  set v := symmBasisVec (dihedralPermSubgroup q)
    (dihedralSubgroupChar hmq (dihedralTwoDimChar q h)) f i (0 : ZMod q)
  have hsq := norm_sq_symmBasisVec_dihedralTwoDimChar hmq hh0 hhq f i (0 : ZMod q)
  have hodd : Odd q := hq.odd_of_ne_two (by omega)
  refine ⟨?_, hsq, ?_⟩
  · rw [hasOBasis_dihedralTwoDimChar_iff hmq hh0 hhq f]
    intro hdvd
    exact Nat.not_even_iff_odd.mpr hodd
      (even_iff_two_dvd.mpr (dvd_trans (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _) hdvd))
  · have hq5 : 5 ≤ q := by rcases hodd with ⟨k, hq_eq⟩; omega
    have hq_r : (5 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq5
    have hlt_sq : ‖v‖ ^ 2 < (Real.sqrt 2 / 2) ^ 2 := by
      rw [hsq, div_pow, Real.sq_sqrt (by norm_num), div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    nlinarith [norm_nonneg v, show (0 : ℝ) ≤ Real.sqrt 2 / 2 by positivity]

end DihedralOBasis

end

end Papers.arxiv_2304_13990

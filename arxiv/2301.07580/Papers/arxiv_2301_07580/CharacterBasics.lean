module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Giannelli, Giada Volpato, "Sylow
   branching coefficients and hook partitions", arXiv:2301.07580v1,
   https://arxiv.org/abs/2301.07580. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.CharacterTable.Constituents
public import PaperLib.RepresentationTheory.CharacterTable.LinearDegree
public import PaperLib.RepresentationTheory.Induction.Gallagher
public import Mathlib.Analysis.Complex.Polynomial.Basic

import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity

/-!
# Character-Theoretic Primitives: Degrees, Linear Characters, Lying Over, and Branching

This module formalizes under standard Lean axioms the character-theoretic primitives
(Section 1) of Eugenio Giannelli and Giada Volpato, *Sylow branching coefficients and hook
partitions* (`arXiv:2301.07580v1`):

1. **Character degrees and linear characters**: `characterDegrees` ($\mathrm{cd}(G)$), positivity
   and finiteness of degrees, `linearCharacters` ($\mathrm{Lin}(G)$), correspondence with
   multiplicative characters $G \to \mathbb{C}^\times$, closure under pointwise products and
   inversion, and invariance of irreducible characters and constituents under linear-character
   twisting.
2. **Lying over and branching multiplicities**: `irrLyingOver` ($\mathrm{Irr}(G \mid \psi)$) and
   `branchingCoeff` ($[V\downarrow_K, \varphi]$), Frobenius reciprocity (`irrLyingOver` against
   `TauCeti.indFDRep`, `branchingCoeff_eq_finrank_hom_indFDRep`), biproduct and character-sum
   linearity, restriction expansion `character_res_eq_sum_branchingCoeff`, and subgroup-chain
   transitivity `mem_irreducibleConstituents_res_iff_exists_of_le`.

## Main declarations

* `Papers.arxiv_2301_07580.characterDegrees`, `Papers.arxiv_2301_07580.linearCharacters`,
  `Papers.arxiv_2301_07580.irrLyingOver`, `Papers.arxiv_2301_07580.branchingCoeff`.
* `Papers.arxiv_2301_07580.mem_linearCharacters_iff_exists_hom`,
  `Papers.arxiv_2301_07580.mul_mem_irreducibleCharacters_iff_of_mem_linearCharacters`,
  `Papers.arxiv_2301_07580.irrLyingOver_eq_irreducibleConstituents_indFDRep`,
  `Papers.arxiv_2301_07580.branchingCoeff_eq_finrank_hom_indFDRep`,
  `Papers.arxiv_2301_07580.mem_irreducibleConstituents_res_iff_exists_of_le`.

## Source correspondence

* Section 1 (`arXiv:2301.07580v1`, lines 130–149): $\mathrm{cd}(G)$, $\mathrm{Lin}(G)$,
  $\mathrm{Irr}(G \mid \psi)$, and branching multiplicities $[\chi\downarrow_K, \varphi]$.
-/

@[expose] public section

open CategoryTheory

namespace Papers.arxiv_2301_07580

/-! ### Section 1: Character Degrees, Linear Characters, Lying Over, and Branching Coefficients -/

section CharacterInfrastructure

/-- Construct a simple `FDRep ℂ G` realizing an irreducible character `χ`. -/
theorem exists_simple_fdRep_of_mem_irreducibleCharacters {G : Type*} [Group G]
    {χ : G → ℂ} (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ G) :
    ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ := by
  obtain ⟨_, ρ, hρ, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hχ
  exact ⟨FDRep.of ρ, (FDRep.simple_iff_isIrreducible _).mpr hρ, rfl⟩

/-- The set $\mathrm{cd}(G)$ of degrees of complex irreducible characters of a group $G$. -/
def characterDegrees (G : Type*) [Group G] : Set ℕ :=
  {d : ℕ | ∃ χ ∈ TauCeti.irreducibleCharacters ℂ G, χ 1 = (d : ℂ)}

/-- Unfolding identity for `characterDegrees`. -/
theorem characterDegrees_def (G : Type*) [Group G] :
    characterDegrees G = {d : ℕ | ∃ χ ∈ TauCeti.irreducibleCharacters ℂ G, χ 1 = (d : ℂ)} := rfl

/-- Membership in `characterDegrees G`. -/
@[simp, grind =]
theorem mem_characterDegrees_iff {G : Type*} [Group G] {d : ℕ} :
    d ∈ characterDegrees G ↔ ∃ χ ∈ TauCeti.irreducibleCharacters ℂ G, χ 1 = (d : ℂ) := Iff.rfl

/-- Every irreducible character of $G$ evaluates at `1` to a positive natural number. -/
theorem exists_pos_degree_of_mem_irreducibleCharacters {G : Type*} [Group G] [Finite G]
    {χ : G → ℂ} (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ G) :
    ∃ d : ℕ, 0 < d ∧ χ 1 = (d : ℂ) := by
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨i, rfl⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ hχ
  exact ⟨TauCeti.characterDegree ℂ i, TauCeti.characterDegree_pos ℂ i,
    TauCeti.irreducibleCharacter_one ℂ i⟩

/-- Every element of `characterDegrees G` is strictly positive. -/
theorem pos_of_mem_characterDegrees {G : Type*} [Group G] [Finite G] {d : ℕ}
    (hd : d ∈ characterDegrees G) : 0 < d := by
  obtain ⟨χ, hχ, heq⟩ := hd
  obtain ⟨d', hd'pos, heq'⟩ := exists_pos_degree_of_mem_irreducibleCharacters hχ
  have : d = d' := Nat.cast_injective (R := ℂ) (heq.symm.trans heq')
  omega

/-- The degree $1$ always belongs to `characterDegrees G`. -/
theorem one_mem_characterDegrees (G : Type*) [Group G] : 1 ∈ characterDegrees G :=
  ⟨(FDRep.ofLinearCharacter (1 : G →* ℂˣ)).character,
    FDRep.character_mem_irreducibleCharacters _, by simp⟩

/-- The set `characterDegrees G` is finite for every finite group $G$. -/
theorem finite_characterDegrees (G : Type*) [Group G] [Finite G] :
    (characterDegrees G).Finite := by
  classical
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let extract : (G → ℂ) → ℕ := fun χ ↦
    if h : ∃ d : ℕ, χ 1 = (d : ℂ) then Classical.choose h else 0
  refine ((Set.toFinite (TauCeti.irreducibleCharacters ℂ G)).image extract).subset ?_
  rintro d ⟨χ, hχ, hd⟩
  have hex : ∃ d' : ℕ, χ 1 = (d' : ℂ) := ⟨d, hd⟩
  refine ⟨χ, hχ, ?_⟩
  simp only [extract, dite_eq_left hex]
  exact Nat.cast_injective ((Classical.choose_spec hex).symm.trans hd)

/-- The set $\mathrm{Lin}(G)$ of complex linear characters (degree-$1$ irreducible characters) of a
group $G$. -/
def linearCharacters (G : Type*) [Group G] : Set (G → ℂ) :=
  {χ ∈ TauCeti.irreducibleCharacters ℂ G | χ 1 = 1}

/-- Unfolding identity for `linearCharacters`. -/
theorem linearCharacters_def (G : Type*) [Group G] :
    linearCharacters G = {χ ∈ TauCeti.irreducibleCharacters ℂ G | χ 1 = 1} := rfl

/-- Membership in `linearCharacters G`. -/
@[simp, grind =]
theorem mem_linearCharacters_iff {G : Type*} [Group G] {χ : G → ℂ} :
    χ ∈ linearCharacters G ↔ χ ∈ TauCeti.irreducibleCharacters ℂ G ∧ χ 1 = 1 := Iff.rfl

/-- Every linear character is an irreducible character. -/
theorem linearCharacters_subset_irreducibleCharacters (G : Type*) [Group G] :
    linearCharacters G ⊆ TauCeti.irreducibleCharacters ℂ G := fun _ h ↦ h.1

/-- $\chi \in \mathrm{Lin}(G)$ iff $\chi$ is the coerced trace of a multiplicative homomorphism
$\mu : G \to \mathbb{C}^\times$. -/
theorem mem_linearCharacters_iff_exists_hom {G : Type*} [Group G] [Finite G] {χ : G → ℂ} :
    χ ∈ linearCharacters G ↔ ∃ μ : G →* ℂˣ, χ = fun g ↦ (μ g : ℂ) := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  refine ⟨fun ⟨hχ, h1⟩ ↦ ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ hχ
    have hdeg : i ∈ TauCeti.linearDegreeRows ℂ G := by
      rw [TauCeti.mem_linearDegreeRows_iff]
      rw [TauCeti.irreducibleCharacter_one ℂ i] at h1
      exact_mod_cast h1
    let μ : G →* ℂˣ := (TauCeti.linearCharEquivLinearDegreeRows ℂ G).symm ⟨i, hdeg⟩
    refine ⟨μ, funext fun g ↦ ?_⟩
    exact (TauCeti.coe_linearCharEquivLinearDegreeRows_symm_apply ⟨i, hdeg⟩ g).symm
  · rintro ⟨μ, rfl⟩
    have hchar : (FDRep.ofLinearCharacter μ).character = fun g : G ↦ (μ g : ℂ) :=
      funext fun g ↦ FDRep.char_ofLinearCharacter μ g
    exact ⟨hchar ▸ FDRep.character_mem_irreducibleCharacters _, by simp⟩

/-- The character of `FDRep.ofLinearCharacter μ` belongs to `linearCharacters G`. -/
theorem character_ofLinearCharacter_mem_linearCharacters {G : Type*} [Group G]
    (μ : G →* ℂˣ) : (FDRep.ofLinearCharacter μ).character ∈ linearCharacters G :=
  ⟨FDRep.character_mem_irreducibleCharacters _, by simp⟩

/-- The constant function `1` belongs to `linearCharacters G`. -/
theorem one_mem_linearCharacters (G : Type*) [Group G] :
    (1 : G → ℂ) ∈ linearCharacters G := by
  have h : (FDRep.ofLinearCharacter (1 : G →* ℂˣ)).character = (1 : G → ℂ) :=
    funext fun g ↦ by simp [FDRep.char_ofLinearCharacter]
  exact h ▸ character_ofLinearCharacter_mem_linearCharacters (1 : G →* ℂˣ)

/-- A linear character evaluates at `1` to `1`. -/
theorem apply_one_of_mem_linearCharacters {G : Type*} [Group G] {L : G → ℂ}
    (hL : L ∈ linearCharacters G) : L 1 = 1 := hL.2

/-- Every linear character is multiplicative on group elements. -/
theorem mul_apply_of_mem_linearCharacters {G : Type*} [Group G] [Finite G] {L : G → ℂ}
    (hL : L ∈ linearCharacters G) (g h : G) : L (g * h) = L g * L h := by
  obtain ⟨μ, rfl⟩ := mem_linearCharacters_iff_exists_hom.mp hL; simp

/-- Every value of a linear character satisfies $L(g) L(g^{-1}) = 1$. -/
theorem mul_inv_apply_of_mem_linearCharacters {G : Type*} [Group G] [Finite G] {L : G → ℂ}
    (hL : L ∈ linearCharacters G) (g : G) : L g * L g⁻¹ = 1 := by
  rw [← mul_apply_of_mem_linearCharacters hL, mul_inv_cancel, hL.2]

/-- `linearCharacters G` is closed under pointwise multiplication. -/
theorem mul_mem_linearCharacters {G : Type*} [Group G] [Finite G] {L₁ L₂ : G → ℂ}
    (hL₁ : L₁ ∈ linearCharacters G) (hL₂ : L₂ ∈ linearCharacters G) :
    L₁ * L₂ ∈ linearCharacters G := by
  obtain ⟨μ₁, rfl⟩ := mem_linearCharacters_iff_exists_hom.mp hL₁
  obtain ⟨μ₂, rfl⟩ := mem_linearCharacters_iff_exists_hom.mp hL₂
  exact mem_linearCharacters_iff_exists_hom.mpr ⟨μ₁ * μ₂, rfl⟩

/-- `linearCharacters G` is closed under inversion $g \mapsto L(g^{-1})$. -/
theorem inv_comp_mem_linearCharacters {G : Type*} [Group G] [Finite G] {L : G → ℂ}
    (hL : L ∈ linearCharacters G) : (fun g : G ↦ L g⁻¹) ∈ linearCharacters G := by
  obtain ⟨μ, rfl⟩ := mem_linearCharacters_iff_exists_hom.mp hL
  refine mem_linearCharacters_iff_exists_hom.mpr ⟨⟨⟨fun g ↦ (μ g)⁻¹, by simp⟩, fun g h ↦ by
    apply Units.ext; simp [mul_comm]⟩, funext fun g ↦ by simp⟩

/-- Pointwise multiplication by $L \in \mathrm{Lin}(G)$ preserves irreducible characters. -/
theorem mul_mem_irreducibleCharacters_iff_of_mem_linearCharacters {G : Type*} [Group G] [Finite G]
    {L : G → ℂ} (hL : L ∈ linearCharacters G) (θ : G → ℂ) :
    θ * L ∈ TauCeti.irreducibleCharacters ℂ G ↔ θ ∈ TauCeti.irreducibleCharacters ℂ G := by
  have hmul : ∀ {φ K : G → ℂ}, φ ∈ TauCeti.irreducibleCharacters ℂ G →
      K ∈ linearCharacters G → φ * K ∈ TauCeti.irreducibleCharacters ℂ G := by
    intro φ K hφ hK
    obtain ⟨V, _, rfl⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters hφ
    obtain ⟨μ, rfl⟩ := mem_linearCharacters_iff_exists_hom.mp hK
    have : Simple (FDRep.charTwist μ V) := FDRep.simple_charTwist μ V
    have hchar : (FDRep.charTwist μ V).character = V.character * fun g ↦ (μ g : ℂ) :=
      funext fun g ↦ by rw [FDRep.character_charTwist, Pi.mul_apply, mul_comm]
    exact hchar ▸ FDRep.character_mem_irreducibleCharacters (FDRep.charTwist μ V)
  refine ⟨fun hθL ↦ ?_, fun hθ ↦ hmul hθ hL⟩
  have hprod := hmul hθL (inv_comp_mem_linearCharacters hL)
  have hcancel : (θ * L) * (fun g : G ↦ L g⁻¹) = θ :=
    funext fun g ↦ by simp [mul_assoc, mul_inv_apply_of_mem_linearCharacters hL g]
  rwa [hcancel] at hprod

/-- Twisting both arguments by $L \in \mathrm{Lin}(G)$ leaves the character sum unchanged. -/
theorem sum_mul_linearCharacter_inv_eq {G : Type*} [Group G] [Fintype G]
    {L : G → ℂ} (hL : L ∈ linearCharacters G) (f θ : G → ℂ) :
    (∑ g : G, (f * L) g * (θ * L) g⁻¹) = ∑ g : G, f g * θ g⁻¹ :=
  Finset.sum_congr rfl fun g _ ↦ by
    simp only [Pi.mul_apply]
    calc
      f g * L g * (θ g⁻¹ * L g⁻¹) = f g * θ g⁻¹ * (L g * L g⁻¹) := by ring
      _ = f g * θ g⁻¹ := by rw [mul_inv_apply_of_mem_linearCharacters hL g, mul_one]

/-- Twisting by $L \in \mathrm{Lin}(G)$ preserves `TauCeti.irreducibleConstituents`. -/
theorem mul_mem_irreducibleConstituents_mul_iff {G : Type*} [Group G] [Fintype G]
    {L : G → ℂ} (hL : L ∈ linearCharacters G) (f θ : G → ℂ) :
    θ * L ∈ TauCeti.irreducibleConstituents ℂ (f * L) ↔
      θ ∈ TauCeti.irreducibleConstituents ℂ f := by
  rw [TauCeti.mem_irreducibleConstituents_iff, TauCeti.mem_irreducibleConstituents_iff,
    mul_mem_irreducibleCharacters_iff_of_mem_linearCharacters hL, sum_mul_linearCharacter_inv_eq hL]

/-- The set $\mathrm{Irr}(G \mid \psi)$ of complex irreducible characters of $G$ whose restriction
to $K \le G$ has $\psi$ as an irreducible constituent. -/
noncomputable def irrLyingOver {G : Type*} [Group G] [Fintype G] (K : Subgroup G) (ψ : K → ℂ) :
    Set (G → ℂ) :=
  let _ : Fintype K := Fintype.ofFinite K
  {χ ∈ TauCeti.irreducibleCharacters ℂ G |
    ψ ∈ TauCeti.irreducibleConstituents ℂ (χ ∘ K.subtype)}

/-- Unfolding identity for `irrLyingOver`. -/
theorem irrLyingOver_def {G : Type*} [Group G] [Fintype G] (K : Subgroup G) (ψ : K → ℂ) :
    irrLyingOver K ψ =
      let _ : Fintype K := Fintype.ofFinite K
      {χ ∈ TauCeti.irreducibleCharacters ℂ G |
        ψ ∈ TauCeti.irreducibleConstituents ℂ (χ ∘ K.subtype)} := rfl

/-- Membership in `irrLyingOver K ψ`. -/
@[simp, grind =]
theorem mem_irrLyingOver_iff {G : Type*} [Group G] [Fintype G] {K : Subgroup G}
    [hK : Fintype K] {ψ : K → ℂ} {χ : G → ℂ} :
    χ ∈ irrLyingOver K ψ ↔
      χ ∈ TauCeti.irreducibleCharacters ℂ G ∧
        ψ ∈ TauCeti.irreducibleConstituents ℂ (χ ∘ K.subtype) := by
  have hsub : Fintype.ofFinite K = hK := Subsingleton.elim _ _
  cases hsub
  rfl

/-- Every element of `irrLyingOver K ψ` is an irreducible character of $G$. -/
theorem irrLyingOver_subset_irreducibleCharacters {G : Type*} [Group G] [Fintype G]
    (K : Subgroup G) (ψ : K → ℂ) :
    irrLyingOver K ψ ⊆ TauCeti.irreducibleCharacters ℂ G := by
  let _ : Fintype K := Fintype.ofFinite K
  exact fun _ h ↦ (mem_irrLyingOver_iff.mp h).1

/-- For simple $V \in \mathrm{FDRep}_{\mathbb{C}}(G)$ and $W \in \mathrm{FDRep}_{\mathbb{C}}(K)$,
`V.character ∈ irrLyingOver K W.character` iff `V.LiesOver K.subtype W`. -/
theorem character_mem_irrLyingOver_iff_liesOver {G : Type*} [Group G] [Fintype G]
    (K : Subgroup G) (V : FDRep ℂ G) [Simple V] (W : FDRep ℂ K) [Simple W] :
    V.character ∈ irrLyingOver K W.character ↔ V.LiesOver K.subtype W := by
  let _ : Fintype K := Fintype.ofFinite K
  rw [mem_irrLyingOver_iff, and_iff_right (FDRep.character_mem_irreducibleCharacters V)]
  have hres : V.character ∘ K.subtype = (K.resFDRep V).character := rfl
  rw [hres, TauCeti.mem_irreducibleConstituents_character_of_simple_iff,
    Module.finrank_pos_iff_exists_ne_zero, FDRep.liesOver_iff]

/-- By Frobenius reciprocity, `irrLyingOver K W.character` equals the irreducible constituents
of `(TauCeti.indFDRep W).character`. -/
theorem irrLyingOver_eq_irreducibleConstituents_indFDRep {G : Type*} [Group G] [Fintype G]
    (K : Subgroup G) (W : FDRep ℂ K) [Simple W] :
    irrLyingOver K W.character =
      TauCeti.irreducibleConstituents ℂ (TauCeti.indFDRep W).character := by
  let _ : Fintype K := Fintype.ofFinite K
  ext χ
  rw [mem_irrLyingOver_iff, TauCeti.mem_irreducibleConstituents_iff,
    TauCeti.mem_irreducibleConstituents_iff]
  refine and_congr_right fun hχ ↦ ?_
  obtain ⟨V, _, rfl⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters hχ
  have hres : V.character ∘ K.subtype = (K.resFDRep V).character := rfl
  rw [hres, and_iff_right (FDRep.character_mem_irreducibleCharacters W)]
  have hG : IsUnit (Nat.card G : ℂ) := (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit
  have hsymm : (∑ k : K, (K.resFDRep V).character k * W.character k⁻¹) =
      ∑ k : K, W.character k * V.character (k : G)⁻¹ :=
    Fintype.sum_equiv (Equiv.inv K) _ _ fun k ↦ by simp [mul_comm]
  have hfrob := TauCeti.frobenius_reciprocity hG W V
  rw [hsymm]
  have hsum : ∀ (inst₁ inst₂ : Fintype K),
      (@Finset.univ K inst₁).sum (fun k : K ↦ W.character k * V.character (k : G)⁻¹) =
        (@Finset.univ K inst₂).sum (fun k : K ↦ W.character k * V.character (k : G)⁻¹) :=
    fun inst₁ inst₂ ↦ by rw [Subsingleton.elim inst₁ inst₂]
  have heq : (Nat.card K : ℂ)⁻¹ * ∑ k : K, W.character k * V.character (k : G)⁻¹ =
      (Nat.card G : ℂ)⁻¹ * ∑ g : G, (TauCeti.indFDRep W).character g * V.character g⁻¹ := by
    rw [hfrob]; congr 1; exact hsum _ _
  exact iff_of_eq (congrArg (· ≠ 0) heq)

/-- Multiplicity `[V ↓_K, φ]` of $\varphi : K \to \mathbb{C}$ in $V\downarrow_K$: when
$\varphi \in \mathrm{Irr}(K)$, equals $\dim_{\mathbb{C}} \mathrm{Hom}_K(W, V\downarrow_K)$ for an
irreducible $W$ affording $\varphi$, and $0$ otherwise. -/
noncomputable def branchingCoeff {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) (V : FDRep ℂ G) (φ : K → ℂ) : ℕ := by
  classical
  exact if hφ : φ ∈ TauCeti.irreducibleCharacters ℂ K then
    let _ : Invertible (Nat.card K : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    let i := (TauCeti.finEquivIrreducibleCharacters ℂ K).symm ⟨φ, hφ⟩
    Module.finrank ℂ (FDRep.of (TauCeti.irreducibleRepresentation ℂ i) ⟶
      (Action.res (FGModuleCat ℂ) K.subtype).obj V)
  else 0

/-- Outside `TauCeti.irreducibleCharacters ℂ K`, `branchingCoeff K V φ` vanishes. -/
theorem branchingCoeff_of_notMem {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) (V : FDRep ℂ G) {φ : K → ℂ}
    (hφ : φ ∉ TauCeti.irreducibleCharacters ℂ K) : branchingCoeff K V φ = 0 := by
  classical
  unfold branchingCoeff
  exact dite_eq_right hφ

/-- For $\varphi \in \mathrm{Irr}(K)$, `(branchingCoeff K V φ : ℂ)` equals
$|K|^{-1} \sum_{k \in K} \chi_V(k) \varphi(k^{-1})$. -/
theorem cast_branchingCoeff {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [Fintype K] (V : FDRep ℂ G) {φ : K → ℂ}
    (hφ : φ ∈ TauCeti.irreducibleCharacters ℂ K) :
    ((branchingCoeff K V φ : ℕ) : ℂ) =
      (Nat.card K : ℂ)⁻¹ * ∑ k : K, V.character (k : G) * φ k⁻¹ := by
  classical
  let _ : Invertible (Nat.card K : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  unfold branchingCoeff
  rw [dite_eq_left hφ]
  let i := (TauCeti.finEquivIrreducibleCharacters ℂ K).symm ⟨φ, hφ⟩
  have hi : (FDRep.of (TauCeti.irreducibleRepresentation ℂ i)).character = φ := by
    rw [FDRep.character_of, TauCeti.character_irreducibleRepresentation,
      ← TauCeti.coe_finEquivIrreducibleCharacters_apply]
    exact congrArg Subtype.val
      ((TauCeti.finEquivIrreducibleCharacters ℂ K).apply_symm_apply ⟨φ, hφ⟩)
  rw [← TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank
    (K.resFDRep V) (FDRep.of (TauCeti.irreducibleRepresentation ℂ i)),
    TauCeti.ClassFunction.characterPairing_ofFDRep]
  simp_rw [hi]
  rfl

/-- For any simple $W \in \mathrm{FDRep}_{\mathbb{C}}(K)$, `branchingCoeff K V W.character` equals
$\dim_{\mathbb{C}} \mathrm{Hom}_K(W, V\downarrow_K)$. -/
theorem branchingCoeff_character_of_simple {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) (V : FDRep ℂ G) (W : FDRep ℂ K) [Simple W] :
    branchingCoeff K V W.character =
      Module.finrank ℂ (W ⟶ (Action.res (FGModuleCat ℂ) K.subtype).obj V) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Invertible (Nat.card K : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  apply Nat.cast_injective (R := ℂ)
  rw [cast_branchingCoeff K V (FDRep.character_mem_irreducibleCharacters W),
    ← TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank (K.resFDRep V) W,
    TauCeti.ClassFunction.characterPairing_ofFDRep]
  rfl

/-- `branchingCoeff K V φ` depends on $V$ only through `V.character` on $K$. -/
theorem branchingCoeff_congr {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) {V₁ V₂ : FDRep ℂ G}
    (hchar : ∀ k : K, V₁.character (k : G) = V₂.character (k : G)) (φ : K → ℂ) :
    branchingCoeff K V₁ φ = branchingCoeff K V₂ φ := by
  let _ : Fintype K := Fintype.ofFinite K
  by_cases hφ : φ ∈ TauCeti.irreducibleCharacters ℂ K
  · apply Nat.cast_injective (R := ℂ)
    rw [cast_branchingCoeff K V₁ hφ, cast_branchingCoeff K V₂ hφ]; simp_rw [hchar]
  · rw [branchingCoeff_of_notMem K V₁ hφ, branchingCoeff_of_notMem K V₂ hφ]

/-- `0 < branchingCoeff K V φ` holds iff $\varphi$ is an irreducible constituent of
`((Action.res (FGModuleCat ℂ) K.subtype).obj V)`'s character. -/
@[simp, grind =]
theorem branchingCoeff_pos_iff {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [Fintype K] (V : FDRep ℂ G) (φ : K → ℂ) :
    0 < branchingCoeff K V φ ↔
      φ ∈ TauCeti.irreducibleConstituents ℂ (K.resFDRep V).character := by
  classical
  by_cases hφ : φ ∈ TauCeti.irreducibleCharacters ℂ K
  · rw [TauCeti.mem_irreducibleConstituents_iff, and_iff_right hφ,
      show (0 < branchingCoeff K V φ) ↔ ((branchingCoeff K V φ : ℕ) : ℂ) ≠ 0 by
        rw [Nat.cast_ne_zero]; omega, cast_branchingCoeff K V hφ]
    rfl
  · rw [branchingCoeff_of_notMem K V hφ]
    simp [TauCeti.mem_irreducibleConstituents_iff, hφ]

/-- `branchingCoeff K V φ ≠ 0` iff $\varphi$ is an irreducible constituent of `(K.resFDRep V)`. -/
theorem branchingCoeff_ne_zero_iff {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [Fintype K] (V : FDRep ℂ G) (φ : K → ℂ) :
    branchingCoeff K V φ ≠ 0 ↔
      φ ∈ TauCeti.irreducibleConstituents ℂ (K.resFDRep V).character := by
  rw [← Nat.pos_iff_ne_zero, branchingCoeff_pos_iff]

/-- `branchingCoeff` is additive over binary biproducts. -/
@[simp]
theorem branchingCoeff_biprod {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) (V₁ V₂ : FDRep ℂ G) (φ : K → ℂ) :
    branchingCoeff K (V₁ ⊞ V₂) φ = branchingCoeff K V₁ φ + branchingCoeff K V₂ φ := by
  let _ : Fintype K := Fintype.ofFinite K
  by_cases hφ : φ ∈ TauCeti.irreducibleCharacters ℂ K
  · apply Nat.cast_injective (R := ℂ)
    push_cast
    rw [cast_branchingCoeff K (V₁ ⊞ V₂) hφ, cast_branchingCoeff K V₁ hφ,
      cast_branchingCoeff K V₂ hφ]
    simp [FDRep.char_biprod, add_mul, Finset.sum_add_distrib, mul_add]
  · simp [branchingCoeff_of_notMem K _ hφ]

/-- Linearity of `branchingCoeff K V φ` under a finite $\mathbb{N}$-linear decomposition of
`V.character` on $K$. -/
theorem branchingCoeff_eq_sum_of_character_eq {G : Type*} [Group G] [Finite G]
    {ι : Type*} (s : Finset ι) (K : Subgroup G) (V : FDRep ℂ G)
    (W : ι → FDRep ℂ G) (a : ι → ℕ)
    (hchar : ∀ k : K, V.character (k : G) = ∑ i ∈ s, a i * (W i).character (k : G))
    (φ : K → ℂ) :
    branchingCoeff K V φ = ∑ i ∈ s, a i * branchingCoeff K (W i) φ := by
  let _ : Fintype K := Fintype.ofFinite K
  by_cases hφ : φ ∈ TauCeti.irreducibleCharacters ℂ K
  · apply Nat.cast_injective (R := ℂ)
    push_cast
    rw [cast_branchingCoeff K V hφ]
    simp_rw [cast_branchingCoeff K _ hφ, hchar, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [mul_assoc]; rw [← Finset.mul_sum, mul_left_comm]
  · simp [branchingCoeff_of_notMem K _ hφ]

/-- Frobenius reciprocity in `branchingCoeff` form: `branchingCoeff K V W.character` equals
$\dim_{\mathbb{C}} \mathrm{Hom}_G(\mathrm{Ind}_K^G W, V)$ for simple $W$. -/
theorem branchingCoeff_eq_finrank_hom_indFDRep {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) (V : FDRep ℂ G) (W : FDRep ℂ K) [Simple W] :
    branchingCoeff K V W.character = Module.finrank ℂ (TauCeti.indFDRep W ⟶ V) := by
  rw [branchingCoeff_character_of_simple, ← FDRep.finrank_hom_indFDRep]

/-- Expansion of `V.character` on $K$ into complex irreducible characters of $K$ weighted by
`branchingCoeff K V`. -/
theorem character_res_eq_sum_branchingCoeff {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) (V : FDRep ℂ G) [Fintype (TauCeti.irreducibleCharacters ℂ K)] (k : K) :
    V.character (k : G) =
      ∑ χ : TauCeti.irreducibleCharacters ℂ K, (branchingCoeff K V χ.1 : ℂ) * χ.1 k := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Invertible (Nat.card K : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let VK : FDRep ℂ K := K.resFDRep V
  have hexp := congrFun (TauCeti.character_eq_sum_nsmul_irreducibleCharacter VK) k
  change V.character (k : G) = _ at hexp
  rw [hexp, Finset.sum_apply, ← Equiv.sum_comp (TauCeti.finEquivIrreducibleCharacters ℂ K)
    (fun χ : TauCeti.irreducibleCharacters ℂ K ↦ (branchingCoeff K V χ.1 : ℂ) * χ.1 k)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, nsmul_eq_mul, TauCeti.coe_finEquivIrreducibleCharacters_apply]
  congr 1
  let W : FDRep ℂ K := FDRep.of (TauCeti.irreducibleRepresentation ℂ i)
  have : Simple W :=
    (FDRep.simple_iff_isIrreducible W).mpr (by rw [FDRep.of_ρ']; exact inferInstance)
  have hWchar : W.character = TauCeti.irreducibleCharacter ℂ i :=
    TauCeti.character_irreducibleRepresentation ℂ i
  rw [← hWchar, branchingCoeff_character_of_simple]
  have hfin : Module.finrank ℂ (Representation.IntertwiningMap VK.ρ
      (TauCeti.irreducibleRepresentation ℂ i)) = Module.finrank ℂ (VK ⟶ W) :=
    ((FDRep.forget₂HomLinearEquiv VK W).symm.trans
      (Rep.homLinearEquiv _ _)).symm.finrank_eq
  rw [hfin]
  have hsymm : (Module.finrank ℂ (VK ⟶ W) : ℂ) = (Module.finrank ℂ (W ⟶ VK) : ℂ) := by
    rw [← TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank W VK,
      ← TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank VK W,
      TauCeti.ClassFunction.characterPairing_symm]
  exact congrArg Nat.cast (Nat.cast_injective hsymm)

/-- Transitivity of irreducible constituents along a subgroup chain $K_1 \le K_2 \le G$. -/
theorem mem_irreducibleConstituents_res_iff_exists_of_le {G : Type*} [Group G] [Finite G]
    {K₁ K₂ : Subgroup G} [Fintype K₁] [Fintype K₂] (hle : K₁ ≤ K₂) (V : FDRep ℂ G) (ψ : K₁ → ℂ) :
    ψ ∈ TauCeti.irreducibleConstituents ℂ (K₁.resFDRep V).character ↔
      ∃ θ ∈ TauCeti.irreducibleConstituents ℂ (K₂.resFDRep V).character,
        ψ ∈ TauCeti.irreducibleConstituents ℂ (θ ∘ Subgroup.inclusion hle) := by
  classical
  let _ : Invertible (Nat.card K₁ : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Invertible (Nat.card K₂ : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Fintype (TauCeti.irreducibleCharacters ℂ K₂) := Fintype.ofFinite _
  have hexp1 : (K₁.resFDRep V).character =
      ∑ χ : TauCeti.irreducibleCharacters ℂ K₂,
        branchingCoeff K₂ V χ.1 • (χ.1 ∘ Subgroup.inclusion hle) := by
    funext x
    simpa [Finset.sum_apply, nsmul_eq_mul] using
      character_res_eq_sum_branchingCoeff K₂ V (Subgroup.inclusion hle x)
  have hdist :
      (Nat.card K₁ : ℂ)⁻¹ * ∑ x : K₁,
          (∑ χ : TauCeti.irreducibleCharacters ℂ K₂,
            branchingCoeff K₂ V χ.1 • (χ.1 ∘ Subgroup.inclusion hle)) x * ψ x⁻¹ =
        ∑ χ : TauCeti.irreducibleCharacters ℂ K₂,
          (branchingCoeff K₂ V χ.1 : ℂ) *
            ((Nat.card K₁ : ℂ)⁻¹ * ∑ x : K₁, (χ.1 ∘ Subgroup.inclusion hle) x * ψ x⁻¹) := by
    simp only [Finset.sum_apply, Pi.smul_apply, Finset.sum_mul]
    simp_rw [nsmul_eq_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  constructor
  · intro hψ
    obtain ⟨hψirr, hsum⟩ := TauCeti.mem_irreducibleConstituents_iff.mp hψ
    rw [hexp1, hdist] at hsum
    obtain ⟨χ, -, hχne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    obtain ⟨hbne, hpair⟩ := mul_ne_zero_iff.mp hχne
    have hbpos : 0 < branchingCoeff K₂ V χ.1 := Nat.pos_of_ne_zero (by exact_mod_cast hbne)
    exact ⟨χ.1, (branchingCoeff_pos_iff K₂ V χ.1).mp hbpos,
      TauCeti.mem_irreducibleConstituents_iff.mpr ⟨hψirr, hpair⟩⟩
  · rintro ⟨θ, hθ, hψθ⟩
    obtain ⟨hψirr, hpair⟩ := TauCeti.mem_irreducibleConstituents_iff.mp hψθ
    have hθirr : θ ∈ TauCeti.irreducibleCharacters ℂ K₂ :=
      TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ hθ
    have hbpos : 0 < branchingCoeff K₂ V θ := (branchingCoeff_pos_iff K₂ V θ).mpr hθ
    have hnonneg (χ : TauCeti.irreducibleCharacters ℂ K₂) :
        ∃ m : ℕ, (Nat.card K₁ : ℂ)⁻¹ * ∑ x : K₁, (χ.1 ∘ Subgroup.inclusion hle) x * ψ x⁻¹ =
          (m : ℂ) := by
      obtain ⟨U, hU_simple, hU⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters χ.2
      obtain ⟨W, hW_simple, hW⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters hψirr
      let R := (Action.res (FGModuleCat ℂ) (Subgroup.inclusion hle)).obj U
      refine ⟨Module.finrank ℂ (W ⟶ R), ?_⟩
      rw [← hU, ← hW, ← TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank R W,
        TauCeti.ClassFunction.characterPairing_ofFDRep]
      rfl
    choose m hm using hnonneg
    refine TauCeti.mem_irreducibleConstituents_iff.mpr ⟨hψirr, ?_⟩
    rw [hexp1, hdist]
    simp_rw [hm]
    simp only [← Nat.cast_mul, ← Nat.cast_sum, Nat.cast_ne_zero]
    have hmpos : 0 < m ⟨θ, hθirr⟩ :=
      Nat.pos_of_ne_zero (by exact_mod_cast (hm ⟨θ, hθirr⟩ ▸ hpair))
    have hle_sum : branchingCoeff K₂ V θ * m ⟨θ, hθirr⟩ ≤
        ∑ χ : TauCeti.irreducibleCharacters ℂ K₂, branchingCoeff K₂ V χ.1 * m χ :=
      Finset.single_le_sum (f := fun χ : TauCeti.irreducibleCharacters ℂ K₂ ↦
          branchingCoeff K₂ V χ.1 * m χ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨θ, hθirr⟩)
    have hterm : 0 < branchingCoeff K₂ V θ * m ⟨θ, hθirr⟩ := Nat.mul_pos hbpos hmpos
    exact Nat.ne_of_gt (lt_of_lt_of_le hterm hle_sum)

end CharacterInfrastructure

end Papers.arxiv_2301_07580

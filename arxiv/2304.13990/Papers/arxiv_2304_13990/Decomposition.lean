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

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.GroupTheory.Perm.Sign
public import Papers.arxiv_2304_13990.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.RepresentationTheory.CharacterTable.Table

/-!
# Orthogonal Direct Sum Decompositions, Cyclic Subspaces, and O-Bases

Develops the remaining Section 1 structural results of Gholami and Zamani (`arXiv:2304.13990`):

- Double-sum inner product formula from Theorem 1.1 (`inner_symmBasisVec_eq_double_sum`).
- Pairwise orthogonality of Cartesian symmetry classes $V^\chi(G) \perp V^\psi(G)$ for distinct
  irreducible characters $\chi \ne \psi$ (`orthogonal_cartesianSymmetryClass_of_ne`).
- Cyclic subspaces $V_{ij}^\chi$ and the orthogonal direct sum decomposition
  $V^\chi(G) = \bigoplus_{i, q \in G \backslash \alpha}^\perp V_{i, q.\mathrm{out}}^\chi$
  (`finrank_cartesianSymmetryClass_eq_sum_cyclicSubspace`).
- Definitions of $O$-bases for $V^\chi(G)$ (`HasOBasis`) and for $\times^\alpha V$
  (`AmbientHasOBasis`).
- Linear-character specialization ($\chi(1) = 1$) and dimensions for the trivial and alternating
  characters of $S_m$.

## Main declarations

- `inner_symmBasisVec_eq_double_sum`: double-sum expansion of
  $\langle f_{ij}^\chi, f_{rs}^\chi \rangle$.
- `orthogonal_cartesianSymmetryClass_of_ne` and `iSup_cartesianSymmetryClass_eq_top`: pairwise
  orthogonality and completeness of the orthogonal direct sum decomposition
  $\times^\alpha V = \sum_{\chi \in \mathrm{Irr}(G)}^\perp V^\chi(G)$.
- `cyclicSubspace` and `finrank_cartesianSymmetryClass_eq_sum_cyclicSubspace`: cyclic subspaces
  $V_{ij}^\chi$ and Equation (2) orthogonal direct sum dimension decomposition of $V^\chi(G)$.
- `HasOBasis` and `AmbientHasOBasis`: existence of an orthogonal basis of standard symmetrized
  vectors.
- `hasOBasis_and_finrank_of_degree_one`, `finrank_cartesianSymmetryClass_trivial_top`,
  `finrank_cartesianSymmetryClass_sign_top`: linear character dimension formulas and $S_m$
  examples.

## Source correspondence

- Section 1 (`Cartesian_Symmetry_Classes_1402_09_10.tex`, lines 117–202): orthogonal direct sum
  $\times^m V = \bigoplus_{\lambda \in \mathrm{Irr}(G)}^\perp V^\lambda(G)$, Theorem 1.1, cyclic
  subspaces $V_{ij}^\lambda$, Equation (2), linear character
  dimension formula, $S_m$ trivial/alternating examples, and $O$-basis definition.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_13990

open scoped InnerProductSpace BigOperators

noncomputable section

/-! ### Double-Sum Inner Product and Orthogonality Across Irreducible Characters -/

section InnerAndOrthogonal

variable {ι α : Type*} [Fintype ι] [Fintype α]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **Theorem 1.1** (double-sum form):
$\langle f_{ij}^\chi, f_{rs}^\chi \rangle =
\frac{\chi(1)^2}{|G|^2} \sum_{\sigma, \tau \in G}
\chi(\sigma) \overline{\chi(\tau)} \delta_{ir} \delta_{\sigma^{-1}(j), \tau^{-1}(s)}$. -/
theorem inner_symmBasisVec_eq_double_sum [DecidableEq ι] [DecidableEq α]
    (G : Subgroup (Equiv.Perm α)) [Fintype G]
    {χ : G → ℂ} (hχ : IsIrreducibleCharacter G χ) (f : OrthonormalBasis ι ℂ V)
    (i r : ι) (j s : α) :
    ⟪symmBasisVec G χ f i j, symmBasisVec G χ f r s⟫_ℂ =
      ((χ 1) ^ 2 / (Fintype.card G : ℂ) ^ 2) *
        ∑ σ : G, ∑ τ : G,
          χ σ * star (χ τ) *
            if i = r ∧ σ.1⁻¹ j = τ.1⁻¹ s then (1 : ℂ) else 0 := by
  classical
  obtain ⟨d, _, hd⟩ := hχ.exists_nat_degree
  have hstar_coeff : star (χ 1 / (Fintype.card G : ℂ)) = χ 1 / (Fintype.card G : ℂ) := by
    simp [hd]
  have h1 : ⟪symmBasisVec G χ f i j, symmBasisVec G χ f r s⟫_ℂ =
      ((χ 1) ^ 2 / (Fintype.card G : ℂ) ^ 2) *
        ∑ σ : G, ∑ τ : G,
          star (χ σ) * χ τ *
            if i = r ∧ σ.1 j = τ.1 s then (1 : ℂ) else 0 := by
    simp only [symmBasisVec_def, cartesianSymmetrizer_apply, inner_smul_left, inner_smul_right,
      sum_inner, inner_sum, cartesianPermOp_stdBasisVec, inner_stdBasisVec]
    have hstar_coeff' :
        (starRingEnd ℂ) (χ 1 / (Fintype.card G : ℂ)) = χ 1 / (Fintype.card G : ℂ) := by
      simpa using hstar_coeff
    simp only [hstar_coeff']
    have hpull :
        ∑ x : G, χ x * (χ 1 / (Fintype.card G : ℂ) *
          ∑ x_1 : G, (starRingEnd ℂ) (χ x_1) *
            if i = r ∧ x_1.1 j = x.1 s then (1 : ℂ) else 0) =
        (χ 1 / (Fintype.card G : ℂ)) *
          ∑ x_1 : G, ∑ x : G, (starRingEnd ℂ) (χ x_1) * χ x *
            if i = r ∧ x_1.1 j = x.1 s then (1 : ℂ) else 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x_1 _ ↦ ?_
      ring
    rw [hpull, ← mul_assoc]
    have hcoeff :
        (χ 1 / (Fintype.card G : ℂ)) * (χ 1 / (Fintype.card G : ℂ)) =
          (χ 1) ^ 2 / (Fintype.card G : ℂ) ^ 2 := by
      ring
    rw [hcoeff]
    rfl
  rw [h1]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun σ ↦ ?_
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun τ ↦ ?_
  simp only [Equiv.inv_apply, Subgroup.coe_inv, inv_inv, hχ.apply_inv]
  congr 2
  exact (star_star (χ τ)).symm

/-- For distinct irreducible characters $\chi \ne \psi$ of $G$, the symmetrizers satisfy
$\langle C_\chi u, C_\psi v \rangle = 0$. -/
theorem inner_cartesianSymmetrizer_eq_zero_of_ne (G : Subgroup (Equiv.Perm α)) [Fintype G]
    {χ ψ : G → ℂ} (hχ : IsIrreducibleCharacter G χ) (hψ : IsIrreducibleCharacter G ψ)
    (hne : χ ≠ ψ) (u v : CartesianSpace α V) :
    ⟪cartesianSymmetrizer G χ u, cartesianSymmetrizer G ψ v⟫_ℂ = 0 := by
  obtain ⟨W₁, _, _, _, ρ₁, hirr₁, rfl⟩ := hχ
  obtain ⟨W₂, _, _, _, ρ₂, hirr₂, rfl⟩ := hψ
  have hχ₁ : IsIrreducibleCharacter G ρ₁.character :=
    ⟨W₁, inferInstance, inferInstance, inferInstance, ρ₁, hirr₁, rfl⟩
  have hnot_equiv : IsEmpty (Representation.Equiv ρ₁ ρ₂) := by
    refine ⟨fun e ↦ hne ?_⟩
    ext g
    simp only [Representation.character]
    let b₁ := Module.finBasis ℂ W₁
    let b₂ := b₁.map e.toLinearEquiv
    rw [LinearMap.trace_eq_matrix_trace (b := b₁), LinearMap.trace_eq_matrix_trace (b := b₂),
      Matrix.trace, Matrix.trace]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b₂, Module.Basis.map_apply,
      Module.Basis.map_repr, LinearEquiv.trans_apply]
    have hcomm := LinearMap.congr_fun (e.isIntertwining' g) (b₁ idx)
    change e.toLinearEquiv (ρ₁ g (b₁ idx)) = ρ₂ g (e.toLinearEquiv (b₁ idx)) at hcomm
    rw [← hcomm, LinearEquiv.symm_apply_apply]
  rw [inner_cartesianSymmetrizer_left (G := G) (hχ := hχ₁)]
  have hcomp : cartesianSymmetrizer G ρ₁.character (cartesianSymmetrizer G ρ₂.character v) = 0 := by
    have hschur : ∀ π : G, ∑ σ : G, ρ₁.character σ * ρ₂.character (σ⁻¹ * π) = 0 := by
      intro π
      have havg : ∀ (L : W₂ →ₗ[ℂ] W₁), (∑ σ : G, ρ₁ σ ∘ₗ L ∘ₗ ρ₂ σ⁻¹) = 0 := by
        intro L
        let M : W₂ →ₗ[ℂ] W₁ := ∑ σ : G, ρ₁ σ ∘ₗ L ∘ₗ ρ₂ σ⁻¹
        have hM_comm : ∀ h : G, M ∘ₗ ρ₂ h = ρ₁ h ∘ₗ M := by
          intro h
          dsimp [M]
          ext w
          simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
          refine (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun τ ↦ ?_).symm
          have h1 : (h * τ)⁻¹ * h = τ⁻¹ := by group
          have h2 : ρ₂ (h * τ)⁻¹ (ρ₂ h w) = ρ₂ τ⁻¹ w := by
            rw [← mul_apply_eq_comp, ← map_mul, h1]
          simp only [Equiv.coe_mulLeft, map_mul, mul_apply_eq_comp]
          rw [h2]
        by_contra hM0
        let K : Subrepresentation ρ₂ :=
          { toSubmodule := LinearMap.ker M
            apply_mem_toSubmodule := fun g w hw ↦ by
              change w ∈ LinearMap.ker M at hw
              change (ρ₂ g) w ∈ LinearMap.ker M
              rw [LinearMap.mem_ker] at hw ⊢
              have hc := LinearMap.congr_fun (hM_comm g) w
              simp only [LinearMap.comp_apply] at hc
              rw [hc, hw, map_zero] }
        let R : Subrepresentation ρ₁ :=
          { toSubmodule := LinearMap.range M
            apply_mem_toSubmodule := fun g y hy ↦ by
              rcases hy with ⟨w, rfl⟩
              refine ⟨ρ₂ g w, ?_⟩
              have hc := LinearMap.congr_fun (hM_comm g) w
              simpa [LinearMap.comp_apply] using hc }
        have hK_bot : LinearMap.ker M = ⊥ := by
          rcases hirr₂.eq_bot_or_eq_top K with hK | hK
          · exact congrArg Subrepresentation.toSubmodule hK
          · exfalso
            apply hM0
            ext w
            have hw : w ∈ (⊤ : Subrepresentation ρ₂).toSubmodule := trivial
            rw [← hK] at hw
            exact hw
        have hR_top : LinearMap.range M = ⊤ := by
          rcases hirr₁.eq_bot_or_eq_top R with hR | hR
          · exfalso
            apply hM0
            ext w
            have hw : M w ∈ (⊥ : Subrepresentation ρ₁).toSubmodule := by
              rw [← hR]
              exact ⟨w, rfl⟩
            exact hw
          · exact congrArg Subrepresentation.toSubmodule hR
        let e : W₂ ≃ₗ[ℂ] W₁ :=
          LinearEquiv.ofBijective M
            ⟨LinearMap.ker_eq_bot.mp hK_bot, LinearMap.range_eq_top.mp hR_top⟩
        have heq : Representation.Equiv ρ₁ ρ₂ :=
          { toLinearEquiv := e.symm
            isIntertwining' := fun g ↦ by
              ext y
              apply e.injective
              simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply]
              have hc := LinearMap.congr_fun (hM_comm g) (e.symm y)
              simp only [LinearMap.comp_apply] at hc
              change M (ρ₂ g (e.symm y)) = ρ₁ g (M (e.symm y)) at hc
              have he : M (e.symm y) = y := e.apply_symm_apply y
              rw [he] at hc
              exact hc.symm }
        exact hnot_equiv.false heq
      let b₁ := Module.finBasis ℂ W₁
      let b₂ := Module.finBasis ℂ W₂
      have hcomp_zero : (∑ σ : G, ρ₁.character σ • ρ₂ (σ⁻¹ * π)) = 0 := by
        ext w
        rw [LinearMap.sum_apply, LinearMap.zero_apply]
        apply b₂.ext_elem
        intro q
        have hsum_p :
            (∑ p, ∑ σ : G,
              (b₁.repr (ρ₁ σ (b₁ p))) p * (b₂.repr (ρ₂ (σ⁻¹ * π) w)) q) = 0 := by
          have hstep : ∀ p,
              (∑ σ : G, (b₁.repr (ρ₁ σ (b₁ p))) p * (b₂.repr (ρ₂ (σ⁻¹ * π) w)) q) = 0 := by
            intro p
            have hLp := LinearMap.congr_fun (havg ((b₂.coord q).smulRight (b₁ p))) (ρ₂ π w)
            rw [LinearMap.zero_apply, LinearMap.sum_apply] at hLp
            let projP : W₁ →ₗ[ℂ] ℂ := (Finsupp.lapply p).comp b₁.repr.toLinearMap
            have hcoord := congrArg projP hLp
            rw [map_zero, map_sum] at hcoord
            refine Eq.trans ?_ hcoord
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            simp only [projP, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
              LinearMap.smulRight_apply, Module.Basis.coord_apply, map_smul,
              smul_eq_mul, mul_comm, map_mul, mul_apply_eq_comp]
          simp only [hstep, Finset.sum_const_zero]
        rw [Finset.sum_comm] at hsum_p
        let projQ : W₂ →ₗ[ℂ] ℂ := (Finsupp.lapply q).comp b₂.repr.toLinearMap
        change projQ (∑ σ : G, (ρ₁.character σ • ρ₂ (σ⁻¹ * π)) w) = projQ 0
        rw [map_zero, map_sum]
        refine Eq.trans ?_ hsum_p
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        simp only [projQ, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
          LinearMap.smul_apply, map_smul, smul_eq_mul, ← Finset.sum_mul]
        congr 1
        rw [Representation.character, LinearMap.trace_eq_matrix_trace (b := b₁), Matrix.trace]
        simp [LinearMap.toMatrix_apply]
      have htr := congrArg (LinearMap.trace ℂ W₂) hcomp_zero
      rw [map_zero, map_sum] at htr
      simp_rw [map_smul, smul_eq_mul] at htr
      exact htr
    simp only [cartesianSymmetrizer_apply, map_smul, map_sum]
    simp only [Finset.smul_sum, smul_smul, ← cartesianPermOp_mul]
    rw [Finset.sum_comm]
    have h1 :
        ∑ τ : G, ∑ σ : G,
          (ρ₂.character 1 / (Fintype.card G : ℂ) *
            (ρ₂.character σ * (ρ₁.character 1 / (Fintype.card G : ℂ) * ρ₁.character τ))) •
            cartesianPermOp (τ.1 * σ.1) v =
        ∑ π : G,
          ((ρ₁.character 1 / (Fintype.card G : ℂ)) * (ρ₂.character 1 / (Fintype.card G : ℂ)) *
            ∑ σ : G, ρ₁.character σ * ρ₂.character (σ⁻¹ * π)) • cartesianPermOp π.1 v := by
      have h2 : ∀ τ : G,
          ∑ σ : G,
            (ρ₂.character 1 / (Fintype.card G : ℂ) *
              (ρ₂.character σ * (ρ₁.character 1 / (Fintype.card G : ℂ) * ρ₁.character τ))) •
              cartesianPermOp (τ.1 * σ.1) v =
          ∑ π : G,
            ((ρ₁.character 1 / (Fintype.card G : ℂ)) * (ρ₂.character 1 / (Fintype.card G : ℂ)) *
              (ρ₁.character τ * ρ₂.character (τ⁻¹ * π))) • cartesianPermOp π.1 v := by
        intro τ
        refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
        simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
        congr 1
        ring
      simp_rw [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      rw [← Finset.sum_smul]
      congr 1
      rw [Finset.mul_sum]
    rw [h1]
    simp [hschur]
  rw [hcomp, inner_zero_right]

/-- Distinct irreducible characters $\chi \ne \psi$ give orthogonal Cartesian symmetry classes
$V^\chi(G) \perp V^\psi(G)$. -/
theorem orthogonal_cartesianSymmetryClass_of_ne (G : Subgroup (Equiv.Perm α)) [Fintype G]
    {χ ψ : G → ℂ} (hχ : IsIrreducibleCharacter G χ) (hψ : IsIrreducibleCharacter G ψ)
    (hne : χ ≠ ψ) :
    cartesianSymmetryClass (V := V) G χ ⟂ cartesianSymmetryClass (V := V) G ψ := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro x ⟨u, rfl⟩ y ⟨v, rfl⟩
  exact inner_cartesianSymmetrizer_eq_zero_of_ne G hχ hψ hne u v

/-- Completeness of the orthogonal direct sum decomposition
$\times^\alpha V = \sum_{\chi \in \mathrm{Irr}(G)}^\perp V^\chi(G)$: the supremum of all
Cartesian symmetry classes $V^\chi(G)$ over complex irreducible characters $\chi$ of $G$ is
$\top$. -/
theorem iSup_cartesianSymmetryClass_eq_top (G : Subgroup (Equiv.Perm α)) [Fintype G] :
    (⨆ (χ : {χ : G → ℂ // IsIrreducibleCharacter G χ}),
      cartesianSymmetryClass (V := V) G χ.1) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro u _
  have hcol : ∀ g : G,
      (∑ i : Fin (Nat.card (ConjClasses G)),
        TauCeti.irreducibleCharacter ℂ i 1 * TauCeti.irreducibleCharacter ℂ i g) =
      if g = 1 then (Fintype.card G : ℂ) else 0 := by
    intro g
    have hsum := TauCeti.sum_characterTable_mul_characterTable_inv (k := ℂ) (G := G) g 1
    simp only [inv_one, TauCeti.characterTable_apply, TauCeti.irreducibleCharacter_one] at hsum
    have hterm :
        (∑ i : Fin (Nat.card (ConjClasses G)),
          TauCeti.irreducibleCharacter ℂ i g * (TauCeti.characterDegree ℂ i : ℂ)) =
        ∑ i : Fin (Nat.card (ConjClasses G)),
          TauCeti.irreducibleCharacter ℂ i 1 * TauCeti.irreducibleCharacter ℂ i g := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TauCeti.irreducibleCharacter_one, mul_comm]
    rw [← hterm, hsum]
    by_cases hg : g = 1
    · subst hg
      simp [Nat.card_eq_fintype_card]
    · simp [hg]
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdecomp :
      (∑ i : Fin (Nat.card (ConjClasses G)),
        cartesianSymmetrizer (V := V) G (TauCeti.irreducibleCharacter ℂ i) u) = u := by
    simp_rw [cartesianSymmetrizer_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hinner :
        (∑ τ : G, ∑ i : Fin (Nat.card (ConjClasses G)),
          ((TauCeti.irreducibleCharacter ℂ i 1 / (Fintype.card G : ℂ)) *
            TauCeti.irreducibleCharacter ℂ i τ) • cartesianPermOp τ.1 u) =
        ∑ τ : G, (if τ = 1 then (1 : ℂ) else 0) • cartesianPermOp τ.1 u := by
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [← Finset.sum_smul]
      congr 1
      have hdiv :
          (∑ i : Fin (Nat.card (ConjClasses G)),
            (TauCeti.irreducibleCharacter ℂ i 1 / (Fintype.card G : ℂ)) *
              TauCeti.irreducibleCharacter ℂ i τ) =
          (Fintype.card G : ℂ)⁻¹ *
            ∑ i : Fin (Nat.card (ConjClasses G)),
              TauCeti.irreducibleCharacter ℂ i 1 * TauCeti.irreducibleCharacter ℂ i τ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hdiv, hcol τ]
      by_cases hτ : τ = 1
      · simp [hτ]
      · simp [hτ]
    rw [hinner]
    simp
  rw [← hdecomp]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hi_irr : IsIrreducibleCharacter G (TauCeti.irreducibleCharacter ℂ i) :=
    ⟨Fin (TauCeti.characterDegree ℂ i) → ℂ, inferInstance, inferInstance, inferInstance,
      TauCeti.irreducibleRepresentation ℂ i, inferInstance,
      (TauCeti.character_irreducibleRepresentation ℂ i).symm⟩
  exact Submodule.mem_iSup_of_mem ⟨TauCeti.irreducibleCharacter ℂ i, hi_irr⟩
    ⟨u, rfl⟩

end InnerAndOrthogonal

/-! ### Cyclic Subspaces and Orthogonal Direct Sum Decomposition -/

section CyclicSubspaces

variable {ι α : Type*} [Fintype ι] [Fintype α]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The cyclic subspace
$V_{ij}^\chi = \mathrm{span}_{\mathbb{C}}\{f_{i,\sigma(j)}^\chi \mid \sigma \in G\}$
of $V^\chi(G)$. -/
def cyclicSubspace [DecidableEq α] (G : Subgroup (Equiv.Perm α)) [Fintype G] (χ : G → ℂ)
    (f : OrthonormalBasis ι ℂ V) (i : ι) (j : α) :
    Submodule ℂ (CartesianSpace α V) :=
  Submodule.span ℂ (Set.range fun σ : G ↦ symmBasisVec G χ f i (σ.1 j))

theorem symmBasisVec_smul_mem_cyclicSubspace [DecidableEq α] (G : Subgroup (Equiv.Perm α))
    [Fintype G] (χ : G → ℂ) (f : OrthonormalBasis ι ℂ V) (i : ι) (j : α) (σ : G) :
    symmBasisVec G χ f i (σ.1 j) ∈ cyclicSubspace G χ f i j :=
  Submodule.subset_span ⟨σ, rfl⟩

theorem symmBasisVec_mem_cyclicSubspace [DecidableEq α] (G : Subgroup (Equiv.Perm α))
    [Fintype G] (χ : G → ℂ) (f : OrthonormalBasis ι ℂ V) (i : ι) (j : α) :
    symmBasisVec G χ f i j ∈ cyclicSubspace G χ f i j := by
  simpa using symmBasisVec_smul_mem_cyclicSubspace G χ f i j 1

theorem cyclicSubspace_le_cartesianSymmetryClass [DecidableEq α] (G : Subgroup (Equiv.Perm α))
    [Fintype G] (χ : G → ℂ) (f : OrthonormalBasis ι ℂ V) (i : ι) (j : α) :
    cyclicSubspace G χ f i j ≤ cartesianSymmetryClass G χ := by
  rw [cyclicSubspace, Submodule.span_le]
  rintro _ ⟨σ, rfl⟩
  exact symmBasisVec_mem G χ f i (σ.1 j)

theorem cyclicSubspace_eq_of_smul [DecidableEq α] (G : Subgroup (Equiv.Perm α))
    [Fintype G] (χ : G → ℂ) (f : OrthonormalBasis ι ℂ V) (i : ι) (j : α) (τ : G) :
    cyclicSubspace G χ f i (τ.1 j) = cyclicSubspace G χ f i j := by
  apply le_antisymm
  · rw [cyclicSubspace, Submodule.span_le]
    rintro _ ⟨σ, rfl⟩
    exact symmBasisVec_smul_mem_cyclicSubspace G χ f i j (σ * τ)
  · rw [cyclicSubspace, Submodule.span_le]
    rintro _ ⟨σ, rfl⟩
    have hmul : (fun σ : G ↦ symmBasisVec G χ f i (σ.1 j)) σ =
        symmBasisVec G χ f i ((σ * τ⁻¹).1 (τ.1 j)) := by
      simp [Equiv.Perm.mul_apply]
    rw [hmul]
    exact symmBasisVec_smul_mem_cyclicSubspace G χ f i (τ.1 j) (σ * τ⁻¹)

/-- Cyclic subspaces with distinct first indices $i \ne r$ are orthogonal. -/
theorem orthogonal_cyclicSubspace_of_ne_left [DecidableEq α] (G : Subgroup (Equiv.Perm α))
    [Fintype G] {χ : G → ℂ} (hχ : IsIrreducibleCharacter G χ) (f : OrthonormalBasis ι ℂ V)
    {i r : ι} (hir : i ≠ r) (j s : α) :
    cyclicSubspace G χ f i j ⟂ cyclicSubspace G χ f r s := by
  rw [cyclicSubspace, cyclicSubspace, Submodule.isOrtho_span]
  rintro _ ⟨σ, rfl⟩ _ ⟨τ, rfl⟩
  exact inner_symmBasisVec_of_ne_left G hχ f hir (σ.1 j) (τ.1 s)

/-- Cyclic subspaces $V_{ij}^\chi$ and $V_{rs}^\chi$ are orthogonal when $j$ and $s$ lie in
different $G$-orbits. -/
theorem orthogonal_cyclicSubspace_of_not_same_orbit [DecidableEq α] (G : Subgroup (Equiv.Perm α))
    [Fintype G] {χ : G → ℂ} (hχ : IsIrreducibleCharacter G χ) (f : OrthonormalBasis ι ℂ V)
    (i r : ι) {j s : α} (horb : ∀ τ : G, τ.1 j ≠ s) :
    cyclicSubspace G χ f i j ⟂ cyclicSubspace G χ f r s := by
  rw [cyclicSubspace, cyclicSubspace, Submodule.isOrtho_span]
  rintro _ ⟨σ, rfl⟩ _ ⟨τ, rfl⟩
  refine inner_symmBasisVec_of_not_same_orbit G hχ f i r fun π hpi ↦ horb (τ⁻¹ * π * σ) ?_
  change (τ⁻¹.1 * (π.1 * σ.1)) j = s
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hpi, Subgroup.coe_inv]
  exact Equiv.symm_apply_apply τ.1 s

/-- Every element of $V^\chi(G)$ is a linear combination of the standard $\chi$-symmetrized
vectors $f_{ij}^\chi$. -/
theorem span_symmBasisVec_eq_cartesianSymmetryClass [DecidableEq α] (G : Subgroup (Equiv.Perm α))
    [Fintype G] (χ : G → ℂ) (f : OrthonormalBasis ι ℂ V) :
    Submodule.span ℂ (Set.range fun p : ι × α ↦ symmBasisVec G χ f p.1 p.2) =
      cartesianSymmetryClass G χ := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact symmBasisVec_mem G χ f p.1 p.2
  · rintro _ ⟨u, rfl⟩
    let b := stdBasisVecOrthonormalBasis (α := α) f
    rw [← b.sum_repr u, map_sum]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, ?_⟩)
    simp [b, symmBasisVec_def]

/-- The supremum of the cyclic subspaces $V_{i, q.\mathrm{out}}^\chi$ over $i \in \iota$ and
$q \in G \backslash \alpha$ equals $V^\chi(G)$. -/
theorem iSup_cyclicSubspace_eq_cartesianSymmetryClass [DecidableEq α] (G : Subgroup (Equiv.Perm α))
    [Fintype G] (χ : G → ℂ) (f : OrthonormalBasis ι ℂ V) :
    (⨆ p : ι × MulAction.orbitRel.Quotient G α, cyclicSubspace G χ f p.1 p.2.out) =
      cartesianSymmetryClass G χ := by
  apply le_antisymm
  · exact iSup_le fun p ↦ cyclicSubspace_le_cartesianSymmetryClass G χ f p.1 p.2.out
  · rw [← span_symmBasisVec_eq_cartesianSymmetryClass G χ f, Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    let q : MulAction.orbitRel.Quotient G α := Quotient.mk'' j
    have hrel : MulAction.orbitRel G α q.out j := Quotient.mk_out j
    obtain ⟨σ, hσ⟩ := hrel
    change σ.1 j = q.out at hσ
    refine Submodule.mem_iSup_of_mem ⟨i, q⟩ ?_
    change symmBasisVec G χ f i j ∈ cyclicSubspace G χ f i q.out
    rw [← hσ, cyclicSubspace_eq_of_smul]
    exact symmBasisVec_mem_cyclicSubspace G χ f i j

private lemma finrank_biSup_eq_sum_of_iSupIndep {κ E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A : κ → Submodule ℂ E) (hind : iSupIndep A) (s : Finset κ) :
    Module.finrank ℂ (⨆ i ∈ s, A i : Submodule ℂ E) = ∑ i ∈ s, Module.finrank ℂ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsup : (⨆ i ∈ insert a s, A i : Submodule ℂ E) = A a ⊔ ⨆ i ∈ s, A i := by
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq]
      congr 1
      ext x
      simp
    have hdisj : Disjoint (A a) (⨆ i ∈ s, A i) := hind.disjoint_biSup ha
    rw [hsup]
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (A a) (⨆ i ∈ s, A i)
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hmod
    rw [hmod, ih]

/-- **Equation (2)**: dimension decomposition
$\dim V^\chi(G) = \sum_{i \in \iota} \sum_{q \in G \backslash \alpha}
\dim V_{i, q.\mathrm{out}}^\chi$. -/
theorem finrank_cartesianSymmetryClass_eq_sum_cyclicSubspace [DecidableEq α]
    (G : Subgroup (Equiv.Perm α)) [Fintype G] {χ : G → ℂ} (hχ : IsIrreducibleCharacter G χ)
    (f : OrthonormalBasis ι ℂ V) [FiniteDimensional ℂ V]
    [Fintype (MulAction.orbitRel.Quotient G α)] :
    Module.finrank ℂ (cartesianSymmetryClass (V := V) G χ) =
      ∑ p : ι × MulAction.orbitRel.Quotient G α,
        Module.finrank ℂ (cyclicSubspace G χ f p.1 p.2.out) := by
  classical
  have horth :
      OrthogonalFamily ℂ
        (fun p : ι × MulAction.orbitRel.Quotient G α ↦ cyclicSubspace G χ f p.1 p.2.out)
        (fun p ↦ (cyclicSubspace G χ f p.1 p.2.out).subtypeₗᵢ) := by
    rw [orthogonalFamily_iff_pairwise]
    intro p₁ p₂ hne
    by_cases hi : p₁.1 = p₂.1
    · have hq : p₁.2 ≠ p₂.2 := fun hq ↦ hne (Prod.ext hi hq)
      refine orthogonal_cyclicSubspace_of_not_same_orbit G hχ f p₁.1 p₂.1 fun τ hτ ↦ hq ?_
      have hrel : MulAction.orbitRel G α p₂.2.out p₁.2.out := ⟨τ, hτ⟩
      rw [← Quotient.out_eq p₁.2, ← Quotient.out_eq p₂.2]
      exact (Quotient.eq''.mpr hrel).symm
    · exact orthogonal_cyclicSubspace_of_ne_left G hχ f hi p₁.2.out p₂.2.out
  have hbiSup :
      (⨆ p ∈ (Finset.univ : Finset (ι × MulAction.orbitRel.Quotient G α)),
        cyclicSubspace G χ f p.1 p.2.out) = cartesianSymmetryClass (V := V) G χ := by
    simp only [Finset.mem_univ, iSup_true]
    exact iSup_cyclicSubspace_eq_cartesianSymmetryClass G χ f
  rw [← hbiSup]
  exact finrank_biSup_eq_sum_of_iSupIndep _ horth.independent Finset.univ

end CyclicSubspaces

/-! ### O-Bases and Linear Characters -/

section OBasesAndLinear

variable {ι α : Type*} [Fintype ι] [Fintype α]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A Cartesian symmetry class $V^\chi(G)$ has an **$O$-basis** (`HasOBasis G χ f`) if it
possesses a basis consisting of pairwise orthogonal standard $\chi$-symmetrized vectors
$f_{i_t, j_t}^\chi$. -/
def HasOBasis [DecidableEq α] (G : Subgroup (Equiv.Perm α)) [Fintype G] (χ : G → ℂ)
    (f : OrthonormalBasis ι ℂ V) : Prop :=
  ∃ (S : Finset (ι × α)),
    LinearIndependent ℂ (fun p : S ↦ symmBasisVec G χ f p.1.1 p.1.2) ∧
    Submodule.span ℂ (Set.range fun p : S ↦ symmBasisVec G χ f p.1.1 p.1.2) =
      cartesianSymmetryClass (V := V) G χ ∧
    Pairwise (fun p₁ p₂ : S ↦
      ⟪symmBasisVec G χ f p₁.1.1 p₁.1.2, symmBasisVec G χ f p₂.1.1 p₂.1.2⟫_ℂ = 0)

/-- Sufficient criterion: any finite spanning set of nonzero pairwise orthogonal standard
$\chi$-symmetrized vectors forms an $O$-basis. -/
theorem HasOBasis.of_pairwise_orthogonal_ne_zero [DecidableEq α] (G : Subgroup (Equiv.Perm α))
    [Fintype G] (χ : G → ℂ) (f : OrthonormalBasis ι ℂ V) (S : Finset (ι × α))
    (hne : ∀ p : S, symmBasisVec G χ f p.1.1 p.1.2 ≠ 0)
    (horth : Pairwise (fun p₁ p₂ : S ↦
      ⟪symmBasisVec G χ f p₁.1.1 p₁.1.2, symmBasisVec G χ f p₂.1.1 p₂.1.2⟫_ℂ = 0))
    (hspan : Submodule.span ℂ (Set.range fun p : S ↦ symmBasisVec G χ f p.1.1 p.1.2) =
      cartesianSymmetryClass (V := V) G χ) :
    HasOBasis G χ f :=
  ⟨S, linearIndependent_of_ne_zero_of_inner_eq_zero hne horth, hspan, horth⟩

/-- The ambient Cartesian space $\times^\alpha V$ has an **$O$-basis** (`AmbientHasOBasis G f`) if
for every irreducible character $\chi$ of $G$, the Cartesian symmetry class $V^\chi(G)$ has an
$O$-basis. -/
def AmbientHasOBasis [DecidableEq α] (G : Subgroup (Equiv.Perm α)) [Fintype G]
    (f : OrthonormalBasis ι ℂ V) : Prop :=
  ∀ χ : G → ℂ, IsIrreducibleCharacter G χ → HasOBasis G χ f

/-- For a linear character ($\chi(1) = 1$), $f_{i, \sigma(j)}^\chi = \chi(\sigma^{-1}) f_{ij}^\chi$.
-/
theorem symmBasisVec_smul_of_degree_one [DecidableEq α] (G : Subgroup (Equiv.Perm α)) [Fintype G]
    {χ : G → ℂ} (hχ : IsIrreducibleCharacter G χ) (hdeg : χ 1 = 1)
    (f : OrthonormalBasis ι ℂ V) (i : ι) (j : α) (σ : G) :
    symmBasisVec G χ f i (σ.1 j) = χ σ⁻¹ • symmBasisVec G χ f i j := by
  have hmul : ∀ a b : G, χ (a * b) = χ a * χ b := by
    obtain ⟨W, _, _, _, ρ, hirr, rfl⟩ := hχ
    have hfr : Module.finrank ℂ W = 1 := by
      have h1 : (Module.finrank ℂ W : ℂ) = (1 : ℕ) := by
        simpa [Representation.char_one] using hdeg
      exact Nat.cast_injective h1
    intro a b
    let bW := Module.finBasisOfFinrankEq ℂ W hfr
    have hlin : ∀ g : G, ρ g = (ρ.character g) • LinearMap.id := by
      intro g
      ext w
      have hw : (bW.repr w) 0 • bW 0 = w := by
        simpa using bW.sum_repr w
      have hgw : (bW.repr (ρ g (bW 0))) 0 • bW 0 = ρ g (bW 0) := by
        simpa using bW.sum_repr (ρ g (bW 0))
      have htr : ρ.character g = (bW.repr (ρ g (bW 0))) 0 := by
        rw [Representation.character, LinearMap.trace_eq_matrix_trace (b := bW), Matrix.trace]
        simp [LinearMap.toMatrix_apply]
      conv_lhs => rw [← hw]
      conv_rhs => rw [← hw]
      simp only [map_smul, LinearMap.smul_apply, LinearMap.id_apply, htr]
      conv_lhs => rw [← hgw]
    have h1 := congrArg (fun T : Module.End ℂ W ↦ (bW.repr (T (bW 0))) 0) (map_mul ρ a b)
    rw [hlin (a * b), hlin a, hlin b] at h1
    simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, mul_apply_eq_comp] at h1
    have h0 : (bW.repr (bW 0)) 0 = 1 := by
      simp [Module.Basis.repr_self]
    change ρ.character (a * b) * (bW.repr (bW 0)) 0 =
      ρ.character b * (ρ.character a * (bW.repr (bW 0)) 0) at h1
    rw [h0] at h1
    linear_combination h1
  rw [← cartesianPermOp_symmBasisVec G hχ]
  simp only [symmBasisVec_def, cartesianSymmetrizer_apply, map_smul, map_sum, hdeg, one_div]
  rw [smul_comm]
  refine congrArg ((Fintype.card G : ℂ)⁻¹ • ·) ?_
  simp_rw [← cartesianPermOp_mul]
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft σ)
    (fun τ : G ↦ χ τ • cartesianPermOp (σ.1 * τ.1) (stdBasisVec f i j))
    (fun π : G ↦ χ σ⁻¹ • (χ π • cartesianPermOp π.1 (stdBasisVec f i j)))
    fun τ ↦ ?_
  simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, hmul σ τ, smul_smul]
  congr 1
  calc
    χ τ = 1 * χ τ := (one_mul _).symm
    _ = χ (σ⁻¹ * σ) * χ τ := by rw [inv_mul_cancel, hdeg]
    _ = χ σ⁻¹ * (χ σ * χ τ) := by rw [hmul σ⁻¹ σ, mul_assoc]

/-- Every linear character ($\chi(1) = 1$) admits an $O$-basis for $V^\chi(G)$ and satisfies
$\dim V^\chi(G) = (\dim V) \cdot |\{ q \in G \backslash \alpha \mid
[\chi, 1_{G_{q.\mathrm{out}}}] \ne 0 \}|$. -/
theorem hasOBasis_and_finrank_of_degree_one [DecidableEq α] (G : Subgroup (Equiv.Perm α))
    [Fintype G] {χ : G → ℂ} (hχ : IsIrreducibleCharacter G χ) (hdeg : χ 1 = 1)
    (f : OrthonormalBasis ι ℂ V) [Fintype (MulAction.orbitRel.Quotient G α)] :
    HasOBasis G χ f ∧
      Module.finrank ℂ (cartesianSymmetryClass (V := V) G χ) =
        Module.finrank ℂ V *
          Fintype.card {q : MulAction.orbitRel.Quotient G α //
            charInner (MulAction.stabilizer G q.out)
              (fun g : MulAction.stabilizer G q.out ↦ χ g.1) 1 ≠ 0} := by
  classical
  let Q := {q : MulAction.orbitRel.Quotient G α //
    charInner (MulAction.stabilizer G q.out)
      (fun g : MulAction.stabilizer G q.out ↦ χ g.1) 1 ≠ 0}
  let S : Finset (ι × α) :=
    (Finset.univ : Finset ι) ×ˢ ((Finset.univ : Finset Q).image fun q ↦ q.1.out)
  have hout_inj : Function.Injective (fun q : Q ↦ q.1.out) := by
    intro q₁ q₂ h
    exact Subtype.ext (Quotient.out_injective h)
  have hne : ∀ p : S, symmBasisVec G χ f p.1.1 p.1.2 ≠ 0 := by
    intro p hzero
    rcases Finset.mem_product.mp p.2 with ⟨_, hq_mem⟩
    rcases Finset.mem_image.mp hq_mem with ⟨q, _, hq_eq⟩
    have hnorm := norm_sq_symmBasisVec G hχ f p.1.1 p.1.2
    rw [hzero, norm_zero, hdeg, one_mul, ← hq_eq] at hnorm
    have hidx : ((MulAction.stabilizer G q.1.out).index : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
    have hzero' :
        charInner (MulAction.stabilizer G q.1.out)
          (fun g : MulAction.stabilizer G q.1.out ↦ χ g.1) 1 /
            ((MulAction.stabilizer G q.1.out).index : ℂ) = 0 := by
      simpa using hnorm.symm
    exact q.2 ((div_eq_zero_iff.mp hzero').resolve_right hidx)
  have horth : Pairwise (fun p₁ p₂ : S ↦
      ⟪symmBasisVec G χ f p₁.1.1 p₁.1.2,
        symmBasisVec G χ f p₂.1.1 p₂.1.2⟫_ℂ = 0) := by
    intro p₁ p₂ hne_p
    by_cases hi : p₁.1.1 = p₂.1.1
    · have hj : p₁.1.2 ≠ p₂.1.2 := fun hj ↦ hne_p (Subtype.ext (Prod.ext hi hj))
      rcases Finset.mem_image.mp (Finset.mem_product.mp p₁.2).2 with ⟨q₁, _, hq₁⟩
      rcases Finset.mem_image.mp (Finset.mem_product.mp p₂.2).2 with ⟨q₂, _, hq₂⟩
      have hqne : q₁.1 ≠ q₂.1 := fun hq ↦ hj (by rw [← hq₁, ← hq₂, hq])
      refine inner_symmBasisVec_of_not_same_orbit G hχ f p₁.1.1 p₂.1.1 fun τ hτ ↦ hqne ?_
      rw [← hq₁, ← hq₂] at hτ
      have hrel : MulAction.orbitRel G α q₁.1.out q₂.1.out :=
        ⟨τ⁻¹, by
          change τ⁻¹.1 q₂.1.out = q₁.1.out
          rw [← hτ, Subgroup.coe_inv]
          exact Equiv.symm_apply_apply τ.1 q₁.1.out⟩
      have hquot : Quotient.mk'' q₁.1.out = Quotient.mk'' q₂.1.out := Quotient.eq''.mpr hrel
      simpa [Quotient.mk''] using hquot
    · exact inner_symmBasisVec_of_ne_left G hχ f hi _ _
  have hspan :
      Submodule.span ℂ (Set.range fun p : S ↦ symmBasisVec G χ f p.1.1 p.1.2) =
        cartesianSymmetryClass (V := V) G χ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact symmBasisVec_mem G χ f _ _
    · rw [← span_symmBasisVec_eq_cartesianSymmetryClass G χ f, Submodule.span_le]
      rintro _ ⟨⟨i, j⟩, rfl⟩
      let q : MulAction.orbitRel.Quotient G α := Quotient.mk'' j
      obtain ⟨σ, hσ⟩ : MulAction.orbitRel G α q.out j := Quotient.mk_out j
      change σ.1 j = q.out at hσ
      have hj : j = σ⁻¹.1 q.out := by
        rw [← hσ, Subgroup.coe_inv]
        exact (Equiv.symm_apply_apply σ.1 j).symm
      change symmBasisVec G χ f i j ∈ _
      rw [hj, symmBasisVec_smul_of_degree_one G hχ hdeg]
      refine Submodule.smul_mem _ _ ?_
      by_cases hci : charInner (MulAction.stabilizer G q.out)
          (fun g : MulAction.stabilizer G q.out ↦ χ g.1) 1 = 0
      · have hnorm := norm_sq_symmBasisVec G hχ f i q.out
        rw [hci, mul_zero, zero_div] at hnorm
        have hnorm0 : ‖symmBasisVec G χ f i q.out‖ = 0 := by
          have hreal : ‖symmBasisVec G χ f i q.out‖ ^ 2 = 0 := by exact_mod_cast hnorm
          exact sq_eq_zero_iff.mp hreal
        rw [norm_eq_zero.mp hnorm0]
        exact Submodule.zero_mem _
      · have hmemS : (i, q.out) ∈ S :=
          Finset.mem_product.mpr ⟨Finset.mem_univ i,
            Finset.mem_image.mpr ⟨⟨q, hci⟩, Finset.mem_univ _, rfl⟩⟩
        exact Submodule.subset_span ⟨⟨(i, q.out), hmemS⟩, rfl⟩
  have hobasis : HasOBasis G χ f :=
    HasOBasis.of_pairwise_orthogonal_ne_zero G χ f S hne horth hspan
  have hfin : Module.finrank ℂ (cartesianSymmetryClass (V := V) G χ) = S.card := by
    have hb0 := Module.Basis.span (linearIndependent_of_ne_zero_of_inner_eq_zero hne horth)
    have hfin0 := Module.finrank_eq_card_basis hb0
    rw [hspan, Fintype.card_coe] at hfin0
    exact hfin0
  refine ⟨hobasis, ?_⟩
  rw [hfin]
  dsimp [S]
  rw [Finset.card_product, Finset.card_univ, Finset.card_image_of_injective _ hout_inj,
    Finset.card_univ, Module.finrank_eq_card_basis f.toBasis]

/-- Dimension of the Cartesian symmetry class for the principal character of $S_m$ ($m \ge 1$):
$\dim V^1(S_m) = \dim V$. -/
theorem finrank_cartesianSymmetryClass_trivial_top [Nonempty α]
    (G : Subgroup (Equiv.Perm α)) [Fintype G] (hG : G = ⊤) (f : OrthonormalBasis ι ℂ V) :
    Module.finrank ℂ (cartesianSymmetryClass (V := V) G 1) = Module.finrank ℂ V := by
  classical
  have h1 : IsIrreducibleCharacter G (1 : G → ℂ) := IsIrreducibleCharacter.of_monoidHom 1
  have hres := (hasOBasis_and_finrank_of_degree_one G h1 rfl f).2
  rw [hres]
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have htrans : MulAction.IsPretransitive G α := by
    refine ⟨fun x y ↦ ⟨⟨Equiv.swap x y, ?_⟩, Equiv.swap_apply_left x y⟩⟩
    rw [hG]
    exact Subgroup.mem_top _
  have huniq : Unique (MulAction.orbitRel.Quotient G α) :=
    ⟨⟨Quotient.mk'' a₀⟩, fun q ↦ by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      obtain ⟨g, rfl⟩ := htrans.exists_smul_eq a₀ x
      exact Quotient.eq''.mpr ⟨g, rfl⟩⟩
  have hne : ∀ q : MulAction.orbitRel.Quotient G α,
      charInner (MulAction.stabilizer G q.out)
        (fun g : MulAction.stabilizer G q.out ↦ (1 : G → ℂ) g.1) 1 ≠ 0 := by
    intro q
    have hne_stab : Nonempty {x : G // x • q.out = q.out} := ⟨⟨1, one_smul _ _⟩⟩
    have hcard_ne : (Fintype.card (MulAction.stabilizer G q.out) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero _ _ hne_stab)
    rw [charInner_one]
    simp
  have hequiv :
      {q : MulAction.orbitRel.Quotient G α //
        charInner (MulAction.stabilizer G q.out)
          (fun g : MulAction.stabilizer G q.out ↦ (1 : G → ℂ) g.1) 1 ≠ 0} ≃
      MulAction.orbitRel.Quotient G α :=
    Equiv.subtypeUnivEquiv hne
  rw [Fintype.card_congr hequiv, Fintype.card_unique, mul_one]

/-- Dimension of the Cartesian symmetry class for the alternating character $\varepsilon$ of $S_m$
($m \ge 2$): $\dim V^\varepsilon(S_m) = \dim V$ if $m = 2$, and $0$ if $m \ge 3$. -/
theorem finrank_cartesianSymmetryClass_sign_top [DecidableEq α]
    (G : Subgroup (Equiv.Perm α)) [Fintype G] (hG : G = ⊤) (hm : 2 ≤ Fintype.card α)
    (f : OrthonormalBasis ι ℂ V) :
    let ε : G →* ℂ :=
      { toFun := fun g ↦ ((Equiv.Perm.sign g.1 : ℤ) : ℂ)
        map_one' := by simp
        map_mul' := fun g h ↦ by simp [map_mul] }
    Module.finrank ℂ (cartesianSymmetryClass (V := V) G ε) =
      if Fintype.card α = 2 then Module.finrank ℂ V else 0 := by
  classical
  intro ε
  have hε : IsIrreducibleCharacter G ε := IsIrreducibleCharacter.of_monoidHom ε
  have hdeg : (ε : G → ℂ) 1 = 1 := by simp [ε]
  have hres := (hasOBasis_and_finrank_of_degree_one G hε hdeg f).2
  rw [hres]
  have hne_a : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a₀⟩ := hne_a
  have htrans : MulAction.IsPretransitive G α := by
    refine ⟨fun x y ↦ ⟨⟨Equiv.swap x y, ?_⟩, Equiv.swap_apply_left x y⟩⟩
    rw [hG]
    exact Subgroup.mem_top _
  have huniq : Unique (MulAction.orbitRel.Quotient G α) :=
    ⟨⟨Quotient.mk'' a₀⟩, fun q ↦ by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      obtain ⟨g, rfl⟩ := htrans.exists_smul_eq a₀ x
      exact Quotient.eq''.mpr ⟨g, rfl⟩⟩
  by_cases hm2 : Fintype.card α = 2
  · rw [ite_eq_left hm2]
    have hstab_sub : ∀ q : MulAction.orbitRel.Quotient G α,
        Subsingleton (MulAction.stabilizer G q.out) := by
      intro q
      refine ⟨fun g₁ g₂ ↦ Subtype.ext (Subtype.ext (Equiv.ext fun x ↦ ?_))⟩
      by_cases hx : x = q.out
      · subst hx
        exact g₁.2.trans g₂.2.symm
      · have h1 : g₁.1.1 x ≠ q.out := fun h ↦ hx (g₁.1.1.injective (h.trans g₁.2.symm))
        have h2 : g₂.1.1 x ≠ q.out := fun h ↦ hx (g₂.1.1.injective (h.trans g₂.2.symm))
        have hcard2 : (Finset.univ.erase q.out).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hm2]
        have hsub : Subsingleton {y : α // y ∈ Finset.univ.erase q.out} :=
          Fintype.card_le_one_iff_subsingleton.mp (by simpa using hcard2.le)
        have hm1 : g₁.1.1 x ∈ Finset.univ.erase q.out :=
          Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩
        have hm2' : g₂.1.1 x ∈ Finset.univ.erase q.out :=
          Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩
        exact congrArg Subtype.val (hsub.elim ⟨g₁.1.1 x, hm1⟩ ⟨g₂.1.1 x, hm2'⟩)
    have hne : ∀ q : MulAction.orbitRel.Quotient G α,
        charInner (MulAction.stabilizer G q.out)
          (fun g : MulAction.stabilizer G q.out ↦ ε g.1) 1 ≠ 0 := by
      intro q
      have := hstab_sub q
      have hne_stab : Nonempty {x : G // x • q.out = q.out} := ⟨⟨1, one_smul _ _⟩⟩
      have hcard_ne : (Fintype.card (MulAction.stabilizer G q.out) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero _ _ hne_stab)
      rw [charInner_one, Fintype.sum_subsingleton _ (1 : MulAction.stabilizer G q.out)]
      simp [ε]
    have hequiv :
        {q : MulAction.orbitRel.Quotient G α //
          charInner (MulAction.stabilizer G q.out)
            (fun g : MulAction.stabilizer G q.out ↦ ε g.1) 1 ≠ 0} ≃
        MulAction.orbitRel.Quotient G α :=
      Equiv.subtypeUnivEquiv hne
    rw [Fintype.card_congr hequiv, Fintype.card_unique, mul_one]
  · rw [ite_eq_right hm2]
    have hzero : ∀ q : MulAction.orbitRel.Quotient G α,
        charInner (MulAction.stabilizer G q.out)
          (fun g : MulAction.stabilizer G q.out ↦ ε g.1) 1 = 0 := by
      intro q
      have hlt : 1 < (Finset.univ.erase q.out).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        omega
      obtain ⟨y₁, hy₁, y₂, hy₂, hyne⟩ := Finset.one_lt_card.mp hlt
      have hy₁_ne : y₁ ≠ q.out := (Finset.mem_erase.mp hy₁).1
      have hy₂_ne : y₂ ≠ q.out := (Finset.mem_erase.mp hy₂).1
      have hsw_mem : Equiv.swap y₁ y₂ ∈ G := by
        rw [hG]
        exact Subgroup.mem_top _
      let sw : MulAction.stabilizer G q.out :=
        ⟨⟨Equiv.swap y₁ y₂, hsw_mem⟩, by
          change Equiv.swap y₁ y₂ q.out = q.out
          exact Equiv.swap_apply_of_ne_of_ne hy₁_ne.symm hy₂_ne.symm⟩
      have hsign_sw : ε sw.1 = -1 := by
        simp [ε, sw, Equiv.Perm.sign_swap hyne]
      rw [charInner_one]
      have hsum :
          (∑ g : MulAction.stabilizer G q.out, ε g.1) = 0 := by
        have hbij :
            (∑ g : MulAction.stabilizer G q.out, ε g.1) =
              ∑ g : MulAction.stabilizer G q.out, ε (sw * g).1 :=
          (Fintype.sum_equiv (Equiv.mulLeft sw)
            (fun g : MulAction.stabilizer G q.out ↦ ε (sw * g).1)
            (fun g : MulAction.stabilizer G q.out ↦ ε g.1)
            (fun _ ↦ rfl)).symm
        have hneg :
            (∑ g : MulAction.stabilizer G q.out, ε (sw * g).1) =
              -(∑ g : MulAction.stabilizer G q.out, ε g.1) := by
          simp_rw [Subgroup.coe_mul, map_mul, hsign_sw, neg_one_mul, Finset.sum_neg_distrib]
        rw [hneg] at hbij
        linear_combination (1 / 2 : ℂ) * hbij
      rw [hsum, mul_zero]
    have hempty_sub :
        IsEmpty {q : MulAction.orbitRel.Quotient G α //
          charInner (MulAction.stabilizer G q.out)
            (fun g : MulAction.stabilizer G q.out ↦ ε g.1) 1 ≠ 0} :=
      ⟨fun x ↦ x.2 (hzero x.1)⟩
    simp

end OBasesAndLinear

end

end Papers.arxiv_2304_13990

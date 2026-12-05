module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Chuzhinov, Andrey Vesnin,
   "Representations of flat virtual braids by automorphisms of free group", arXiv:2306.11239,
   https://arxiv.org/abs/2306.11239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11239.Defs
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Symmetric Subgroups, Projections, Semidirect Decompositions, and Pure/Kernel Generators

This module formalizes strand inclusions, the symmetric subgroups $S_n$ and $S'_n$, the canonical
projections $\pi_n : FVB_n \to S_n$ and $\nu_n : FVB_n \to S'_n$, the semidirect product
decompositions $FVB_n \cong FVK_n \rtimes S'_n$, $FVK_n \cong X_n \rtimes S_n$, and
$FVB_n \cong (X_n \rtimes S_n) \rtimes S'_n$, the pure flat virtual braid generators
$\lambda_{i,j} \in FVP_n$, and the kernel subgroup
$G_n = \langle t_{i,j}, d_{i,j,k}, e_{i,j,k} \rangle \le X_n$ on `Braid.FlatVirtualBraidGroup`,
in Lean with standard axioms.

## Source correspondence

- `main.tex` (`arXiv:2306.11239`), Section 3.
-/

public section

open Braid
open PaperLib.Braid
open PaperLib.Braid.FlatVirtualBraidGroup
open TauCeti.BraidGroup

namespace Papers.arxiv_2306_11239

/-! ### 1. Strand Inclusions -/

section StrandInclusions

/-- Strand-inclusion homomorphism `FlatVirtualBraidGroup m →* FlatVirtualBraidGroup n` for
`m ≤ n`, mapping `sigma i ↦ sigma ⟨i.1, _⟩` and `rho i ↦ rho ⟨i.1, _⟩`. -/
def strandInclHom {m n : ℕ} (h : m ≤ n) : FlatVirtualBraidGroup m →* FlatVirtualBraidGroup n :=
  FlatVirtualBraidGroup.lift (fun i ↦ FlatVirtualBraidGroup.sigma ⟨i.1, by omega⟩)
    (fun i ↦ rho ⟨i.1, by omega⟩) (fun i ↦ FlatVirtualBraidGroup.sigma_mul_self _)
    (fun hij ↦ FlatVirtualBraidGroup.sigma_mul_sigma_comm (Or.inl hij))
    (fun hij ↦ FlatVirtualBraidGroup.sigma_braid (Or.inl hij)) (fun i ↦ rho_mul_self _)
    (fun hij ↦ rho_mul_rho_comm (Or.inl hij)) (fun hij ↦ rho_braid (Or.inl hij))
    (fun hij ↦ sigma_mul_rho_comm hij) (fun hij ↦ mixed_rel hij)

/-- Definitional formula for `strandInclHom`. -/
lemma strandInclHom_def {m n : ℕ} (h : m ≤ n) :
    strandInclHom h = FlatVirtualBraidGroup.lift (n := m) (G := FlatVirtualBraidGroup n)
      (fun i ↦ FlatVirtualBraidGroup.sigma ⟨i.1, by omega⟩) (fun i ↦ rho ⟨i.1, by omega⟩)
      (fun i ↦ FlatVirtualBraidGroup.sigma_mul_self _)
      (fun hij ↦ FlatVirtualBraidGroup.sigma_mul_sigma_comm (Or.inl hij))
      (fun hij ↦ FlatVirtualBraidGroup.sigma_braid (Or.inl hij)) (fun i ↦ rho_mul_self _)
      (fun hij ↦ rho_mul_rho_comm (Or.inl hij)) (fun hij ↦ rho_braid (Or.inl hij))
      (fun hij ↦ sigma_mul_rho_comm hij) (fun hij ↦ mixed_rel hij) := (rfl)

@[simp, grind =] theorem strandInclHom_sigma {m n : ℕ} (h : m ≤ n) (i : Fin (m - 1)) :
    strandInclHom h (FlatVirtualBraidGroup.sigma i) =
      FlatVirtualBraidGroup.sigma ⟨i.1, by omega⟩ := by
  rw [strandInclHom_def, FlatVirtualBraidGroup.lift_sigma]

@[simp, grind =] theorem strandInclHom_rho {m n : ℕ} (h : m ≤ n) (i : Fin (m - 1)) :
    strandInclHom h (rho i) = rho ⟨i.1, by omega⟩ := by rw [strandInclHom_def, lift_rho]

/-- Single-strand inclusion `FlatVirtualBraidGroup n →* FlatVirtualBraidGroup (n + 1)` adding
one uncrossed top strand. -/
def castSuccHom (n : ℕ) : FlatVirtualBraidGroup n →* FlatVirtualBraidGroup (n + 1) :=
  strandInclHom (Nat.le_succ n)

/-- Definitional formula for `castSuccHom n`. -/
lemma castSuccHom_def (n : ℕ) : castSuccHom n = strandInclHom (Nat.le_succ n) := (rfl)

@[simp, grind =] theorem castSuccHom_sigma {n : ℕ} (i : Fin (n - 1)) :
    castSuccHom n (FlatVirtualBraidGroup.sigma i) =
      FlatVirtualBraidGroup.sigma ⟨i.1, by omega⟩ := by
  rw [castSuccHom_def, strandInclHom_sigma]

@[simp, grind =] theorem castSuccHom_rho {n : ℕ} (i : Fin (n - 1)) :
    castSuccHom n (rho i) = rho ⟨i.1, by omega⟩ := by rw [castSuccHom_def, strandInclHom_rho]

end StrandInclusions

/-! ### 2. Permutation Subgroups, Projections `π_n`, `ν_n`, and `FVP_n`, `FVK_n`, `X_n` -/

section PermSubgroups

/-- Canonical flat-crossing section `Equiv.Perm (Fin n) →* FlatVirtualBraidGroup n` sending
`transposition i ↦ sigma i`, factored through `FlatBraidGroup n`. -/
noncomputable def ofPermSigma (n : ℕ) : Equiv.Perm (Fin n) →* FlatVirtualBraidGroup n :=
  (ofFlatBraid n).comp (FlatBraidGroup.permEquiv n).symm.toMonoidHom

@[simp, grind =] theorem ofPermSigma_transposition {n : ℕ} (i : Fin (n - 1)) :
    ofPermSigma n (transposition i) = FlatVirtualBraidGroup.sigma i := by
  rw [ofPermSigma, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    FlatBraidGroup.permEquiv_symm_apply, FlatBraidGroup.ofPerm_transposition, ofFlatBraid_sigma]

/-- Canonical virtual-crossing section `Equiv.Perm (Fin n) →* FlatVirtualBraidGroup n` sending
`transposition i ↦ rho i`. -/
noncomputable def ofPermRho (n : ℕ) : Equiv.Perm (Fin n) →* FlatVirtualBraidGroup n :=
  FlatVirtualBraidGroup.ofPerm n

@[simp, grind =] theorem ofPermRho_transposition {n : ℕ} (i : Fin (n - 1)) :
    ofPermRho n (transposition i) = rho i := by rw [ofPermRho, ofPerm_transposition]

@[simp] theorem permHom_comp_ofPermSigma (n : ℕ) :
    (FlatVirtualBraidGroup.permHom n).comp (ofPermSigma n) =
      MonoidHom.id (Equiv.Perm (Fin n)) := by
  rw [ofPermSigma, ← MonoidHom.comp_assoc, permHom_comp_ofFlatBraid]; ext π; simp

@[simp, grind =] theorem permHom_ofPermSigma {n : ℕ} (π : Equiv.Perm (Fin n)) :
    FlatVirtualBraidGroup.permHom n (ofPermSigma n π) = π :=
  DFunLike.congr_fun (permHom_comp_ofPermSigma n) π

@[simp] theorem permHom_comp_ofPermRho (n : ℕ) :
    (FlatVirtualBraidGroup.permHom n).comp (ofPermRho n) = MonoidHom.id (Equiv.Perm (Fin n)) := by
  rw [ofPermRho, permHom_comp_ofPerm]

@[simp, grind =] theorem permHom_ofPermRho {n : ℕ} (π : Equiv.Perm (Fin n)) :
    FlatVirtualBraidGroup.permHom n (ofPermRho n π) = π :=
  DFunLike.congr_fun (permHom_comp_ofPermRho n) π

@[simp] theorem virtPermHom_comp_ofPermRho (n : ℕ) :
    (virtPermHom n).comp (ofPermRho n) = MonoidHom.id (Equiv.Perm (Fin n)) := by
  rw [ofPermRho, virtPermHom_comp_ofPerm]

@[simp, grind =] theorem virtPermHom_ofPermRho {n : ℕ} (π : Equiv.Perm (Fin n)) :
    virtPermHom n (ofPermRho n π) = π :=
  DFunLike.congr_fun (virtPermHom_comp_ofPermRho n) π

@[simp] theorem virtPermHom_comp_ofPermSigma (n : ℕ) :
    (virtPermHom n).comp (ofPermSigma n) = 1 := by
  rw [ofPermSigma, ← MonoidHom.comp_assoc, virtPermHom_comp_ofFlatBraid, MonoidHom.one_comp]

@[simp, grind =] theorem virtPermHom_ofPermSigma {n : ℕ} (π : Equiv.Perm (Fin n)) :
    virtPermHom n (ofPermSigma n π) = 1 :=
  DFunLike.congr_fun (virtPermHom_comp_ofPermSigma n) π

/-- The flat-crossing section `ofPermSigma n` is injective. -/
theorem ofPermSigma_injective (n : ℕ) : Function.Injective (ofPermSigma n) :=
  Function.LeftInverse.injective (permHom_ofPermSigma (n := n))

/-- The virtual-crossing section `ofPermRho n` is injective. -/
theorem ofPermRho_injective (n : ℕ) : Function.Injective (ofPermRho n) :=
  Function.LeftInverse.injective (virtPermHom_ofPermRho (n := n))

private lemma closure_range_eq_range_of_coxeter {n : ℕ}
    (f : Equiv.Perm (Fin n) →* FlatVirtualBraidGroup n)
    (g : Fin (n - 1) → FlatVirtualBraidGroup n)
    (hfg : ∀ i : Fin (n - 1), f (transposition i) = g i) :
    Subgroup.closure (Set.range g) = f.range := by
  refine le_antisymm ((Subgroup.closure_le f.range).2 ?_) ?_
  · rintro _ ⟨i, rfl⟩; exact ⟨transposition i, hfg i⟩
  · rintro _ ⟨π, rfl⟩
    obtain ⟨ω, rfl⟩ := (TauCeti.permCoxeterSystem n).wordProd_surjective π
    rw [TauCeti.permCoxeterSystem_wordProd, map_list_prod, List.map_map]
    refine Subgroup.list_prod_mem _ fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    exact Subgroup.subset_closure ⟨i, (hfg i).symm⟩

/-- Every generator `sigma i` belongs to `sigmaSubgroup n`. -/
theorem sigma_mem_sigmaSubgroup {n : ℕ} (i : Fin (n - 1)) :
    FlatVirtualBraidGroup.sigma i ∈ sigmaSubgroup n := by
  rw [sigmaSubgroup_def]; exact Subgroup.subset_closure ⟨i, rfl⟩

/-- `sigmaSubgroup n` coincides with the range of `ofPermSigma n`. -/
theorem sigmaSubgroup_eq_range_ofPermSigma (n : ℕ) : sigmaSubgroup n = (ofPermSigma n).range := by
  rw [sigmaSubgroup_def]
  exact closure_range_eq_range_of_coxeter (ofPermSigma n) _ ofPermSigma_transposition

/-- Group isomorphism `sigmaSubgroup n ≃* Equiv.Perm (Fin n)` identifying $S_n$ with
$\mathfrak{S}_n$. -/
noncomputable def sigmaSubgroupEquivPerm (n : ℕ) : sigmaSubgroup n ≃* Equiv.Perm (Fin n) :=
  ((MonoidHom.ofInjective (ofPermSigma_injective n)).trans
    (MulEquiv.subgroupCongr (sigmaSubgroup_eq_range_ofPermSigma n).symm)).symm

@[simp, grind =] theorem coe_sigmaSubgroupEquivPerm_symm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ((sigmaSubgroupEquivPerm n).symm π : FlatVirtualBraidGroup n) = ofPermSigma n π := (rfl)
@[simp, grind =] theorem sigmaSubgroupEquivPerm_apply {n : ℕ} (x : sigmaSubgroup n) :
    sigmaSubgroupEquivPerm n x = FlatVirtualBraidGroup.permHom n (x : FlatVirtualBraidGroup n) := by
  obtain ⟨π, hπ⟩ := (sigmaSubgroupEquivPerm n).symm.surjective x
  rw [← hπ, MulEquiv.apply_symm_apply, coe_sigmaSubgroupEquivPerm_symm, permHom_ofPermSigma]
@[grind =] theorem sigmaSubgroupEquivPerm_sigma {n : ℕ} (i : Fin (n - 1)) :
    sigmaSubgroupEquivPerm n ⟨FlatVirtualBraidGroup.sigma i, sigma_mem_sigmaSubgroup i⟩ =
      transposition i := by rw [sigmaSubgroupEquivPerm_apply, FlatVirtualBraidGroup.permHom_sigma]

/-- Retraction homomorphism $\pi_n : FVB_n \to S_n$ sending $\sigma_i, \rho_i \mapsto \sigma_i$. -/
noncomputable def piHom (n : ℕ) : FlatVirtualBraidGroup n →* sigmaSubgroup n :=
  (sigmaSubgroupEquivPerm n).symm.toMonoidHom.comp (FlatVirtualBraidGroup.permHom n)

lemma piHom_def (n : ℕ) : piHom n =
    (sigmaSubgroupEquivPerm n).symm.toMonoidHom.comp (FlatVirtualBraidGroup.permHom n) := (rfl)

@[simp, grind =] theorem coe_piHom_apply {n : ℕ} (w : FlatVirtualBraidGroup n) :
    (piHom n w : FlatVirtualBraidGroup n) =
      ofPermSigma n (FlatVirtualBraidGroup.permHom n w) := (rfl)
@[simp, grind =] theorem piHom_sigma {n : ℕ} (i : Fin (n - 1)) :
    piHom n (FlatVirtualBraidGroup.sigma i) =
      ⟨FlatVirtualBraidGroup.sigma i, sigma_mem_sigmaSubgroup i⟩ := by ext; simp
@[simp, grind =] theorem piHom_rho {n : ℕ} (i : Fin (n - 1)) :
    piHom n (rho i) = ⟨FlatVirtualBraidGroup.sigma i, sigma_mem_sigmaSubgroup i⟩ := by ext; simp
@[simp] theorem piHom_coe {n : ℕ} (x : sigmaSubgroup n) :
    piHom n (x : FlatVirtualBraidGroup n) = x := by
  apply (sigmaSubgroupEquivPerm n).injective; simp [piHom_def]

/-- `FVP n` coincides with the kernel of `permHom n`. -/
theorem FVP_eq_ker_permHom (n : ℕ) : FVP n = (FlatVirtualBraidGroup.permHom n).ker :=
  pureSubgroup_def n

/-- `FVP n` coincides with the kernel of `piHom n`. -/
theorem FVP_eq_ker_piHom (n : ℕ) : FVP n = (piHom n).ker := by
  ext w; simp only [FVP_eq_ker_permHom, MonoidHom.mem_ker, piHom_def, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, map_eq_one_iff _ (sigmaSubgroupEquivPerm n).symm.injective]

/-- Membership in `FVP n` is triviality of `permHom n`. -/
@[grind =] theorem mem_FVP {n : ℕ} {w : FlatVirtualBraidGroup n} :
    w ∈ FVP n ↔ FlatVirtualBraidGroup.permHom n w = 1 := mem_pureSubgroup_iff

/-- Every generator `rho i` belongs to `rhoSubgroup n`. -/
theorem rho_mem_rhoSubgroup {n : ℕ} (i : Fin (n - 1)) : rho i ∈ rhoSubgroup n := by
  rw [rhoSubgroup_def]; exact Subgroup.subset_closure ⟨i, rfl⟩

/-- `rhoSubgroup n` coincides with the range of `ofPermRho n`. -/
theorem rhoSubgroup_eq_range_ofPermRho (n : ℕ) : rhoSubgroup n = (ofPermRho n).range := by
  rw [rhoSubgroup_def]
  exact closure_range_eq_range_of_coxeter (ofPermRho n) _ ofPermRho_transposition

/-- Group isomorphism `rhoSubgroup n ≃* Equiv.Perm (Fin n)` identifying $S'_n$ with
$\mathfrak{S}_n$. -/
noncomputable def rhoSubgroupEquivPerm (n : ℕ) : rhoSubgroup n ≃* Equiv.Perm (Fin n) :=
  ((MonoidHom.ofInjective (ofPermRho_injective n)).trans
    (MulEquiv.subgroupCongr (rhoSubgroup_eq_range_ofPermRho n).symm)).symm

@[simp, grind =] theorem coe_rhoSubgroupEquivPerm_symm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ((rhoSubgroupEquivPerm n).symm π : FlatVirtualBraidGroup n) = ofPermRho n π := (rfl)
@[simp, grind =] theorem rhoSubgroupEquivPerm_apply {n : ℕ} (x : rhoSubgroup n) :
    rhoSubgroupEquivPerm n x = virtPermHom n (x : FlatVirtualBraidGroup n) := by
  obtain ⟨π, hπ⟩ := (rhoSubgroupEquivPerm n).symm.surjective x
  rw [← hπ, MulEquiv.apply_symm_apply, coe_rhoSubgroupEquivPerm_symm, virtPermHom_ofPermRho]
@[grind =] theorem rhoSubgroupEquivPerm_rho {n : ℕ} (i : Fin (n - 1)) :
    rhoSubgroupEquivPerm n ⟨rho i, rho_mem_rhoSubgroup i⟩ = transposition i := by
  rw [rhoSubgroupEquivPerm_apply, virtPermHom_rho]

/-- Retraction homomorphism $\nu_n : FVB_n \to S'_n$ sending $\sigma_i \mapsto 1$ and
$\rho_i \mapsto \rho_i$. -/
noncomputable def nuHom (n : ℕ) : FlatVirtualBraidGroup n →* rhoSubgroup n :=
  (rhoSubgroupEquivPerm n).symm.toMonoidHom.comp (virtPermHom n)

lemma nuHom_def (n : ℕ) :
    nuHom n = (rhoSubgroupEquivPerm n).symm.toMonoidHom.comp (virtPermHom n) := (rfl)

@[simp, grind =] theorem coe_nuHom_apply {n : ℕ} (w : FlatVirtualBraidGroup n) :
    (nuHom n w : FlatVirtualBraidGroup n) = ofPermRho n (virtPermHom n w) := (rfl)
@[simp, grind =] theorem nuHom_sigma {n : ℕ} (i : Fin (n - 1)) :
    nuHom n (FlatVirtualBraidGroup.sigma i) = 1 := by ext; simp
@[simp, grind =] theorem nuHom_rho {n : ℕ} (i : Fin (n - 1)) :
    nuHom n (rho i) = ⟨rho i, rho_mem_rhoSubgroup i⟩ := by ext; simp
@[simp] theorem nuHom_coe {n : ℕ} (x : rhoSubgroup n) :
    nuHom n (x : FlatVirtualBraidGroup n) = x := by
  apply (rhoSubgroupEquivPerm n).injective; simp [nuHom_def]

/-- `FVK n` coincides with the kernel of `virtPermHom n`. -/
theorem FVK_eq_ker_virtPermHom (n : ℕ) : FVK n = (virtPermHom n).ker := FVK_def n

/-- `FVK n` coincides with the kernel of `nuHom n`. -/
theorem FVK_eq_ker_nuHom (n : ℕ) : FVK n = (nuHom n).ker := by
  ext w; simp only [FVK_def, MonoidHom.mem_ker, nuHom_def, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, map_eq_one_iff _ (rhoSubgroupEquivPerm n).symm.injective]

@[simp, grind =] theorem mem_FVK {n : ℕ} {w : FlatVirtualBraidGroup n} :
    w ∈ FVK n ↔ virtPermHom n w = 1 := by rw [FVK_def, MonoidHom.mem_ker]

/-- Every flat crossing generator `sigma i` belongs to `FVK n`. -/
theorem sigma_mem_FVK {n : ℕ} (i : Fin (n - 1)) : FlatVirtualBraidGroup.sigma i ∈ FVK n := by simp

/-- The flat symmetric subgroup `sigmaSubgroup n` is contained in `FVK n`. -/
theorem sigmaSubgroup_le_FVK (n : ℕ) : sigmaSubgroup n ≤ FVK n := by
  rw [sigmaSubgroup_def, Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact sigma_mem_FVK i

/-- Restriction $\xi_n : FVK_n \to S_n$ of $\pi_n$ to $FVK_n$. -/
noncomputable def xiHom (n : ℕ) : FVK n →* sigmaSubgroup n := (piHom n).comp (FVK n).subtype

lemma xiHom_def (n : ℕ) : xiHom n = (piHom n).comp (FVK n).subtype := (rfl)

@[simp, grind =] theorem xiHom_apply {n : ℕ} (x : FVK n) :
    xiHom n x = piHom n (x : FlatVirtualBraidGroup n) := (rfl)

@[simp, grind =] theorem mem_XSubgroup {n : ℕ} {w : FlatVirtualBraidGroup n} :
    w ∈ XSubgroup n ↔ FlatVirtualBraidGroup.permHom n w = 1 ∧ virtPermHom n w = 1 := by
  rw [XSubgroup_def, Subgroup.mem_inf, mem_FVP, mem_FVK]

/-- The kernel of $\xi_n : FVK_n \to S_n$ is `XSubgroup n` viewed as a subgroup of `FVK n`. -/
theorem ker_xiHom_eq_subgroupOf_XSubgroup (n : ℕ) :
    (xiHom n).ker = (XSubgroup n).subgroupOf (FVK n) := by
  ext ⟨w, hw⟩; simp [xiHom_def, Subgroup.mem_subgroupOf, XSubgroup_def, FVP_eq_ker_piHom]

/-- Mapping $\ker(\xi_n)$ into $FVB_n$ recovers $X_n = FVP_n \cap FVK_n$. -/
theorem map_subtype_ker_xiHom (n : ℕ) :
    Subgroup.map (FVK n).subtype (xiHom n).ker = XSubgroup n := by
  rw [ker_xiHom_eq_subgroupOf_XSubgroup]
  exact Subgroup.map_subgroupOf_eq_of_le (by rw [XSubgroup_def]; exact inf_le_right)

end PermSubgroups

/-! ### 3. Semidirect Product Decompositions -/

section Semidirect

private def semidirectProductEquivOfRetraction {G Q : Type*} [Group G] [Group Q]
    (N : Subgroup G) [N.Normal] (φ : G →* Q) (s : Q →* G)
    (hker : N = φ.ker) (hcomp : ∀ q : Q, φ (s q) = q) :
    N ⋊[(MulAut.conjNormal (H := N)).comp s] Q ≃* G :=
  let toG : N ⋊[(MulAut.conjNormal (H := N)).comp s] Q →* G :=
    SemidirectProduct.lift N.subtype s fun q ↦ by ext x; simp
  have hmem : ∀ g : G, g * (s (φ g))⁻¹ ∈ N := fun g ↦ by
    rw [hker, MonoidHom.mem_ker, map_mul, map_inv, hcomp, mul_inv_cancel]
  { toFun := toG, invFun := fun g ↦ ⟨⟨g * (s (φ g))⁻¹, hmem g⟩, φ g⟩
    left_inv := fun ⟨⟨x, hx⟩, q⟩ ↦ by
      have hx0 : φ x = 1 := MonoidHom.mem_ker.mp (hker ▸ hx)
      have hφ : φ (toG ⟨⟨x, hx⟩, q⟩) = q := by
        change φ (x * s q) = q; rw [map_mul, hx0, one_mul, hcomp]
      ext
      · change (x * s q) * (s (φ (toG ⟨⟨x, hx⟩, q⟩)))⁻¹ = x; rw [hφ, mul_inv_cancel_right]
      · exact hφ
    right_inv := fun g ↦ inv_mul_cancel_right g (s (φ g)), map_mul' := toG.map_mul }

/-- Conjugation action of `rhoSubgroup n` on the normal subgroup `FVK n`. -/
noncomputable def fvkConjAct (n : ℕ) : rhoSubgroup n →* MulAut (FVK n) :=
  (MulAut.conjNormal (H := FVK n)).comp (rhoSubgroup n).subtype

@[simp] theorem coe_fvkConjAct_apply {n : ℕ} (r : rhoSubgroup n) (k : FVK n) :
    (fvkConjAct n r k : FlatVirtualBraidGroup n) = (r : FlatVirtualBraidGroup n) *
      (k : FlatVirtualBraidGroup n) * (r : FlatVirtualBraidGroup n)⁻¹ := (rfl)

/-- Semidirect product decomposition $FVB_n \cong FVK_n \rtimes S'_n$. -/
noncomputable def fvbEquivSemidirectFVK (n : ℕ) :
    FVK n ⋊[fvkConjAct n] rhoSubgroup n ≃* FlatVirtualBraidGroup n :=
  semidirectProductEquivOfRetraction (FVK n) (nuHom n) (rhoSubgroup n).subtype
    (FVK_eq_ker_nuHom n) (fun r ↦ nuHom_coe r)

@[simp] theorem fvbEquivSemidirectFVK_apply {n : ℕ} (p : FVK n ⋊[fvkConjAct n] rhoSubgroup n) :
    fvbEquivSemidirectFVK n p =
      (p.left : FlatVirtualBraidGroup n) * (p.right : FlatVirtualBraidGroup n) := (rfl)
@[simp] theorem fvbEquivSemidirectFVK_symm_right {n : ℕ} (w : FlatVirtualBraidGroup n) :
    ((fvbEquivSemidirectFVK n).symm w).right = nuHom n w := (rfl)
@[simp] theorem coe_fvbEquivSemidirectFVK_symm_left {n : ℕ} (w : FlatVirtualBraidGroup n) :
    (((fvbEquivSemidirectFVK n).symm w).left : FlatVirtualBraidGroup n) =
      w * (nuHom n w : FlatVirtualBraidGroup n)⁻¹ := (rfl)

/-- Conjugation action of `sigmaSubgroup n` on the normal subgroup `XSubgroup n`. -/
noncomputable def xConjActSigma (n : ℕ) : sigmaSubgroup n →* MulAut (XSubgroup n) :=
  (MulAut.conjNormal (H := XSubgroup n)).comp (sigmaSubgroup n).subtype

@[simp] theorem coe_xConjActSigma_apply {n : ℕ} (s : sigmaSubgroup n) (x : XSubgroup n) :
    (xConjActSigma n s x : FlatVirtualBraidGroup n) = (s : FlatVirtualBraidGroup n) *
      (x : FlatVirtualBraidGroup n) * (s : FlatVirtualBraidGroup n)⁻¹ := (rfl)

/-- Inclusion homomorphism `sigmaSubgroup n →* FVK n` induced by `sigmaSubgroup_le_FVK n`. -/
noncomputable def sigmaToFVK (n : ℕ) : sigmaSubgroup n →* FVK n :=
  Subgroup.inclusion (sigmaSubgroup_le_FVK n)

@[simp] theorem coe_sigmaToFVK_apply {n : ℕ} (s : sigmaSubgroup n) :
    (sigmaToFVK n s : FlatVirtualBraidGroup n) = (s : FlatVirtualBraidGroup n) := (rfl)
@[grind =] theorem xiHom_sigmaToFVK {n : ℕ} (s : sigmaSubgroup n) :
    xiHom n (sigmaToFVK n s) = s := by rw [xiHom_apply, coe_sigmaToFVK_apply, piHom_coe]

/-- Semidirect product decomposition $FVK_n \cong X_n \rtimes S_n$. -/
noncomputable def fvkEquivSemidirectX (n : ℕ) :
    XSubgroup n ⋊[xConjActSigma n] sigmaSubgroup n ≃* FVK n := by
  have hle : XSubgroup n ≤ FVK n := by rw [XSubgroup_def]; exact inf_le_right
  let NX : Subgroup (FVK n) := (XSubgroup n).subgroupOf (FVK n)
  have hNX_norm : NX.Normal := Subgroup.normal_subgroupOf
  let eNX : XSubgroup n ≃* NX := (Subgroup.subgroupOfEquivOfLe hle).symm
  have hequiv := semidirectProductEquivOfRetraction NX (xiHom n) (sigmaToFVK n)
    (ker_xiHom_eq_subgroupOf_XSubgroup n).symm (fun s ↦ xiHom_sigmaToFVK s)
  refine (SemidirectProduct.congr eNX (MulEquiv.refl (sigmaSubgroup n)) fun s ↦ ?_).trans hequiv
  ext x; rfl

@[simp] theorem coe_fvkEquivSemidirectX_apply {n : ℕ}
    (p : XSubgroup n ⋊[xConjActSigma n] sigmaSubgroup n) :
    (fvkEquivSemidirectX n p : FlatVirtualBraidGroup n) =
      (p.left : FlatVirtualBraidGroup n) * (p.right : FlatVirtualBraidGroup n) := (rfl)
@[simp] theorem fvkEquivSemidirectX_symm_right {n : ℕ} (k : FVK n) :
    ((fvkEquivSemidirectX n).symm k).right = xiHom n k := (rfl)
@[simp] theorem coe_fvkEquivSemidirectX_symm_left {n : ℕ} (k : FVK n) :
    (((fvkEquivSemidirectX n).symm k).left : FlatVirtualBraidGroup n) =
      (k : FlatVirtualBraidGroup n) * (xiHom n k : FlatVirtualBraidGroup n)⁻¹ := (rfl)

/-- Conjugation action of `rhoSubgroup n` on `XSubgroup n ⋊[xConjActSigma n] sigmaSubgroup n`. -/
noncomputable def iteratedConjActRho (n : ℕ) :
    rhoSubgroup n →* MulAut (XSubgroup n ⋊[xConjActSigma n] sigmaSubgroup n) :=
  (MulAut.congr (fvkEquivSemidirectX n).symm).toMonoidHom.comp (fvkConjAct n)

/-- Iterated semidirect product decomposition $FVB_n \cong (X_n \rtimes S_n) \rtimes S'_n$. -/
noncomputable def fvbEquivIteratedSemidirect (n : ℕ) :
    (XSubgroup n ⋊[xConjActSigma n] sigmaSubgroup n) ⋊[iteratedConjActRho n] rhoSubgroup n ≃*
      FlatVirtualBraidGroup n :=
  (SemidirectProduct.congr (fvkEquivSemidirectX n) (MulEquiv.refl (rhoSubgroup n)) fun r ↦ by
    ext p; simp [iteratedConjActRho]).trans (fvbEquivSemidirectFVK n)

@[simp] theorem fvbEquivIteratedSemidirect_apply {n : ℕ}
    (q : (XSubgroup n ⋊[xConjActSigma n] sigmaSubgroup n) ⋊[iteratedConjActRho n] rhoSubgroup n) :
    fvbEquivIteratedSemidirect n q = (q.left.left : FlatVirtualBraidGroup n) *
      (q.left.right : FlatVirtualBraidGroup n) * (q.right : FlatVirtualBraidGroup n) := (rfl)

end Semidirect

/-! ### 4. Pure Braid Generators `λ_{i,j}` and Kernel Subgroup `G_n` -/

section PureAndKernelGenerators

/-- Ascending virtual-crossing product $\rho_a \rho_{a+1} \cdots \rho_{a+k-1} \in FVB_n$. -/
def rhoAsc (n a k : ℕ) (hk : a + k ≤ n - 1) : FlatVirtualBraidGroup n :=
  ((List.finRange k).map fun t ↦ rho ⟨a + t.1, by omega⟩).prod

/-- Descending virtual-crossing product $\rho_{a+k-1} \cdots \rho_{a+1} \rho_a \in FVB_n$. -/
def rhoDesc (n a k : ℕ) (hk : a + k ≤ n - 1) : FlatVirtualBraidGroup n :=
  ((List.finRange k).reverse.map fun t ↦ rho ⟨a + t.1, by omega⟩).prod

@[simp] theorem rhoAsc_zero {n a : ℕ} (ha : a + 0 ≤ n - 1) : rhoAsc n a 0 ha = 1 := (rfl)
@[simp] theorem rhoDesc_zero {n a : ℕ} (ha : a + 0 ≤ n - 1) : rhoDesc n a 0 ha = 1 := (rfl)

/-- Right step recursion for `rhoAsc`. -/
theorem rhoAsc_succ_right {n a k : ℕ} (hk : a + (k + 1) ≤ n - 1) :
    rhoAsc n a (k + 1) hk = rhoAsc n a k (by omega) * rho ⟨a + k, by omega⟩ := by
  simp [rhoAsc, List.finRange_succ_last, List.map_map, Function.comp_def]

/-- Left step recursion for `rhoDesc`. -/
theorem rhoDesc_succ_left {n a k : ℕ} (hk : a + (k + 1) ≤ n - 1) :
    rhoDesc n a (k + 1) hk = rho ⟨a + k, by omega⟩ * rhoDesc n a k (by omega) := by
  change ((List.finRange (k + 1)).reverse.map _).prod = _
  rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_cons, List.prod_cons, ← List.map_reverse, List.map_map]; rfl

/-- The descending virtual product `rhoDesc` is the inverse of `rhoAsc`. -/
theorem rhoDesc_eq_inv_rhoAsc {n a k : ℕ} (hk : a + k ≤ n - 1) :
    rhoDesc n a k hk = (rhoAsc n a k hk)⁻¹ := by
  change ((List.finRange k).reverse.map _).prod = (((List.finRange k).map _).prod)⁻¹
  have hgen : ∀ l : List (Fin k),
      (l.reverse.map fun t ↦ rho (n := n) ⟨a + t.1, by omega⟩).prod =
        ((l.map fun t ↦ rho (n := n) ⟨a + t.1, by omega⟩).prod)⁻¹ := fun l ↦ by
    induction l with
    | nil => simp
    | cons x t ih =>
      rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, List.map_cons, List.prod_cons, mul_inv_rev, ih, rho_inv]
  exact hgen _

private def lambdaAux {n : ℕ} (i : Fin n) : ∀ (d : ℕ), i.1 + 1 + d < n → FlatVirtualBraidGroup n
  | 0, hd => rho ⟨i.1, by omega⟩ * FlatVirtualBraidGroup.sigma ⟨i.1, by omega⟩
  | d + 1, hd =>
      rho ⟨i.1 + 1 + d, by omega⟩ * lambdaAux i d (by omega) * rho ⟨i.1 + 1 + d, by omega⟩

private lemma lambdaAux_congr {n : ℕ} (i : Fin n) {d₁ d₂ : ℕ} (h₁ : i.1 + 1 + d₁ < n)
    (h₂ : i.1 + 1 + d₂ < n) (heq : d₁ = d₂) : lambdaAux i d₁ h₁ = lambdaAux i d₂ h₂ := by
  subst heq; rfl

/-- Pure flat virtual braid generator $\lambda_{i,j} \in FVB_n$ for $i < j$:
$\lambda_{i,i+1} = \rho_i \sigma_i$, and for $j - i \ge 2$,
$\lambda_{i,j} = \rho_{j-1} \cdots \rho_{i+1} \lambda_{i,i+1} \rho_{i+1} \cdots \rho_{j-1}$. -/
def lambda {n : ℕ} (i j : Fin n) (hij : i < j) : FlatVirtualBraidGroup n :=
  lambdaAux i (j.1 - i.1 - 1) (by have := j.2; have := Fin.lt_def.mp hij; omega)

/-- Adjacent pure flat virtual braid generator formula $\lambda_{i, i+1} = \rho_i \sigma_i$. -/
theorem lambda_adjacent {n : ℕ} (i j : Fin n) (hij : i < j) (hadj : j.1 = i.1 + 1) :
    lambda i j hij = rho ⟨i.1, by omega⟩ * FlatVirtualBraidGroup.sigma ⟨i.1, by omega⟩ := by
  change lambdaAux i (j.1 - i.1 - 1) _ = _
  rw [lambdaAux_congr i _ (by omega) (show j.1 - i.1 - 1 = 0 by omega)]; rfl

@[simp] theorem lambda_strand_strandSucc {n : ℕ} (i : Fin (n - 1)) :
    lambda (strand i) (strandSucc i) (Fin.lt_def.mpr (by simp)) =
      rho i * FlatVirtualBraidGroup.sigma i := by
  rw [lambda_adjacent (strand i) (strandSucc i) (Fin.lt_def.mpr (by simp)) (by simp)]
  congr 1 <;> congr 1 <;> ext <;> simp

/-- Recursive conjugation formula $\lambda_{i,j} = \rho_{j-1} \lambda_{i, j-1} \rho_{j-1}$ for
$i + 1 < j$. -/
theorem lambda_step {n : ℕ} (i j : Fin n) (hij : i < j) (hstep : i.1 + 1 < j.1) :
    lambda i j hij = rho ⟨j.1 - 1, by omega⟩ *
      lambda i ⟨j.1 - 1, by omega⟩ (Fin.lt_def.mpr (by simp; omega)) *
      rho ⟨j.1 - 1, by omega⟩ := by
  have hd : j.1 - i.1 - 1 = (j.1 - 1 - i.1 - 1) + 1 := by omega
  change lambdaAux i (j.1 - i.1 - 1) _ =
    rho ⟨j.1 - 1, by omega⟩ * lambdaAux i (j.1 - 1 - i.1 - 1) _ * rho ⟨j.1 - 1, by omega⟩
  rw [lambdaAux_congr i _ (by omega) hd]; simp only [lambdaAux]
  have hidx : (⟨i.1 + 1 + (j.1 - 1 - i.1 - 1), by omega⟩ : Fin (n - 1)) =
      ⟨j.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
  rw [hidx]

private lemma lambdaAux_eq_rhoDesc_mul_rhoAsc {n : ℕ} (i : Fin n) (d : ℕ)
    (hd : i.1 + 1 + d < n) :
    lambdaAux i d hd = rhoDesc n (i.1 + 1) d (by omega) *
      (rho ⟨i.1, by omega⟩ * FlatVirtualBraidGroup.sigma ⟨i.1, by omega⟩) *
      rhoAsc n (i.1 + 1) d (by omega) := by
  induction d with
  | zero => rw [rhoDesc_zero, rhoAsc_zero, one_mul, mul_one]; rfl
  | succ d ih =>
    simp only [lambdaAux]
    rw [ih (by omega), rhoDesc_succ_left (by omega), rhoAsc_succ_right (by omega)]; group

/-- Explicit product formula
$\lambda_{i,j} = (\rho_{j-1} \cdots \rho_{i+1}) (\rho_i \sigma_i) (\rho_{i+1} \cdots \rho_{j-1})$
for $i < j$. -/
theorem lambda_eq_rhoDesc_mul_rhoAsc {n : ℕ} (i j : Fin n) (hij : i < j) :
    lambda i j hij = rhoDesc n (i.1 + 1) (j.1 - i.1 - 1) (by have := j.2; omega) *
      (rho ⟨i.1, by have := j.2; have := Fin.lt_def.mp hij; omega⟩ *
        FlatVirtualBraidGroup.sigma ⟨i.1, by have := j.2; have := Fin.lt_def.mp hij; omega⟩) *
      rhoAsc n (i.1 + 1) (j.1 - i.1 - 1) (by have := j.2; omega) :=
  lambdaAux_eq_rhoDesc_mul_rhoAsc i (j.1 - i.1 - 1)
    (by have := j.2; have := Fin.lt_def.mp hij; omega)

/-- Every generator $\lambda_{i,j}$ belongs to the flat virtual pure braid group $FVP_n$. -/
theorem lambda_mem_FVP {n : ℕ} (i j : Fin n) (hij : i < j) : lambda i j hij ∈ FVP n := by
  rw [mem_FVP, lambda_eq_rhoDesc_mul_rhoAsc, rhoDesc_eq_inv_rhoAsc, map_mul, map_mul, map_mul,
    map_inv, permHom_rho, FlatVirtualBraidGroup.permHom_sigma, transposition_mul_self, mul_one,
    inv_mul_cancel]

private lemma virtPermHom_lambdaAux {n : ℕ} (i : Fin n) (d : ℕ) (hd : i.1 + 1 + d < n) :
    virtPermHom n (lambdaAux i d hd) = Equiv.swap i ⟨i.1 + 1 + d, hd⟩ := by
  induction d with
  | zero =>
    simp only [lambdaAux, Nat.add_zero, map_mul, virtPermHom_rho, virtPermHom_sigma, mul_one,
      transposition_eq_swap]
    congr 1 <;> ext <;> simp
  | succ d ih =>
    simp only [lambdaAux, map_mul, virtPermHom_rho]; rw [ih (by omega)]
    let r : Fin (n - 1) := ⟨i.1 + 1 + d, by omega⟩
    have hr_swap : transposition r =
        Equiv.swap (⟨i.1 + 1 + d, by omega⟩ : Fin n) ⟨i.1 + 1 + (d + 1), by omega⟩ := by
      rw [transposition_eq_swap]; congr 1 <;> ext <;> simp [r, Nat.add_assoc]
    rw [Equiv.mul_swap_eq_swap_mul, mul_assoc, transposition_mul_self, mul_one, hr_swap,
      Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)), Equiv.swap_apply_left]

/-- The virtual permutation $\nu_n(\lambda_{i,j})$ is the transposition `Equiv.swap i j`. -/
@[simp, grind =] theorem virtPermHom_lambda {n : ℕ} (i j : Fin n) (hij : i < j) :
    virtPermHom n (lambda i j hij) = Equiv.swap i j := by
  change virtPermHom n (lambdaAux i (j.1 - i.1 - 1) _) = Equiv.swap i j
  rw [virtPermHom_lambdaAux]; congr 1; ext; have := Fin.lt_def.mp hij; simp; omega

/-- Kernel generator $t_{i,j} = \lambda_{i,j}^2 \in FVB_n$ for $i < j$. -/
def tElem {n : ℕ} (i j : Fin n) (hij : i < j) : FlatVirtualBraidGroup n := lambda i j hij ^ 2
lemma tElem_def {n : ℕ} (i j : Fin n) (hij : i < j) :
    tElem i j hij = lambda i j hij ^ 2 := (rfl)

/-- Kernel generator $d_{i,j,k} = \lambda_{j,k}^{-1} \lambda_{i,j}^{-1} \lambda_{j,k} \lambda_{i,k}
\in FVB_n$ for $i < j < k$. -/
def dElem {n : ℕ} (i j k : Fin n) (hij : i < j) (hjk : j < k) : FlatVirtualBraidGroup n :=
  (lambda j k hjk)⁻¹ * (lambda i j hij)⁻¹ * lambda j k hjk * lambda i k (hij.trans hjk)
lemma dElem_def {n : ℕ} (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    dElem i j k hij hjk = (lambda j k hjk)⁻¹ * (lambda i j hij)⁻¹ * lambda j k hjk *
      lambda i k (hij.trans hjk) := (rfl)

/-- Kernel generator $e_{i,j,k} = \lambda_{j,k}^{-1} \lambda_{i,j}^{-1} \lambda_{i,k} \lambda_{i,j}
\in FVB_n$ for $i < j < k$. -/
def eElem {n : ℕ} (i j k : Fin n) (hij : i < j) (hjk : j < k) : FlatVirtualBraidGroup n :=
  (lambda j k hjk)⁻¹ * (lambda i j hij)⁻¹ * lambda i k (hij.trans hjk) * lambda i j hij
lemma eElem_def {n : ℕ} (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    eElem i j k hij hjk = (lambda j k hjk)⁻¹ * (lambda i j hij)⁻¹ *
      lambda i k (hij.trans hjk) * lambda i j hij := (rfl)

/-- Every $t_{i,j}$ belongs to $FVP_n$. -/
theorem tElem_mem_FVP {n : ℕ} (i j : Fin n) (hij : i < j) : tElem i j hij ∈ FVP n :=
  (FVP n).pow_mem (lambda_mem_FVP i j hij) 2
/-- Every $d_{i,j,k}$ belongs to $FVP_n$. -/
theorem dElem_mem_FVP {n : ℕ} (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    dElem i j k hij hjk ∈ FVP n :=
  (FVP n).mul_mem ((FVP n).mul_mem ((FVP n).mul_mem ((FVP n).inv_mem (lambda_mem_FVP j k hjk))
    ((FVP n).inv_mem (lambda_mem_FVP i j hij))) (lambda_mem_FVP j k hjk))
    (lambda_mem_FVP i k (hij.trans hjk))
/-- Every $e_{i,j,k}$ belongs to $FVP_n$. -/
theorem eElem_mem_FVP {n : ℕ} (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    eElem i j k hij hjk ∈ FVP n :=
  (FVP n).mul_mem ((FVP n).mul_mem ((FVP n).mul_mem ((FVP n).inv_mem (lambda_mem_FVP j k hjk))
    ((FVP n).inv_mem (lambda_mem_FVP i j hij))) (lambda_mem_FVP i k (hij.trans hjk)))
    (lambda_mem_FVP i j hij)

private lemma swap_prod_de_eq_one {α : Type*} [DecidableEq α] (a b c : α)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (Equiv.swap b c)⁻¹ * (Equiv.swap a b)⁻¹ * Equiv.swap b c * Equiv.swap a c = 1 ∧
      (Equiv.swap b c)⁻¹ * (Equiv.swap a b)⁻¹ * Equiv.swap a c * Equiv.swap a b = 1 := by
  refine ⟨?_, ?_⟩ <;> (ext x; simp only [Equiv.Perm.mul_apply, Equiv.swap_inv,
    Equiv.Perm.one_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all)

/-- Every $t_{i,j}$ lies in $X_n = FVP_n \cap FVK_n$. -/
theorem tElem_mem_XSubgroup {n : ℕ} (i j : Fin n) (hij : i < j) :
    tElem i j hij ∈ XSubgroup n := by
  rw [XSubgroup_def, Subgroup.mem_inf]; refine ⟨tElem_mem_FVP i j hij, ?_⟩
  rw [mem_FVK, tElem_def, sq, map_mul, virtPermHom_lambda, Equiv.swap_mul_self]
/-- Every $d_{i,j,k}$ lies in $X_n = FVP_n \cap FVK_n$. -/
theorem dElem_mem_XSubgroup {n : ℕ} (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    dElem i j k hij hjk ∈ XSubgroup n := by
  rw [XSubgroup_def, Subgroup.mem_inf]; refine ⟨dElem_mem_FVP i j k hij hjk, ?_⟩
  rw [mem_FVK, dElem_def, map_mul, map_mul, map_mul, map_inv, map_inv,
    virtPermHom_lambda, virtPermHom_lambda, virtPermHom_lambda]
  exact (swap_prod_de_eq_one i j k hij.ne hjk.ne (hij.trans hjk).ne).1
/-- Every $e_{i,j,k}$ lies in $X_n = FVP_n \cap FVK_n$. -/
theorem eElem_mem_XSubgroup {n : ℕ} (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    eElem i j k hij hjk ∈ XSubgroup n := by
  rw [XSubgroup_def, Subgroup.mem_inf]; refine ⟨eElem_mem_FVP i j k hij hjk, ?_⟩
  rw [mem_FVK, eElem_def, map_mul, map_mul, map_mul, map_inv, map_inv,
    virtPermHom_lambda, virtPermHom_lambda, virtPermHom_lambda]
  exact (swap_prod_de_eq_one i j k hij.ne hjk.ne (hij.trans hjk).ne).2

/-- Generating set of $G_n$ inside $FVP_n$. -/
def gGenSet (n : ℕ) : Set (FVP n) :=
  { p | (∃ (i j : Fin n) (hij : i < j), (p : FlatVirtualBraidGroup n) = tElem i j hij) ∨
        (∃ (i j k : Fin n) (hij : i < j) (hjk : j < k),
          (p : FlatVirtualBraidGroup n) = dElem i j k hij hjk) ∨
        (∃ (i j k : Fin n) (hij : i < j) (hjk : j < k),
          (p : FlatVirtualBraidGroup n) = eElem i j k hij hjk) }

/-- Subgroup $G_n \le FVP_n$ generated by $t_{i,j}$, $d_{i,j,k}$, and $e_{i,j,k}$. -/
def GSubgroup (n : ℕ) : Subgroup (FVP n) := Subgroup.closure (gGenSet n)
lemma GSubgroup_def (n : ℕ) : GSubgroup n = Subgroup.closure (gGenSet n) := (rfl)

/-- Every generator $t_{i,j}$ belongs to $G_n$. -/
theorem tElem_mem_GSubgroup {n : ℕ} (i j : Fin n) (hij : i < j) :
    (⟨tElem i j hij, tElem_mem_FVP i j hij⟩ : FVP n) ∈ GSubgroup n := by
  rw [GSubgroup_def]; exact Subgroup.subset_closure (Or.inl ⟨i, j, hij, rfl⟩)
/-- Every generator $d_{i,j,k}$ belongs to $G_n$. -/
theorem dElem_mem_GSubgroup {n : ℕ} (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    (⟨dElem i j k hij hjk, dElem_mem_FVP i j k hij hjk⟩ : FVP n) ∈ GSubgroup n := by
  rw [GSubgroup_def]; exact Subgroup.subset_closure (Or.inr (Or.inl ⟨i, j, k, hij, hjk, rfl⟩))
/-- Every generator $e_{i,j,k}$ belongs to $G_n$. -/
theorem eElem_mem_GSubgroup {n : ℕ} (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    (⟨eElem i j k hij hjk, eElem_mem_FVP i j k hij hjk⟩ : FVP n) ∈ GSubgroup n := by
  rw [GSubgroup_def]; exact Subgroup.subset_closure (Or.inr (Or.inr ⟨i, j, k, hij, hjk, rfl⟩))

/-- Every element of $G_n$ lies in $X_n$ when mapped into $FVB_n$. -/
theorem GSubgroup_le_subgroupOf_XSubgroup (n : ℕ) :
    GSubgroup n ≤ (XSubgroup n).subgroupOf (FVP n) := by
  rw [GSubgroup_def, Subgroup.closure_le]
  rintro p (⟨i, j, hij, hp⟩ | ⟨i, j, k, hij, hjk, hp⟩ | ⟨i, j, k, hij, hjk, hp⟩) <;>
    rw [SetLike.mem_coe, Subgroup.mem_subgroupOf, hp]
  · exact tElem_mem_XSubgroup i j hij
  · exact dElem_mem_XSubgroup i j k hij hjk
  · exact eElem_mem_XSubgroup i j k hij hjk

private lemma perm3_ext {a b : Equiv.Perm (Fin 3)}
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b :=
  Equiv.ext fun | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

/-- Unconditional non-degeneracy witness for $n = 3$: `FlatVirtualBraidGroup 3`, `FVP 3`, `FVK 3`,
and `XSubgroup 3` are all nontrivial. -/
theorem semidirect_nondegenerate_witness :
    Nontrivial (FlatVirtualBraidGroup 3) ∧ Nontrivial (FVP 3) ∧
      Nontrivial (FVK 3) ∧ Nontrivial (XSubgroup 3) := by
  let fs : Fin 2 → Equiv.Perm (Fin 3) :=
    fun i ↦ if i.1 = 0 then Equiv.swap 1 2 else Equiv.swap 0 2
  let fr : Fin 2 → Equiv.Perm (Fin 3) :=
    fun i ↦ if i.1 = 0 then Equiv.swap 0 1 else Equiv.swap 1 2
  have hadj : ∀ {i j : Fin 2}, i.1 + 1 = j.1 → i = 0 ∧ j = 1 := fun {i j} h ↦
    ⟨Fin.ext (by have := i.2; have := j.2; omega), Fin.ext (by have := i.2; have := j.2; omega)⟩
  let φ : FlatVirtualBraidGroup 3 →* Equiv.Perm (Fin 3) := FlatVirtualBraidGroup.lift fs fr
    (fun ⟨i, _⟩ ↦ match i with | 0 => perm3_ext rfl rfl rfl | 1 => perm3_ext rfl rfl rfl)
    (fun hij ↦ absurd hij (by omega))
    (fun hij ↦ by rcases hadj hij with ⟨rfl, rfl⟩; exact perm3_ext rfl rfl rfl)
    (fun ⟨i, _⟩ ↦ match i with | 0 => perm3_ext rfl rfl rfl | 1 => perm3_ext rfl rfl rfl)
    (fun hij ↦ absurd hij (by omega))
    (fun hij ↦ by rcases hadj hij with ⟨rfl, rfl⟩; exact perm3_ext rfl rfl rfl)
    (fun hij ↦ absurd hij (by omega))
    (fun hij ↦ by rcases hadj hij with ⟨rfl, rfl⟩; exact perm3_ext rfl rfl rfl)
  have ht_ne : tElem (0 : Fin 3) 1 (by decide) ≠ 1 := fun h ↦ by
    have hφ := DFunLike.congr_fun (congrArg φ h) 0
    rw [tElem_def, sq, lambda_adjacent _ _ (by decide) rfl, map_mul, map_mul,
      lift_rho, FlatVirtualBraidGroup.lift_sigma, map_one] at hφ
    exact absurd hφ (by decide)
  exact ⟨⟨FlatVirtualBraidGroup.sigma 0, 1, FlatVirtualBraidGroup.sigma_ne_one 0⟩,
    ⟨⟨tElem 0 1 (by decide), tElem_mem_FVP 0 1 (by decide)⟩, 1, Subtype.coe_ne_coe.mp ht_ne⟩,
    ⟨⟨FlatVirtualBraidGroup.sigma 0, sigma_mem_FVK 0⟩, 1,
      Subtype.coe_ne_coe.mp (FlatVirtualBraidGroup.sigma_ne_one 0)⟩,
    ⟨⟨tElem 0 1 (by decide), tElem_mem_XSubgroup 0 1 (by decide)⟩, 1, Subtype.coe_ne_coe.mp ht_ne⟩⟩

end PureAndKernelGenerators

end Papers.arxiv_2306_11239

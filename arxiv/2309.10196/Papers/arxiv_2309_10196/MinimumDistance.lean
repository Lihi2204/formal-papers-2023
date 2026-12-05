module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudhir R. Ghorpade, Rati Ludhani, "On the
   Minimum Distance, Minimum Weight Codewords, and the Dimension of Projective Reed-Muller
   Codes", arXiv:2309.10196 (v1), https://arxiv.org/abs/2309.10196, DOI:
   https://doi.org/10.3934/amc.2023035. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10196.Defs
public import PaperLib.InformationTheory.Coding.ReedMullerDistance
public import PaperLib.InformationTheory.Coding.ReedMullerWeight
public import PaperLib.InformationTheory.Coding.ReedMuller.DgmCharacterization
public import PaperLib.LinearAlgebra.Grassmannian.FiniteCard

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-! # Minimum Distance of Projective Reed-Muller Codes
Formalizes Section 3 of Ghorpade and Ludhani (`arXiv:2309.10196v1`) under standard Lean axioms. -/

public section

namespace Papers.arxiv_2309_10196

open Finset MvPolynomial ReedMuller TauCeti
open scoped BigOperators LinearAlgebra.Projectivization
open Projectivization (map_mk mem_zeroLocus_iff_eval_rep mk_eq_mk_iff' exists_smul_eq_mk_rep
  submodule_mk)
open Projectivization.Subspace (mem_iff_submodule_le natCard_hyperplanes natCard_hyperplanes_mem
  natCard_hyperplanes_mem_pair)
private abbrev PSub := Projectivization.Subspace
private abbrev MvP (F : Type*) [CommSemiring F] (k : ℕ) := MvPolynomial (Fin k) F
private abbrev PP (F : Type*) [DivisionRing F] (m : ℕ) := ℙ F (Fin (m + 1) → F)

/-! ### 1. Projective hyperplanes and point-hyperplane incidence counts -/

/-- The projective hyperplane $V(L) \subseteq \mathbb{P}^m(F)$ of a linear polynomial $L$. -/
noncomputable def projHyperplane (F : Type*) [Field F] [Fintype F] {m : ℕ}
    (L : MvPolynomial (Fin (m + 1)) F) : Finset (ℙ F (Fin (m + 1) → F)) := projZeroFinset L
/-- Unfolding equation for `projHyperplane`. -/
theorem projHyperplane_def (F : Type*) [Field F] [Fintype F] {m : ℕ}
    (L : MvPolynomial (Fin (m + 1)) F) : projHyperplane F L = projZeroFinset L := by rfl
/-- Membership criterion for `projHyperplane`. -/
@[simp, grind =] theorem mem_projHyperplane_iff (F : Type*) [Field F] [Fintype F] {m : ℕ}
    {L : MvPolynomial (Fin (m + 1)) F} {P : ℙ F (Fin (m + 1) → F)} :
    P ∈ projHyperplane F L ↔ P ∈ projZeroFinset L := by rfl
/-- Predicate expressing that $H \subseteq \mathbb{P}^m(F)$ is $V(L)$ for nonzero linear $L$. -/
def isProjHyperplane {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (H : Finset (ℙ F (Fin (m + 1) → F))) : Prop :=
  ∃ L : MvPolynomial (Fin (m + 1)) F, L ≠ 0 ∧ L.IsHomogeneous 1 ∧ H = projZeroFinset L
/-- Unfolding equation for `isProjHyperplane`. -/
theorem isProjHyperplane_def {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (H : Finset (ℙ F (Fin (m + 1) → F))) : isProjHyperplane H = ∃ L : MvPolynomial
      (Fin (m + 1)) F, L ≠ 0 ∧ L.IsHomogeneous 1 ∧ H = projZeroFinset L := by rfl
/-- The finite set $\widehat{\mathbb{P}^m}$ of all hyperplanes in $\mathbb{P}^m(F)$. -/
noncomputable def projHyperplaneFinset (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    Finset (Finset (ℙ F (Fin (m + 1) → F))) := by
  classical exact univ.filter (isProjHyperplane (F := F) (m := m))
/-- Unfolding equation for `projHyperplaneFinset`. -/
theorem projHyperplaneFinset_def (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    projHyperplaneFinset F m = by
      classical exact univ.filter (isProjHyperplane (F := F) (m := m)) := by rfl
/-- Membership criterion for `projHyperplaneFinset`. -/
@[simp, grind =] theorem mem_projHyperplaneFinset_iff {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {H : Finset (ℙ F (Fin (m + 1) → F))} : H ∈ projHyperplaneFinset F m ↔ ∃ L : MvPolynomial
      (Fin (m + 1)) F, L ≠ 0 ∧ L.IsHomogeneous 1 ∧ H = projZeroFinset L := by
  classical simp [projHyperplaneFinset, isProjHyperplane]
private lemma deg_eq_hom {σ R : Type*} [CommSemiring R] {d : ℕ} {G : MvPolynomial σ R}
    (hG : G.IsHomogeneous d) {a : σ →₀ ℕ} (ha : a ∈ G.support) : a.degree = d := by
  simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply] using hG (mem_support_iff.mp ha)
private lemma totDeg_le_hom {σ R : Type*} [CommSemiring R] {d : ℕ} {G : MvPolynomial σ R}
    (hG : G.IsHomogeneous d) : G.totalDegree ≤ d := by
  classical exact Finset.sup_le fun _ ha ↦ le_of_eq (deg_eq_hom hG ha)
private lemma coeff0_hom1 {σ F : Type*} [CommSemiring F] {L : MvPolynomial σ F}
    (hL : L.IsHomogeneous 1) : L.coeff 0 = 0 := by_contra fun h0 ↦ absurd (hL h0) (by simp)
private lemma eq_of_hom1 {F : Type*} [CommSemiring F] {m : ℕ} {L₁ L₂ : MvP F m}
    (h₁ : L₁.IsHomogeneous 1) (h₂ : L₂.IsHomogeneous 1) (h : linearPart L₁ = linearPart L₂) :
    L₁ = L₂ := by rw [eq_affinePoly_of_totalDegree_le_one (totDeg_le_hom h₁),
  eq_affinePoly_of_totalDegree_le_one (totDeg_le_hom h₂), coeff0_hom1 h₁, coeff0_hom1 h₂, h]
private lemma hom1_affine0 {F : Type*} [CommSemiring F] {m : ℕ}
    (φ : Module.Dual F (Fin (m + 1) → F)) : (affinePoly φ 0).IsHomogeneous 1 := by
  rw [affinePoly_def, map_zero, add_zero]; exact IsHomogeneous.sum univ _ 1 fun _ _ ↦
    isHomogeneous_C_mul_X _ _
private lemma finrank_ker_dual {F : Type*} [Field F] {n : ℕ} {φ : Module.Dual F (Fin (n + 1) → F)}
    (hφ : φ ≠ 0) : Module.finrank F (LinearMap.ker φ) = n := by
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hφ; have ha := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr fun c ↦ ⟨(c * (φ v)⁻¹) • v, by simp [mul_assoc,
    inv_mul_cancel₀ hv]⟩, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at ha; omega
private noncomputable def subFinset {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (H : PSub F (Fin (m + 1) → F)) : Finset (PP F m) := by classical exact univ.filter (· ∈ H)
private lemma mem_subFinset_iff_eval {F : Type*} [Field F] [Fintype F] {m : ℕ} {L : MvP F (m + 1)}
    (hL1 : L.IsHomogeneous 1) {H : PSub F (Fin (m + 1) → F)}
    (hker : H.submodule = LinearMap.ker (linearPart L)) : projZeroFinset L = subFinset H := by
  classical ext P; simp [subFinset, mem_projZeroFinset_iff_eval_normRep hL1, mem_iff_submodule_le,
    submodule_eq_span_normRep, Submodule.span_singleton_le_iff_mem, hker,
    eval_eq_linearPart_add_coeff_zero (totDeg_le_hom hL1), coeff0_hom1 hL1]
/-- Bijection between $m$-dimensional projective subspaces and `projHyperplaneFinset F m`. -/
noncomputable def projHyperplaneSubspaceEquiv (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    {H : Projectivization.Subspace F (Fin (m + 1) → F) // Module.finrank F H.submodule = m} ≃
      {S : Finset (ℙ F (Fin (m + 1) → F)) // S ∈ projHyperplaneFinset F m} :=
  Equiv.ofBijective (fun H ↦ ⟨subFinset H.1, by
      have := Module.finrank_pos_iff.mp (by
        have hd := _root_.Subspace.finrank_add_finrank_dualAnnihilator_eq H.1.submodule
        rw [H.2, Module.finrank_fin_fun] at hd; omega :
        0 < Module.finrank F H.1.submodule.dualAnnihilator)
      obtain ⟨⟨φ, hm⟩, h0'⟩ := exists_ne (0 : H.1.submodule.dualAnnihilator)
      have hφ0 : φ ≠ 0 := fun h0 ↦ h0' (Subtype.ext h0)
      have hk : H.1.submodule = LinearMap.ker (linearPart (affinePoly φ 0)) := by
        simpa using Submodule.eq_of_le_of_finrank_eq (fun v hv ↦ LinearMap.mem_ker.mpr
          ((Submodule.mem_dualAnnihilator φ).mp hm v hv)) (H.2.trans (finrank_ker_dual hφ0).symm)
      have hL0 : affinePoly φ 0 ≠ 0 :=
        fun h0 ↦ hφ0 (by simpa using congrArg linearPart h0)
      exact mem_projHyperplaneFinset_iff.mpr ⟨affinePoly φ 0, hL0, hom1_affine0 φ,
        (mem_subFinset_iff_eval (hom1_affine0 φ) hk).symm⟩⟩)
    ⟨fun _ _ heq ↦ Subtype.ext <| Projectivization.Subspace.submodule.injective <| by
      classical ext v; rcases eq_or_ne v 0 with rfl | hv; · simp
      simpa [subFinset, mem_iff_submodule_le, submodule_mk, Submodule.span_singleton_le_iff_mem]
        using Finset.ext_iff.mp (congrArg Subtype.val heq) (Projectivization.mk F v hv), fun S ↦ by
      obtain ⟨L, hL0, hL1, hS⟩ := mem_projHyperplaneFinset_iff.mp S.2
      exact ⟨⟨(LinearMap.ker (linearPart L)).projectivization, by
        rw [Projectivization.Subspace.submodule.apply_symm_apply]; exact finrank_ker_dual fun h0 ↦
          hL0 (eq_of_hom1 hL1 (isHomogeneous_zero _ _ 1) (by simpa using h0))⟩,
        Subtype.ext ((mem_subFinset_iff_eval hL1
          (Projectivization.Subspace.submodule.apply_symm_apply _)).symm.trans hS.symm)⟩⟩
/-- Membership compatibility for `projHyperplaneSubspaceEquiv`. -/
@[simp] theorem mem_projHyperplaneSubspaceEquiv_iff (F : Type*) [Field F] [Fintype F] (m : ℕ)
    (H : {H : Projectivization.Subspace F (Fin (m + 1) → F) // Module.finrank F H.submodule = m})
    (P : ℙ F (Fin (m + 1) → F)) :
    P ∈ (projHyperplaneSubspaceEquiv F m H : Finset (ℙ F (Fin (m + 1) → F))) ↔ P ∈ H.1 := by
  classical simp [projHyperplaneSubspaceEquiv, subFinset]
private lemma card_hyperplane_filter {F : Type*} [Field F] [Fintype F] (m : ℕ)
    (π : Finset (PP F m) → Prop) [DecidablePred π] (πH : PSub F (Fin (m + 1) → F) → Prop)
    (hπ : ∀ H : {H : PSub F (Fin (m + 1) → F) // Module.finrank F H.submodule = m},
      π (projHyperplaneSubspaceEquiv F m H).1 ↔ πH H.1) : #((projHyperplaneFinset F m).filter π) =
      Nat.card {H : PSub F (Fin (m + 1) → F) // Module.finrank F H.submodule = m ∧ πH H} := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]; exact Nat.card_congr
    { toFun := fun S ↦ let H := (projHyperplaneSubspaceEquiv F m).symm ⟨S.1, (mem_filter.mp S.2).1⟩
        ⟨H.1, H.2, (hπ H).mp (by simpa [H] using (mem_filter.mp S.2).2)⟩
      invFun := fun H ↦ let S := projHyperplaneSubspaceEquiv F m ⟨H.1, H.2.1⟩
        ⟨S.1, mem_filter.mpr ⟨S.2, (hπ ⟨H.1, H.2.1⟩).mpr H.2.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext (by simp), right_inv := fun _ ↦ Subtype.ext (by simp) }
/-- The number of hyperplanes in $\mathbb{P}^m(F)$ equals $p_m$. -/
theorem card_projHyperplaneFinset (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    #(projHyperplaneFinset F m) = projCard (Fintype.card F) (m : ℤ) := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_congr
    (projHyperplaneSubspaceEquiv F m), natCard_hyperplanes (Module.finrank_fin_fun (R := F)
    (n := m + 1)), Nat.card_eq_fintype_card, projCard_natCast]
/-- The number of hyperplanes in $\mathbb{P}^m(F)$ containing $P$ equals $p_{m-1}$. -/
theorem card_projHyperplaneFinset_mem (F : Type*) [Field F] [Fintype F] {m : ℕ}
    (P : ℙ F (Fin (m + 1) → F)) :
    #((by classical exact (projHyperplaneFinset F m).filter (P ∈ ·) :
        Finset (Finset (ℙ F (Fin (m + 1) → F))))) =
      projCard (Fintype.card F) ((m : ℤ) - 1) := by
  classical
  rw [card_hyperplane_filter m (P ∈ ·) (P ∈ ·) (mem_projHyperplaneSubspaceEquiv_iff F m · P),
    natCard_hyperplanes_mem (Module.finrank_fin_fun (R := F) (n := m + 1)) P,
    Nat.card_eq_fintype_card]
  cases m with | zero => simp | succ n => rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by omega,
    projCard_natCast]
/-- For $P \ne Q$ in $\mathbb{P}^m(F)$, the number of hyperplanes containing $P, Q$ equals
$p_{m-2}$. -/
theorem card_projHyperplaneFinset_mem_pair (F : Type*) [Field F] [Fintype F] {m : ℕ}
    {P Q : ℙ F (Fin (m + 1) → F)} (hPQ : P ≠ Q) :
    #((by classical exact (projHyperplaneFinset F m).filter fun H ↦ P ∈ H ∧ Q ∈ H :
        Finset (Finset (ℙ F (Fin (m + 1) → F))))) =
      projCard (Fintype.card F) ((m : ℤ) - 2) := by
  classical
  rw [card_hyperplane_filter m _ (fun H ↦ P ∈ H ∧ Q ∈ H) fun H ↦ and_congr
      (mem_projHyperplaneSubspaceEquiv_iff F m H P) (mem_projHyperplaneSubspaceEquiv_iff F m H Q),
    natCard_hyperplanes_mem_pair (Module.finrank_fin_fun (R := F) (n := m + 1)) hPQ,
    Nat.card_eq_fintype_card]
  rcases lt_or_ge m 2 with _ | _
  · rw [projCard_of_neg (by omega), show m - 1 = 0 by omega, range_zero, sum_empty]
  · rw [projCard_of_nonneg (by omega), show ((m : ℤ) - 2).toNat + 1 = m - 1 by omega]

/-! ### 2. Linear coordinate changes and sharp repairs of Lemma 3.1 -/

private lemma X_eq_monomial {σ R : Type*} [CommSemiring R] (j : σ) :
    (X j : MvPolynomial σ R) = monomial (Finsupp.single j 1) 1 := by
  rw [← pow_one (X j), X_pow_eq_monomial]
private noncomputable def divX {F : Type*} [CommSemiring F] {m : ℕ} (j : Fin (m + 1))
    (G : MvP F (m + 1)) : MvP F (m + 1) :=
  ∑ a ∈ G.support.filter (1 ≤ · j), monomial (a - Finsupp.single j 1) (G.coeff a)
private lemma mapAffinePoly_symm_cancel {F : Type*} [CommRing F] {m : ℕ}
    (A : (Fin m → F) ≃ₗ[F] (Fin m → F)) (f : MvP F m) :
    mapAffinePoly A.symm.toLinearMap 0 (mapAffinePoly A.toLinearMap 0 f) = f := by
  have hc : (mapAffinePoly A.symm.toLinearMap 0).comp (mapAffinePoly A.toLinearMap 0) =
      AlgHom.id F (MvP F m) := algHom_ext fun j ↦ eq_of_hom1
    (isHomogeneous_mapAffinePoly_zero _ (isHomogeneous_mapAffinePoly_zero _ (isHomogeneous_X F j)))
    (isHomogeneous_X F j) (LinearMap.ext fun x ↦ by
      rw [AlgHom.comp_apply, linearPart_mapAffinePoly _ _ (totDeg_le_hom
        (isHomogeneous_mapAffinePoly_zero _ (isHomogeneous_X F j))), linearPart_mapAffinePoly _ _
        (totDeg_le_hom (isHomogeneous_X F j))]; simp)
  exact AlgHom.congr_fun hc f
private noncomputable def equivLastOfLin {F : Type*} [Field F] {m : ℕ} (b : Fin (m + 1) → F)
    (hb : b (Fin.last m) ≠ 0) : (Fin (m + 1) → F) ≃ₗ[F] (Fin (m + 1) → F) where
  toFun x i := if i = Fin.last m then (b (Fin.last m))⁻¹ *
    (x (Fin.last m) - ∑ j : Fin m, b j.castSucc * x j.castSucc) else x i
  invFun y i := if i = Fin.last m then
    b (Fin.last m) * y (Fin.last m) + ∑ j : Fin m, b j.castSucc * y j.castSucc else y i
  map_add' _ _ := funext fun i ↦ by
    by_cases h : i = Fin.last m; { simp [h, mul_add, sum_add_distrib]; ring }; simp [h]
  map_smul' c _ := funext fun i ↦ by
    by_cases h : i = Fin.last m; { simp [h, mul_left_comm (b _), ← mul_sum]; ring }; simp [h]
  left_inv _ := funext fun i ↦ by rcases eq_or_ne i (Fin.last m) with rfl | h <;> simp [*]
  right_inv _ := funext fun i ↦ by rcases eq_or_ne i (Fin.last m) with rfl | h <;> simp [*]
/-- Given nonzero linear homogeneous $L$, some $A \in GL_{m+1}(F)$ pulls $L$ back to $X_m$. -/
theorem exists_linearEquiv_mapAffinePoly_eq_X_last {F : Type*} [Field F] {m : ℕ}
    {L : MvPolynomial (Fin (m + 1)) F} (hL0 : L ≠ 0) (hL1 : L.IsHomogeneous 1) :
    ∃ A : (Fin (m + 1) → F) ≃ₗ[F] (Fin (m + 1) → F),
      ReedMuller.mapAffinePoly A.toLinearMap 0 L = X (Fin.last m) := by
  let a : Fin (m + 1) → F := fun j ↦ L.coeff (Finsupp.single j 1)
  obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by_contra fun h ↦ by
    push Not at h; exact hL0 (eq_of_hom1 hL1 (isHomogeneous_zero _ _ 1) (by ext x; simp [a, h]))
  let σ := Equiv.swap k (Fin.last m); let b := a ∘ σ
  let A := (equivLastOfLin b (by simp [b, σ, hk])).trans (LinearEquiv.funCongrLeft F F σ)
  refine ⟨A, eq_of_hom1 (isHomogeneous_mapAffinePoly_zero A.toLinearMap hL1) (isHomogeneous_X F _)
    (LinearMap.ext fun x ↦ ?_)⟩
  rw [linearPart_mapAffinePoly _ _ (totDeg_le_hom hL1), linearPart_X, LinearMap.comp_apply,
    linearPart_apply]
  change ∑ j, a j * A x j = _; rw [← Equiv.sum_comp σ fun j ↦ a j * A x j, Fin.sum_univ_castSucc]
  simp [A, LinearEquiv.funCongrLeft_apply, σ, b, equivLastOfLin, mul_inv_cancel_left₀ hk]
private lemma exists_projReduce_mapAffinePoly {F : Type*} [Field F] [Fintype F] {m d : ℕ}
    {G L : MvP F (m + 1)} (hG : G.IsHomogeneous d) (hL0 : L ≠ 0) (hL1 : L.IsHomogeneous 1) :
    ∃ (A : (Fin (m + 1) → F) ≃ₗ[F] (Fin (m + 1) → F)) (G' : MvP F (m + 1)),
      G' ∈ projReducedSubmodule F d m ∧ mapAffinePoly A.toLinearMap 0 L = X (Fin.last m) ∧
      (∀ x, eval (A.symm x) G' = eval x G) ∧ #(projZeroFinset G) = #(projZeroFinset G') ∧
      (projZeroFinset L ⊆ projZeroFinset G ↔
        projZeroFinset (X (Fin.last m) : MvP F (m + 1)) ⊆ projZeroFinset G') ∧
      #(by classical exact projZeroFinset G ∩ projZeroFinset L) =
        #(by classical exact projZeroFinset G' ∩
          projZeroFinset (X (Fin.last m) : MvP F (m + 1))) := by
  classical
  obtain ⟨A, hLA⟩ := exists_linearEquiv_mapAffinePoly_eq_X_last hL0 hL1
  let G' := projReduce F m (mapAffinePoly A.toLinearMap 0 G)
  let e : PP F m ≃ PP F m := ⟨Projectivization.map A.symm.toLinearMap A.symm.injective,
    Projectivization.map A.toLinearMap A.injective,
    (fun P ↦ by induction P using Projectivization.ind with | h => simp [map_mk]),
    (fun P ↦ by induction P using Projectivization.ind with | h => simp [map_mk])⟩
  have he : ∀ {k} {H : MvP F (m + 1)}, H.IsHomogeneous k → ∀ P,
      e P ∈ projZeroFinset (mapAffinePoly A.toLinearMap 0 H) ↔ P ∈ projZeroFinset H :=
    fun hH P ↦ by induction P using Projectivization.ind with | h v hv =>
      simp [e, map_mk, mem_projZeroFinset_mk_iff (isHomogeneous_mapAffinePoly_zero _ hH) _,
        mem_projZeroFinset_mk_iff hH hv, eval_mapAffinePoly]
  have heL : ∀ P, e P ∈ projZeroFinset (X (Fin.last m) : MvP F (m + 1)) ↔ P ∈ projZeroFinset L :=
    fun P ↦ hLA ▸ he hL1 P
  have heG : ∀ P, e P ∈ projZeroFinset G' ↔ P ∈ projZeroFinset G :=
    fun P ↦ (projZeroFinset_projReduce (G := mapAffinePoly A.toLinearMap 0 G) (m := m)) ▸ he hG P
  have cb : ∀ {s t : Finset (PP F m)}, (∀ P, e P ∈ t ↔ P ∈ s) → #s = #t := fun h ↦ card_bij
    (fun a _ ↦ e a) (fun _ ha ↦ (h _).mpr ha) (fun _ _ _ _ hj ↦ e.injective hj)
    fun b hb ↦ ⟨e.symm b, (h _).mp (by simpa using hb), e.apply_symm_apply b⟩
  exact ⟨A, G', projReduce_mem_projReducedSubmodule (isHomogeneous_mapAffinePoly_zero _ hG), hLA,
    fun x ↦ by rw [eval_projReduce, eval_mapAffinePoly, add_zero, LinearEquiv.coe_coe,
      A.apply_symm_apply], cb heG, ⟨fun hs ↦ e.surjective.forall.mpr fun P hP ↦ (heG P).mpr
      (hs ((heL P).mp hP)), fun hs P hP ↦ (heG P).mp (hs ((heL P).mpr hP))⟩,
    cb fun P ↦ by simp only [mem_inter, heG, heL]⟩
private noncomputable def dropCoord {F : Type*} [CommSemiring F] {n : ℕ} (j : Fin (n + 2))
    (G : MvP F (n + 2)) : MvP F (n + 1) := ∑ a ∈ G.support.filter (· j = 0),
  monomial (Finsupp.equivFunOnFinite.symm fun i ↦ a (j.succAbove i)) (G.coeff a)
private lemma G_eq_dropCoord {F : Type*} [CommSemiring F] {n : ℕ} (j : Fin (n + 2))
    (G : MvP F (n + 2)) : G = X j * divX j G + rename j.succAbove (dropCoord j G) := by
  classical conv_lhs => rw [G.as_sum, ← sum_filter_add_sum_filter_not G.support (1 ≤ · j)]
  rw [divX, mul_sum, dropCoord, map_sum,
    show G.support.filter (¬ 1 ≤ · j) = G.support.filter (· j = 0) from by ext a; simp]
  refine congr_arg₂ (· + ·) (sum_congr rfl fun a ha ↦ by rw [X_eq_monomial, monomial_mul_monomial,
    one_mul, add_comm (Finsupp.single j 1), tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
    (mem_filter.mp ha).2)]) (sum_congr rfl fun a ha ↦ by
    rw [rename_monomial]; refine congrArg (monomial · (G.coeff a)) (Finsupp.ext fun r ↦ ?_)
    by_cases hrj : r = j
    · subst hrj; rw [(mem_filter.mp ha).2,
        Finsupp.mapDomain_of_notMem_range _ r fun ⟨i, hi⟩ ↦ Fin.succAbove_ne r i hi]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hrj
      rw [Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective]; rfl)
private lemma hom_dropCoord {F : Type*} [CommSemiring F] {n d : ℕ} (j : Fin (n + 2))
    {G : MvP F (n + 2)} (hG : G.IsHomogeneous d) : (dropCoord j G).IsHomogeneous d :=
  IsHomogeneous.sum _ _ d fun a ha ↦ isHomogeneous_monomial _ (by
    have had := deg_eq_hom hG (mem_filter.mp ha).1; rw [Finsupp.degree_eq_sum] at had ⊢
    have hs := Fin.sum_univ_succAbove (fun r : Fin (n + 2) ↦ a r) j
    rw [(mem_filter.mp ha).2, zero_add] at hs; exact hs.symm.trans had)
private lemma red_dropCoord {F : Type*} [Field F] [Fintype F] {n d : ℕ} (j : Fin (n + 2))
    {G : MvP F (n + 2)} (hG : G ∈ projReducedSubmodule F d (n + 1)) :
    dropCoord j G ∈ projReducedSubmodule F d n := by
  classical obtain ⟨hG_hom, hG_red⟩ := mem_projReducedSubmodule_iff.mp hG
  refine mem_projReducedSubmodule_iff.mpr ⟨hom_dropCoord j hG_hom, isProjectivelyReduced_iff.mpr
    fun b hb i k hik hbk ↦ ?_⟩
  obtain ⟨a, ha, hbm⟩ := mem_biUnion.mp (support_sum hb)
  have hba := mem_singleton.mp (support_monomial_subset hbm)
  simpa [hba] using (isProjectivelyReduced_iff.mp hG_red) a (mem_filter.mp ha).1
    (j.succAbove i) (j.succAbove k) (Fin.strictMono_succAbove j hik) (by simpa [hba] using hbk)
private lemma eval_dropCoord {F : Type*} [CommSemiring F] {n : ℕ} (j : Fin (n + 2))
    (G : MvP F (n + 2)) (x : Fin (n + 1) → F) :
    eval x (dropCoord j G) = eval (j.insertNth 0 x) G := by
  conv_rhs => rw [G_eq_dropCoord j G]; simp [eval_rename, Function.comp_def]
private lemma X_mul_divX_of_subset {F : Type*} [Field F] [Fintype F] {m d : ℕ} (hd : 1 ≤ d ∨ 1 ≤ m)
    {G : MvP F (m + 1)} (hG : G ∈ projReducedSubmodule F d m) (j : Fin (m + 1))
    (hsub : projZeroFinset (X j : MvP F (m + 1)) ⊆ projZeroFinset G) : X j * divX j G = G := by
  classical cases m with
  | zero =>
    have := hd.resolve_right (by omega); obtain rfl := Fin.eq_zero j
    rw [divX, mul_sum, sum_congr rfl fun a ha ↦ by rw [X_eq_monomial, monomial_mul_monomial,
      one_mul, add_comm (Finsupp.single 0 1), tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
      (mem_filter.mp ha).2)], filter_eq_self.mpr fun a ha ↦ by
      have had := deg_eq_hom (mem_projReducedSubmodule_iff.mp hG).1 ha
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_one] at had; omega]; exact G.as_sum.symm
  | succ n =>
    have h0 : dropCoord j G = 0 := (codeword_eq_zero_iff_of_mem_projReducedSubmodule
      (red_dropCoord j hG)).mp <| funext fun Q ↦ by
        let v : Fin (n + 2) → F := j.insertNth 0 (normRep Q)
        have hv : v ≠ 0 := fun h0 ↦ normRep_ne_zero Q <| funext fun i ↦ by
          simpa [v] using congr_fun h0 (j.succAbove i)
        rw [codeword_apply, Pi.zero_apply, eval_dropCoord]
        exact (mem_projZeroFinset_mk_iff (mem_projReducedSubmodule_iff.mp hG).1 hv).mp
          (hsub <| by rw [mem_projZeroFinset_mk_iff (isHomogeneous_X F j) hv]; simp [v])
    conv_rhs => rw [G_eq_dropCoord j G, h0, map_zero, add_zero]
/-- **Lemma 3.1 Repair 1 (coordinate hyperplanes)**: $V(X_j) \subseteq V(G)$ implies $X_j \mid G$.
-/
theorem dvd_of_projZeroFinset_X_subset {F : Type*} [Field F] [Fintype F] {m d : ℕ}
    (hd : 1 ≤ d ∨ 1 ≤ m) {G : MvPolynomial (Fin (m + 1)) F}
    (hG : G ∈ projReducedSubmodule F d m) (j : Fin (m + 1))
    (hsub : projZeroFinset (X j : MvPolynomial (Fin (m + 1)) F) ⊆ projZeroFinset G) : X j ∣ G :=
  ⟨divX j G, (X_mul_divX_of_subset hd hG j hsub).symm⟩
/-- **Lemma 3.1 Repair 1b ($X_m$ divisibility & dehomogenization)**. -/
theorem dvd_of_projZeroFinset_X_last_subset {F : Type*} [Field F] [Fintype F] {m d : ℕ}
    (hd : 1 ≤ d) {G : MvPolynomial (Fin (m + 1)) F} (hG : G ∈ projReducedSubmodule F d m)
    (hG0 : G ≠ 0)
    (hsub : projZeroFinset (X (Fin.last m) : MvPolynomial (Fin (m + 1)) F) ⊆ projZeroFinset G) :
    ∃ H ∈ projReducedSubmodule F (d - 1) m, H ≠ 0 ∧ G = X (Fin.last m) * H ∧
      TauCeti.dehomogenize (Fin.last m) G ∈ TauCeti.reducedMvPolySubmodule F m ∧
      TauCeti.dehomogenize (Fin.last m) G ≠ 0 ∧
      (TauCeti.dehomogenize (Fin.last m) G).totalDegree ≤ d - 1 := by
  classical obtain ⟨hG_hom, hG_red⟩ := mem_projReducedSubmodule_iff.mp hG
  let H := divX (Fin.last m) G
  have hG_eq : G = X (Fin.last m) * H := (X_mul_divX_of_subset (Or.inl hd) hG _ hsub).symm
  have hH_hom : H.IsHomogeneous (d - 1) := IsHomogeneous.sum _ _ (d - 1) fun a ha ↦
    isHomogeneous_monomial _ <| by
      have had := deg_eq_hom hG_hom (mem_filter.mp ha).1
      have h1 := congrArg Finsupp.degree (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
        (mem_filter.mp ha).2)); rw [map_add, Finsupp.degree_single] at h1; omega
  have hf_eq : dehomogenize (Fin.last m) G = dehomogenize (Fin.last m) H := by
    rw [hG_eq, map_mul, dehomogenize_X]; simp
  refine ⟨H, mem_projReducedSubmodule_iff.mpr ⟨hH_hom, isProjectivelyReduced_iff.mpr fun b hb i k
      hik hbk ↦ ?_⟩, fun h0 ↦ hG0 (by rw [hG_eq, h0, mul_zero]), hG_eq, ?_, fun h0 ↦ hG0 <| by
      rw [hG_eq, (dehomogenize_injOn (Fin.last m) (d - 1) hH_hom (isHomogeneous_zero _ _ _)
        (by rwa [← hf_eq, map_zero]) : H = 0), mul_zero],
    by rw [hf_eq]; exact (totalDegree_dehomogenize_le _ H).trans (totDeg_le_hom hH_hom)⟩
  · obtain ⟨a, ha, hbm⟩ := mem_biUnion.mp (support_sum hb)
    have hle : b ≤ a := (mem_singleton.mp (support_monomial_subset hbm)) ▸ tsub_le_self
    exact lt_of_le_of_lt (hle i) ((isProjectivelyReduced_iff.mp hG_red) a (mem_filter.mp ha).1
      i k hik fun h0 ↦ hbk (Nat.eq_zero_of_le_zero (h0 ▸ hle k)))
  · rw [hf_eq, mem_reducedMvPolySubmodule_iff]; intro b hb i
    rw [H.as_sum, map_sum] at hb; obtain ⟨a, ha, hbm⟩ := mem_biUnion.mp (support_sum hb)
    rw [dehomogenize_monomial] at hbm; have hba := mem_singleton.mp (support_monomial_subset hbm)
    have ha' : a + Finsupp.single (Fin.last m) 1 ∈ G.support := mem_support_iff.mpr <| (show
      G.coeff (a + Finsupp.single (Fin.last m) 1) = H.coeff a by rw [hG_eq, X_eq_monomial,
        add_comm a, coeff_monomial_mul, one_mul]) ▸ mem_support_iff.mp ha
    simpa [hba, Finsupp.single_eq_of_ne (Fin.succAbove_ne (Fin.last m) i)] using
      (isProjectivelyReduced_iff.mp hG_red) (a + Finsupp.single (Fin.last m) 1) ha'
        ((Fin.last m).succAbove i) (Fin.last m)
        (by rw [Fin.succAbove_last]; exact Fin.castSucc_lt_last i) (by simp)
/-- Every homogeneous polynomial of degree $d \le |F|$ over $F$ is projectively reduced. -/
theorem isProjectivelyReduced_of_isHomogeneous_of_le_card {F : Type*} [Field F] [Fintype F]
    {m d : ℕ} {G : MvPolynomial (Fin (m + 1)) F} (hG : G.IsHomogeneous d)
    (hd : d ≤ Fintype.card F) : IsProjectivelyReduced G := by
  rw [isProjectivelyReduced_iff]; intro a ha i j hij _
  have had := deg_eq_hom hG ha; rw [Finsupp.degree_eq_sum] at had
  have := (sum_pair (f := a) (Fin.ne_of_lt hij)) ▸ sum_le_sum_of_subset (fun _ _ ↦ mem_univ _)
  omega
/-- **Lemma 3.1 Repair 2 ($d \le |F|$)**: $V(L) \subseteq V(G)$ implies $L \mid G$. -/
theorem dvd_of_projZeroFinset_subset_of_le_card {F : Type*} [Field F] [Fintype F] {m d : ℕ}
    (hd1 : 1 ≤ d ∨ 1 ≤ m) (hdq : d ≤ Fintype.card F) {G L : MvPolynomial (Fin (m + 1)) F}
    (hG : G.IsHomogeneous d) (hL0 : L ≠ 0) (hL1 : L.IsHomogeneous 1)
    (hsub : projZeroFinset L ⊆ projZeroFinset G) : L ∣ G := by
  obtain ⟨A, hLA⟩ := exists_linearEquiv_mapAffinePoly_eq_X_last hL0 hL1
  have hG'_hom := isHomogeneous_mapAffinePoly_zero A.toLinearMap hG
  obtain ⟨H', hH'⟩ := dvd_of_projZeroFinset_X_subset hd1 (mem_projReducedSubmodule_iff.mpr
    ⟨hG'_hom, isProjectivelyReduced_of_isHomogeneous_of_le_card hG'_hom hdq⟩) (Fin.last m)
    fun P hP ↦ by induction P using Projectivization.ind with | h v hv =>
      rw [mem_projZeroFinset_mk_iff (isHomogeneous_X F _) hv, ← hLA, eval_mapAffinePoly, add_zero]
        at hP; rw [mem_projZeroFinset_mk_iff hG'_hom hv, eval_mapAffinePoly, add_zero]
      have hAv : A v ≠ 0 := fun h0 ↦ hv (A.injective (h0.trans (map_zero A).symm))
      exact (mem_projZeroFinset_mk_iff hG hAv).mp
        (hsub ((mem_projZeroFinset_mk_iff hL1 hAv).mpr hP))
  exact ⟨mapAffinePoly A.symm.toLinearMap 0 H', by
    have h1 := congrArg (mapAffinePoly A.symm.toLinearMap 0) hH'
    rwa [mapAffinePoly_symm_cancel, map_mul, ← hLA, mapAffinePoly_symm_cancel] at h1⟩
/-- **Lemma 3.1 Repair 3 (codeword level)**: $\mathrm{Ev}(G) = \mathrm{Ev}(LH)$. -/
theorem exists_codeword_eq_mul_of_projZeroFinset_subset {F : Type*} [Field F] [Fintype F]
    {m d : ℕ} (hd : 1 ≤ d) {G L : MvPolynomial (Fin (m + 1)) F}
    (hG : G.IsHomogeneous d) (hL0 : L ≠ 0) (hL1 : L.IsHomogeneous 1)
    (hsub : projZeroFinset L ⊆ projZeroFinset G) :
    ∃ H : MvPolynomial (Fin (m + 1)) F,
      H.IsHomogeneous (d - 1) ∧ codeword F G = codeword F (L * H) := by
  classical obtain ⟨A, G', hG'_mem, hLA, hevalG, _, hsub_iff, _⟩ :=
    exists_projReduce_mapAffinePoly hG hL0 hL1
  by_cases hG'0 : G' = 0
  · exact ⟨0, isHomogeneous_zero _ _ _, funext fun P ↦ by rw [codeword_apply, mul_zero,
      codeword_zero, Pi.zero_apply, ← hevalG (normRep P), hG'0, map_zero]⟩
  · obtain ⟨H', hH'_mem, -, hG'_eq, -, -, -⟩ :=
      dvd_of_projZeroFinset_X_last_subset hd hG'_mem hG'0 (hsub_iff.mp hsub)
    exact ⟨mapAffinePoly A.symm.toLinearMap 0 H', isHomogeneous_mapAffinePoly_zero _
      (mem_projReducedSubmodule_iff.mp hH'_mem).1, funext fun P ↦ by
      rw [codeword_apply, codeword_apply, map_mul, ← hevalG, hG'_eq, map_mul, ← hLA]
      simp [eval_mapAffinePoly]⟩

/-! ### 3. Theorem 3.2 zero-set upper bound and hyperplane-section Claim -/

/-- Agreement of $\lceil (q - s) q^{m - t - 1} \rceil$ with `ReedMuller.minDistFormula`. -/
theorem ceil_sub_mul_pow_eq_minDistFormula {q m t s : ℕ} (hq : 2 ≤ q) (hs : s < q) :
    Nat.ceil (((q : ℚ) - s) * (q : ℚ) ^ ((m : ℤ) - t - 1)) = ReedMuller.minDistFormula q m t s := by
  rcases lt_or_ge t m with htm | hmt
  · rw [show (m : ℤ) - t - 1 = ((m - t - 1 : ℕ) : ℤ) by omega, zpow_natCast, minDistFormula_of_lt
      htm, show ((q : ℚ) - s) * (q : ℚ) ^ (m - t - 1) = (((q - s) * q ^ (m - t - 1) : ℕ) : ℚ)
      by push_cast [Nat.cast_sub hs.le]; rfl, Nat.ceil_natCast]
  · let k := t - m + 1
    have hpow : (0 : ℚ) < (q : ℚ) ^ k := pow_pos (by exact_mod_cast (by omega : 0 < q)) k
    have hs_lt : (s : ℚ) < q := Nat.cast_lt.mpr hs; have hs0 : (0 : ℚ) ≤ s := Nat.cast_nonneg s
    have hq_le : (q : ℚ) ≤ (q : ℚ) ^ k := by exact_mod_cast Nat.le_self_pow (by omega : k ≠ 0) q
    rw [minDistFormula_of_le hmt, Nat.ceil_eq_iff one_ne_zero, show (m : ℤ) - t - 1 = -(k : ℤ)
      by omega, zpow_neg, zpow_natCast, ← div_eq_mul_inv, Nat.sub_self, Nat.cast_zero, Nat.cast_one]
    exact ⟨div_pos (by linarith) hpow, (div_le_one hpow).mpr (by linarith)⟩
private lemma t_le_of_d_le {q m d t s : ℕ} (hq : 2 ≤ q) (hd_eq : d - 1 = t * (q - 1) + s)
    (hd_le : d ≤ m * (q - 1) + 1) : t ≤ m := by
  by_contra hgt; have := Nat.mul_le_mul_right (q - 1) (by omega : m + 1 ≤ t)
  rw [Nat.add_mul, one_mul] at this; omega
private lemma minDistFormula_le_pow {q m t s : ℕ} (hq : 1 ≤ q) (htm : t < m) :
    minDistFormula q m t s ≤ q ^ m := by
  rw [minDistFormula_of_lt htm]; exact (Nat.mul_le_mul (Nat.sub_le _ _)
    (Nat.pow_le_pow_right hq (by omega : m - t - 1 ≤ m - 1))).trans_eq
    (by rw [← pow_succ', show m - 1 + 1 = m by omega])
private lemma projCard_succ_eq_one_add_mul (q n : ℕ) :
    projCard q ((n + 1 : ℕ) : ℤ) = 1 + q * projCard q (n : ℤ) := by
  rw [projCard_natCast, projCard_natCast, sum_range_succ', add_comm _ (q ^ 0), pow_zero, mul_sum]
  exact congrArg (1 + ·) (sum_congr rfl fun _ _ ↦ pow_succ' q _)
private lemma card_affZeroFinset_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (f : MvP F k) : #(affZeroFinset f) = #(univ.filter fun x ↦ eval x f = 0) :=
  congrArg card (Finset.ext fun _ ↦ by simp)
private lemma normRep_last_notMem_X_last {F : Type*} [Field F] [Fintype F] {m : ℕ} {P : PP F m}
    (hPX : P ∉ projZeroFinset (X (Fin.last m) : MvP F (m + 1))) : normRep P (Fin.last m) = 1 := by
  have hne : normRep P (Fin.last m) ≠ 0 := fun h0 ↦ hPX <| by
    rw [mem_projZeroFinset_iff_eval_normRep (isHomogeneous_X F _)]; simpa using h0
  simpa [le_antisymm (Fin.le_last _) (le_lastNonzeroIdx_of_normRep_ne_zero P hne)] using
    normRep_lastNonzeroIdx P
private noncomputable def ins0 {F : Type*} [Field F] {n : ℕ} (Q : PP F n) : Fin (n + 2) → F :=
  (Fin.last (n + 1)).insertNth (α := fun _ ↦ F) 0 Q.rep
private lemma ins0_ne {F : Type*} [Field F] {n : ℕ} (Q : PP F n) : ins0 Q ≠ 0 := fun h0 ↦
  Q.rep_ne_zero <| funext fun i ↦ by simpa [ins0] using congr_fun h0 ((Fin.last _).succAbove i)
private lemma card_ins0_bij {F : Type*} [Field F] [Fintype F] {n : ℕ} (S : Finset (PP F n))
    (T : Finset (PP F (n + 1))) (hT : T ⊆ projZeroFinset (X (Fin.last (n + 1)) : MvP F (n + 2)))
    (hiff : ∀ Q : PP F n, Q ∈ S ↔ Projectivization.mk F (ins0 Q) (ins0_ne Q) ∈ T) :
    #T = #S := by
  symm; refine card_bij (fun Q _ ↦ Projectivization.mk F (ins0 Q) (ins0_ne Q))
    (fun Q hQ ↦ (hiff Q).mp hQ) (fun Q₁ _ Q₂ _ h ↦ ?_) fun P hP ↦ ?_
  · obtain ⟨c, hc⟩ := (mk_eq_mk_iff' F _ _ _ _).mp h; rw [← Q₁.mk_rep, ← Q₂.mk_rep]
    exact (mk_eq_mk_iff' F _ _ _ _).mpr ⟨c, funext fun i ↦ by
      simpa [ins0, Units.smul_def, smul_eq_mul] using congr_fun hc ((Fin.last _).succAbove i)⟩
  · have hp := mem_projZeroFinset_iff.mp (hT hP)
    rw [mem_zeroLocus_iff_eval_rep (fun _ ↦ isHomogeneous_X F _)] at hp
    have hpl : P.rep (Fin.last (n + 1)) = 0 := by simpa using hp ()
    have hne : (fun i : Fin (n + 1) ↦ P.rep i.castSucc) ≠ 0 :=
      fun h0 ↦ P.rep_ne_zero <| funext <| Fin.lastCases hpl (congr_fun h0)
    obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep F (fun i : Fin (n + 1) ↦ P.rep i.castSucc) hne
    have hPeq : Projectivization.mk F (ins0 (Projectivization.mk F _ hne)) (ins0_ne _) = P := by
      conv_rhs => rw [← P.mk_rep]
      exact (mk_eq_mk_iff' F _ _ _ _).mpr ⟨c, funext (Fin.lastCases (by simp [ins0, hpl])
        fun i ↦ by simpa [ins0, Fin.succAbove_last, Units.smul_def, smul_eq_mul] using
          congr_fun hc i)⟩
    exact ⟨Projectivization.mk F _ hne, (hiff _).mpr (by rwa [hPeq]), hPeq⟩
private lemma card_X_last {F : Type*} [Field F] [Fintype F] (m : ℕ) :
    #(projZeroFinset (X (Fin.last m) : MvP F (m + 1))) =
      projCard (Fintype.card F) ((m : ℤ) - 1) := by
  cases m with
  | zero =>
    rw [show ((0 : ℕ) : ℤ) - 1 = (-1 : ℤ) by norm_num, projCard_neg_one, card_eq_zero,
      eq_empty_iff_forall_notMem]; intro P hP
    induction P using Projectivization.ind with | h v hv =>
    rw [mem_projZeroFinset_mk_iff (isHomogeneous_X F _) hv] at hP
    exact hv (funext fun i ↦ by rw [Fin.eq_zero i]; simpa using hP)
  | succ n =>
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by omega, ← fintypeCard_projectivization F n, ← card_univ]
    exact card_ins0_bij univ _ Subset.rfl fun Q ↦ by
      simp [mem_projZeroFinset_mk_iff (isHomogeneous_X F _) _, ins0]
private lemma card_inter_X_last_eq_dropCoord {F : Type*} [Field F] [Fintype F] {n d : ℕ}
    {G : MvP F (n + 2)} (hG : G.IsHomogeneous d) :
    #(by classical exact projZeroFinset G ∩
        projZeroFinset (X (Fin.last (n + 1)) : MvP F (n + 2))) =
      #(projZeroFinset (dropCoord (Fin.last (n + 1)) G)) := by
  classical
  have hR₀ := hom_dropCoord (Fin.last (n + 1)) hG
  refine card_ins0_bij _ _ inter_subset_right fun Q ↦ ?_
  rw [mem_inter, mem_projZeroFinset_mk_iff (isHomogeneous_X F _) _, mem_projZeroFinset_mk_iff hG _,
    ins0, ← eval_dropCoord, mem_projZeroFinset_iff, mem_zeroLocus_iff_eval_rep (fun _ ↦ hR₀)]
  simp
private lemma card_filter_notMem_X_last {F : Type*} [Field F] [Fintype F] {m d : ℕ}
    {G : MvP F (m + 1)} (hG : G.IsHomogeneous d) :
    #(by classical exact
        (projZeroFinset G).filter (· ∉ projZeroFinset (X (Fin.last m) : MvP F (m + 1)))) =
      #(affZeroFinset (dehomogenize (Fin.last m) G)) := by
  classical
  refine card_bij (fun P _ i ↦ normRep P i.castSucc) (fun P hP ↦ by
      obtain ⟨hPG, hPX⟩ := mem_filter.mp hP
      have hins : (Fin.last m).insertNth 1 (fun i : Fin m ↦ normRep P i.castSucc) = normRep P :=
        funext (Fin.lastCases (by simp [normRep_last_notMem_X_last hPX]) fun _ ↦ by simp)
      rw [mem_affZeroFinset_iff, eval_dehomogenize, hins]
      exact (mem_projZeroFinset_iff_eval_normRep hG).mp hPG)
    (fun P₁ hP₁ P₂ hP₂ heq ↦ normRep_injective <| funext (Fin.lastCases
      ((normRep_last_notMem_X_last (mem_filter.mp hP₁).2).trans
        (normRep_last_notMem_X_last (mem_filter.mp hP₂).2).symm) (congr_fun heq))) fun x hx ↦ by
    let v : Fin (m + 1) → F := (Fin.last m).insertNth 1 x
    have hv : v ≠ 0 := Fin.insertNth_one_ne_zero _ _
    refine ⟨Projectivization.mk F v hv, mem_filter.mpr ⟨(mem_projZeroFinset_mk_iff hG hv).mpr ?_,
      (mem_projZeroFinset_mk_iff (isHomogeneous_X F _) hv).not.mpr (by simp [v])⟩,
      funext fun i ↦ ?_⟩
    · simpa [eval_dehomogenize, v] using mem_affZeroFinset_iff.mp hx
    · rw [normRep_mk_of_isNormalized hv (by simp [v]) fun k hk ↦ False.elim
        (not_lt_of_ge (Fin.le_last k) hk)]; simp [v]
private lemma card_le_of_fin_two {F : Type*} [Field F] [Fintype F] {d : ℕ} (hd : 1 ≤ d)
    (hd_le : d ≤ Fintype.card F - 1) {G : MvP F 2} (hG : G.IsHomogeneous d) (hG0 : G ≠ 0) :
    #(projZeroFinset G) ≤ d := by
  classical
  have hq := Fintype.one_lt_card (α := F); let X₁ : MvP F 2 := X (Fin.last 1)
  have hX₁ : #(projZeroFinset X₁) = 1 := by
    rw [card_X_last, show ((1 : ℕ) : ℤ) - 1 = 0 by norm_num, projCard_zero]
  obtain ⟨P₀, hP₀_eq⟩ := card_eq_one.mp hX₁
  have haff : ∀ k ≤ Fintype.card F - 1, ∀ f : MvP F 1, f ≠ 0 → f.totalDegree ≤ k →
      #(affZeroFinset f) ≤ k := fun k hk f hf0 hfd ↦ by
    have := card_eval_eq_zero_le_of_lt_card le_rfl (by omega) hf0 hfd
    rwa [← card_affZeroFinset_eq f, show 1 - 1 = 0 by rfl, pow_zero, mul_one] at this
  rw [← card_filter_add_card_filter_not (s := projZeroFinset G) (· ∈ projZeroFinset X₁)]
  dsimp only [X₁]; rw [card_filter_notMem_X_last hG]
  by_cases hP₀ : P₀ ∈ projZeroFinset G
  · obtain ⟨-, -, -, -, -, hf0, hfd⟩ := dvd_of_projZeroFinset_X_last_subset hd
      (mem_projReducedSubmodule_iff.mpr ⟨hG, isProjectivelyReduced_of_isHomogeneous_of_le_card hG
        (by omega)⟩) hG0 (by rw [hP₀_eq]; simpa using hP₀)
    have h1 : #((projZeroFinset G).filter (· ∈ projZeroFinset X₁)) ≤ 1 :=
      (card_le_card fun _ h ↦ (mem_filter.mp h).2).trans_eq hX₁
    have h2 := haff (d - 1) (by omega) _ hf0 hfd; dsimp only [X₁] at h1; omega
  · have hfilt1 : (projZeroFinset G).filter (· ∈ projZeroFinset X₁) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun P hP ↦ hP₀ <| by
        have h2 := (mem_filter.mp hP).2; rw [hP₀_eq, mem_singleton] at h2
        rw [← h2]; exact (mem_filter.mp hP).1
    rw [hfilt1, card_empty, zero_add]; exact haff d hd_le _ (fun h0 ↦ hG0 (dehomogenize_injOn
      (Fin.last 1) d hG (isHomogeneous_zero _ _ _) (h0.trans (map_zero _).symm)))
      ((totalDegree_dehomogenize_le _ G).trans (totDeg_le_hom hG))
private lemma exists_dropCoord_not_sub {F : Type*} [Field F] [Fintype F] {n d : ℕ}
    {G L : MvP F (n + 2)} (hG : G ∈ projReducedSubmodule F d (n + 1)) (hL0 : L ≠ 0)
    (hL1 : L.IsHomogeneous 1) (hnot_sub : ¬ projZeroFinset L ⊆ projZeroFinset G) :
    ∃ R₀ ∈ projReducedSubmodule F d n, R₀ ≠ 0 ∧
      #(by classical exact projZeroFinset G ∩ projZeroFinset L) = #(projZeroFinset R₀) := by
  classical
  obtain ⟨_, G', hG'_mem, _, _, _, hsub_iff, hcard⟩ :=
    exists_projReduce_mapAffinePoly (mem_projReducedSubmodule_iff.mp hG).1 hL0 hL1
  refine ⟨dropCoord (Fin.last (n + 1)) G', red_dropCoord _ hG'_mem, fun h0 ↦ hnot_sub <|
    hsub_iff.mpr fun P hPX ↦ ?_,
    hcard.trans (card_inter_X_last_eq_dropCoord (mem_projReducedSubmodule_iff.mp hG'_mem).1)⟩
  induction P using Projectivization.ind with | h v hv =>
  rw [mem_projZeroFinset_mk_iff (isHomogeneous_X F _) hv] at hPX
  rw [mem_projZeroFinset_mk_iff (mem_projReducedSubmodule_iff.mp hG'_mem).1 hv]
  conv_lhs => rw [G_eq_dropCoord (Fin.last (n + 1)) G']
  simp [h0, show eval v (X (Fin.last (n + 1))) = 0 from hPX]
private lemma card_projZeroFinset_le_aux (F : Type*) [Field F] [Fintype F] :
    ∀ (m : ℕ) {d t s : ℕ}, 1 ≤ d → d - 1 = t * (Fintype.card F - 1) + s →
      s < Fintype.card F - 1 → ∀ {G : MvP F (m + 1)}, G ∈ projReducedSubmodule F d m → G ≠ 0 →
        #(projZeroFinset G) ≤
          projCard (Fintype.card F) (m : ℤ) - minDistFormula (Fintype.card F) m t s ∧
        ((d ≤ m * (Fintype.card F - 1) ∧ ∃ P ∈ projZeroFinset G,
            ∀ H ∈ projHyperplaneFinset F m, H ⊆ projZeroFinset G → P ∉ H) →
          #(projZeroFinset G) <
            projCard (Fintype.card F) (m : ℤ) - minDistFormula (Fintype.card F) m t s) := by
  classical
  intro m; induction m with
  | zero =>
    intro d t s _ _ _ G hG hG0; rw [minDistFormula_of_le (Nat.zero_le t)]
    exact ⟨card_projZeroFinset_le_projCard_sub_one hG hG0, fun ⟨hle, _⟩ ↦ by omega⟩
  | succ m' ih =>
    intro d t s hd hd_eq hs G hG hG0
    set q := Fintype.card F; have hq2 : 2 ≤ q := Fintype.one_lt_card
    by_cases htm : m' + 1 ≤ t
    · have := Nat.mul_le_mul_right (q - 1) htm; rw [minDistFormula_of_le htm]
      exact ⟨card_projZeroFinset_le_projCard_sub_one hG hG0, fun ⟨hle, _⟩ ↦ by omega⟩
    · have hd_le : d ≤ (m' + 1) * (q - 1) := by
        have := Nat.mul_le_mul_right (q - 1) (by omega : t ≤ m'); rw [Nat.succ_mul]; omega
      cases m' with
      | zero =>
        obtain rfl : t = 0 := by omega
        rw [zero_mul, zero_add] at hd_eq; rw [minDistFormula_of_lt (by omega : 0 < 1), Nat.sub_zero,
          Nat.sub_self, pow_zero, mul_one, projCard_succ, Nat.cast_zero, projCard_zero, pow_one,
          show 1 + q - (q - s) = d by omega]
        refine ⟨card_le_of_fin_two hd (by omega) (mem_projReducedSubmodule_iff.mp hG).1 hG0,
          fun ⟨_, P, hPG, hnoH⟩ ↦ ?_⟩
        obtain ⟨H, hH⟩ := card_pos.mp (by
          rw [card_projHyperplaneFinset_mem F P, show ((1 : ℕ) : ℤ) - 1 = 0 by rfl, projCard_zero]
          exact zero_lt_one : 0 < #((projHyperplaneFinset F 1).filter (P ∈ ·)))
        obtain ⟨L, hL0, hL1, rfl⟩ := mem_projHyperplaneFinset_iff.mp (mem_filter.mp hH).1
        exact False.elim (hnoH _ (mem_filter.mp hH).1 (fun Q hQL ↦ (card_le_one.mp
          (card_le_of_fin_two le_rfl (by omega) hL1 hL0) Q hQL P (mem_filter.mp hH).2) ▸ hPG)
          (mem_filter.mp hH).2)
      | succ n =>
        let p0 := projCard q (n : ℤ); let p1 := projCard q ((n + 1 : ℕ) : ℤ)
        let p2 := projCard q ((n + 2 : ℕ) : ℤ); let M1 := minDistFormula q (n + 1) t s
        have hclaim : ∀ H ∈ projHyperplaneFinset F (n + 2), ¬ H ⊆ projZeroFinset G →
            #(projZeroFinset G ∩ H) ≤ p1 - M1 := fun H hH hns ↦ by
          obtain ⟨L, hL0, hL1, rfl⟩ := mem_projHyperplaneFinset_iff.mp hH
          obtain ⟨R₀, hR₀_m, hR₀_n, hc⟩ := exists_dropCoord_not_sub hG hL0 hL1 hns
          exact hc ▸ (ih hd hd_eq hs hR₀_m hR₀_n).1
        have hcase2 : ∀ P ∈ projZeroFinset G, (∀ H ∈ projHyperplaneFinset F (n + 2),
            H ⊆ projZeroFinset G → P ∉ H) → #(projZeroFinset G) < p2 - minDistFormula q (n + 2) t s
            := fun P hPG hP_not ↦ by
          let S_P := (projHyperplaneFinset F (n + 2)).filter (P ∈ ·)
          let V' := (projZeroFinset G).erase P
          have hS_P : #S_P = p1 := by
            rw [card_projHyperplaneFinset_mem F P, show ((n + 2 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ)
              by omega]
          have hM1_lt : M1 + 1 ≤ p1 := by
            obtain ⟨H₀, hH₀⟩ := card_pos.mp (by rw [hS_P]; exact projCard_pos q (n + 1))
            have := hclaim H₀ (mem_filter.mp hH₀).1 fun hs ↦ hP_not H₀ (mem_filter.mp hH₀).1 hs
              (mem_filter.mp hH₀).2
            have := card_pos.mpr ⟨P, mem_inter.mpr ⟨hPG, (mem_filter.mp hH₀).2⟩⟩; omega
          have hI' : ((#(projZeroFinset G) : ℤ) - 1) * p0 ≤ p1 * ((p1 : ℤ) - M1 - 1) := by
            have hI_l : ∑ P' ∈ V', #(S_P.filter (P' ∈ ·)) = (#(projZeroFinset G) - 1) * p0 := by
              rw [sum_congr rfl fun P' hP' ↦ by
                rw [filter_filter, card_projHyperplaneFinset_mem_pair F (mem_erase.mp hP').1.symm,
                  show ((n + 2 : ℕ) : ℤ) - 2 = n by omega],
                sum_const, smul_eq_mul, card_erase_of_mem hPG]
            have hI_r : ∑ H ∈ S_P, #(V'.filter (· ∈ H)) ≤ p1 * (p1 - M1 - 1) := by
              refine (sum_le_sum fun H hH ↦ ?_).trans_eq (by rw [sum_const, smul_eq_mul, hS_P])
              obtain ⟨hHm, hPH⟩ := mem_filter.mp hH
              rw [show V'.filter (· ∈ H) = (projZeroFinset G ∩ H).erase P from by
                rw [filter_erase, filter_mem_eq_inter], card_erase_of_mem (mem_inter.mpr
                ⟨hPG, hPH⟩)]
              exact Nat.sub_le_sub_right (hclaim H hHm fun hs ↦ hP_not H hHm hs hPH) 1
            have hle := hI_l ▸ (by simp_rw [card_filter]; exact sum_comm :
              ∑ P' ∈ V', #(S_P.filter (P' ∈ ·)) = ∑ H ∈ S_P, #(V'.filter (· ∈ H))) ▸ hI_r
            zify [card_pos.mpr ⟨P, hPG⟩, show 1 ≤ p1 - M1 by omega, show M1 ≤ p1 by omega] at hle
            exact hle
          have hp1z : (p1 : ℤ) = 1 + q * p0 := by exact_mod_cast projCard_succ_eq_one_add_mul q n
          have hp2z : (p2 : ℤ) = 1 + q * p1 := by
            exact_mod_cast projCard_succ_eq_one_add_mul q (n + 1)
          have hM_le_q : (minDistFormula q (n + 2) t s : ℤ) ≤ q * M1 := by
            rcases lt_or_eq_of_le (by omega : t ≤ n + 1) with hlt | rfl
            · dsimp only [M1]
              rw [minDistFormula_of_lt (by omega : t < n + 2), minDistFormula_of_lt hlt,
                show n + 2 - t - 1 = (n + 1 - t - 1) + 1 by omega, pow_succ']; push_cast; nlinarith
            · simp only [M1, minDistFormula_of_le le_rfl, mul_one, minDistFormula_of_lt
                (by omega : n + 1 < n + 2), show n + 2 - (n + 1) - 1 = 0 by omega, pow_zero]; omega
          have hp0_pos : (0 : ℤ) < p0 := by exact_mod_cast projCard_pos q n
          have hM1_pos : (0 : ℤ) < M1 := by exact_mod_cast minDistFormula_pos (by omega : s < q)
          have hM_lt : (p0 : ℤ) * minDistFormula q (n + 2) t s < p1 * M1 := by nlinarith
          have hlt : (#(projZeroFinset G) : ℤ) + minDistFormula q (n + 2) t s < p2 := by
            nlinarith [show (p2 : ℤ) * p0 + p1 = p1 * p1 + p0 by rw [hp2z, hp1z]; ring]
          omega
        by_cases hcase : ∃ P ∈ projZeroFinset G,
            ∀ H ∈ projHyperplaneFinset F (n + 2), H ⊆ projZeroFinset G → P ∉ H
        · obtain ⟨P, hPG, hP_not⟩ := hcase
          exact ⟨le_of_lt (hcase2 P hPG hP_not), fun _ ↦ hcase2 P hPG hP_not⟩
        · refine ⟨?_, fun ⟨_, P, hPG, hP_not⟩ ↦ absurd ⟨P, hPG, hP_not⟩ hcase⟩
          by_cases hempty : projZeroFinset G = ∅; · simp [hempty]
          obtain ⟨P₀, hP₀⟩ := nonempty_iff_ne_empty.mpr hempty; push Not at hcase
          obtain ⟨H₁, hH₁_mem, hH₁_sub, -⟩ := hcase P₀ hP₀
          obtain ⟨L, hL0, hL1, rfl⟩ := mem_projHyperplaneFinset_iff.mp hH₁_mem
          obtain ⟨A, G', hG'_mem, _, hevalG, hcard_G', hsub_iff, _⟩ :=
            exists_projReduce_mapAffinePoly (mem_projReducedSubmodule_iff.mp hG).1 hL0 hL1
          obtain ⟨-, -, -, -, hf_red, hf0, hf_deg⟩ := dvd_of_projZeroFinset_X_last_subset hd
            hG'_mem (fun h0 ↦ hG0 <| (codeword_eq_zero_iff_of_mem_projReducedSubmodule hG).mp <|
              funext fun P ↦ by rw [Pi.zero_apply, codeword_apply, ← hevalG (normRep P), h0,
                map_zero]) (hsub_iff.mp hH₁_sub)
          have haff := card_eval_eq_zero_le (F := F) (m := n + 2) (ν := d - 1) (t := t) (s := s)
            (by dsimp [q] at hd_le; rw [show n + 2 = n + 1 + 1 by rfl]; omega) hd_eq hs hf_red
            hf0 hf_deg
          have hpow := minDistFormula_le_pow (q := q) (m := n + 2) (t := t) (s := s) (by omega)
            (by omega)
          rw [hcard_G', ← card_filter_add_card_filter_not (s := projZeroFinset G')
            (· ∈ projZeroFinset (X (Fin.last (n + 2)) : MvP F (n + 3))), filter_mem_eq_inter,
            inter_eq_right.mpr (hsub_iff.mp hH₁_sub), card_X_last, show ((n + 2 : ℕ) : ℤ) - 1 =
            ((n + 1 : ℕ) : ℤ) by omega, card_filter_notMem_X_last
            (mem_projReducedSubmodule_iff.mp hG'_mem).1, card_affZeroFinset_eq]
          change _ + _ ≤ projCard q ((n + 2 : ℕ) : ℤ) - minDistFormula q (n + 2) t s
          rw [projCard_succ q (n + 1), show q ^ (n + 1 + 1) = q ^ (n + 2) from rfl]
          dsimp [p1, q] at haff hpow ⊢; omega
/-- **Theorem 3.2 (`minDistFormula` form)**: $|V(G)| \le p_m - \mathrm{minDistFormula}(q, m, t, s)$.
-/
theorem card_projZeroFinset_le {F : Type*} [Field F] [Fintype F] {m d t s : ℕ}
    (hd : 1 ≤ d) (hd_eq : d - 1 = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1)
    {G : MvPolynomial (Fin (m + 1)) F} (hG : G ∈ projReducedSubmodule F d m) (hG0 : G ≠ 0) :
    #(projZeroFinset G) ≤
      projCard (Fintype.card F) (m : ℤ) - ReedMuller.minDistFormula (Fintype.card F) m t s :=
  (card_projZeroFinset_le_aux F m hd hd_eq hs hG hG0).1
/-- **Theorem 3.2 (Ceiling form (3.1))**: $|V(G)| \le p_m - \lceil (q - s) q^{m - t - 1} \rceil$.
-/
theorem card_projZeroFinset_le_ceil {F : Type*} [Field F] [Fintype F] {m d t s : ℕ}
    (hd : 1 ≤ d) (hd_eq : d - 1 = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1)
    {G : MvPolynomial (Fin (m + 1)) F} (hG : G ∈ projReducedSubmodule F d m) (hG0 : G ≠ 0) :
    #(projZeroFinset G) ≤ projCard (Fintype.card F) (m : ℤ) -
        Nat.ceil (((Fintype.card F : ℚ) - s) * (Fintype.card F : ℚ) ^ ((m : ℤ) - t - 1)) := by
  rw [ceil_sub_mul_pow_eq_minDistFormula Fintype.one_lt_card (by omega : s < Fintype.card F)]
  exact card_projZeroFinset_le hd hd_eq hs hG hG0
/-- **Theorem 3.2 Case 2 strictness**: when $1 \le d \le m(q - 1)$ and $V(G)$ is not contained in
the union of hyperplanes $H \subseteq V(G)$, the bound (3.1) is strict. -/
theorem card_projZeroFinset_lt_of_not_subset_union_hyperplanes {F : Type*} [Field F] [Fintype F]
    {m d t s : ℕ} (hd : 1 ≤ d) (hd_le : d ≤ m * (Fintype.card F - 1))
    (hd_eq : d - 1 = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1)
    {G : MvPolynomial (Fin (m + 1)) F} (hG : G ∈ projReducedSubmodule F d m) (hG0 : G ≠ 0)
    (hnot : ∃ P ∈ projZeroFinset G, ∀ H ∈ projHyperplaneFinset F m, H ⊆ projZeroFinset G → P ∉ H) :
    #(projZeroFinset G) <
      projCard (Fintype.card F) (m : ℤ) - ReedMuller.minDistFormula (Fintype.card F) m t s :=
  (card_projZeroFinset_le_aux F m hd hd_eq hs hG hG0).2 ⟨hd_le, hnot⟩
/-- **Theorem 3.2 Claim**: for $m \ge 1$ and $H \not\subseteq V(G)$,
$|V(G) \cap H| \le p_{m-1} - \mathrm{minDistFormula}(q, m-1, t, s)$. -/
theorem card_projZeroFinset_inter_hyperplane_le {F : Type*} [Field F] [Fintype F] {m d t s : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hd_eq : d - 1 = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1)
    {G : MvPolynomial (Fin (m + 1)) F} (hG : G ∈ projReducedSubmodule F d m)
    {H : Finset (ℙ F (Fin (m + 1) → F))} (hH : H ∈ projHyperplaneFinset F m)
    (hnot_sub : ¬ H ⊆ projZeroFinset G) :
    #((by classical exact projZeroFinset G ∩ H : Finset (ℙ F (Fin (m + 1) → F)))) ≤
      projCard (Fintype.card F) ((m : ℤ) - 1) -
        ReedMuller.minDistFormula (Fintype.card F) (m - 1) t s := by
  classical
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨n, rfl⟩
  obtain ⟨L, hL0, hL1, rfl⟩ := mem_projHyperplaneFinset_iff.mp hH
  obtain ⟨R₀, hR₀_mem, hR₀_ne, hcard⟩ := exists_dropCoord_not_sub hG hL0 hL1 hnot_sub
  rw [hcard, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, show n + 1 - 1 = n by omega]
  exact card_projZeroFinset_le hd hd_eq hs hR₀_mem hR₀_ne
private noncomputable def homog1 {F : Type*} [CommSemiring F] {m : ℕ}
    (ℓ' : MvP F m) : MvP F (m + 1) :=
  (∑ k : Fin m, C (ℓ'.coeff (Finsupp.single k 1)) * X ((Fin.last m).succAbove k)) +
    C (ℓ'.coeff 0) * X (Fin.last m)
private lemma isHomogeneous_homog1 {F : Type*} [CommSemiring F] {m : ℕ} (ℓ' : MvP F m) :
    (homog1 ℓ').IsHomogeneous 1 :=
  (IsHomogeneous.sum univ _ 1 fun _ _ ↦ isHomogeneous_C_mul_X _ _).add
    (isHomogeneous_C_mul_X _ _)
private lemma homog1_ne_zero {F : Type*} [CommSemiring F] {m : ℕ} {ℓ' : MvP F m}
    (hℓ : linearPart ℓ' ≠ 0) : homog1 ℓ' ≠ 0 := fun h0 ↦ hℓ <| LinearMap.ext fun x ↦ by
  have hev := congrArg (eval ((Fin.last m).insertNth 0 x)) h0
  rw [map_zero] at hev; simpa [homog1, linearPart_apply] using hev
private lemma eval_homog1_insertNth {F : Type*} [CommSemiring F] {m : ℕ} {ℓ' : MvP F m}
    (hℓ : ℓ'.totalDegree ≤ 1) (x : Fin m → F) :
    eval ((Fin.last m).insertNth 1 x) (homog1 ℓ') = eval x ℓ' := by
  rw [eval_eq_linearPart_add_coeff_zero hℓ]; simp [homog1, linearPart_apply]
/-- **Theorem 3.2 equality characterization (`Finset` form)**: when $1 \le d \le m(q - 1)$ and
$|V(G)|$ attains (3.1), $V(G)$ is a union of $1 \le |S| \le d$ hyperplanes in $\mathbb{P}^m(F)$. -/
theorem exists_hyperplaneFinset_of_card_projZeroFinset_eq {F : Type*} [Field F] [Fintype F]
    {m d t s : ℕ} (hd : 1 ≤ d)
    (hd_le : d ≤ m * (Fintype.card F - 1)) (hd_eq : d - 1 = t * (Fintype.card F - 1) + s)
    (hs : s < Fintype.card F - 1) {G : MvPolynomial (Fin (m + 1)) F}
    (hG : G ∈ projReducedSubmodule F d m) (hG0 : G ≠ 0)
    (hcard : #(projZeroFinset G) =
      projCard (Fintype.card F) (m : ℤ) - ReedMuller.minDistFormula (Fintype.card F) m t s) :
    ∃ S : Finset (Finset (ℙ F (Fin (m + 1) → F))),
      S ⊆ projHyperplaneFinset F m ∧ 1 ≤ #S ∧ #S ≤ d ∧
        projZeroFinset G = by classical exact S.biUnion id := by
  classical
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hm : 1 ≤ m := by
    by_contra h0; rw [show m = 0 by omega, Nat.zero_mul] at hd_le; omega
  have htm : t < m := by
    by_contra hge; have := Nat.mul_le_mul_right (Fintype.card F - 1) (le_of_not_gt hge); omega
  have hps : projCard (Fintype.card F) (m : ℤ) =
      projCard (Fintype.card F) ((m - 1 : ℕ) : ℤ) + Fintype.card F ^ m := by
    have h1 := projCard_succ (Fintype.card F) (m - 1)
    rwa [show m - 1 + 1 = m by omega] at h1
  have hM : ReedMuller.minDistFormula (Fintype.card F) m t s ≤ Fintype.card F ^ m :=
    minDistFormula_le_pow (by omega) htm
  have hpos : 0 < #(projZeroFinset G) := by
    have hp := projCard_pos (Fintype.card F) (m - 1); omega
  obtain ⟨P₀, hP₀⟩ := card_pos.mp hpos
  have hnot : ¬ ∃ P ∈ projZeroFinset G,
      ∀ H ∈ projHyperplaneFinset F m, H ⊆ projZeroFinset G → P ∉ H := fun h ↦
    (card_projZeroFinset_lt_of_not_subset_union_hyperplanes hd hd_le hd_eq hs hG hG0 h).ne hcard
  push Not at hnot
  obtain ⟨H₁, hH₁_mem, hH₁_sub, -⟩ := hnot P₀ hP₀
  obtain ⟨L₀, hL₀0, hL₀1, rfl⟩ := mem_projHyperplaneFinset_iff.mp hH₁_mem
  obtain ⟨A, G', hG'_mem, _, hevalG, hcard_G', hsub_iff, _⟩ :=
    exists_projReduce_mapAffinePoly (mem_projReducedSubmodule_iff.mp hG).1 hL₀0 hL₀1
  have hG'_ne : G' ≠ 0 := fun h0 ↦ hG0 <|
    (codeword_eq_zero_iff_of_mem_projReducedSubmodule hG).mp <| funext fun P ↦ by
      rw [Pi.zero_apply, codeword_apply, ← hevalG (normRep P), h0, map_zero]
  obtain ⟨-, -, -, -, -, _, hf_deg⟩ :=
    dvd_of_projZeroFinset_X_last_subset hd hG'_mem hG'_ne (hsub_iff.mp hH₁_sub)
  let f := dehomogenize (Fin.last m) G'
  have hf_wt :
      hammingNorm (evalFuncLinearMap F m f) = ReedMuller.minDistFormula (Fintype.card F) m t s := by
    have hpart : #(univ.filter fun y : Fin m → F ↦ eval y f = 0) +
        hammingNorm (evalFuncLinearMap F m f) = Fintype.card F ^ m := by
      have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin m → F)))
        (fun y : Fin m → F ↦ eval y f = 0)
      simpa [hammingNorm, evalFuncLinearMap_apply] using hsum
    have hsplit := card_filter_add_card_filter_not (s := projZeroFinset G')
      (· ∈ projZeroFinset (X (Fin.last m) : MvP F (m + 1)))
    rw [filter_mem_eq_inter, inter_eq_right.mpr (hsub_iff.mp hH₁_sub), card_X_last,
      show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega,
      card_filter_notMem_X_last (mem_projReducedSubmodule_iff.mp hG'_mem).1,
      card_affZeroFinset_eq] at hsplit
    dsimp only [f] at hpart ⊢; omega
  have hf_ne : evalFuncLinearMap F m f ≠ 0 :=
    hammingNorm_pos_iff.mp (hf_wt.symm ▸ minDistFormula_pos (by omega : s < Fintype.card F))
  obtain ⟨g, hg_dgm, hg_eq⟩ := exists_isDgmMinWeightPoly_of_hammingNorm_eq (by omega) hd_eq hs
    (eval_mem_reedMullerCode_of_totalDegree_le F hf_deg) hf_ne hf_wt
  obtain ⟨ω₀, ℓ, ℓ_ex, ω, hω₀, hdeg, -, hlin, rfl⟩ := isDgmMinWeightPoly_iff.mp hg_dgm
  have hlin_i : ∀ i : Fin t, linearPart (ℓ i) ≠ 0 := fun i ↦ by
    by_cases hs0 : s = 0
    · simp only [hs0, ↓reduceIte] at hlin; exact hlin.ne_zero i
    · simp only [hs0, ↓reduceIte] at hlin
      simpa using (hlin.2.comp Fin.castSucc (Fin.castSucc_injective _)).ne_zero i
  have hlin_ex : s ≠ 0 → ℓ_ex.totalDegree ≤ 1 ∧ linearPart ℓ_ex ≠ 0 := fun hs0 ↦ by
    simp only [hs0, ↓reduceIte] at hlin
    exact ⟨hlin.1, by simpa using hlin.2.ne_zero (Fin.last t)⟩
  let S_i : Finset (MvP F (m + 1)) :=
    ((univ : Finset (Fin t)) ×ˢ (univ.erase (0 : F))).image fun ia ↦ homog1 (ℓ ia.1 - C ia.2)
  let S_j : Finset (MvP F (m + 1)) :=
    (univ : Finset (Fin s)).image fun j ↦ homog1 (ℓ_ex - C (ω j))
  let S' : Finset (MvP F (m + 1)) := insert (X (Fin.last m)) (S_i ∪ S_j)
  let S : Finset (Finset (PP F m)) :=
    (S'.image (mapAffinePoly A.symm.toLinearMap 0)).image projZeroFinset
  have hS'_prop : ∀ L' ∈ S', L' ≠ 0 ∧ L'.IsHomogeneous 1 := by
    intro L' hL'
    rcases mem_insert.mp hL' with rfl | hL'
    · exact ⟨X_ne_zero _, isHomogeneous_X F _⟩
    · rcases mem_union.mp hL' with hL' | hL'
      · obtain ⟨⟨i, a⟩, -, rfl⟩ := mem_image.mp hL'
        exact ⟨homog1_ne_zero (by simpa using hlin_i i), isHomogeneous_homog1 _⟩
      · obtain ⟨j, -, rfl⟩ := mem_image.mp hL'
        exact ⟨homog1_ne_zero (by simpa using (hlin_ex j.pos.ne').2), isHomogeneous_homog1 _⟩
  have hS_sub : S ⊆ projHyperplaneFinset F m := by
    intro H hH; obtain ⟨L, hL, rfl⟩ := mem_image.mp hH
    obtain ⟨L', hL', rfl⟩ := mem_image.mp hL; obtain ⟨hL'0, hL'1⟩ := hS'_prop L' hL'
    refine mem_projHyperplaneFinset_iff.mpr ⟨_, fun h0 ↦ hL'0 ?_,
      isHomogeneous_mapAffinePoly_zero _ hL'1, rfl⟩
    have h1 := congrArg (mapAffinePoly A.toLinearMap 0) h0
    rw [map_zero, show A.toLinearMap = A.symm.symm.toLinearMap from rfl,
      mapAffinePoly_symm_cancel A.symm] at h1
    exact h1
  have hS_pos : 1 ≤ #S := card_pos.mpr ⟨_, mem_image_of_mem _
    (mem_image_of_mem _ (mem_insert_self _ _))⟩
  have hS_le : #S ≤ d := by
    have hSi : #S_i ≤ t * (Fintype.card F - 1) := card_image_le.trans_eq (by
      rw [card_product, card_univ, Fintype.card_fin, card_erase_of_mem (mem_univ _), card_univ])
    have hSj : #S_j ≤ s := card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin])
    have hS' : #S' ≤ #(S_i ∪ S_j) + 1 := card_insert_le _ _
    have hSu : #(S_i ∪ S_j) ≤ t * (Fintype.card F - 1) + s :=
      (card_union_le _ _).trans (Nat.add_le_add hSi hSj)
    have hSc : #S ≤ #S' := card_image_le.trans card_image_le
    omega
  have hmem_G' : ∀ P' : PP F m, P' ∈ projZeroFinset G' ↔ ∃ L' ∈ S', P' ∈ projZeroFinset L' := by
    intro P'
    by_cases hPX : P' ∈ projZeroFinset (X (Fin.last m) : MvP F (m + 1))
    · exact ⟨fun _ ↦ ⟨X (Fin.last m), mem_insert_self _ _, hPX⟩,
        fun _ ↦ (hsub_iff.mp hH₁_sub) hPX⟩
    · let y : Fin m → F := fun k ↦ normRep P' k.castSucc
      have hins : (Fin.last m).insertNth 1 y = normRep P' :=
        funext (Fin.lastCases (by simp [normRep_last_notMem_X_last hPX]) fun _ ↦ by simp [y])
      have hev_f : P' ∈ projZeroFinset G' ↔ eval y f = 0 := by
        rw [mem_projZeroFinset_iff_eval_normRep (mem_projReducedSubmodule_iff.mp hG'_mem).1,
          ← hins, ← eval_dehomogenize]
      have hfg : eval y f = eval y (dgmPoly (Fintype.card F) ω₀ ℓ ℓ_ex ω) := by
        rw [← evalFuncLinearMap_apply, ← evalFuncLinearMap_apply, hg_eq]
      rw [hev_f, hfg, eval_dgmPoly, mul_eq_zero, mul_eq_zero, or_iff_right hω₀,
        prod_eq_zero_iff, prod_eq_zero_iff]
      constructor
      · rintro (⟨i, -, hi⟩ | ⟨j, -, hj⟩)
        · have hu1 : eval y (ℓ i) ^ (Fintype.card F - 1) = 1 := (sub_eq_zero.mp hi).symm
          have hu0 : eval y (ℓ i) ≠ 0 := fun h0 ↦ by
            rw [h0, zero_pow (by omega : Fintype.card F - 1 ≠ 0)] at hu1; exact zero_ne_one hu1
          refine ⟨homog1 (ℓ i - C (eval y (ℓ i))), mem_insert_of_mem (mem_union_left _
            (mem_image.mpr ⟨(i, eval y (ℓ i)), mem_product.mpr ⟨mem_univ i,
              mem_erase.mpr ⟨hu0, mem_univ _⟩⟩, rfl⟩)), ?_⟩
          rw [mem_projZeroFinset_iff_eval_normRep (isHomogeneous_homog1 _), ← hins,
            eval_homog1_insertNth ((totalDegree_sub _ _).trans (max_le (hdeg i) (by simp)))]
          simp
        · refine ⟨homog1 (ℓ_ex - C (ω j)), mem_insert_of_mem (mem_union_right _
            (mem_image.mpr ⟨j, mem_univ j, rfl⟩)), ?_⟩
          rw [mem_projZeroFinset_iff_eval_normRep (isHomogeneous_homog1 _), ← hins,
            eval_homog1_insertNth ((totalDegree_sub _ _).trans
              (max_le (hlin_ex j.pos.ne').1 (by simp)))]
          simpa using hj
      · rintro ⟨L', hL', hPL'⟩
        rcases mem_insert.mp hL' with rfl | hL'
        · exact absurd hPL' hPX
        · rcases mem_union.mp hL' with hL' | hL'
          · obtain ⟨⟨i, a⟩, hia, rfl⟩ := mem_image.mp hL'
            have ha0 : a ≠ 0 := (mem_erase.mp (mem_product.mp hia).2).1
            rw [mem_projZeroFinset_iff_eval_normRep (isHomogeneous_homog1 _), ← hins,
              eval_homog1_insertNth ((totalDegree_sub _ _).trans (max_le (hdeg i) (by simp))),
              eval_sub, eval_C, sub_eq_zero] at hPL'
            left; refine ⟨i, mem_univ i, ?_⟩
            rw [hPL', FiniteField.pow_card_sub_one_eq_one a ha0, sub_self]
          · obtain ⟨j, -, rfl⟩ := mem_image.mp hL'
            rw [mem_projZeroFinset_iff_eval_normRep (isHomogeneous_homog1 _), ← hins,
              eval_homog1_insertNth ((totalDegree_sub _ _).trans
                (max_le (hlin_ex j.pos.ne').1 (by simp))), eval_sub, eval_C] at hPL'
            right; exact ⟨j, mem_univ j, hPL'⟩
  refine ⟨S, hS_sub, hS_pos, hS_le, Finset.ext fun P ↦ ?_⟩
  induction P using Projectivization.ind with | h v hv =>
  have hw : A.symm v ≠ 0 := fun h0 ↦ hv (A.symm.injective (h0.trans (map_zero A.symm).symm))
  have hPG : Projectivization.mk F v hv ∈ projZeroFinset G ↔
      Projectivization.mk F (A.symm v) hw ∈ projZeroFinset G' := by
    rw [mem_projZeroFinset_mk_iff (mem_projReducedSubmodule_iff.mp hG).1 hv,
      mem_projZeroFinset_mk_iff (mem_projReducedSubmodule_iff.mp hG'_mem).1 hw, hevalG v]
  rw [hPG, hmem_G']; simp only [S, mem_biUnion, mem_image, id_eq, exists_exists_and_eq_and]
  refine exists_congr fun L' ↦ and_congr_right fun hL' ↦ ?_
  have hL'1 := (hS'_prop L' hL').2
  rw [mem_projZeroFinset_mk_iff hL'1 hw,
    mem_projZeroFinset_mk_iff (isHomogeneous_mapAffinePoly_zero _ hL'1) hv,
    eval_mapAffinePoly, add_zero, LinearEquiv.coe_coe]
/-- **Theorem 3.2 equality characterization (indexed hyperplanes)**: when $1 \le d \le m(q - 1)$
and $|V(G)|$ attains (3.1), $V(G)$ is a union of $1 \le r \le d$ distinct hyperplanes
$V(L_0), \dots, V(L_{r-1})$. -/
theorem exists_hyperplanes_of_card_projZeroFinset_eq {F : Type*} [Field F] [Fintype F]
    {m d t s : ℕ} (hd : 1 ≤ d)
    (hd_le : d ≤ m * (Fintype.card F - 1)) (hd_eq : d - 1 = t * (Fintype.card F - 1) + s)
    (hs : s < Fintype.card F - 1) {G : MvPolynomial (Fin (m + 1)) F}
    (hG : G ∈ projReducedSubmodule F d m) (hG0 : G ≠ 0)
    (hcard : #(projZeroFinset G) =
      projCard (Fintype.card F) (m : ℤ) - ReedMuller.minDistFormula (Fintype.card F) m t s) :
    ∃ (r : ℕ) (L : Fin r → MvPolynomial (Fin (m + 1)) F),
      1 ≤ r ∧ r ≤ d ∧ (∀ i, (L i).IsHomogeneous 1 ∧ L i ≠ 0) ∧
        Function.Injective (fun i ↦ projZeroFinset (L i)) ∧
        projZeroFinset G = by classical exact Finset.univ.biUnion (fun i ↦ projZeroFinset (L i)) :=
  by
  classical
  obtain ⟨S, hS_sub, hS_pos, hS_le, hS_eq⟩ :=
    exists_hyperplaneFinset_of_card_projZeroFinset_eq hd hd_le hd_eq hs hG hG0 hcard
  let e : Fin #S ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hL : ∀ i : Fin #S, ∃ L : MvP F (m + 1),
      L ≠ 0 ∧ L.IsHomogeneous 1 ∧ (e i).1 = projZeroFinset L :=
    fun i ↦ mem_projHyperplaneFinset_iff.mp (hS_sub (e i).2)
  choose L hL0 hL1 hLe using hL
  refine ⟨#S, L, hS_pos, hS_le, fun i ↦ ⟨hL1 i, hL0 i⟩, fun i j hij ↦ e.injective
    (Subtype.ext ((hLe i).trans (hij.trans (hLe j).symm))), hS_eq.trans ?_⟩
  ext P; simp only [mem_biUnion, id_eq, mem_univ, true_and]
  exact ⟨fun ⟨H, hHS, hPH⟩ ↦ ⟨e.symm ⟨H, hHS⟩, by
    simpa [← hLe (e.symm ⟨H, hHS⟩)] using hPH⟩, fun ⟨i, hPi⟩ ↦ ⟨(e i).1, (e i).2,
    (hLe i).symm ▸ hPi⟩⟩
/-- **Theorem 3.2 (`maxzero`)**: $|V(G)| \le p_m - \lceil (q - s) q^{m - t - 1} \rceil$, and when
$1 \le d \le m(q - 1)$ and equality holds, $V(G)$ is a union of $1 \le r \le d$ distinct
hyperplanes. -/
theorem projZeroFinset_card_le_and_eq_union_hyperplanes {F : Type*} [Field F] [Fintype F]
    {m d t s : ℕ} (hd : 1 ≤ d)
    (hd_eq : d - 1 = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1)
    {G : MvPolynomial (Fin (m + 1)) F} (hG : G ∈ projReducedSubmodule F d m) (hG0 : G ≠ 0) :
    #(projZeroFinset G) ≤ projCard (Fintype.card F) (m : ℤ) -
        Nat.ceil (((Fintype.card F : ℚ) - s) * (Fintype.card F : ℚ) ^ ((m : ℤ) - t - 1)) ∧
      (d ≤ m * (Fintype.card F - 1) →
        #(projZeroFinset G) = projCard (Fintype.card F) (m : ℤ) -
          Nat.ceil (((Fintype.card F : ℚ) - s) * (Fintype.card F : ℚ) ^ ((m : ℤ) - t - 1)) →
        ∃ (r : ℕ) (L : Fin r → MvPolynomial (Fin (m + 1)) F),
          1 ≤ r ∧ r ≤ d ∧ (∀ i, (L i).IsHomogeneous 1 ∧ L i ≠ 0) ∧
            Function.Injective (fun i ↦ projZeroFinset (L i)) ∧
            projZeroFinset G =
              by classical exact Finset.univ.biUnion (fun i ↦ projZeroFinset (L i))) := by
  refine ⟨card_projZeroFinset_le_ceil hd hd_eq hs hG hG0, fun hd_le heq ↦ ?_⟩
  rw [ceil_sub_mul_pow_eq_minDistFormula Fintype.one_lt_card (by omega : s < Fintype.card F)]
    at heq
  exact exists_hyperplanes_of_card_projZeroFinset_eq hd hd_le hd_eq hs hG hG0 heq

/-! ### 4. Corollary 3.3 minimum distance and minimum-weight codeword -/

/-- Explicit minimum-weight homogeneous polynomial (Corollary 3.3, (3.2)). -/
noncomputable def projMinWeightPoly (F : Type*) [Field F] [Fintype F] {m : ℕ}
    (t : ℕ) (ht : t ≤ m) {s : ℕ} (ω : Fin s → F) : MvPolynomial (Fin (m + 1)) F :=
  let q := Fintype.card F; let xt : MvPolynomial (Fin (m + 1)) F := X ⟨t, Nat.lt_succ_of_le ht⟩
  let xt1 : MvPolynomial (Fin (m + 1)) F := X ⟨min (t + 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩
  xt * (∏ i : Fin t, ((X ⟨i.1, Nat.lt_succ_of_le (i.2.le.trans ht)⟩ :
    MvPolynomial (Fin (m + 1)) F) ^ (q - 1) - xt ^ (q - 1))) * (∏ j : Fin s, (xt1 - C (ω j) * xt))
/-- Unfolding equation for `projMinWeightPoly`. -/
theorem projMinWeightPoly_def (F : Type*) [Field F] [Fintype F] {m : ℕ}
    (t : ℕ) (ht : t ≤ m) {s : ℕ} (ω : Fin s → F) : projMinWeightPoly F t ht ω =
      let q := Fintype.card F; let xt : MvPolynomial (Fin (m + 1)) F := X ⟨t, Nat.lt_succ_of_le ht⟩
      let xt1 : MvPolynomial (Fin (m + 1)) F :=
        X ⟨min (t + 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩
      xt * (∏ i : Fin t, ((X ⟨i.1, Nat.lt_succ_of_le (i.2.le.trans ht)⟩ :
        MvPolynomial (Fin (m + 1)) F) ^ (q - 1) - xt ^ (q - 1))) *
        (∏ j : Fin s, (xt1 - C (ω j) * xt)) := by rfl
/-- `projMinWeightPoly F t ht ω` is homogeneous of degree $t(q - 1) + s + 1$. -/
theorem isHomogeneous_projMinWeightPoly (F : Type*) [Field F] [Fintype F] {m : ℕ}
    (t : ℕ) (ht : t ≤ m) {s : ℕ} (ω : Fin s → F) :
    (projMinWeightPoly F t ht ω).IsHomogeneous (t * (Fintype.card F - 1) + s + 1) := by
  set q := Fintype.card F; let xt : MvP F (m + 1) := X ⟨t, Nat.lt_succ_of_le ht⟩
  have h2 : (∏ i : Fin t, ((X ⟨i.1, Nat.lt_succ_of_le (i.2.le.trans ht)⟩ : MvP F (m + 1)) ^
      (q - 1) - xt ^ (q - 1))).IsHomogeneous (t * (q - 1)) := by
    simpa using IsHomogeneous.prod univ (fun i : Fin t ↦ (X ⟨i.1, Nat.lt_succ_of_le
      (i.2.le.trans ht)⟩ : MvP F (m + 1)) ^ (q - 1) - xt ^ (q - 1)) (fun _ ↦ q - 1) fun _ _ ↦
      (isHomogeneous_X_pow _ _).sub (isHomogeneous_X_pow _ _)
  let xt1 : MvP F (m + 1) := X ⟨min (t + 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have h3 : (∏ j : Fin s, (xt1 - C (ω j) * xt)).IsHomogeneous s := by
    simpa using IsHomogeneous.prod univ (fun j : Fin s ↦ xt1 - C (ω j) * xt) (fun _ ↦ 1)
      fun _ _ ↦ (isHomogeneous_X F _).sub (isHomogeneous_C_mul_X _ _)
  rw [projMinWeightPoly_def, show t * (q - 1) + s + 1 = 1 + t * (q - 1) + s by ring]
  exact ((isHomogeneous_X F _).mul h2).mul h3
/-- Exact Hamming weight of `codeword F (projMinWeightPoly F t ht ω)` for injective $\omega$. -/
theorem hammingNorm_codeword_projMinWeightPoly (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m t s : ℕ} (ht : t ≤ m) (hs_lt : s = 0 ∨ t < m) {ω : Fin s → F} (hω : Function.Injective ω) :
    hammingNorm (codeword F (projMinWeightPoly F t ht ω)) =
      ReedMuller.minDistFormula (Fintype.card F) m t s := by
  classical
  set q := Fintype.card F; have hq : 2 ≤ q := Fintype.one_lt_card
  let G := projMinWeightPoly F t ht ω; have hG_hom := isHomogeneous_projMinWeightPoly F t ht ω
  let i0 : Fin (m + 1) := ⟨t, Nat.lt_succ_of_le ht⟩
  let i1 : Fin (m + 1) := ⟨min (t + 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hev : ∀ v (hv : v ≠ 0), Projectivization.mk F v hv ∈ codewordSupport (codeword F G) ↔
      eval v G ≠ 0 := fun v hv ↦ by rw [mem_codewordSupport_iff, ne_eq,
    ← mem_projZeroFinset_iff_codeword_eq_zero hG_hom, mem_projZeroFinset_mk_iff hG_hom hv]
  have hGe : ∀ v : Fin (m + 1) → F, eval v G ≠ 0 ↔ v i0 ≠ 0 ∧ (∀ i : Fin t, v ⟨i.1,
      Nat.lt_succ_of_le (i.2.le.trans ht)⟩ = 0) ∧ ∀ j : Fin s, v i1 - ω j * v i0 ≠ 0 := fun v ↦ by
    simp only [G, projMinWeightPoly, map_mul, map_prod, eval_X, eval_C, map_sub, map_pow,
      mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, true_implies]
    refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun i ↦ ?_, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, fun i ↦ ?_⟩, h3⟩⟩
    · by_contra hx; have := h2 i
      rw [FiniteField.pow_card_sub_one_eq_one _ h1, FiniteField.pow_card_sub_one_eq_one _ hx]
        at this; exact this (by ring)
    · rw [h2 i, zero_pow (by omega), zero_sub, neg_ne_zero]; exact pow_ne_zero _ h1
  rw [← card_codewordSupport_eq_hammingNorm]; rcases eq_or_lt_of_le ht with rfl | htm
  · obtain rfl := hs_lt.resolve_right (lt_irrefl _); rw [minDistFormula_of_le le_rfl]
    let v₀ : Fin (t + 1) → F := Pi.single (Fin.last t) 1
    have hv₀ : v₀ ≠ 0 := Function.ne_iff.mpr ⟨Fin.last t, by simp [v₀]⟩
    rw [show codewordSupport (codeword F G) = {Projectivization.mk F v₀ hv₀} from Finset.ext
      fun P ↦ ⟨fun hP ↦ by
        obtain ⟨_, hz, -⟩ := (hGe P.rep).mp ((hev _ P.rep_ne_zero).mp (by
          simpa [P.mk_rep] using hP))
        rw [mem_singleton, ← P.mk_rep, mk_eq_mk_iff']
        exact ⟨P.rep (Fin.last t), funext (Fin.lastCases (by simp [v₀, smul_eq_mul]) fun i ↦ by
          simp [v₀, show P.rep i.castSucc = 0 from hz i, smul_eq_mul])⟩,
      fun h ↦ (mem_singleton.mp h) ▸ (hev v₀ hv₀).mpr ((hGe v₀).mpr ⟨by
        rw [show i0 = Fin.last t from rfl]; simp [v₀],
        fun i ↦ Pi.single_eq_of_ne (Fin.ne_of_lt i.2) 1, fun j ↦ j.elim0⟩)⟩, card_singleton]
  · rw [minDistFormula_of_lt htm]
    have hi1 : i1 = ⟨t + 1, by omega⟩ := Fin.ext (by simp [i1, min_eq_left (by omega : t + 1 ≤ m)])
    let vec (u : F) (z : Fin (m - t - 1) → F) (r : Fin (m + 1)) : F := if h1 : r.1 < t then 0
      else if h2 : r.1 = t then 1 else if h3 : r.1 = t + 1 then u else z ⟨r.1 - (t + 2), by omega⟩
    have hvi0 : ∀ u z, vec u z i0 = 1 := fun u z ↦ by simp [vec, i0]
    have hvi1 : ∀ u z, vec u z i1 = u := fun u z ↦ by simp [vec, hi1]
    have hvne : ∀ u z, vec u z ≠ 0 := fun u z h ↦ one_ne_zero (α := F) (hvi0 u z ▸ congr_fun h i0)
    have hcard : #(codewordSupport (codeword F G)) =
        #((univ.image ω)ᶜ ×ˢ (univ : Finset (Fin (m - t - 1) → F))) := by
      symm; refine card_bij (fun uz _ ↦ Projectivization.mk F (vec uz.1 uz.2) (hvne uz.1 uz.2))
        (fun ⟨u, z⟩ huz ↦ (hev _ _).mpr ((hGe _).mpr ⟨by simp [hvi0], fun i ↦ by simp [vec, i.2],
          fun j ↦ by rw [hvi1, hvi0, mul_one, sub_ne_zero]; exact fun h ↦ (mem_compl.mp
            (mem_product.mp huz).1) (mem_image.mpr ⟨j, mem_univ j, h.symm⟩)⟩))
        (fun _ _ _ _ heq ↦ by
          obtain ⟨c, hc⟩ := (mk_eq_mk_iff' F _ _ _ _).mp heq
          rw [show c = 1 by simpa [hvi0] using congr_fun hc i0, one_smul] at hc
          exact Prod.ext (by simpa [hvi1] using (congr_fun hc i1).symm) (funext fun k ↦ by
            simpa [vec, show ¬ t + 2 + k.1 < t by omega, show ¬ t + 2 + k.1 = t by omega,
              show ¬ t + 2 + k.1 = t + 1 by omega, show t + 2 + k.1 - (t + 2) = k.1 by omega] using
              (congr_fun hc ⟨t + 2 + k.1, by omega⟩).symm))
        fun P hP ↦ by
          obtain ⟨hpt, hz, hj⟩ := (hGe P.rep).mp ((hev _ P.rep_ne_zero).mp
            (by simpa [P.mk_rep] using hP))
          refine ⟨((P.rep i0)⁻¹ * P.rep i1, fun k ↦ (P.rep i0)⁻¹ * P.rep ⟨t + 2 + k.1, by omega⟩),
            mem_product.mpr ⟨mem_compl.mpr ?_, mem_univ _⟩, ?_⟩
          · rw [mem_image]; rintro ⟨j, -, hje⟩; exact hj j (sub_eq_zero.mpr <| by
              rw [hje, mul_assoc, mul_comm (P.rep i1), ← mul_assoc, inv_mul_cancel₀ hpt, one_mul])
          · conv_rhs => rw [← P.mk_rep]
            refine (mk_eq_mk_iff' F _ _ _ _).mpr ⟨(P.rep i0)⁻¹, funext fun r ↦ ?_⟩
            dsimp only [vec]; split_ifs with h1 h2 h3
            · simp [hz ⟨r.1, h1⟩]
            · rw [show r = i0 from Fin.ext h2]; simp [inv_mul_cancel₀ hpt]
            · rw [show r = i1 from Fin.ext (by simp [hi1, h3])]; simp
            · simpa [smul_eq_mul] using
                congrArg ((P.rep i0)⁻¹ * P.rep ·) (Fin.ext (by dsimp; omega))
    rw [hcard, card_product, card_compl, card_image_of_injective _ hω, card_univ, card_univ,
      Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]
private lemma minWeightPoly_mem_and_norm (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m d t s : ℕ} (hd : 1 ≤ d) (hd_le : d ≤ m * (Fintype.card F - 1) + 1)
    (hd_eq : d - 1 = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1)
    (ht : t ≤ m) {ω : Fin s → F} (hω : Function.Injective ω) :
    codeword F (projMinWeightPoly F t ht ω) ∈ projectiveReedMullerCode F d m ∧
      codeword F (projMinWeightPoly F t ht ω) ≠ 0 ∧ hammingNorm
        (codeword F (projMinWeightPoly F t ht ω)) = ReedMuller.minDistFormula (Fintype.card F) m t s
    := by
  have hq2 := Fintype.one_lt_card (α := F); have hwt := hammingNorm_codeword_projMinWeightPoly F ht
    (ht.eq_or_lt.elim (fun h ↦ by subst h; left; omega) Or.inr) hω
  exact ⟨codeword_mem_projectiveReedMullerCode ((show t * (Fintype.card F - 1) + s + 1 = d by
    omega) ▸ isHomogeneous_projMinWeightPoly F t ht ω), hammingNorm_pos_iff.mp (hwt.symm ▸
    minDistFormula_pos (by omega)), hwt⟩
/-- **Corollary 3.3 (`minDistFormula` form)**:
$d(\mathsf{PRM}_q(d, m)) = \mathrm{minDistFormula}(q, m, t, s)$. -/
theorem hammingMinDist_projectiveReedMullerCode_eq_minDistFormula (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {m d t s : ℕ} (hd : 1 ≤ d) (hd_le : d ≤ m * (Fintype.card F - 1) + 1)
    (hd_eq : d - 1 = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1) :
    (projectiveReedMullerCode F d m : Set (ℙ F (Fin (m + 1) → F) → F)).hammingMinDist =
      ReedMuller.minDistFormula (Fintype.card F) m t s := by
  set q := Fintype.card F; have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hne : (projectiveReedMullerCode F d m).toAddSubgroup ≠ ⊥ := fun h ↦
    projectiveReedMullerCode_ne_bot F d m (Submodule.ext fun x ↦ SetLike.ext_iff.mp h x)
  have hge : minDistFormula q m t s ≤
      (projectiveReedMullerCode F d m : Set (PP F m → F)).hammingMinDist := by
    refine (Set.le_hammingMinDist_iff_hammingNorm (E := (projectiveReedMullerCode F d
      m).toAddSubgroup) hne).mpr fun c hc hc0 ↦ ?_
    let G := ((projReducedEvalEquiv F d m).symm ⟨c, hc⟩).1
    have hGm := ((projReducedEvalEquiv F d m).symm ⟨c, hc⟩).2
    have hcw : codeword F G = c := codeword_projReducedEvalEquiv_symm F d m ⟨c, hc⟩
    have hzl := card_projZeroFinset_le hd hd_eq hs hGm fun h0 ↦ hc0 (by
      dsimp [G] at hcw; rw [← hcw, h0, codeword_zero])
    have hsm := card_projZeroFinset_add_hammingNorm (mem_projReducedSubmodule_iff.mp hGm).1
    have hMl : minDistFormula q m t s ≤ projCard q (m : ℤ) := by
      rcases lt_or_ge t m with htm | hmt
      · exact (minDistFormula_le_pow (by omega) htm).trans (by
          rw [projCard_natCast]
          exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self m)))
      · rw [minDistFormula_of_le hmt]; exact projCard_pos q m
    rw [hcw] at hsm; dsimp [q] at *; omega
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset F)) (by rw [card_univ]; omega :
    s ≤ #(univ : Finset F))
  let eA := (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans hA)).symm
  obtain ⟨hmem, hne0, hwt⟩ := minWeightPoly_mem_and_norm F hd hd_le hd_eq hs
    (t_le_of_d_le hq2 hd_eq hd_le) (Subtype.coe_injective.comp eA.injective)
  exact le_antisymm (hwt ▸ Set.hammingMinDist_le_hammingNorm
    (projectiveReedMullerCode F d m).zero_mem hmem hne0) hge
/-- **Corollary 3.3 (Rational form)**: $d(\mathsf{PRM}_q(d, m)) = (q - s) q^{m - t - 1}$. -/
theorem hammingMinDist_projectiveReedMullerCode (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m d t s : ℕ} (hd : 1 ≤ d) (hd_le : d ≤ m * (Fintype.card F - 1) + 1)
    (hd_eq : d - 1 = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1) :
    ((projectiveReedMullerCode F d m : Set (ℙ F (Fin (m + 1) → F) → F)).hammingMinDist : ℚ) =
      ((Fintype.card F : ℚ) - s) * (Fintype.card F : ℚ) ^ ((m : ℤ) - t - 1) := by
  set q := Fintype.card F; have hq2 : 2 ≤ q := Fintype.one_lt_card
  rw [hammingMinDist_projectiveReedMullerCode_eq_minDistFormula F hd hd_le hd_eq hs]
  rcases eq_or_lt_of_le (t_le_of_d_le hq2 hd_eq hd_le) with rfl | htm
  · obtain rfl : s = 0 := by dsimp [q] at hd_eq hd_le; omega
    rw [minDistFormula_of_le le_rfl, show (t : ℤ) - t - 1 = (-1 : ℤ) by omega, zpow_neg_one]
    simp [show (q : ℚ) ≠ 0 from by exact_mod_cast (by omega : q ≠ 0)]
  · rw [minDistFormula_of_lt htm, show (m : ℤ) - t - 1 = ((m - t - 1 : ℕ) : ℤ) by omega,
      zpow_natCast]; dsimp [q]; push_cast [Nat.cast_sub (by omega : s ≤ Fintype.card F)]; rfl
/-- **Corollary 3.3 ($\mathbb{N}$ form)**: $d(\mathsf{PRM}_q(d, m)) = (q - s) q^{m - t - 1}$. -/
theorem hammingMinDist_projectiveReedMullerCode_of_le (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {m d t s : ℕ} (hd : 1 ≤ d) (hd_le : d ≤ m * (Fintype.card F - 1))
    (hd_eq : d - 1 = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1) :
    (projectiveReedMullerCode F d m : Set (ℙ F (Fin (m + 1) → F) → F)).hammingMinDist =
      (Fintype.card F - s) * Fintype.card F ^ (m - t - 1) := by
  have hq2 := Fintype.one_lt_card (α := F); have htm : t < m := by
    by_contra hge; have := Nat.mul_le_mul_right (Fintype.card F - 1) (le_of_not_gt hge); omega
  rw [hammingMinDist_projectiveReedMullerCode_eq_minDistFormula F hd (by omega) hd_eq hs,
    minDistFormula_of_lt htm]
/-- **Corollary 3.3 attainment**: `codeword F (projMinWeightPoly F t ht ω)` has minimum weight. -/
theorem hammingNorm_codeword_projMinWeightPoly_eq_hammingMinDist (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {m d t s : ℕ} (hd : 1 ≤ d) (hd_le : d ≤ m * (Fintype.card F - 1) + 1)
    (hd_eq : d - 1 = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1)
    (ht : t ≤ m) {ω : Fin s → F} (hω : Function.Injective ω) :
    codeword F (projMinWeightPoly F t ht ω) ∈ projectiveReedMullerCode F d m ∧
      codeword F (projMinWeightPoly F t ht ω) ≠ 0 ∧ hammingNorm (codeword F (projMinWeightPoly F t
        ht ω)) = (projectiveReedMullerCode F d m : Set (ℙ F (Fin (m + 1) → F) → F)).hammingMinDist
    := by
  obtain ⟨hmem, hne0, hwt⟩ := minWeightPoly_mem_and_norm F hd hd_le hd_eq hs ht hω
  exact ⟨hmem, hne0, hwt.trans
    (hammingMinDist_projectiveReedMullerCode_eq_minDistFormula F hd hd_le hd_eq hs).symm⟩

/-! ### 5. Remark 3.4 hyperplane-avoidance product (Sørensen proof fix) -/

/-- For distinct $P \ne Q$, there is a nonzero linear form $L$ with $P \in V(L)$, $Q \notin V(L)$.
-/
theorem exists_linearForm_mem_and_notMem {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {P Q : ℙ F (Fin (m + 1) → F)} (hPQ : P ≠ Q) : ∃ L : MvPolynomial (Fin (m + 1)) F,
      L ≠ 0 ∧ L.IsHomogeneous 1 ∧ P ∈ projZeroFinset L ∧ Q ∉ projZeroFinset L := by
  have hco : Q.rep ∉ P.submodule.dualAnnihilator.dualCoannihilator := by
    rw [_root_.Subspace.dualAnnihilator_dualCoannihilator_eq]; exact fun hm ↦ hPQ <|
      (Projectivization.submodule_injective (Submodule.eq_of_le_of_finrank_eq (by
        rw [← Q.mk_rep, submodule_mk, Submodule.span_singleton_le_iff_mem]; exact hm)
        (Q.finrank_submodule.trans P.finrank_submodule.symm))).symm
  rw [Submodule.mem_dualCoannihilator] at hco; push Not at hco; obtain ⟨φ, hφm, hφQ⟩ := hco
  refine ⟨affinePoly φ 0, fun h0 ↦ hφQ (by simp [show φ = 0 by simpa using congrArg linearPart h0]),
    hom1_affine0 φ, by simp [mem_projZeroFinset_iff_eval_normRep (hom1_affine0 φ),
      (Submodule.mem_dualAnnihilator φ).mp hφm (normRep P) (normRep_mem_submodule P)], fun hQ ↦
    hφQ (by rw [mem_projZeroFinset_iff, mem_zeroLocus_iff_eval_rep (fun _ ↦ hom1_affine0 φ)] at hQ
            simpa using hQ ())⟩
/-- **Remark 3.4 (Sørensen proof fix)**: linear forms $G_i$ vanishing at $P_i$ and not at
$P_{e-1}$ satisfy $V(G \prod G_i) = \mathbb{P}^m(F) \setminus \{P_{e-1}\}$. -/
theorem exists_prod_linearForm_projZeroFinset_eq_erase {F : Type*} [Field F] [Fintype F]
    {m d e : ℕ} (he : 1 ≤ e) {G : MvPolynomial (Fin (m + 1)) F} (hG : G.IsHomogeneous d)
    {P : Fin e → ℙ F (Fin (m + 1) → F)} (hP_inj : Function.Injective P)
    (hP_enum : ∀ Q, Q ∉ projZeroFinset G ↔ ∃ i, Q = P i) :
    ∃ L : Fin (e - 1) → MvPolynomial (Fin (m + 1)) F,
      (∀ i, L i ≠ 0 ∧ (L i).IsHomogeneous 1 ∧ P ⟨i.1, by omega⟩ ∈ projZeroFinset (L i) ∧
        P ⟨e - 1, by omega⟩ ∉ projZeroFinset (L i)) ∧
      (G * ∏ i : Fin (e - 1), L i).IsHomogeneous (d + (e - 1)) ∧
      projZeroFinset (G * ∏ i : Fin (e - 1), L i) =
        by classical exact univ.erase (P ⟨e - 1, by omega⟩) := by
  classical
  choose L hL using fun i : Fin (e - 1) ↦ exists_linearForm_mem_and_notMem (P := P ⟨i.1, by
    omega⟩) (Q := P ⟨e - 1, by omega⟩) fun h ↦ by have := Fin.mk.inj (hP_inj h); omega
  have hph : (∏ i : Fin (e - 1), L i).IsHomogeneous (e - 1) := by
    simpa using IsHomogeneous.prod univ L (fun _ ↦ 1) fun i _ ↦ (hL i).2.1
  refine ⟨L, hL, hG.mul hph, Finset.ext fun Q ↦ ?_⟩
  rw [mem_erase, mem_projZeroFinset_iff_eval_normRep (hG.mul hph), map_mul, mul_eq_zero,
    ← mem_projZeroFinset_iff_eval_normRep hG, map_prod, prod_eq_zero_iff]
  refine ⟨fun h ↦ ⟨fun hQe ↦ ?_, mem_univ _⟩, fun ⟨hQ_ne, _⟩ ↦ ?_⟩
  · subst hQe; exact h.elim ((hP_enum _).mpr ⟨⟨e - 1, by omega⟩, rfl⟩)
      fun ⟨i, _, hi0⟩ ↦ (hL i).2.2.2 ((mem_projZeroFinset_iff_eval_normRep (hL i).2.1).mpr hi0)
  · by_cases hQG : Q ∈ projZeroFinset G; · exact Or.inl hQG
    obtain ⟨j, rfl⟩ := (hP_enum Q).mp hQG
    have hj : j.1 < e - 1 := by by_contra; exact hQ_ne (by congr 1; ext; dsimp; omega)
    exact Or.inr ⟨⟨j.1, hj⟩, mem_univ _, (mem_projZeroFinset_iff_eval_normRep
      (hL ⟨j.1, hj⟩).2.1).mp (hL ⟨j.1, hj⟩).2.2.1⟩

end Papers.arxiv_2309_10196

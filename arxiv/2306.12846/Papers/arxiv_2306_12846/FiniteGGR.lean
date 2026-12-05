module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongsheng Hu, "Reflection Representations
   of Coxeter Groups and Homology of Coxeter Graphs", arXiv:2306.12846v2,
   https://arxiv.org/abs/2306.12846v2, DOI: https://doi.org/10.1007/s10468-023-10242-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12846.Defs
public import Papers.arxiv_2306_12846.DihedralFinite
public import PaperLib.Combinatorics.SimpleGraph.IntegralHomology
public import Mathlib.GroupTheory.Coxeter.Basic
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Finite GGR-Data, Associated Coxeter Graphs, and Homology Characters

This module formalizes Subsections 3.1 and 3.2 of Hongsheng Hu, *"Reflection Representations of
Coxeter Groups and Homology of Coxeter Graphs"* (`arXiv:2306.12846`), assuming finite Coxeter
matrix entries `M r t ≠ 0` (`m_{rt} < ∞`):

* Dihedral restriction `dihedralPairHom`, invariant reflection planes `pairSubrepresentation`,
  and Lemma 3.2 classifying each dihedral plane as `rhoK (M r t) k` (`1 ≤ k`, `2 * k ≤ M r t`)
  with the `M r t = 2` splitting remark.
* Canonical parameter structures `FiniteGGRAngle` (recording `(k_{rt})`) and `FiniteGGRCoeff`
  (recording `(k_{rt}, a_r^t)`).
* Construction of `ggrSimpleEnd` and `ggrRep` on `B →₀ ℂ`, Lemma 3.5 showing `ggrRep` is a
  generalized geometric representation, explicit equivalence `rhoKEquivGgrPair` on
  `span{e_r, e_t}` sending `Pi.single 0 1 ↦ a_r^t • e_r` and `Pi.single 1 1 ↦ a_t^r • e_t`, and
  extraction of `FiniteGGRCoeff` from any generalized geometric representation.
* The reduced Coxeter matrix `assocCoxeterMatrix`, associated graph `assocGraph`, quotient
  homomorphism `assocQuotHom`, Remark 3.6(4) factorization through `assocCoxeterMatrix.Group`,
  the multiplicative `1`-cocycle `assocOneCocycle`, the homology character `assocChar`, and the
  `Fin 4` realization of Example 3.7.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_12846

/-! ### Private Dihedral and Linear-Algebra Helpers -/

private lemma funext_fin_two {α : Type*} {f g : Fin 2 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g :=
  funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)

private lemma range_fin_two_pair {α : Type*} (x y : α) : Set.range ![x, y] = {x, y} := by
  ext z
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma dihedral_closure_induction {m : ℕ} (P : DihedralGroup m → Prop)
    (h0 : P (.sr 0)) (h1 : P (.sr 1)) (hone : P 1)
    (hmul : ∀ a b, P a → P b → P (a * b)) (g : DihedralGroup m) : P g := by
  set S := Submonoid.closure
    ({DihedralGroup.sr 0, DihedralGroup.sr 1} : Set (DihedralGroup m))
  have hs0 : DihedralGroup.sr 0 ∈ S := Submonoid.subset_closure (by simp)
  have hs1 : DihedralGroup.sr 1 ∈ S := Submonoid.subset_closure (by simp)
  have hr1 : DihedralGroup.r 1 ∈ S := by
    rw [show (DihedralGroup.r 1 : DihedralGroup m) = .sr 0 * .sr 1 by
      rw [DihedralGroup.sr_mul_sr, sub_zero]]
    exact S.mul_mem hs0 hs1
  have hrn1 : DihedralGroup.r (-1) ∈ S := by
    rw [show (DihedralGroup.r (-1) : DihedralGroup m) = .sr 1 * .sr 0 by
      rw [DihedralGroup.sr_mul_sr, zero_sub]]
    exact S.mul_mem hs1 hs0
  have hrpow : ∀ z : ℤ, DihedralGroup.r (z : ZMod m) ∈ S := fun z ↦ by
    rw [← DihedralGroup.r_one_zpow]
    cases z with
    | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using S.pow_mem hr1 n
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow, DihedralGroup.inv_r]
      exact S.pow_mem hrn1 (n + 1)
  have hg : g ∈ S := by
    cases g with
    | r i => rw [← ZMod.intCast_zmod_cast i]; exact hrpow (ZMod.cast i : ℤ)
    | sr i =>
      rw [show DihedralGroup.sr i = .sr 0 * .r i by rw [DihedralGroup.sr_mul_r, zero_add],
        ← ZMod.intCast_zmod_cast i]
      exact S.mul_mem hs0 (hrpow (ZMod.cast i : ℤ))
  induction hg using Submonoid.closure_induction with
  | mem y hy => rcases hy with rfl | rfl <;> assumption
  | one => exact hone
  | mul a b _ _ ha hb => exact hmul a b ha hb

private lemma isIntertwiningMap_of_sr_zero_sr_one {k : Type*} [CommRing k] {m : ℕ}
    {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k (DihedralGroup m) V} {σ : Representation k (DihedralGroup m) W}
    (f : V →ₗ[k] W) (h0 : f ∘ₗ ρ (.sr 0) = σ (.sr 0) ∘ₗ f)
    (h1 : f ∘ₗ ρ (.sr 1) = σ (.sr 1) ∘ₗ f) (g : DihedralGroup m) :
    f ∘ₗ ρ g = σ g ∘ₗ f := by
  refine dihedral_closure_induction (fun y ↦ f ∘ₗ ρ y = σ y ∘ₗ f) h0 h1
    (by simp [Module.End.one_eq_id]) (fun a b ha hb ↦ ?_) g
  rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    ← LinearMap.comp_assoc, ha, LinearMap.comp_assoc, hb, ← LinearMap.comp_assoc]

private lemma dihedralHom_sr_zero {M : Type*} [Monoid M] {m : ℕ} {s t : M}
    (hs : s * s = 1) (ht : t * t = 1) (hn : (s * t) ^ m = 1) :
    TauCeti.dihedralHom hs ht hn (.sr 0) = s := by
  simp only [TauCeti.dihedralHom_sr_units, ZMod.cast_zero, zpow_zero, Units.val_one, mul_one]

private lemma dihedralHom_sr_one {M : Type*} [Monoid M] {m : ℕ} {s t : M}
    (hs : s * s = 1) (ht : t * t = 1) (hn : (s * t) ^ m = 1) :
    TauCeti.dihedralHom hs ht hn (.sr 1) = t := by
  rw [TauCeti.dihedralHom_sr_units]
  set u : Mˣ := ⟨s, s, hs, hs⟩ * ⟨t, t, ht, ht⟩
  have hu_pow : u ^ m = 1 := Units.ext (by simpa [u] using hn)
  have hu_one : u ^ (ZMod.cast (1 : ZMod m) : ℤ) = u := by
    by_cases hm0 : m = 0
    · subst hm0; simp
    · by_cases hm1 : m = 1
      · subst hm1; have hu1 : u = 1 := by simpa using hu_pow
        rw [hu1, one_zpow]
      · have : NeZero m := ⟨hm0⟩; have : Fact (1 < m) := ⟨by omega⟩
        rw [ZMod.cast_eq_val, ZMod.val_one]; simp
  rw [hu_one]; change s * (s * t) = t; rw [← mul_assoc, hs, one_mul]

private lemma dihedralHom_r_one {M : Type*} [Monoid M] {m : ℕ} {s t : M}
    (hs : s * s = 1) (ht : t * t = 1) (hn : (s * t) ^ m = 1) :
    TauCeti.dihedralHom hs ht hn (.r 1) = s * t := by
  rw [show (DihedralGroup.r 1 : DihedralGroup m) = .sr 0 * .sr 1 by
    rw [DihedralGroup.sr_mul_sr, sub_zero]]
  rw [map_mul, dihedralHom_sr_zero, dihedralHom_sr_one]

/-! ### Dihedral Restriction and Lemma 3.2 -/

section DihedralRestriction

variable {B W V : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [AddCommGroup V] [Module ℂ V]

/-- Canonical homomorphism from `DihedralGroup (M r t)` to `W` sending `.sr 0 ↦ cs.simple r` and
`.sr 1 ↦ cs.simple t`. -/
def dihedralPairHom (r t : B) : DihedralGroup (M r t) →* W :=
  TauCeti.dihedralHom (cs.simple_mul_simple_self r) (cs.simple_mul_simple_self t)
    (cs.simple_mul_simple_pow r t)

@[simp]
theorem dihedralPairHom_sr_zero (r t : B) : dihedralPairHom cs r t (.sr 0) = cs.simple r :=
  dihedralHom_sr_zero _ _ _

@[simp]
theorem dihedralPairHom_sr_one (r t : B) : dihedralPairHom cs r t (.sr 1) = cs.simple t :=
  dihedralHom_sr_one _ _ _

@[simp]
theorem dihedralPairHom_r_one (r t : B) :
    dihedralPairHom cs r t (.r 1) = cs.simple r * cs.simple t :=
  dihedralHom_r_one _ _ _

/-- **Lemma 3.2(1)**: If `u` and `v` are reflection vectors of `cs.simple r` and `cs.simple t`
respectively, then `Submodule.span ℂ {u, v}` is invariant under the dihedral subgroup generated by
`r` and `t`. -/
@[expose] def pairSubrepresentation (ρ : Representation ℂ W V) {r t : B} {u v : V}
    (hu : IsReflectionAt (ρ (cs.simple r)) u) (hv : IsReflectionAt (ρ (cs.simple t)) v) :
    Subrepresentation (ρ.comp (dihedralPairHom cs r t)) where
  toSubmodule := Submodule.span ℂ {u, v}
  apply_mem_toSubmodule g x hx := by
    have hr_mem : ∀ z ∈ Submodule.span ℂ ({u, v} : Set V),
        ρ (cs.simple r) z ∈ Submodule.span ℂ ({u, v} : Set V) := fun z hz ↦ by
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz
      obtain ⟨c, hc⟩ := hu.exists_apply_sub_eq_smul v
      rw [map_add, map_smul, map_smul, hu.apply_self, eq_add_of_sub_eq hc, smul_neg, ← neg_smul]
      refine Submodule.add_mem _ (Submodule.smul_mem _ (-a) (Submodule.subset_span (by simp))) ?_
      exact Submodule.smul_mem _ b (Submodule.add_mem _
        (Submodule.smul_mem _ c (Submodule.subset_span (by simp)))
        (Submodule.subset_span (by simp)))
    have ht_mem : ∀ z ∈ Submodule.span ℂ ({u, v} : Set V),
        ρ (cs.simple t) z ∈ Submodule.span ℂ ({u, v} : Set V) := fun z hz ↦ by
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz
      obtain ⟨c, hc⟩ := hv.exists_apply_sub_eq_smul u
      rw [map_add, map_smul, map_smul, hv.apply_self, eq_add_of_sub_eq hc, smul_neg, ← neg_smul]
      refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ (-b) (Submodule.subset_span (by simp)))
      exact Submodule.smul_mem _ a (Submodule.add_mem _
        (Submodule.smul_mem _ c (Submodule.subset_span (by simp)))
        (Submodule.subset_span (by simp)))
    exact dihedral_closure_induction
      (fun y ↦ ∀ z ∈ Submodule.span ℂ ({u, v} : Set V),
        (ρ.comp (dihedralPairHom cs r t)) y z ∈ Submodule.span ℂ ({u, v} : Set V))
      (fun z hz ↦ by simpa [dihedralPairHom_sr_zero] using hr_mem z hz)
      (fun z hz ↦ by simpa [dihedralPairHom_sr_one] using ht_mem z hz)
      (fun z hz ↦ by simpa using hz)
      (fun a b ha hb z hz ↦ by rw [map_mul, mul_apply_eq_comp]; exact ha _ (hb z hz))
      g x hx

theorem pairSubrepresentation_toSubmodule (ρ : Representation ℂ W V) {r t : B} {u v : V}
    (hu : IsReflectionAt (ρ (cs.simple r)) u) (hv : IsReflectionAt (ρ (cs.simple t)) v) :
    (pairSubrepresentation cs ρ hu hv).toSubmodule = Submodule.span ℂ {u, v} :=
  rfl

@[simp]
theorem mem_pairSubrepresentation (ρ : Representation ℂ W V) {r t : B} {u v : V}
    (hu : IsReflectionAt (ρ (cs.simple r)) u) (hv : IsReflectionAt (ρ (cs.simple t)) v)
    (x : V) :
    x ∈ pairSubrepresentation cs ρ hu hv ↔ x ∈ Submodule.span ℂ {u, v} :=
  Iff.rfl

private lemma not_nonempty_equiv_signRepFin {ρ : Representation ℂ W V} {r t : B} {u v : V}
    (hu : IsReflectionAt (ρ (cs.simple r)) u) (hv : IsReflectionAt (ρ (cs.simple t)) v)
    (hli : LinearIndependent ℂ ![u, v])
    {σ : Subrepresentation (pairSubrepresentation cs ρ hu hv).toRepresentation}
    (hσ : Nonempty (σ.toRepresentation.Equiv (signRepFin (M r t)))) : False := by
  obtain ⟨e⟩ := hσ
  have hw0 : e.symm 1 ≠ 0 := fun hz ↦ one_ne_zero (e.symm.injective (hz.trans (map_zero _).symm))
  set w : V := ((e.symm 1 : (pairSubrepresentation cs ρ hu hv).toSubmodule) : V)
  have hwne : w ≠ 0 := fun h ↦ hw0 (Subtype.ext (Subtype.ext h))
  have hact : ∀ (g : DihedralGroup (M r t)) (s : B),
      dihedralPairHom cs r t g = cs.simple s → signRepFin (M r t) g = -1 →
      ρ (cs.simple s) w = -w := fun g s hg hsign ↦ by
    have h1 := LinearMap.congr_fun (e.symm.toIntertwiningMap.isIntertwining' g) 1
    simp only [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap, hsign,
      LinearMap.neg_apply, one_apply_eq_self] at h1
    have h2 := congrArg (fun x : σ.toSubmodule ↦
      ((x : (pairSubrepresentation cs ρ hu hv).toSubmodule) : V)) h1
    simp only [Subrepresentation.toRepresentation_apply, LinearMap.restrict_apply,
      MonoidHom.comp_apply, hg, map_neg, Submodule.coe_neg] at h2
    exact h2.symm
  have hsr0 := hact (.sr 0) r (dihedralPairHom_sr_zero cs r t) (signRepFin_sr_zero _)
  have hsr1 := hact (.sr 1) t (dihedralPairHom_sr_one cs r t) (signRepFin_sr_one _)
  have hwu : w ∈ Submodule.span ℂ {u} := by
    have hmem := hu.sub_apply_mem_span w
    rw [hsr0, sub_neg_eq_add, ← two_smul ℂ w] at hmem
    simpa using (Submodule.span ℂ {u}).smul_mem (2⁻¹ : ℂ) hmem
  have hwv : w ∈ Submodule.span ℂ {v} := by
    have hmem := hv.sub_apply_mem_span w
    rw [hsr1, sub_neg_eq_add, ← two_smul ℂ w] at hmem
    simpa using (Submodule.span ℂ {v}).smul_mem (2⁻¹ : ℂ) hmem
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hwu
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hwv
  have hf := Fintype.linearIndependent_iff.mp hli ![a, -b] (by
    simp [Fin.sum_univ_two, ha, hb, neg_smul])
  exact hwne (by rw [← ha, show a = 0 from by simpa using hf 0, zero_smul])

private lemma not_both_sr_eq_one {ρ : Representation ℂ W V} {r t : B} {u v : V}
    (hu : IsReflectionAt (ρ (cs.simple r)) u) (hv : IsReflectionAt (ρ (cs.simple t)) v)
    (g : DihedralGroup (M r t)) (hg : g = .sr 0 ∨ g = .sr 1)
    (h1 : (pairSubrepresentation cs ρ hu hv).toRepresentation g = 1) : False := by
  rcases hg with rfl | rfl
  · have hm : u ∈ (pairSubrepresentation cs ρ hu hv).toSubmodule :=
      Submodule.subset_span (by simp)
    have heq := congrArg (fun T ↦ (T ⟨u, hm⟩ : V)) h1
    simp only [Subrepresentation.toRepresentation_apply, LinearMap.restrict_apply,
      MonoidHom.comp_apply, dihedralPairHom_sr_zero, one_apply_eq_self, hu.apply_self] at heq
    have h2 : (2 : ℂ) • u = 0 := by rw [two_smul]; nth_rw 1 [← heq]; exact neg_add_cancel u
    exact hu.ne_zero ((smul_eq_zero_iff_right (two_ne_zero (α := ℂ))).mp h2)
  · have hm : v ∈ (pairSubrepresentation cs ρ hu hv).toSubmodule :=
      Submodule.subset_span (by simp)
    have heq := congrArg (fun T ↦ (T ⟨v, hm⟩ : V)) h1
    simp only [Subrepresentation.toRepresentation_apply, LinearMap.restrict_apply,
      MonoidHom.comp_apply, dihedralPairHom_sr_one, one_apply_eq_self, hv.apply_self] at heq
    have h2 : (2 : ℂ) • v = 0 := by rw [two_smul]; nth_rw 1 [← heq]; exact neg_add_cancel v
    exact hv.ne_zero ((smul_eq_zero_iff_right (two_ne_zero (α := ℂ))).mp h2)

private lemma equiv_prod_one_sr_eq_one {m : ℕ} {V₁ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    {φ : Representation ℂ (DihedralGroup m) V₁}
    {σ₁ σ₂ : Representation ℂ (DihedralGroup m) ℂ}
    (e : φ.Equiv (σ₁.prod σ₂)) (g : DihedralGroup m) (h1 : σ₁ g = 1) (h2 : σ₂ g = 1) :
    φ g = 1 := by
  refine LinearMap.ext fun x ↦ e.toLinearEquiv.injective ?_
  have hi := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) x
  simp only [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap] at hi
  change e.toLinearEquiv ((φ g) x) = ((σ₁.prod σ₂) g) (e.toLinearEquiv x) at hi
  rw [hi, one_apply_eq_self]
  ext <;> simp [Representation.prod, h1, h2]

private lemma pairSubrep_exists_rhoK {ρ : Representation ℂ W V} {r t : B}
    (hrt : r ≠ t) (hm : M r t ≠ 0) {u v : V}
    (hu : IsReflectionAt (ρ (cs.simple r)) u) (hv : IsReflectionAt (ρ (cs.simple t)) v)
    (hli : LinearIndependent ℂ ![u, v]) :
    ∃ (k : ℕ) (hk : 1 ≤ k) (hkm : 2 * k ≤ M r t),
      Nonempty ((pairSubrepresentation cs ρ hu hv).toRepresentation.Equiv
        (rhoK (M r t) k hk hkm)) := by
  set m := M r t
  have hm_ne_one : m ≠ 1 := M.off_diagonal r t hrt
  have hm2 : 2 ≤ m := by omega
  have : NeZero m := ⟨hm⟩
  have : Finite (DihedralGroup m) := inferInstance
  have : NeZero (Nat.card (DihedralGroup m) : ℂ) := ⟨by
    rw [DihedralGroup.nat_card]; exact_mod_cast (by omega : 2 * m ≠ 0)⟩
  set S := pairSubrepresentation cs ρ hu hv
  set φ := S.toRepresentation
  have hspan_eq : Submodule.span ℂ (Set.range ![u, v]) = S.toSubmodule := by
    rw [range_fin_two_pair, pairSubrepresentation_toSubmodule]
  let bS : Module.Basis (Fin 2) ℂ S.toSubmodule :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan_eq)
  have : FiniteDimensional ℂ S.toSubmodule := Module.Finite.of_basis bS
  have hdimS : Module.finrank ℂ S.toSubmodule = 2 := by
    rw [Module.finrank_eq_card_basis bS, Fintype.card_fin]
  have : Nontrivial S.toSubmodule :=
    Module.nontrivial_of_finrank_pos (hdimS ▸ (by decide : 0 < 2))
  obtain ⟨σ₁, _, hσ₁_irr⟩ := Representation.exists_isIrreducible_subrepresentation φ
  obtain ⟨σ₂, hcomp⟩ := exists_isCompl σ₁
  have hsum : Module.finrank ℂ σ₁.toSubmodule + Module.finrank ℂ σ₂.toSubmodule = 2 := by
    rw [← hdimS]
    exact Submodule.finrank_add_eq_of_isCompl (Subrepresentation.isCompl_toSubmodule.mpr hcomp)
  have hpos1 : 0 < Module.finrank ℂ σ₁.toSubmodule := by
    have : Nontrivial σ₁.toSubmodule := hσ₁_irr.nontrivial; exact Module.finrank_pos
  have h12 : Module.finrank ℂ σ₁.toSubmodule = 1 ∨ Module.finrank ℂ σ₁.toSubmodule = 2 := by omega
  rcases h12 with hdim1 | hdim2
  · have hdim2' : Module.finrank ℂ σ₂.toSubmodule = 1 := by omega
    have hσ₂_irr : σ₂.toRepresentation.IsIrreducible :=
      Representation.isIrreducible_of_finrank_eq_one _ hdim2'
    let eprod := Subrepresentation.equivProdOfIsCompl hcomp
    have classify1 : ∀ {σ : Subrepresentation φ}, Module.finrank ℂ σ.toSubmodule = 1 →
        σ.toRepresentation.IsIrreducible →
        Nonempty (σ.toRepresentation.Equiv (trivRepFin m)) ∨
          ∃ hev : Even m,
            Nonempty (σ.toRepresentation.Equiv (signLeftRepFin hev)) ∨
              Nonempty (σ.toRepresentation.Equiv (signRightRepFin hev)) := fun {σ} hdim hirr ↦ by
      have no2 : ∀ {k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m),
          IsEmpty (σ.toRepresentation.Equiv (rhoK m k hk hkm)) := fun hk hkm ↦
        ⟨fun e ↦ by
          have := e.toLinearEquiv.finrank_eq
          rw [hdim, Module.finrank_fin_fun] at this; omega⟩
      rcases Nat.even_or_odd m with hev | hodd
      · rcases isIrreducible_finDihedral_even hm2 hev _ hirr with
            h | h | h | h | ⟨k, hk, hkm, h⟩
        · exact Or.inl h
        · exact False.elim (not_nonempty_equiv_signRepFin cs hu hv hli h)
        · exact Or.inr ⟨hev, Or.inl h⟩
        · exact Or.inr ⟨hev, Or.inr h⟩
        · obtain ⟨e⟩ := h; exact False.elim ((no2 hk hkm.le).false e)
      · rcases isIrreducible_finDihedral_odd hm2 hodd _ hirr with h | h | ⟨k, hk, hkm, h⟩
        · exact Or.inl h
        · exact False.elim (not_nonempty_equiv_signRepFin cs hu hv hli h)
        · obtain ⟨e⟩ := h; exact False.elim ((no2 hk hkm.le).false e)
    have prod_congr : ∀ {τ₁ τ₂ : Representation ℂ (DihedralGroup m) ℂ},
        Nonempty (σ₁.toRepresentation.Equiv τ₁) → Nonempty (σ₂.toRepresentation.Equiv τ₂) →
        Nonempty (φ.Equiv (τ₁.prod τ₂)) := fun ⟨e₁⟩ ⟨e₂⟩ ↦
      ⟨eprod.trans (Representation.Equiv.mk (e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv)
        fun g ↦ LinearMap.ext fun p ↦ by
          ext
          · simpa [Representation.prod] using
              LinearMap.congr_fun (e₁.toIntertwiningMap.isIntertwining' g) p.1
          · simpa [Representation.prod] using
              LinearMap.congr_fun (e₂.toIntertwiningMap.isIntertwining' g) p.2)⟩
    rcases classify1 hdim1 hσ₁_irr with h1 | ⟨hev, h1 | h1⟩ <;>
      rcases classify1 hdim2' hσ₂_irr with h2 | ⟨hev', h2 | h2⟩
    · exact absurd (equiv_prod_one_sr_eq_one (prod_congr h1 h2).some (.sr 0) rfl rfl)
        (not_both_sr_eq_one cs hu hv _ (Or.inl rfl))
    · exact absurd (equiv_prod_one_sr_eq_one (prod_congr h1 h2).some (.sr 1) rfl
        (signLeftRepFin_sr_one hev')) (not_both_sr_eq_one cs hu hv _ (Or.inr rfl))
    · exact absurd (equiv_prod_one_sr_eq_one (prod_congr h1 h2).some (.sr 0) rfl
        (signRightRepFin_sr_zero hev')) (not_both_sr_eq_one cs hu hv _ (Or.inl rfl))
    · exact absurd (equiv_prod_one_sr_eq_one (prod_congr h1 h2).some (.sr 1)
        (signLeftRepFin_sr_one hev) rfl) (not_both_sr_eq_one cs hu hv _ (Or.inr rfl))
    · exact absurd (equiv_prod_one_sr_eq_one (prod_congr h1 h2).some (.sr 1)
        (signLeftRepFin_sr_one hev) (signLeftRepFin_sr_one hev'))
        (not_both_sr_eq_one cs hu hv _ (Or.inr rfl))
    · obtain ⟨e⟩ := prod_congr h1 h2
      have htwomul : 2 * (m / 2) = m := Nat.two_mul_div_two_of_even hev
      exact ⟨m / 2, by omega, htwomul.le,
        ⟨e.trans (rhoKEquivProdOfTwoMulEq hev (by omega) htwomul).symm⟩⟩
    · exact absurd (equiv_prod_one_sr_eq_one (prod_congr h1 h2).some (.sr 0)
        (signRightRepFin_sr_zero hev) rfl) (not_both_sr_eq_one cs hu hv _ (Or.inl rfl))
    · obtain ⟨e⟩ := prod_congr h1 h2
      let swap : ((signRightRepFin hev).prod (signLeftRepFin hev')).Equiv
          ((signLeftRepFin hev).prod (signRightRepFin hev)) :=
        Representation.Equiv.mk (LinearEquiv.prodComm ℂ ℂ ℂ) fun g ↦
          LinearMap.ext fun p ↦ by ext <;> simp [Representation.prod]
      have htwomul : 2 * (m / 2) = m := Nat.two_mul_div_two_of_even hev
      exact ⟨m / 2, by omega, htwomul.le,
        ⟨(e.trans swap).trans (rhoKEquivProdOfTwoMulEq hev (by omega) htwomul).symm⟩⟩
    · exact absurd (equiv_prod_one_sr_eq_one (prod_congr h1 h2).some (.sr 0)
        (signRightRepFin_sr_zero hev) (signRightRepFin_sr_zero hev'))
        (not_both_sr_eq_one cs hu hv _ (Or.inl rfl))
  · have hσ₁_top : σ₁ = ⊤ := Subrepresentation.toSubmodule_injective
      (Submodule.eq_top_of_finrank_eq (hdim2.trans hdimS.symm))
    have eTop : σ₁.toRepresentation.Equiv φ := Representation.Equiv.mk
      ((LinearEquiv.ofEq _ _ (by rw [hσ₁_top, Subrepresentation.toSubmodule_top])).trans
        Submodule.topEquiv)
      fun g ↦ LinearMap.ext fun x ↦ by simp [Subrepresentation.toRepresentation_apply]
    have hφ_irr : φ.IsIrreducible :=
      Representation.isIrreducible_of_linearEquiv eTop.toLinearEquiv
        (fun g x ↦ LinearMap.congr_fun (eTop.toIntertwiningMap.isIntertwining' g) x) hσ₁_irr
    have no1 : ∀ {τ : Representation ℂ (DihedralGroup m) ℂ}, IsEmpty (φ.Equiv τ) := fun {τ} ↦
      ⟨fun e ↦ by
        have := e.toLinearEquiv.finrank_eq; rw [hdimS, Module.finrank_self] at this; omega⟩
    rcases Nat.even_or_odd m with hev | hodd
    · rcases isIrreducible_finDihedral_even hm2 hev φ hφ_irr with
          h | h | h | h | ⟨k, hk, hkm, h⟩
      · obtain ⟨e⟩ := h; exact False.elim (no1.false e)
      · obtain ⟨e⟩ := h; exact False.elim (no1.false e)
      · obtain ⟨e⟩ := h; exact False.elim (no1.false e)
      · obtain ⟨e⟩ := h; exact False.elim (no1.false e)
      · exact ⟨k, hk, hkm.le, h⟩
    · rcases isIrreducible_finDihedral_odd hm2 hodd φ hφ_irr with h | h | ⟨k, hk, hkm, h⟩
      · obtain ⟨e⟩ := h; exact False.elim (no1.false e)
      · obtain ⟨e⟩ := h; exact False.elim (no1.false e)
      · exact ⟨k, hk, hkm.le, h⟩

private lemma exists_units_of_equiv_rhoK {ρ : Representation ℂ W V} {r t : B}
    {u v : V} (hu : IsReflectionAt (ρ (cs.simple r)) u)
    (hv : IsReflectionAt (ρ (cs.simple t)) v)
    {k : ℕ} {hk : 1 ≤ k} {hkm : 2 * k ≤ M r t}
    (ψ : (rhoK (M r t) k hk hkm).Equiv (pairSubrepresentation cs ρ hu hv).toRepresentation) :
    ∃ a_r a_t : ℂˣ,
      (ψ (Pi.single 0 1) : V) = (a_r : ℂ) • u ∧
      (ψ (Pi.single 1 1) : V) = (a_t : ℂ) • v := by
  have extract : ∀ (i : Fin 2) (s : B) (w : V) (hs : IsReflectionAt (ρ (cs.simple s)) w)
      (g : DihedralGroup (M r t)) (hg : dihedralPairHom cs r t g = cs.simple s)
      (hrho : rhoK (M r t) k hk hkm g (Pi.single i 1) = -(Pi.single i 1)),
      ∃ c : ℂˣ, (ψ (Pi.single i 1) : V) = (c : ℂ) • w := fun i s w hs g hg hrho ↦ by
    have hx : (ψ (Pi.single i 1) : V) ≠ 0 := fun h ↦ by
      have h0 : (Pi.single i (1 : ℂ) : Fin 2 → ℂ) = 0 := by
        apply ψ.toLinearEquiv.injective
        apply Subtype.ext
        rw [map_zero, ZeroMemClass.coe_zero]
        exact h
      simpa using congrFun h0 i
    have hact : ρ (cs.simple s) (ψ (Pi.single i 1) : V) = -(ψ (Pi.single i 1) : V) := by
      have hi := LinearMap.congr_fun (ψ.toIntertwiningMap.isIntertwining' g) (Pi.single i 1)
      simp only [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap, hrho, map_neg] at hi
      have hi' := congrArg Subtype.val hi
      simp only [Subrepresentation.toRepresentation_apply, LinearMap.restrict_apply,
        MonoidHom.comp_apply, hg, Submodule.coe_neg] at hi'
      exact hi'.symm
    have hspan : (ψ (Pi.single i 1) : V) ∈ Submodule.span ℂ {w} := by
      have hmem := hs.sub_apply_mem_span (ψ (Pi.single i 1) : V)
      rw [hact, sub_neg_eq_add, ← two_smul ℂ _] at hmem
      simpa using (Submodule.span ℂ {w}).smul_mem (2⁻¹ : ℂ) hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hx hc.symm
    exact ⟨Units.mk0 c hc0, hc.symm⟩
  obtain ⟨a_r, har⟩ := extract 0 r u hu (.sr 0) (dihedralPairHom_sr_zero cs r t)
    (rhoK_sr_zero_single_zero hk hkm)
  obtain ⟨a_t, hat⟩ := extract 1 t v hv (.sr 1) (dihedralPairHom_sr_one cs r t)
    (rhoK_sr_one_single_one hk hkm)
  exact ⟨a_r, a_t, har, hat⟩

/-- **Lemma 3.2(2)**: For distinct indices `r ≠ t` with `M r t ≠ 0` (`m_{rt} < ∞`) and linearly
independent reflection vectors `u, v`, the dihedral subrepresentation `pairSubrepresentation` is
isomorphic to `rhoK (M r t) k` for some `1 ≤ k`, `2 * k ≤ M r t`, via an equivalence sending
`Pi.single 0 1 ↦ a_r • u` and `Pi.single 1 1 ↦ a_t • v`. -/
theorem exists_rhoK_equiv_pairSubrepresentation {ρ : Representation ℂ W V} {r t : B}
    (hrt : r ≠ t) (hm : M r t ≠ 0) {u v : V}
    (hu : IsReflectionAt (ρ (cs.simple r)) u) (hv : IsReflectionAt (ρ (cs.simple t)) v)
    (hli : LinearIndependent ℂ ![u, v]) :
    ∃ (k : ℕ) (hk : 1 ≤ k) (hkm : 2 * k ≤ M r t) (a_r a_t : ℂˣ)
      (ψ : (rhoK (M r t) k hk hkm).Equiv (pairSubrepresentation cs ρ hu hv).toRepresentation),
      (ψ (Pi.single 0 1) : V) = (a_r : ℂ) • u ∧
      (ψ (Pi.single 1 1) : V) = (a_t : ℂ) • v := by
  obtain ⟨k, hk, hkm, ⟨e⟩⟩ := pairSubrep_exists_rhoK cs hrt hm hu hv hli
  obtain ⟨a_r, a_t, har, hat⟩ := exists_units_of_equiv_rhoK cs hu hv e.symm
  exact ⟨k, hk, hkm, a_r, a_t, e.symm, har, hat⟩

/-- Uniqueness of the angle parameter `k` in Lemma 3.2(2). -/
theorem eq_of_rhoK_equiv_pairSubrepresentation {ρ : Representation ℂ W V} {r t : B}
    {u v : V} (hu : IsReflectionAt (ρ (cs.simple r)) u)
    (hv : IsReflectionAt (ρ (cs.simple t)) v) {k₁ k₂ : ℕ}
    {hk₁ : 1 ≤ k₁} {hkm₁ : 2 * k₁ ≤ M r t} {hk₂ : 1 ≤ k₂} {hkm₂ : 2 * k₂ ≤ M r t}
    (ψ₁ : (rhoK (M r t) k₁ hk₁ hkm₁).Equiv (pairSubrepresentation cs ρ hu hv).toRepresentation)
    (ψ₂ : (rhoK (M r t) k₂ hk₂ hkm₂).Equiv (pairSubrepresentation cs ρ hu hv).toRepresentation) :
    k₁ = k₂ :=
  (rhoK_equiv_rhoK_iff hk₁ hkm₁ hk₂ hkm₂).mp ⟨ψ₁.trans ψ₂.symm⟩

/-- **Remark after Lemma 3.2**: When `M r t = 2`, the dihedral subrepresentation splits as
`signLeftRepFin ⊕ signRightRepFin`. -/
theorem nonempty_pairSubrep_equiv_prod_of_eq_two {ρ : Representation ℂ W V} {r t : B}
    (hrt : r ≠ t) (hm2 : M r t = 2) {u v : V}
    (hu : IsReflectionAt (ρ (cs.simple r)) u) (hv : IsReflectionAt (ρ (cs.simple t)) v)
    (hli : LinearIndependent ℂ ![u, v]) :
    Nonempty ((pairSubrepresentation cs ρ hu hv).toRepresentation.Equiv
      ((signLeftRepFin (hm2 ▸ (by decide : Even 2))).prod
        (signRightRepFin (hm2 ▸ (by decide : Even 2))))) := by
  obtain ⟨k, hk, hkm, _, _, ψ, _, _⟩ :=
    exists_rhoK_equiv_pairSubrepresentation cs hrt (by omega) hu hv hli
  have h2k : 2 * k = M r t := by omega
  exact ⟨ψ.symm.trans (rhoKEquivProdOfTwoMulEq (hm2 ▸ (by decide : Even 2)) hk h2k)⟩

end DihedralRestriction

/-! ### Finite GGR Parameters: `FiniteGGRAngle` and `FiniteGGRCoeff` -/

/-- The discrete angle parameters `(k_{rt})` of a generalized geometric representation when all
Coxeter matrix entries are finite (`M r t ≠ 0`), normalized on the diagonal by `k r r = 0`. -/
@[ext]
structure FiniteGGRAngle {B : Type*} (M : CoxeterMatrix B) where
  /-- Dihedral angle index `k_{rt}` (`1 ≤ k_{rt} ≤ M_{rt} / 2` for `r ≠ t`). -/
  k : B → B → ℕ
  /-- Symmetry `k_{rt} = k_{tr}`. -/
  k_symm : ∀ r t, k r t = k t r
  /-- Canonical diagonal normalization `k_{rr} = 0`. -/
  k_diag : ∀ r, k r r = 0
  /-- Positivity off the diagonal (`1 ≤ k_{rt}` for `r ≠ t`). -/
  one_le : ∀ {r t}, r ≠ t → 1 ≤ k r t
  /-- Upper bound `2 * k_{rt} ≤ M_{rt}` for `r ≠ t`. -/
  two_mul_le : ∀ {r t}, r ≠ t → 2 * k r t ≤ M r t

section AngleAPI

variable {B : Type*} {M : CoxeterMatrix B}

theorem FiniteGGRAngle.ext_iff' {k₁ k₂ : FiniteGGRAngle M} :
    k₁ = k₂ ↔ ∀ r t, k₁.k r t = k₂.k r t :=
  ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ by ext r t; exact h r t⟩

@[simp]
theorem FiniteGGRAngle.k_diag_eq (ang : FiniteGGRAngle M) (r : B) : ang.k r r = 0 :=
  ang.k_diag r

theorem FiniteGGRAngle.pos (ang : FiniteGGRAngle M) {r t : B} (hrt : r ≠ t) : 0 < ang.k r t :=
  ang.one_le hrt

theorem FiniteGGRAngle.ne_zero (ang : FiniteGGRAngle M) {r t : B} (hrt : r ≠ t) :
    ang.k r t ≠ 0 :=
  (ang.pos hrt).ne'

theorem FiniteGGRAngle.two_le_matrix (ang : FiniteGGRAngle M) {r t : B} (hrt : r ≠ t) :
    2 ≤ M r t := by
  have := ang.one_le hrt; have := ang.two_mul_le hrt; omega

theorem FiniteGGRAngle.matrix_ne_zero (ang : FiniteGGRAngle M) (r t : B) : M r t ≠ 0 := by
  by_cases h : r = t
  · subst h; simp
  · exact Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) (ang.two_le_matrix h))

end AngleAPI

/-- The full finite GGR parameters `(k_{rt}, a_r^t)` determining a generalized geometric
representation on `B →₀ ℂ`, normalized on the diagonal by `k r r = 0` and `a r r = 1`. -/
@[ext]
structure FiniteGGRCoeff {B : Type*} (M : CoxeterMatrix B) extends FiniteGGRAngle M where
  /-- Nonzero gluing scalar `a_r^t ∈ ℂˣ`. -/
  a : B → B → ℂˣ
  /-- Canonical diagonal normalization `a_r^r = 1`. -/
  a_diag : ∀ r, a r r = 1

section CoeffAPI

variable {B : Type*} {M : CoxeterMatrix B}

theorem FiniteGGRCoeff.ext_iff' {c₁ c₂ : FiniteGGRCoeff M} :
    c₁ = c₂ ↔ (∀ r t, c₁.k r t = c₂.k r t) ∧ (∀ r t, c₁.a r t = c₂.a r t) :=
  ⟨fun h ↦ ⟨fun _ _ ↦ h ▸ rfl, fun _ _ ↦ h ▸ rfl⟩, fun ⟨hk, ha⟩ ↦ by
    ext r t
    · exact hk r t
    · exact Units.val_inj.mpr (ha r t)⟩

@[simp]
theorem FiniteGGRCoeff.a_diag_eq (c : FiniteGGRCoeff M) (r : B) : c.a r r = 1 :=
  c.a_diag r

end CoeffAPI

/-! ### Construction of `ggrRep`, Lemma 3.5, and Extraction -/

section GGRConstruction

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

private noncomputable def ggrDual (c : FiniteGGRCoeff M) (r : B) : Module.Dual ℂ (B →₀ ℂ) := by
  classical
  exact Finsupp.linearCombination ℂ fun t : B ↦
    if r = t then (2 : ℂ) else
      -(2 * ((c.a r t : ℂ) / (c.a t r : ℂ)) *
        (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ))

private lemma ggrDual_single_self (c : FiniteGGRCoeff M) (r : B) :
    ggrDual c r (Finsupp.single r (1 : ℂ)) = 2 := by classical simp [ggrDual]

private lemma ggrDual_single_of_ne (c : FiniteGGRCoeff M) {r t : B} (hrt : r ≠ t) :
    ggrDual c r (Finsupp.single t (1 : ℂ)) =
      -(2 * ((c.a r t : ℂ) / (c.a t r : ℂ)) *
        (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ)) := by classical simp [ggrDual, hrt]

/-- The simple-reflection endomorphism on `B →₀ ℂ` defined by `c : FiniteGGRCoeff M` (`§3.1`,
Equation `(3.2)`). -/
noncomputable def ggrSimpleEnd (c : FiniteGGRCoeff M) (r : B) : Module.End ℂ (B →₀ ℂ) :=
  (Module.reflection (ggrDual_single_self c r)).toLinearMap

@[simp]
theorem ggrSimpleEnd_single_self (c : FiniteGGRCoeff M) (r : B) :
    ggrSimpleEnd c r (Finsupp.single r 1) = -Finsupp.single r 1 := by
  simp [ggrSimpleEnd, Module.reflection_apply_self]

@[simp]
theorem ggrSimpleEnd_single_of_ne (c : FiniteGGRCoeff M) {r t : B} (hrt : r ≠ t) :
    ggrSimpleEnd c r (Finsupp.single t 1) =
      Finsupp.single t 1 +
        (2 * ((c.a r t : ℂ) / (c.a t r : ℂ)) *
          (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ)) • Finsupp.single r 1 := by
  rw [ggrSimpleEnd, LinearEquiv.coe_toLinearMap, Module.reflection_apply,
    ggrDual_single_of_ne c hrt, neg_smul, sub_neg_eq_add]

theorem ggrSimpleEnd_mul_self (c : FiniteGGRCoeff M) (r : B) :
    ggrSimpleEnd c r * ggrSimpleEnd c r = 1 :=
  (isReflectionAt_reflection (ggrDual_single_self c r)).mul_self_eq_one

theorem isReflectionAt_ggrSimpleEnd (c : FiniteGGRCoeff M) (r : B) :
    IsReflectionAt (ggrSimpleEnd c r) (Finsupp.single r 1) :=
  isReflectionAt_reflection (ggrDual_single_self c r)

private noncomputable def ggrPairBasis {B : Type*} {r t : B} (hrt : r ≠ t) :
    Module.Basis (Fin 2) ℂ
      (Submodule.span ℂ ({Finsupp.single r (1 : ℂ), Finsupp.single t 1} : Set (B →₀ ℂ))) :=
  have hli : LinearIndependent ℂ ![Finsupp.single r (1 : ℂ), Finsupp.single t 1] := by
    have hinj : Function.Injective ![r, t] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all
    have hcomp : (Finsupp.basisSingleOne : Module.Basis B ℂ (B →₀ ℂ)) ∘ ![r, t] =
        ![Finsupp.single r 1, Finsupp.single t 1] := by
      ext i; fin_cases i <;> simp
    rw [← hcomp]
    exact Finsupp.basisSingleOne.linearIndependent.comp ![r, t] hinj
  have hspan : Submodule.span ℂ (Set.range ![Finsupp.single r (1 : ℂ), Finsupp.single t 1]) =
      Submodule.span ℂ ({Finsupp.single r 1, Finsupp.single t 1} : Set (B →₀ ℂ)) := by
    rw [range_fin_two_pair]
  (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)

private lemma coe_ggrPairBasis_zero {B : Type*} {r t : B} (hrt : r ≠ t) :
    ((ggrPairBasis hrt 0 : _) : B →₀ ℂ) = Finsupp.single r 1 := by
  simp [ggrPairBasis, Module.Basis.span_apply]

private lemma coe_ggrPairBasis_one {B : Type*} {r t : B} (hrt : r ≠ t) :
    ((ggrPairBasis hrt 1 : _) : B →₀ ℂ) = Finsupp.single t 1 := by
  simp [ggrPairBasis, Module.Basis.span_apply]

private noncomputable def ggrPairLinearEquiv (c : FiniteGGRCoeff M) {r t : B} (hrt : r ≠ t) :
    (Fin 2 → ℂ) ≃ₗ[ℂ]
      Submodule.span ℂ ({Finsupp.single r (1 : ℂ), Finsupp.single t 1} : Set (B →₀ ℂ)) :=
  let d : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun w i ↦ if i = 0 then w 0 * (c.a r t : ℂ) else w 1 * (c.a t r : ℂ)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_mul]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_assoc]
      invFun := fun w i ↦ if i = 0 then w 0 * (c.a r t : ℂ)⁻¹ else w 1 * (c.a t r : ℂ)⁻¹
      left_inv := fun w ↦ by
        ext i; fin_cases i <;> simp
      right_inv := fun w ↦ by
        ext i; fin_cases i <;> simp }
  d.trans (ggrPairBasis hrt).equivFun.symm

private lemma coe_ggrPairLinearEquiv_apply (c : FiniteGGRCoeff M) {r t : B} (hrt : r ≠ t)
    (w : Fin 2 → ℂ) :
    ((ggrPairLinearEquiv c hrt w : _) : B →₀ ℂ) =
      (w 0 * (c.a r t : ℂ)) • Finsupp.single r 1 +
        (w 1 * (c.a t r : ℂ)) • Finsupp.single t 1 := by
  dsimp [ggrPairLinearEquiv]
  rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two,
    Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
    coe_ggrPairBasis_zero, coe_ggrPairBasis_one]
  simp

private lemma ggrPairLinearEquiv_single_zero (c : FiniteGGRCoeff M) {r t : B} (hrt : r ≠ t) :
    ((ggrPairLinearEquiv c hrt (Pi.single 0 1) : _) : B →₀ ℂ) =
      (c.a r t : ℂ) • Finsupp.single r 1 := by
  rw [coe_ggrPairLinearEquiv_apply]; simp

private lemma ggrPairLinearEquiv_single_one (c : FiniteGGRCoeff M) {r t : B} (hrt : r ≠ t) :
    ((ggrPairLinearEquiv c hrt (Pi.single 1 1) : _) : B →₀ ℂ) =
      (c.a t r : ℂ) • Finsupp.single t 1 := by
  rw [coe_ggrPairLinearEquiv_apply]; simp

private lemma ggrPairLinearEquiv_intertwine_r (c : FiniteGGRCoeff M) {r t : B} (hrt : r ≠ t)
    (v : Fin 2 → ℂ) :
    ggrSimpleEnd c r (ggrPairLinearEquiv c hrt v : B →₀ ℂ) =
      (ggrPairLinearEquiv c hrt (rhoK (M r t) (c.k r t) (c.one_le hrt) (c.two_mul_le hrt)
        (.sr 0) v) : B →₀ ℂ) := by
  rw [coe_ggrPairLinearEquiv_apply, coe_ggrPairLinearEquiv_apply, map_add, map_smul, map_smul,
    ggrSimpleEnd_single_self, ggrSimpleEnd_single_of_ne c hrt, rhoK_sr_zero_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_neg, smul_smul]
  have ha0 : (c.a t r : ℂ) ≠ 0 := Units.ne_zero _
  have hcoeff : v 1 * (c.a t r : ℂ) *
      (2 * ((c.a r t : ℂ) / (c.a t r : ℂ)) *
        (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ)) -
      v 0 * (c.a r t : ℂ) =
      (-v 0 + 2 * (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ) * v 1) *
        (c.a r t : ℂ) := by
    field_simp; ring
  rw [← hcoeff]; module

private lemma ggrPairLinearEquiv_intertwine_t (c : FiniteGGRCoeff M) {r t : B} (hrt : r ≠ t)
    (v : Fin 2 → ℂ) :
    ggrSimpleEnd c t (ggrPairLinearEquiv c hrt v : B →₀ ℂ) =
      (ggrPairLinearEquiv c hrt (rhoK (M r t) (c.k r t) (c.one_le hrt) (c.two_mul_le hrt)
        (.sr 1) v) : B →₀ ℂ) := by
  rw [coe_ggrPairLinearEquiv_apply, coe_ggrPairLinearEquiv_apply, map_add, map_smul, map_smul,
    ggrSimpleEnd_single_of_ne c hrt.symm, ggrSimpleEnd_single_self, rhoK_sr_one_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_neg, smul_smul,
    c.k_symm t r, M.symmetric t r]
  have ha0 : (c.a r t : ℂ) ≠ 0 := Units.ne_zero _
  have hcoeff : v 0 * (c.a r t : ℂ) *
      (2 * ((c.a t r : ℂ) / (c.a r t : ℂ)) *
        (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ)) -
      v 1 * (c.a t r : ℂ) =
      (2 * (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ) * v 0 - v 1) *
        (c.a t r : ℂ) := by
    field_simp
  rw [← hcoeff]; module

private lemma ggrSimpleEnd_pair_pow (c : FiniteGGRCoeff M) {r t : B} (hrt : r ≠ t)
    (z : Submodule.span ℂ ({Finsupp.single r (1 : ℂ), Finsupp.single t 1} : Set (B →₀ ℂ))) :
    ((ggrSimpleEnd c r * ggrSimpleEnd c t) ^ M r t) (z : B →₀ ℂ) = z := by
  set e := ggrPairLinearEquiv c hrt
  set ρ := rhoK (M r t) (c.k r t) (c.one_le hrt) (c.two_mul_le hrt)
  have hstep : ∀ (n : ℕ) (w : Fin 2 → ℂ),
      ((ggrSimpleEnd c r * ggrSimpleEnd c t) ^ n) (e w : B →₀ ℂ) =
        (e (ρ (.r 1 ^ n) w) : B →₀ ℂ) := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      rw [pow_succ', pow_succ', mul_apply_eq_comp, ih, mul_apply_eq_comp,
        ggrPairLinearEquiv_intertwine_t, ggrPairLinearEquiv_intertwine_r, map_mul,
        mul_apply_eq_comp]
      have hr1 : (DihedralGroup.r 1 : DihedralGroup (M r t)) = .sr 0 * .sr 1 := by
        rw [DihedralGroup.sr_mul_sr, sub_zero]
      rw [hr1, map_mul, mul_apply_eq_comp]
  have hpow1 : (DihedralGroup.r (1 : ZMod (M r t)) ^ M r t : DihedralGroup (M r t)) = 1 := by
    rw [DihedralGroup.r_one_pow, ZMod.natCast_self, DihedralGroup.r_zero]
  simpa [hpow1] using hstep (M r t) (e.symm z)

/-- **Lemma 3.5 (well-definedness)**: `ggrSimpleEnd c` satisfies the Coxeter relations of `M`. -/
theorem isLiftable_ggrSimpleEnd (c : FiniteGGRCoeff M) : M.IsLiftable (ggrSimpleEnd c) := by
  intro r t
  by_cases hrt : r = t
  · subst hrt; simp [ggrSimpleEnd_mul_self]
  · refine Finsupp.basisSingleOne.ext fun s ↦ ?_
    rw [Finsupp.coe_basisSingleOne, one_apply_eq_self]
    by_cases hsr : s = r
    · subst hsr
      exact ggrSimpleEnd_pair_pow c hrt ⟨Finsupp.single s 1, Submodule.subset_span (by simp)⟩
    · by_cases hst : s = t
      · subst hst
        exact ggrSimpleEnd_pair_pow c hrt ⟨Finsupp.single s 1, Submodule.subset_span (by simp)⟩
      · set U : Submodule ℂ (B →₀ ℂ) :=
          Submodule.span ℂ ({Finsupp.single s (1 : ℂ), Finsupp.single r 1, Finsupp.single t 1} :
            Set (B →₀ ℂ))
        let β : B → B → ℂ := fun i j ↦
          ((c.a i j : ℂ) / (c.a j i : ℂ)) * (Real.cos ((c.k i j : ℝ) * Real.pi / M i j) : ℂ)
        let mkFix : B → B → B →₀ ℂ := fun i j ↦ Finsupp.single j 1 + β i j • Finsupp.single i 1
        have mkFix_fix : ∀ {i j : B}, i ≠ j → ggrSimpleEnd c i (mkFix i j) = mkFix i j :=
          fun {i j} hij ↦ by
            simp only [mkFix, map_add, map_smul, ggrSimpleEnd_single_of_ne c hij,
              ggrSimpleEnd_single_self, β]
            module
        let v₁ := mkFix r s; let v₂ := mkFix r t; let v₃ := mkFix t s; let v₄ := mkFix t r
        have hv₁U : v₁ ∈ U := U.add_mem (Submodule.subset_span (by simp))
          (U.smul_mem _ (Submodule.subset_span (by simp)))
        have hv₂U : v₂ ∈ U := U.add_mem (Submodule.subset_span (by simp))
          (U.smul_mem _ (Submodule.subset_span (by simp)))
        have hv₃U : v₃ ∈ U := U.add_mem (Submodule.subset_span (by simp))
          (U.smul_mem _ (Submodule.subset_span (by simp)))
        have hv₄U : v₄ ∈ U := U.add_mem (Submodule.subset_span (by simp))
          (U.smul_mem _ (Submodule.subset_span (by simp)))
        let K_r : Submodule ℂ U := Submodule.span ℂ ({⟨v₁, hv₁U⟩, ⟨v₂, hv₂U⟩} : Set U)
        let K_t : Submodule ℂ U := Submodule.span ℂ ({⟨v₃, hv₃U⟩, ⟨v₄, hv₄U⟩} : Set U)
        have hli_pair : ∀ {a b : B} {w₁ w₂ : B →₀ ℂ}
            (_ : w₁ a = 1) (_ : w₂ a = 0) (_ : w₁ b = 0) (_ : w₂ b = 1),
            LinearIndependent ℂ ![w₁, w₂] := fun {a b w₁ w₂} h1a h2a h1b h2b ↦ by
          rw [Fintype.linearIndependent_iff]; intro f hf
          have ha := congrArg (fun x : B →₀ ℂ ↦ x a) hf
          have hb := congrArg (fun x : B →₀ ℂ ↦ x b) hf
          simp only [Fin.sum_univ_two, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_zero,
            Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.cons_val_zero,
            Matrix.cons_val_one, h1a, h2a, h1b, h2b, mul_one, mul_zero, add_zero, zero_add]
            at ha hb
          intro i; fin_cases i
          · exact ha
          · exact hb
        have hli_rU : LinearIndependent ℂ ![(⟨v₁, hv₁U⟩ : U), ⟨v₂, hv₂U⟩] :=
          LinearIndependent.of_comp U.subtype (by
            convert hli_pair (a := s) (b := t) (w₁ := v₁) (w₂ := v₂)
              (by simp [v₁, mkFix, Ne.symm hsr])
              (by simp [v₂, mkFix, Ne.symm hst, Ne.symm hsr])
              (by simp [v₁, mkFix, Ne.symm hst, hrt]) (by simp [v₂, mkFix, hrt])
            ext i; fin_cases i <;> rfl)
        have hli_tU : LinearIndependent ℂ ![(⟨v₃, hv₃U⟩ : U), ⟨v₄, hv₄U⟩] :=
          LinearIndependent.of_comp U.subtype (by
            convert hli_pair (a := s) (b := r) (w₁ := v₃) (w₂ := v₄)
              (by simp [v₃, mkFix, Ne.symm hst])
              (by simp [v₄, mkFix, Ne.symm hsr, Ne.symm hst])
              (by simp [v₃, mkFix, Ne.symm hsr, Ne.symm hrt])
              (by simp [v₄, mkFix, Ne.symm hrt])
            ext i; fin_cases i <;> rfl)
        have hdim_Kr : Module.finrank ℂ K_r = 2 := by
          have hK : K_r = Submodule.span ℂ (Set.range ![(⟨v₁, hv₁U⟩ : U), ⟨v₂, hv₂U⟩]) := by
            rw [range_fin_two_pair]
          rw [hK, finrank_span_eq_card hli_rU, Fintype.card_fin]
        have hdim_Kt : Module.finrank ℂ K_t = 2 := by
          have hK : K_t = Submodule.span ℂ (Set.range ![(⟨v₃, hv₃U⟩ : U), ⟨v₄, hv₄U⟩]) := by
            rw [range_fin_two_pair]
          rw [hK, finrank_span_eq_card hli_tU, Fintype.card_fin]
        have hfinU : ({Finsupp.single s (1 : ℂ), Finsupp.single r 1, Finsupp.single t 1} :
            Set (B →₀ ℂ)).Finite := by simp
        have : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ hfinU
        have hdim_U : Module.finrank ℂ U ≤ 3 :=
          (finrank_span_le_ncard _ hfinU).trans
            ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
              ((Set.ncard_insert_le _ _).trans (by simp))))
        have hinf_pos : 0 < Module.finrank ℂ ↥(K_r ⊓ K_t) := by
          have := Submodule.finrank_sup_add_finrank_inf_eq K_r K_t
          have := (Submodule.finrank_le (K_r ⊔ K_t)).trans hdim_U
          omega
        have : Nontrivial ↥(K_r ⊓ K_t) := Module.nontrivial_of_finrank_pos hinf_pos
        obtain ⟨⟨v, hv_inf⟩, hv_ne⟩ := exists_ne (0 : ↥(K_r ⊓ K_t))
        have hv0 : (v : B →₀ ℂ) ≠ 0 := fun hz ↦ hv_ne (Subtype.ext (Subtype.ext hz))
        have hv_fix_r : ggrSimpleEnd c r v.1 = v.1 := by
          obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hv_inf.1
          have hveq : (v : B →₀ ℂ) = a • v₁ + b • v₂ := by
            simpa using congrArg (fun x : U ↦ (x : B →₀ ℂ)) hab.symm
          rw [hveq, map_add, map_smul, map_smul, mkFix_fix (Ne.symm hsr), mkFix_fix hrt]
        have hv_fix_t : ggrSimpleEnd c t v.1 = v.1 := by
          obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hv_inf.2
          have hveq : (v : B →₀ ℂ) = a • v₃ + b • v₄ := by
            simpa using congrArg (fun x : U ↦ (x : B →₀ ℂ)) hab.symm
          rw [hveq, map_add, map_smul, map_smul, mkFix_fix (Ne.symm hst),
            mkFix_fix (Ne.symm hrt)]
        have hv_not_mem : v.1 ∉
            Submodule.span ℂ ({Finsupp.single r (1 : ℂ), Finsupp.single t 1} : Set (B →₀ ℂ)) := by
          intro hmem
          set w := (ggrPairLinearEquiv c hrt).symm ⟨v.1, hmem⟩
          have hw_r : rhoK (M r t) (c.k r t) (c.one_le hrt) (c.two_mul_le hrt) (.sr 0) w = w :=
            (ggrPairLinearEquiv c hrt).injective (Subtype.ext <| by
              rw [← ggrPairLinearEquiv_intertwine_r]; simpa [w] using hv_fix_r)
          have hw_t : rhoK (M r t) (c.k r t) (c.one_le hrt) (c.two_mul_le hrt) (.sr 1) w = w :=
            (ggrPairLinearEquiv c hrt).injective (Subtype.ext <| by
              rw [← ggrPairLinearEquiv_intertwine_t]; simpa [w] using hv_fix_t)
          have hw0 := eq_zero_of_rhoK_sr_fixed (c.one_le hrt) (c.two_mul_le hrt) hw_r hw_t
          have hvz := congrArg Subtype.val (show (ggrPairLinearEquiv c hrt w : _) = (0 : _) by
            rw [hw0, map_zero])
          simp only [w, LinearEquiv.apply_symm_apply, ZeroMemClass.coe_zero] at hvz
          exact hv0 hvz
        have hv_pair_pow : ∀ n : ℕ, ((ggrSimpleEnd c r * ggrSimpleEnd c t) ^ n) v.1 = v.1 := by
          intro n; induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ', mul_apply_eq_comp, ih, mul_apply_eq_comp, hv_fix_t, hv_fix_r]
        have hU_eq : U = Submodule.span ℂ {Finsupp.single s (1 : ℂ)} ⊔
            Submodule.span ℂ {Finsupp.single r (1 : ℂ), Finsupp.single t 1} := by
          simp only [U, Submodule.span_insert]
        have hvU : (v : B →₀ ℂ) ∈ Submodule.span ℂ {Finsupp.single s (1 : ℂ)} ⊔
            Submodule.span ℂ {Finsupp.single r (1 : ℂ), Finsupp.single t 1} := by
          rw [← hU_eq]; exact v.2
        obtain ⟨vs, hvs, vrt, hvrt, hv_eq⟩ := Submodule.mem_sup.mp hvU
        obtain ⟨cs_coeff, rfl⟩ := Submodule.mem_span_singleton.mp hvs
        have hcs_ne : cs_coeff ≠ 0 := by
          rintro rfl; rw [zero_smul, zero_add] at hv_eq; exact hv_not_mem (hv_eq ▸ hvrt)
        have hes : Finsupp.single s (1 : ℂ) = cs_coeff⁻¹ • (v.1 - vrt) := by
          rw [← hv_eq, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hcs_ne, one_smul]
        dsimp only
        rw [hes, map_smul, map_sub, hv_pair_pow (M r t), ggrSimpleEnd_pair_pow c hrt ⟨vrt, hvrt⟩]

/-- The generalized geometric representation of `(W, S)` on `B →₀ ℂ` associated to
`c : FiniteGGRCoeff M` (`§3.1`, Equation `(3.2)`). -/
noncomputable def ggrRep (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) :
    Representation ℂ W (B →₀ ℂ) :=
  cs.lift ⟨ggrSimpleEnd c, isLiftable_ggrSimpleEnd c⟩

@[simp]
theorem ggrRep_simple (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (r : B) :
    ggrRep cs c (cs.simple r) = ggrSimpleEnd c r :=
  cs.lift_apply_simple (isLiftable_ggrSimpleEnd c) r

theorem ggrRep_simple_single_self (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (r : B) :
    ggrRep cs c (cs.simple r) (Finsupp.single r 1) = -Finsupp.single r 1 := by simp

theorem ggrRep_simple_single_of_ne (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    {r t : B} (hrt : r ≠ t) :
    ggrRep cs c (cs.simple r) (Finsupp.single t 1) =
      Finsupp.single t 1 +
        (2 * ((c.a r t : ℂ) / (c.a t r : ℂ)) *
          (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ)) • Finsupp.single r 1 := by
  simp [hrt]

theorem isReflectionAt_ggrRep_simple (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (r : B) :
    IsReflectionAt (ggrRep cs c (cs.simple r)) (Finsupp.single r 1) := by
  rw [ggrRep_simple]; exact isReflectionAt_ggrSimpleEnd c r

/-- **Lemma 3.5**: `ggrRep cs c` is a generalized geometric representation of `(W, S)` with
reflection basis `Finsupp.basisSingleOne`. -/
theorem isGeneralizedGeometricRep_ggrRep (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) :
    IsGeneralizedGeometricRep cs (ggrRep cs c) :=
  isGeneralizedGeometricRep_iff.mpr ⟨Finsupp.basisSingleOne, fun r ↦ by
    simpa [Finsupp.coe_basisSingleOne] using isReflectionAt_ggrRep_simple cs c r⟩

theorem isRRep_ggrRep (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) :
    IsRRep cs (ggrRep cs c) :=
  (isGeneralizedGeometricRep_ggrRep cs c).isRRep

theorem isReflectionRep_ggrRep (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) :
    IsReflectionRep cs (ggrRep cs c) :=
  (isGeneralizedGeometricRep_ggrRep cs c).isReflectionRep

/-- Explicit equivariant equivalence from `rhoK (M r t) (c.k r t)` to the dihedral
subrepresentation of `ggrRep cs c` on `span{e_r, e_t}`, sending `Pi.single 0 1 ↦ c.a r t • e_r`
and `Pi.single 1 1 ↦ c.a t r • e_t`. -/
noncomputable def rhoKEquivGgrPair (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    {r t : B} (hrt : r ≠ t) :
    (rhoK (M r t) (c.k r t) (c.one_le hrt) (c.two_mul_le hrt)).Equiv
      (pairSubrepresentation cs (ggrRep cs c) (isReflectionAt_ggrRep_simple cs c r)
        (isReflectionAt_ggrRep_simple cs c t)).toRepresentation :=
  Representation.Equiv.mk (ggrPairLinearEquiv c hrt) fun g ↦
    isIntertwiningMap_of_sr_zero_sr_one _
      (LinearMap.ext fun v ↦ Subtype.ext <| by
        simp only [LinearMap.comp_apply,
          Subrepresentation.toRepresentation_apply, LinearMap.restrict_apply,
          MonoidHom.comp_apply, dihedralPairHom_sr_zero, ggrRep_simple]
        exact (ggrPairLinearEquiv_intertwine_r c hrt v).symm)
      (LinearMap.ext fun v ↦ Subtype.ext <| by
        simp only [LinearMap.comp_apply,
          Subrepresentation.toRepresentation_apply, LinearMap.restrict_apply,
          MonoidHom.comp_apply, dihedralPairHom_sr_one, ggrRep_simple]
        exact (ggrPairLinearEquiv_intertwine_t c hrt v).symm)
      g

@[simp]
theorem coe_rhoKEquivGgrPair_single_zero (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    {r t : B} (hrt : r ≠ t) :
    ((rhoKEquivGgrPair cs c hrt (Pi.single 0 1) : _) : B →₀ ℂ) =
      (c.a r t : ℂ) • Finsupp.single r 1 :=
  ggrPairLinearEquiv_single_zero c hrt

@[simp]
theorem coe_rhoKEquivGgrPair_single_one (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    {r t : B} (hrt : r ≠ t) :
    ((rhoKEquivGgrPair cs c hrt (Pi.single 1 1) : _) : B →₀ ℂ) =
      (c.a t r : ℂ) • Finsupp.single t 1 :=
  ggrPairLinearEquiv_single_one c hrt

@[simp]
theorem rhoKEquivGgrPair_symm_single_left (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    {r t : B} (hrt : r ≠ t)
    (hmem : Finsupp.single r (1 : ℂ) ∈ Submodule.span ℂ
      ({Finsupp.single r (1 : ℂ), Finsupp.single t 1} : Set (B →₀ ℂ))) :
    (rhoKEquivGgrPair cs c hrt).symm ⟨Finsupp.single r 1, hmem⟩ =
      ((c.a r t)⁻¹ : ℂ) • Pi.single 0 1 := by
  apply (rhoKEquivGgrPair cs c hrt).injective
  change (rhoKEquivGgrPair cs c hrt)
      ((rhoKEquivGgrPair cs c hrt).symm ⟨Finsupp.single r 1, hmem⟩) =
    rhoKEquivGgrPair cs c hrt _
  rw [Representation.Equiv.apply_symm_apply, map_smul]
  apply Subtype.ext
  rw [Submodule.coe_smul, coe_rhoKEquivGgrPair_single_zero, smul_smul]
  simp

@[simp]
theorem rhoKEquivGgrPair_symm_single_right (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    {r t : B} (hrt : r ≠ t)
    (hmem : Finsupp.single t (1 : ℂ) ∈ Submodule.span ℂ
      ({Finsupp.single r (1 : ℂ), Finsupp.single t 1} : Set (B →₀ ℂ))) :
    (rhoKEquivGgrPair cs c hrt).symm ⟨Finsupp.single t 1, hmem⟩ =
      ((c.a t r)⁻¹ : ℂ) • Pi.single 1 1 := by
  apply (rhoKEquivGgrPair cs c hrt).injective
  change (rhoKEquivGgrPair cs c hrt)
      ((rhoKEquivGgrPair cs c hrt).symm ⟨Finsupp.single t 1, hmem⟩) =
    rhoKEquivGgrPair cs c hrt _
  rw [Representation.Equiv.apply_symm_apply, map_smul]
  apply Subtype.ext
  rw [Submodule.coe_smul, coe_rhoKEquivGgrPair_single_one, smul_smul]
  simp

/-- Every generalized geometric representation on a basis `b` is intertwined via `b.repr` with
`ggrRep cs c` for some `c : FiniteGGRCoeff M` (when all `M r t ≠ 0`). -/
theorem exists_ggrCoeff_of_basis (cs : CoxeterSystem M W) (hm : ∀ r t, M r t ≠ 0)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ W V}
    (b : Module.Basis B ℂ V) (hb : ∀ s : B, IsReflectionAt (ρ (cs.simple s)) (b s)) :
    ∃ c : FiniteGGRCoeff M,
      ∀ g, b.repr.toLinearMap ∘ₗ ρ g = ggrRep cs c g ∘ₗ b.repr.toLinearMap := by
  classical
  have pair_data : ∀ {r t : B} (_hrt : r ≠ t),
      ∃ (k : ℕ) (hk : 1 ≤ k) (hkm : 2 * k ≤ M r t) (a_r a_t : ℂˣ),
        ρ (cs.simple r) (b t) = b t +
          (2 * ((a_r : ℂ) / (a_t : ℂ)) * (Real.cos ((k : ℝ) * Real.pi / M r t) : ℂ)) • b r ∧
        ρ (cs.simple t) (b r) = b r +
          (2 * ((a_t : ℂ) / (a_r : ℂ)) * (Real.cos ((k : ℝ) * Real.pi / M r t) : ℂ)) • b t := by
    intro r t hrt
    have hli : LinearIndependent ℂ ![b r, b t] := by
      have hinj : Function.Injective ![r, t] := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all
      have hcomp : b ∘ ![r, t] = ![b r, b t] := by ext i; fin_cases i <;> rfl
      rw [← hcomp]; exact b.linearIndependent.comp ![r, t] hinj
    obtain ⟨k, hk, hkm, a_r, a_t, ψ, hψr, hψt⟩ :=
      exists_rhoK_equiv_pairSubrepresentation cs hrt (hm r t) (hb r) (hb t) hli
    have step : ∀ (g : DihedralGroup (M r t)) (e_in e_out : Fin 2 → ℂ)
        (s : B) (x y : V) (u v : ℂˣ),
        dihedralPairHom cs r t g = cs.simple s →
        rhoK (M r t) k hk hkm g e_in =
          e_in + (2 * (Real.cos ((k : ℝ) * Real.pi / M r t) : ℂ)) • e_out →
        (ψ e_in : V) = (u : ℂ) • x → (ψ e_out : V) = (v : ℂ) • y →
        ρ (cs.simple s) x = x +
          (2 * ((v : ℂ) / (u : ℂ)) * (Real.cos ((k : ℝ) * Real.pi / M r t) : ℂ)) • y := by
      intro g e_in e_out s x y u v hg hrho hin hout
      have hi := LinearMap.congr_fun (ψ.toIntertwiningMap.isIntertwining' g) e_in
      simp only [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap,
        hrho, map_add, map_smul] at hi
      have hi' := congrArg (fun z ↦ (u⁻¹ : ℂ) • z.1) hi
      simp only [Subrepresentation.toRepresentation_apply, LinearMap.restrict_apply,
        MonoidHom.comp_apply, hg, Submodule.coe_add, Submodule.coe_smul, hin, hout,
        map_smul, smul_add, smul_smul] at hi'
      have hu0 : (u : ℂ) ≠ 0 := Units.ne_zero _
      have h1 : (u⁻¹ : ℂ) * (u : ℂ) = 1 := inv_mul_cancel₀ hu0
      simp only [h1, one_smul] at hi'
      rw [← hi']
      congr 2; field_simp
    exact ⟨k, hk, hkm, a_r, a_t,
      step (.sr 0) (Pi.single 1 1) (Pi.single 0 1) r (b t) (b r) a_t a_r
        (dihedralPairHom_sr_zero cs r t)
        ((rhoK_sr_zero_single_one hk hkm).trans (add_comm _ _)) hψt hψr,
      step (.sr 1) (Pi.single 0 1) (Pi.single 1 1) t (b r) (b t) a_r a_t
        (dihedralPairHom_sr_one cs r t) (rhoK_sr_one_single_zero hk hkm) hψr hψt⟩
  have hne : ∀ {x y : B}, WellOrderingRel x y → x ≠ y :=
    fun h heq ↦ irrefl_of WellOrderingRel _ (heq ▸ h)
  let kfn : B → B → ℕ := fun r t ↦
    if h : WellOrderingRel r t then (pair_data (hne h)).choose
    else if h' : WellOrderingRel t r then (pair_data (hne h')).choose else 0
  let afn : B → B → ℂˣ := fun r t ↦
    if h : WellOrderingRel r t then (pair_data (hne h)).choose_spec.2.2.choose
    else if h' : WellOrderingRel t r then
      (pair_data (hne h')).choose_spec.2.2.choose_spec.choose else 1
  have hsym : ∀ r t, kfn r t = kfn t r := fun r t ↦ by
    rcases trichotomous_of WellOrderingRel r t with h | rfl | h
    · simp [kfn, h, asymm_of WellOrderingRel h]
    · simp [kfn]
    · simp [kfn, h, asymm_of WellOrderingRel h]
  have hdiag : ∀ r, kfn r r = 0 := fun r ↦ by simp [kfn, irrefl_of WellOrderingRel r]
  have hone : ∀ {r t}, r ≠ t → 1 ≤ kfn r t := fun {r t} hrt ↦ by
    rcases trichotomous_of WellOrderingRel r t with h | heq | h
    · simp only [kfn, h, ↓reduceDIte]; exact (pair_data (hne h)).choose_spec.1
    · exact absurd heq hrt
    · simp only [kfn, asymm_of WellOrderingRel h, h, ↓reduceDIte]
      exact (pair_data (hne h)).choose_spec.1
  have htwo : ∀ {r t}, r ≠ t → 2 * kfn r t ≤ M r t := fun {r t} hrt ↦ by
    rcases trichotomous_of WellOrderingRel r t with h | heq | h
    · simp only [kfn, h, ↓reduceDIte]; exact (pair_data (hne h)).choose_spec.2.1
    · exact absurd heq hrt
    · simp only [kfn, asymm_of WellOrderingRel h, h, ↓reduceDIte]
      exact (pair_data (hne h)).choose_spec.2.1.trans_eq (M.symmetric t r)
  let c : FiniteGGRCoeff M :=
    ⟨⟨kfn, hsym, hdiag, hone, htwo⟩, afn,
      fun r ↦ by simp [afn, irrefl_of WellOrderingRel r]⟩
  refine ⟨c, fun g ↦ cs.simple_induction
      (p := fun y ↦ b.repr.toLinearMap ∘ₗ ρ y = ggrRep cs c y ∘ₗ b.repr.toLinearMap) g
      (fun r ↦ b.ext fun t ↦ ?_) (by simp [Module.End.one_eq_id]) (fun w₁ w₂ h₁ h₂ ↦ ?_)⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, b.repr_self, ggrRep_simple]
    by_cases hrt : r = t
    · subst hrt; rw [(hb r).apply_self, map_neg, b.repr_self, ggrSimpleEnd_single_self]
    · rw [ggrSimpleEnd_single_of_ne c hrt]
      rcases trichotomous_of WellOrderingRel r t with h | heq | h
      · have nh := asymm_of WellOrderingRel h
        have hk : c.k r t = (pair_data (hne h)).choose := by simp [c, kfn, h]
        have ha1 : c.a r t = (pair_data (hne h)).choose_spec.2.2.choose := by simp [c, afn, h]
        have ha2 : c.a t r = (pair_data (hne h)).choose_spec.2.2.choose_spec.choose := by
          simp [c, afn, h, nh]
        conv_lhs => rw [(pair_data (hne h)).choose_spec.2.2.choose_spec.choose_spec.1]
        rw [hk, ha1, ha2, map_add, map_smul, b.repr_self, b.repr_self]
      · exact absurd heq hrt
      · have nh := asymm_of WellOrderingRel h
        have hk : c.k r t = (pair_data (hne h)).choose := by simp [c, kfn, h, nh]
        have ha1 : c.a r t = (pair_data (hne h)).choose_spec.2.2.choose_spec.choose := by
          simp [c, afn, h, nh]
        have ha2 : c.a t r = (pair_data (hne h)).choose_spec.2.2.choose := by simp [c, afn, h]
        conv_lhs => rw [(pair_data (hne h)).choose_spec.2.2.choose_spec.choose_spec.2]
        rw [hk, ha1, ha2, M.symmetric r t, map_add, map_smul, b.repr_self, b.repr_self]
  · rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.comp_assoc, h₁, LinearMap.comp_assoc, h₂, ← LinearMap.comp_assoc]

/-- Any generalized geometric representation (when `∀ r t, M r t ≠ 0`) is equivalent to
`ggrRep cs c` for some `c : FiniteGGRCoeff M`. -/
theorem exists_ggrCoeff_equiv_of_isGeneralizedGeometricRep (cs : CoxeterSystem M W)
    (hm : ∀ r t, M r t ≠ 0) {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ W V} (hρ : IsGeneralizedGeometricRep cs ρ) :
    ∃ c : FiniteGGRCoeff M, Nonempty (ρ.Equiv (ggrRep cs c)) := by
  obtain ⟨b, hb⟩ := isGeneralizedGeometricRep_iff.mp hρ
  obtain ⟨c, hc⟩ := exists_ggrCoeff_of_basis cs hm b hb
  exact ⟨c, ⟨Representation.Equiv.mk b.repr hc⟩⟩

end GGRConstruction

/-! ### Associated Coxeter Matrix, Graph, Quotient Factorization, and Character -/

section AssociatedGraphAndCharacter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The reduced Coxeter matrix `\widetilde{M}` associated to `ang : FiniteGGRAngle M`, with
entries `M r t / Nat.gcd (M r t) (ang.k r t)`. On the diagonal `M r r = 1` and `ang.k r r = 0`, so
`1 / gcd 1 0 = 1`. -/
@[expose] def FiniteGGRAngle.assocCoxeterMatrix (ang : FiniteGGRAngle M) : CoxeterMatrix B where
  M := Matrix.of fun r t ↦ M r t / Nat.gcd (M r t) (ang.k r t)
  isSymm := by ext r t; dsimp [Matrix.transpose]; rw [M.symmetric r t, ang.k_symm r t]
  diagonal r := by simp
  off_diagonal r t hrt := by
    dsimp
    set d := Nat.gcd (M r t) (ang.k r t)
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (ang.pos hrt)
    have h2d : 2 * d ≤ M r t :=
      (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (ang.pos hrt) (Nat.gcd_dvd_right _ _))).trans
        (ang.two_mul_le hrt)
    have hmul : d * (M r t / d) = M r t := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have h2q : 2 ≤ M r t / d := Nat.le_of_mul_le_mul_left (by nlinarith) hd_pos
    omega

@[simp]
theorem FiniteGGRAngle.assocCoxeterMatrix_apply (ang : FiniteGGRAngle M) (r t : B) :
    ang.assocCoxeterMatrix r t = M r t / Nat.gcd (M r t) (ang.k r t) :=
  rfl

theorem FiniteGGRAngle.two_le_assocCoxeterMatrix (ang : FiniteGGRAngle M) {r t : B}
    (hrt : r ≠ t) : 2 ≤ ang.assocCoxeterMatrix r t := by
  set d := Nat.gcd (M r t) (ang.k r t)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (ang.pos hrt)
  have h2d : 2 * d ≤ M r t :=
    (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (ang.pos hrt) (Nat.gcd_dvd_right _ _))).trans
      (ang.two_mul_le hrt)
  have hmul : d * (M r t / d) = M r t := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  rw [ang.assocCoxeterMatrix_apply]
  exact Nat.le_of_mul_le_mul_left (by nlinarith) hd_pos

theorem FiniteGGRAngle.assocCoxeterMatrix_ne_zero (ang : FiniteGGRAngle M) (r t : B) :
    ang.assocCoxeterMatrix r t ≠ 0 := by
  by_cases h : r = t
  · subst h; simp
  · exact Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) (ang.two_le_assocCoxeterMatrix h))

theorem FiniteGGRAngle.assocCoxeterMatrix_dvd (ang : FiniteGGRAngle M) (r t : B) :
    ang.assocCoxeterMatrix r t ∣ M r t :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

/-- The associated Coxeter graph `\widetilde{G}` of `ang : FiniteGGRAngle M` (`§3.2`). -/
@[expose] def FiniteGGRAngle.assocGraph (ang : FiniteGGRAngle M) : SimpleGraph B :=
  ang.assocCoxeterMatrix.graph

theorem FiniteGGRAngle.assocGraph_def (ang : FiniteGGRAngle M) :
    ang.assocGraph = ang.assocCoxeterMatrix.graph :=
  rfl

/-- Two distinct vertices `r ≠ t` are adjacent in `ang.assocGraph` iff `2 * ang.k r t < M r t`
(equivalently `ang.k r t ≠ M r t / 2`). -/
@[simp]
theorem FiniteGGRAngle.assocGraph_adj_iff (ang : FiniteGGRAngle M) {r t : B} :
    ang.assocGraph.Adj r t ↔ r ≠ t ∧ 2 * ang.k r t < M r t := by
  rw [FiniteGGRAngle.assocGraph_def, CoxeterMatrix.graph_adj, assocCoxeterMatrix_apply]
  refine and_congr_right fun hrt ↦ ?_
  set d := Nat.gcd (M r t) (ang.k r t)
  have hmulM : d * (M r t / d) = M r t := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hmulk : d * (ang.k r t / d) = ang.k r t := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hkdiv : 1 ≤ ang.k r t / d := Nat.div_pos
    (Nat.le_of_dvd (ang.pos hrt) (Nat.gcd_dvd_right _ _))
    (Nat.gcd_pos_of_pos_right _ (ang.pos hrt))
  have h2le := ang.two_mul_le hrt
  constructor
  · intro hne; by_contra hnot
    have heq : 2 * ang.k r t = M r t := by omega
    have hd_eq : d = ang.k r t := Nat.gcd_eq_right ⟨2, by linarith⟩
    rw [hd_eq, ← heq, Nat.mul_div_cancel _ (ang.pos hrt)] at hne
    exact hne rfl
  · intro hlt h2; rw [h2] at hmulM
    have : ang.k r t < d := by omega
    nlinarith

/-- **Remark 3.6(1)**: `ang.assocGraph` is a subgraph of `M.graph`. -/
theorem FiniteGGRAngle.assocGraph_le (ang : FiniteGGRAngle M) : ang.assocGraph ≤ M.graph := by
  intro r t hadj
  rw [ang.assocGraph_adj_iff] at hadj; rw [CoxeterMatrix.graph_adj]
  have := ang.one_le hadj.1; exact ⟨hadj.1, by omega⟩

/-- **Remark 3.6(3)**: The canonical surjective quotient homomorphism `W →* \widetilde{W}`
onto `ang.assocCoxeterMatrix.Group`. -/
noncomputable def FiniteGGRAngle.assocQuotHom (cs : CoxeterSystem M W) (ang : FiniteGGRAngle M) :
    W →* ang.assocCoxeterMatrix.Group :=
  cs.lift ⟨ang.assocCoxeterMatrix.simple, fun r t ↦ by
    obtain ⟨q, hq⟩ := ang.assocCoxeterMatrix_dvd r t
    rw [hq, pow_mul, ← CoxeterMatrix.toCoxeterSystem_simple,
      ang.assocCoxeterMatrix.toCoxeterSystem.simple_mul_simple_pow, one_pow]⟩

@[simp]
theorem FiniteGGRAngle.assocQuotHom_simple (cs : CoxeterSystem M W) (ang : FiniteGGRAngle M)
    (r : B) :
    ang.assocQuotHom cs (cs.simple r) = ang.assocCoxeterMatrix.simple r :=
  cs.lift_apply_simple _ r

theorem FiniteGGRAngle.assocQuotHom_surjective (cs : CoxeterSystem M W)
    (ang : FiniteGGRAngle M) :
    Function.Surjective (ang.assocQuotHom cs) := fun w ↦
  ang.assocCoxeterMatrix.toCoxeterSystem.simple_induction
    (p := fun y ↦ ∃ a, ang.assocQuotHom cs a = y) w
    (fun r ↦ ⟨cs.simple r, ang.assocQuotHom_simple cs r⟩)
    ⟨1, map_one _⟩
    (fun _ _ ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ ↦ ⟨w₁ * w₂, by rw [map_mul, h₁, h₂]⟩)

/-- Reduced angle datum `\widetilde{k}_{rt} = k_{rt} / gcd(M_{rt}, k_{rt})` for
`ang.assocCoxeterMatrix`. -/
@[expose] def FiniteGGRAngle.quotAngle (ang : FiniteGGRAngle M) :
    FiniteGGRAngle ang.assocCoxeterMatrix where
  k r t := ang.k r t / Nat.gcd (M r t) (ang.k r t)
  k_symm r t := by rw [M.symmetric r t, ang.k_symm r t]
  k_diag r := by simp
  one_le {r t} hrt :=
    Nat.div_pos (Nat.le_of_dvd (ang.pos hrt) (Nat.gcd_dvd_right _ _))
      (Nat.gcd_pos_of_pos_right _ (ang.pos hrt))
  two_mul_le {r t} hrt := by
    set d := Nat.gcd (M r t) (ang.k r t)
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (ang.pos hrt)
    have hmulk : d * (ang.k r t / d) = ang.k r t := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hmulM : d * (M r t / d) = M r t := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    rw [ang.assocCoxeterMatrix_apply]
    refine Nat.le_of_mul_le_mul_left ?_ hd_pos
    calc d * (2 * (ang.k r t / d)) = 2 * (d * (ang.k r t / d)) := by ring
      _ = 2 * ang.k r t := by rw [hmulk]
      _ ≤ M r t := ang.two_mul_le hrt
      _ = d * (M r t / d) := hmulM.symm

@[simp]
theorem FiniteGGRAngle.quotAngle_k (ang : FiniteGGRAngle M) (r t : B) :
    ang.quotAngle.k r t = ang.k r t / Nat.gcd (M r t) (ang.k r t) :=
  rfl

/-- Reduced GGR parameters `(\widetilde{k}_{rt}, a_r^t)` for `c.assocCoxeterMatrix`. -/
@[expose] def FiniteGGRCoeff.quotCoeff (c : FiniteGGRCoeff M) :
    FiniteGGRCoeff c.assocCoxeterMatrix where
  toFiniteGGRAngle := c.toFiniteGGRAngle.quotAngle
  a := c.a
  a_diag := c.a_diag

@[simp]
theorem FiniteGGRCoeff.quotCoeff_k (c : FiniteGGRCoeff M) (r t : B) :
    c.quotCoeff.k r t = c.k r t / Nat.gcd (M r t) (c.k r t) :=
  rfl

@[simp]
theorem FiniteGGRCoeff.quotCoeff_a (c : FiniteGGRCoeff M) (r t : B) :
    c.quotCoeff.a r t = c.a r t :=
  rfl

/-- **Remark 3.6(4)**: The representation `ggrRep cs c` factors through `c.assocQuotHom cs` via
`ggrRep c.assocCoxeterMatrix.toCoxeterSystem c.quotCoeff`. -/
theorem ggrRep_eq_comp_assocQuotHom (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) :
    ggrRep cs c =
      (ggrRep c.assocCoxeterMatrix.toCoxeterSystem c.quotCoeff).comp (c.assocQuotHom cs) := by
  refine cs.ext_simple fun r ↦ ?_
  rw [ggrRep_simple, MonoidHom.comp_apply, c.toFiniteGGRAngle.assocQuotHom_simple,
    ← CoxeterMatrix.toCoxeterSystem_simple, ggrRep_simple]
  refine Finsupp.basisSingleOne.ext fun t ↦ ?_
  rw [Finsupp.coe_basisSingleOne]
  by_cases hrt : r = t
  · subst hrt; simp
  · simp only [ggrSimpleEnd_single_of_ne _ hrt]
    have hangle : (c.k r t : ℝ) * Real.pi / (M r t : ℝ) =
        ((c.quotCoeff.k r t : ℕ) : ℝ) * Real.pi / (c.assocCoxeterMatrix r t : ℝ) := by
      change (c.k r t : ℝ) * Real.pi / (M r t : ℝ) =
        ((c.k r t / Nat.gcd (M r t) (c.k r t) : ℕ) : ℝ) * Real.pi /
          ((M r t / Nat.gcd (M r t) (c.k r t) : ℕ) : ℝ)
      set d := Nat.gcd (M r t) (c.k r t)
      have hd0 : (d : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_right _ (c.pos hrt)).ne'
      have hM0 : ((M r t / d : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (c.assocCoxeterMatrix_ne_zero r t)
      have hk_eq : (c.k r t : ℝ) = (d : ℝ) * ((c.k r t / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
      have hm_eq : (M r t : ℝ) = (d : ℝ) * ((M r t / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
      rw [hk_eq, hm_eq]; field_simp
    rw [hangle]; rfl

/-- The multiplicative `1`-cocycle on `c.assocGraph` sending an oriented edge `(r, t)` to
`a_t^r / a_r^t` (`§3.2`, Equation `(3.3)`). -/
@[expose] def FiniteGGRCoeff.assocOneCocycle (c : FiniteGGRCoeff M) :
    c.assocGraph.OneCocycle ℂˣ where
  toFun d := c.a d.snd d.fst * (c.a d.fst d.snd)⁻¹
  map_symm' d := by
    change c.a d.fst d.snd * (c.a d.snd d.fst)⁻¹ = (c.a d.snd d.fst * (c.a d.fst d.snd)⁻¹)⁻¹
    rw [mul_inv, inv_inv, mul_comm]

@[simp]
theorem FiniteGGRCoeff.assocOneCocycle_apply (c : FiniteGGRCoeff M) (d : c.assocGraph.Dart) :
    c.assocOneCocycle d = c.a d.snd d.fst * (c.a d.fst d.snd)⁻¹ :=
  rfl

/-- The associated character `χ : H₁(\widetilde{G}) → ℂˣ` of `c : FiniteGGRCoeff M`. -/
@[expose] noncomputable def FiniteGGRCoeff.assocChar (c : FiniteGGRCoeff M) :
    Multiplicative c.assocGraph.FirstHomology →* ℂˣ :=
  c.assocOneCocycle.toHomologyChar

theorem FiniteGGRCoeff.assocChar_def (c : FiniteGGRCoeff M) :
    c.assocChar = c.assocOneCocycle.toHomologyChar :=
  rfl

@[simp]
theorem FiniteGGRCoeff.assocChar_ofAdd_toFirstHomology (c : FiniteGGRCoeff M)
    {u : B} (p : c.assocGraph.Walk u u) :
    c.assocChar (Multiplicative.ofAdd p.toFirstHomology) = c.assocOneCocycle.walkProd p :=
  c.assocOneCocycle.toHomologyChar_ofAdd_toFirstHomology p

end AssociatedGraphAndCharacter

/-! ### Example 3.7: Concrete 4-Vertex Coxeter Graph and Character Evaluation -/

section Example37

/-- Coxeter matrix of Example 3.7 on `Fin 4` with vertices `0 = s, 1 = t, 2 = r, 3 = u`. -/
@[expose] def exampleCoxeterMatrix : CoxeterMatrix (Fin 4) where
  M := !![1, 3, 5, 3;
          3, 1, 6, 4;
          5, 6, 1, 2;
          3, 4, 2, 1]
  isSymm := by ext r t; fin_cases r <;> fin_cases t <;> rfl
  diagonal r := by fin_cases r <;> rfl
  off_diagonal r t := by fin_cases r <;> fin_cases t <;> decide

/-- Angle parameters `(k_{rt})` of Example 3.7. -/
@[expose] def exampleAngle : FiniteGGRAngle exampleCoxeterMatrix where
  k := !![0, 1, 2, 1;
          1, 0, 2, 2;
          2, 2, 0, 1;
          1, 2, 1, 0]
  k_symm r t := by fin_cases r <;> fin_cases t <;> rfl
  k_diag r := by fin_cases r <;> rfl
  one_le {r t} := by fin_cases r <;> fin_cases t <;> decide
  two_mul_le {r t} := by fin_cases r <;> fin_cases t <;> decide

/-- Full GGR parameters `(k_{rt}, a_r^t)` of Example 3.7 with `a_t^r = x` and all other
`a = 1`. -/
@[expose] def exampleCoeff (x : ℂˣ) : FiniteGGRCoeff exampleCoxeterMatrix where
  toFiniteGGRAngle := exampleAngle
  a r t := if r = 1 ∧ t = 2 then x else 1
  a_diag r := by fin_cases r <;> simp

theorem exampleAngle_assocGraph_adj (i j : Fin 4) :
    exampleAngle.assocGraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
      (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
  rw [FiniteGGRAngle.assocGraph_adj_iff]
  fin_cases i <;> fin_cases j <;> decide

theorem exampleAngle_assocGraph_connected : exampleAngle.assocGraph.Connected := by
  have hreach : ∀ i : Fin 4, exampleAngle.assocGraph.Reachable 0 i := fun i ↦ by
    fin_cases i
    · exact SimpleGraph.Reachable.refl 0
    · exact (exampleAngle_assocGraph_adj 0 1 |>.mpr (by decide)).reachable
    · exact (exampleAngle_assocGraph_adj 0 2 |>.mpr (by decide)).reachable
    · exact (exampleAngle_assocGraph_adj 0 3 |>.mpr (by decide)).reachable
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- The circuit `(s, r, t, s) = (0, 2, 1, 0)` in `exampleAngle.assocGraph`. -/
@[expose] def exampleTriangleWalk : exampleAngle.assocGraph.Walk 0 0 :=
  SimpleGraph.Walk.cons (v := (2 : Fin 4)) (exampleAngle_assocGraph_adj 0 2 |>.mpr (by decide))
    (SimpleGraph.Walk.cons (v := (1 : Fin 4)) (exampleAngle_assocGraph_adj 2 1 |>.mpr (by decide))
      (SimpleGraph.Walk.cons (v := (0 : Fin 4))
        (exampleAngle_assocGraph_adj 1 0 |>.mpr (by decide)) SimpleGraph.Walk.nil))

theorem exampleTriangleWalk_isCycle : exampleTriangleWalk.IsCycle := by
  rw [exampleTriangleWalk, SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨?_, by simp⟩
  rw [SimpleGraph.Walk.isPath_def]; simp

theorem finrank_firstHomology_exampleGraph :
    Module.finrank ℤ exampleAngle.assocGraph.FirstHomology = 1 := by
  classical
  have hed : exampleAngle.assocGraph.edgeFinset = {s(0, 1), s(0, 2), s(0, 3), s(1, 2)} := by
    ext e; induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        exampleAngle_assocGraph_adj, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      omega
  have hcardE : exampleAngle.assocGraph.edgeFinset.card = 4 := by rw [hed]; decide
  have hrank := SimpleGraph.finrank_firstHomology exampleAngle.assocGraph
  have hcyc := exampleAngle_assocGraph_connected.cyclomaticNumber_add_card_verts
  rw [Fintype.card_fin, hcardE] at hcyc
  omega

/-- The circuit `exampleTriangleWalk` spans `H₁(\widetilde{G}; ℤ)`. -/
theorem span_exampleTriangleWalk_eq_top :
    Submodule.span ℤ {exampleTriangleWalk.toFirstHomology} = ⊤ := by
  classical
  let G := exampleAngle.assocGraph
  let O : Set G.Dart := {d : G.Dart | d.fst < d.snd}
  have hO : G.toSerreGraph.IsOrientation O :=
    (TauCeti.SerreGraph.isOrientation_iff G.toSerreGraph O).mpr fun d ↦ by
      change d.fst < d.snd ↔ ¬ d.snd < d.fst
      exact ⟨fun h h' ↦ lt_asymm h h', fun h ↦ lt_of_le_of_ne (not_lt.mp h) d.fst_ne_snd⟩
  let d₀₁ : G.Dart := ⟨(0, 1), exampleAngle_assocGraph_adj 0 1 |>.mpr (by decide)⟩
  let d₀₂ : G.Dart := ⟨(0, 2), exampleAngle_assocGraph_adj 0 2 |>.mpr (by decide)⟩
  let d₀₃ : G.Dart := ⟨(0, 3), exampleAngle_assocGraph_adj 0 3 |>.mpr (by decide)⟩
  let d₁₂ : G.Dart := ⟨(1, 2), exampleAngle_assocGraph_adj 1 2 |>.mpr (by decide)⟩
  let o₀₁ : O := ⟨d₀₁, by decide⟩
  let o₀₂ : O := ⟨d₀₂, by decide⟩
  let o₀₃ : O := ⟨d₀₃, by decide⟩
  let o₁₂ : O := ⟨d₁₂, by decide⟩
  have hO_cases : ∀ d : O, d = o₀₁ ∨ d = o₀₂ ∨ d = o₀₃ ∨ d = o₁₂ := by
    rintro ⟨⟨⟨u, v⟩, huv⟩, hlt⟩
    have hadj := (exampleAngle_assocGraph_adj u v).mp huv
    have hlt' : u < v := hlt
    fin_cases u <;> fin_cases v
    all_goals simp_all [o₀₁, o₀₂, o₀₃, o₁₂, d₀₁, d₀₂, d₀₃, d₁₂]
  refine eq_top_iff.mpr fun z _ ↦ ?_
  let f := G.chainOneEquivFinsupp hO z.1
  have hf_eq : f = Finsupp.single o₀₁ (f o₀₁) + Finsupp.single o₀₂ (f o₀₂) +
      Finsupp.single o₀₃ (f o₀₃) + Finsupp.single o₁₂ (f o₁₂) := by
    ext d
    rcases hO_cases d with rfl | rfl | rfl | rfl <;>
      simp [Subtype.ext_iff, SimpleGraph.Dart.ext_iff,
        o₀₁, o₀₂, o₀₃, o₁₂, d₀₁, d₀₂, d₀₃, d₁₂]
  have hz1 : z.1 = f o₀₁ • G.orientedEdge d₀₁ + f o₀₂ • G.orientedEdge d₀₂ +
      f o₀₃ • G.orientedEdge d₀₃ + f o₁₂ • G.orientedEdge d₁₂ := by
    have := congrArg (G.chainOneEquivFinsupp hO).symm hf_eq
    rw [LinearEquiv.symm_apply_apply, map_add, map_add, map_add,
      G.chainOneEquivFinsupp_symm_single, G.chainOneEquivFinsupp_symm_single,
      G.chainOneEquivFinsupp_symm_single, G.chainOneEquivFinsupp_symm_single] at this
    exact this
  have hbd : G.chainBoundary z.1 = 0 := (G.mem_firstHomology_iff z.1).mp z.2
  rw [hz1, map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
    G.chainBoundary_orientedEdge, G.chainBoundary_orientedEdge,
    G.chainBoundary_orientedEdge, G.chainBoundary_orientedEdge] at hbd
  have h3 := congrArg (fun g : Fin 4 →₀ ℤ ↦ g 3) hbd
  have h2 := congrArg (fun g : Fin 4 →₀ ℤ ↦ g 2) hbd
  have h1 := congrArg (fun g : Fin 4 →₀ ℤ ↦ g 1) hbd
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_apply,
    Finsupp.zero_apply, smul_eq_mul, d₀₁, d₀₂, d₀₃, d₁₂] at h3 h2 h1
  norm_num at h3 h2 h1
  have hc3 : f o₀₃ = 0 := by omega
  have hc2 : f o₀₂ = -f o₁₂ := by omega
  have hc1 : f o₀₁ = f o₁₂ := by omega
  have htri : exampleTriangleWalk.toChainOne =
      G.orientedEdge d₀₂ - G.orientedEdge d₁₂ - G.orientedEdge d₀₁ := by
    simp only [exampleTriangleWalk, SimpleGraph.Walk.toChainOne_cons,
      SimpleGraph.Walk.toChainOne_nil, add_zero, SimpleGraph.orientedEdgeOfAdj_def]
    have h21 : (⟨(2, 1), exampleAngle_assocGraph_adj 2 1 |>.mpr (by decide)⟩ : G.Dart) =
        d₁₂.symm := rfl
    have h10 : (⟨(1, 0), exampleAngle_assocGraph_adj 1 0 |>.mpr (by decide)⟩ : G.Dart) =
        d₀₁.symm := rfl
    rw [show (⟨(0, 2), _⟩ : G.Dart) = d₀₂ from rfl, h21, h10,
      G.orientedEdge_symm, G.orientedEdge_symm]
    abel
  have hzeq : z = (-f o₁₂) • exampleTriangleWalk.toFirstHomology := by
    apply Subtype.ext
    rw [AddSubgroupClass.coe_zsmul, SimpleGraph.Walk.coe_toFirstHomology,
      htri, hz1, hc3, hc2, hc1]
    simp only [zero_zsmul, add_zero, smul_sub, neg_zsmul]
    abel
  rw [hzeq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- The homology group `H₁(\widetilde{G}; ℤ)` in Example 3.7 is isomorphic to `ℤ` via the
generator `exampleTriangleWalk.toFirstHomology`. -/
noncomputable def exampleFirstHomologyEquivInt :
    ℤ ≃ₗ[ℤ] exampleAngle.assocGraph.FirstHomology := by
  have hli : LinearIndependent ℤ (fun _ : Unit ↦ exampleTriangleWalk.toFirstHomology) :=
    Fintype.linearIndependent_iff.mpr fun f hf _ ↦ by
      have hf' : f () • exampleTriangleWalk.toFirstHomology = 0 := by simpa using hf
      exact (smul_eq_zero.mp hf').resolve_right
        exampleTriangleWalk_isCycle.toFirstHomology_ne_zero
  have hsp : ⊤ ≤ Submodule.span ℤ
      (Set.range fun _ : Unit ↦ exampleTriangleWalk.toFirstHomology) := by
    rw [Set.range_const, span_exampleTriangleWalk_eq_top]
  exact (LinearEquiv.funUnique Unit ℤ ℤ).symm.trans (Module.Basis.mk hli hsp).equivFun.symm

/-- **Example 3.7**: For `c = exampleCoeff x`, evaluating `c.assocChar` on the circuit
`(s, r, t, s) = (0, 2, 1, 0)` gives `x`. -/
@[simp]
theorem exampleCoeff_assocChar_triangle (x : ℂˣ) :
    (exampleCoeff x).assocChar
      (Multiplicative.ofAdd exampleTriangleWalk.toFirstHomology) = x := by
  refine ((exampleCoeff x).assocChar_ofAdd_toFirstHomology exampleTriangleWalk).trans ?_
  simp [exampleTriangleWalk, exampleCoeff]

end Example37

end Papers.arxiv_2306_12846

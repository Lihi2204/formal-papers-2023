module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Giuseppe Ruzzi, Ezio
   Vasselli, "Where Charged Sectors are Localizable: A Viewpoint from Covariant Cohomology",
   arXiv:2306.08449, https://arxiv.org/abs/2306.08449, DOI:
   https://doi.org/10.1007/s00220-023-04919-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08449.Cocycle

import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Localized, Transportable, and Covariant Net Morphisms

Formalization of Section 3.3 (, equations `(c:1)`–`(c:3)`, Lemmas `c:2` and `c:4`,
and intertwiner compatibility) of *Where Charged Sectors are Localizable: A Viewpoint from
Covariant Cohomology* (`arXiv:2306.08449`), under standard Lean axioms.

## Main declarations

* `perpWitness`, `perp_perpWitness`, `perpWitness_perp`
* `CovariantCocycle.rhoAt`, `CovariantCocycle.rhoAtStarAlgEquiv`,
  `CovariantCocycle.rhoAtStarAlgHom`, `CovariantCocycle.rhoAt_eq_of_perp`,
  `CovariantCocycle.rhoAt_eq_of_le`, `CovariantCocycle.rhoAt_mem_globalCStar`,
  `CovariantCocycle.rhoAt_mem_globalVN`, `CovariantCocycle.rhoAt_list_prod`
* `CovariantCocycle.rhoAt_eq_self_of_perp`, `CovariantCocycle.rhoAt_mem_alg_of_le`,
  `CovariantCocycle.transporter_mem_alg_of_le`, `CovariantCocycle.transporter_mul_rhoAt`,
  `CovariantCocycle.conj_transporter_rhoAt`, `CovariantCocycle.op_mul_rhoAt`,
  `CovariantCocycle.ad_op_rhoAt`
* `CovariantCocycle.covRep`, `CovariantCocycle.covRepHom`,
  `CovariantCocycle.covRep_mul`, `CovariantCocycle.transporter_mul_covRep`,
  `CovariantCocycle.covRep_mul_rhoAt`
* `unitCocycle_rhoAt`, `unitCocycle_covRep`
* `Intertwiner.intertwine_transporter`, `Intertwiner.app_mul_rhoAt`,
  `Intertwiner.app_mul_covRep`
-/

@[expose] public section

namespace Papers.arxiv_2306_08449

open scoped Papers.arxiv_2306_08449

universe uK uP uH

/-! ### Canonical causal-complement witness -/

section PerpWitness
variable {K : Type uK} [CausalPoset K]

/-- Canonical choice of an element `c ∈ K` causally disjoint from `a`. -/
noncomputable def perpWitness (a : K) : K :=
  (CausalPoset.exists_perp a).choose

theorem perpWitness_perp (a : K) : CausalPoset.perp a (perpWitness a) :=
  (CausalPoset.exists_perp a).choose_spec

theorem perp_perpWitness (a : K) : CausalPoset.perp (perpWitness a) a :=
  CausalPoset.perp_symm (perpWitness_perp a)

end PerpWitness

/-! ### Localized net morphisms `ρ^(o)` (eq. `c:1`) -/

namespace CovariantCocycle

section RhoAt
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H} (X : CovariantCocycle net)

/-- Localized net morphism `ρ^(o)_a(A) := X_{p_{o, a~}} A X_{p_{a~, o}}` attached to a covariant
1-cocycle `X`, reference region `o`, localization region `a`, and canonical witness
`a~ = perpWitness a ⊥ a`. -/
noncomputable def rhoAt (o a : K) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  X.transporter (perpWitness a) o * A * star (X.transporter (perpWitness a) o)

theorem rhoAt_def (o a : K) (A : H →L[ℂ] H) :
    X.rhoAt o a A =
      X.transporter (perpWitness a) o * A * star (X.transporter (perpWitness a) o) :=
  rfl

/-- `X.rhoAt o a` bundled as a `⋆`-algebra equivalence on `B(H)`. -/
noncomputable def rhoAtStarAlgEquiv (o a : K) : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H) :=
  Unitary.conjStarAlgAut ℂ (H →L[ℂ] H)
    ⟨X.transporter (perpWitness a) o, X.transporter_mem_unitary _ _⟩

/-- `X.rhoAt o a` bundled as a unital `⋆`-algebra endomorphism of `B(H)`. -/
noncomputable def rhoAtStarAlgHom (o a : K) : (H →L[ℂ] H) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  (X.rhoAtStarAlgEquiv o a).toStarAlgHom

@[simp]
theorem rhoAtStarAlgEquiv_apply (o a : K) (A : H →L[ℂ] H) :
    X.rhoAtStarAlgEquiv o a A = X.rhoAt o a A :=
  rfl

@[simp]
theorem rhoAtStarAlgEquiv_symm_apply (o a : K) (A : H →L[ℂ] H) :
    (X.rhoAtStarAlgEquiv o a).symm A =
      X.transporter o (perpWitness a) * A * X.transporter (perpWitness a) o := by
  change star (X.transporter (perpWitness a) o) * A * X.transporter (perpWitness a) o = _
  rw [X.star_transporter]

@[simp]
theorem rhoAtStarAlgHom_apply (o a : K) (A : H →L[ℂ] H) :
    X.rhoAtStarAlgHom o a A = X.rhoAt o a A :=
  rfl

@[simp] theorem rhoAt_zero (o a : K) : X.rhoAt o a 0 = 0 :=
  map_zero (X.rhoAtStarAlgEquiv o a)

@[simp] theorem rhoAt_one (o a : K) : X.rhoAt o a 1 = 1 :=
  map_one (X.rhoAtStarAlgEquiv o a)

@[simp] theorem rhoAt_add (o a : K) (A B : H →L[ℂ] H) :
    X.rhoAt o a (A + B) = X.rhoAt o a A + X.rhoAt o a B :=
  map_add (X.rhoAtStarAlgEquiv o a) A B

@[simp] theorem rhoAt_neg (o a : K) (A : H →L[ℂ] H) :
    X.rhoAt o a (-A) = -X.rhoAt o a A :=
  map_neg (X.rhoAtStarAlgEquiv o a) A

@[simp] theorem rhoAt_sub (o a : K) (A B : H →L[ℂ] H) :
    X.rhoAt o a (A - B) = X.rhoAt o a A - X.rhoAt o a B :=
  map_sub (X.rhoAtStarAlgEquiv o a) A B

@[simp] theorem rhoAt_smul (o a : K) (c : ℂ) (A : H →L[ℂ] H) :
    X.rhoAt o a (c • A) = c • X.rhoAt o a A :=
  map_smul (X.rhoAtStarAlgEquiv o a) c A

@[simp] theorem rhoAt_mul (o a : K) (A B : H →L[ℂ] H) :
    X.rhoAt o a (A * B) = X.rhoAt o a A * X.rhoAt o a B :=
  map_mul (X.rhoAtStarAlgEquiv o a) A B

@[simp] theorem rhoAt_star (o a : K) (A : H →L[ℂ] H) :
    X.rhoAt o a (star A) = star (X.rhoAt o a A) :=
  map_star (X.rhoAtStarAlgEquiv o a) A

@[simp]
theorem norm_rhoAt (o a : K) (A : H →L[ℂ] H) : ‖X.rhoAt o a A‖ = ‖A‖ := by
  rw [rhoAt_def,
    CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (X.transporter_mem_unitary _ _)),
    CStarRing.norm_mem_unitary_mul _ (X.transporter_mem_unitary _ _)]

theorem rhoAt_injective (o a : K) : Function.Injective (X.rhoAt o a) :=
  (X.rhoAtStarAlgEquiv o a).injective

@[simp]
theorem rhoAt_mem_unitary_iff {o a : K} {U : H →L[ℂ] H} :
    X.rhoAt o a U ∈ unitary (H →L[ℂ] H) ↔ U ∈ unitary (H →L[ℂ] H) :=
  ⟨fun h => by
    simpa only [← rhoAtStarAlgEquiv_apply, EquivLike.coe_coe] using
      (X.rhoAtStarAlgEquiv o a).symm_apply_apply U ▸
        Unitary.map_mem (X.rhoAtStarAlgEquiv o a).symm h,
    fun h => Unitary.map_mem (X.rhoAtStarAlgEquiv o a) h⟩

theorem rhoAt_mem_unitary {o a : K} {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) :
    X.rhoAt o a U ∈ unitary (H →L[ℂ] H) :=
  X.rhoAt_mem_unitary_iff.mpr hU

@[simp]
theorem rhoAt_isStarProjection_iff {o a : K} {E : H →L[ℂ] H} :
    IsStarProjection (X.rhoAt o a E) ↔ IsStarProjection E :=
  ⟨fun h => by
    simpa only [← rhoAtStarAlgEquiv_apply] using
      (X.rhoAtStarAlgEquiv o a).symm_apply_apply E ▸ h.map (X.rhoAtStarAlgEquiv o a).symm,
    fun h => h.map (X.rhoAtStarAlgEquiv o a)⟩

theorem rhoAt_isStarProjection {o a : K} {E : H →L[ℂ] H} (hE : IsStarProjection E) :
    IsStarProjection (X.rhoAt o a E) :=
  X.rhoAt_isStarProjection_iff.mpr hE

@[simp]
theorem rhoAt_commute_iff {o a : K} {A B : H →L[ℂ] H} :
    Commute (X.rhoAt o a A) (X.rhoAt o a B) ↔ Commute A B :=
  ⟨fun h => X.rhoAt_injective o a (by simpa only [rhoAt_mul] using h.eq),
    fun h => by rw [Commute, SemiconjBy, ← rhoAt_mul, h.eq, rhoAt_mul]⟩

theorem rhoAt_commute {o a : K} {A B : H →L[ℂ] H} (h : Commute A B) :
    Commute (X.rhoAt o a A) (X.rhoAt o a B) :=
  X.rhoAt_commute_iff.mpr h

/-- Independence of transporter conjugation from the choice of `c ⊥ a` for `A ∈ 𝒜(a)`. -/
theorem conj_transporter_eq_of_perp {o a c₁ c₂ : K}
    (hc₁ : CausalPoset.perp c₁ a) (hc₂ : CausalPoset.perp c₂ a)
    {A : H →L[ℂ] H} (hA : A ∈ net.alg a) :
    X.transporter c₁ o * A * star (X.transporter c₁ o) =
      X.transporter c₂ o * A * star (X.transporter c₂ o) := by
  obtain ⟨p, hp⟩ := CausalPoset.k6_complement a c₁ c₂ hc₁ hc₂
  have hcomm : X.transporter c₁ c₂ * A = A * X.transporter c₁ c₂ := by
    rw [← X.evalPath_eq_transporter p]
    exact X.commute_of_inSet_perp hp hA
  calc X.transporter c₁ o * A * star (X.transporter c₁ o)
      = (X.transporter c₂ o * X.transporter c₁ c₂) * A *
          star (X.transporter c₂ o * X.transporter c₁ c₂) := by
          rw [X.transporter_comp c₁ c₂ o]
    _ = X.transporter c₂ o * (X.transporter c₁ c₂ * A) *
          (star (X.transporter c₁ c₂) * star (X.transporter c₂ o)) := by
          simp only [star_mul, mul_assoc]
    _ = X.transporter c₂ o * (A * (X.transporter c₁ c₂ * star (X.transporter c₁ c₂))) *
          star (X.transporter c₂ o) := by
          rw [hcomm]; simp only [mul_assoc]
    _ = X.transporter c₂ o * A * star (X.transporter c₂ o) := by
          rw [X.transporter_mul_star, mul_one]

/-- Well-definedness of `ρ^(o)_a(A)` (`eq. c:1`): any `c ⊥ a` computes `X.rhoAt o a A` for
`A ∈ 𝒜(a)`. -/
theorem rhoAt_eq_of_perp {o a c : K} (hc : CausalPoset.perp c a)
    {A : H →L[ℂ] H} (hA : A ∈ net.alg a) :
    X.rhoAt o a A = X.transporter c o * A * star (X.transporter c o) :=
  X.conj_transporter_eq_of_perp (perp_perpWitness a) hc hA

/-- Path form of `rhoAt_eq_of_perp`: for any `c ⊥ a` and `p : c → o`,
`ρ^(o)_a(A) = X_p A X_p^*`. -/
theorem rhoAt_eq_conj_evalPath {o a c : K} (hc : CausalPoset.perp c a) (p : CausalPath K c o)
    {A : H →L[ℂ] H} (hA : A ∈ net.alg a) :
    X.rhoAt o a A = X.evalPath p * A * star (X.evalPath p) := by
  rw [X.rhoAt_eq_of_perp hc hA, X.evalPath_eq_transporter p]

/-- Compatibility (`eq. endAK`): if `a ≤ a'` and `A ∈ 𝒜(a)`, then `ρ^(o)_{a'}(A) = ρ^(o)_a(A)`. -/
theorem rhoAt_eq_of_le {o a a' : K} (h : a ≤ a') {A : H →L[ℂ] H} (hA : A ∈ net.alg a) :
    X.rhoAt o a' A = X.rhoAt o a A := by
  have hc : CausalPoset.perp (perpWitness a') a :=
    CausalPoset.perp_right_mono (perp_perpWitness a') h
  rw [X.rhoAt_eq_of_perp hc hA, rhoAt_def]

/-- `ρ^(o)_a(A)` belongs to the global `C^*`-algebra `𝒜(K)` for every `A ∈ 𝒜(a)`. -/
theorem rhoAt_mem_globalCStar (o : K) {a : K} {A : H →L[ℂ] H} (hA : A ∈ net.alg a) :
    X.rhoAt o a A ∈ net.globalCStar :=
  mul_mem
    (mul_mem (X.transporter_mem_globalCStar (perpWitness a) o) (net.mem_globalCStar_of_mem hA))
    (star_mem (X.transporter_mem_globalCStar (perpWitness a) o))

/-- `ρ^(o)_a(A)` belongs to the global von Neumann algebra `𝒜(K)''` for every `A ∈ 𝒜(a)`. -/
theorem rhoAt_mem_globalVN (o : K) {a : K} {A : H →L[ℂ] H} (hA : A ∈ net.alg a) :
    X.rhoAt o a A ∈ net.globalVN :=
  net.mem_globalVN_of_mem_globalCStar (X.rhoAt_mem_globalCStar o hA)

/-- Multi-region finite product extension: whenever a common `c` is causally disjoint from all
regions in `l`, `(∏ p ∈ l, ρ^(o)_{p.1}(p.2)) = X_{p_{o,c}} (∏ p ∈ l, p.2) X_{p_{c,o}}`. -/
theorem rhoAt_list_prod (o c : K) (l : List (K × (H →L[ℂ] H)))
    (hl : ∀ p ∈ l, CausalPoset.perp c p.1 ∧ p.2 ∈ net.alg p.1) :
    (l.map fun p => X.rhoAt o p.1 p.2).prod =
      X.transporter c o * (l.map Prod.snd).prod * star (X.transporter c o) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := hl p List.mem_cons_self
    have hl' : ∀ q ∈ l, CausalPoset.perp c q.1 ∧ q.2 ∈ net.alg q.1 :=
      fun q hq => hl q (List.mem_cons_of_mem p hq)
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      X.rhoAt_eq_of_perp hp.1 hp.2, ih hl']
    calc (X.transporter c o * p.2 * star (X.transporter c o)) *
          (X.transporter c o * (l.map Prod.snd).prod * star (X.transporter c o))
        = X.transporter c o * p.2 * (star (X.transporter c o) * X.transporter c o) *
            (l.map Prod.snd).prod * star (X.transporter c o) := by simp only [mul_assoc]
      _ = X.transporter c o * (p.2 * (l.map Prod.snd).prod) * star (X.transporter c o) := by
            rw [X.star_transporter_mul, mul_one]; simp only [mul_assoc]

/-- Independence of the multi-region product formula from the common complement `c`. -/
theorem conj_transporter_list_prod_eq (o c₁ c₂ : K) (l : List (K × (H →L[ℂ] H)))
    (h₁ : ∀ p ∈ l, CausalPoset.perp c₁ p.1 ∧ p.2 ∈ net.alg p.1)
    (h₂ : ∀ p ∈ l, CausalPoset.perp c₂ p.1 ∧ p.2 ∈ net.alg p.1) :
    X.transporter c₁ o * (l.map Prod.snd).prod * star (X.transporter c₁ o) =
      X.transporter c₂ o * (l.map Prod.snd).prod * star (X.transporter c₂ o) := by
  rw [← X.rhoAt_list_prod o c₁ l h₁, X.rhoAt_list_prod o c₂ l h₂]

end RhoAt

/-! ### Localization, transportability, and cocycle covariance (`Lemma c:2`) -/

section LemmaC2
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H} (X : CovariantCocycle net)

/-- **Lemma (`c:2` (i))**: if `a ⊥ o` and `A ∈ 𝒜(a)`, then `ρ^(o)_a(A) = A`. -/
theorem rhoAt_eq_self_of_perp {o a : K} (h : CausalPoset.perp a o)
    {A : H →L[ℂ] H} (hA : A ∈ net.alg a) : X.rhoAt o a A = A := by
  obtain ⟨c, hca, _⟩ := (CausalPoset.k4 a o).1 h
  obtain ⟨p, hp⟩ := CausalPoset.k6_complement a c o hca (CausalPoset.perp_symm h)
  rw [X.rhoAt_eq_conj_evalPath hca p hA, X.commute_of_inSet_perp hp hA,
    mul_assoc, X.evalPath_mul_star, mul_one]

/-- **Lemma (`c:2` (ii))**: if `o ≤ o'` and `A ∈ 𝒜(o')`, then `ρ^(o)_{o'}(A) ∈ 𝒜(o')`. -/
theorem rhoAt_mem_alg_of_le {o o' : K} (ho : o ≤ o')
    {A : H →L[ℂ] H} (hA : A ∈ net.alg o') : X.rhoAt o o' A ∈ net.alg o' := by
  refine net.mem_alg_of_commute_perp (X.rhoAt_mem_globalVN o hA) fun a ha C hC => ?_
  have hao : CausalPoset.perp a o := CausalPoset.perp_right_mono ha ho
  have hC_self : X.rhoAt o a C = C := X.rhoAt_eq_self_of_perp hao hC
  obtain ⟨c, hco', hca⟩ := (CausalPoset.k4 o' a).1 (CausalPoset.perp_symm ha)
  have hAC : A * C = C * A := net.causality_comm (CausalPoset.perp_symm ha) hA hC
  calc X.rhoAt o o' A * C
      = X.rhoAt o o' A * X.rhoAt o a C := by rw [hC_self]
    _ = (X.transporter c o * A * star (X.transporter c o)) *
          (X.transporter c o * C * star (X.transporter c o)) := by
          rw [X.rhoAt_eq_of_perp hco' hA, X.rhoAt_eq_of_perp hca hC]
    _ = X.transporter c o * (A * (star (X.transporter c o) * X.transporter c o) * C) *
          star (X.transporter c o) := by simp only [mul_assoc]
    _ = X.transporter c o * (C * A) * star (X.transporter c o) := by
          rw [X.star_transporter_mul, mul_one, hAC]
    _ = X.transporter c o * (C * (star (X.transporter c o) * X.transporter c o) * A) *
          star (X.transporter c o) := by
          rw [X.star_transporter_mul, mul_one]
    _ = (X.transporter c o * C * star (X.transporter c o)) *
          (X.transporter c o * A * star (X.transporter c o)) := by simp only [mul_assoc]
    _ = X.rhoAt o a C * X.rhoAt o o' A := by
          rw [X.rhoAt_eq_of_perp hca hC, X.rhoAt_eq_of_perp hco' hA]
    _ = C * X.rhoAt o o' A := by rw [hC_self]

/-- Localization of `ρ^(o)_a` inside any `b` containing both `o` and `a`. -/
theorem rhoAt_mem_alg_of_le_le {o a b : K} (ho : o ≤ b) (ha : a ≤ b)
    {A : H →L[ℂ] H} (hA : A ∈ net.alg a) : X.rhoAt o a A ∈ net.alg b := by
  rw [← X.rhoAt_eq_of_le ha hA]
  exact X.rhoAt_mem_alg_of_le ho (net.isotony ha hA)

/-- **Lemma (`c:2` (iii))**: charge transport `X_{p_{o',o}} ρ^(o)_a(A) = ρ^(o')_a(A) X_{p_{o',o}}`
for all `A : H →L[ℂ] H` (and in particular `A ∈ 𝒜(a)`). -/
theorem transporter_mul_rhoAt (o o' a : K) (A : H →L[ℂ] H) :
    X.transporter o o' * X.rhoAt o a A = X.rhoAt o' a A * X.transporter o o' := by
  simp only [rhoAt_def]
  calc X.transporter o o' *
        (X.transporter (perpWitness a) o * A * star (X.transporter (perpWitness a) o))
      = (X.transporter o o' * X.transporter (perpWitness a) o) * A *
          star (X.transporter (perpWitness a) o) := by simp only [mul_assoc]
    _ = X.transporter (perpWitness a) o' * A *
          (star (X.transporter (perpWitness a) o) * (star (X.transporter o o') *
            X.transporter o o')) := by
          rw [X.transporter_comp (perpWitness a) o o', X.star_transporter_mul, mul_one]
    _ = (X.transporter (perpWitness a) o' * A *
          star (X.transporter o o' * X.transporter (perpWitness a) o)) *
            X.transporter o o' := by
          simp only [star_mul, mul_assoc]
    _ = (X.transporter (perpWitness a) o' * A * star (X.transporter (perpWitness a) o')) *
          X.transporter o o' := by
          rw [X.transporter_comp (perpWitness a) o o']

/-- Conjugation form of **Lemma (`c:2` (iii))**:
`X_{p_{o',o}} ρ^(o)_a(A) X_{p_{o',o}}^* = ρ^(o')_a(A)`. -/
theorem conj_transporter_rhoAt (o o' a : K) (A : H →L[ℂ] H) :
    X.transporter o o' * X.rhoAt o a A * star (X.transporter o o') = X.rhoAt o' a A := by
  rw [X.transporter_mul_rhoAt o o' a A, mul_assoc, X.transporter_mul_star, mul_one]

/-- Path form of **Lemma (`c:2` (iii))**: for any `p : o → o'`,
`X_p ρ^(o)_a(A) = ρ^(o')_a(A) X_p`. -/
theorem evalPath_mul_rhoAt {o o' : K} (p : CausalPath K o o') (a : K) (A : H →L[ℂ] H) :
    X.evalPath p * X.rhoAt o a A = X.rhoAt o' a A * X.evalPath p := by
  rw [X.evalPath_eq_transporter p, X.transporter_mul_rhoAt o o' a A]

/-- Path conjugation form of **Lemma (`c:2` (iii))**: for any `p : o → o'`,
`X_p ρ^(o)_a(A) X_p^* = ρ^(o')_a(A)`. -/
theorem conj_evalPath_rhoAt {o o' : K} (p : CausalPath K o o') (a : K) (A : H →L[ℂ] H) :
    X.evalPath p * X.rhoAt o a A * star (X.evalPath p) = X.rhoAt o' a A := by
  rw [X.evalPath_eq_transporter p, X.conj_transporter_rhoAt o o' a A]

/-- Local algebra membership of charge transporters: if `o₁ ≤ a` and `o₂ ≤ a`, then
`X(o₁ → o₂) ∈ 𝒜(a)` by localization and relative Haag duality. -/
theorem transporter_mem_alg_of_le {o₁ o₂ a : K} (h₁ : o₁ ≤ a) (h₂ : o₂ ≤ a) :
    X.transporter o₁ o₂ ∈ net.alg a := by
  refine net.mem_alg_of_commute_perp (X.transporter_mem_globalVN o₁ o₂) fun c hc C hC => ?_
  have hc₁ : CausalPoset.perp c o₁ := CausalPoset.perp_right_mono hc h₁
  have hc₂ : CausalPoset.perp c o₂ := CausalPoset.perp_right_mono hc h₂
  calc X.transporter o₁ o₂ * C
      = X.transporter o₁ o₂ * X.rhoAt o₁ c C := by rw [X.rhoAt_eq_self_of_perp hc₁ hC]
    _ = X.rhoAt o₂ c C * X.transporter o₁ o₂ := X.transporter_mul_rhoAt o₁ o₂ c C
    _ = C * X.transporter o₁ o₂ := by rw [X.rhoAt_eq_self_of_perp hc₂ hC]

/-- Factoring `X_b(g)` via the right-degenerate 2-simplex as `α_g⁻¹(X_{g • b}(1)) X_{∂₁ b}(g)`. -/
theorem op_eq_autInv_roberts_mul_vertexOp (g : P) (b : Simplex1 K) :
    X.op g b = net.autInv g (X.roberts (g • b)) * X.vertexOp b.d1 g := by
  have h := X.cocycle_eq (Simplex2.mkDegenRight b) 1 g
  rw [one_mul] at h
  change X.op g b = net.autInv g (X.roberts (g • b)) *
    X.op g (Simplex1.degenWith b.d1 b.supp b.d1_le) at h
  rwa [X.op_eq_vertexOp_of_isDegenerate
    (Simplex1.isDegenerate_degenWith b.d1 b.supp b.d1_le) g] at h

/-- **Lemma (`c:2` (iv))**: `X_b(g) ρ^(∂₁ b)_a(A) = α_g⁻¹(ρ^(g • ∂₀ b)_{g • a}(α_g(A))) X_b(g)`
for every `g : P`, `b : Simplex1 K`, and `A ∈ 𝒜(a)`. -/
theorem op_mul_rhoAt (g : P) (b : Simplex1 K) {a : K} {A : H →L[ℂ] H} (hA : A ∈ net.alg a) :
    X.op g b * X.rhoAt b.d1 a A =
      net.autInv g (X.rhoAt (g • b.d0) (g • a) (net.aut g A)) * X.op g b := by
  let c : K := perpWitness a
  have hc : CausalPoset.perp c a := perp_perpWitness a
  have hgc : CausalPoset.perp (g • c) (g • a) := CausalSymmetry.smul_perp g hc
  have hgA : net.aut g A ∈ net.alg (g • a) := net.aut_mem_alg hA
  have hcomm : X.vertexOp c g * A = A * X.vertexOp c g :=
    net.causality_comm hc (X.vertexOp_mem_alg c g) hA
  have hrob : X.roberts (g • b) = X.transporter (g • b.d1) (g • b.d0) := by
    simpa only [Simplex1.smul_d1, Simplex1.smul_d0] using (X.transporter_single (g • b)).symm
  have hstep1 :
      net.repOp g * X.vertexOp b.d1 g * X.transporter c b.d1 =
        X.transporter (g • c) (g • b.d1) * net.repOp g * X.vertexOp c g :=
    (X.transporter_smul_mul_rep_mul_vertexOp g c b.d1).symm
  have hstep2 :
      net.repOp g * X.vertexOp c g * X.transporter b.d1 c =
        X.transporter (g • b.d1) (g • c) * net.repOp g * X.vertexOp b.d1 g :=
    (X.transporter_smul_mul_rep_mul_vertexOp g b.d1 c).symm
  have hcomp1 : X.roberts (g • b) * X.transporter (g • c) (g • b.d1) =
      X.transporter (g • c) (g • b.d0) := by
    rw [hrob, X.transporter_comp]
  have hcomp2 : X.transporter (g • b.d1) (g • c) =
      star (X.transporter (g • c) (g • b.d0)) * X.roberts (g • b) := by
    rw [hrob, X.star_transporter, X.transporter_comp]
  rw [X.rhoAt_eq_of_perp hgc hgA, X.op_eq_autInv_roberts_mul_vertexOp g b]
  simp only [ObservableNet.autInv_def, rhoAt_def, mul_assoc]
  rw [X.star_transporter (perpWitness a) b.d1]
  change star (net.repOp g) * (X.roberts (g • b) * (net.repOp g * (X.vertexOp b.d1 g *
      (X.transporter c b.d1 * (A * X.transporter b.d1 c))))) = _
  calc star (net.repOp g) * (X.roberts (g • b) * (net.repOp g * (X.vertexOp b.d1 g *
          (X.transporter c b.d1 * (A * X.transporter b.d1 c)))))
      = star (net.repOp g) * (X.roberts (g • b) * ((net.repOp g * X.vertexOp b.d1 g *
          X.transporter c b.d1) * A * X.transporter b.d1 c)) := by simp only [mul_assoc]
    _ = star (net.repOp g) * ((X.roberts (g • b) * X.transporter (g • c) (g • b.d1)) *
          (net.repOp g * (X.vertexOp c g * A) * X.transporter b.d1 c)) := by
          rw [hstep1]; simp only [mul_assoc]
    _ = star (net.repOp g) * (X.transporter (g • c) (g • b.d0) *
          ((net.repOp g * A) * X.vertexOp c g * X.transporter b.d1 c)) := by
          rw [hcomp1, hcomm]; simp only [mul_assoc]
    _ = star (net.repOp g) * (X.transporter (g • c) (g • b.d0) *
          (net.aut g A * (net.repOp g * X.vertexOp c g * X.transporter b.d1 c))) := by
          rw [← net.aut_mul_repOp g A]; simp only [mul_assoc]
    _ = star (net.repOp g) * (X.transporter (g • c) (g • b.d0) *
          (net.aut g A * (star (X.transporter (g • c) (g • b.d0)) *
            (X.roberts (g • b) * (net.repOp g * X.vertexOp b.d1 g))))) := by
          rw [hstep2, hcomp2]; simp only [mul_assoc]
    _ = star (net.repOp g) * (X.transporter (g • c) (g • b.d0) * net.aut g A *
          star (X.transporter (g • c) (g • b.d0))) * (net.repOp g * star (net.repOp g)) *
            X.roberts (g • b) * net.repOp g * X.vertexOp b.d1 g := by
          rw [net.repOp_mul_star, mul_one]; simp only [mul_assoc]
    _ = star (net.repOp g) * (X.transporter (g • c) (g • b.d0) * net.aut g A *
          star (X.transporter (g • c) (g • b.d0))) * net.repOp g *
            (star (net.repOp g) * X.roberts (g • b) * net.repOp g * X.vertexOp b.d1 g) := by
          simp only [mul_assoc]

/-- Conjugation form of **Lemma (`c:2` (iv))**:
`X_b(g) ρ^(∂₁ b)_a(A) X_b(g)^* = α_g⁻¹(ρ^(g • ∂₀ b)_{g • a}(α_g(A)))`. -/
theorem ad_op_rhoAt (g : P) (b : Simplex1 K) {a : K} {A : H →L[ℂ] H} (hA : A ∈ net.alg a) :
    X.op g b * X.rhoAt b.d1 a A * star (X.op g b) =
      net.autInv g (X.rhoAt (g • b.d0) (g • a) (net.aut g A)) := by
  rw [X.op_mul_rhoAt g b hA, mul_assoc, X.op_mul_star_op, mul_one]

/-- Reverse form of **Lemma (`c:2` (iv))** moving `X_b(g)` to the left. -/
theorem autInv_rhoAt_mul_op (g : P) (b : Simplex1 K) {a : K} {A : H →L[ℂ] H}
    (hA : A ∈ net.alg a) :
    net.autInv g (X.rhoAt (g • b.d0) (g • a) (net.aut g A)) * X.op g b =
      X.op g b * X.rhoAt b.d1 a A :=
  (X.op_mul_rhoAt g b hA).symm

/-- Adjoint-cocycle form of **Lemma (`c:2` (iv))**. -/
theorem star_op_mul_autInv_rhoAt (g : P) (b : Simplex1 K) {a : K} {A : H →L[ℂ] H}
    (hA : A ∈ net.alg a) :
    star (X.op g b) * net.autInv g (X.rhoAt (g • b.d0) (g • a) (net.aut g A)) =
      X.rhoAt b.d1 a A * star (X.op g b) := by
  rw [← X.ad_op_rhoAt g b hA, ← mul_assoc, ← mul_assoc, X.star_op_mul_op, one_mul]

/-- Specialization of **Lemma (`c:2` (iv))** to `α_g⁻¹(B)` for `B ∈ 𝒜(g • a)`. -/
theorem op_mul_rhoAt_autInv (g : P) (b : Simplex1 K) {a : K} {B : H →L[ℂ] H}
    (hB : B ∈ net.alg (g • a)) :
    X.op g b * X.rhoAt b.d1 a (net.autInv g B) =
      net.autInv g (X.rhoAt (g • b.d0) (g • a) B) * X.op g b := by
  simpa only [ObservableNet.aut_autInv] using X.op_mul_rhoAt g b (net.autInv_mem_alg hB)

end LemmaC2

/-! ### Covariant symmetry representation `U^ρ_o` (`eq. c:3`) and `Lemma c:4` -/

section CovariantRep
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H} (X : CovariantCocycle net)

/-- Covariant symmetry representation `U^ρ_o(g) := X_{p_{o, g • o}} U(g) X_o(g)` (`eq. c:3`). -/
noncomputable def covRep (o : K) (g : P) : H →L[ℂ] H :=
  X.transporter (g • o) o * net.repOp g * X.vertexOp o g

theorem covRep_def (o : K) (g : P) :
    X.covRep o g = X.transporter (g • o) o * net.repOp g * X.vertexOp o g :=
  rfl

@[simp]
theorem covRep_mem_unitary (o : K) (g : P) : X.covRep o g ∈ unitary (H →L[ℂ] H) :=
  mul_mem (mul_mem (X.transporter_mem_unitary _ _) (net.repOp_mem_unitary g))
    (X.vertexOp_mem_unitary o g)

theorem star_covRep_mul (o : K) (g : P) : star (X.covRep o g) * X.covRep o g = 1 :=
  Unitary.coe_star_mul_self ⟨X.covRep o g, X.covRep_mem_unitary o g⟩

theorem covRep_mul_star (o : K) (g : P) : X.covRep o g * star (X.covRep o g) = 1 :=
  Unitary.coe_mul_star_self ⟨X.covRep o g, X.covRep_mem_unitary o g⟩

@[simp]
theorem norm_covRep [Nontrivial H] (o : K) (g : P) : ‖X.covRep o g‖ = 1 :=
  CStarRing.norm_coe_unitary ⟨X.covRep o g, X.covRep_mem_unitary o g⟩

@[simp]
theorem covRep_one (o : K) : X.covRep o 1 = 1 := by
  simp [covRep_def]

/-- **Lemma (`c:4` (i))**: `U^ρ_o` is multiplicative, `U^ρ_o(g h) = U^ρ_o(g) U^ρ_o(h)`. -/
@[simp]
theorem covRep_mul (o : K) (g h : P) :
    X.covRep o (g * h) = X.covRep o g * X.covRep o h := by
  have hshift :
      net.repOp g * X.vertexOp o g * X.transporter (h • o) o =
        X.transporter (g • (h • o)) (g • o) * net.repOp g * X.vertexOp (h • o) g :=
    (X.transporter_smul_mul_rep_mul_vertexOp g (h • o) o).symm
  symm
  calc (X.transporter (g • o) o * net.repOp g * X.vertexOp o g) *
        (X.transporter (h • o) o * net.repOp h * X.vertexOp o h)
      = X.transporter (g • o) o * (net.repOp g * X.vertexOp o g * X.transporter (h • o) o) *
          net.repOp h * X.vertexOp o h := by simp only [mul_assoc]
    _ = (X.transporter (g • o) o * X.transporter (g • (h • o)) (g • o)) *
          (net.repOp g * (X.vertexOp (h • o) g * net.repOp h) * X.vertexOp o h) := by
          rw [hshift]; simp only [mul_assoc]
    _ = X.transporter ((g * h) • o) o * (net.repOp g * (net.repOp h *
          net.autInv h (X.vertexOp (h • o) g)) * X.vertexOp o h) := by
          rw [X.transporter_comp, mul_smul, ← net.repOp_mul_autInv]
    _ = X.transporter ((g * h) • o) o * (net.repOp g * net.repOp h) *
          (net.autInv h (X.vertexOp (h • o) g) * X.vertexOp o h) := by simp only [mul_assoc]
    _ = X.transporter ((g * h) • o) o * net.repOp (g * h) * X.vertexOp o (g * h) := by
          rw [← net.repOp_mul, ← X.vertexOp_mul o g h]

/-- `U^ρ_o` bundled as a unitary monoid representation `P →* unitary (H →L[ℂ] H)`. -/
noncomputable def covRepHom (o : K) : P →* unitary (H →L[ℂ] H) where
  toFun g := ⟨X.covRep o g, X.covRep_mem_unitary o g⟩
  map_one' := Subtype.ext (X.covRep_one o)
  map_mul' g h := Subtype.ext (X.covRep_mul o g h)

@[simp]
theorem coe_covRepHom (o : K) (g : P) : (X.covRepHom o g : H →L[ℂ] H) = X.covRep o g :=
  rfl

/-- Transport compatibility of the covariant representation:
`X_{p_{o', o}} U^ρ_o(g) = U^ρ_{o'}(g) X_{p_{o', o}}`. -/
theorem transporter_mul_covRep (o o' : K) (g : P) :
    X.transporter o o' * X.covRep o g = X.covRep o' g * X.transporter o o' := by
  have hshift := X.transporter_smul_mul_rep_mul_vertexOp g o o'
  calc X.transporter o o' * (X.transporter (g • o) o * net.repOp g * X.vertexOp o g)
      = (X.transporter o o' * X.transporter (g • o) o) * net.repOp g * X.vertexOp o g := by
          simp only [mul_assoc]
    _ = (X.transporter (g • o') o' * X.transporter (g • o) (g • o')) *
          net.repOp g * X.vertexOp o g := by
          rw [X.transporter_comp (g • o) o o', ← X.transporter_comp (g • o) (g • o') o']
    _ = X.transporter (g • o') o' *
          (X.transporter (g • o) (g • o') * net.repOp g * X.vertexOp o g) := by
          simp only [mul_assoc]
    _ = X.transporter (g • o') o' * net.repOp g * X.vertexOp o' g * X.transporter o o' := by
          rw [hshift]; simp only [mul_assoc]

theorem conj_transporter_covRep (o o' : K) (g : P) :
    X.transporter o o' * X.covRep o g * star (X.transporter o o') = X.covRep o' g := by
  rw [X.transporter_mul_covRep o o' g, mul_assoc, X.transporter_mul_star, mul_one]

/-- **Lemma (`c:4` (ii))**: `U^ρ_o(g) ρ^(o)_a(A) = ρ^(o)_{g • a}(α_g(A)) U^ρ_o(g)`
for any `A ∈ 𝒜(a)`. -/
theorem covRep_mul_rhoAt (o : K) (g : P) {a : K} {A : H →L[ℂ] H} (hA : A ∈ net.alg a) :
    X.covRep o g * X.rhoAt o a A = X.rhoAt o (g • a) (net.aut g A) * X.covRep o g := by
  let c : K := perpWitness a
  have hc : CausalPoset.perp c a := perp_perpWitness a
  have hgc : CausalPoset.perp (g • c) (g • a) := CausalSymmetry.smul_perp g hc
  have hgA : net.aut g A ∈ net.alg (g • a) := net.aut_mem_alg hA
  have hcomm : X.vertexOp c g * A = A * X.vertexOp c g :=
    net.causality_comm hc (X.vertexOp_mem_alg c g) hA
  have hstep1 :
      net.repOp g * X.vertexOp o g * X.transporter c o =
        X.transporter (g • c) (g • o) * net.repOp g * X.vertexOp c g :=
    (X.transporter_smul_mul_rep_mul_vertexOp g c o).symm
  have hstep2 :
      net.repOp g * X.vertexOp c g * X.transporter o c =
        X.transporter (g • o) (g • c) * net.repOp g * X.vertexOp o g :=
    (X.transporter_smul_mul_rep_mul_vertexOp g o c).symm
  have hcomp2 :
      X.transporter (g • o) (g • c) =
        star (X.transporter (g • c) o) * X.transporter (g • o) o := by
    rw [X.star_transporter, X.transporter_comp]
  rw [X.rhoAt_eq_of_perp hgc hgA]
  simp only [covRep_def, rhoAt_def, mul_assoc]
  rw [X.star_transporter (perpWitness a) o]
  change X.transporter (g • o) o * (net.repOp g * (X.vertexOp o g *
      (X.transporter c o * (A * X.transporter o c)))) = _
  calc X.transporter (g • o) o * (net.repOp g * (X.vertexOp o g *
        (X.transporter c o * (A * X.transporter o c))))
      = X.transporter (g • o) o * ((net.repOp g * X.vertexOp o g * X.transporter c o) *
          A * X.transporter o c) := by simp only [mul_assoc]
    _ = (X.transporter (g • o) o * X.transporter (g • c) (g • o)) *
          (net.repOp g * (X.vertexOp c g * A) * X.transporter o c) := by
          rw [hstep1]; simp only [mul_assoc]
    _ = X.transporter (g • c) o * ((net.repOp g * A) * X.vertexOp c g * X.transporter o c) := by
          rw [X.transporter_comp, hcomm]; simp only [mul_assoc]
    _ = X.transporter (g • c) o * (net.aut g A *
          (net.repOp g * X.vertexOp c g * X.transporter o c)) := by
          rw [← net.aut_mul_repOp g A]; simp only [mul_assoc]
    _ = (X.transporter (g • c) o * net.aut g A * star (X.transporter (g • c) o)) *
          (X.transporter (g • o) o * net.repOp g * X.vertexOp o g) := by
          rw [hstep2, hcomp2]; simp only [mul_assoc]

/-- Conjugation form of **Lemma (`c:4` (ii))**:
`U^ρ_o(g) ρ^(o)_a(A) U^ρ_o(g)^* = ρ^(o)_{g • a}(α_g(A))`. -/
theorem conj_covRep_rhoAt (o : K) (g : P) {a : K} {A : H →L[ℂ] H} (hA : A ∈ net.alg a) :
    X.covRep o g * X.rhoAt o a A * star (X.covRep o g) = X.rhoAt o (g • a) (net.aut g A) := by
  rw [X.covRep_mul_rhoAt o g hA, mul_assoc, X.covRep_mul_star, mul_one]

end CovariantRep

end CovariantCocycle

/-! ### Identity cocycle and intertwiner compatibility -/

section UnitAndIntertwiners
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H}

/-- The identity cocycle `unitCocycle net` induces the identity net morphism `ρ^(o)_a(A) = A`. -/
@[simp]
theorem unitCocycle_rhoAt (o a : K) (A : H →L[ℂ] H) :
    (unitCocycle net).rhoAt o a A = A := by
  simp [CovariantCocycle.rhoAt_def]

/-- The covariant symmetry representation of `unitCocycle net` is `U(g)`. -/
@[simp]
theorem unitCocycle_covRep (o : K) (g : P) :
    (unitCocycle net).covRep o g = net.repOp g := by
  simp [CovariantCocycle.covRep_def]

namespace Intertwiner
variable {X Y : CovariantCocycle net}

/-- Intertwining relation for canonical charge transporters:
`t_o X(a → o) = Y(a → o) t_a`. -/
theorem intertwine_transporter (t : Intertwiner X Y) (a o : K) :
    t.app o * X.transporter a o = Y.transporter a o * t.app a := by
  obtain ⟨p⟩ := CausalPoset.k6_total a o
  simpa only [← X.evalPath_eq_transporter p, ← Y.evalPath_eq_transporter p] using
    t.intertwine_evalPath p

/-- Every cocycle intertwiner `t ∈ (X, Y)` intertwines the localized net morphisms `ρ^X` and
`ρ^Y` (`§3.3`): `t_o ρ^X,(o)_a(A) = ρ^Y,(o)_a(A) t_o` for `A ∈ 𝒜(a)`. -/
theorem app_mul_rhoAt (t : Intertwiner X Y) (o : K) {a : K} {A : H →L[ℂ] H}
    (hA : A ∈ net.alg a) :
    t.app o * X.rhoAt o a A = Y.rhoAt o a A * t.app o := by
  let c : K := perpWitness a
  have hc : CausalPoset.perp c a := perp_perpWitness a
  obtain ⟨p⟩ := CausalPoset.k6_total c o
  have hcomm : t.app c * A = A * t.app c := net.causality_comm hc (t.mem_alg c) hA
  rw [X.rhoAt_eq_conj_evalPath hc p hA, Y.rhoAt_eq_conj_evalPath hc p hA]
  calc t.app o * (X.evalPath p * A * Star.star (X.evalPath p))
      = (t.app o * X.evalPath p) * A * X.evalPath p.rev := by
          rw [← X.evalPath_rev p]; simp only [mul_assoc]
    _ = Y.evalPath p * (t.app c * A) * X.evalPath p.rev := by
          rw [t.intertwine_evalPath p]; simp only [mul_assoc]
    _ = Y.evalPath p * A * (t.app c * X.evalPath p.rev) := by
          rw [hcomm]; simp only [mul_assoc]
    _ = Y.evalPath p * A * (Y.evalPath p.rev * t.app o) := by
          rw [t.intertwine_evalPath p.rev]
    _ = (Y.evalPath p * A * Star.star (Y.evalPath p)) * t.app o := by
          rw [Y.evalPath_rev p]; simp only [mul_assoc]

/-- Every cocycle intertwiner `t ∈ (X, Y)` intertwines the covariant representations `U^{ρ^X}_o`
and `U^{ρ^Y}_o` (`§3.3`): `t_o U^{ρ^X}_o(g) = U^{ρ^Y}_o(g) t_o`. -/
theorem app_mul_covRep (t : Intertwiner X Y) (o : K) (g : P) :
    t.app o * X.covRep o g = Y.covRep o g * t.app o := by
  have hdeg : net.autInv g (t.app (g • o)) * X.vertexOp o g = Y.vertexOp o g * t.app o := by
    simpa only [CovariantCocycle.vertexOp_def, Simplex1.degen_d0, Simplex1.degen_d1] using
      t.intertwine g (Simplex1.degen o)
  simp only [CovariantCocycle.covRep_def]
  calc t.app o * (X.transporter (g • o) o * net.repOp g * X.vertexOp o g)
      = (t.app o * X.transporter (g • o) o) * net.repOp g * X.vertexOp o g := by
          simp only [mul_assoc]
    _ = Y.transporter (g • o) o * (t.app (g • o) * net.repOp g) * X.vertexOp o g := by
          rw [t.intertwine_transporter (g • o) o]; simp only [mul_assoc]
    _ = Y.transporter (g • o) o * net.repOp g *
          (net.autInv g (t.app (g • o)) * X.vertexOp o g) := by
          rw [← net.repOp_mul_autInv g (t.app (g • o))]; simp only [mul_assoc]
    _ = (Y.transporter (g • o) o * net.repOp g * Y.vertexOp o g) * t.app o := by
          rw [hdeg]; simp only [mul_assoc]

end Intertwiner

end UnitAndIntertwiners

end Papers.arxiv_2306_08449

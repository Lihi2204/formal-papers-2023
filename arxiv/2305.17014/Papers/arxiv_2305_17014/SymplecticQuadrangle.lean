module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Porupsánszki, "On edge-girth-regular
   graphs: lower bounds and new families", arXiv:2305.17014, https://arxiv.org/abs/2305.17014.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.GeneralizedPolygon.Basic
public import Papers.arxiv_2305_17014.EllipticQuadrics
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Symplectic Generalized Quadrangles $W(q)$, Ovoids, and Spreads

This module constructs the classical symplectic generalized quadrangle $W(F)$ in
$\mathrm{PG}(3, F)$ over an arbitrary field $F$ (and establishes its polygon order $(q, q)$ for
any finite field $F$ of cardinality $q$), deduces the existence of a thick generalized
quadrangle of order $(q, q)$ for every prime power $q$, formalizes generalized quadrangle ovoids
and spreads together with their unique line/point incidence properties, and proves that over
every finite field $F$ of characteristic $2$ (in particular at $q = 4$ on `GaloisField 2 2`),
$W(F)$ simultaneously admits both an ovoid and a spread in Lean under standard Lean axioms.

## Main declarations

- **Symplectic bilinear form and geometry $W(F)$**:
  `Papers.arxiv_2305_17014.symplecticPair`, `Papers.arxiv_2305_17014.symplecticForm`,
  `Papers.arxiv_2305_17014.SymplecticPoint`, `Papers.arxiv_2305_17014.SymplecticLine`,
  `Papers.arxiv_2305_17014.instMembershipSymplectic`,
  `Papers.arxiv_2305_17014.instIsGeneralizedQuadrangleSymplectic`,
  `Papers.arxiv_2305_17014.instHasPolygonOrderSymplectic`,
  `Papers.arxiv_2305_17014.exists_generalizedQuadrangle_of_isPrimePow`.
- **Generalized quadrangle ovoids and spreads**:
  `Papers.arxiv_2305_17014.IsGQOvoid`, `Papers.arxiv_2305_17014.IsGQSpread`,
  `Papers.arxiv_2305_17014.IsGQOvoid.existsUnique_mem_line`,
  `Papers.arxiv_2305_17014.IsGQSpread.existsUnique_mem_point`.
- **Simultaneous ovoid and spread in $W(2^r)$ and $W(4)$**:
  `Papers.arxiv_2305_17014.exists_ovoid_and_spread_symplectic_of_charTwo`,
  `Papers.arxiv_2305_17014.exists_ovoid_and_spread_symplectic_two_pow`,
  `Papers.arxiv_2305_17014.exists_ovoid_and_spread_symplectic_four`.

## Source correspondence

Corresponds to `main.tex` (`\label{two}`, lines 116–131):
- Corollary 2.6 (lines 116–118): `instIsGeneralizedQuadrangleSymplectic`,
  `instHasPolygonOrderSymplectic`, `exists_generalizedQuadrangle_of_isPrimePow`.
- Theorem 2.8 and Remark 2.9 (lines 124–131): `IsGQOvoid`, `IsGQSpread`,
  `IsGQOvoid.existsUnique_mem_line`, `IsGQSpread.existsUnique_mem_point`,
  `exists_ovoid_and_spread_symplectic_of_charTwo`,
  `exists_ovoid_and_spread_symplectic_two_pow`,
  `exists_ovoid_and_spread_symplectic_four`.

## Formalization Notes

None.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2305_17014

/-! ### 1. Symplectic Bilinear Form on `Fin 4 → F` -/

section SymplecticForm

/-- Standard alternating symplectic pairing $u_0 v_1 - u_1 v_0 + u_2 v_3 - u_3 v_2$ on $F^4$. -/
def symplecticPair {F : Type*} [Ring F] (u v : Fin 4 → F) : F :=
  u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2

/-- Definitional unfolding of `symplecticPair`. -/
lemma symplecticPair_def {F : Type*} [Ring F] (u v : Fin 4 → F) :
    symplecticPair u v = u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2 := by
  unfold symplecticPair; rfl

/-- Every vector is isotropic with respect to `symplecticPair` in arbitrary characteristic. -/
@[simp, grind =]
lemma symplecticPair_self {F : Type*} [CommRing F] (u : Fin 4 → F) :
    symplecticPair u u = 0 := by
  rw [symplecticPair_def]; ring

/-- Skew-symmetry of `symplecticPair`. -/
lemma symplecticPair_swap {F : Type*} [CommRing F] (u v : Fin 4 → F) :
    symplecticPair v u = -symplecticPair u v := by
  rw [symplecticPair_def, symplecticPair_def]; ring

/-- Symmetry of orthogonality under `symplecticPair`. -/
lemma symplecticPair_eq_zero_comm {F : Type*} [CommRing F] {u v : Fin 4 → F} :
    symplecticPair u v = 0 ↔ symplecticPair v u = 0 :=
  ⟨fun h ↦ by rw [symplecticPair_swap, h, neg_zero],
   fun h ↦ neg_eq_zero.mp (by rw [← symplecticPair_swap, h])⟩

/-- Standard alternating symplectic bilinear form on `Fin 4 → F`. -/
def symplecticForm (F : Type*) [CommRing F] : LinearMap.BilinForm F (Fin 4 → F) :=
  LinearMap.mk₂ F symplecticPair
    (fun u₁ u₂ v ↦ by simp only [symplecticPair_def, Pi.add_apply]; ring)
    (fun c u v ↦ by simp only [symplecticPair_def, Pi.smul_apply, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by simp only [symplecticPair_def, Pi.add_apply]; ring)
    (fun c u v ↦ by simp only [symplecticPair_def, Pi.smul_apply, smul_eq_mul]; ring)

/-- Definitional unfolding of `symplecticForm`. -/
@[simp, grind =]
lemma symplecticForm_apply {F : Type*} [CommRing F] (u v : Fin 4 → F) :
    symplecticForm F u v = symplecticPair u v := by
  unfold symplecticForm; rfl

/-- Nondegeneracy of `symplecticPair`: if `symplecticPair u v = 0` for all `v`, then `u = 0`. -/
lemma eq_zero_of_forall_symplecticPair_eq_zero {F : Type*} [CommRing F] {u : Fin 4 → F}
    (h : ∀ v : Fin 4 → F, symplecticPair u v = 0) : u = 0 := by
  have h0 : u 0 = 0 := by simpa [symplecticPair_def] using h ![0, 1, 0, 0]
  have h1 : u 1 = 0 := neg_eq_zero.mp (by simpa [symplecticPair_def] using h ![1, 0, 0, 0])
  have h2 : u 2 = 0 := by simpa [symplecticPair_def] using h ![0, 0, 0, 1]
  have h3 : u 3 = 0 := neg_eq_zero.mp (by simpa [symplecticPair_def] using h ![0, 0, 1, 0])
  ext i; fin_cases i <;> simp [h0, h1, h2, h3]

end SymplecticForm

/-! ### 2. Symplectic Generalized Quadrangle $W(F)$ -/

section SymplecticGQ

/-- Projective point carrier $\mathrm{PG}(3, F)$ of the symplectic generalized quadrangle
$W(F)$. -/
abbrev SymplecticPoint (F : Type*) [Field F] : Type _ :=
  Projectivization F (Fin 4 → F)

/-- Totally isotropic projective line carrier of $W(F)$: $2$-dimensional $F$-subspaces of $F^4$
on which `symplecticPair` vanishes identically. -/
@[expose] def SymplecticLine (F : Type*) [Field F] : Type _ :=
  {W : Submodule F (Fin 4 → F) //
    Module.finrank F W = 2 ∧ ∀ u ∈ W, ∀ v ∈ W, symplecticPair u v = 0}

/-- Underlying $2$-dimensional subspace of a `SymplecticLine`. -/
abbrev SymplecticLine.submodule {F : Type*} [Field F] (l : SymplecticLine F) :
    Submodule F (Fin 4 → F) :=
  l.1

/-- Point-line incidence in $W(F)$: a projective point lies on a totally isotropic line iff its
$1$-dimensional subspace is contained in the $2$-dimensional totally isotropic subspace. -/
instance instMembershipSymplectic (F : Type*) [Field F] :
    Membership (SymplecticPoint F) (SymplecticLine F) where
  mem l p := p.submodule ≤ l.1

/-- Characterization of incidence in `(SymplecticPoint F, SymplecticLine F)`. -/
@[simp, grind =]
lemma mem_symplecticLine_iff {F : Type*} [Field F] {p : SymplecticPoint F}
    {l : SymplecticLine F} :
    p ∈ l ↔ p.submodule ≤ l.1 :=
  Iff.rfl

lemma rep_mem_of_mem_symplecticLine {F : Type*} [Field F] {p : SymplecticPoint F}
    {l : SymplecticLine F} (h : p ∈ l) : p.rep ∈ l.1 := by
  rw [mem_symplecticLine_iff, p.submodule_eq, Submodule.span_singleton_le_iff_mem] at h; exact h

lemma mem_symplecticLine_iff_rep_mem {F : Type*} [Field F] {p : SymplecticPoint F}
    {l : SymplecticLine F} : p ∈ l ↔ p.rep ∈ l.1 := by
  rw [mem_symplecticLine_iff, p.submodule_eq, Submodule.span_singleton_le_iff_mem]

lemma mk_mem_symplecticLine_iff {F : Type*} [Field F] {v : Fin 4 → F} (hv : v ≠ 0)
    {l : SymplecticLine F} : Projectivization.mk F v hv ∈ l ↔ v ∈ l.1 := by
  rw [mem_symplecticLine_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]

private def symplecticPerp {F : Type*} [Field F] (u : Fin 4 → F) : Submodule F (Fin 4 → F) :=
  LinearMap.ker (symplecticForm F u)

private lemma mem_symplecticPerp_iff {F : Type*} [Field F] {u v : Fin 4 → F} :
    v ∈ symplecticPerp u ↔ symplecticPair u v = 0 :=
  Iff.rfl

private lemma self_mem_symplecticPerp {F : Type*} [Field F] (u : Fin 4 → F) :
    u ∈ symplecticPerp u :=
  symplecticPair_self u

private lemma finrank_symplecticPerp {F : Type*} [Field F] {u : Fin 4 → F} (hu : u ≠ 0) :
    Module.finrank F (symplecticPerp u) = 3 := by
  obtain ⟨v₀, hv₀⟩ : ∃ v : Fin 4 → F, symplecticForm F u v ≠ 0 := by
    by_contra h; push Not at h; exact hu (eq_zero_of_forall_symplecticPair_eq_zero h)
  have h := finrank_ker_linearFunctional hv₀
  rw [Module.finrank_fin_fun] at h; exact Nat.add_right_cancel h

private lemma symplectic_span_pair_isotropic {F : Type*} [Field F] {u v : Fin 4 → F}
    (huv : symplecticPair u v = 0) :
    ∀ x ∈ Submodule.span F ({u, v} : Set (Fin 4 → F)),
    ∀ y ∈ Submodule.span F ({u, v} : Set (Fin 4 → F)),
      symplecticPair x y = 0 := by
  intro x hx y hy; rw [Submodule.mem_span_pair] at hx hy
  rcases hx with ⟨a, b, rfl⟩; rcases hy with ⟨c, d, rfl⟩
  have hvu : symplecticPair v u = 0 := symplecticPair_eq_zero_comm.mp huv
  change symplecticForm F (a • u + b • v) (c • u + d • v) = 0
  simp [map_add, map_smul, huv, hvu]

private lemma finrank_inf_symplecticPerp {F : Type*} [Field F] {u v : Fin 4 → F}
    (hli : LinearIndependent F ![u, v]) :
    Module.finrank F (symplecticPerp u ⊓ symplecticPerp v : Submodule F (Fin 4 → F)) = 2 := by
  have hu : u ≠ 0 := hli.ne_zero 0; have hv : v ≠ 0 := hli.ne_zero 1
  have hfu : Module.finrank F (symplecticPerp u) = 3 := finrank_symplecticPerp hu
  have hfv : Module.finrank F (symplecticPerp v) = 3 := finrank_symplecticPerp hv
  have hnot_le : ¬ symplecticPerp u ≤ symplecticPerp v := fun hle ↦ by
    obtain ⟨w₀, hw₀⟩ : ∃ w : Fin 4 → F, symplecticForm F u w ≠ 0 := by
      by_contra h; push Not at h; exact hu (eq_zero_of_forall_symplecticPair_eq_zero h)
    have heq := eq_smul_of_ker_le hw₀ hle
    set c : F := symplecticForm F v w₀ * (symplecticForm F u w₀)⁻¹
    have hzero : v - c • u = 0 := eq_zero_of_forall_symplecticPair_eq_zero fun x ↦ by
      have hx := LinearMap.congr_fun heq x
      simp only [LinearMap.smul_apply, symplecticForm_apply, smul_eq_mul] at hx
      change symplecticForm F (v - c • u) x = 0; simp [map_sub, map_smul, hx]
    exact (LinearIndependent.pair_iff' hu).mp hli c (sub_eq_zero.mp hzero).symm
  have hlt : symplecticPerp v < (symplecticPerp u ⊔ symplecticPerp v : Submodule F (Fin 4 → F)) :=
    lt_of_le_of_ne le_sup_right fun h ↦ hnot_le (le_sup_left.trans h.symm.le)
  have hsup_gt :
      3 < Module.finrank F (symplecticPerp u ⊔ symplecticPerp v : Submodule F (Fin 4 → F)) := by
    rw [← hfv]; exact Submodule.finrank_lt_finrank_of_lt hlt
  have hsup_le :
      Module.finrank F (symplecticPerp u ⊔ symplecticPerp v : Submodule F (Fin 4 → F)) ≤ 4 := by
    simpa [Module.finrank_fin_fun] using
      Submodule.finrank_le (symplecticPerp u ⊔ symplecticPerp v : Submodule F (Fin 4 → F))
  have hsup_eq :
      Module.finrank F (symplecticPerp u ⊔ symplecticPerp v : Submodule F (Fin 4 → F)) = 4 := by
    omega
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (symplecticPerp u) (symplecticPerp v)
  omega

/-- Every totally isotropic $2$-dimensional subspace equals its own symplectic orthogonal
complement. -/
private lemma mem_symplecticLine_of_forall_pair_zero {F : Type*} [Field F] (l : SymplecticLine F)
    {x : Fin 4 → F} (hx : ∀ y ∈ l.1, symplecticPair x y = 0) : x ∈ l.1 := by
  let b := Module.finBasisOfFinrankEq F l.1 l.2.1
  have hb_li : LinearIndependent F ![(b 0 : Fin 4 → F), (b 1 : Fin 4 → F)] := by
    have hcomp := b.linearIndependent.map' l.1.subtype l.1.ker_subtype
    convert hcomp using 1; ext i; fin_cases i <;> rfl
  let I : Submodule F (Fin 4 → F) :=
    symplecticPerp (b 0 : Fin 4 → F) ⊓ symplecticPerp (b 1 : Fin 4 → F)
  have heq : l.1 = I := Submodule.eq_of_le_of_finrank_eq
    (fun w hw ↦ ⟨l.2.2 (b 0).1 (b 0).2 w hw, l.2.2 (b 1).1 (b 1).2 w hw⟩)
    (l.2.1.trans (finrank_inf_symplecticPerp hb_li).symm)
  rw [heq]; exact ⟨symplecticPair_eq_zero_comm.mp (hx (b 0).1 (b 0).2),
    symplecticPair_eq_zero_comm.mp (hx (b 1).1 (b 1).2)⟩

/-- Any $2$-dimensional subspace $W$ with $u \in W \le u^\perp$ ($u \ne 0$) is totally isotropic.
-/
private lemma isotropic_of_mem_of_le_symplecticPerp {F : Type*} [Field F] {u : Fin 4 → F}
    (hu : u ≠ 0) {W : Submodule F (Fin 4 → F)} (huW : u ∈ W) (hW_perp : W ≤ symplecticPerp u)
    (hdim : Module.finrank F W = 2) :
    ∀ x ∈ W, ∀ y ∈ W, symplecticPair x y = 0 := by
  have hnot_le : ¬ W ≤ (F ∙ u) := fun h ↦ by
    have hm := Submodule.finrank_mono h; rw [finrank_span_singleton hu, hdim] at hm; omega
  obtain ⟨w, hwW, hw_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  have hli : LinearIndependent F ![u, w] := (LinearIndependent.pair_iff' hu).mpr fun a ha ↦
    hw_not (Submodule.mem_span_singleton.mpr ⟨a, ha⟩)
  have hspan_eq : Submodule.span F ({u, w} : Set (Fin 4 → F)) = W :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr fun z hz ↦ by
        rcases hz with rfl | rfl <;> assumption)
      ((finrank_span_pair_of_linearIndependent hli).trans hdim.symm)
  rw [← hspan_eq]; exact symplectic_span_pair_isotropic (hW_perp hwW)

/-- Every $2$-dimensional vector space over a field has at least three distinct projective
points. -/
private lemma exists_three_projective_points_of_finrank_two {F W : Type*} [Field F]
    [AddCommGroup W] [Module F W] (hW : Module.finrank F W = 2) :
    ∃ q₁ q₂ q₃ : ℙ F W, q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃ := by
  have _ : FiniteDimensional F W := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasisOfFinrankEq F W hW
  have h0 : b 0 ≠ 0 := b.ne_zero 0; have h1 : b 1 ≠ 0 := b.ne_zero 1
  have h01 : b 0 + b 1 ≠ 0 := fun hsum ↦ one_ne_zero <|
    linearIndependent_iff'.mp b.linearIndependent Finset.univ (fun _ ↦ (1 : F))
      (by simpa [Fin.sum_univ_two] using hsum) 0 (Finset.mem_univ 0)
  let q₁ := Projectivization.mk F (b 0) h0
  let q₂ := Projectivization.mk F (b 1) h1
  let q₃ := Projectivization.mk F (b 0 + b 1) h01
  have h12 : q₁ ≠ q₂ := fun h ↦ by
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ h0 h1).mp h
    have hlin : (-1 : F) • b 0 + a • b 1 = 0 := by rw [neg_one_smul, ha, neg_add_cancel]
    exact one_ne_zero (neg_eq_zero.mp <| linearIndependent_iff'.mp b.linearIndependent
      Finset.univ ![(-1 : F), a] (by simpa [Fin.sum_univ_two] using hlin) 0 (Finset.mem_univ 0))
  have h13 : q₁ ≠ q₃ := fun h ↦ by
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ h01 h0).mp h.symm
    have hlin : (1 - a) • b 0 + (1 : F) • b 1 = 0 := by
      rw [sub_smul, one_smul, one_smul, ha]; abel
    exact one_ne_zero <| linearIndependent_iff'.mp b.linearIndependent Finset.univ
      ![1 - a, (1 : F)] (by simpa [Fin.sum_univ_two] using hlin) 1 (Finset.mem_univ 1)
  have h23 : q₂ ≠ q₃ := fun h ↦ by
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ h01 h1).mp h.symm
    have hlin : (1 : F) • b 0 + (1 - a) • b 1 = 0 := by
      rw [sub_smul, one_smul, one_smul, ha]; abel
    exact one_ne_zero <| linearIndependent_iff'.mp b.linearIndependent Finset.univ
      ![(1 : F), 1 - a] (by simpa [Fin.sum_univ_two] using hlin) 0 (Finset.mem_univ 0)
  exact ⟨q₁, q₂, q₃, h12, h13, h23⟩

/-- Correspondence between subspaces $W$ with $U \le W \le P$ of dimension $u + 1$ and
projective points of the quotient $P / (U \cap P)$. -/
private noncomputable def intermediateSubmoduleEquiv {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (U P : Submodule F V) (hle : U ≤ P) {u : ℕ}
    (hU : Module.finrank F U = u) :
    {W : Submodule F V // U ≤ W ∧ W ≤ P ∧ Module.finrank F W = u + 1} ≃
      ℙ F (P ⧸ U.comap P.subtype) := by
  set U' : Submodule F P := U.comap P.subtype
  have hU'_map : U'.map P.subtype = U :=
    Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])
  have hU'_dim : Module.finrank F U' = u := by
    have hinj := Submodule.finrank_map_subtype_eq P U'
    rw [hU'_map] at hinj; exact hinj.symm.trans hU
  have hcomap_dim : ∀ Q : Submodule F (P ⧸ U'),
      Module.finrank F (Q.comap U'.mkQ) = Module.finrank F Q + u := fun Q ↦ by
    let f : (Q.comap U'.mkQ) →ₗ[F] Q :=
      { toFun := fun x ↦ ⟨U'.mkQ x.1, x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add U'.mkQ x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul U'.mkQ c x.1) }
    have hf_range : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U' y; exact ⟨⟨x, hy⟩, rfl⟩
    let g : U' ≃ₗ[F] LinearMap.ker f :=
      { toFun := fun x ↦ ⟨⟨x.1, Submodule.mem_comap.mpr <| by
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U').mpr x.2]
          exact Q.zero_mem⟩,
          Subtype.ext ((Submodule.Quotient.mk_eq_zero U').mpr x.2)⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun y ↦ ⟨y.1.1, (Submodule.Quotient.mk_eq_zero U').mp
          (congrArg Subtype.val y.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hrk := LinearMap.finrank_range_add_finrank_ker f
    rw [hf_range, finrank_top, ← g.finrank_eq, hU'_dim] at hrk; exact hrk.symm
  let step₁ : {W : Submodule F V // U ≤ W ∧ W ≤ P ∧ Module.finrank F W = u + 1} ≃
      {W' : Submodule F P // U' ≤ W' ∧ Module.finrank F W' = u + 1} :=
    { toFun := fun ⟨W, hUW, hWP, hWdim⟩ ↦
        ⟨W.comap P.subtype, Submodule.comap_mono hUW, by
          have hm : (W.comap P.subtype).map P.subtype = W :=
            Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])
          have hinj := Submodule.finrank_map_subtype_eq P (W.comap P.subtype)
          rw [hm] at hinj; exact hinj.symm.trans hWdim⟩
      invFun := fun ⟨W', hUW', hW'dim⟩ ↦
        ⟨W'.map P.subtype, hU'_map ▸ Submodule.map_mono hUW', Submodule.map_subtype_le P W',
          (Submodule.finrank_map_subtype_eq P W').trans hW'dim⟩
      left_inv := fun ⟨W, _, hWP, _⟩ ↦
        Subtype.ext (Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype]))
      right_inv := fun ⟨W', _, _⟩ ↦
        Subtype.ext (Submodule.comap_map_eq_of_injective P.injective_subtype W') }
  let step₂ : {W' : Submodule F P // U' ≤ W' ∧ Module.finrank F W' = u + 1} ≃
      {Q : Submodule F (P ⧸ U') // Module.finrank F Q = 1} :=
    { toFun := fun ⟨W', hUW', hW'dim⟩ ↦
        ⟨W'.map U'.mkQ, by
          have hc : (W'.map U'.mkQ).comap U'.mkQ = W' := by
            rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hUW']
          have hd := hcomap_dim (W'.map U'.mkQ); rw [hc, hW'dim] at hd; omega⟩
      invFun := fun ⟨Q, hQdim⟩ ↦
        ⟨Q.comap U'.mkQ, fun x hx ↦ Submodule.mem_comap.mpr <| by
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U').mpr hx]
          exact Q.zero_mem,
          by rw [hcomap_dim, hQdim, add_comm]⟩
      left_inv := fun ⟨W', hUW', _⟩ ↦ Subtype.ext <| by
        dsimp only
        rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hUW']
      right_inv := fun ⟨Q, _⟩ ↦
        Subtype.ext (Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective U') Q) }
  exact step₁.trans (step₂.trans (Projectivization.equivSubmodule F (P ⧸ U')).symm)

/-- Equivalence between totally isotropic lines of $W(F)$ through $p$ and projective points of
the $2$-dimensional quotient $p^\perp / p$. -/
private noncomputable def symplecticLinesThroughEquiv {F : Type*} [Field F]
    (p : SymplecticPoint F) :
    {l : SymplecticLine F // p ∈ l} ≃
      ℙ F (symplecticPerp p.rep ⧸ p.submodule.comap (symplecticPerp p.rep).subtype) := by
  have hp_le : p.submodule ≤ symplecticPerp p.rep := by
    rw [p.submodule_eq, Submodule.span_singleton_le_iff_mem]; exact self_mem_symplecticPerp p.rep
  let e₀ : {l : SymplecticLine F // p ∈ l} ≃
      {W : Submodule F (Fin 4 → F) //
        p.submodule ≤ W ∧ W ≤ symplecticPerp p.rep ∧ Module.finrank F W = 2} :=
    { toFun := fun ⟨l, hpl⟩ ↦
        ⟨l.1, mem_symplecticLine_iff.mp hpl,
          fun v hv ↦ l.2.2 p.rep (rep_mem_of_mem_symplecticLine hpl) v hv, l.2.1⟩
      invFun := fun ⟨W, hpW, hWperp, hWdim⟩ ↦
        ⟨⟨W, hWdim, isotropic_of_mem_of_le_symplecticPerp p.rep_ne_zero
          ((p.submodule_eq ▸ Submodule.span_singleton_le_iff_mem _ _).mp hpW) hWperp hWdim⟩,
          mem_symplecticLine_iff.mpr hpW⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact e₀.trans (intermediateSubmoduleEquiv p.submodule (symplecticPerp p.rep) hp_le
    p.finrank_submodule)

private lemma finrank_symplecticPerp_quotient {F : Type*} [Field F] (p : SymplecticPoint F) :
    Module.finrank F (symplecticPerp p.rep ⧸ p.submodule.comap (symplecticPerp p.rep).subtype) =
      2 := by
  have hp_le : p.submodule ≤ symplecticPerp p.rep := by
    rw [p.submodule_eq, Submodule.span_singleton_le_iff_mem]; exact self_mem_symplecticPerp p.rep
  set U' := p.submodule.comap (symplecticPerp p.rep).subtype
  have hU'_dim : Module.finrank F U' = 1 := by
    have hm : U'.map (symplecticPerp p.rep).subtype = p.submodule :=
      Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])
    have hinj := Submodule.finrank_map_subtype_eq (symplecticPerp p.rep) U'
    rw [hm] at hinj; exact hinj.symm.trans p.finrank_submodule
  have hq := Submodule.finrank_quotient_add_finrank U'
  rw [hU'_dim, finrank_symplecticPerp p.rep_ne_zero] at hq; omega

/-- Over any field $F$, $(W(F))$ is a thick generalized quadrangle. -/
instance instIsGeneralizedQuadrangleSymplectic (F : Type*) [Field F] :
    Configuration.IsGeneralizedQuadrangle (SymplecticPoint F) (SymplecticLine F) where
  eq_or_eq {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ := by
    by_cases hp : p₁ = p₂
    · exact Or.inl hp
    right
    let S := Submodule.span F ({p₁.rep, p₂.rep} : Set (Fin 4 → F))
    have hS_dim : Module.finrank F S = 2 := finrank_span_pair_of_linearIndependent
      (Projectivization.linearIndependent_pair_iff_ne.mpr hp)
    have hS₁ : S ≤ l₁.1 := Submodule.span_le.mpr fun v hv ↦ by
      rcases hv with rfl | rfl
      · exact rep_mem_of_mem_symplecticLine h₁₁
      · exact rep_mem_of_mem_symplecticLine h₂₁
    have hS₂ : S ≤ l₂.1 := Submodule.span_le.mpr fun v hv ↦ by
      rcases hv with rfl | rfl
      · exact rep_mem_of_mem_symplecticLine h₁₂
      · exact rep_mem_of_mem_symplecticLine h₂₂
    exact Subtype.ext
      ((Submodule.eq_of_le_of_finrank_eq hS₁ (hS_dim.trans l₁.2.1.symm)).symm.trans
        (Submodule.eq_of_le_of_finrank_eq hS₂ (hS_dim.trans l₂.2.1.symm)))
  nonempty_points := inferInstance
  existsUnique_proj {p l} hpl := by
    have hp_not : p.rep ∉ l.1 := mt mem_symplecticLine_iff_rep_mem.mpr hpl
    have hnot_le : ¬ l.1 ≤ symplecticPerp p.rep := fun hle ↦
      hp_not (mem_symplecticLine_of_forall_pair_zero l fun y hy ↦ hle hy)
    have hlt : symplecticPerp p.rep < l.1 ⊔ symplecticPerp p.rep :=
      lt_of_le_of_ne le_sup_right fun h ↦ hnot_le (le_sup_left.trans h.symm.le)
    have hperp_dim : Module.finrank F (symplecticPerp p.rep) = 3 :=
      finrank_symplecticPerp p.rep_ne_zero
    have hsup_gt : 3 < Module.finrank F ↑(l.1 ⊔ symplecticPerp p.rep) := by
      rw [← hperp_dim]; exact Submodule.finrank_lt_finrank_of_lt hlt
    have hsup_le : Module.finrank F ↑(l.1 ⊔ symplecticPerp p.rep) ≤ 4 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (l.1 ⊔ symplecticPerp p.rep)
    have hsup_dim : Module.finrank F ↑(l.1 ⊔ symplecticPerp p.rep) = 4 := by omega
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq l.1 (symplecticPerp p.rep)
    rw [hsup_dim, l.2.1, hperp_dim] at hmod
    have hinf_dim : Module.finrank F ↑(l.1 ⊓ symplecticPerp p.rep) = 1 := by omega
    let q : SymplecticPoint F := Projectivization.mk'' (l.1 ⊓ symplecticPerp p.rep) hinf_dim
    have hq_sub : q.submodule = l.1 ⊓ symplecticPerp p.rep :=
      Projectivization.submodule_mk'' _ hinf_dim
    have hql : q ∈ l := mem_symplecticLine_iff.mpr (hq_sub.le.trans inf_le_left)
    have hpq : p ≠ q := fun h ↦ hpl (h ▸ hql)
    have hq_perp : symplecticPair p.rep q.rep = 0 := by
      have hq_mem : q.rep ∈ l.1 ⊓ symplecticPerp p.rep := by
        rw [← Submodule.span_singleton_le_iff_mem, ← q.submodule_eq, hq_sub]
      exact hq_mem.2
    let m : SymplecticLine F :=
      ⟨Submodule.span F ({p.rep, q.rep} : Set (Fin 4 → F)),
        finrank_span_pair_of_linearIndependent
          (Projectivization.linearIndependent_pair_iff_ne.mpr hpq),
        symplectic_span_pair_isotropic hq_perp⟩
    have hpm : p ∈ m :=
      mem_symplecticLine_iff_rep_mem.mpr (Submodule.subset_span (Set.mem_insert _ _))
    have hqm : q ∈ m := mem_symplecticLine_iff_rep_mem.mpr (Submodule.subset_span (by simp))
    refine ⟨q, ⟨hql, m, hpm, hqm⟩, fun q' ⟨hq'l, m', hpm', hq'm'⟩ ↦ ?_⟩
    have hq'_inf : q'.submodule ≤ l.1 ⊓ symplecticPerp p.rep :=
      le_inf (mem_symplecticLine_iff.mp hq'l) <| by
      rw [q'.submodule_eq, Submodule.span_singleton_le_iff_mem]
      exact m'.2.2 p.rep (rep_mem_of_mem_symplecticLine hpm')
        q'.rep (rep_mem_of_mem_symplecticLine hq'm')
    exact Projectivization.submodule_injective (Submodule.eq_of_le_of_finrank_eq
      (hq'_inf.trans hq_sub.symm.le) (q'.finrank_submodule.trans q.finrank_submodule.symm))
  three_le_pointsOn l := by
    obtain ⟨q₁, q₂, q₃, h12, h13, h23⟩ := exists_three_projective_points_of_finrank_two l.2.1
    let e := (pointsInSubmoduleEquiv l.1).symm
    exact ⟨(e q₁).1, (e q₂).1, (e q₃).1,
      mem_symplecticLine_iff.mpr (e q₁).2,
      mem_symplecticLine_iff.mpr (e q₂).2,
      mem_symplecticLine_iff.mpr (e q₃).2,
      fun h ↦ h12 (e.injective (Subtype.ext h)),
      fun h ↦ h13 (e.injective (Subtype.ext h)),
      fun h ↦ h23 (e.injective (Subtype.ext h))⟩
  three_le_linesThrough p := by
    obtain ⟨q₁, q₂, q₃, h12, h13, h23⟩ :=
      exists_three_projective_points_of_finrank_two (finrank_symplecticPerp_quotient p)
    let e := (symplecticLinesThroughEquiv p).symm
    exact ⟨(e q₁).1, (e q₂).1, (e q₃).1, (e q₁).2, (e q₂).2, (e q₃).2,
      fun h ↦ h12 (e.injective (Subtype.ext h)),
      fun h ↦ h13 (e.injective (Subtype.ext h)),
      fun h ↦ h23 (e.injective (Subtype.ext h))⟩

/-- Over any finite field $F$, the symplectic generalized quadrangle $W(F)$ has polygon order
`(|F|, |F|)`. -/
instance instHasPolygonOrderSymplectic (F : Type*) [Field F] [Fintype F] :
    Configuration.HasPolygonOrder (SymplecticPoint F) (SymplecticLine F)
      (Fintype.card F) (Fintype.card F) := by
  refine Configuration.HasPolygonOrder.of_pointCount_eq_of_lineCount_eq (fun l ↦ ?_) (fun p ↦ ?_)
  · rw [Configuration.pointCount]
    simp_rw [mem_symplecticLine_iff]
    rw [Nat.card_congr (pointsInSubmoduleEquiv l.1),
      Projectivization.card_of_finrank_two F l.1 l.2.1, Nat.card_eq_fintype_card]
  · rw [Configuration.lineCount, Nat.card_congr (symplecticLinesThroughEquiv p),
      Projectivization.card_of_finrank_two F _ (finrank_symplecticPerp_quotient p),
      Nat.card_eq_fintype_card]

/-- Finite carrier instance on `SymplecticLine F` over `[Field F] [Finite F]`. -/
instance instFiniteSymplecticLine (F : Type*) [Field F] [Finite F] :
    Finite (SymplecticLine F) :=
  Finite.of_injective (fun l : SymplecticLine F ↦ (l.1 : Set (Fin 4 → F)))
    fun _ _ h ↦ Subtype.ext (SetLike.coe_injective h)

/-- For every prime power $q$, there exists a finite thick generalized quadrangle of order
$(q, q)$ (realized by the symplectic quadrangle $W(\mathrm{GF}(q))$). -/
theorem exists_generalizedQuadrangle_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L),
      Configuration.IsGeneralizedQuadrangle P L ∧
      Configuration.HasPolygonOrder P L q q := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have _ : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k; let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = p ^ k :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card p k hk.ne')
  let _ : Fintype (SymplecticPoint F) := Fintype.ofFinite (SymplecticPoint F)
  let _ : Fintype (SymplecticLine F) := Fintype.ofFinite (SymplecticLine F)
  refine ⟨SymplecticPoint F, SymplecticLine F, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_⟩
  rw [← hcard]; exact instHasPolygonOrderSymplectic F

end SymplecticGQ

/-! ### 3. Ovoids and Spreads in Generalized Quadrangles -/

section OvoidsAndSpreads

/-- An *ovoid* of a generalized quadrangle of order $(q, q)$ is a set of $q^2 + 1$ points, no two
of which are collinear. -/
def IsGQOvoid {P L : Type*} [Membership P L] (q : ℕ) (O : Set P) : Prop :=
  O.ncard = q ^ 2 + 1 ∧ ∀ x ∈ O, ∀ y ∈ O, x ≠ y → ¬ Configuration.Collinear L x y

/-- Definitional unfolding of `IsGQOvoid`. -/
lemma IsGQOvoid_def {P L : Type*} [Membership P L] (q : ℕ) (O : Set P) :
    IsGQOvoid (L := L) q O =
      (O.ncard = q ^ 2 + 1 ∧ ∀ x ∈ O, ∀ y ∈ O, x ≠ y → ¬ Configuration.Collinear L x y) := by
  unfold IsGQOvoid; rfl

/-- Explicit characterization of `IsGQOvoid`. -/
@[simp, grind =]
lemma isGQOvoid_iff {P L : Type*} [Membership P L] (q : ℕ) (O : Set P) :
    IsGQOvoid (L := L) q O ↔
      O.ncard = q ^ 2 + 1 ∧ ∀ x ∈ O, ∀ y ∈ O, x ≠ y → ¬ Configuration.Collinear L x y := by
  unfold IsGQOvoid; rfl

/-- A *spread* of a generalized quadrangle of order $(q, q)$ is a set of $q^2 + 1$ lines that are
pairwise disjoint (no point lies on two distinct lines of $S$). -/
def IsGQSpread {P L : Type*} [Membership P L] (q : ℕ) (S : Set L) : Prop :=
  S.ncard = q ^ 2 + 1 ∧ ∀ l₁ ∈ S, ∀ l₂ ∈ S, l₁ ≠ l₂ → ¬ ∃ p : P, p ∈ l₁ ∧ p ∈ l₂

/-- Definitional unfolding of `IsGQSpread`. -/
lemma IsGQSpread_def {P L : Type*} [Membership P L] (q : ℕ) (S : Set L) :
    IsGQSpread q S =
      (S.ncard = q ^ 2 + 1 ∧ ∀ l₁ ∈ S, ∀ l₂ ∈ S, l₁ ≠ l₂ → ¬ ∃ p : P, p ∈ l₁ ∧ p ∈ l₂) := by
  unfold IsGQSpread; rfl

/-- Explicit characterization of `IsGQSpread`. -/
@[simp, grind =]
lemma isGQSpread_iff {P L : Type*} [Membership P L] (q : ℕ) (S : Set L) :
    IsGQSpread q S ↔
      S.ncard = q ^ 2 + 1 ∧ ∀ l₁ ∈ S, ∀ l₂ ∈ S, l₁ ≠ l₂ → ¬ ∃ p : P, p ∈ l₁ ∧ p ∈ l₂ := by
  unfold IsGQSpread; rfl

/-- In a thick generalized quadrangle of order $(q, q)$, every line meets an ovoid $O$ in a unique
point. -/
theorem IsGQOvoid.existsUnique_mem_line {P L : Type*} [Membership P L] {q : ℕ}
    [Configuration.IsGeneralizedQuadrangle P L] [Configuration.HasPolygonOrder P L q q]
    {O : Set P} (hO : IsGQOvoid (L := L) q O) (l : L) :
    ∃! p : P, p ∈ O ∧ p ∈ l := by
  classical
  have _ : Configuration.IsGeneralizedPolygon P L 4 :=
    Configuration.IsGeneralizedQuadrangle.isGeneralizedPolygon_four
  have _ : Finite P :=
    Configuration.HasPolygonOrder.finite_points (P := P) (L := L) (n := 4) (s := q) (t := q)
  have _ : Finite L :=
    Configuration.HasPolygonOrder.finite_lines (P := P) (L := L) (n := 4) (s := q) (t := q)
  let _ : Fintype P := Fintype.ofFinite P; let _ : Fintype L := Fintype.ofFinite L
  let φ : (Σ x : O, {m : L // x.1 ∈ m}) → L := fun xm ↦ xm.2.1
  have hφ_inj : Function.Injective φ := by
    rintro ⟨⟨x₁, hx₁⟩, ⟨m₁, hxm₁⟩⟩ ⟨⟨x₂, hx₂⟩, ⟨m₂, hxm₂⟩⟩ heq
    change m₁ = m₂ at heq; subst heq
    have hx_eq : x₁ = x₂ := by
      by_contra hne; exact hO.2 x₁ hx₁ x₂ hx₂ hne ⟨m₁, hxm₁, hxm₂⟩
    subst hx_eq; rfl
  have hcard_dom : Fintype.card (Σ x : O, {m : L // x.1 ∈ m}) = (q + 1) * (1 + q * q) := by
    rw [Fintype.card_sigma]
    have hfib : ∀ x : O, Fintype.card {m : L // x.1 ∈ m} = q + 1 := fun x ↦ by
      rw [← Nat.card_eq_fintype_card, ← Configuration.lineCount]
      exact Configuration.IsPointRegular.lineCount_eq (L := L) (r := q + 1) x.1
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [show Fintype.card O = q ^ 2 + 1 from
      (Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq O)).trans hO.1]; ring
  have hφ_bij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hφ_inj, hcard_dom.trans
      (Configuration.fintypeCard_lines_four (P := P) (L := L) (s := q) (t := q)).symm⟩
  obtain ⟨⟨⟨p, hpO⟩, ⟨m, hpm⟩⟩, hm_eq⟩ := hφ_bij.2 l
  change m = l at hm_eq; subst hm_eq
  exact ⟨p, ⟨hpO, hpm⟩, fun p' ⟨hp'O, hp'l⟩ ↦ by
    by_contra hne; exact hO.2 p' hp'O p hpO hne ⟨m, hp'l, hpm⟩⟩

/-- In a thick generalized quadrangle of order $(q, q)$, every point lies on a unique line of a
spread $S$. -/
theorem IsGQSpread.existsUnique_mem_point {P L : Type*} [Membership P L] {q : ℕ}
    [Configuration.IsGeneralizedQuadrangle P L] [Configuration.HasPolygonOrder P L q q]
    {S : Set L} (hS : IsGQSpread q S) (p : P) :
    ∃! l : L, l ∈ S ∧ p ∈ l := by
  classical
  have _ : Configuration.IsGeneralizedPolygon P L 4 :=
    Configuration.IsGeneralizedQuadrangle.isGeneralizedPolygon_four
  have _ : Finite P :=
    Configuration.HasPolygonOrder.finite_points (P := P) (L := L) (n := 4) (s := q) (t := q)
  have _ : Finite L :=
    Configuration.HasPolygonOrder.finite_lines (P := P) (L := L) (n := 4) (s := q) (t := q)
  let _ : Fintype P := Fintype.ofFinite P; let _ : Fintype L := Fintype.ofFinite L
  let ψ : (Σ l : S, {x : P // x ∈ l.1}) → P := fun lx ↦ lx.2.1
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨⟨l₁, hl₁⟩, ⟨x₁, hxl₁⟩⟩ ⟨⟨l₂, hl₂⟩, ⟨x₂, hxl₂⟩⟩ heq
    change x₁ = x₂ at heq; subst heq
    have hl_eq : l₁ = l₂ := by
      by_contra hne; exact hS.2 l₁ hl₁ l₂ hl₂ hne ⟨x₁, hxl₁, hxl₂⟩
    subst hl_eq; rfl
  have hcard_dom : Fintype.card (Σ l : S, {x : P // x ∈ l.1}) = (q + 1) * (1 + q * q) := by
    rw [Fintype.card_sigma]
    have hfib : ∀ l : S, Fintype.card {x : P // x ∈ l.1} = q + 1 := fun l ↦ by
      rw [← Nat.card_eq_fintype_card, ← Configuration.pointCount]
      exact Configuration.IsLineRegular.pointCount_eq (P := P) (k := q + 1) l.1
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [show Fintype.card S = q ^ 2 + 1 from
      (Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq S)).trans hS.1]; ring
  have hψ_bij : Function.Bijective ψ := (Fintype.bijective_iff_injective_and_card ψ).mpr
    ⟨hψ_inj, hcard_dom.trans
      (Configuration.fintypeCard_points_four (P := P) (L := L) (s := q) (t := q)).symm⟩
  obtain ⟨⟨⟨l, hlS⟩, ⟨x, hxl⟩⟩, hx_eq⟩ := hψ_bij.2 p
  change x = p at hx_eq; subst hx_eq
  exact ⟨l, ⟨hlS, hxl⟩, fun l' ⟨hl'S, hpl'⟩ ↦ by
    by_contra hne; exact hS.2 l' hl'S l hlS hne ⟨x, hpl', hxl⟩⟩

end OvoidsAndSpreads

/-! ### 4. Simultaneous Ovoid and Spread in $W(F)$ in Characteristic $2$ -/

section CharTwoOvoidAndSpread

/-- Any nondegenerate alternating bilinear form on a $4$-dimensional vector space over $F$ is
isometric to `(Fin 4 → F, symplecticPair)`. -/
private noncomputable def symplecticEquivOfAlternating {F E : Type*} [Field F] [AddCommGroup E]
    [Module F E] (hE : Module.finrank F E = 4) (B : LinearMap.BilinForm F E)
    (halt : ∀ x : E, B x x = 0) (hnd : ∀ x : E, x ≠ 0 → ∃ y : E, B x y ≠ 0) :
    {Φ : (Fin 4 → F) ≃ₗ[F] E // ∀ u v : Fin 4 → F, B (Φ u) (Φ v) = symplecticPair u v} := by
  have _ : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have hskew : ∀ x y : E, B y x = -B x y := fun x y ↦ eq_neg_of_add_eq_zero_left <| by
    have h := halt (x + y)
    simpa only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] using h
  let bE := Module.finBasisOfFinrankEq F E hE
  let e₀ : E := bE 0; have he₀ : e₀ ≠ 0 := bE.ne_zero 0
  let y₀ : E := (hnd e₀ he₀).choose; have hy₀ : B e₀ y₀ ≠ 0 := (hnd e₀ he₀).choose_spec
  let f₀ : E := (B e₀ y₀)⁻¹ • y₀
  have hBe₀f₀ : B e₀ f₀ = 1 := by simp [f₀, map_smul, inv_mul_cancel₀ hy₀]
  have hBf₀e₀ : B f₀ e₀ = -1 := by rw [hskew, hBe₀f₀]
  let K₁ : Submodule F E := LinearMap.ker (B e₀)
  let K₂ : Submodule F E := LinearMap.ker (B f₀)
  let W₁ : Submodule F E := K₁ ⊓ K₂
  have hke₀ : Module.finrank F K₁ = 3 := by
    have h : Module.finrank F K₁ + 1 = Module.finrank F E :=
      finrank_ker_linearFunctional (v₀ := f₀) (by rw [hBe₀f₀]; exact one_ne_zero)
    omega
  have hkf₀ : Module.finrank F K₂ = 3 := by
    have h : Module.finrank F K₂ + 1 = Module.finrank F E :=
      finrank_ker_linearFunctional (v₀ := e₀) (by rw [hBf₀e₀]; exact neg_ne_zero.mpr one_ne_zero)
    omega
  have hnot_le : ¬ K₁ ≤ K₂ := fun hle ↦ by
    have he₀_f₀ : B f₀ e₀ = 0 := hle (halt e₀)
    rw [hBf₀e₀] at he₀_f₀; exact one_ne_zero (neg_eq_zero.mp he₀_f₀)
  have hlt : K₂ < K₁ ⊔ K₂ :=
    lt_of_le_of_ne le_sup_right fun h ↦ hnot_le (le_sup_left.trans h.symm.le)
  have hsup_gt : 3 < Module.finrank F (K₁ ⊔ K₂ : Submodule F E) := by
    rw [← hkf₀]; exact Submodule.finrank_lt_finrank_of_lt hlt
  have hsup_le : Module.finrank F (K₁ ⊔ K₂ : Submodule F E) ≤ 4 := by
    simpa [hE] using Submodule.finrank_le (K₁ ⊔ K₂ : Submodule F E)
  have hW₁_dim : Module.finrank F W₁ = 2 := by
    have hmod : Module.finrank F (K₁ ⊔ K₂ : Submodule F E) + Module.finrank F W₁ =
        Module.finrank F K₁ + Module.finrank F K₂ :=
      Submodule.finrank_sup_add_finrank_inf_eq K₁ K₂
    omega
  let bW₁ := Module.finBasisOfFinrankEq F W₁ hW₁_dim
  let e₁ : E := (bW₁ 0).1; have he₁_W₁ : e₁ ∈ W₁ := (bW₁ 0).2
  have he₁_ne : e₁ ≠ 0 := W₁.injective_subtype.ne (bW₁.ne_zero 0)
  let z₁ : E := (hnd e₁ he₁_ne).choose
  let y₁ : E := z₁ - (B e₀ z₁) • f₀ + (B f₀ z₁) • e₀
  have hy₁_W₁ : y₁ ∈ W₁ :=
    ⟨show B e₀ y₁ = 0 by simp [y₁, map_add, map_sub, map_smul, hBe₀f₀, halt],
     show B f₀ y₁ = 0 by simp [y₁, map_add, map_sub, map_smul, hBf₀e₀, halt]⟩
  have hBe₁e₀ : B e₁ e₀ = 0 := by rw [hskew, he₁_W₁.1, neg_zero]
  have hBe₁f₀ : B e₁ f₀ = 0 := by rw [hskew, he₁_W₁.2, neg_zero]
  have hBe₁y₁ : B e₁ y₁ ≠ 0 := by
    have heq : B e₁ y₁ = B e₁ z₁ := by simp [y₁, map_add, map_sub, map_smul, hBe₁e₀, hBe₁f₀]
    rw [heq]; exact (hnd e₁ he₁_ne).choose_spec
  let f₁ : E := (B e₁ y₁)⁻¹ • y₁; have hf₁_W₁ : f₁ ∈ W₁ := W₁.smul_mem _ hy₁_W₁
  have hBe₁f₁ : B e₁ f₁ = 1 := by simp [f₁, map_smul, inv_mul_cancel₀ hBe₁y₁]
  have hBf₁e₁ : B f₁ e₁ = -1 := by rw [hskew, hBe₁f₁]
  have hBe₀e₁ : B e₀ e₁ = 0 := he₁_W₁.1; have hBf₀e₁ : B f₀ e₁ = 0 := he₁_W₁.2
  have hBe₀f₁ : B e₀ f₁ = 0 := hf₁_W₁.1; have hBf₀f₁ : B f₀ f₁ = 0 := hf₁_W₁.2
  have hBf₁e₀ : B f₁ e₀ = 0 := by rw [hskew, hBe₀f₁, neg_zero]
  have hBf₁f₀ : B f₁ f₀ = 0 := by rw [hskew, hBf₀f₁, neg_zero]
  let φ : (Fin 4 → F) →ₗ[F] E :=
    { toFun := fun u ↦ u 0 • e₀ + u 1 • f₀ + u 2 • e₁ + u 3 • f₁
      map_add' := fun u v ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun c u ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
  have hφ_pair : ∀ u v : Fin 4 → F, B (φ u) (φ v) = symplecticPair u v := fun u v ↦ by
    change B (u 0 • e₀ + u 1 • f₀ + u 2 • e₁ + u 3 • f₁)
      (v 0 • e₀ + v 1 • f₀ + v 2 • e₁ + v 3 • f₁) = _
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      halt, hBe₀f₀, hBf₀e₀, hBe₁f₁, hBf₁e₁, hBe₀e₁, hBf₀e₁, hBe₀f₁, hBf₀f₁,
      hBe₁e₀, hBe₁f₀, hBf₁e₀, hBf₁f₀, symplecticPair_def]
    ring
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu; refine eq_zero_of_forall_symplecticPair_eq_zero fun v ↦ ?_
    rw [← hφ_pair u v, (hu : φ u = 0), map_zero, LinearMap.zero_apply]
  exact ⟨LinearEquiv.ofBijective φ ⟨hφ_inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((Module.finrank_fin_fun F).trans hE.symm)).mp hφ_inj⟩, hφ_pair⟩

/-- Over every finite field $F$ of characteristic $2$ (`|F| = q`), the symplectic generalized
quadrangle $W(F)$ simultaneously admits both an ovoid $O$ (`IsGQOvoid q O`) and a spread $S$
(`IsGQSpread q S`). -/
theorem exists_ovoid_and_spread_symplectic_of_charTwo (F : Type*) [Field F] [Fintype F]
    [CharP F 2] :
    ∃ (O : Set (SymplecticPoint F)) (S : Set (SymplecticLine F)),
      IsGQOvoid (L := SymplecticLine F) (Fintype.card F) O ∧
      IsGQSpread (Fintype.card F) S := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := FiniteField.Extension F 2 2
  have hFK : Module.finrank F K = 2 := FiniteField.finrank_extension F 2 2
  have _ : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  let E := FiniteField.Extension K 2 2
  have hKE : Module.finrank K E = 2 := FiniteField.finrank_extension K 2 2
  have _ : CharP E 2 := charP_of_injective_algebraMap (algebraMap K E).injective 2
  let _ : Algebra F E := ((algebraMap K E).comp (algebraMap F K)).toAlgebra
  have _ : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq' rfl
  have _ : FiniteDimensional F K := Module.finite_of_finrank_pos (by omega)
  have _ : FiniteDimensional K E := Module.finite_of_finrank_pos (by omega)
  have _ : FiniteDimensional F E := Module.Finite.trans K E
  have hFE : Module.finrank F E = 4 := by
    rw [← Module.finrank_mul_finrank F K E, hFK, hKE]
  let bK := Module.finBasisOfFinrankEq F K hFK; let ℓ : K →ₗ[F] F := bK.coord 0
  have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ by
    have h1 : ℓ (bK 0) = 0 := by rw [h0]; rfl
    simp [ℓ] at h1
  let NK : QuadraticMap K E K := relNormQuadMap K E hKE
  let Q : QuadraticForm F E := ℓ.compQuadraticMap' NK
  have hQ_apply : ∀ x : E, Q x = ℓ (Algebra.norm K x) := fun x ↦ by
    change ℓ (NK x) = ℓ (Algebra.norm K x); rw [relNormQuadMap_apply]
  have hQ_polar : ∀ x y : E, QuadraticMap.polar Q x y = ℓ (QuadraticMap.polar NK x y) := by
    intro x y
    change Q (x + y) - Q x - Q y = ℓ (NK (x + y) - NK x - NK y)
    simp only [hQ_apply, map_sub, NK, relNormQuadMap_apply]
  let B : LinearMap.BilinForm F E := QuadraticMap.polarBilin Q
  have hB_apply : ∀ x y : E, B x y = QuadraticMap.polar Q x y := fun _ _ ↦ rfl
  have hB_alt : ∀ x : E, B x x = 0 := fun x ↦ by
    rw [hB_apply, QuadraticMap.polar_self, two_smul]; exact CharTwo.add_self_eq_zero (Q x)
  have hB_nd : ∀ x : E, x ≠ 0 → ∃ y : E, B x y ≠ 0 := fun x hx ↦ by
    obtain ⟨y₀, hy₀⟩ := polar_relNormQuadMap_nondegenerate hKE hx
    have hy₀' : QuadraticMap.polarBilin NK x y₀ ≠ 0 := hy₀
    obtain ⟨y, hy⟩ := surjective_linearFunctional_of_ne_zero (f := QuadraticMap.polarBilin NK x)
      hy₀' (bK 0)
    refine ⟨y, ?_⟩; rw [hB_apply, hQ_polar]
    change ℓ (QuadraticMap.polarBilin NK x y) ≠ 0; rw [hy]; simp [ℓ]
  obtain ⟨Φ, hΦ⟩ := symplecticEquivOfAlternating hFE B hB_alt hB_nd
  let mapΦ : SymplecticPoint F ≃ ℙ F E := projectivizationEquivOfLinearEquiv Φ
  let O_E : Set (ℙ F E) := {q : ℙ F E | ℓ (Algebra.norm K q.rep) = 0}
  let O : Set (SymplecticPoint F) := mapΦ ⁻¹' O_E
  have hmap_eq : ∀ p : SymplecticPoint F,
      mapΦ p = Projectivization.mk F (Φ p.rep) (Φ.map_ne_zero_iff.mpr p.rep_ne_zero) := by
    intro p; rw [projectivizationEquivOfLinearEquiv_apply]; conv_lhs => rw [← p.mk_rep]
    exact Projectivization.map_mk Φ.toLinearMap Φ.injective p.rep p.rep_ne_zero
  have hO_mem : ∀ p : SymplecticPoint F, p ∈ O ↔ ℓ (Algebra.norm K (Φ p.rep)) = 0 := fun p ↦ by
    have hne := Φ.map_ne_zero_iff.mpr p.rep_ne_zero
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (Φ p.rep) hne
    change ℓ (Algebra.norm K (mapΦ p).rep) = 0 ↔ _
    rw [hmap_eq p, ← ha, ← hQ_apply, Units.smul_def, Q.map_smul, hQ_apply, smul_eq_mul,
      mul_eq_zero, mul_self_eq_zero]
    simp [a.ne_zero]
  have hO_ovoid : IsGQOvoid (L := SymplecticLine F) (Fintype.card F) O := by
    refine ⟨?_, ?_⟩
    · have himg : mapΦ.symm '' O_E = O := by ext p; simp [O]
      rw [← himg, Set.ncard_image_of_injective _ mapΦ.symm.injective]
      exact ncard_quadricZero_of_relNorm hFK hKE hℓ_ne
    · intro x hx y hy hxy ⟨l, hxl, hyl⟩
      have hpair0 : symplecticPair x.rep y.rep = 0 :=
        l.2.2 x.rep (rep_mem_of_mem_symplecticLine hxl) y.rep (rep_mem_of_mem_symplecticLine hyl)
      have hpol0 : ℓ (QuadraticMap.polar NK (Φ x.rep) (Φ y.rep)) = 0 := by
        rw [← hQ_polar, ← hB_apply, hΦ, hpair0]
      have hux := Φ.map_ne_zero_iff.mpr x.rep_ne_zero
      have huy := Φ.map_ne_zero_iff.mpr y.rep_ne_zero
      have hmk_eq := eq_point_of_quad_and_polar_zero hFK hKE hℓ_ne hux huy
        ((hO_mem x).mp hx) ((hO_mem y).mp hy) hpol0
      exact hxy (mapΦ.injective (by rw [hmap_eq x, hmap_eq y, hmk_eq]))
  let lineOfK : ℙ K E → SymplecticLine F := fun r ↦
    let WK : Submodule K E := r.submodule
    let WF : Submodule F E := WK.restrictScalars F
    let W : Submodule F (Fin 4 → F) := WF.comap Φ.toLinearMap
    ⟨W, by
      have hWF_dim : Module.finrank F WF = 2 := by
        change Module.finrank F WK = 2
        rw [← Module.finrank_mul_finrank F K WK, hFK, r.finrank_submodule, mul_one]
      have hmap : W.map Φ.toLinearMap = WF := Submodule.map_comap_eq_of_surjective Φ.surjective WF
      exact (W.equivMapOfInjective Φ.toLinearMap Φ.injective).finrank_eq.trans
        (hmap.symm ▸ hWF_dim),
    by
      intro u hu v hv; rw [← hΦ, hB_apply, hQ_polar]
      have huK : Φ u ∈ K ∙ r.rep := r.submodule_eq ▸ hu
      have hvK : Φ v ∈ K ∙ r.rep := r.submodule_eq ▸ hv
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp huK
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hvK
      rw [← ha, ← hb, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
        QuadraticMap.polar_self, two_smul, CharTwo.add_self_eq_zero, smul_zero, smul_zero,
        map_zero]⟩
  have hlineOfK_inj : Function.Injective lineOfK := fun r₁ r₂ heq ↦ by
    have hW_eq : (lineOfK r₁).1 = (lineOfK r₂).1 := congrArg Subtype.val heq
    have hWF_eq : (r₁.submodule.restrictScalars F) = (r₂.submodule.restrictScalars F) := by
      have h1 := Submodule.map_comap_eq_of_surjective Φ.surjective
        (r₁.submodule.restrictScalars F)
      have h2 := Submodule.map_comap_eq_of_surjective Φ.surjective
        (r₂.submodule.restrictScalars F)
      exact h1.symm.trans ((congrArg (Submodule.map Φ.toLinearMap) hW_eq).trans h2)
    have hWK_eq : r₁.submodule = r₂.submodule :=
      SetLike.ext fun x ↦ SetLike.ext_iff.mp hWF_eq x
    exact Projectivization.submodule_injective hWK_eq
  let S : Set (SymplecticLine F) := Set.range lineOfK
  have hS_spread : IsGQSpread (Fintype.card F) S := by
    refine ⟨?_, ?_⟩
    · dsimp only [S]
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hlineOfK_inj, Set.ncard_univ,
        Projectivization.card_of_finrank_two K E hKE,
        Module.natCard_eq_pow_finrank (K := F) (V := K), hFK, Nat.card_eq_fintype_card]
    · rintro l₁ ⟨r₁, rfl⟩ l₂ ⟨r₂, rfl⟩ hne ⟨p, hp₁, hp₂⟩
      apply hne
      congr 1
      have hΦp_ne : Φ p.rep ≠ 0 := Φ.map_ne_zero_iff.mpr p.rep_ne_zero
      have hm₁ : Φ p.rep ∈ r₁.submodule := rep_mem_of_mem_symplecticLine hp₁
      have hm₂ : Φ p.rep ∈ r₂.submodule := rep_mem_of_mem_symplecticLine hp₂
      let qK : ℙ K E := Projectivization.mk K (Φ p.rep) hΦp_ne
      have hq₁ : qK.submodule = r₁.submodule :=
        Submodule.eq_of_le_of_finrank_eq (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hm₁)
          (qK.finrank_submodule.trans r₁.finrank_submodule.symm)
      have hq₂ : qK.submodule = r₂.submodule :=
        Submodule.eq_of_le_of_finrank_eq (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hm₂)
          (qK.finrank_submodule.trans r₂.finrank_submodule.symm)
      exact Projectivization.submodule_injective (hq₁.symm.trans hq₂)
  exact ⟨O, S, hO_ovoid, hS_spread⟩

/-- For every positive exponent $r \ne 0$, the symplectic generalized quadrangle
$W(\mathrm{GF}(2^r))$ of order $(2^r, 2^r)$ simultaneously admits both an ovoid and a spread. -/
theorem exists_ovoid_and_spread_symplectic_two_pow {r : ℕ} (hr : r ≠ 0) :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∃ (O : Set (SymplecticPoint (GaloisField 2 r)))
      (S : Set (SymplecticLine (GaloisField 2 r))),
      IsGQOvoid (L := SymplecticLine (GaloisField 2 r)) (2 ^ r) O ∧
      IsGQSpread (2 ^ r) S := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 r
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2 ^ r :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 r hr)
  rw [← hcard]
  exact exists_ovoid_and_spread_symplectic_of_charTwo F

/-- Non-degenerate intended-domain witness at $q = 4$ ($q \ge 3$): over `GaloisField 2 2`, the
symplectic generalized quadrangle $W(4)$ is a finite thick generalized quadrangle of order
$(4, 4)$ that simultaneously admits both an ovoid $O$ (`IsGQOvoid 4 O`) and a spread $S$
(`IsGQSpread 4 S`). -/
theorem exists_ovoid_and_spread_symplectic_four :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Configuration.IsGeneralizedQuadrangle
      (SymplecticPoint (GaloisField 2 2)) (SymplecticLine (GaloisField 2 2)) ∧
    ∃ (_ : Configuration.HasPolygonOrder
        (SymplecticPoint (GaloisField 2 2)) (SymplecticLine (GaloisField 2 2)) 4 4)
      (O : Set (SymplecticPoint (GaloisField 2 2)))
      (S : Set (SymplecticLine (GaloisField 2 2))),
      IsGQOvoid (L := SymplecticLine (GaloisField 2 2)) 4 O ∧
      IsGQSpread 4 S := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 2
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 4 :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 2 (by decide))
  have hord : Configuration.HasPolygonOrder (SymplecticPoint F) (SymplecticLine F) 4 4 := by
    rw [← hcard]
    exact inferInstance
  obtain ⟨O, S, hO, hS⟩ := exists_ovoid_and_spread_symplectic_two_pow (r := 2) (by decide)
  exact ⟨inferInstance, hord, O, S, hO, hS⟩

end CharTwoOvoidAndSpread

end Papers.arxiv_2305_17014

end


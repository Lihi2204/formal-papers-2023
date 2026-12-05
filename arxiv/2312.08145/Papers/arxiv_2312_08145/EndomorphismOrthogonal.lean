module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Cossu, "Some applications of a new
   approach to factorization", arXiv:2312.08145, https://arxiv.org/abs/2312.08145. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.Premonoid
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.Projective
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projection


/-!
# Invertible Linear Maps and the Cartan–Dieudonné Theorem

Formalizes Section 5 ("Invertible linear maps over a finite dimensional vector space") of
Laura Cossu, *Some applications of a new approach to factorization*, `arXiv:2312.08145`, under
standard Lean axioms:
- Remark 5.1 (`rem:endo`): `fixSubmodule f`, direct-summand splitting of `fixSubmodule f` for
  endomorphisms `f : Module.End D M` of a finite free module over a PID `D`, characterization of
  the `rfix`-preorder (`rfix_end_le_iff`) and its unique unit `1` (`rfix_end_isUnit_iff`), strong
  Artinianity of `Premonoid.rfix (Module.End D M)`, and
  `ht(f) ≤ Module.finrank D M - Module.finrank D (fixSubmodule f)`.
- Proposition 5.2 (`pro: quarks in endo`): characterization of `rfix`-quarks in
  `unitSubmonoidEnd D M` via `Module.finrank D (fixSubmodule f) + 1 = Module.finrank D M`.
- Remark 5.3 (`rem: orthogonal`): `orthogonalSubmonoid E`, equivalence between codimension-`1`
  fixed-point subspace and `IsOrthogonalReflection`, and characterization of `rfix`-quarks of
  `orthogonalSubmonoid E` as orthogonal reflections.
- Proposition 5.4: every `rfix`-irreducible of `orthogonalSubmonoid E` is an orthogonal reflection.
- Corollary 5.5 (`cor: CD`, Cartan–Dieudonné theorem): every orthogonal transformation of a
  finite-dimensional real inner product space `E` (and of `EuclideanSpace ℝ (Fin n)`) is a
  product of at most `Module.finrank ℝ E` (respectively `n`) reflections.
-/

public section

namespace Papers.arxiv_2312_08145

open Semigroup

/-! ### 1. Remark 5.1: Endomorphism Ring of a Finite Free Module over a PID -/

/-- The fixed-point submodule `{x ∈ M | f x = x}` of an endomorphism `f : Module.End D M`. -/
@[expose]
def fixSubmodule {D M : Type*} [Semiring D] [AddCommMonoid M] [Module D M]
    (f : Module.End D M) : Submodule D M where
  carrier := {x : M | f x = x}
  zero_mem' := map_zero f
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢; rw [hx, hy]
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, map_smul] at hx ⊢; rw [hx]

/-- Definitional unfolding of `fixSubmodule`. -/
lemma fixSubmodule_def {D M : Type*} [Semiring D] [AddCommMonoid M] [Module D M]
    (f : Module.End D M) :
    (fixSubmodule f : Set M) = {x : M | f x = x} :=
  rfl

/-- Membership characterization for `fixSubmodule`. -/
@[simp]
theorem mem_fixSubmodule_iff {D M : Type*} [Semiring D] [AddCommMonoid M] [Module D M]
    {f : Module.End D M} {x : M} :
    x ∈ fixSubmodule f ↔ f x = x :=
  Iff.rfl

/-- Over a ring, `fixSubmodule f` coincides with `LinearMap.ker (f - 1)`. -/
theorem fixSubmodule_eq_ker {D M : Type*} [Ring D] [AddCommGroup M] [Module D M]
    (f : Module.End D M) :
    fixSubmodule f = LinearMap.ker (f - 1) := by
  ext x; simp [sub_eq_zero]

/-- The identity endomorphism fixes the whole module. -/
@[simp]
theorem fixSubmodule_one {D M : Type*} [Semiring D] [AddCommMonoid M] [Module D M] :
    fixSubmodule (1 : Module.End D M) = ⊤ := by
  ext x; simp

/-- An endomorphism equals `1` if and only if its fixed-point submodule is `⊤`. -/
@[simp]
theorem fixSubmodule_eq_top_iff {D M : Type*} [Semiring D] [AddCommMonoid M] [Module D M]
    {f : Module.End D M} :
    fixSubmodule f = ⊤ ↔ f = 1 := by
  constructor
  · intro htop; ext x
    have hx : x ∈ fixSubmodule f := by rw [htop]; exact Submodule.mem_top
    exact hx
  · rintro rfl; exact fixSubmodule_one

/-- Vectors fixed by both `f` and `g` are fixed by `f * g`. -/
theorem fixSubmodule_inf_le_mul {D M : Type*} [Semiring D] [AddCommMonoid M] [Module D M]
    (f g : Module.End D M) :
    fixSubmodule f ⊓ fixSubmodule g ≤ fixSubmodule (f * g) := by
  intro x hx
  simp only [Submodule.mem_inf, mem_fixSubmodule_iff] at hx
  simp [hx.2, hx.1]

/-- **Remark 5.1(1) (first part)**: For every endomorphism `f` of a finite free module `M` over a
principal ideal domain `D`, `fixSubmodule f` is a direct summand of `M`. -/
theorem fixSubmodule_exists_isCompl {D M : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [AddCommGroup M] [Module D M] [Module.Free D M] [Module.Finite D M]
    (f : Module.End D M) :
    ∃ W : Submodule D M, IsCompl (fixSubmodule f) W := by
  rw [fixSubmodule_eq_ker]
  let φ : M →ₗ[D] M := f - 1
  have hfree_quot : Module.Free D (M ⧸ LinearMap.ker φ) :=
    Module.Free.of_equiv φ.quotKerEquivRange.symm
  rcases Module.projective_lifting_property (LinearMap.ker φ).mkQ LinearMap.id
    (Submodule.mkQ_surjective _) with ⟨s, hs⟩
  refine ⟨LinearMap.range s, isCompl_iff.mpr ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩⟩
  · rw [eq_bot_iff]; rintro x ⟨hxk, y, rfl⟩
    have hy : (LinearMap.ker φ).mkQ (s y) = y := LinearMap.congr_fun hs y
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hxk] at hy
    rw [← hy, map_zero]; rfl
  · rw [eq_top_iff]; intro x _
    let y : M ⧸ LinearMap.ker φ := (LinearMap.ker φ).mkQ x
    have hmem_ker : x - s y ∈ LinearMap.ker φ := (Submodule.Quotient.mk_eq_zero _).mp (by
      change (LinearMap.ker φ).mkQ (x - s y) = 0
      rw [map_sub, ← LinearMap.comp_apply, LinearMap.congr_fun hs y, LinearMap.id_apply, sub_self])
    rw [← sub_add_cancel x (s y)]; exact Submodule.add_mem_sup hmem_ker ⟨y, rfl⟩

/-- **Remark 5.1(1) (second part)**: If `fixSubmodule f < fixSubmodule g` for endomorphisms
`f, g : Module.End D M` of a finite free module over a PID, then `fixSubmodule g` splits as a
direct sum `fixSubmodule f ⊕ N` for some nonzero submodule `N`. -/
theorem fixSubmodule_exists_compl_of_lt {D M : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [AddCommGroup M] [Module D M] [Module.Free D M] [Module.Finite D M]
    {f g : Module.End D M} (hfg : fixSubmodule f < fixSubmodule g) :
    ∃ N : Submodule D M, N ≠ ⊥ ∧ Disjoint (fixSubmodule f) N ∧
      fixSubmodule f ⊔ N = fixSubmodule g := by
  rcases fixSubmodule_exists_isCompl f with ⟨W, hW⟩
  have hsup : fixSubmodule f ⊔ W ⊓ fixSubmodule g = fixSubmodule g := by
    rw [← sup_inf_assoc_of_le W (le_of_lt hfg), hW.sup_eq_top, top_inf_eq]
  refine ⟨W ⊓ fixSubmodule g, fun hbot => ne_of_lt hfg ?_,
    hW.disjoint.mono_right inf_le_left, hsup⟩
  rwa [hbot, sup_bot_eq] at hsup

/-- **Remark 5.1(2) (preorder characterization)**: In `Premonoid.rfix (Module.End D M)` for a
free module `M` over a commutative ring `D`, `f ≤ g` iff `fixSubmodule g ≤ fixSubmodule f`. -/
theorem rfix_end_le_iff {D M : Type*} [CommRing D] [AddCommGroup M] [Module D M]
    [Module.Free D M] {f g : Module.End D M} :
    (Premonoid.rfix (Module.End D M)).le f g ↔ fixSubmodule g ≤ fixSubmodule f := by
  rw [Premonoid.rfix_le_iff]
  constructor
  · intro hle x hx
    rw [mem_fixSubmodule_iff] at hx ⊢
    by_cases hne : Nonempty (Module.Free.ChooseBasisIndex D M)
    · rcases hne with ⟨i₀⟩
      let b := Module.Free.chooseBasis D M
      let h : Module.End D M := (b.coord i₀).smulRight x
      have hgh : g * h = h := by ext y; simp [h, map_smul, hx]
      simpa [h] using LinearMap.congr_fun (hle h hgh) (b i₀)
    · have hemp : IsEmpty (Module.Free.ChooseBasisIndex D M) := not_nonempty_iff.mp hne
      have hsub : Subsingleton M := (Module.Free.chooseBasis D M).repr.toEquiv.subsingleton
      exact Subsingleton.elim _ _
  · intro hsub h hgh; ext y; exact hsub (LinearMap.congr_fun hgh y)

/-- Strict preorder characterization in `Premonoid.rfix (Module.End D M)`. -/
theorem rfix_end_lt_iff {D M : Type*} [CommRing D] [AddCommGroup M] [Module D M]
    [Module.Free D M] {f g : Module.End D M} :
    (Premonoid.rfix (Module.End D M)).lt f g ↔ fixSubmodule g < fixSubmodule f := by
  rw [Premonoid.lt_iff, rfix_end_le_iff, rfix_end_le_iff, lt_iff_le_not_ge]

/-- **Remark 5.1(2) (units)**: The unique unit of `Premonoid.rfix (Module.End D M)` is `1`. -/
theorem rfix_end_isUnit_iff {D M : Type*} [Semiring D] [AddCommMonoid M] [Module D M]
    {u : Module.End D M} :
    (Premonoid.rfix (Module.End D M)).IsUnit u ↔ u = 1 :=
  Premonoid.rfix_isUnit_iff

private lemma finrank_add_finrank_eq_of_isCompl {D M : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [AddCommGroup M] [Module D M] [Module.Free D M] [Module.Finite D M]
    {S T : Submodule D M} (hST : IsCompl S T) :
    Module.finrank D S + Module.finrank D T = Module.finrank D M := by
  have hfreeS : Module.Free D S := Module.free_of_finite_type_torsion_free'
  have hfreeT : Module.Free D T := Module.free_of_finite_type_torsion_free'
  have heq := (Submodule.prodEquivOfIsCompl S T hST).finrank_eq
  rwa [Module.finrank_prod] at heq

private lemma finrank_fixSubmodule_lt_of_lt {D M : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [AddCommGroup M] [Module D M] [Module.Free D M] [Module.Finite D M]
    {f g : Module.End D M} (hfg : fixSubmodule f < fixSubmodule g) :
    Module.finrank D (fixSubmodule f) < Module.finrank D (fixSubmodule g) := by
  rcases fixSubmodule_exists_compl_of_lt hfg with ⟨N, hN_ne, hdisj, hsup⟩
  let f' : Submodule D (fixSubmodule g) := (fixSubmodule f).comap (fixSubmodule g).subtype
  let N' : Submodule D (fixSubmodule g) := N.comap (fixSubmodule g).subtype
  have hfreeG : Module.Free D (fixSubmodule g) := Module.free_of_finite_type_torsion_free'
  have hcompl : IsCompl f' N' := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨eq_bot_iff.mpr ?_, eq_top_iff.mpr ?_⟩
    · rintro ⟨x, hxg⟩ ⟨hxf, hxN⟩
      have hx0 : x = 0 := hdisj.le_bot ⟨hxf, hxN⟩
      subst hx0; rfl
    · rintro ⟨x, hxg⟩ _
      have hxg' : x ∈ fixSubmodule f ⊔ N := hsup.symm ▸ hxg
      rcases Submodule.mem_sup.mp hxg' with ⟨a, ha, b, hb, hab⟩
      have hag : a ∈ fixSubmodule g := le_of_lt hfg ha
      have hbg : b ∈ fixSubmodule g := by
        rw [← sub_eq_of_eq_add (hab.symm.trans (add_comm a b))]
        exact (fixSubmodule g).sub_mem hxg hag
      rw [← (Subtype.ext hab : (⟨a, hag⟩ : fixSubmodule g) + ⟨b, hbg⟩ = ⟨x, hxg⟩)]
      exact Submodule.add_mem_sup ha hb
  have hsum_rk := finrank_add_finrank_eq_of_isCompl hcompl
  have heq_f : Module.finrank D f' = Module.finrank D (fixSubmodule f) :=
    (Submodule.comapSubtypeEquivOfLe (le_of_lt hfg)).finrank_eq
  have heq_N : Module.finrank D N' = Module.finrank D N :=
    (Submodule.comapSubtypeEquivOfLe (hsup ▸ le_sup_right)).finrank_eq
  have hfreeN : Module.Free D N := Module.free_of_finite_type_torsion_free'
  have hntN : Nontrivial N := by
    rw [nontrivial_iff]; by_contra hsub; push Not at hsub
    exact hN_ne (eq_bot_iff.mpr fun v hv => congrArg Subtype.val (hsub ⟨v, hv⟩ 0))
  have hposN : 0 < Module.finrank D N := Module.finrank_pos
  omega

private lemma chain_length_add_finrank_le {D M : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [AddCommGroup M] [Module D M] [Module.Free D M] [Module.Finite D M] :
    ∀ (l : List (Module.End D M)) (f : Module.End D M),
      l.head? = some f →
      (∀ y ∈ l, ¬ (Premonoid.rfix (Module.End D M)).IsUnit y) →
      l.IsChain (fun a b => (Premonoid.rfix (Module.End D M)).lt b a) →
      l.length + Module.finrank D (fixSubmodule f) ≤ Module.finrank D M
  | [], _, hhead, _, _ => by simp at hhead
  | [f'], f, hhead, hnu, _ => by
    have hff' : f' = f := Option.some.inj hhead
    subst hff'
    have hf1 : f' ≠ 1 := mt rfix_end_isUnit_iff.mpr (hnu f' List.mem_cons_self)
    have hlt1 : fixSubmodule f' < fixSubmodule (1 : Module.End D M) := by
      rw [fixSubmodule_one]
      exact lt_top_iff_ne_top.mpr (mt fixSubmodule_eq_top_iff.mp hf1)
    have hrk := finrank_fixSubmodule_lt_of_lt hlt1
    rw [fixSubmodule_one, finrank_top] at hrk
    simp only [List.length_singleton]; omega
  | f' :: g :: gs, f, hhead, hnu, hchain => by
    have hff' : f' = f := Option.some.inj hhead
    subst hff'
    rw [List.isChain_cons_cons] at hchain
    have hrk_gf := finrank_fixSubmodule_lt_of_lt (rfix_end_lt_iff.mp hchain.1)
    have hih := chain_length_add_finrank_le (g :: gs) g rfl
      (fun y hy => hnu y (List.mem_cons_of_mem f' hy)) hchain.2
    simp only [List.length_cons] at hih ⊢; omega

/-- **Remark 5.1(3) (height bound)**: In `Premonoid.rfix (Module.End D M)` over a PID `D`, the
height of every endomorphism `f` is bounded above by
`Module.finrank D M - Module.finrank D (fixSubmodule f)`. -/
theorem rfix_end_height_le {D M : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [AddCommGroup M] [Module D M] [Module.Free D M] [Module.Finite D M]
    (f : Module.End D M) :
    (Premonoid.rfix (Module.End D M)).height f ≤
      (Module.finrank D M - Module.finrank D (fixSubmodule f) : ℕ) := by
  rw [Premonoid.height_def]
  apply sSup_le
  rintro _ ⟨l, hhead, hnu, hchain, rfl⟩
  have hle := chain_length_add_finrank_le l f hhead hnu hchain
  exact_mod_cast (by omega : l.length ≤ Module.finrank D M - Module.finrank D (fixSubmodule f))

/-- **Remark 5.1(3) (strong Artinianity)**: `Premonoid.rfix (Module.End D M)` is strongly
Artinian for every finite free module `M` over a PID `D`. -/
theorem rfix_end_isStronglyArtinian {D M : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [AddCommGroup M] [Module D M] [Module.Free D M] [Module.Finite D M] :
    (Premonoid.rfix (Module.End D M)).IsStronglyArtinian := fun f =>
  lt_of_le_of_lt (rfix_end_height_le f) (ENat.natCast_lt_top _)

/-- **Remark 5.1(3) (natural-number height bound)**: For every `f : Module.End D M`,
`((Premonoid.rfix (Module.End D M)).height f).toNat ≤
Module.finrank D M - Module.finrank D (fixSubmodule f)`. -/
theorem rfix_end_height_toNat_le {D M : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [AddCommGroup M] [Module D M] [Module.Free D M] [Module.Finite D M]
    (f : Module.End D M) :
    ((Premonoid.rfix (Module.End D M)).height f).toNat ≤
      Module.finrank D M - Module.finrank D (fixSubmodule f) := by
  have h := rfix_end_height_le f
  lift (Premonoid.rfix (Module.End D M)).height f to ℕ using
    ne_of_lt (rfix_end_isStronglyArtinian f) with k
  exact_mod_cast h

/-! ### 2. Proposition 5.2: Quarks in the Group of Units of `End(M)` -/

/-- The group of units `Rˣ` realized as a submonoid of `Module.End D M`. -/
def unitSubmonoidEnd (D M : Type*) [Semiring D] [AddCommMonoid M] [Module D M] :
    Submonoid (Module.End D M) :=
  IsUnit.submonoid (Module.End D M)

/-- Membership in `unitSubmonoidEnd D M`. -/
@[simp]
theorem mem_unitSubmonoidEnd_iff {D M : Type*} [Semiring D] [AddCommMonoid M] [Module D M]
    {f : Module.End D M} :
    f ∈ unitSubmonoidEnd D M ↔ IsUnit f :=
  Iff.rfl

/-- **Proposition 5.2 (`pro: quarks in endo`)**: An invertible endomorphism `f` of a finite free
module `M` over a PID `D` is an `rfix`-quark of `unitSubmonoidEnd D M` if and only if
`Module.finrank D (fixSubmodule (f : Module.End D M)) + 1 = Module.finrank D M`. -/
theorem isQuark_unitSubmonoidEnd_iff {D M : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [AddCommGroup M] [Module D M] [Module.Free D M] [Module.Finite D M]
    (f : unitSubmonoidEnd D M) :
    ((Premonoid.rfix (Module.End D M)).subpremonoid (unitSubmonoidEnd D M)).IsQuark f ↔
      Module.finrank D (fixSubmodule (f : Module.End D M)) + 1 = Module.finrank D M := by
  let ℋ := (Premonoid.rfix (Module.End D M)).subpremonoid (unitSubmonoidEnd D M)
  constructor
  · intro hq
    have hf_nu : ¬ ℋ.IsUnit f := hq.1
    rw [Premonoid.subpremonoid_isUnit_iff, rfix_end_isUnit_iff] at hf_nu
    have hlt1 : fixSubmodule (f : Module.End D M) < fixSubmodule (1 : Module.End D M) := by
      rw [fixSubmodule_one]
      exact lt_top_iff_ne_top.mpr (mt fixSubmodule_eq_top_iff.mp hf_nu)
    have hd_lt : Module.finrank D (fixSubmodule (f : Module.End D M)) < Module.finrank D M := by
      have h := finrank_fixSubmodule_lt_of_lt hlt1
      rwa [fixSubmodule_one, finrank_top] at h
    by_contra hne
    have hd2 : Module.finrank D (fixSubmodule (f : Module.End D M)) + 2 ≤ Module.finrank D M := by
      omega
    rcases fixSubmodule_exists_isCompl (f : Module.End D M) with ⟨W, hW⟩
    have hrk_sum := finrank_add_finrank_eq_of_isCompl hW
    have hfreeF : Module.Free D (fixSubmodule (f : Module.End D M)) :=
      Module.free_of_finite_type_torsion_free'
    have hfreeW : Module.Free D W := Module.free_of_finite_type_torsion_free'
    let bF := Module.Free.chooseBasis D (fixSubmodule (f : Module.End D M))
    let bW := Module.Free.chooseBasis D W
    let e := Submodule.prodEquivOfIsCompl (fixSubmodule (f : Module.End D M)) W hW
    let b := (bF.prod bW).map e
    have hcardW : 1 < Fintype.card (Module.Free.ChooseBasisIndex D W) := by
      rw [← Module.finrank_eq_card_chooseBasisIndex]; omega
    rcases Fintype.one_lt_card_iff.mp hcardW with ⟨j₀, j₁, hj_ne⟩
    classical
    let swapW : Module.Free.ChooseBasisIndex D W → Module.Free.ChooseBasisIndex D W :=
      fun j => if j = j₀ then j₁ else if j = j₁ then j₀ else j
    have hswap_invol : Function.Involutive swapW := by
      intro j; dsimp [swapW]; split_ifs with h1 h2 h3 <;> simp_all
    let g : Module.End D M := b.constr D fun s => match s with
      | Sum.inl i => b (Sum.inl i)
      | Sum.inr j => b (Sum.inr (swapW j))
    have hg_sq : g * g = 1 := by
      apply b.ext; intro s; cases s with
      | inl i => simp [g]
      | inr j => simp [g, hswap_invol j]
    let g' : unitSubmonoidEnd D M := ⟨g, ⟨⟨g, g, hg_sq, hg_sq⟩, rfl⟩⟩
    have hg_ne1 : g ≠ 1 := by
      intro hg1
      have h0 := LinearMap.congr_fun hg1 (b (Sum.inr j₀))
      simp only [g, Module.Basis.constr_basis, swapW, ↓reduceIte] at h0
      exact hj_ne (Sum.inr.inj (b.injective h0)).symm
    have hg_nu : ¬ ℋ.IsUnit g' := by
      rw [Premonoid.subpremonoid_isUnit_iff, rfix_end_isUnit_iff]; exact hg_ne1
    have hfix_le : fixSubmodule (f : Module.End D M) ≤ fixSubmodule g := by
      intro x hx; rw [mem_fixSubmodule_iff]
      let xF : fixSubmodule (f : Module.End D M) := ⟨x, hx⟩
      have hx_span : xF ∈ Submodule.span D (Set.range bF) := bF.span_eq ▸ Submodule.mem_top
      have hmem_f : ∀ y ∈ Submodule.span D (Set.range bF), g (y : M) = (y : M) := by
        intro y hy; induction hy using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨i, rfl⟩
          have hbF : (bF i : M) = b (Sum.inl i) := by simp [b, e, Module.Basis.prod_apply]
          rw [hbF]; simp [g]
        | zero => simp
        | add u v _ _ ihu ihv => simp only [Submodule.coe_add, map_add, ihu, ihv]
        | smul c u _ ihu => simp only [Submodule.coe_smul, map_smul, ihu]
      exact hmem_f xF hx_span
    let w₀ : M := b (Sum.inr j₀) + b (Sum.inr j₁)
    have hw₀_fix_g : w₀ ∈ fixSubmodule g := by
      rw [mem_fixSubmodule_iff]
      have h0 : swapW j₀ = j₁ := by simp [swapW]
      have h1 : swapW j₁ = j₀ := by simp [swapW, hj_ne.symm]
      simp [w₀, g, map_add, h0, h1, add_comm]
    have hw₀_mem_W : w₀ ∈ W := by
      have hb0 : b (Sum.inr j₀) = (bW j₀ : M) := by simp [b, e, Module.Basis.prod_apply]
      have hb1 : b (Sum.inr j₁) = (bW j₁ : M) := by simp [b, e, Module.Basis.prod_apply]
      rw [show w₀ = ((bW j₀ + bW j₁ : W) : M) by simp [w₀, hb0, hb1]]; exact (bW j₀ + bW j₁).2
    have hw₀_ne : w₀ ≠ 0 := by
      intro hzero
      have hcoord := DFunLike.congr_fun (congrArg b.repr hzero) (Sum.inr j₀)
      simp [w₀, hj_ne] at hcoord
    have hw₀_not_fix_f : w₀ ∉ fixSubmodule (f : Module.End D M) := fun hmem =>
      hw₀_ne (hW.disjoint.le_bot ⟨hmem, hw₀_mem_W⟩)
    have hlt_gf : ℋ.lt g' f := by
      rw [Premonoid.subpremonoid_lt_iff, rfix_end_lt_iff]
      exact lt_of_le_of_ne hfix_le (fun heq => hw₀_not_fix_f (heq ▸ hw₀_fix_g))
    exact hq.2 g' hg_nu hlt_gf
  · intro hrk; refine ⟨?_, ?_⟩
    · rw [Premonoid.subpremonoid_isUnit_iff, rfix_end_isUnit_iff]
      intro hf1; rw [hf1, fixSubmodule_one, finrank_top] at hrk; omega
    · intro g hg_nu hgf
      rw [Premonoid.subpremonoid_isUnit_iff, rfix_end_isUnit_iff] at hg_nu
      rw [Premonoid.subpremonoid_lt_iff, rfix_end_lt_iff] at hgf
      have hlt1 : fixSubmodule (g : Module.End D M) < fixSubmodule (1 : Module.End D M) := by
        rw [fixSubmodule_one]; exact lt_top_iff_ne_top.mpr (mt fixSubmodule_eq_top_iff.mp hg_nu)
      have hrk1 := finrank_fixSubmodule_lt_of_lt hgf
      have hrk2 := finrank_fixSubmodule_lt_of_lt hlt1
      rw [fixSubmodule_one, finrank_top] at hrk2; omega

/-! ### 3. Remark 5.3: Orthogonal Transformations and Reflections -/

/-- The submonoid of `Module.End ℝ E` consisting of orthogonal transformations induced by linear
isometry equivalences `E ≃ₗᵢ[ℝ] E`. -/
def orthogonalSubmonoid (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Submonoid (Module.End ℝ E) where
  carrier := {f : Module.End ℝ E | ∃ g : E ≃ₗᵢ[ℝ] E, g.toLinearEquiv.toLinearMap = f}
  one_mem' := ⟨LinearIsometryEquiv.refl ℝ E, rfl⟩
  mul_mem' := by rintro _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩; exact ⟨g₁ * g₂, rfl⟩

/-- Membership characterization for `orthogonalSubmonoid E`. -/
@[simp]
theorem mem_orthogonalSubmonoid_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Module.End ℝ E} :
    f ∈ orthogonalSubmonoid E ↔ ∃ g : E ≃ₗᵢ[ℝ] E, g.toLinearEquiv.toLinearMap = f :=
  Iff.rfl

/-- Every orthogonal transformation is an invertible endomorphism. -/
theorem orthogonalSubmonoid_le_unitSubmonoidEnd (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    orthogonalSubmonoid E ≤ unitSubmonoidEnd ℝ E := by
  rintro _ ⟨g, rfl⟩
  refine ⟨⟨g.toLinearEquiv.toLinearMap, g.symm.toLinearEquiv.toLinearMap, ?_, ?_⟩, rfl⟩
  · ext x; simp
  · ext x; simp

/-- An endomorphism `f : Module.End ℝ E` is an orthogonal reflection if it equals the reflection
across the orthogonal complement `(ℝ ∙ u)ᗮ` of some nonzero vector `u : E`. -/
@[expose]
def IsOrthogonalReflection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Module.End ℝ E) : Prop :=
  ∃ u : E, u ≠ 0 ∧ f = ((ℝ ∙ u)ᗮ.reflection).toLinearEquiv.toLinearMap

/-- Definitional unfolding of `IsOrthogonalReflection`. -/
lemma isOrthogonalReflection_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Module.End ℝ E) :
    IsOrthogonalReflection f =
      ∃ u : E, u ≠ 0 ∧ f = ((ℝ ∙ u)ᗮ.reflection).toLinearEquiv.toLinearMap :=
  rfl

/-- Every orthogonal reflection belongs to `orthogonalSubmonoid E`. -/
theorem IsOrthogonalReflection.mem_orthogonalSubmonoid {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : Module.End ℝ E} (hf : IsOrthogonalReflection f) :
    f ∈ orthogonalSubmonoid E := by
  rcases hf with ⟨u, _, rfl⟩; exact ⟨(ℝ ∙ u)ᗮ.reflection, rfl⟩

/-- Every orthogonal reflection is an involution (`f * f = 1`). -/
theorem IsOrthogonalReflection.mul_self_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : Module.End ℝ E} (hf : IsOrthogonalReflection f) :
    f * f = 1 := by
  rcases hf with ⟨u, _, rfl⟩; ext x; simp [Submodule.reflection_reflection]

/-- No orthogonal reflection equals the identity endomorphism. -/
theorem IsOrthogonalReflection.ne_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : Module.End ℝ E} (hf : IsOrthogonalReflection f) :
    f ≠ 1 := by
  rcases hf with ⟨u, hu, rfl⟩
  intro h1
  have hu_eq := LinearMap.congr_fun h1 u
  simp only [LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe,
    Submodule.reflection_orthogonalComplement_singleton_eq_neg] at hu_eq
  have h2u : (2 : ℝ) • u = 0 := by
    calc (2 : ℝ) • u = u - (-u) := by module
      _ = 0 := sub_eq_zero.mpr hu_eq.symm
  rcases smul_eq_zero.mp h2u with h2 | hu0
  · norm_num at h2
  · exact hu hu0

/-- The fixed-point subspace of the reflection across `(ℝ ∙ u)ᗮ` is `(ℝ ∙ u)ᗮ`. -/
theorem fixSubmodule_reflection_orthogonal_singleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : E) :
    fixSubmodule ((ℝ ∙ u)ᗮ.reflection).toLinearEquiv.toLinearMap = (ℝ ∙ u)ᗮ := by
  ext x; simp [Submodule.reflection_eq_self_iff]

/-- Every orthogonal reflection has a fixed-point subspace of codimension `1`. -/
theorem IsOrthogonalReflection.finrank_fixSubmodule_add_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : Module.End ℝ E}
    (hf : IsOrthogonalReflection f) :
    Module.finrank ℝ (fixSubmodule f) + 1 = Module.finrank ℝ E := by
  rcases hf with ⟨u, hu, rfl⟩
  rw [fixSubmodule_reflection_orthogonal_singleton]
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
  rw [finrank_span_singleton hu] at hsum; omega

/-- **Remark 5.3 (first part)**: An orthogonal transformation `f : orthogonalSubmonoid E` has a
fixed-point subspace of codimension `1` if and only if `f` is an orthogonal reflection. -/
theorem orthogonalSubmonoid_finrank_fixSubmodule_add_one_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : orthogonalSubmonoid E) :
    Module.finrank ℝ (fixSubmodule (f : Module.End ℝ E)) + 1 = Module.finrank ℝ E ↔
      IsOrthogonalReflection (f : Module.End ℝ E) := by
  refine ⟨?_, IsOrthogonalReflection.finrank_fixSubmodule_add_one⟩
  intro hrk
  rcases f.2 with ⟨g, hg⟩
  set K : Submodule ℝ E := fixSubmodule (f : Module.End ℝ E)
  have hsum := Submodule.finrank_add_finrank_orthogonal K
  have hrk_perp : Module.finrank ℝ Kᗮ = 1 := by omega
  rw [finrank_eq_one_iff'] at hrk_perp
  rcases hrk_perp with ⟨u₀, hu₀_ne, hu₀_span⟩
  let u : E := (u₀ : E)
  have hu_ne : u ≠ 0 := Subtype.coe_ne_coe.mpr hu₀_ne
  have hu_mem : u ∈ Kᗮ := u₀.2
  have hspan_eq : ℝ ∙ u = Kᗮ := by
    refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem)) fun w hw => ?_
    rcases hu₀_span ⟨w, hw⟩ with ⟨c, hc⟩
    have hcw : c • u = w := congrArg Subtype.val hc
    rw [← hcw]; exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  have horth_eq : (ℝ ∙ u)ᗮ = K := by rw [hspan_eq, Submodule.orthogonal_orthogonal]
  have hgu_mem : g u ∈ Kᗮ := by
    intro x hx
    have hgx : g x = x := by
      have hfx : (f : Module.End ℝ E) x = x := hx
      rwa [← hg] at hfx
    rw [← hgx, g.inner_map_map, hu_mem x hx]
  rcases hu₀_span ⟨g u, hgu_mem⟩ with ⟨c, hc⟩
  have hgu_smul : g u = c • u := (congrArg Subtype.val hc).symm
  have hnorm : ‖u‖ = |c| * ‖u‖ := by
    calc ‖u‖ = ‖g u‖ := (g.norm_map u).symm
      _ = ‖c • u‖ := by rw [hgu_smul]
      _ = |c| * ‖u‖ := norm_smul c u
  have habs_c : |c| = 1 := by
    have hmul : (|c| - 1) * ‖u‖ = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (norm_ne_zero_iff.mpr hu_ne) |> sub_eq_zero.mp
  have hgu_neg : g u = -u := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs_c with rfl | rfl
    · rw [one_smul] at hgu_smul
      have hu_fix : u ∈ K := by
        change u ∈ fixSubmodule (f : Module.End ℝ E)
        rw [mem_fixSubmodule_iff, ← hg]; exact hgu_smul
      exact absurd (inner_self_eq_zero.mp (hu_mem u hu_fix)) hu_ne
    · rwa [neg_one_smul] at hgu_smul
  refine ⟨u, hu_ne, ?_⟩
  rw [← hg]; ext v
  rcases Submodule.exists_add_mem_mem_orthogonal (K := K) v with ⟨k, hk, w, hw, hvw⟩
  rw [hvw]
  have hk' : k ∈ (ℝ ∙ u)ᗮ := horth_eq.symm ▸ hk
  rcases Submodule.mem_span_singleton.mp (hspan_eq.symm ▸ hw) with ⟨a, rfl⟩
  simp only [LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe, map_add, map_smul,
    Submodule.reflection_mem_subspace_eq_self hk',
    Submodule.reflection_orthogonalComplement_singleton_eq_neg u, hgu_neg]
  have hfk : g k = k := by
    have hfk' : (f : Module.End ℝ E) k = k := hk
    rwa [← hg] at hfk'
  rw [hfk]

private lemma finrank_fixSubmodule_add_two_le_of_not_refl
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : orthogonalSubmonoid E) (hf1 : (f : Module.End ℝ E) ≠ 1)
    (hf_not_refl : ¬ IsOrthogonalReflection (f : Module.End ℝ E)) :
    Module.finrank ℝ (fixSubmodule (f : Module.End ℝ E)) + 2 ≤ Module.finrank ℝ E := by
  have hlt1 : fixSubmodule (f : Module.End ℝ E) < fixSubmodule (1 : Module.End ℝ E) := by
    rw [fixSubmodule_one]; exact lt_top_iff_ne_top.mpr (mt fixSubmodule_eq_top_iff.mp hf1)
  have hd_lt : Module.finrank ℝ (fixSubmodule (f : Module.End ℝ E)) < Module.finrank ℝ E := by
    have h := finrank_fixSubmodule_lt_of_lt hlt1; rwa [fixSubmodule_one, finrank_top] at h
  have hnot_rk : Module.finrank ℝ (fixSubmodule (f : Module.End ℝ E)) + 1 ≠ Module.finrank ℝ E :=
    mt (orthogonalSubmonoid_finrank_fixSubmodule_add_one_iff f).mp hf_not_refl
  omega

private lemma fixSubmodule_lt_reflection_orthogonal_singleton
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Submodule ℝ E} (hd2 : Module.finrank ℝ K + 2 ≤ Module.finrank ℝ E)
    {u : E} (hu_ne : u ≠ 0) (hu_mem : u ∈ Kᗮ) :
    K < fixSubmodule ((ℝ ∙ u)ᗮ.reflection).toLinearEquiv.toLinearMap := by
  rw [fixSubmodule_reflection_orthogonal_singleton]
  have hK_le : K ≤ (ℝ ∙ u)ᗮ := by
    intro x hx y hy
    rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
    rw [inner_smul_left, inner_eq_zero_symm.mp (hu_mem x hx), mul_zero]
  have hrk : Module.finrank ℝ (ℝ ∙ u)ᗮ + 1 = Module.finrank ℝ E := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton hu_ne] at hsum; omega
  refine lt_of_le_of_ne hK_le fun heq => ?_
  rw [heq] at hd2; omega

/-- **Remark 5.3 (second part)**: An element `f : orthogonalSubmonoid E` is an `rfix`-quark of
`orthogonalSubmonoid E` if and only if `f` is an orthogonal reflection. -/
theorem isQuark_orthogonalSubmonoid_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : orthogonalSubmonoid E) :
    ((Premonoid.rfix (Module.End ℝ E)).subpremonoid (orthogonalSubmonoid E)).IsQuark f ↔
      IsOrthogonalReflection (f : Module.End ℝ E) := by
  let ℋ := (Premonoid.rfix (Module.End ℝ E)).subpremonoid (orthogonalSubmonoid E)
  constructor
  · intro hq
    have hf1 : (f : Module.End ℝ E) ≠ 1 := by
      have h := hq.1; rwa [Premonoid.subpremonoid_isUnit_iff, rfix_end_isUnit_iff] at h
    by_contra hnot_refl
    have hd2 := finrank_fixSubmodule_add_two_le_of_not_refl f hf1 hnot_refl
    set K : Submodule ℝ E := fixSubmodule (f : Module.End ℝ E)
    have hsum := Submodule.finrank_add_finrank_orthogonal K
    have hpos_perp : 0 < Module.finrank ℝ Kᗮ := by omega
    have hnt_perp : Nontrivial Kᗮ := Module.finrank_pos_iff.mp hpos_perp
    rcases exists_ne (0 : Kᗮ) with ⟨u₀, hu₀⟩
    let u : E := (u₀ : E)
    have hu_ne : u ≠ 0 := Subtype.coe_ne_coe.mpr hu₀
    let r : E ≃ₗᵢ[ℝ] E := (ℝ ∙ u)ᗮ.reflection
    let g : orthogonalSubmonoid E := ⟨r.toLinearEquiv.toLinearMap, ⟨r, rfl⟩⟩
    have hg_refl : IsOrthogonalReflection (g : Module.End ℝ E) := ⟨u, hu_ne, rfl⟩
    have hg_nu : ¬ ℋ.IsUnit g := by
      rw [Premonoid.subpremonoid_isUnit_iff, rfix_end_isUnit_iff]; exact hg_refl.ne_one
    have hlt_gf : ℋ.lt g f := by
      rw [Premonoid.subpremonoid_lt_iff, rfix_end_lt_iff]
      exact fixSubmodule_lt_reflection_orthogonal_singleton hd2 hu_ne u₀.2
    exact hq.2 g hg_nu hlt_gf
  · intro hrefl
    have hq_unit :
        ((Premonoid.rfix (Module.End ℝ E)).subpremonoid (unitSubmonoidEnd ℝ E)).IsQuark
          ⟨(f : Module.End ℝ E), orthogonalSubmonoid_le_unitSubmonoidEnd E f.2⟩ :=
      (isQuark_unitSubmonoidEnd_iff _).mpr hrefl.finrank_fixSubmodule_add_one
    exact ⟨hq_unit.1, fun g hg_nu hgf =>
      hq_unit.2 ⟨(g : Module.End ℝ E), orthogonalSubmonoid_le_unitSubmonoidEnd E g.2⟩ hg_nu hgf⟩

/-! ### 4. Proposition 5.4: Irreducibles of `O(n)` are Reflections -/

private lemma exists_reflection_decomp_of_not_isOrthogonalReflection
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : orthogonalSubmonoid E)
    (hf_nu : ¬ ((Premonoid.rfix (Module.End ℝ E)).subpremonoid (orthogonalSubmonoid E)).IsUnit f)
    (hf_not_refl : ¬ IsOrthogonalReflection (f : Module.End ℝ E)) :
    ∃ g h : orthogonalSubmonoid E,
      IsOrthogonalReflection (g : Module.End ℝ E) ∧
      ¬ ((Premonoid.rfix (Module.End ℝ E)).subpremonoid (orthogonalSubmonoid E)).IsUnit h ∧
      ((Premonoid.rfix (Module.End ℝ E)).subpremonoid (orthogonalSubmonoid E)).lt g f ∧
      ((Premonoid.rfix (Module.End ℝ E)).subpremonoid (orthogonalSubmonoid E)).lt h f ∧
      g * h = f := by
  let ℋ := (Premonoid.rfix (Module.End ℝ E)).subpremonoid (orthogonalSubmonoid E)
  rw [Premonoid.subpremonoid_isUnit_iff, rfix_end_isUnit_iff] at hf_nu
  have hd2 := finrank_fixSubmodule_add_two_le_of_not_refl f hf_nu hf_not_refl
  set K : Submodule ℝ E := fixSubmodule (f : Module.End ℝ E)
  rcases f.2 with ⟨g_iso, hg_iso⟩
  have hex_w : ∃ w ∈ Kᗮ, (f : Module.End ℝ E) w ≠ w := by
    by_contra hall
    push Not at hall
    have hperp_bot : Kᗮ = ⊥ :=
      eq_bot_iff.mpr fun w hw => inner_self_eq_zero.mp (hw w (hall w hw))
    have hsum := Submodule.finrank_add_finrank_orthogonal K
    rw [hperp_bot, finrank_bot, add_zero] at hsum
    omega
  rcases hex_w with ⟨w, hw_mem, hw_ne_fix⟩
  have hgw_ne : g_iso w ≠ w := fun heq => hw_ne_fix (hg_iso ▸ heq)
  let u : E := g_iso w - w
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hgw_ne
  have hu_mem : u ∈ Kᗮ := by
    refine Kᗮ.sub_mem ?_ hw_mem
    intro x hx
    have hgx : g_iso x = x := by
      have hfx : (f : Module.End ℝ E) x = x := hx
      rwa [← hg_iso] at hfx
    rw [← hgx, g_iso.inner_map_map, hw_mem x hx]
  let r : E ≃ₗᵢ[ℝ] E := (ℝ ∙ u)ᗮ.reflection
  let g : orthogonalSubmonoid E := ⟨r.toLinearEquiv.toLinearMap, ⟨r, rfl⟩⟩
  let h : orthogonalSubmonoid E := g * f
  have hg_refl : IsOrthogonalReflection (g : Module.End ℝ E) := ⟨u, hu_ne, rfl⟩
  have hgh_eq_f : g * h = f := by
    ext x
    have hmul : ((g * h : orthogonalSubmonoid E) : Module.End ℝ E) =
        ((g : Module.End ℝ E) * (g : Module.End ℝ E)) * (f : Module.End ℝ E) := by
      simp [h, mul_assoc]
    rw [hmul, hg_refl.mul_self_eq_one, one_mul]
  have hK_lt_g : K < fixSubmodule (g : Module.End ℝ E) :=
    fixSubmodule_lt_reflection_orthogonal_singleton hd2 hu_ne hu_mem
  have hK_le_h : K ≤ fixSubmodule (h : Module.End ℝ E) := fun x hx =>
    fixSubmodule_inf_le_mul (g : Module.End ℝ E) (f : Module.End ℝ E) ⟨le_of_lt hK_lt_g hx, hx⟩
  have hw_fix_h : w ∈ fixSubmodule (h : Module.End ℝ E) := by
    rw [mem_fixSubmodule_iff]
    have hfw : (f : Module.End ℝ E) w = g_iso w := congrFun (congrArg DFunLike.coe hg_iso.symm) w
    have hmul : (h : Module.End ℝ E) w = r (g_iso w) := by
      change (g : Module.End ℝ E) ((f : Module.End ℝ E) w) = r (g_iso w); rw [hfw]; rfl
    rw [hmul]; exact Submodule.reflection_sub (g_iso.norm_map w)
  have hK_lt_h : K < fixSubmodule (h : Module.End ℝ E) := by
    refine lt_of_le_of_ne hK_le_h fun heq => hw_ne_fix ?_
    have hw_in : w ∈ K := by rw [heq]; exact hw_fix_h
    exact hw_in
  have hh_nu : ¬ ℋ.IsUnit h := by
    rw [Premonoid.subpremonoid_isUnit_iff, rfix_end_isUnit_iff]
    intro hh1
    have hfg : f = g := by
      have h1 : g * (g * f) = g * 1 := congrArg (g * ·) (Subtype.ext hh1)
      rwa [hgh_eq_f, mul_one] at h1
    have hK_eq : K = fixSubmodule (g : Module.End ℝ E) := by simp [K, hfg]
    rw [hK_eq] at hK_lt_g; exact lt_irrefl _ hK_lt_g
  refine ⟨g, h, hg_refl, hh_nu, ?_, ?_, hgh_eq_f⟩
  · rw [Premonoid.subpremonoid_lt_iff, rfix_end_lt_iff]; exact hK_lt_g
  · rw [Premonoid.subpremonoid_lt_iff, rfix_end_lt_iff]; exact hK_lt_h

/-- **Proposition 5.4**: Every `rfix`-irreducible element of `orthogonalSubmonoid E` is an
orthogonal reflection (and conversely, every orthogonal reflection is `rfix`-irreducible). -/
theorem isIrreducible_orthogonalSubmonoid_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : orthogonalSubmonoid E) :
    ((Premonoid.rfix (Module.End ℝ E)).subpremonoid (orthogonalSubmonoid E)).IsIrreducible f ↔
      IsOrthogonalReflection (f : Module.End ℝ E) := by
  let ℋ := (Premonoid.rfix (Module.End ℝ E)).subpremonoid (orthogonalSubmonoid E)
  constructor
  · intro hirr
    by_contra hnot_refl
    rcases exists_reflection_decomp_of_not_isOrthogonalReflection f hirr.not_isUnit hnot_refl with
      ⟨g, h, hg_refl, hh_nu, hgf, hhf, hgh_eq_f⟩
    have hg_nu : ¬ ℋ.IsUnit g := by
      rw [Premonoid.subpremonoid_isUnit_iff, rfix_end_isUnit_iff]; exact hg_refl.ne_one
    exact (Premonoid.isIrreducible_iff.mp hirr).2 g h hg_nu hgf hh_nu hhf hgh_eq_f
  · intro hrefl; exact ((isQuark_orthogonalSubmonoid_iff f).mpr hrefl).isIrreducible

/-! ### 5. Corollary 5.5: The Cartan–Dieudonné Theorem -/

private lemma toLinearMap_injective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Function.Injective (fun g : E ≃ₗᵢ[ℝ] E => g.toLinearEquiv.toLinearMap) := by
  intro g₁ g₂ heq; ext x; exact LinearMap.congr_fun heq x

/-- **Corollary 5.5 (`cor: CD`, Cartan–Dieudonné theorem)**: Every orthogonal transformation
`f : E ≃ₗᵢ[ℝ] E` of a finite-dimensional real inner product space `E` is a composition (`List.prod`)
of at most `Module.finrank ℝ E` orthogonal reflections. -/
theorem cartan_dieudonne_of_innerProductSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E ≃ₗᵢ[ℝ] E) :
    ∃ l : List (E ≃ₗᵢ[ℝ] E),
      (∀ r ∈ l, IsOrthogonalReflection r.toLinearEquiv.toLinearMap) ∧
      l.prod = f ∧
      l.length ≤ Module.finrank ℝ E := by
  by_cases hf1 : f = 1
  · subst hf1; exact ⟨[], fun _ h => by simp at h, rfl, Nat.zero_le _⟩
  · let ℋ := (Premonoid.rfix (Module.End ℝ E)).subpremonoid (orthogonalSubmonoid E)
    have hSA : ℋ.IsStronglyArtinian :=
      rfix_end_isStronglyArtinian.subpremonoid (orthogonalSubmonoid E)
    let f₀ : orthogonalSubmonoid E := ⟨f.toLinearEquiv.toLinearMap, ⟨f, rfl⟩⟩
    have hf₀_ne1 : (f₀ : Module.End ℝ E) ≠ 1 := fun h => hf1 (toLinearMap_injective h)
    have hf₀_nu : ¬ ℋ.IsUnit f₀ := by
      rw [Premonoid.subpremonoid_isUnit_iff, rfix_end_isUnit_iff]; exact hf₀_ne1
    have hstep : ∀ x : orthogonalSubmonoid E, ¬ ℋ.IsUnit x → ¬ ℋ.IsQuark x →
        ∃ l : List (orthogonalSubmonoid E), 2 ≤ l.length ∧ l.length ≤ 2 ∧
          (∀ y ∈ l, ¬ ℋ.IsUnit y ∧ ℋ.lt y x) ∧ l.prod = x ∧
          (l.map fun y => (ℋ.height y).toNat).sum ≤ (ℋ.height x).toNat + l.length - 2 := by
      intro x hx_nu hx_nq
      have hx_not_refl : ¬ IsOrthogonalReflection (x : Module.End ℝ E) :=
        mt (isQuark_orthogonalSubmonoid_iff x).mpr hx_nq
      rcases exists_reflection_decomp_of_not_isOrthogonalReflection x hx_nu hx_not_refl with
        ⟨g, h, hg_refl, hh_nu, hgx, hhx, hgh_eq⟩
      have hg_q : ℋ.IsQuark g := (isQuark_orthogonalSubmonoid_iff g).mpr hg_refl
      have hht_g : (ℋ.height g).toNat = 1 := by
        rw [Premonoid.height_eq_one_iff.mpr hg_q, ENat.toNat_one]
      have hht_h_lt : (ℋ.height h).toNat < (ℋ.height x).toNat := by
        have hlt := Premonoid.height_lt_height_of_lt (hSA x) hx_nu hhx
        lift ℋ.height h to ℕ using ne_of_lt (hSA h) with a
        lift ℋ.height x to ℕ using ne_of_lt (hSA x) with b
        exact_mod_cast hlt
      refine ⟨[g, h], by simp, by simp, ?_, by simp [hgh_eq], ?_⟩
      · intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact ⟨hg_q.not_isUnit, hgx⟩
        · exact ⟨hh_nu, hhx⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
          List.length_nil]
        omega
    rcases hSA.exists_prod_quarks_length_le (le_refl 2) hstep hf₀_nu with
      ⟨l₀, _, hl₀_q, hl₀_prod, hl₀_len⟩
    classical
    let liftIso : orthogonalSubmonoid E → (E ≃ₗᵢ[ℝ] E) := fun y => Classical.choose y.2
    have hlift_spec : ∀ y : orthogonalSubmonoid E,
        (liftIso y).toLinearEquiv.toLinearMap = (y : Module.End ℝ E) :=
      fun y => Classical.choose_spec y.2
    refine ⟨l₀.map liftIso, ?_, ?_, ?_⟩
    · intro r hr; rcases List.mem_map.mp hr with ⟨y, hyl, rfl⟩
      rw [hlift_spec y]; exact (isQuark_orthogonalSubmonoid_iff y).mp (hl₀_q y hyl)
    · have hprod_map : ∀ m : List (orthogonalSubmonoid E),
          ((m.map liftIso).prod).toLinearEquiv.toLinearMap =
            ((m.prod : orthogonalSubmonoid E) : Module.End ℝ E) := by
        intro m; induction m with
        | nil => rfl
        | cons y ys ih =>
          simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul]; ext v
          have h1 :
              ((liftIso y * (ys.map liftIso).prod : E ≃ₗᵢ[ℝ] E).toLinearEquiv.toLinearMap) v =
                (liftIso y).toLinearEquiv.toLinearMap
                  (((ys.map liftIso).prod).toLinearEquiv.toLinearMap v) := rfl
          rw [h1, ih, LinearMap.congr_fun (hlift_spec y)]; rfl
      exact toLinearMap_injective ((hprod_map l₀).trans (congrArg Subtype.val hl₀_prod))
    · rw [List.length_map]
      have hht1 : (ℋ.height f₀).toNat ≤
          ((Premonoid.rfix (Module.End ℝ E)).height (f₀ : Module.End ℝ E)).toNat := by
        have hle := Premonoid.height_subpremonoid_le (Premonoid.rfix (Module.End ℝ E))
          (orthogonalSubmonoid E) f₀
        have ha := ENat.natCast_toNat (ne_of_lt (hSA f₀))
        have hb := ENat.natCast_toNat (ne_of_lt (rfix_end_isStronglyArtinian (f₀ : Module.End ℝ E)))
        rw [← ha, ← hb] at hle; exact Nat.cast_le.mp hle
      have hht2 := rfix_end_height_toNat_le (f₀ : Module.End ℝ E)
      omega

/-- **Corollary 5.5 (`cor: CD`, Cartan–Dieudonné theorem on `ℝⁿ`)**: Every element of the
orthogonal group `EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)` is a composition of at
most `n` reflections. -/
theorem cartan_dieudonne_euclideanSpace {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ l : List (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
      (∀ r ∈ l, IsOrthogonalReflection r.toLinearEquiv.toLinearMap) ∧
      l.prod = f ∧
      l.length ≤ n := by
  rcases cartan_dieudonne_of_innerProductSpace f with ⟨l, hl_refl, hl_prod, hl_len⟩
  rw [finrank_euclideanSpace_fin] at hl_len; exact ⟨l, hl_refl, hl_prod, hl_len⟩

end Papers.arxiv_2312_08145

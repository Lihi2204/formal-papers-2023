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

public import Papers.arxiv_2306_12846.FiniteClassification
public import Papers.arxiv_2306_12846.DihedralInfiniteStructure
public import PaperLib.GroupTheory.Coxeter.DihedralArtin
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.Order.SupIndep
public import TauCeti.GroupTheory.Coxeter.Parabolic
public import TauCeti.GroupTheory.Coxeter.Restriction
public import TauCeti.RepresentationTheory.Invariants

import PaperLib.RepresentationTheory.Symmetric.ModularAugmentation
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Component Decomposition and Connected Reducibility of Generalized Geometric Representations

Formalization of the first half of Subsection 4.1 of Hongsheng Hu, *"Reflection Representations
of Coxeter Groups and Homology of Coxeter Graphs"* (`arXiv:2306.12846`), assuming finite Coxeter
matrix entries `M r t ≠ 0`:

* **Invariants subrepresentation and equivalence transport** (`invariantsSubrepresentation`,
  `subrepOrderIsoOfEquiv`, `isIrreducible_iff_of_equiv`,
  `map_invariantsSubrepresentation_of_equiv`, `quotientEquivOfEquiv`).
* **Lemma 4.2** (`assocCoxeterMatrixGroupMulEquiv`, `compSubrepresentation`, `compDirectSumEquiv`,
  `ggrRep_parabolic_apply_eq_self_of_ne`, `compSubrepParabolicHomEquiv`,
  `compSubrep_comp_parabolicInclusionHom_equiv_quot`): decomposition of
  `c.assocCoxeterMatrix.Group` and `ggrRep cs c` along connected components of `c.assocGraph`.
* **Proposition 4.3** (`subrep_le_invariants_of_lt_top`,
  `isCoatom_invariants_ggrRep_of_connected`,
  `isIrreducible_quotient_invariants_ggrRep_of_connected`,
  `invariants_maximal_of_not_isIrreducible`,
  `isIndecomposableRep_ggrRep_of_connected`) and its componentwise remark
  (`compSubrep_subrep_le_invariants`, `isIrreducible_quotient_invariants_compSubrep`,
  `isIndecomposableRep_compSubrep`).

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_12846

/-! ### Invariants Subrepresentation and Equivalence Transport -/

section InvariantsAndTransport

/-- The subrepresentation `V₀ = {v ∈ V | ∀ g, ρ g v = v}` of `G`-invariants of `ρ`. -/
noncomputable def invariantsSubrepresentation {k G V : Type*} [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) : Subrepresentation ρ where
  toSubmodule := ρ.invariants
  apply_mem_toSubmodule g v hv := (Representation.mem_invariants ρ (ρ g v)).mpr fun h ↦ by
    have hv' := (Representation.mem_invariants ρ v).mp hv
    rw [← mul_apply_eq_comp, ← map_mul, hv' (h * g), hv' g]

@[simp] theorem invariantsSubrepresentation_toSubmodule {k G V : Type*} [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) :
    (invariantsSubrepresentation ρ).toSubmodule = ρ.invariants := by rfl

@[simp] theorem mem_invariantsSubrepresentation {k G V : Type*} [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) (v : V) :
    v ∈ invariantsSubrepresentation ρ ↔ ∀ g : G, ρ g v = v := by
  exact Representation.mem_invariants ρ v

theorem mem_invariantsSubrepresentation_iff {k G V : Type*} [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) (v : V) :
    v ∈ invariantsSubrepresentation ρ ↔ v ∈ ρ.invariants := by rfl

/-- Order isomorphism between subrepresentation lattices induced by a representation
equivalence. -/
def subrepOrderIsoOfEquiv {k G V₁ V₂ : Type*} [Semiring k] [Monoid G]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂} (e : ρ₁.Equiv ρ₂) :
    Subrepresentation ρ₁ ≃o Subrepresentation ρ₂ where
  toFun S := ⟨S.toSubmodule.map e.toLinearMap, fun g _ hx ↦ by
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
    exact Submodule.mem_map.mpr ⟨_, S.apply_mem_toSubmodule g hv,
      by simpa using LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) v⟩⟩
  invFun T := ⟨T.toSubmodule.map e.symm.toLinearMap, fun g _ hy ↦ by
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hy
    exact Submodule.mem_map.mpr ⟨_, T.apply_mem_toSubmodule g hw,
      by simpa using LinearMap.congr_fun (e.symm.toIntertwiningMap.isIntertwining' g) w⟩⟩
  left_inv S := Subrepresentation.toSubmodule_injective <| by
    ext v; simp only [Submodule.mem_map, Representation.Equiv.coe_toLinearMap]
    exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu,
      fun hv ↦ ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩⟩
  right_inv T := Subrepresentation.toSubmodule_injective <| by
    ext w; simp only [Submodule.mem_map, Representation.Equiv.coe_toLinearMap]
    exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu,
      fun hw ↦ ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩⟩
  map_rel_iff' {S₁ S₂} := by
    simp only [← Subrepresentation.toSubmodule_le_toSubmodule]
    refine ⟨fun h v hv ↦ ?_, fun h _ hv ↦ ?_⟩
    · obtain ⟨u, hu, heq⟩ := Submodule.mem_map.mp (h (Submodule.mem_map.mpr ⟨v, hv, rfl⟩))
      exact e.injective heq ▸ hu
    · obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
      exact Submodule.mem_map.mpr ⟨u, h hu, rfl⟩

@[simp] theorem subrepOrderIsoOfEquiv_toSubmodule {k G V₁ V₂ : Type*} [Semiring k] [Monoid G]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂} (e : ρ₁.Equiv ρ₂)
    (S : Subrepresentation ρ₁) :
    (subrepOrderIsoOfEquiv e S).toSubmodule = S.toSubmodule.map e.toLinearMap := by rfl

theorem isIrreducible_iff_of_equiv {k G V₁ V₂ : Type*} [Field k] [Monoid G]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂} (e : ρ₁.Equiv ρ₂) :
    ρ₁.IsIrreducible ↔ ρ₂.IsIrreducible := (subrepOrderIsoOfEquiv e).isSimpleOrder_iff

theorem map_invariantsSubrepresentation_of_equiv {k G V₁ V₂ : Type*} [CommRing k] [Group G]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂} (e : ρ₁.Equiv ρ₂) :
    subrepOrderIsoOfEquiv e (invariantsSubrepresentation ρ₁) =
      invariantsSubrepresentation ρ₂ := by
  apply Subrepresentation.toSubmodule_injective; ext w
  rw [subrepOrderIsoOfEquiv_toSubmodule, invariantsSubrepresentation_toSubmodule,
    invariantsSubrepresentation_toSubmodule, Submodule.mem_map]
  exact ⟨by rintro ⟨v, hv, rfl⟩; exact e.apply_mem_invariants_iff.mpr hv,
    fun hw ↦ ⟨e.symm w, e.symm.apply_mem_invariants_iff.mpr hw, e.apply_symm_apply w⟩⟩

/-- Equivalence of quotient representations induced by a representation equivalence. -/
noncomputable def quotientEquivOfEquiv {k G V₁ V₂ : Type*} [Ring k] [Monoid G]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (e : ρ₁.Equiv ρ₂) (S : Subrepresentation ρ₁) :
    S.quotient.Equiv (subrepOrderIsoOfEquiv e S).quotient := by
  let f : (V₁ ⧸ S.toSubmodule) ≃ₗ[k] (V₂ ⧸ (subrepOrderIsoOfEquiv e S).toSubmodule) :=
    (Submodule.Quotient.equiv S.toSubmodule (S.toSubmodule.map e.toLinearMap) e.toLinearEquiv
        rfl) ≪≫ₗ
      Submodule.quotEquivOfEq _ _ (subrepOrderIsoOfEquiv_toSubmodule e S).symm
  refine Representation.Equiv.mk f fun g ↦ LinearMap.ext fun q ↦ ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  change Submodule.Quotient.mk (e (ρ₁ g v)) = Submodule.Quotient.mk (ρ₂ g (e v))
  congr 1; simpa using LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) v

end InvariantsAndTransport

/-! ### Component Restriction and Lemma 4.2 -/

section ComponentDecomposition

/-- Restriction of `ang : FiniteGGRAngle M` to a subset `S : Set B`. -/
def FiniteGGRAngle.restrict {B : Type*} {M : CoxeterMatrix B}
    (ang : FiniteGGRAngle M) (S : Set B) : FiniteGGRAngle (M.restrict S) where
  k r t := ang.k r.1 t.1
  k_symm r t := ang.k_symm r.1 t.1
  k_diag r := ang.k_diag r.1
  one_le hrt := ang.one_le (fun h ↦ hrt (Subtype.ext h))
  two_mul_le hrt := ang.two_mul_le (fun h ↦ hrt (Subtype.ext h))

@[simp] theorem FiniteGGRAngle.restrict_k {B : Type*} {M : CoxeterMatrix B}
    (ang : FiniteGGRAngle M) (S : Set B) (r t : S) :
    (ang.restrict S).k r t = ang.k r.1 t.1 := by rfl

theorem FiniteGGRAngle.restrict_assocCoxeterMatrix {B : Type*} {M : CoxeterMatrix B}
    (ang : FiniteGGRAngle M) (S : Set B) :
    (ang.restrict S).assocCoxeterMatrix = ang.assocCoxeterMatrix.restrict S := by ext r t; rfl

theorem FiniteGGRAngle.restrict_assocGraph {B : Type*} {M : CoxeterMatrix B}
    (ang : FiniteGGRAngle M) (S : Set B) :
    (ang.restrict S).assocGraph = ang.assocGraph.induce S := by
  ext r t; simp [FiniteGGRAngle.assocGraph_adj_iff, CoxeterMatrix.restrict_apply, Subtype.ext_iff]

theorem FiniteGGRAngle.connected_restrict_assocGraph {B : Type*} {M : CoxeterMatrix B}
    (ang : FiniteGGRAngle M) (i : ang.assocGraph.ConnectedComponent) :
    (ang.restrict i.supp).assocGraph.Connected :=
  ang.restrict_assocGraph i.supp ▸ i.connected_toSimpleGraph

/-- Restriction of `c : FiniteGGRCoeff M` to a subset `S : Set B`. -/
def FiniteGGRCoeff.restrict {B : Type*} {M : CoxeterMatrix B}
    (c : FiniteGGRCoeff M) (S : Set B) : FiniteGGRCoeff (M.restrict S) where
  toFiniteGGRAngle := c.toFiniteGGRAngle.restrict S
  a r t := c.a r.1 t.1
  a_diag r := c.a_diag r.1

theorem FiniteGGRCoeff.restrict_k {B : Type*} {M : CoxeterMatrix B}
    (c : FiniteGGRCoeff M) (S : Set B) (r t : S) :
    (c.restrict S).k r t = c.k r.1 t.1 := by rfl

@[simp] theorem FiniteGGRCoeff.restrict_a {B : Type*} {M : CoxeterMatrix B}
    (c : FiniteGGRCoeff M) (S : Set B) (r t : S) :
    (c.restrict S).a r t = c.a r.1 t.1 := by rfl

@[simp] theorem FiniteGGRCoeff.restrict_toFiniteGGRAngle {B : Type*} {M : CoxeterMatrix B}
    (c : FiniteGGRCoeff M) (S : Set B) :
    (c.restrict S).toFiniteGGRAngle = c.toFiniteGGRAngle.restrict S :=
  FiniteGGRAngle.ext_iff'.mpr fun r t ↦ c.restrict_k S r t

theorem FiniteGGRCoeff.restrict_assocGraph {B : Type*} {M : CoxeterMatrix B}
    (c : FiniteGGRCoeff M) (S : Set B) :
    (c.restrict S).assocGraph = c.assocGraph.induce S :=
  c.toFiniteGGRAngle.restrict_assocGraph S

theorem FiniteGGRCoeff.connected_restrict_assocGraph {B : Type*} {M : CoxeterMatrix B}
    (c : FiniteGGRCoeff M) (i : c.assocGraph.ConnectedComponent) :
    (c.restrict i.supp).assocGraph.Connected :=
  c.toFiniteGGRAngle.connected_restrict_assocGraph i

private lemma mem_connectedComponentMk_supp {V : Type*} (G : SimpleGraph V) (v : V) :
    v ∈ (G.connectedComponentMk v).supp := rfl

private lemma assocCoxeterMatrix_eq_two_of_ne_component {B : Type*} {M : CoxeterMatrix B}
    (ang : FiniteGGRAngle M) {r t : B}
    (hne : ang.assocGraph.connectedComponentMk r ≠ ang.assocGraph.connectedComponentMk t) :
    ang.assocCoxeterMatrix r t = 2 := by
  have hrt : r ≠ t := fun h ↦ hne (congrArg _ h)
  have hnotAdj : ¬ ang.assocGraph.Adj r t := fun hadj ↦
    hne (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable)
  rw [FiniteGGRAngle.assocGraph_def, CoxeterMatrix.graph_adj] at hnotAdj; push Not at hnotAdj
  exact hnotAdj hrt

private lemma commute_assoc_parabolic_of_ne {B : Type*} {M : CoxeterMatrix B}
    (ang : FiniteGGRAngle M) {i j : ang.assocGraph.ConnectedComponent} (hij : i ≠ j)
    {x y : ang.assocCoxeterMatrix.Group}
    (hx : x ∈ ang.assocCoxeterMatrix.toCoxeterSystem.parabolic i.supp)
    (hy : y ∈ ang.assocCoxeterMatrix.toCoxeterSystem.parabolic j.supp) :
    Commute x y := by
  let cst := ang.assocCoxeterMatrix.toCoxeterSystem
  obtain ⟨ω₁, hω₁, rfl⟩ := cst.exists_wordProd_eq_of_mem_parabolic hx
  obtain ⟨ω₂, hω₂, rfl⟩ := cst.exists_wordProd_eq_of_mem_parabolic hy
  have hcomm_rt : ∀ r ∈ i.supp, ∀ t ∈ j.supp, Commute (cst.simple r) (cst.simple t) :=
    fun r hr t ht ↦ cst.commute_simple_of_not_adj fun hadj ↦ hij <| by
      rw [← (i.mem_supp_iff r).mp hr, ← (j.mem_supp_iff t).mp ht]
      exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
  have hcomm_r : ∀ r ∈ i.supp, ∀ ω : List B, (∀ t ∈ ω, t ∈ j.supp) →
      Commute (cst.simple r) (cst.wordProd ω) := fun r hr ω ↦ by
    induction ω with
    | nil => intro _; simp [Commute.one_right]
    | cons t ω ih =>
      intro hω; rw [cst.wordProd_cons]
      exact (hcomm_rt r hr t (hω t (List.mem_cons_self ..))).mul_right
        (ih fun u hu ↦ hω u (List.mem_cons_of_mem _ hu))
  clear hx hy
  induction ω₁ with
  | nil => simp [Commute.one_left]
  | cons r ω ih =>
    rw [cst.wordProd_cons]
    exact (hcomm_r r (hω₁ r (List.mem_cons_self ..)) ω₂ hω₂).mul_left
      (ih fun u hu ↦ hω₁ u (List.mem_cons_of_mem _ hu))

/-- Group isomorphism identifying `Wt_i` with `(ang.restrict i.supp).assocCoxeterMatrix.Group`. -/
noncomputable def parabolicAssocGroupMulEquiv {B : Type*} {M : CoxeterMatrix B}
    (ang : FiniteGGRAngle M) (i : ang.assocGraph.ConnectedComponent) :
    (ang.restrict i.supp).assocCoxeterMatrix.Group ≃*
      ang.assocCoxeterMatrix.toCoxeterSystem.parabolic i.supp := by
  let cst := ang.assocCoxeterMatrix.toCoxeterSystem
  let csti := (ang.restrict i.supp).assocCoxeterMatrix.toCoxeterSystem
  have hf : ∀ r t : i.supp,
      (ang.restrict i.supp).assocCoxeterMatrix r t = ang.assocCoxeterMatrix r.1 t.1 :=
    fun _ _ ↦ rfl
  let f := csti.parabolicHom cst hf
  have hrange : f.range = cst.parabolic i.supp := by
    rw [csti.range_parabolicHom hf]; congr 1; ext s; simp
  refine MulEquiv.ofBijective (f.codRestrict (cst.parabolic i.supp) fun w ↦ hrange ▸ ⟨w, rfl⟩)
    ⟨fun a b hab ↦ csti.parabolicHom_injective hf (congrArg Subtype.val hab), ?_⟩
  rintro ⟨y, hy⟩; obtain ⟨w, rfl⟩ := hrange ▸ hy; exact ⟨w, rfl⟩

/-- **Lemma 4.2(1)**: Decomposition `c.assocCoxeterMatrix.Group ≃* ∀ i, \widetilde{W}_i`
across connected components of `c.assocGraph`. -/
noncomputable def assocCoxeterMatrixGroupMulEquiv {B : Type*} [Finite B] {M : CoxeterMatrix B}
    (c : FiniteGGRCoeff M) :
    c.assocCoxeterMatrix.Group ≃*
      ∀ i : c.assocGraph.ConnectedComponent,
        c.assocCoxeterMatrix.toCoxeterSystem.parabolic i.supp := by
  classical
  have : Fintype c.assocGraph.ConnectedComponent := Fintype.ofFinite _
  let cst := c.assocCoxeterMatrix.toCoxeterSystem
  let C : B → c.assocGraph.ConnectedComponent := c.assocGraph.connectedComponentMk
  let H : c.assocGraph.ConnectedComponent → Subgroup c.assocCoxeterMatrix.Group :=
    fun i ↦ cst.parabolic i.supp
  let gen : B → ∀ i, H i := fun r ↦
    Pi.mulSingle (C r)
      ⟨cst.simple r, cst.simple_mem_parabolic (mem_connectedComponentMk_supp _ r)⟩
  have hgen_val : ∀ (s : B) (i : c.assocGraph.ConnectedComponent),
      (gen s i : c.assocCoxeterMatrix.Group) = if i = C s then cst.simple s else 1 := by
    intro s i; dsimp [gen]
    by_cases hi : i = C s
    · subst hi; simp
    · simp [hi]
  let toFun := cst.lift ⟨gen, fun r t ↦ funext fun i ↦ Subtype.ext <| by
    rw [Pi.pow_apply, Subgroup.coe_pow, Pi.mul_apply, Subgroup.coe_mul, hgen_val, hgen_val,
      Pi.one_apply, Subgroup.coe_one]
    by_cases hir : i = C r
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hir h)]
      by_cases hit : i = C t
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hit h)]
        exact cst.simple_mul_simple_pow r t
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hit), mul_one,
          assocCoxeterMatrix_eq_two_of_ne_component c.toFiniteGGRAngle
            (fun h ↦ hit (hir.trans h)),
          pow_two]
        exact cst.simple_mul_simple_self r
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hir)]
      by_cases hit : i = C t
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hit h), one_mul,
          assocCoxeterMatrix_eq_two_of_ne_component c.toFiniteGGRAngle
            (fun h ↦ hir (hit.trans h.symm)),
          pow_two]
        exact cst.simple_mul_simple_self t
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hit), mul_one, one_pow]⟩
  have htoFun_simple : ∀ r : B, toFun (cst.simple r) = gen r := cst.lift_apply_simple _
  have hcomm_H : Pairwise fun i j ↦ ∀ x y, x ∈ H i → y ∈ H j → Commute x y :=
    fun _ _ hij _ _ hx hy ↦ commute_assoc_parabolic_of_ne c.toFiniteGGRAngle hij hx hy
  let invFun : (∀ i, H i) →* c.assocCoxeterMatrix.Group := Subgroup.noncommPiCoprod hcomm_H
  have heval : ∀ (j i : c.assocGraph.ConnectedComponent) (w : c.assocCoxeterMatrix.Group)
      (hw : w ∈ H j), (toFun w i : c.assocCoxeterMatrix.Group) = if j = i then w else 1 := by
    intro j i w hw; obtain ⟨ω, hω, rfl⟩ := cst.exists_wordProd_eq_of_mem_parabolic hw
    induction ω with
    | nil => split_ifs <;> simp
    | cons r ω ih =>
      have hω' : ∀ u ∈ ω, u ∈ j.supp := fun u hu ↦ hω u (List.mem_cons_of_mem _ hu)
      have hcr : C r = j := (j.mem_supp_iff r).mp (hω r (List.mem_cons_self ..))
      rw [cst.wordProd_cons, map_mul, Pi.mul_apply, Subgroup.coe_mul,
        ih hω' (cst.wordProd_mem_parabolic hω'), htoFun_simple, hgen_val, hcr]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, Ne.symm hji]
  refine MulEquiv.ofBijective toFun ⟨?_, ?_⟩
  · refine (MonoidHom.ker_eq_bot_iff _).mp (eq_bot_iff.mpr fun w hw ↦ ?_)
    have hli : ∀ y, invFun (toFun y) = y := fun y ↦ cst.simple_induction
      (p := fun z ↦ invFun (toFun z) = z) y
      (fun r ↦ by rw [htoFun_simple]; exact Subgroup.noncommPiCoprod_mulSingle (C r) _)
      (by simp) (fun a b ha hb ↦ by rw [map_mul, map_mul, ha, hb])
    rw [MonoidHom.mem_ker] at hw
    rw [← hli w, hw, map_one]; rfl
  · intro f
    have htf : ∀ j, toFun (f j).1 = Pi.mulSingle j (f j) :=
      fun j ↦ funext fun i ↦ Subtype.ext <| by
        rw [heval j i (f j).1 (f j).2]
        by_cases hji : j = i
        · subst hji; simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hji),
            Pi.mulSingle_eq_of_ne (Ne.symm hji)]; rfl
    refine ⟨invFun f, ?_⟩
    dsimp [invFun]
    rw [Subgroup.noncommPiCoprod_apply]
    refine (Finset.univ.map_noncommProd (fun j ↦ (f j).1)
      (fun a _ b _ hab ↦ hcomm_H hab _ _ (f a).2 (f b).2) toFun).trans ?_
    exact (Finset.noncommProd_congr rfl (fun j _ ↦ htf j) _).trans
      (Finset.noncommProd_mulSingle f)

private lemma ggrRep_simple_apply_of_notMem_supp {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (i : c.assocGraph.ConnectedComponent)
    {r : B} (hr : r ∉ i.supp) {v : B →₀ ℂ} (hv : v ∈ Finsupp.supported ℂ ℂ i.supp) :
    ggrRep cs c (cs.simple r) v = v := by
  rw [Finsupp.supported_eq_span_single] at hv
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb])
    (fun a _ _ ha ↦ by rw [map_smul, ha]) hv
  rintro _ ⟨t, ht, rfl⟩
  have hrt : r ≠ t := fun h ↦ hr (h ▸ ht)
  have hnotAdj : ¬ c.assocGraph.Adj r t := fun hadj ↦ hr <| by
    rw [← (i.mem_supp_iff t).mp ht]; exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
  have h2le := c.two_mul_le hrt
  have hnotlt : ¬ 2 * c.k r t < M r t := fun hlt ↦ hnotAdj (c.assocGraph_adj_iff.mpr ⟨hrt, hlt⟩)
  have hm0 : (M r t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (c.matrix_ne_zero r t)
  have h2r : 2 * (c.k r t : ℝ) = M r t := by exact_mod_cast (by omega : 2 * c.k r t = M r t)
  have hang : (c.k r t : ℝ) * Real.pi / M r t = Real.pi / 2 := by field_simp; linarith
  rw [ggrRep_simple_single_of_ne cs c hrt, hang, Real.cos_pi_div_two, Complex.ofReal_zero]; simp

/-- **Lemma 4.2(2)**: Component subrepresentation `V_i = ⨁_{s ∈ S_i} ℂ α_s`. -/
@[expose] def compSubrepresentation {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (i : c.assocGraph.ConnectedComponent) :
    Subrepresentation (ggrRep cs c) where
  toSubmodule := Finsupp.supported ℂ ℂ i.supp
  apply_mem_toSubmodule w v hv := by
    refine cs.simple_induction
      (p := fun y ↦ ∀ z ∈ Finsupp.supported ℂ ℂ i.supp,
        ggrRep cs c y z ∈ Finsupp.supported ℂ ℂ i.supp) w
      (fun r z hz ↦ ?_) (fun z hz ↦ by simpa using hz)
      (fun w₁ w₂ h₁ h₂ z hz ↦ by rw [map_mul, mul_apply_eq_comp]; exact h₁ _ (h₂ z hz)) v hv
    by_cases hr : r ∈ i.supp
    · rw [Finsupp.supported_eq_span_single] at hz ⊢
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun a _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ a ha) hz
      rintro _ ⟨t, ht, rfl⟩
      by_cases hrt : r = t
      · subst hrt; rw [ggrRep_simple_single_self]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨r, hr, rfl⟩)
      · rw [ggrRep_simple_single_of_ne cs c hrt]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨t, ht, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hr, rfl⟩))
    · rw [ggrRep_simple_apply_of_notMem_supp cs c i hr hz]; exact hz

@[simp] theorem compSubrepresentation_toSubmodule {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (i : c.assocGraph.ConnectedComponent) :
    (compSubrepresentation cs c i).toSubmodule = Finsupp.supported ℂ ℂ i.supp := by rfl

@[simp] theorem mem_compSubrepresentation {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (i : c.assocGraph.ConnectedComponent)
    (v : B →₀ ℂ) : v ∈ compSubrepresentation cs c i ↔ ↑v.support ⊆ i.supp := by rfl

theorem compSubrepresentation_toSubmodule_eq_span {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (i : c.assocGraph.ConnectedComponent) :
    (compSubrepresentation cs c i).toSubmodule =
      Submodule.span ℂ ((fun s : B ↦ Finsupp.single s (1 : ℂ)) '' i.supp) := by
  rw [compSubrepresentation_toSubmodule]
  exact Finsupp.supported_eq_span_single ℂ i.supp

theorem iSup_compSubrepresentation_toSubmodule {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) :
    (⨆ i : c.assocGraph.ConnectedComponent, (compSubrepresentation cs c i).toSubmodule) = ⊤ := by
  simp only [compSubrepresentation_toSubmodule, ← Finsupp.supported_iUnion]
  have huniv : (⋃ i : c.assocGraph.ConnectedComponent, i.supp) = Set.univ := by
    ext s; simp only [Set.mem_iUnion, SimpleGraph.ConnectedComponent.mem_supp_iff,
      Set.mem_univ, iff_true]; exact ⟨c.assocGraph.connectedComponentMk s, rfl⟩
  rw [huniv, Finsupp.supported_univ]

theorem iSupIndep_compSubrepresentation_toSubmodule {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) :
    iSupIndep fun i : c.assocGraph.ConnectedComponent ↦
      (compSubrepresentation cs c i).toSubmodule := by
  rw [iSupIndep_def]; intro i; simp only [compSubrepresentation_toSubmodule]
  refine Disjoint.mono_right (iSup₂_le fun j hj ↦ Finsupp.supported_mono
    (Set.subset_iUnion₂ (s := fun j _ ↦ j.supp) j hj)) ?_
  exact Finsupp.disjoint_supported_supported (Set.disjoint_iUnion₂_right.mpr fun j hj ↦
    Set.disjoint_left.mpr fun s hsi hsj ↦ hj (hsj.symm.trans hsi))

theorem isInternal_compSubrepresentation_toSubmodule {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    [DecidableEq c.assocGraph.ConnectedComponent] :
    DirectSum.IsInternal fun i : c.assocGraph.ConnectedComponent ↦
      (compSubrepresentation cs c i).toSubmodule :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_compSubrepresentation_toSubmodule cs c)
    (iSup_compSubrepresentation_toSubmodule cs c)

private lemma bijective_coeLinearMap_compSubrepresentation {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    [DecidableEq c.assocGraph.ConnectedComponent] :
    Function.Bijective
      (DirectSum.coeLinearMap fun i ↦ (compSubrepresentation cs c i).toSubmodule) :=
  isInternal_compSubrepresentation_toSubmodule cs c

/-- **Lemma 4.2(2) (external direct sum equivalence)**: `ggrRep cs c` decomposes as the
direct sum of `compSubrepresentation cs c i`. -/
noncomputable def compDirectSumEquiv {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    [DecidableEq c.assocGraph.ConnectedComponent] :
    (ggrRep cs c).Equiv
      (Representation.directSum fun i : c.assocGraph.ConnectedComponent ↦
        (compSubrepresentation cs c i).toRepresentation) :=
  (Representation.Equiv.mk
    (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap fun i ↦ (compSubrepresentation cs c i).toSubmodule)
      (bijective_coeLinearMap_compSubrepresentation cs c))
    fun w ↦ DirectSum.linearMap_ext ℂ fun i ↦ LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.directSum_apply,
        DirectSum.lmap_lof, Subrepresentation.toRepresentation_apply]
      rw [LinearEquiv.ofBijective_apply, LinearEquiv.ofBijective_apply,
        DirectSum.lof_eq_of, DirectSum.lof_eq_of,
        DirectSum.coeLinearMap_of, DirectSum.coeLinearMap_of]
      rfl).symm

@[simp] theorem compDirectSumEquiv_symm_apply {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    [DecidableEq c.assocGraph.ConnectedComponent]
    (x : DirectSum c.assocGraph.ConnectedComponent
      fun i ↦ (compSubrepresentation cs c i).toSubmodule) :
    (compDirectSumEquiv cs c).symm x =
      DirectSum.coeLinearMap (fun i ↦ (compSubrepresentation cs c i).toSubmodule) x := by
  simp [compDirectSumEquiv]

/-- **Lemma 4.2(3)**: For `j ≠ i`, `cs.parabolic j.supp` acts trivially on `V_i`. -/
theorem ggrRep_parabolic_apply_eq_self_of_ne {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    {i j : c.assocGraph.ConnectedComponent} (hji : j ≠ i)
    {w : W} (hw : w ∈ cs.parabolic j.supp) {v : B →₀ ℂ} (hv : v ∈ compSubrepresentation cs c i) :
    ggrRep cs c w v = v := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hw
  induction ω with
  | nil => simp
  | cons r ω ih =>
    have hω' : ∀ u ∈ ω, u ∈ j.supp := fun u hu ↦ hω u (List.mem_cons_of_mem _ hu)
    rw [cs.wordProd_cons, map_mul, mul_apply_eq_comp, ih hω' (cs.wordProd_mem_parabolic hω')]
    have hr_not_i : r ∉ i.supp := fun hri ↦
      hji (((j.mem_supp_iff r).mp (hω r (List.mem_cons_self ..))).symm.trans
        ((i.mem_supp_iff r).mp hri))
    exact ggrRep_simple_apply_of_notMem_supp cs c i hr_not_i hv

/-- Parabolic inclusion `(M.restrict S).Group →* W` sending `s : S` to `cs.simple s.1`. -/
noncomputable def parabolicInclusionHom {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (S : Set B) : (M.restrict S).Group →* W :=
  (M.restrict S).toCoxeterSystem.parabolicHom cs (fun r t ↦ CoxeterMatrix.restrict_apply M S r t)

@[simp] theorem parabolicInclusionHom_simple {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (S : Set B) (s : S) :
    parabolicInclusionHom cs S ((M.restrict S).simple s) = cs.simple s.1 := by
  exact (M.restrict S).toCoxeterSystem.parabolicHom_simple (cs' := cs)
    (fun r t ↦ CoxeterMatrix.restrict_apply M S r t) s

/-- **Lemma 4.2(4) (parabolic restriction)**: `compSubrepresentation cs c i` restricted along
`parabolicInclusionHom cs i.supp` is equivalent to `ggrRep` on `M.restrict i.supp`. -/
noncomputable def compSubrepParabolicHomEquiv {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (i : c.assocGraph.ConnectedComponent) :
    Representation.Equiv
      ((compSubrepresentation cs c i).toRepresentation.comp (parabolicInclusionHom cs i.supp))
      (ggrRep (M.restrict i.supp).toCoxeterSystem (c.restrict i.supp)) := by
  let csi := (M.restrict i.supp).toCoxeterSystem
  let eL : (compSubrepresentation cs c i).toSubmodule ≃ₗ[ℂ] (i.supp →₀ ℂ) :=
    LinearEquiv.ofEq _ _ (compSubrepresentation_toSubmodule cs c i) ≪≫ₗ
      Finsupp.supportedEquivFinsupp i.supp
  refine Representation.Equiv.mk eL fun w ↦ ?_
  refine csi.simple_induction
    (p := fun y ↦ eL.toLinearMap ∘ₗ
        ((compSubrepresentation cs c i).toRepresentation.comp
          (parabolicInclusionHom cs i.supp)) y =
      ggrRep csi (c.restrict i.supp) y ∘ₗ eL.toLinearMap) w
    (fun r ↦ ?_) (by rw [map_one, map_one]; ext x; simp)
    (fun w₁ w₂ h₁ h₂ ↦ LinearMap.ext fun x ↦ by
      have h1x := LinearMap.congr_fun h₁
        (((compSubrepresentation cs c i).toRepresentation.comp
          (parabolicInclusionHom cs i.supp)) w₂ x)
      have h2x := LinearMap.congr_fun h₂ x
      simp only [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply] at h1x h2x ⊢
      rw [h1x, h2x])
  refine (LinearMap.cancel_right eL.symm.surjective).mp ?_
  refine Finsupp.basisSingleOne.ext fun t ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.coe_basisSingleOne,
    LinearEquiv.apply_symm_apply]
  apply eL.symm.injective
  rw [eL.symm_apply_apply]
  apply Subtype.ext
  have heL_symm : ∀ x : i.supp →₀ ℂ,
      (eL.symm x : B →₀ ℂ) = ((Finsupp.supportedEquivFinsupp i.supp).symm x : B →₀ ℂ) :=
    fun _ ↦ rfl
  simp only [MonoidHom.comp_apply, Subrepresentation.toRepresentation_apply,
    LinearMap.restrict_apply]
  change (ggrRep cs c (parabolicInclusionHom cs i.supp ((M.restrict i.supp).simple r)))
      (eL.symm (Finsupp.single t 1) : B →₀ ℂ) =
    (eL.symm (ggrRep csi (c.restrict i.supp) (csi.simple r) (Finsupp.single t 1)) : B →₀ ℂ)
  rw [parabolicInclusionHom_simple, heL_symm, heL_symm,
    Finsupp.supportedEquivFinsupp_symm_single]
  by_cases hrt : r = t
  · subst hrt
    rw [ggrRep_simple_single_self, ggrRep_simple_single_self, map_neg,
      Submodule.coe_neg, Finsupp.supportedEquivFinsupp_symm_single]
  · rw [ggrRep_simple_single_of_ne cs c (fun h ↦ hrt (Subtype.ext h)),
      ggrRep_simple_single_of_ne csi (c.restrict i.supp) hrt, map_add, map_smul,
      Submodule.coe_add, Submodule.coe_smul, Finsupp.supportedEquivFinsupp_symm_single,
      Finsupp.supportedEquivFinsupp_symm_single]; rfl

/-- **Lemma 4.2(4) (quotient factorization)**: The parabolic action on `V_i` factors through
`(c.restrict i.supp).assocCoxeterMatrix.Group`. -/
theorem compSubrep_comp_parabolicInclusionHom_equiv_quot {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    (i : c.assocGraph.ConnectedComponent) :
    Nonempty (Representation.Equiv
      ((compSubrepresentation cs c i).toRepresentation.comp (parabolicInclusionHom cs i.supp))
      ((ggrRep (c.restrict i.supp).assocCoxeterMatrix.toCoxeterSystem
          (c.restrict i.supp).quotCoeff).comp
        ((c.restrict i.supp).assocQuotHom (M.restrict i.supp).toCoxeterSystem))) :=
  ggrRep_eq_comp_assocQuotHom (M.restrict i.supp).toCoxeterSystem (c.restrict i.supp) ▸
    ⟨compSubrepParabolicHomEquiv cs c i⟩

end ComponentDecomposition

/-! ### Proposition 4.3 and Componentwise Remark -/

section ConnectedReducibility

private lemma single_mem_of_assocGraph_adj {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) {U : Subrepresentation (ggrRep cs c)}
    {r t : B} (hadj : c.assocGraph.Adj r t) (hr : Finsupp.single r (1 : ℂ) ∈ U.toSubmodule) :
    Finsupp.single t (1 : ℂ) ∈ U.toSubmodule := by
  have hrt : r ≠ t := (c.assocGraph_adj_iff.mp hadj).1
  let P := pairSubrepresentation cs (ggrRep cs c)
    (isReflectionAt_ggrRep_simple cs c r) (isReflectionAt_ggrRep_simple cs c t)
  have hPIrr : IsSimpleOrder (Subrepresentation P.toRepresentation) :=
    (subrepOrderIsoOfEquiv (rhoKEquivGgrPair cs c hrt)).isSimpleOrder_iff.mp
      (isIrreducible_rhoK (c.one_le hrt) (c.assocGraph_adj_iff.mp hadj).2)
  let Q : Subrepresentation P.toRepresentation :=
    { toSubmodule := U.toSubmodule.comap P.toSubmodule.subtype
      apply_mem_toSubmodule := fun g _ hx ↦
        U.apply_mem_toSubmodule (dihedralPairHom cs r t g) hx }
  have hrP : Finsupp.single r (1 : ℂ) ∈ P.toSubmodule := Submodule.subset_span (by simp)
  have htP : Finsupp.single t (1 : ℂ) ∈ P.toSubmodule := Submodule.subset_span (by simp)
  have hQne : Q ≠ ⊥ := fun hbot ↦ by
    have hmem : (⟨Finsupp.single r 1, hrP⟩ : P.toSubmodule) ∈ Q.toSubmodule := hr
    rw [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot, Subtype.ext_iff] at hmem
    simpa using congrArg (fun f : B →₀ ℂ ↦ f r) hmem
  have htQ : (⟨Finsupp.single t 1, htP⟩ : P.toSubmodule) ∈ Q.toSubmodule := by
    rw [(hPIrr.eq_bot_or_eq_top Q).resolve_left hQne, Subrepresentation.toSubmodule_top]
    exact Submodule.mem_top
  exact htQ

theorem not_fixed_ggrRep_simple_single {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (s : B) :
    ggrRep cs c (cs.simple s) (Finsupp.single s 1) ≠ Finsupp.single s 1 := by
  intro hfix; rw [ggrRep_simple_single_self] at hfix
  have h1 := congrArg (fun f : B →₀ ℂ ↦ f s) hfix; simp at h1; norm_num at h1

/-- **Proposition 4.3(1)**: When `c.assocGraph` is connected, any proper subrepresentation
`U < ⊤` of `ggrRep cs c` satisfies `U ≤ invariantsSubrepresentation (ggrRep cs c)`. -/
theorem subrep_le_invariants_of_lt_top {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (hconn : c.assocGraph.Connected)
    {U : Subrepresentation (ggrRep cs c)} (hU : U < ⊤) :
    U ≤ invariantsSubrepresentation (ggrRep cs c) := by
  by_contra hnot
  rw [← Subrepresentation.toSubmodule_le_toSubmodule, invariantsSubrepresentation_toSubmodule,
    IsConcreteLE.not_le_iff_exists] at hnot
  obtain ⟨v, hvU, hvInv⟩ := hnot
  rw [Representation.mem_invariants_iff_of_closure_eq_top _ cs.subgroupClosure_range_simple]
    at hvInv
  push Not at hvInv; obtain ⟨_, ⟨s, rfl⟩, hs_ne⟩ := hvInv
  have hsU : Finsupp.single s (1 : ℂ) ∈ U.toSubmodule :=
    (isReflectionAt_ggrRep_simple cs c s).alpha_mem_of_not_fixed
      (U.apply_mem_toSubmodule (cs.simple s)) hvU hs_ne
  clear hs_ne v hvU
  have hall : ∀ t : B, Finsupp.single t (1 : ℂ) ∈ U.toSubmodule := fun t ↦ by
    obtain ⟨p⟩ := hconn s t
    induction p with
    | nil => exact hsU
    | cons hadj _ ih => exact ih (single_mem_of_assocGraph_adj cs c hadj hsU)
  refine hU.ne (Subrepresentation.toSubmodule_injective ?_)
  rw [Subrepresentation.toSubmodule_top]
  refine le_antisymm le_top ?_
  rw [← Finsupp.supported_univ, Finsupp.supported_eq_span_single ℂ (Set.univ : Set B)]
  exact Submodule.span_le.mpr (by rintro _ ⟨t, -, rfl⟩; exact hall t)

/-- When `c.assocGraph` is connected, `invariantsSubrepresentation (ggrRep cs c)` is a coatom. -/
theorem isCoatom_invariants_ggrRep_of_connected {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (hconn : c.assocGraph.Connected) :
    IsCoatom (invariantsSubrepresentation (ggrRep cs c)) := by
  obtain ⟨s⟩ := hconn.nonempty
  refine ⟨fun htop ↦ not_fixed_ggrRep_simple_single cs c s
    ((mem_invariantsSubrepresentation (ggrRep cs c) _).mp
      (by change Finsupp.single s 1 ∈ (invariantsSubrepresentation (ggrRep cs c)).toSubmodule
          rw [htop, Subrepresentation.toSubmodule_top]; exact Submodule.mem_top) (cs.simple s)),
    fun U hlt ↦ by_contra fun hUtop ↦
      hlt.not_ge (subrep_le_invariants_of_lt_top cs c hconn (lt_top_iff_ne_top.mpr hUtop))⟩

/-- **Proposition 4.3(2) (quotient irreducibility)**: When `c.assocGraph` is connected,
`(invariantsSubrepresentation (ggrRep cs c)).quotient` is irreducible. -/
theorem isIrreducible_quotient_invariants_ggrRep_of_connected {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    (hconn : c.assocGraph.Connected) :
    (invariantsSubrepresentation (ggrRep cs c)).quotient.IsIrreducible :=
  (Subrepresentation.isIrreducible_quotient_iff_isCoatom _).mpr
    (isCoatom_invariants_ggrRep_of_connected cs c hconn)

/-- **Proposition 4.3(2)**: When `c.assocGraph` is connected and `ggrRep cs c` is reducible,
`V₀` is a nontrivial maximal proper subrepresentation and `V / V₀` is irreducible. -/
theorem invariants_maximal_of_not_isIrreducible {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (hconn : c.assocGraph.Connected)
    (hred : ¬ (ggrRep cs c).IsIrreducible) :
    ⊥ < invariantsSubrepresentation (ggrRep cs c) ∧
      invariantsSubrepresentation (ggrRep cs c) < ⊤ ∧
      (∀ U : Subrepresentation (ggrRep cs c),
        U < ⊤ → U ≤ invariantsSubrepresentation (ggrRep cs c)) ∧
      (invariantsSubrepresentation (ggrRep cs c)).quotient.IsIrreducible := by
  have : Nonempty B := hconn.nonempty
  have hcoatom := isCoatom_invariants_ggrRep_of_connected cs c hconn
  have hbot_lt : ⊥ < invariantsSubrepresentation (ggrRep cs c) :=
    (eq_bot_or_bot_lt _).resolve_left fun hbot ↦ hred ⟨fun U ↦ (eq_or_ne U ⊤).symm.imp
      (fun hU ↦ le_bot_iff.mp (hbot ▸
        subrep_le_invariants_of_lt_top cs c hconn (lt_top_iff_ne_top.mpr hU))) id⟩
  exact ⟨hbot_lt, lt_top_iff_ne_top.mpr hcoatom.1,
    fun U hU ↦ subrep_le_invariants_of_lt_top cs c hconn hU,
    isIrreducible_quotient_invariants_ggrRep_of_connected cs c hconn⟩

/-- **Proposition 4.3(3)**: When `c.assocGraph` is connected, `ggrRep cs c` is indecomposable. -/
theorem isIndecomposableRep_ggrRep_of_connected {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (hconn : c.assocGraph.Connected) :
    IsIndecomposableRep (ggrRep cs c) := by
  have : Nonempty B := hconn.nonempty
  rw [isIndecomposableRep_iff]
  refine ⟨inferInstance, fun U₁ U₂ hU ↦ ?_⟩
  by_contra hne; push Not at hne
  have h1 := subrep_le_invariants_of_lt_top cs c hconn
    (lt_top_iff_ne_top.mpr fun h ↦ hne.2 (eq_bot_of_top_isCompl (h ▸ hU)))
  have h2 := subrep_le_invariants_of_lt_top cs c hconn
    (lt_top_iff_ne_top.mpr fun h ↦ hne.1 (eq_bot_of_top_isCompl (h ▸ hU.symm)))
  exact (isCoatom_invariants_ggrRep_of_connected cs c hconn).1
    (top_unique (hU.codisjoint.top_le.trans (sup_le h1 h2)))

/-! #### Remark after Proposition 4.3: Componentwise Application -/

private noncomputable def compSubrepOrderIsoRestrict {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (i : c.assocGraph.ConnectedComponent) :
    Subrepresentation (compSubrepresentation cs c i).toRepresentation ≃o
      Subrepresentation (ggrRep (M.restrict i.supp).toCoxeterSystem (c.restrict i.supp)) := by
  let τ := (compSubrepresentation cs c i).toRepresentation
  let csi := (M.restrict i.supp).toCoxeterSystem
  let incl := parabolicInclusionHom cs i.supp
  let isoRes : Subrepresentation τ ≃o Subrepresentation (τ.comp incl) :=
    { toFun := fun U ↦ ⟨U.toSubmodule, fun g _ hv ↦ U.apply_mem_toSubmodule (incl g) hv⟩
      invFun := fun U ↦
        { toSubmodule := U.toSubmodule
          apply_mem_toSubmodule := fun w v hv ↦ by
            refine cs.simple_induction
              (p := fun y ↦ ∀ z ∈ U.toSubmodule, τ y z ∈ U.toSubmodule) w
              (fun r z hz ↦ ?_) (fun z hz ↦ by rw [map_one]; exact hz)
              (fun w₁ w₂ h₁ h₂ z hz ↦ by
                rw [map_mul, mul_apply_eq_comp]; exact h₁ _ (h₂ z hz)) v hv
            by_cases hr : r ∈ i.supp
            · have hmem := U.apply_mem_toSubmodule (csi.simple ⟨r, hr⟩) hz
              simpa [τ, incl, csi] using hmem
            · have hz_supp : (z.1 : B →₀ ℂ) ∈ Finsupp.supported ℂ ℂ i.supp := z.2
              have hfix : τ (cs.simple r) z = z :=
                Subtype.ext (ggrRep_simple_apply_of_notMem_supp cs c i hr hz_supp)
              exact hfix.symm ▸ hz }
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl
      map_rel_iff' := by rfl }
  exact isoRes.trans (subrepOrderIsoOfEquiv (compSubrepParabolicHomEquiv cs c i))

private lemma compSubrepOrderIsoRestrict_invariants {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (i : c.assocGraph.ConnectedComponent) :
    compSubrepOrderIsoRestrict cs c i
        (invariantsSubrepresentation (compSubrepresentation cs c i).toRepresentation) =
      invariantsSubrepresentation
        (ggrRep (M.restrict i.supp).toCoxeterSystem (c.restrict i.supp)) := by
  apply Subrepresentation.toSubmodule_injective; ext y
  let e := compSubrepParabolicHomEquiv cs c i
  change y ∈ ((invariantsSubrepresentation _).toSubmodule.map e.toLinearMap) ↔ _
  rw [Submodule.mem_map]
  refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [invariantsSubrepresentation_toSubmodule] at hx ⊢
    exact e.apply_mem_invariants_iff.mpr ((Representation.mem_invariants _ x).mpr fun g ↦
      (Representation.mem_invariants _ x).mp hx (parabolicInclusionHom cs i.supp g))
  · rw [invariantsSubrepresentation_toSubmodule] at hy ⊢
    have hy' := e.symm.apply_mem_invariants_iff.mpr hy
    rw [Representation.mem_invariants]; intro w
    refine cs.simple_induction
      (p := fun g ↦ (compSubrepresentation cs c i).toRepresentation g (e.symm y) = e.symm y) w
      (fun r ↦ ?_) (by simp) (fun w₁ w₂ h₁ h₂ ↦ by rw [map_mul, mul_apply_eq_comp, h₂, h₁])
    by_cases hr : r ∈ i.supp
    · simpa [MonoidHom.comp_apply, parabolicInclusionHom_simple] using
        (Representation.mem_invariants _ (e.symm y)).mp hy'
          ((M.restrict i.supp).toCoxeterSystem.simple ⟨r, hr⟩)
    · exact Subtype.ext (ggrRep_simple_apply_of_notMem_supp cs c i hr (e.symm y).2)

/-- **Remark after Proposition 4.3(1)**: On each `V_i`, every proper subrepresentation
`U < ⊤` has trivial `W`-action. -/
theorem compSubrep_subrep_le_invariants {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (i : c.assocGraph.ConnectedComponent)
    {U : Subrepresentation (compSubrepresentation cs c i).toRepresentation} (hU : U < ⊤) :
    U ≤ invariantsSubrepresentation (compSubrepresentation cs c i).toRepresentation := by
  let iso := compSubrepOrderIsoRestrict cs c i
  rw [← iso.le_iff_le, compSubrepOrderIsoRestrict_invariants]
  exact subrep_le_invariants_of_lt_top (M.restrict i.supp).toCoxeterSystem (c.restrict i.supp)
    (c.toFiniteGGRAngle.connected_restrict_assocGraph i) (iso.map_top ▸ (iso.lt_iff_lt).mpr hU)

/-- **Remark after Proposition 4.3(2)**: For each `V_i`, `V_i / V_{i,0}` is irreducible. -/
theorem isIrreducible_quotient_invariants_compSubrep {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (i : c.assocGraph.ConnectedComponent) :
    (invariantsSubrepresentation
      (compSubrepresentation cs c i).toRepresentation).quotient.IsIrreducible := by
  rw [Subrepresentation.isIrreducible_quotient_iff_isCoatom,
    ← (compSubrepOrderIsoRestrict cs c i).isCoatom_iff, compSubrepOrderIsoRestrict_invariants]
  exact isCoatom_invariants_ggrRep_of_connected
    (M.restrict i.supp).toCoxeterSystem (c.restrict i.supp)
    (c.toFiniteGGRAngle.connected_restrict_assocGraph i)

/-- **Remark after Proposition 4.3(3)**: Each component subrepresentation `V_i` is
indecomposable. -/
theorem isIndecomposableRep_compSubrep {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (i : c.assocGraph.ConnectedComponent) :
    IsIndecomposableRep (compSubrepresentation cs c i).toRepresentation := by
  obtain ⟨s, hs⟩ := i.nonempty_supp
  have hsMem : Finsupp.single s (1 : ℂ) ∈ (compSubrepresentation cs c i).toSubmodule := by
    rw [compSubrepresentation_toSubmodule]
    exact Finsupp.single_mem_supported ℂ (1 : ℂ) hs
  have hnt : Nontrivial (compSubrepresentation cs c i).toSubmodule :=
    ⟨⟨⟨Finsupp.single s 1, hsMem⟩, 0, fun h ↦ by
      simpa using congrArg
        (fun x : (compSubrepresentation cs c i).toSubmodule ↦ (x : B →₀ ℂ) s) h⟩⟩
  rw [isIndecomposableRep_iff]
  refine ⟨hnt, fun U₁ U₂ hU ↦ ?_⟩
  by_contra hne; push Not at hne
  have h1 := compSubrep_subrep_le_invariants cs c i
    (lt_top_iff_ne_top.mpr fun h ↦ hne.2 (eq_bot_of_top_isCompl (h ▸ hU)))
  have h2 := compSubrep_subrep_le_invariants cs c i
    (lt_top_iff_ne_top.mpr fun h ↦ hne.1 (eq_bot_of_top_isCompl (h ▸ hU.symm)))
  have htop : (⊤ : Subrepresentation (compSubrepresentation cs c i).toRepresentation) ≤
      invariantsSubrepresentation (compSubrepresentation cs c i).toRepresentation :=
    hU.codisjoint.top_le.trans (sup_le h1 h2)
  exact not_fixed_ggrRep_simple_single cs c s
    (congrArg Subtype.val ((mem_invariantsSubrepresentation _ _).mp
      (htop (x := ⟨Finsupp.single s 1, hsMem⟩) Submodule.mem_top) (cs.simple s)))

end ConnectedReducibility

end Papers.arxiv_2306_12846

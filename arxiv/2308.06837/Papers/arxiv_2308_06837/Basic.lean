module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filipp D. Denissov, Anton A. Klyachko, "The
   centre of a finitely generated strongly verbally closed group is almost always pure",
   arXiv:2308.06837 (v1), https://arxiv.org/abs/2308.06837v1, DOI:
   https://doi.org/10.1093/qmath/haae038. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Center
public import TauCeti.GroupTheory.GroupAlgGeom.AlgebraicSet

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Foundational Definitions for Verbally Closed Groups and Pure Centers

Formalizes the core definitions and basic structural equivalences from Sections 1, 2, and 4 of
Denissov–Klyachko (`arXiv:2308.06837v1`):

1. **Verbally closed, algebraically closed, and strongly verbally closed groups**:
   `IsVerballyClosed`, `IsAlgebraicallyClosedIn` (built directly on `TauCeti.GroupAlgGeom.GX`
   and `TauCeti.GroupAlgGeom.V`), and `IsStronglyVerballyClosed`, together with finite-variable
   reductions, algebraic-implies-verbal closedness, isomorphism transport, direct-product
   equivalences (`isVerballyClosed_prod_iff`, `isAlgebraicallyClosedIn_prod_iff`), and
   direct-factor heredity (`IsStronglyVerballyClosed.of_mulEquiv_prod_left`,
   `IsStronglyVerballyClosed.of_mulEquiv_prod_right`).
2. **Pure (`p`-pure) and isolated subgroups**:
   `IsPure`, `IsPPure`, `IsIsolated`, transitivity of purity, direct-factor purity, the
   prime-power characterization of purity for abelian subgroups
   (`isPure_iff_forall_prime_isPPure`), and equivalence with isolatedness when torsion is
   central (`isPure_center_iff_isIsolated`).
3. **Commuting subgroup products, direct factors, and infinite decomposability**:
   `IsCommutingSubgroupProduct`, normality of factors, `IsInfinitelyDecomposable`,
   `centralPowEscapeSet`, and `IsDirectFactor`.

## Main declarations

* `Papers.arxiv_2308_06837.IsVerballyClosed`
* `Papers.arxiv_2308_06837.IsAlgebraicallyClosedIn`
* `Papers.arxiv_2308_06837.IsStronglyVerballyClosed`
* `Papers.arxiv_2308_06837.IsAlgebraicallyClosedIn.isVerballyClosed`
* `Papers.arxiv_2308_06837.IsPure`
* `Papers.arxiv_2308_06837.IsPPure`
* `Papers.arxiv_2308_06837.IsIsolated`
* `Papers.arxiv_2308_06837.isPure_iff_forall_prime_isPPure`
* `Papers.arxiv_2308_06837.isPure_center_iff_isIsolated`
* `Papers.arxiv_2308_06837.IsCommutingSubgroupProduct`
* `Papers.arxiv_2308_06837.IsInfinitelyDecomposable`
* `Papers.arxiv_2308_06837.centralPowEscapeSet`
* `Papers.arxiv_2308_06837.IsDirectFactor`

## Source correspondence

* `SVC-CE-E.TEX` (`arXiv:2308.06837v1`, Sections 1, 2, and 4):
  - Section 1: definitions of verbally closed subgroup, algebraically closed subgroup,
    strongly verbally closed group, algebraic closedness implies verbal closedness,
    pure (servant) subgroup, isolated subgroup, infinitely decomposable group, and
    equivalence of purity and isolatedness when torsion is central.
  - Section 2: `p`-purity characterization of purity for abelian subgroups.
  - Section 4: direct-product characterization of verbal/algebraic closedness and direct-factor
    heredity of strong verbal closedness.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_06837

open TauCeti.GroupAlgGeom

universe u v

/-! ### 1. Verbally Closed, Algebraically Closed, and Strongly Verbally Closed Groups -/

/-- A subgroup `H` of a group `G` is *verbally closed* if every word equation `w(x₁, …, xᵣ) = h`
with `w` in a free group and `h ∈ H` that admits a solution in `G` also admits a solution in `H`.
-/
def IsVerballyClosed {G : Type u} [Group G] (H : Subgroup G) : Prop :=
  ∀ (X : Type u) (w : FreeGroup X) (h : H),
    (∃ ψ : FreeGroup X →* G, ψ w = (h : G)) → ∃ φ : FreeGroup X →* H, φ w = h

theorem isVerballyClosed_iff {G : Type u} [Group G] {H : Subgroup G} :
    IsVerballyClosed H ↔
      ∀ (X : Type u) (w : FreeGroup X) (h : H),
        (∃ ψ : FreeGroup X →* G, ψ w = (h : G)) → ∃ φ : FreeGroup X →* H, φ w = h :=
  Iff.rfl

/-- A subgroup `H` of a group `G` is *algebraically closed* in `G` if every finite system of
equations `S ⊆ H ∗ F(X)` with coefficients in `H` that has a solution in `G` also has a solution
in `H`. -/
def IsAlgebraicallyClosedIn {G : Type u} [Group G] (H : Subgroup G) : Prop :=
  ∀ (X : Type u) (S : Set (GX H X)),
    S.Finite → (V H.subtype S).Nonempty → (V (MonoidHom.id H) S).Nonempty

theorem isAlgebraicallyClosedIn_iff {G : Type u} [Group G] {H : Subgroup G} :
    IsAlgebraicallyClosedIn H ↔
      ∀ (X : Type u) (S : Set (GX H X)),
        S.Finite → (V H.subtype S).Nonempty → (V (MonoidHom.id H) S).Nonempty :=
  Iff.rfl

/-- A group `H` is *strongly verbally closed* if it is algebraically closed in every overgroup
containing `H` as a verbally closed subgroup. -/
def IsStronglyVerballyClosed (H : Type u) [Group H] : Prop :=
  ∀ (G : Type u) [Group G] (ι : H →* G),
    Function.Injective ι → IsVerballyClosed ι.range → IsAlgebraicallyClosedIn ι.range

theorem isStronglyVerballyClosed_iff {H : Type u} [Group H] :
    IsStronglyVerballyClosed H ↔
      ∀ (G : Type u) [Group G] (ι : H →* G),
        Function.Injective ι → IsVerballyClosed ι.range → IsAlgebraicallyClosedIn ι.range :=
  Iff.rfl

/-- The whole group `⊤` is trivially verbally closed in itself. -/
theorem isVerballyClosed_top (G : Type u) [Group G] : IsVerballyClosed (⊤ : Subgroup G) := by
  intro X w h ⟨ψ, hψ⟩
  refine ⟨⟨⟨fun u ↦ ⟨ψ u, trivial⟩, by ext; simp⟩, fun a b ↦ by ext; simp⟩, ?_⟩
  ext
  exact hψ

/-- Algebraic closedness is a stronger property than verbal closedness. -/
theorem IsAlgebraicallyClosedIn.isVerballyClosed {G : Type u} [Group G] {H : Subgroup G}
    (hAC : IsAlgebraicallyClosedIn H) : IsVerballyClosed H := by
  intro X w h ⟨ψ, hψ⟩
  let eqWord : GX H X := Monoid.Coprod.inr w * (Monoid.Coprod.inl h)⁻¹
  have hv : (fun x ↦ ψ (FreeGroup.of x)) ∈ V H.subtype {eqWord} := by
    rw [mem_V]
    rintro _ rfl
    have hev : eval H.subtype (fun x ↦ ψ (FreeGroup.of x)) (Monoid.Coprod.inr w) = ψ w := by
      have hcomp : (eval H.subtype (fun x ↦ ψ (FreeGroup.of x))).comp Monoid.Coprod.inr = ψ :=
        FreeGroup.ext_hom _ _ fun x ↦ by simp
      exact DFunLike.congr_fun hcomp w
    simp [eqWord, hev, hψ]
  obtain ⟨u, hu⟩ := hAC X {eqWord} (Set.finite_singleton eqWord) ⟨_, hv⟩
  refine ⟨FreeGroup.lift u, ?_⟩
  have heq : eval (MonoidHom.id H) u eqWord = 1 := mem_V.mp hu eqWord rfl
  have hev : eval (MonoidHom.id H) u (Monoid.Coprod.inr w) = FreeGroup.lift u w := by
    have hcomp : (eval (MonoidHom.id H) u).comp Monoid.Coprod.inr = FreeGroup.lift u :=
      FreeGroup.ext_hom _ _ fun x ↦ by simp
    exact DFunLike.congr_fun hcomp w
  simp only [eqWord, map_mul, map_inv, hev, eval_inl, MonoidHom.id_apply] at heq
  exact mul_inv_eq_one.mp heq

private theorem freeGroup_map_comp {α β γ : Type*} (g : β → γ) (f : α → β) (w : FreeGroup α) :
    FreeGroup.map g (FreeGroup.map f w) = FreeGroup.map (g ∘ f) w := by
  have hcomp : (FreeGroup.map g).comp (FreeGroup.map f) = FreeGroup.map (g ∘ f) :=
    FreeGroup.ext_hom _ _ fun x ↦ by simp [FreeGroup.map.of]
  exact DFunLike.congr_fun hcomp w

private theorem freeGroup_map_id_apply {α : Type*} (w : FreeGroup α) :
    FreeGroup.map (id : α → α) w = w := by
  have hid : FreeGroup.map (id : α → α) = MonoidHom.id (FreeGroup α) :=
    FreeGroup.ext_hom _ _ fun x ↦ by simp [FreeGroup.map.of]
  exact DFunLike.congr_fun hid w

private theorem freeGroup_map_eq_self_of_forall_mem_toWord {α : Type*} [DecidableEq α]
    {f : α → α} (w : FreeGroup α) (hf : ∀ p ∈ w.toWord, f p.1 = p.1) : FreeGroup.map f w = w := by
  have hmk : ∀ l : List (α × Bool), (∀ p ∈ l, f p.1 = p.1) →
      FreeGroup.map f (FreeGroup.mk l) = FreeGroup.mk l := by
    intro l
    induction l with
    | nil => intro _; exact map_one _
    | cons p t ih =>
      rcases p with ⟨a, b⟩
      intro hpt
      have hhead : f a = a := hpt (a, b) List.mem_cons_self
      have htail : FreeGroup.map f (FreeGroup.mk t) = FreeGroup.mk t :=
        ih fun q hq ↦ hpt q (List.mem_cons_of_mem (a, b) hq)
      have hsplit : FreeGroup.mk ((a, b) :: t) =
          (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) * FreeGroup.mk t := by
        cases b <;> simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.invRev]
      rw [hsplit, map_mul, htail]
      cases b <;> simp [FreeGroup.map.of, hhead]
  simpa only [FreeGroup.mk_toWord] using hmk w.toWord hf

/-- A subgroup `H ≤ G` is verbally closed if and only if every word equation in finitely many
variables `Fin n` solvable in `G` is solvable in `H`. -/
theorem isVerballyClosed_iff_fin {G : Type u} [Group G] (H : Subgroup G) :
    IsVerballyClosed H ↔ ∀ (n : ℕ) (w : FreeGroup (Fin n)) (h : H),
      (∃ ψ : FreeGroup (Fin n) →* G, ψ w = (h : G)) → ∃ φ : FreeGroup (Fin n) →* H, φ w = h := by
  classical
  refine ⟨fun hVC n w h ⟨ψ, hψ⟩ ↦ ?_, ?_⟩
  · obtain ⟨φ₀, hφ₀⟩ := hVC (ULift.{u} (Fin n)) (FreeGroup.map Equiv.ulift.symm w) h
      ⟨ψ.comp (FreeGroup.map Equiv.ulift), by
        rw [MonoidHom.comp_apply, freeGroup_map_comp]
        have hcomp : (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n) ∘ Equiv.ulift.symm = id := by
          ext x; simp
        rw [hcomp, freeGroup_map_id_apply]
        exact hψ⟩
    refine ⟨φ₀.comp (FreeGroup.map Equiv.ulift.symm), ?_⟩
    exact hφ₀
  · intro hFin X w h ⟨ψ, hψ⟩
    by_cases hX : Nonempty X
    · obtain ⟨x₀⟩ := hX
      let s : Finset X := (w.toWord.map Prod.fst).toFinset
      let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
      let toFin : X → Fin (s.card + 1) := fun x ↦
        if hx : x ∈ s then (e.symm ⟨x, hx⟩).castSucc else Fin.last s.card
      let fromFin : Fin (s.card + 1) → X := Fin.lastCases x₀ (fun i ↦ (e i).1)
      have hround : FreeGroup.map fromFin (FreeGroup.map toFin w) = w := by
        rw [freeGroup_map_comp]
        apply freeGroup_map_eq_self_of_forall_mem_toWord
        intro p hp
        have hmem : p.1 ∈ s := List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
        simp [toFin, fromFin, hmem]
      obtain ⟨φ₀, hφ₀⟩ := hFin (s.card + 1) (FreeGroup.map toFin w) h
        ⟨ψ.comp (FreeGroup.map fromFin), by
          rw [MonoidHom.comp_apply, hround]
          exact hψ⟩
      refine ⟨φ₀.comp (FreeGroup.map toFin), ?_⟩
      simpa using hφ₀
    · have : IsEmpty X := not_nonempty_iff.mp hX
      have hw : w = 1 := Subsingleton.elim w 1
      subst hw
      simp only [map_one] at hψ
      have hh : h = 1 := Subtype.ext hψ.symm
      subst hh
      exact ⟨1, map_one _⟩

/-- Transport of `IsVerballyClosed` across a group isomorphism `G₁ ≃* G₂` mapping `H₁` onto `H₂`.
-/
theorem IsVerballyClosed.of_mulEquiv {G₁ G₂ : Type u} [Group G₁] [Group G₂]
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} (hVC : IsVerballyClosed H₁)
    (e : G₁ ≃* G₂) (he : H₁.map (e : G₁ →* G₂) = H₂) : IsVerballyClosed H₂ := by
  intro X w h₂ ⟨ψ, hψ⟩
  have h1mem : e.symm (h₂ : G₂) ∈ H₁ := by
    have hmem : (h₂ : G₂) ∈ H₁.map (e : G₁ →* G₂) := he ▸ h₂.2
    obtain ⟨a, ha, hae⟩ := Subgroup.mem_map.mp hmem
    have hae' : e.symm (h₂ : G₂) = a := e.symm_apply_eq.mpr hae.symm
    exact hae' ▸ ha
  obtain ⟨φ, hφ⟩ := hVC X w ⟨e.symm (h₂ : G₂), h1mem⟩ ⟨(e.symm : G₂ →* G₁).comp ψ, by
    simp [hψ]⟩
  let restrictE : H₁ →* H₂ :=
    ⟨⟨fun a ↦ ⟨e a, he ▸ Subgroup.mem_map_of_mem _ a.2⟩, by ext; simp⟩, fun a b ↦ by ext; simp⟩
  refine ⟨restrictE.comp φ, ?_⟩
  ext
  simp [restrictE, hφ]

private theorem eval_map_id {G₁ G₂ H X : Type*} [Group G₁] [Group G₂] [Group H]
    (α : G₁ →* G₂) (ι : G₂ →* H) (v : X → H) (s : GX G₁ X) :
    eval ι v (Monoid.Coprod.map α (.id (FreeGroup X)) s) = eval (ι.comp α) v s := by
  have hcomp : (eval ι v).comp (Monoid.Coprod.map α (.id (FreeGroup X))) = eval (ι.comp α) v :=
    Monoid.Coprod.hom_ext
      (MonoidHom.ext fun g ↦ by simp)
      (FreeGroup.ext_hom _ _ fun x ↦ by simp)
  exact DFunLike.congr_fun hcomp s

private theorem monoidHom_eval {G H K X : Type*} [Group G] [Group H] [Group K]
    (f : H →* K) (ι : G →* H) (v : X → H) (s : GX G X) :
    f (eval ι v s) = eval (f.comp ι) (f ∘ v) s :=
  DFunLike.congr_fun f.comp_eval s

/-- Transport of `IsAlgebraicallyClosedIn` across a group isomorphism `G₁ ≃* G₂` mapping `H₁`
onto `H₂`. -/
theorem IsAlgebraicallyClosedIn.of_mulEquiv {G₁ G₂ : Type u} [Group G₁] [Group G₂]
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} (hAC : IsAlgebraicallyClosedIn H₁)
    (e : G₁ ≃* G₂) (he : H₁.map (e : G₁ →* G₂) = H₂) : IsAlgebraicallyClosedIn H₂ := by
  intro X S hfin ⟨v₂, hv₂⟩
  let eH : H₁ ≃* H₂ :=
    { toFun := fun a ↦ ⟨e a, he ▸ Subgroup.mem_map_of_mem _ a.2⟩
      invFun := fun b ↦ ⟨e.symm b, by
        have hmem : (b : G₂) ∈ H₁.map (e : G₁ →* G₂) := he ▸ b.2
        obtain ⟨a, ha, hae⟩ := Subgroup.mem_map.mp hmem
        have hae' : e.symm (b : G₂) = a := e.symm_apply_eq.mpr hae.symm
        exact hae' ▸ ha⟩
      left_inv := fun a ↦ by ext; simp
      right_inv := fun b ↦ by ext; simp
      map_mul' := fun a b ↦ by ext; simp }
  let liftSymm : GX H₂ X →* GX H₁ X := Monoid.Coprod.map (eH.symm : H₂ →* H₁) (.id (FreeGroup X))
  let liftFwd : GX H₁ X →* GX H₂ X := Monoid.Coprod.map (eH : H₁ →* H₂) (.id (FreeGroup X))
  let S₁ : Set (GX H₁ X) := liftSymm '' S
  have hS₁ : S₁.Finite := hfin.image liftSymm
  have hsol₁ : (fun x ↦ e.symm (v₂ x)) ∈ V H₁.subtype S₁ := by
    rw [mem_V]
    rintro _ ⟨s, hs, rfl⟩
    rw [eval_map_id]
    have hcoeff : H₁.subtype.comp (eH.symm : H₂ →* H₁) = (e.symm : G₂ →* G₁).comp H₂.subtype :=
      MonoidHom.ext fun _ ↦ rfl
    rw [hcoeff]
    change eval ((e.symm : G₂ →* G₁).comp H₂.subtype) ((e.symm : G₂ →* G₁) ∘ v₂) s = 1
    rw [← monoidHom_eval (e.symm : G₂ →* G₁) H₂.subtype v₂ s, mem_V.mp hv₂ s hs, map_one]
  obtain ⟨u₁, hu₁⟩ := hAC X S₁ hS₁ ⟨_, hsol₁⟩
  refine ⟨fun x ↦ eH (u₁ x), mem_V.mpr fun s hs ↦ ?_⟩
  have hcomp : liftFwd.comp liftSymm = .id (GX H₂ X) :=
    Monoid.Coprod.hom_ext
      (MonoidHom.ext fun b ↦ by simp [liftFwd, liftSymm])
      (FreeGroup.ext_hom _ _ fun x ↦ by simp [liftFwd, liftSymm])
  have hround : liftFwd (liftSymm s) = s := DFunLike.congr_fun hcomp s
  rw [← hround, eval_map_id]
  have hcoeff₂ : (MonoidHom.id H₂).comp (eH : H₁ →* H₂) = (eH : H₁ →* H₂).comp (MonoidHom.id H₁) :=
    rfl
  rw [hcoeff₂]
  change eval ((eH : H₁ →* H₂).comp (MonoidHom.id H₁)) ((eH : H₁ →* H₂) ∘ u₁) (liftSymm s) = 1
  rw [← monoidHom_eval (eH : H₁ →* H₂) (MonoidHom.id H₁) u₁ (liftSymm s),
    mem_V.mp hu₁ (liftSymm s) ⟨s, hs, rfl⟩, map_one]

/-- In a direct product `G₁ × G₂`, `A.prod B` is verbally closed if and only if both `A` and `B`
are verbally closed (Section 4 of `arXiv:2308.06837`). -/
theorem isVerballyClosed_prod_iff {G₁ G₂ : Type u} [Group G₁] [Group G₂]
    (A : Subgroup G₁) (B : Subgroup G₂) :
    IsVerballyClosed (A.prod B) ↔ IsVerballyClosed A ∧ IsVerballyClosed B := by
  refine ⟨fun hAB ↦ ⟨?_, ?_⟩, fun ⟨hA, hB⟩ X w h ⟨ψ, hψ⟩ ↦ ?_⟩
  · intro X w a ⟨ψ, hψ⟩
    let ab : A.prod B := ⟨(a, 1), Subgroup.mem_prod.mpr ⟨a.2, B.one_mem⟩⟩
    obtain ⟨φ, hφ⟩ := hAB X w ab ⟨MonoidHom.prod ψ 1, by simp [ab, hψ]⟩
    refine ⟨⟨⟨fun u ↦ ⟨(φ u).1.1, (Subgroup.mem_prod.mp (φ u).2).1⟩, by ext; simp⟩,
      fun u v ↦ by ext; simp⟩, ?_⟩
    ext
    exact congrArg (fun z : A.prod B ↦ z.1.1) hφ
  · intro X w b ⟨ψ, hψ⟩
    let ab : A.prod B := ⟨(1, b), Subgroup.mem_prod.mpr ⟨A.one_mem, b.2⟩⟩
    obtain ⟨φ, hφ⟩ := hAB X w ab ⟨MonoidHom.prod 1 ψ, by simp [ab, hψ]⟩
    refine ⟨⟨⟨fun u ↦ ⟨(φ u).1.2, (Subgroup.mem_prod.mp (φ u).2).2⟩, by ext; simp⟩,
      fun u v ↦ by ext; simp⟩, ?_⟩
    ext
    exact congrArg (fun z : A.prod B ↦ z.1.2) hφ
  · obtain ⟨ha, hb⟩ := Subgroup.mem_prod.mp h.2
    obtain ⟨φ₁, hφ₁⟩ := hA X w ⟨h.1.1, ha⟩ ⟨(MonoidHom.fst G₁ G₂).comp ψ, by simp [hψ]⟩
    obtain ⟨φ₂, hφ₂⟩ := hB X w ⟨h.1.2, hb⟩ ⟨(MonoidHom.snd G₁ G₂).comp ψ, by simp [hψ]⟩
    refine ⟨⟨⟨fun u ↦ ⟨(φ₁ u, φ₂ u), Subgroup.mem_prod.mpr ⟨(φ₁ u).2, (φ₂ u).2⟩⟩,
      by ext <;> simp⟩, fun u v ↦ by ext <;> simp⟩, ?_⟩
    ext
    · exact congrArg Subtype.val hφ₁
    · exact congrArg Subtype.val hφ₂

/-- In a direct product `G₁ × G₂`, `A.prod B` is algebraically closed if and only if both `A` and
`B` are algebraically closed (Section 4 of `arXiv:2308.06837`). -/
theorem isAlgebraicallyClosedIn_prod_iff {G₁ G₂ : Type u} [Group G₁] [Group G₂]
    (A : Subgroup G₁) (B : Subgroup G₂) :
    IsAlgebraicallyClosedIn (A.prod B) ↔ IsAlgebraicallyClosedIn A ∧ IsAlgebraicallyClosedIn B := by
  let projA : A.prod B →* A :=
    ⟨⟨fun z ↦ ⟨z.1.1, (Subgroup.mem_prod.mp z.2).1⟩, by ext; rfl⟩, fun _ _ ↦ by ext; rfl⟩
  let projB : A.prod B →* B :=
    ⟨⟨fun z ↦ ⟨z.1.2, (Subgroup.mem_prod.mp z.2).2⟩, by ext; rfl⟩, fun _ _ ↦ by ext; rfl⟩
  let inclA : A →* A.prod B :=
    ⟨⟨fun a ↦ ⟨(a, 1), Subgroup.mem_prod.mpr ⟨a.2, B.one_mem⟩⟩, by ext <;> rfl⟩,
      fun _ _ ↦ by ext <;> simp⟩
  let inclB : B →* A.prod B :=
    ⟨⟨fun b ↦ ⟨(1, b), Subgroup.mem_prod.mpr ⟨A.one_mem, b.2⟩⟩, by ext <;> rfl⟩,
      fun _ _ ↦ by ext <;> simp⟩
  refine ⟨fun hAB ↦ ⟨?_, ?_⟩, fun ⟨hA, hB⟩ X S hfin ⟨v, hv⟩ ↦ ?_⟩
  · intro X S hfin ⟨v₁, hv₁⟩
    let liftA : GX A X →* GX (A.prod B) X := Monoid.Coprod.map inclA (.id (FreeGroup X))
    have hsol : (fun x ↦ (v₁ x, (1 : G₂))) ∈ V (A.prod B).subtype (liftA '' S) := by
      rw [mem_V]
      rintro _ ⟨s, hs, rfl⟩
      rw [eval_map_id]
      have hcoeff : (A.prod B).subtype.comp inclA = (MonoidHom.inl G₁ G₂).comp A.subtype :=
        MonoidHom.ext fun _ ↦ rfl
      rw [hcoeff]
      change eval ((MonoidHom.inl G₁ G₂).comp A.subtype) ((MonoidHom.inl G₁ G₂) ∘ v₁) s = 1
      rw [← monoidHom_eval (MonoidHom.inl G₁ G₂) A.subtype v₁ s, mem_V.mp hv₁ s hs, map_one]
    obtain ⟨u, hu⟩ := hAB X (liftA '' S) (hfin.image liftA) ⟨_, hsol⟩
    refine ⟨fun x ↦ projA (u x), mem_V.mpr fun s hs ↦ ?_⟩
    have hcompRet : (Monoid.Coprod.map projA (.id (FreeGroup X))).comp liftA = .id (GX A X) :=
      Monoid.Coprod.hom_ext
        (MonoidHom.ext fun _ ↦ rfl)
        (FreeGroup.ext_hom _ _ fun _ ↦ rfl)
    have hret : Monoid.Coprod.map projA (.id (FreeGroup X)) (liftA s) = s :=
      DFunLike.congr_fun hcompRet s
    rw [← hret, eval_map_id]
    have hcoeff₂ : (MonoidHom.id A).comp projA = projA.comp (MonoidHom.id (A.prod B)) := rfl
    rw [hcoeff₂]
    change eval (projA.comp (MonoidHom.id (A.prod B))) (projA ∘ u) (liftA s) = 1
    rw [← monoidHom_eval projA (MonoidHom.id (A.prod B)) u (liftA s),
      mem_V.mp hu (liftA s) ⟨s, hs, rfl⟩, map_one]
  · intro X S hfin ⟨v₂, hv₂⟩
    let liftB : GX B X →* GX (A.prod B) X := Monoid.Coprod.map inclB (.id (FreeGroup X))
    have hsol : (fun x ↦ ((1 : G₁), v₂ x)) ∈ V (A.prod B).subtype (liftB '' S) := by
      rw [mem_V]
      rintro _ ⟨s, hs, rfl⟩
      rw [eval_map_id]
      have hcoeff : (A.prod B).subtype.comp inclB = (MonoidHom.inr G₁ G₂).comp B.subtype :=
        MonoidHom.ext fun _ ↦ rfl
      rw [hcoeff]
      change eval ((MonoidHom.inr G₁ G₂).comp B.subtype) ((MonoidHom.inr G₁ G₂) ∘ v₂) s = 1
      rw [← monoidHom_eval (MonoidHom.inr G₁ G₂) B.subtype v₂ s, mem_V.mp hv₂ s hs, map_one]
    obtain ⟨u, hu⟩ := hAB X (liftB '' S) (hfin.image liftB) ⟨_, hsol⟩
    refine ⟨fun x ↦ projB (u x), mem_V.mpr fun s hs ↦ ?_⟩
    have hcompRet : (Monoid.Coprod.map projB (.id (FreeGroup X))).comp liftB = .id (GX B X) :=
      Monoid.Coprod.hom_ext
        (MonoidHom.ext fun _ ↦ rfl)
        (FreeGroup.ext_hom _ _ fun _ ↦ rfl)
    have hret : Monoid.Coprod.map projB (.id (FreeGroup X)) (liftB s) = s :=
      DFunLike.congr_fun hcompRet s
    rw [← hret, eval_map_id]
    have hcoeff₂ : (MonoidHom.id B).comp projB = projB.comp (MonoidHom.id (A.prod B)) := rfl
    rw [hcoeff₂]
    change eval (projB.comp (MonoidHom.id (A.prod B))) (projB ∘ u) (liftB s) = 1
    rw [← monoidHom_eval projB (MonoidHom.id (A.prod B)) u (liftB s),
      mem_V.mp hu (liftB s) ⟨s, hs, rfl⟩, map_one]
  · let mapA : GX (A.prod B) X →* GX A X := Monoid.Coprod.map projA (.id (FreeGroup X))
    let mapB : GX (A.prod B) X →* GX B X := Monoid.Coprod.map projB (.id (FreeGroup X))
    have hsolA : (fun x ↦ (v x).1) ∈ V A.subtype (mapA '' S) := by
      rw [mem_V]
      rintro _ ⟨s, hs, rfl⟩
      rw [eval_map_id]
      have hcoeff : A.subtype.comp projA = (MonoidHom.fst G₁ G₂).comp (A.prod B).subtype :=
        MonoidHom.ext fun _ ↦ rfl
      rw [hcoeff]
      change eval ((MonoidHom.fst G₁ G₂).comp (A.prod B).subtype)
        ((MonoidHom.fst G₁ G₂) ∘ v) s = 1
      rw [← monoidHom_eval (MonoidHom.fst G₁ G₂) (A.prod B).subtype v s, mem_V.mp hv s hs, map_one]
    have hsolB : (fun x ↦ (v x).2) ∈ V B.subtype (mapB '' S) := by
      rw [mem_V]
      rintro _ ⟨s, hs, rfl⟩
      rw [eval_map_id]
      have hcoeff : B.subtype.comp projB = (MonoidHom.snd G₁ G₂).comp (A.prod B).subtype :=
        MonoidHom.ext fun _ ↦ rfl
      rw [hcoeff]
      change eval ((MonoidHom.snd G₁ G₂).comp (A.prod B).subtype)
        ((MonoidHom.snd G₁ G₂) ∘ v) s = 1
      rw [← monoidHom_eval (MonoidHom.snd G₁ G₂) (A.prod B).subtype v s, mem_V.mp hv s hs, map_one]
    obtain ⟨u₁, hu₁⟩ := hA X (mapA '' S) (hfin.image mapA) ⟨_, hsolA⟩
    obtain ⟨u₂, hu₂⟩ := hB X (mapB '' S) (hfin.image mapB) ⟨_, hsolB⟩
    let u : X → A.prod B := fun x ↦ ⟨(u₁ x, u₂ x), Subgroup.mem_prod.mpr ⟨(u₁ x).2, (u₂ x).2⟩⟩
    refine ⟨u, mem_V.mpr fun s hs ↦ ?_⟩
    have h1 : projA (eval (MonoidHom.id (A.prod B)) u s) = 1 := by
      rw [monoidHom_eval projA (MonoidHom.id (A.prod B)) u s]
      have hcoeff : projA.comp (MonoidHom.id (A.prod B)) = (MonoidHom.id A).comp projA := rfl
      rw [hcoeff]
      have hfn : projA ∘ u = u₁ := funext fun x ↦ by ext; rfl
      rw [hfn, ← eval_map_id projA (MonoidHom.id A) u₁ s]
      exact mem_V.mp hu₁ (mapA s) ⟨s, hs, rfl⟩
    have h2 : projB (eval (MonoidHom.id (A.prod B)) u s) = 1 := by
      rw [monoidHom_eval projB (MonoidHom.id (A.prod B)) u s]
      have hcoeff : projB.comp (MonoidHom.id (A.prod B)) = (MonoidHom.id B).comp projB := rfl
      rw [hcoeff]
      have hfn : projB ∘ u = u₂ := funext fun x ↦ by ext; rfl
      rw [hfn, ← eval_map_id projB (MonoidHom.id B) u₂ s]
      exact mem_V.mp hu₂ (mapB s) ⟨s, hs, rfl⟩
    ext
    · exact congrArg Subtype.val h1
    · exact congrArg Subtype.val h2

/-- Transport of `IsStronglyVerballyClosed` across a group isomorphism `H₁ ≃* H₂`. -/
theorem IsStronglyVerballyClosed.of_mulEquiv {H₁ H₂ : Type u} [Group H₁] [Group H₂]
    (hSVC : IsStronglyVerballyClosed H₁) (e : H₁ ≃* H₂) : IsStronglyVerballyClosed H₂ := by
  intro G _ ι hinj hVC
  have hinj' : Function.Injective (ι.comp (e : H₁ →* H₂)) := hinj.comp e.injective
  have hrange : (ι.comp (e : H₁ →* H₂)).range = ι.range := by
    ext g
    simp only [MonoidHom.mem_range, MonoidHom.comp_apply]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨e a, ha⟩, fun ⟨b, hb⟩ ↦ ⟨e.symm b, by simpa using hb⟩⟩
  rw [← hrange] at hVC ⊢
  exact hSVC G (ι.comp (e : H₁ →* H₂)) hinj' hVC

/-- Any direct factor of a strongly verbally closed group is strongly verbally closed
(Section 4 of `arXiv:2308.06837`). -/
theorem IsStronglyVerballyClosed.of_mulEquiv_prod_left {H A B : Type u} [Group H] [Group A]
    [Group B] (hSVC : IsStronglyVerballyClosed H) (e : H ≃* A × B) :
    IsStronglyVerballyClosed A := by
  have hAB : IsStronglyVerballyClosed (A × B) := hSVC.of_mulEquiv e
  intro G _ ι hinj hVC
  let ι' : A × B →* G × B := MonoidHom.prodMap ι (.id B)
  have hinj' : Function.Injective ι' := hinj.prodMap Function.injective_id
  have hrange : ι'.range = ι.range.prod (⊤ : Subgroup B) := by
    ext ⟨g, b⟩
    simp only [MonoidHom.mem_range, MonoidHom.coe_prodMap, Subgroup.mem_prod,
      Subgroup.mem_top, and_true, ι']
    exact ⟨fun ⟨⟨a, _⟩, h⟩ ↦ ⟨a, (Prod.mk.inj h).1⟩,
      fun ⟨a, ha⟩ ↦ ⟨⟨a, b⟩, Prod.ext ha rfl⟩⟩
  have hVC' : IsVerballyClosed ι'.range := by
    rw [hrange, isVerballyClosed_prod_iff]
    exact ⟨hVC, isVerballyClosed_top B⟩
  have hAC' : IsAlgebraicallyClosedIn ι'.range := hAB (G × B) ι' hinj' hVC'
  rw [hrange, isAlgebraicallyClosedIn_prod_iff] at hAC'
  exact hAC'.1

/-- Right-factor specialization of `IsStronglyVerballyClosed.of_mulEquiv_prod_left`. -/
theorem IsStronglyVerballyClosed.of_mulEquiv_prod_right {H A B : Type u} [Group H] [Group A]
    [Group B] (hSVC : IsStronglyVerballyClosed H) (e : H ≃* A × B) :
    IsStronglyVerballyClosed B :=
  hSVC.of_mulEquiv_prod_left (e.trans MulEquiv.prodComm)

/-! ### 2. Pure (`p`-Pure) and Isolated Subgroups -/

/-- A subgroup `B` of a group `A` is *pure* (or *servant*) if for every integer `n` and every
`b ∈ B`, `b` is an `n`-th power in `A` if and only if `b` is an `n`-th power in `B`. -/
def IsPure {A : Type*} [Group A] (B : Subgroup A) : Prop :=
  ∀ (n : ℤ) (b : B), (∃ a : A, a ^ n = (b : A)) ↔ ∃ b' : B, b' ^ n = b

theorem isPure_iff {A : Type*} [Group A] {B : Subgroup A} :
    IsPure B ↔ ∀ (n : ℤ) (b : B), (∃ a : A, a ^ n = (b : A)) ↔ ∃ b' : B, b' ^ n = b :=
  Iff.rfl

/-- For a prime `p`, a subgroup `B` of a group `A` is *`p`-pure* if for every `k ≥ 1` and `b ∈ B`,
`b` is a `p^k`-th power in `A` if and only if `b` is a `p^k`-th power in `B`. -/
def IsPPure {A : Type*} [Group A] (p : ℕ) (B : Subgroup A) : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (b : B), (∃ a : A, a ^ (p ^ k) = (b : A)) ↔ ∃ b' : B, b' ^ (p ^ k) = b

theorem isPPure_iff {A : Type*} [Group A] {p : ℕ} {B : Subgroup A} :
    IsPPure p B ↔
      ∀ (k : ℕ), 1 ≤ k → ∀ (b : B),
        (∃ a : A, a ^ (p ^ k) = (b : A)) ↔ ∃ b' : B, b' ^ (p ^ k) = b :=
  Iff.rfl

/-- A subgroup `B` of a group `A` is *isolated* if `a ^ n ∈ B` with `n ≠ 0` implies `a ∈ B`. -/
def IsIsolated {A : Type*} [Group A] (B : Subgroup A) : Prop :=
  ∀ (n : ℤ), n ≠ 0 → ∀ (a : A), a ^ n ∈ B → a ∈ B

theorem isIsolated_iff {A : Type*} [Group A] {B : Subgroup A} :
    IsIsolated B ↔ ∀ (n : ℤ), n ≠ 0 → ∀ (a : A), a ^ n ∈ B → a ∈ B :=
  Iff.rfl

/-- Purity is transitive along a chain of subgroups `C ≤ B ≤ A`. -/
theorem IsPure.trans {A : Type*} [Group A] {B C : Subgroup A} (hCB : C ≤ B)
    (hC : IsPure (C.subgroupOf B)) (hB : IsPure B) : IsPure C := by
  intro n c
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨c', hc'⟩ ↦ ⟨(c' : A), by exact_mod_cast hc'⟩⟩
  obtain ⟨b', hb'⟩ := (hB n ⟨(c : A), hCB c.2⟩).mp ⟨a, ha⟩
  obtain ⟨c', hc'⟩ := (hC n ⟨⟨(c : A), hCB c.2⟩, c.2⟩).mp ⟨b', hb'⟩
  refine ⟨⟨c'.1.1, c'.2⟩, Subtype.ext ?_⟩
  exact congrArg (fun x : C.subgroupOf B ↦ ((x : B) : A)) hc'

/-- A direct factor of an abelian group is pure. -/
theorem isPure_of_mulEquiv_prod_left {A B C : Type*} [CommGroup A] [CommGroup B] [CommGroup C]
    (e : A ≃* B × C) :
    IsPure ((MonoidHom.inl B C).range.comap (e : A →* B × C)) := by
  intro n ⟨a, ha⟩
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨a', ha'⟩ ↦ ⟨(a' : A), by exact_mod_cast ha'⟩⟩
  simp only [Subgroup.mem_comap, MonoidHom.coe_ofClass, MonoidHom.mem_range, MonoidHom.inl_apply]
    at ha ⊢
  obtain ⟨b, hb⟩ := ha
  refine ⟨⟨e.symm ((e x).1, 1), ⟨(e x).1, by simp⟩⟩, ?_⟩
  ext
  apply e.injective
  have hx' : (e x) ^ n = e a := by rw [← map_zpow, hx]
  calc
    e (e.symm ((e x).1, 1) ^ n) = ((e x).1, (1 : C)) ^ n := by simp
    _ = ((e x).1 ^ n, (1 : C)) := by ext <;> simp
    _ = ((e a).1, 1) := by
      have h1 : ((e x) ^ n).1 = (e a).1 := congrArg Prod.fst hx'
      simpa using h1
    _ = (b, 1) := by rw [← hb]
    _ = e a := hb

/-- An abelian subgroup `B` of a group `A` is pure if and only if it is `p`-pure for every prime
`p` (Section 2 of `arXiv:2308.06837`). -/
theorem isPure_iff_forall_prime_isPPure {A : Type*} [Group A] (B : Subgroup A)
    [IsMulCommutative B] :
    IsPure B ↔ ∀ p : ℕ, p.Prime → IsPPure p B := by
  refine ⟨fun hPure p _ k _ b ↦ ?_, fun hPPure ↦ ?_⟩
  · simpa only [zpow_natCast] using hPure (p ^ k : ℕ) b
  · have hNat : ∀ (m : ℕ) (b : B), (∃ a : A, a ^ m = (b : A)) → ∃ b' : B, b' ^ m = b := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro b ⟨a, ha⟩
        rcases eq_or_ne m 0 with rfl | hm0
        · simp only [pow_zero] at ha
          exact ⟨1, Subtype.ext (by simpa using ha)⟩
        rcases eq_or_ne m 1 with rfl | hm1
        · simp only [pow_one] at ha
          exact ⟨b, Subtype.ext (by simp)⟩
        have hm2 : 2 ≤ m := by omega
        let p : ℕ := m.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        let k : ℕ := m.factorization p
        have hk1 : 1 ≤ k := hp.factorization_pos_of_dvd hm0 (Nat.minFac_dvd m)
        have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
        obtain ⟨q, hmq⟩ := hpk_dvd
        have hq0 : q ≠ 0 := by
          rintro rfl
          simp only [mul_zero] at hmq
          exact hm0 hmq
        have hnot_dvd : ¬ p ∣ q := by
          have hq_eq : q = m / p ^ k :=
            Nat.eq_div_of_mul_eq_right (pow_ne_zero k hp.ne_zero) hmq.symm
          rw [hq_eq]
          exact Nat.not_dvd_ordCompl hp hm0
        have hcop : Nat.Coprime (p ^ k) q :=
          (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left k
        have hq_lt : q < m := by
          have hpk_gt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
          calc
            q = 1 * q := (one_mul q).symm
            _ < p ^ k * q := Nat.mul_lt_mul_of_pos_right hpk_gt (Nat.pos_of_ne_zero hq0)
            _ = m := hmq.symm
        obtain ⟨b₁, hb₁⟩ := (hPPure p hp k hk1 b).mp
          ⟨a ^ q, by rw [← pow_mul, mul_comm, ← hmq]; exact ha⟩
        obtain ⟨b₂, hb₂⟩ := ih q hq_lt b
          ⟨a ^ (p ^ k), by rw [← pow_mul, ← hmq]; exact ha⟩
        have hbez : (Nat.gcd (p ^ k) q : ℤ) =
            (p ^ k : ℕ) * Nat.gcdA (p ^ k) q + (q : ℕ) * Nat.gcdB (p ^ k) q :=
          Nat.gcd_eq_gcd_ab (p ^ k) q
        rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
        let u : ℤ := Nat.gcdA (p ^ k) q
        let v : ℤ := Nat.gcdB (p ^ k) q
        have hcomm12 : Commute (b₁ ^ v) (b₂ ^ u) := by
          unfold Commute SemiconjBy
          exact IsMulCommutative.is_comm.comm _ _
        refine ⟨b₁ ^ v * b₂ ^ u, ?_⟩
        calc
          (b₁ ^ v * b₂ ^ u) ^ m = (b₁ ^ v) ^ (p ^ k * q) * (b₂ ^ u) ^ (p ^ k * q) := by
            rw [hcomm12.mul_pow, hmq]
          _ = (b₁ ^ (p ^ k)) ^ (v * (q : ℤ)) * (b₂ ^ q) ^ (u * (p ^ k : ℕ)) := by
            rw [← zpow_natCast (b₁ ^ v), ← zpow_mul, ← zpow_natCast b₁, ← zpow_mul,
              ← zpow_natCast (b₂ ^ u), ← zpow_mul, ← zpow_natCast b₂, ← zpow_mul]
            congr 2 <;> push_cast <;> ring
          _ = b ^ ((p ^ k : ℕ) * u + (q : ℕ) * v) := by
            rw [hb₁, hb₂, ← zpow_add]
            congr 1
            ring
          _ = b := by
            have huv : (p ^ k : ℕ) * u + (q : ℕ) * v = 1 := hbez.symm
            rw [huv, zpow_one]
    intro n b
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨b', hb'⟩ ↦ ⟨(b' : A), by exact_mod_cast hb'⟩⟩
    rcases le_or_gt 0 n with hn | hn
    · lift n to ℕ using hn
      rw [zpow_natCast] at ha
      obtain ⟨b', hb'⟩ := hNat n b ⟨a, ha⟩
      exact ⟨b', by simpa using hb'⟩
    · have hpos : 0 < (-n).toNat := by omega
      have hcast : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
      have ha' : (a⁻¹) ^ (-n).toNat = (b : A) := by
        rw [← zpow_natCast, hcast, zpow_neg, inv_zpow, inv_inv, ha]
      obtain ⟨b', hb'⟩ := hNat (-n).toNat b ⟨a⁻¹, ha'⟩
      refine ⟨b'⁻¹, ?_⟩
      calc
        (b'⁻¹) ^ n = (b'⁻¹) ^ (-((-n).toNat : ℤ)) := by rw [hcast, neg_neg]
        _ = ((b'⁻¹) ^ ((-n).toNat : ℤ))⁻¹ := zpow_neg (b'⁻¹) ((-n).toNat : ℤ)
        _ = b' ^ (-n).toNat := by rw [inv_zpow, inv_inv, zpow_natCast]
        _ = b := hb'

/-- When every finite-order element of `A` lies in `Z(A)`, purity of `Z(A)` is equivalent to
isolatedness of `Z(A)` (Section 1 of `arXiv:2308.06837`). -/
theorem isPure_center_iff_isIsolated {A : Type*} [Group A]
    (htors : ∀ a : A, IsOfFinOrder a → a ∈ Subgroup.center A) :
    IsPure (Subgroup.center A) ↔ IsIsolated (Subgroup.center A) := by
  refine ⟨fun hPure n hn a han ↦ ?_, fun hIso n z ↦ ?_⟩
  · obtain ⟨⟨c, hc⟩, hcn⟩ := (hPure n ⟨a ^ n, han⟩).mp ⟨a, rfl⟩
    have hcn' : c ^ n = a ^ n := congrArg Subtype.val hcn
    have hcomm : Commute a c := Subgroup.mem_center_iff.mp hc a
    have hpow1 : (a * c⁻¹) ^ n = 1 := by
      rw [hcomm.inv_right.mul_zpow, inv_zpow, hcn', mul_inv_cancel]
    have hfin : IsOfFinOrder (a * c⁻¹) := by
      rcases lt_trichotomy n 0 with hneg | rfl | hpos
      · refine isOfFinOrder_iff_pow_eq_one.mpr ⟨(-n).toNat, by omega, ?_⟩
        have hcast : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
        rw [← zpow_natCast, hcast, zpow_neg, hpow1, inv_one]
      · exact (hn rfl).elim
      · refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n.toNat, by omega, ?_⟩
        have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
        rw [← zpow_natCast, hcast, hpow1]
    have hac : a * c⁻¹ ∈ Subgroup.center A := htors _ hfin
    simpa using mul_mem hac hc
  · refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨z', hz'⟩ ↦ ⟨(z' : A), by exact_mod_cast hz'⟩⟩
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [zpow_zero] at ha
      exact ⟨1, Subtype.ext (by simpa using ha)⟩
    · have haZ : a ∈ Subgroup.center A := hIso n hn a (ha ▸ z.2)
      exact ⟨⟨a, haZ⟩, Subtype.ext ha⟩

/-! ### 3. Commuting Subgroup Products and Infinite Decomposability -/

/-- A family `K : Fin n → Subgroup H` of subgroups decomposes `H` into a product of `n` pairwise
commuting subgroups if distinct factors commute elementwise and their join is `⊤`. -/
def IsCommutingSubgroupProduct {H : Type*} [Group H] (n : ℕ) (K : Fin n → Subgroup H) : Prop :=
  (∀ i j : Fin n, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, Commute x y) ∧ (⨆ i, K i) = ⊤

theorem isCommutingSubgroupProduct_iff {H : Type*} [Group H] {n : ℕ} {K : Fin n → Subgroup H} :
    IsCommutingSubgroupProduct n K ↔
      (∀ i j : Fin n, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, Commute x y) ∧ (⨆ i, K i) = ⊤ :=
  Iff.rfl

/-- Every factor in a commuting subgroup product is normal in `H`. -/
theorem IsCommutingSubgroupProduct.normal {H : Type*} [Group H] {n : ℕ}
    {K : Fin n → Subgroup H} (hK : IsCommutingSubgroupProduct n K) (i : Fin n) :
    (K i).Normal where
  conj_mem x hx g := by
    have hgTop : g ∈ (⨆ j, K j : Subgroup H) := by rw [hK.2]; trivial
    have hg : g ∈ Subgroup.closure (⋃ j, (K j : Set H)) := by
      rw [Subgroup.closure_iUnion]
      simpa only [Subgroup.closure_eq] using hgTop
    suffices ∀ g ∈ Subgroup.closure (⋃ j, (K j : Set H)),
        ∀ x ∈ K i, g * x * g⁻¹ ∈ K i ∧ g⁻¹ * x * g ∈ K i from (this g hg x hx).1
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem y hy =>
      intro x hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
      by_cases hij : i = j
      · subst hij
        exact ⟨mul_mem (mul_mem hj hx) (inv_mem hj), mul_mem (mul_mem (inv_mem hj) hx) hj⟩
      · have hc : Commute y x := hK.1 j i (Ne.symm hij) y hj x hx
        refine ⟨?_, ?_⟩
        · rw [hc.eq, mul_assoc, mul_inv_cancel, mul_one]
          exact hx
        · rw [mul_assoc, ← hc.eq, inv_mul_cancel_left]
          exact hx
    | one =>
      intro x hx
      exact ⟨by simpa using hx, by simpa using hx⟩
    | mul a b _ _ iha ihb =>
      intro x hx
      refine ⟨?_, ?_⟩
      · have heq : a * b * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹ := by group
        rw [heq]
        exact (iha _ (ihb x hx).1).1
      · have heq : (a * b)⁻¹ * x * (a * b) = b⁻¹ * (a⁻¹ * x * a) * b := by group
        rw [heq]
        exact (ihb _ (iha x hx).2).2
    | inv a _ iha =>
      intro x hx
      simpa using ⟨(iha x hx).2, (iha x hx).1⟩

/-- A group `H` is *infinitely decomposable* if for every `n ≥ 1` it decomposes into a product of
`n` pairwise commuting noncentral subgroups (Section 1 of `arXiv:2308.06837`). -/
def IsInfinitelyDecomposable (H : Type*) [Group H] : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ K : Fin n → Subgroup H,
    IsCommutingSubgroupProduct n K ∧ ∀ i, ¬ (K i ≤ Subgroup.center H)

theorem isInfinitelyDecomposable_iff {H : Type*} [Group H] :
    IsInfinitelyDecomposable H ↔
      ∀ n : ℕ, 1 ≤ n → ∃ K : Fin n → Subgroup H,
        IsCommutingSubgroupProduct n K ∧ ∀ i, ¬ (K i ≤ Subgroup.center H) :=
  Iff.rfl

/-- The subset `{h ∈ H | h ^ (p ^ k) = 1 ∧ [h, b] = 1}` appearing in the main theorem of
`arXiv:2308.06837`. -/
def centralPowEscapeSet (H : Type*) [Group H] (p k : ℕ) (b : H) : Set H :=
  {h : H | h ^ (p ^ k) = 1 ∧ Commute h b}

@[simp]
theorem mem_centralPowEscapeSet {H : Type*} [Group H] {p k : ℕ} {b x : H} :
    x ∈ centralPowEscapeSet H p k b ↔ x ^ (p ^ k) = 1 ∧ Commute x b :=
  Iff.rfl

/-- A subgroup `A` of a group `H` is a *direct factor* of `H` if there exists a complementary
subgroup `B` commuting elementwise with `A` such that `A ⊓ B = ⊥` and `A ⊔ B = ⊤`. -/
def IsDirectFactor {H : Type*} [Group H] (A : Subgroup H) : Prop :=
  ∃ B : Subgroup H, (∀ a ∈ A, ∀ b ∈ B, Commute a b) ∧ A ⊓ B = ⊥ ∧ A ⊔ B = ⊤

theorem isDirectFactor_iff {H : Type*} [Group H] {A : Subgroup H} :
    IsDirectFactor A ↔
      ∃ B : Subgroup H, (∀ a ∈ A, ∀ b ∈ B, Commute a b) ∧ A ⊓ B = ⊥ ∧ A ⊔ B = ⊤ :=
  Iff.rfl

/-- A direct factor `A` of `H` with complement `B` induces a group isomorphism `H ≃* A × B`
mapping `a ∈ A` to `(a, 1)`. -/
noncomputable def mulEquivProdOfDirectFactor {H : Type*} [Group H] {A B : Subgroup H}
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b) (hinf : A ⊓ B = ⊥) (hsup : A ⊔ B = ⊤) :
    H ≃* A × B := by
  let mulHom : A × B →* H :=
    { toFun := fun p ↦ (p.1 : H) * (p.2 : H)
      map_one' := by simp
      map_mul' := fun p q ↦ by
        change ((p.1 * q.1 : A) : H) * ((p.2 * q.2 : B) : H) =
          ((p.1 : H) * (p.2 : H)) * ((q.1 : H) * (q.2 : H))
        simp only [Subgroup.coe_mul]
        have hc : Commute (p.2 : H) (q.1 : H) := (hcomm q.1 q.1.2 p.2 p.2.2).symm
        calc
          (p.1 : H) * q.1 * (p.2 * q.2) = (p.1 : H) * (q.1 * p.2) * q.2 := by group
          _ = (p.1 : H) * (p.2 * q.1) * q.2 := by rw [hc.eq]
          _ = (p.1 : H) * p.2 * (q.1 * q.2) := by group }
  have hbij : Function.Bijective mulHom := by
    refine ⟨?_, ?_⟩
    · intro p q hpq
      have h1 : ((p.1⁻¹ * q.1 : A) : H) = ((p.2 * q.2⁻¹ : B) : H) := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        have h : (p.1 : H) * (p.2 : H) = (q.1 : H) * (q.2 : H) := hpq
        calc
          (p.1 : H)⁻¹ * (q.1 : H) = (p.1 : H)⁻¹ * ((q.1 : H) * (q.2 : H)) * (q.2 : H)⁻¹ := by group
          _ = (p.1 : H)⁻¹ * ((p.1 : H) * (p.2 : H)) * (q.2 : H)⁻¹ := by rw [h]
          _ = (p.2 : H) * (q.2 : H)⁻¹ := by group
      have hmem : ((p.1⁻¹ * q.1 : A) : H) ∈ A ⊓ B :=
        ⟨(p.1⁻¹ * q.1).2, h1 ▸ (p.2 * q.2⁻¹).2⟩
      rw [hinf, Subgroup.mem_bot] at hmem
      have ha : p.1 = q.1 := by
        have h' : (p.1 : H)⁻¹ * (q.1 : H) = 1 := by simpa using hmem
        exact Subtype.ext (inv_mul_eq_one.mp h')
      have hb : p.2 = q.2 := by
        have h' : (p.2 : H) * (q.2 : H)⁻¹ = 1 := by simpa [h1] using hmem
        exact Subtype.ext (mul_inv_eq_one.mp h')
      exact Prod.ext ha hb
    · intro x
      have hmem : x ∈ A ⊔ B := hsup ▸ trivial
      have hAB : (A ⊔ B : Subgroup H) = Subgroup.closure ((A : Set H) ∪ (B : Set H)) := by
        rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]
      rw [hAB] at hmem
      suffices ∃ a : A, ∃ b : B, (a : H) * (b : H) = x by
        obtain ⟨a, b, hab⟩ := this
        exact ⟨(a, b), hab⟩
      induction hmem using Subgroup.closure_induction with
      | mem y hy =>
        rcases hy with hyA | hyB
        · exact ⟨⟨y, hyA⟩, 1, by simp⟩
        · exact ⟨1, ⟨y, hyB⟩, by simp⟩
      | one => exact ⟨1, 1, by simp⟩
      | mul u v _ _ ihu ihv =>
        obtain ⟨a₁, b₁, h₁⟩ := ihu
        obtain ⟨a₂, b₂, h₂⟩ := ihv
        refine ⟨a₁ * a₂, b₁ * b₂, ?_⟩
        have hc : Commute (b₁ : H) (a₂ : H) := (hcomm a₂ a₂.2 b₁ b₁.2).symm
        calc
          ((a₁ * a₂ : A) : H) * ((b₁ * b₂ : B) : H) = (a₁ : H) * (a₂ * b₁) * b₂ := by
            simp only [Subgroup.coe_mul]; group
          _ = (a₁ : H) * (b₁ * a₂) * b₂ := by rw [hc.eq]
          _ = ((a₁ : H) * b₁) * ((a₂ : H) * b₂) := by group
          _ = u * v := by rw [h₁, h₂]
      | inv u _ ihu =>
        obtain ⟨a, b, h⟩ := ihu
        refine ⟨a⁻¹, b⁻¹, ?_⟩
        have hc : Commute (a : H)⁻¹ (b : H)⁻¹ := (hcomm a a.2 b b.2).inv_left.inv_right
        calc
          ((a⁻¹ : A) : H) * ((b⁻¹ : B) : H) = (a : H)⁻¹ * (b : H)⁻¹ := rfl
          _ = (b : H)⁻¹ * (a : H)⁻¹ := hc.eq
          _ = ((a : H) * (b : H))⁻¹ := (mul_inv_rev _ _).symm
          _ = u⁻¹ := by rw [h]
  exact (MulEquiv.ofBijective mulHom hbij).symm

@[simp]
theorem mulEquivProdOfDirectFactor_symm_apply {H : Type*} [Group H] {A B : Subgroup H}
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b) (hinf : A ⊓ B = ⊥) (hsup : A ⊔ B = ⊤)
    (p : A × B) :
    (mulEquivProdOfDirectFactor hcomm hinf hsup).symm p = (p.1 : H) * (p.2 : H) := by
  unfold mulEquivProdOfDirectFactor
  rfl

@[simp]
theorem mulEquivProdOfDirectFactor_apply_left {H : Type*} [Group H] {A B : Subgroup H}
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b) (hinf : A ⊓ B = ⊥) (hsup : A ⊔ B = ⊤) (a : A) :
    mulEquivProdOfDirectFactor hcomm hinf hsup (a : H) = (a, 1) := by
  apply (mulEquivProdOfDirectFactor hcomm hinf hsup).symm.injective
  simp

@[simp]
theorem mulEquivProdOfDirectFactor_apply_right {H : Type*} [Group H] {A B : Subgroup H}
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b) (hinf : A ⊓ B = ⊥) (hsup : A ⊔ B = ⊤) (b : B) :
    mulEquivProdOfDirectFactor hcomm hinf hsup (b : H) = (1, b) := by
  apply (mulEquivProdOfDirectFactor hcomm hinf hsup).symm.injective
  simp

/-- A central subgroup `A ≤ Z(H)` is a direct factor of `H` if and only if there exists a
retraction `r : H →* A` restricting to the identity on `A`. -/
theorem isDirectFactor_iff_exists_retraction {H : Type*} [Group H] {A : Subgroup H}
    (hA : A ≤ Subgroup.center H) :
    IsDirectFactor A ↔ ∃ r : H →* A, ∀ a : A, r (a : H) = a := by
  refine ⟨fun ⟨B, hcomm, hinf, hsup⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · let e := mulEquivProdOfDirectFactor hcomm hinf hsup
    refine ⟨(MonoidHom.fst A B).comp (e : H →* A × B), fun a ↦ ?_⟩
    simp [e]
  · refine ⟨r.ker, fun a ha b _ ↦ (Subgroup.mem_center_iff.mp (hA ha) b).symm, ?_, ?_⟩
    · ext x
      simp only [Subgroup.mem_inf, MonoidHom.mem_ker, Subgroup.mem_bot]
      refine ⟨fun ⟨hxA, hrx⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨A.one_mem, map_one r⟩⟩
      have := hr ⟨x, hxA⟩
      rw [hrx] at this
      exact congrArg Subtype.val this.symm
    · ext x
      simp only [Subgroup.mem_top, iff_true]
      have hdecomp : x = (r x : H) * ((r x : H)⁻¹ * x) := by group
      rw [hdecomp]
      refine Subgroup.mul_mem_sup (r x).2 ?_
      rw [MonoidHom.mem_ker, map_mul, map_inv, hr (r x), inv_mul_cancel]

end Papers.arxiv_2308_06837

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey R. Chekhlov, Peter V. Danchev, "On
   Abelian Groups Having Isomorphic Proper Strongly Invariant Subgroups", arXiv:2307.16224v1,
   https://arxiv.org/abs/2307.16224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Torsion.DivisionSubgroup
public import PaperLib.GroupTheory.Torsion.PrimaryDecomposition
public import PaperLib.GroupTheory.Torsion.ReducedUlm
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.GroupTheory.PGroup

/-!
# Core Definitions for ISI-Groups, Strongly ISI-Groups, and Weakly ISI-Groups

This module formalizes the foundational subgroup invariance predicates, socle/hull operators,
simplicity classes, and isomorphism-class group properties introduced in Section 1 and
Subsection 2.3 of Chekhlov and Danchev (`arXiv:2307.16224v1`):

- Fully invariant (`IsFullyInvariant`) and strongly invariant (`IsStronglyInvariant`) additive
  subgroups, together with their relationship to Mathlib's `AddSubgroup.Characteristic`.
- The minimal strongly invariant hull operator `homSubgroup` ($\mathrm{Hom}(F, G)F$) and the
  $A$-socle `aSocle` ($S_A(B)$), together with pure subgroups (`IsPureSubgroup`, characterized
  via `AddSubgroup.divisionSubgroup`) and $q$-pure subgroups (`IsPrimePure`).
- Simplicity predicates `IsFISimple`, `IsCSimple`, `IsSISimple`, and strong irreducibility
  `IsStronglyIrreducible` (s-irreducible torsion-free groups).
- Group classes `IsIFI`, `IsIC`, `IsStronglyIFI`, `IsStronglyIC`, `IsISI`, `IsStronglyISI`, and
  `IsWeaklyISI`, together with their implication hierarchy, invariance under additive group
  isomorphisms, direct-sum intersection decompositions, and the non-existence of weakly ISI-groups.

## Main declarations

- `IsFullyInvariant`, `IsStronglyInvariant`, `homSubgroup`, `aSocle`, `IsPureSubgroup`,
  `IsPrimePure`: subgroup invariance predicates and hull operators.
- `IsFISimple`, `IsCSimple`, `IsSISimple`, `IsStronglyIrreducible`, `IsMixed`: simplicity and
  structure predicates on additive commutative groups.
- `IsIFI`, `IsIC`, `IsStronglyIFI`, `IsStronglyIC`, `IsISI`, `IsStronglyISI`, `IsWeaklyISI`:
  the seven group classes studied in the paper.
- `IsStronglyInvariant.isFullyInvariant`, `IsFullyInvariant.characteristic`, `IsIC.isIFI`,
  `IsIFI.isISI`, `IsStronglyIC.isStronglyIFI`, `IsStronglyIC.isIC`, `IsStronglyIFI.isIFI`,
  `IsStronglyISI.isISI`, `IsSISimple.isStronglyISI`: implication hierarchy.
- `eq_top_of_isStronglyInvariant_of_nonempty_addEquiv`, `not_isWeaklyISI`: Subsection 2.3
  theorem showing every strongly invariant subgroup isomorphic to the whole group coincides
  with the whole group.

## Source correspondence

- `main.tex` (`arXiv:2307.16224v1`):
  - Section 1 (pp. 1–3): `IsFullyInvariant`, `IsStronglyInvariant`, `homSubgroup`, `aSocle`,
    `IsPureSubgroup`, `IsPrimePure`, `IsFISimple`, `IsCSimple`, `IsSISimple`
  - Section 1, Definition 1: `IsIFI`
  - Section 1, Definition 2: `IsIC`, `IsIC.isIFI`
  - Section 1, Definition 3: `IsStronglyIFI`
  - Section 1, Definition 4: `IsStronglyIC`, `IsStronglyIC.isStronglyIFI`, `IsStronglyIC.isIC`
  - Section 1, Definition 5: `IsISI`, `IsIFI.isISI`
  - Section 1, Definition 6: `IsStronglyISI`, `IsStronglyISI.isISI`, `IsSISimple.isStronglyISI`
  - Subsection 2.1 (s-irreducibility definition): `IsStronglyIrreducible`
  - Subsection 2.3 (weakly ISI-groups): `IsWeaklyISI`,
    `eq_top_of_isStronglyInvariant_of_nonempty_addEquiv`, `not_isWeaklyISI`

## Formalization Notes

None.
-/

open scoped DirectSum Pointwise

public section

namespace Papers.arxiv_2307_16224

open PaperLib

section SubgroupInvariance

variable {G : Type*} [AddCommGroup G]

/-- An additive subgroup $F \le G$ is *fully invariant* (an fi-subgroup) if $\phi(F) \subseteq F$
for every additive endomorphism $\phi : G \to^+ G$. -/
@[expose] def IsFullyInvariant (F : AddSubgroup G) : Prop :=
  ∀ φ : G →+ G, F.map φ ≤ F

/-- Definitional characterization of `IsFullyInvariant`. -/
lemma isFullyInvariant_def (F : AddSubgroup G) :
    IsFullyInvariant F ↔ ∀ φ : G →+ G, F.map φ ≤ F :=
  Iff.rfl

/-- Elementwise characterization of `IsFullyInvariant`. -/
theorem isFullyInvariant_iff (F : AddSubgroup G) :
    IsFullyInvariant F ↔ ∀ (φ : G →+ G) {x : G}, x ∈ F → φ x ∈ F := by
  refine ⟨fun h φ x hx ↦ h φ (AddSubgroup.mem_map_of_mem φ hx), fun h φ y hy ↦ ?_⟩
  rcases AddSubgroup.mem_map.mp hy with ⟨x, hx, rfl⟩
  exact h φ hx

/-- An additive subgroup $S \le G$ is *strongly invariant* (an si-subgroup) if
$\psi(S) \subseteq S$ for every additive homomorphism $\psi : S \to^+ G$. -/
@[expose] def IsStronglyInvariant (S : AddSubgroup G) : Prop :=
  ∀ ψ : S →+ G, ψ.range ≤ S

/-- Definitional characterization of `IsStronglyInvariant`. -/
lemma isStronglyInvariant_def (S : AddSubgroup G) :
    IsStronglyInvariant S ↔ ∀ ψ : S →+ G, ψ.range ≤ S :=
  Iff.rfl

/-- Elementwise characterization of `IsStronglyInvariant`. -/
theorem isStronglyInvariant_iff (S : AddSubgroup G) :
    IsStronglyInvariant S ↔ ∀ (ψ : S →+ G) (x : S), ψ x ∈ S := by
  refine ⟨fun h ψ x ↦ h ψ ⟨x, rfl⟩, fun h ψ y hy ↦ ?_⟩
  rcases hy with ⟨x, rfl⟩
  exact h ψ x

/-- Every strongly invariant subgroup is fully invariant. -/
theorem IsStronglyInvariant.isFullyInvariant {S : AddSubgroup G} (hS : IsStronglyInvariant S) :
    IsFullyInvariant S := by
  rw [isFullyInvariant_iff]
  intro φ x hx
  exact (isStronglyInvariant_iff S).mp hS (φ.comp S.subtype) ⟨x, hx⟩

/-- Every fully invariant subgroup is characteristic. -/
theorem IsFullyInvariant.characteristic {F : AddSubgroup G} (hF : IsFullyInvariant F) :
    F.Characteristic :=
  AddSubgroup.characteristic_iff_map_le.mpr fun ϕ ↦ hF ϕ.toAddMonoidHom

/-- Every strongly invariant subgroup is characteristic. -/
theorem IsStronglyInvariant.characteristic {S : AddSubgroup G} (hS : IsStronglyInvariant S) :
    S.Characteristic :=
  hS.isFullyInvariant.characteristic

/-- The bottom subgroup `⊥` is strongly invariant. -/
theorem isStronglyInvariant_bot : IsStronglyInvariant (⊥ : AddSubgroup G) := by
  rw [isStronglyInvariant_iff]
  intro ψ ⟨x, hx⟩
  rw [AddSubgroup.mem_bot] at hx
  subst hx
  have h0 : (⟨0, (⊥ : AddSubgroup G).zero_mem⟩ : (⊥ : AddSubgroup G)) = 0 := rfl
  rw [h0, map_zero]
  exact (⊥ : AddSubgroup G).zero_mem

/-- The top subgroup `⊤` is strongly invariant. -/
theorem isStronglyInvariant_top : IsStronglyInvariant (⊤ : AddSubgroup G) := fun _ _ _ ↦ trivial

/-- The bottom subgroup `⊥` is fully invariant. -/
theorem isFullyInvariant_bot : IsFullyInvariant (⊥ : AddSubgroup G) :=
  isStronglyInvariant_bot.isFullyInvariant

/-- The top subgroup `⊤` is fully invariant. -/
theorem isFullyInvariant_top : IsFullyInvariant (⊤ : AddSubgroup G) :=
  isStronglyInvariant_top.isFullyInvariant

/-- The subgroup $\mathrm{Hom}(F, G)F = \sum_{\varphi \in \mathrm{Hom}(F, G)} \varphi(F)$ generated
by all homomorphic images of $F$ in $G$. -/
@[expose] def homSubgroup (F : AddSubgroup G) : AddSubgroup G :=
  ⨆ φ : F →+ G, φ.range

/-- Definitional formula for `homSubgroup`. -/
lemma homSubgroup_def (F : AddSubgroup G) :
    homSubgroup F = ⨆ φ : F →+ G, φ.range :=
  rfl

/-- Every subgroup $F \le G$ is contained in `homSubgroup F`. -/
theorem le_homSubgroup (F : AddSubgroup G) : F ≤ homSubgroup F := by
  intro x hx
  exact AddSubgroup.mem_iSup_of_mem F.subtype ⟨⟨x, hx⟩, rfl⟩

/-- Helper subgroup of elements of `S` whose image under `ψ : S →+ G` lies in `S`. -/
private def invDomSubgroup (S : AddSubgroup G) (ψ : S →+ G) : AddSubgroup G where
  carrier := {x : G | ∃ hx : x ∈ S, ψ ⟨x, hx⟩ ∈ S}
  zero_mem' := ⟨S.zero_mem, by
    have h0 : (⟨0, S.zero_mem⟩ : S) = 0 := rfl
    rw [h0, map_zero]
    exact S.zero_mem⟩
  add_mem' {a b} ha hb := by
    rcases ha with ⟨haS, haψ⟩
    rcases hb with ⟨hbS, hbψ⟩
    refine ⟨S.add_mem haS hbS, ?_⟩
    have hsub : (⟨a + b, S.add_mem haS hbS⟩ : S) = ⟨a, haS⟩ + ⟨b, hbS⟩ := rfl
    rw [hsub, map_add]
    exact S.add_mem haψ hbψ
  neg_mem' {a} ha := by
    rcases ha with ⟨haS, haψ⟩
    refine ⟨S.neg_mem haS, ?_⟩
    have hsub : (⟨-a, S.neg_mem haS⟩ : S) = -⟨a, haS⟩ := rfl
    rw [hsub, map_neg]
    exact S.neg_mem haψ

/-- `homSubgroup F` is always a strongly invariant subgroup of $G$. -/
theorem isStronglyInvariant_homSubgroup (F : AddSubgroup G) :
    IsStronglyInvariant (homSubgroup F) := by
  rw [isStronglyInvariant_iff]
  intro ψ ⟨x, hx⟩
  have hle : homSubgroup F ≤ invDomSubgroup (homSubgroup F) ψ := by
    refine iSup_le fun φ _ ⟨z, hz_eq⟩ ↦ ?_
    subst hz_eq
    have hz : φ z ∈ homSubgroup F := AddSubgroup.mem_iSup_of_mem φ ⟨z, rfl⟩
    let θ : F →+ G := ψ.comp (φ.codRestrict (homSubgroup F) fun w ↦
      AddSubgroup.mem_iSup_of_mem φ ⟨w, rfl⟩)
    exact ⟨hz, AddSubgroup.mem_iSup_of_mem θ ⟨z, rfl⟩⟩
  exact (hle hx).2

/-- A subgroup $S \le G$ is strongly invariant if and only if `homSubgroup S = S`. -/
theorem isStronglyInvariant_iff_homSubgroup_eq (S : AddSubgroup G) :
    IsStronglyInvariant S ↔ homSubgroup S = S := by
  refine ⟨fun hS ↦ le_antisymm ?_ (le_homSubgroup S), fun h ↦ h ▸ isStronglyInvariant_homSubgroup S⟩
  exact iSup_le fun ψ ↦ hS ψ

/-- If `F ≠ ⊥`, then `homSubgroup F ≠ ⊥`. -/
theorem homSubgroup_ne_bot {F : AddSubgroup G} (hF : F ≠ ⊥) : homSubgroup F ≠ ⊥ :=
  fun h ↦ hF (eq_bot_iff.mpr (h ▸ le_homSubgroup F))

/-- The $A$-socle $S_A(B) = \sum_{f \in \mathrm{Hom}(A, B)} \mathrm{im}(f)$ of $B$. -/
@[expose] def aSocle (A B : Type*) [AddCommGroup A] [AddCommGroup B] : AddSubgroup B :=
  ⨆ f : A →+ B, f.range

/-- Definitional formula for `aSocle`. -/
lemma aSocle_def (A B : Type*) [AddCommGroup A] [AddCommGroup B] :
    aSocle A B = ⨆ f : A →+ B, f.range :=
  rfl

/-- `aSocle A B` is a strongly invariant subgroup of $B$. -/
theorem isStronglyInvariant_aSocle (A B : Type*) [AddCommGroup A] [AddCommGroup B] :
    IsStronglyInvariant (aSocle A B) := by
  rw [isStronglyInvariant_iff]
  intro ψ ⟨x, hx⟩
  have hle : aSocle A B ≤ invDomSubgroup (aSocle A B) ψ := by
    refine iSup_le fun f _ ⟨a, ha_eq⟩ ↦ ?_
    subst ha_eq
    have ha : f a ∈ aSocle A B := AddSubgroup.mem_iSup_of_mem f ⟨a, rfl⟩
    let θ : A →+ B := ψ.comp (f.codRestrict (aSocle A B) fun w ↦
      AddSubgroup.mem_iSup_of_mem f ⟨w, rfl⟩)
    exact ⟨ha, AddSubgroup.mem_iSup_of_mem θ ⟨a, rfl⟩⟩
  exact (hle hx).2

/-- If $S \le G$ is strongly invariant and $H \le G$ is isomorphic to $S$, then $H \le S$. -/
theorem le_of_isStronglyInvariant_of_nonempty_addEquiv {S H : AddSubgroup G}
    (hS : IsStronglyInvariant S) (heq : Nonempty (S ≃+ H)) : H ≤ S := by
  obtain ⟨e⟩ := heq
  intro x hx
  have hmem : (H.subtype.comp e.toAddMonoidHom) (e.symm ⟨x, hx⟩) ∈ S :=
    (isStronglyInvariant_iff S).mp hS (H.subtype.comp e.toAddMonoidHom) (e.symm ⟨x, hx⟩)
  simpa using hmem

/-- Transport of `IsStronglyInvariant` along an additive group equivalence. -/
theorem IsStronglyInvariant.map_addEquiv {H : Type*} [AddCommGroup H] (e : G ≃+ H)
    {S : AddSubgroup G} (hS : IsStronglyInvariant S) :
    IsStronglyInvariant (S.map e.toAddMonoidHom) := by
  rw [isStronglyInvariant_iff]
  intro ψ ⟨y, hy⟩
  rcases AddSubgroup.mem_map.mp hy with ⟨x, hx, rfl⟩
  let eS : S ≃+ S.map e.toAddMonoidHom := e.addSubgroupMap S
  let ψ' : S →+ G := e.symm.toAddMonoidHom.comp (ψ.comp eS.toAddMonoidHom)
  have hmem : ψ' ⟨x, hx⟩ ∈ S := (isStronglyInvariant_iff S).mp hS ψ' ⟨x, hx⟩
  refine AddSubgroup.mem_map.mpr ⟨ψ' ⟨x, hx⟩, hmem, ?_⟩
  have happly : eS ⟨x, hx⟩ = ⟨e.toAddMonoidHom x, AddSubgroup.mem_map_of_mem _ hx⟩ := rfl
  simp only [ψ', AddMonoidHom.comp_apply, happly, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply]

/-- Transport of `IsFullyInvariant` along an additive group equivalence. -/
theorem IsFullyInvariant.map_addEquiv {H : Type*} [AddCommGroup H] (e : G ≃+ H)
    {F : AddSubgroup G} (hF : IsFullyInvariant F) :
    IsFullyInvariant (F.map e.toAddMonoidHom) := by
  rw [isFullyInvariant_iff]
  intro φ y hy
  rcases AddSubgroup.mem_map.mp hy with ⟨x, hx, rfl⟩
  let φ' : G →+ G := e.symm.toAddMonoidHom.comp (φ.comp e.toAddMonoidHom)
  have hmem : φ' x ∈ F := (isFullyInvariant_iff F).mp hF φ' hx
  refine AddSubgroup.mem_map.mpr ⟨φ' x, hmem, ?_⟩
  simp [φ']

/-- An additive subgroup $H \le G$ is *pure* if $nG \cap H = nH$ for every positive integer $n$,
i.e., whenever $n \cdot g \in H$ for $n \ge 1$ and $g \in G$, there exists $h \in H$ with
$n \cdot h = n \cdot g$. -/
@[expose] def IsPureSubgroup (H : AddSubgroup G) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ g : G, n • g ∈ H → ∃ h ∈ H, n • h = n • g

/-- For a torsion-free group $G$, $H \le G$ is pure if and only if its division closure
`AddSubgroup.divisionSubgroup H` equals $H$. -/
theorem isPureSubgroup_iff_divisionSubgroup_eq [hG : IsAddTorsionFree G] (H : AddSubgroup G) :
    IsPureSubgroup H ↔ AddSubgroup.divisionSubgroup H = H := by
  constructor
  · intro hpure
    refine le_antisymm (fun g hg ↦ ?_) (AddSubgroup.le_divisionSubgroup H)
    rcases (AddSubgroup.mem_divisionSubgroup_iff).mp hg with ⟨n, hn, hng⟩
    rcases hpure n hn g hng with ⟨h, hh, hnh⟩
    have heq : h = g :=
      hG.eq_of_nsmul_eq_nsmul_of_addCommute hn.ne' (AddCommute.all h g) hnh
    exact heq ▸ hh
  · intro hdiv n hn g hng
    have hg : g ∈ AddSubgroup.divisionSubgroup H :=
      (AddSubgroup.mem_divisionSubgroup_iff).mpr ⟨n, hn, hng⟩
    rw [hdiv] at hg
    exact ⟨g, hg, rfl⟩

/-- For a prime $p$, an additive subgroup $H \le G$ is *$p$-pure* if whenever $p \cdot g \in H$,
there exists $h \in H$ with $p \cdot h = p \cdot g$. -/
@[expose] def IsPrimePure (p : ℕ) (H : AddSubgroup G) : Prop :=
  ∀ g : G, p • g ∈ H → ∃ h ∈ H, p • h = p • g

/-- In a torsion-free group $G$, $H$ is $p$-pure iff $p \cdot g \in H \implies g \in H$. -/
theorem isPrimePure_iff_of_isAddTorsionFree [hG : IsAddTorsionFree G] {p : ℕ} (hp : p ≠ 0)
    (H : AddSubgroup G) :
    IsPrimePure p H ↔ ∀ g : G, p • g ∈ H → g ∈ H := by
  refine ⟨fun h g hpg ↦ ?_, fun h g hpg ↦ ⟨g, h g hpg, rfl⟩⟩
  rcases h g hpg with ⟨x, hx, hpx⟩
  have heq : x = g :=
    hG.eq_of_nsmul_eq_nsmul_of_addCommute hp (AddCommute.all x g) hpx
  exact heq ▸ hx

/-- Every pure subgroup is $p$-pure for every prime $p$. -/
theorem IsPureSubgroup.isPrimePure {H : AddSubgroup G} (hH : IsPureSubgroup H) {p : ℕ}
    (hp : p.Prime) : IsPrimePure p H :=
  fun g hpg ↦ hH p hp.pos g hpg

/-- In a torsion-free group $G$, if $H$ is $p$-pure in $G$ for every prime $p$, then $H$ is pure
in $G$. -/
theorem isPureSubgroup_of_forall_isPrimePure [hG : IsAddTorsionFree G] {H : AddSubgroup G}
    (h : ∀ p : ℕ, p.Prime → IsPrimePure p H) : IsPureSubgroup H := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro g hng
    rcases eq_or_ne n 1 with rfl | hn1
    · exact ⟨g, by simpa using hng, rfl⟩
    · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hn1
      rcases hpdvd with ⟨m, rfl⟩
      have hm_pos : 0 < m := Nat.pos_of_mul_pos_left hn
      have hm_lt : m < p * m := lt_mul_of_one_lt_left hm_pos hp.one_lt
      have hpmg : p • (m • g) ∈ H := by
        rw [← mul_nsmul']
        exact hng
      have hmg : m • g ∈ H :=
        (isPrimePure_iff_of_isAddTorsionFree hp.ne_zero H).mp (h p hp) (m • g) hpmg
      rcases ih m hm_lt hm_pos g hmg with ⟨x, hx, hmx⟩
      refine ⟨x, hx, ?_⟩
      rw [mul_nsmul', hmx, ← mul_nsmul']

end SubgroupInvariance

section ClassicalFullyInvariantSubgroups

variable (G : Type*) [AddCommGroup G]

/-- The $n$-th multiple subgroup $nG = \{n \cdot g \mid g \in G\}$ of $G$. -/
@[expose] def nsmulSubgroup (n : ℕ) : AddSubgroup G :=
  (nsmulAddMonoidHom n : G →+ G).range

/-- Membership in `nsmulSubgroup G n`. -/
@[simp, grind =]
theorem mem_nsmulSubgroup_iff (n : ℕ) (x : G) :
    x ∈ nsmulSubgroup G n ↔ ∃ g : G, n • g = x :=
  Iff.rfl

/-- For every $n \in \mathbb{N}$, $nG$ is a fully invariant subgroup of $G$. -/
theorem isFullyInvariant_nsmulSubgroup (n : ℕ) : IsFullyInvariant (nsmulSubgroup G n) := by
  rw [isFullyInvariant_iff]
  rintro φ _ ⟨g, rfl⟩
  exact ⟨φ g, by simp [map_nsmul]⟩

/-- The $n$-torsion socle $G[n] = \{g \in G \mid n \cdot g = 0\}$ of $G$. -/
@[expose] def nsmulKerSubgroup (n : ℕ) : AddSubgroup G :=
  (nsmulAddMonoidHom n : G →+ G).ker

/-- Membership in `nsmulKerSubgroup G n`. -/
@[simp, grind =]
theorem mem_nsmulKerSubgroup_iff (n : ℕ) (x : G) :
    x ∈ nsmulKerSubgroup G n ↔ n • x = 0 :=
  Iff.rfl

/-- For every $n \in \mathbb{N}$, $G[n]$ is a fully invariant subgroup of $G$. -/
theorem isFullyInvariant_nsmulKerSubgroup (n : ℕ) : IsFullyInvariant (nsmulKerSubgroup G n) := by
  rw [isFullyInvariant_iff]
  intro φ x hx
  simp only [mem_nsmulKerSubgroup_iff] at hx ⊢
  rw [← map_nsmul, hx, map_zero]

/-- For every prime $p$, the $p$-socle `AddCommGroup.pSocle G p` is fully invariant in $G$. -/
theorem isFullyInvariant_pSocle (p : ℕ) : IsFullyInvariant (AddCommGroup.pSocle G p) :=
  isFullyInvariant_nsmulKerSubgroup G p

/-- The torsion subgroup `AddCommGroup.torsion G` is fully invariant in $G$. -/
theorem isFullyInvariant_torsion : IsFullyInvariant (AddCommGroup.torsion G) := by
  rw [isFullyInvariant_iff]
  intro φ x hx
  exact φ.isOfFinAddOrder hx

/-- The maximal divisible subgroup `AddCommGroup.maxDivisibleSubgroup G` is fully invariant
in $G$. -/
theorem isFullyInvariant_maxDivisibleSubgroup :
    IsFullyInvariant (AddCommGroup.maxDivisibleSubgroup G) := by
  rw [isFullyInvariant_iff]
  intro φ x hx
  have : AddCommGroup.IsDivisible ((AddCommGroup.maxDivisibleSubgroup G).map φ) :=
    AddCommGroup.instIsDivisibleMap (AddCommGroup.maxDivisibleSubgroup G) φ
  exact AddCommGroup.le_maxDivisibleSubgroup _ inferInstance (AddSubgroup.mem_map_of_mem φ hx)

end ClassicalFullyInvariantSubgroups

section GroupClasses

variable (G : Type*) [AddCommGroup G]

/-- A non-zero group $G$ has *only trivial fully invariant subgroups* (is *fi-simple*) if
`⊥` and `⊤` are its only fully invariant subgroups. -/
@[expose] def IsFISimple : Prop :=
  Nontrivial G ∧ ∀ F : AddSubgroup G, IsFullyInvariant F → F = ⊥ ∨ F = ⊤

/-- A non-zero group $G$ has *only trivial characteristic subgroups* (is *c-simple*) if
`⊥` and `⊤` are its only characteristic subgroups. -/
@[expose] def IsCSimple : Prop :=
  Nontrivial G ∧ ∀ F : AddSubgroup G, F.Characteristic → F = ⊥ ∨ F = ⊤

/-- A non-zero group $G$ has *only trivial strongly invariant subgroups* (is *si-simple*) if
`⊥` and `⊤` are its only strongly invariant subgroups. -/
@[expose] def IsSISimple : Prop :=
  Nontrivial G ∧ ∀ S : AddSubgroup G, IsStronglyInvariant S → S = ⊥ ∨ S = ⊤

/-- A non-zero torsion-free group $G$ is *strongly irreducible* (or *s-irreducible*) if it has no
proper non-zero pure strongly invariant subgroups. -/
@[expose] def IsStronglyIrreducible : Prop :=
  Nontrivial G ∧ IsAddTorsionFree G ∧
    ∀ S : AddSubgroup G, IsPureSubgroup S → IsStronglyInvariant S → S = ⊥ ∨ S = ⊤

/-- A group $G$ is *mixed* if it is neither a torsion group nor a torsion-free group. -/
@[expose] def IsMixed : Prop :=
  ¬ IsAddTorsion G ∧ ¬ IsAddTorsionFree G

/-- Definition 1: A non-zero group $G$ is an *IFI-group* if either it has only trivial fully
invariant subgroups, or all its non-trivial (proper non-zero) fully invariant subgroups are
isomorphic. -/
@[expose] def IsIFI : Prop :=
  Nontrivial G ∧ ∀ F₁ F₂ : AddSubgroup G,
    IsFullyInvariant F₁ → F₁ ≠ ⊥ → F₁ ≠ ⊤ →
    IsFullyInvariant F₂ → F₂ ≠ ⊥ → F₂ ≠ ⊤ →
    Nonempty (F₁ ≃+ F₂)

/-- Definition 2: A non-zero group $G$ is an *IC-group* if either it has only trivial
characteristic subgroups, or all its non-trivial characteristic subgroups are isomorphic. -/
@[expose] def IsIC : Prop :=
  Nontrivial G ∧ ∀ F₁ F₂ : AddSubgroup G,
    F₁.Characteristic → F₁ ≠ ⊥ → F₁ ≠ ⊤ →
    F₂.Characteristic → F₂ ≠ ⊥ → F₂ ≠ ⊤ →
    Nonempty (F₁ ≃+ F₂)

/-- Definition 3: A non-zero group $G$ is a *strongly IFI-group* if either it has only trivial
fully invariant subgroups, or all its non-zero fully invariant subgroups are isomorphic. -/
@[expose] def IsStronglyIFI : Prop :=
  Nontrivial G ∧ ∀ F₁ F₂ : AddSubgroup G,
    IsFullyInvariant F₁ → F₁ ≠ ⊥ →
    IsFullyInvariant F₂ → F₂ ≠ ⊥ →
    Nonempty (F₁ ≃+ F₂)

/-- Definition 4: A non-zero group $G$ is a *strongly IC-group* if either it has only trivial
characteristic subgroups, or all its non-zero characteristic subgroups are isomorphic. -/
@[expose] def IsStronglyIC : Prop :=
  Nontrivial G ∧ ∀ F₁ F₂ : AddSubgroup G,
    F₁.Characteristic → F₁ ≠ ⊥ →
    F₂.Characteristic → F₂ ≠ ⊥ →
    Nonempty (F₁ ≃+ F₂)

/-- Definition 5: A non-zero group $G$ is an *ISI-group* if either it has only trivial strongly
invariant subgroups, or all its non-trivial (proper non-zero) strongly invariant subgroups are
isomorphic. -/
@[expose] def IsISI : Prop :=
  Nontrivial G ∧ ∀ S₁ S₂ : AddSubgroup G,
    IsStronglyInvariant S₁ → S₁ ≠ ⊥ → S₁ ≠ ⊤ →
    IsStronglyInvariant S₂ → S₂ ≠ ⊥ → S₂ ≠ ⊤ →
    Nonempty (S₁ ≃+ S₂)

/-- Definition 6: A non-zero group $G$ is a *strongly ISI-group* if either it has only trivial
strongly invariant subgroups, or all its non-zero strongly invariant subgroups are isomorphic. -/
@[expose] def IsStronglyISI : Prop :=
  Nontrivial G ∧ ∀ S₁ S₂ : AddSubgroup G,
    IsStronglyInvariant S₁ → S₁ ≠ ⊥ →
    IsStronglyInvariant S₂ → S₂ ≠ ⊥ →
    Nonempty (S₁ ≃+ S₂)

/-- Subsection 2.3: A group $G$ is a *weakly ISI-group* if it has a proper strongly invariant
subgroup $S \ne \top$ isomorphic to $G$. -/
@[expose] def IsWeaklyISI : Prop :=
  ∃ S : AddSubgroup G, IsStronglyInvariant S ∧ S ≠ ⊤ ∧ Nonempty (S ≃+ G)

variable {G}

/-- Every c-simple group is fi-simple. -/
theorem IsCSimple.isFISimple (h : IsCSimple G) : IsFISimple G :=
  ⟨h.1, fun F hF ↦ h.2 F hF.characteristic⟩

/-- Every fi-simple group is si-simple. -/
theorem IsFISimple.isSISimple (h : IsFISimple G) : IsSISimple G :=
  ⟨h.1, fun S hS ↦ h.2 S hS.isFullyInvariant⟩

/-- Every si-simple torsion-free group is s-irreducible. -/
theorem IsSISimple.isStronglyIrreducible [IsAddTorsionFree G] (h : IsSISimple G) :
    IsStronglyIrreducible G :=
  ⟨h.1, ‹_›, fun S _ hS ↦ h.2 S hS⟩

/-- Every IC-group is an IFI-group (Section 1, note after Definition 2). -/
theorem IsIC.isIFI (h : IsIC G) : IsIFI G :=
  ⟨h.1, fun F₁ F₂ hF₁ h1b h1t hF₂ h2b h2t ↦
    h.2 F₁ F₂ hF₁.characteristic h1b h1t hF₂.characteristic h2b h2t⟩

/-- Every IFI-group is an ISI-group (Section 1, note after Definition 6). -/
theorem IsIFI.isISI (h : IsIFI G) : IsISI G :=
  ⟨h.1, fun S₁ S₂ hS₁ h1b h1t hS₂ h2b h2t ↦
    h.2 S₁ S₂ hS₁.isFullyInvariant h1b h1t hS₂.isFullyInvariant h2b h2t⟩

/-- Every strongly IC-group is a strongly IFI-group (Section 1, note after Definition 4). -/
theorem IsStronglyIC.isStronglyIFI (h : IsStronglyIC G) : IsStronglyIFI G :=
  ⟨h.1, fun F₁ F₂ hF₁ h1b hF₂ h2b ↦ h.2 F₁ F₂ hF₁.characteristic h1b hF₂.characteristic h2b⟩

/-- Every strongly IC-group is an IC-group (Section 1, note after Definition 4). -/
theorem IsStronglyIC.isIC (h : IsStronglyIC G) : IsIC G :=
  ⟨h.1, fun F₁ F₂ hF₁ h1b _ hF₂ h2b _ ↦ h.2 F₁ F₂ hF₁ h1b hF₂ h2b⟩

/-- Every strongly IFI-group is an IFI-group. -/
theorem IsStronglyIFI.isIFI (h : IsStronglyIFI G) : IsIFI G :=
  ⟨h.1, fun F₁ F₂ hF₁ h1b _ hF₂ h2b _ ↦ h.2 F₁ F₂ hF₁ h1b hF₂ h2b⟩

/-- Every strongly IFI-group is a strongly ISI-group. -/
theorem IsStronglyIFI.isStronglyISI (h : IsStronglyIFI G) : IsStronglyISI G :=
  ⟨h.1, fun S₁ S₂ hS₁ h1b hS₂ h2b ↦ h.2 S₁ S₂ hS₁.isFullyInvariant h1b hS₂.isFullyInvariant h2b⟩

/-- Every strongly ISI-group is an ISI-group. -/
theorem IsStronglyISI.isISI (h : IsStronglyISI G) : IsISI G :=
  ⟨h.1, fun S₁ S₂ hS₁ h1b _ hS₂ h2b _ ↦ h.2 S₁ S₂ hS₁ h1b hS₂ h2b⟩

/-- Every si-simple group is a strongly ISI-group. -/
theorem IsSISimple.isStronglyISI (h : IsSISimple G) : IsStronglyISI G := by
  refine ⟨h.1, fun S₁ S₂ hS₁ h1b hS₂ h2b ↦ ?_⟩
  rcases h.2 S₁ hS₁ with rfl | rfl
  · exact absurd rfl h1b
  · rcases h.2 S₂ hS₂ with rfl | rfl
    · exact absurd rfl h2b
    · exact ⟨AddEquiv.refl _⟩

/-- Every si-simple group is an ISI-group. -/
theorem IsSISimple.isISI (h : IsSISimple G) : IsISI G :=
  h.isStronglyISI.isISI

/-- Subsection 2.3: Any strongly invariant subgroup $S \le G$ isomorphic to $G$ coincides
with $G$. -/
theorem eq_top_of_isStronglyInvariant_of_nonempty_addEquiv {S : AddSubgroup G}
    (hS : IsStronglyInvariant S) (heq : Nonempty (S ≃+ G)) : S = ⊤ := by
  obtain ⟨e⟩ := heq
  rw [eq_top_iff]
  intro g _
  have hmem : e.toAddMonoidHom (e.symm g) ∈ S :=
    (isStronglyInvariant_iff S).mp hS e.toAddMonoidHom (e.symm g)
  simpa using hmem

/-- Subsection 2.3: No additive commutative group is a weakly ISI-group. -/
theorem not_isWeaklyISI : ¬ IsWeaklyISI G := by
  rintro ⟨S, hS, hne, heq⟩
  exact hne (eq_top_of_isStronglyInvariant_of_nonempty_addEquiv hS heq)

private lemma nontrivial_of_addEquiv {H : Type*} [AddCommGroup H] (e : G ≃+ H)
    (hG : Nontrivial G) : Nontrivial H := by
  obtain ⟨x, y, hxy⟩ := hG
  exact ⟨⟨e x, e y, e.injective.ne hxy⟩⟩

/-- Transport of `IsISI` along an additive group equivalence. -/
theorem IsISI.congr {H : Type*} [AddCommGroup H] (e : G ≃+ H) (hG : IsISI G) : IsISI H := by
  refine ⟨nontrivial_of_addEquiv e hG.1, fun S₁ S₂ hS₁ h1b h1t hS₂ h2b h2t ↦ ?_⟩
  let T₁ := S₁.map e.symm.toAddMonoidHom
  let T₂ := S₂.map e.symm.toAddMonoidHom
  have hT₁ : IsStronglyInvariant T₁ := hS₁.map_addEquiv e.symm
  have hT₂ : IsStronglyInvariant T₂ := hS₂.map_addEquiv e.symm
  have hT1b : T₁ ≠ ⊥ := fun h ↦ h1b (by
    have := congrArg (AddSubgroup.map e.toAddMonoidHom) h
    simpa [T₁, AddSubgroup.map_map] using this)
  have hT1t : T₁ ≠ ⊤ := fun h ↦ h1t (by
    have := congrArg (AddSubgroup.map e.toAddMonoidHom) h
    simpa [T₁, AddSubgroup.map_map,
      AddSubgroup.map_top_of_surjective e.toAddMonoidHom e.surjective] using this)
  have hT2b : T₂ ≠ ⊥ := fun h ↦ h2b (by
    have := congrArg (AddSubgroup.map e.toAddMonoidHom) h
    simpa [T₂, AddSubgroup.map_map] using this)
  have hT2t : T₂ ≠ ⊤ := fun h ↦ h2t (by
    have := congrArg (AddSubgroup.map e.toAddMonoidHom) h
    simpa [T₂, AddSubgroup.map_map,
      AddSubgroup.map_top_of_surjective e.toAddMonoidHom e.surjective] using this)
  obtain ⟨f⟩ := hG.2 T₁ T₂ hT₁ hT1b hT1t hT₂ hT2b hT2t
  exact ⟨(e.symm.addSubgroupMap S₁).trans (f.trans (e.symm.addSubgroupMap S₂).symm)⟩

/-- Transport of `IsSISimple` along an additive group equivalence. -/
theorem IsSISimple.congr {H : Type*} [AddCommGroup H] (e : G ≃+ H) (hG : IsSISimple G) :
    IsSISimple H := by
  refine ⟨nontrivial_of_addEquiv e hG.1, fun S hS ↦ ?_⟩
  rcases hG.2 (S.map e.symm.toAddMonoidHom) (hS.map_addEquiv e.symm) with h | h
  · left
    have := congrArg (AddSubgroup.map e.toAddMonoidHom) h
    simpa [AddSubgroup.map_map] using this
  · right
    have := congrArg (AddSubgroup.map e.toAddMonoidHom) h
    simpa [AddSubgroup.map_map,
      AddSubgroup.map_top_of_surjective e.toAddMonoidHom e.surjective] using this

/-- Transport of `IsStronglyIrreducible` along an additive group equivalence. -/
theorem IsStronglyIrreducible.congr {H : Type*} [AddCommGroup H] (e : G ≃+ H)
    (hG : IsStronglyIrreducible G) : IsStronglyIrreducible H := by
  have htf : IsAddTorsionFree H :=
    { eq_of_nsmul_eq_nsmul_of_addCommute := fun n hn a b _ hab ↦
        e.symm.injective (hG.2.1.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
          (by simpa [map_nsmul] using congrArg e.symm hab)) }
  refine ⟨nontrivial_of_addEquiv e hG.1, htf, fun S hpure hS ↦ ?_⟩
  have hpure' : IsPureSubgroup (S.map e.symm.toAddMonoidHom) := by
    intro n hn g hng
    rcases AddSubgroup.mem_map.mp hng with ⟨x, hx, hxe⟩
    have hx' : n • e g ∈ S := by
      have : e (e.symm.toAddMonoidHom x) = e (n • g) := congrArg e hxe
      rw [AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply, map_nsmul] at this
      exact this ▸ hx
    rcases hpure n hn (e g) hx' with ⟨y, hy, hny⟩
    refine ⟨e.symm y, AddSubgroup.mem_map_of_mem _ hy, ?_⟩
    have hy' : e.symm (n • y) = e.symm (n • e g) := congrArg e.symm hny
    simpa [map_nsmul] using hy'
  rcases hG.2.2 (S.map e.symm.toAddMonoidHom) hpure' (hS.map_addEquiv e.symm) with h | h
  · left
    have := congrArg (AddSubgroup.map e.toAddMonoidHom) h
    simpa [AddSubgroup.map_map] using this
  · right
    have := congrArg (AddSubgroup.map e.toAddMonoidHom) h
    simpa [AddSubgroup.map_map,
      AddSubgroup.map_top_of_surjective e.toAddMonoidHom e.surjective] using this

end GroupClasses

section DirectSumSplitting

variable {G : Type*} [AddCommGroup G]

/-- Canonical additive equivalence $A \times B \simeq^+ G$ from a direct-sum decomposition
`IsCompl A B` of additive subgroups of an additive commutative group. -/
@[expose]
noncomputable def addProdEquivOfIsCompl {A B : AddSubgroup G} (hAB : IsCompl A B) : A × B ≃+ G where
  toFun p := (p.1 : G) + (p.2 : G)
  invFun g :=
    let p := AddSubgroup.mem_sup.mp (hAB.sup_eq_top ▸ trivial : g ∈ A ⊔ B)
    (⟨p.choose, p.choose_spec.1⟩, ⟨p.choose_spec.2.choose, p.choose_spec.2.choose_spec.1⟩)
  left_inv p := by
    dsimp only
    generalize_proofs hmem
    have hsum : hmem.choose + hmem.choose_spec.2.choose = (p.1 : G) + (p.2 : G) :=
      hmem.choose_spec.2.choose_spec.2
    have hdiff : hmem.choose - (p.1 : G) = (p.2 : G) - hmem.choose_spec.2.choose :=
      sub_eq_sub_iff_add_eq_add.mpr (by rw [hsum, add_comm])
    have hmemA : hmem.choose - (p.1 : G) ∈ A := A.sub_mem hmem.choose_spec.1 p.1.2
    have hmemB : hmem.choose - (p.1 : G) ∈ B :=
      hdiff ▸ B.sub_mem p.2.2 hmem.choose_spec.2.choose_spec.1
    have h0 : hmem.choose - (p.1 : G) = 0 :=
      AddSubgroup.mem_bot.mp (hAB.disjoint.le_bot ⟨hmemA, hmemB⟩)
    have h1 : hmem.choose = (p.1 : G) := sub_eq_zero.mp h0
    have h2 : hmem.choose_spec.2.choose = (p.2 : G) := by
      have hsum' : (p.1 : G) + hmem.choose_spec.2.choose = (p.1 : G) + (p.2 : G) := by
        calc (p.1 : G) + hmem.choose_spec.2.choose = hmem.choose + hmem.choose_spec.2.choose :=
              congrArg (· + hmem.choose_spec.2.choose) h1.symm
          _ = (p.1 : G) + (p.2 : G) := hsum
      exact add_left_cancel hsum'
    ext
    · exact h1
    · exact h2
  right_inv g := by
    dsimp only
    generalize_proofs hmem
    exact hmem.choose_spec.2.choose_spec.2
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add]
    abel

/-- Evaluation of `addProdEquivOfIsCompl hAB`. -/
@[simp]
theorem addProdEquivOfIsCompl_apply {A B : AddSubgroup G} (hAB : IsCompl A B) (p : A × B) :
    addProdEquivOfIsCompl hAB p = (p.1 : G) + (p.2 : G) :=
  rfl

/-- In a binary direct-sum decomposition $G = A \oplus B$ (`IsCompl A B`), every fully invariant
subgroup $H \le G$ decomposes as $H = (H \sqcap A) \sqcup (H \sqcap B)$. -/
theorem eq_sup_inf_of_isFullyInvariant {A B H : AddSubgroup G} (hAB : IsCompl A B)
    (hH : IsFullyInvariant H) :
    H = (H ⊓ A) ⊔ (H ⊓ B) := by
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  intro x hx
  have hmem : x ∈ A ⊔ B := hAB.sup_eq_top ▸ trivial
  rcases AddSubgroup.mem_sup.mp hmem with ⟨a, ha, b, hb, rfl⟩
  let e : A × B ≃+ G := addProdEquivOfIsCompl hAB
  let pA : G →+ G := A.subtype.comp ((AddMonoidHom.fst A B).comp e.symm.toAddMonoidHom)
  let pB : G →+ G := B.subtype.comp ((AddMonoidHom.snd A B).comp e.symm.toAddMonoidHom)
  have heq : e (⟨a, ha⟩, ⟨b, hb⟩) = a + b := rfl
  have hpa : pA (a + b) = a := by
    rw [← heq]
    simp [pA]
  have hpb : pB (a + b) = b := by
    rw [← heq]
    simp [pB]
  have haH : a ∈ H := hpa ▸ (isFullyInvariant_iff H).mp hH pA hx
  have hbH : b ∈ H := hpb ▸ (isFullyInvariant_iff H).mp hH pB hx
  exact AddSubgroup.mem_sup.mpr ⟨a, ⟨haH, ha⟩, b, ⟨hbH, hb⟩, rfl⟩

/-- In an indexed direct sum $G = \bigoplus_{i \in \iota} A_i$, every fully invariant subgroup
$H \le G$ equals the supremum of its coordinate intersections $H \sqcap \mathrm{range}(\iota_i)$. -/
theorem eq_iSup_inf_of_of_isFullyInvariant {ι : Type*} [DecidableEq ι]
    {A : ι → Type*} [∀ i, AddCommGroup (A i)]
    {H : AddSubgroup (⨁ i, A i)} (hH : IsFullyInvariant H) :
    H = ⨆ i : ι, H ⊓ (DirectSum.of A i).range := by
  classical
  refine le_antisymm ?_ (iSup_le fun _ ↦ inf_le_left)
  intro x hx
  rw [← DFinsupp.sum_single (f := x)]
  refine sum_mem fun i _ ↦ ?_
  let π : (⨁ j, A j) →+ (⨁ j, A j) :=
    (DirectSum.of A i).comp (DirectSum.component ℤ ι A i).toAddMonoidHom
  have hπx : π x = DirectSum.of A i (x i) := rfl
  have hmemH : DirectSum.of A i (x i) ∈ H :=
    hπx ▸ (isFullyInvariant_iff H).mp hH π hx
  have hof : DFinsupp.single i (x i) = DirectSum.of A i (x i) := rfl
  rw [hof]
  exact AddSubgroup.mem_iSup_of_mem i ⟨hmemH, ⟨x i, rfl⟩⟩

end DirectSumSplitting

end Papers.arxiv_2307_16224

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leif Eriksson, Victor Lagerkvist, "A Fast
   Algorithm for Consistency Checking Partially Ordered Time", arXiv:2305.15917,
   https://arxiv.org/abs/2305.15917. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15917.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Extension.Linear

/-!
# Basic Lemmas for Partially Ordered Time (POT)

This module proves the core structural and local-consistency lemmas of Section 3 of Eriksson and
Lagerkvist (`arXiv:2305.15917`):

- `isSatisfiable_of_composePO`: Lemma (`lem:PfyesIyes`, `main.tex:383-389`).
- `exists_totalOrder_composePO_consistent`: Lemma (`lem:IyesTyes`, `main.tex:588-597`).
- `greedyMaxPar_consistent` and `isConsistent_composePO_total_iff`: completeness of 3-consistency
  for `T ∘ f` and uniqueness of the `∥`-maximal solution (`lem:todotfpoly`, `main.tex:556-584`).
- `localConsistentUpdate_spec` and `localConsistentUpdate_isMaxGeneral`: existence and uniqueness
  of the maximally general locally consistent restriction on any subset `s` (`lemma:local`,
  `main.tex:602-612`).
- `threeConsistentClosure` and `fourConsistentClosure`: finite fixed-point local-consistency
  closures and their preservation of consistency and `P`-compatibility.
-/

public section

namespace Papers.arxiv_2305_15917

universe u

/-! ### Lemma `lem:PfyesIyes` (`main.tex:383-389`) -/

/-- **Lemma (`lem:PfyesIyes`, `main.tex:383-389`)**: If `f` is a multi-relational network for a POT
instance `I` and there exists a partial order `P` on `V` such that `P ∘ f` is consistent, then `I`
is satisfiable. -/
public theorem isSatisfiable_of_composePO {V : Type u} (I : PotProblem V) (f : MultiRelNet V)
    (hf : IsMultiRelNetFor I f) (P : PartialOrder V)
    (hcons : IsConsistentMultiRelNet (composePO P f)) : I.IsSatisfiable := by
  rcases hcons with ⟨g, ⟨S, PS, h, hg⟩, hmem⟩
  refine ⟨S, PS, h, fun c hc => ?_⟩
  rw [hg c.lhs c.rhs]
  exact hf c hc (composePO_le P f c.lhs c.rhs (hmem c.lhs c.rhs))

/-- Multi-relational network form of Lemma `lem:PfyesIyes`: consistency of `P ∘ f` implies
consistency of `f`. -/
public theorem isConsistentMultiRelNet_of_composePO {V : Type u} (f : MultiRelNet V)
    (P : PartialOrder V) (hcons : IsConsistentMultiRelNet (composePO P f)) :
    IsConsistentMultiRelNet f :=
  hcons.mono (composePO_le P f)

/-! ### Lemma `lem:IyesTyes` (`main.tex:588-597`) -/

/-- A consistent relational network `g` respects a partial order `P` iff `P.lt x y` forbids
`g x y = .gt` (equivalently `g ⪯ P ∘ f` when `g ⪯ f`). -/
public theorem mem_composePO_of_no_gt {V : Type u} {P : PartialOrder V} {f : MultiRelNet V}
    {g : RelNet V} (hg : IsConsistentRelNet g) (hmem : ∀ x y, g x y ∈ f x y)
    (hnogt : ∀ x y, P.lt x y → g x y ≠ .gt) (x y : V) :
    g x y ∈ composePO P f x y := by
  have hcons := (isConsistentRelNet_iff g).mp hg
  rw [mem_composePO_iff]
  refine ⟨hmem x y, ?_, ?_, ?_⟩
  · intro hlt
    exact hnogt x y ((inducedRel_eq_lt_iff P x y).mp hlt)
  · intro hgt heq
    have hyx : g y x = .gt := by rw [hcons.2.1 x y, heq]; rfl
    exact hnogt y x ((inducedRel_eq_gt_iff P x y).mp hgt) hyx
  · intro heq
    rw [(inducedRel_eq_eq_iff P x y).mp heq]
    exact hcons.1 y

/-- **Lemma (`lem:IyesTyes`, `main.tex:588-597`)**: If `f` is a consistent multi-relational network
on `V`, then there exists a total order `T` on `V` such that `T ∘ f` is consistent. -/
public theorem exists_totalOrder_composePO_consistent {V : Type u} (f : MultiRelNet V)
    (hcons : IsConsistentMultiRelNet f) :
    ∃ T : LinearOrder V, IsConsistentMultiRelNet (composePO T.toPartialOrder f) := by
  classical
  rcases hcons with ⟨g, hg, hmem⟩
  rcases hg with ⟨S, PS, h, hgh⟩
  let r₀ : V → V → Prop := fun x y => x = y ∨ PS.lt (h x) (h y)
  have hr₀_po : IsPartialOrder V r₀ :=
    { refl := fun x => Or.inl rfl
      trans := fun x y z hxy hyz => by
        let _ : PartialOrder S := PS
        rcases hxy with rfl | h1
        · exact hyz
        · rcases hyz with rfl | h2
          · exact Or.inr h1
          · exact Or.inr (lt_trans h1 h2)
      antisymm := fun x y hxy hyx => by
        let _ : PartialOrder S := PS
        rcases hxy with rfl | h1
        · rfl
        · rcases hyx with rfl | h2
          · rfl
          · exact absurd (lt_trans h1 h2) (lt_irrefl _) }
  let _ := hr₀_po
  obtain ⟨s, hs_lin, hr₀_le⟩ := extend_partialOrder r₀
  let _ := hs_lin
  let T : LinearOrder V :=
    { le := s
      lt := fun x y => s x y ∧ ¬ s y x
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_refl := fun x => hs_lin.refl x
      le_trans := fun x y z h1 h2 => hs_lin.trans x y z h1 h2
      le_antisymm := fun x y h1 h2 => hs_lin.antisymm x y h1 h2
      le_total := fun x y => hs_lin.total x y
      toDecidableLE := Classical.decRel s }
  refine ⟨T, g, ⟨S, PS, h, hgh⟩, fun x y => ?_⟩
  refine mem_composePO_of_no_gt ⟨S, PS, h, hgh⟩ hmem (fun a b hab hgt => ?_) x y
  rw [← hgh, inducedRel_eq_gt_iff] at hgt
  have hba : s b a := hr₀_le b a (Or.inr hgt)
  exact hab.2 hba

/-- Problem-level corollary of Lemma `lem:IyesTyes`. -/
public theorem exists_totalOrder_of_satisfiable {V : Type u} (I : PotProblem V)
    (f : MultiRelNet V)
    (hf_eq : ∀ g : RelNet V, IsConsistentRelNet g → IsRelNetFor I g → ∀ x y, g x y ∈ f x y)
    (hsat : I.IsSatisfiable) :
    ∃ T : LinearOrder V, IsConsistentMultiRelNet (composePO T.toPartialOrder f) := by
  rcases hsat with ⟨S, P, h, hI⟩
  let g : RelNet V := fun x y => inducedRel P (h x) (h y)
  have hg : IsConsistentRelNet g := ⟨S, P, h, fun _ _ => rfl⟩
  have hmem : ∀ x y, g x y ∈ f x y := hf_eq g hg (fun c hc => hI c hc)
  exact exists_totalOrder_composePO_consistent f ⟨g, hg, hmem⟩

/-! ### 3-Consistency and Lemma `lem:todotfpoly` (`main.tex:556-584`) -/

/-- A multi-relational network `f` is *3-consistent* if it is locally consistent over every
3-element subset `{a, b, c} ⊆ V`. -/
@[expose]
public def IsThreeConsistent {V : Type u} (f : MultiRelNet V) : Prop :=
  ∀ a b c : V, IsLocallyConsistent f {a, b, c}

/-- A multi-relational network `f` is *4-consistent* if it is locally consistent over every
4-element subset `{a, b, c, d} ⊆ V`. -/
@[expose]
public def IsFourConsistent {V : Type u} (f : MultiRelNet V) : Prop :=
  ∀ a b c d : V, IsLocallyConsistent f {a, b, c, d}

/-- 4-consistency implies 3-consistency (take `d = c`). -/
public theorem IsFourConsistent.isThreeConsistent {V : Type u} {f : MultiRelNet V}
    (h4 : IsFourConsistent f) : IsThreeConsistent f := by
  intro a b c
  have h := h4 a b c c
  have hset : ({a, b, c, c} : Set V) = {a, b, c} := by
    ext x; simp
  rwa [hset] at h

/-- In a 3-consistent multi-relational network `f`, every entry is symmetric under `PotRel.inv`. -/
public theorem IsThreeConsistent.mem_swap_iff {V : Type u} {f : MultiRelNet V}
    (h3 : IsThreeConsistent f) (x y : V) (r : PotRel) :
    r.inv ∈ f y x ↔ r ∈ f x y := by
  have hloc := h3 x y y
  have hx : x ∈ ({x, y, y} : Set V) := by simp
  have hy : y ∈ ({x, y, y} : Set V) := by simp
  constructor
  · intro hr
    rw [hloc y hy x hx r.inv] at hr
    rcases hr with ⟨g, hg, hmem, hgyx⟩
    have hgc := (isConsistentRelNet_iff g).mp hg
    have hgxy : g ⟨x, hx⟩ ⟨y, hy⟩ = r := by
      have := hgc.2.1 ⟨x, hx⟩ ⟨y, hy⟩
      rw [hgyx] at this
      have := congrArg PotRel.inv this
      simpa using this.symm
    exact hgxy ▸ hmem ⟨x, hx⟩ ⟨y, hy⟩
  · intro hr
    rw [hloc x hx y hy r] at hr
    rcases hr with ⟨g, hg, hmem, hgxy⟩
    have hgc := (isConsistentRelNet_iff g).mp hg
    have hgyx : g ⟨y, hy⟩ ⟨x, hx⟩ = r.inv := by
      rw [hgc.2.1 ⟨x, hx⟩ ⟨y, hy⟩, hgxy]
    exact hgyx ▸ hmem ⟨y, hy⟩ ⟨x, hx⟩

/-- In a 3-consistent multi-relational network `f` with nonempty entries, `f x x = {.eq}`. -/
public theorem IsThreeConsistent.self_eq {V : Type u} {f : MultiRelNet V}
    (h3 : IsThreeConsistent f) (hne : ∀ x y, (f x y).Nonempty) (x : V) :
    f x x = {.eq} := by
  ext r
  simp only [Finset.mem_singleton]
  have hloc := h3 x x x
  have hx : x ∈ ({x, x, x} : Set V) := by simp
  constructor
  · intro hr
    rw [hloc x hx x hx r] at hr
    rcases hr with ⟨g, hg, _, hgx⟩
    rw [← hgx]
    exact ((isConsistentRelNet_iff g).mp hg).1 ⟨x, hx⟩
  · rintro rfl
    rcases hne x x with ⟨r, hr⟩
    rw [hloc x hx x hx r] at hr
    rcases hr with ⟨g, hg, hmem, _⟩
    have hgx := ((isConsistentRelNet_iff g).mp hg).1 ⟨x, hx⟩
    exact hgx ▸ hmem ⟨x, hx⟩ ⟨x, hx⟩

/-- In a 3-consistent multi-relational network `f`, if `f x y = {.eq}` then `f x z = f y z`
for every `z`. -/
public theorem IsThreeConsistent.eq_congr_left {V : Type u} {f : MultiRelNet V}
    (h3 : IsThreeConsistent f) {x y : V} (hxy : f x y = {.eq}) (z : V) :
    f x z = f y z := by
  ext r
  have hloc := h3 x y z
  have hx : x ∈ ({x, y, z} : Set V) := by simp
  have hy : y ∈ ({x, y, z} : Set V) := by simp
  have hz : z ∈ ({x, y, z} : Set V) := by simp
  constructor
  · intro hr
    rw [hloc x hx z hz r] at hr
    rcases hr with ⟨g, hg, hmem, hgxz⟩
    have hgc := (isConsistentRelNet_iff g).mp hg
    have hgxy : g ⟨x, hx⟩ ⟨y, hy⟩ = .eq := by
      have := hmem ⟨x, hx⟩ ⟨y, hy⟩
      simpa [hxy] using this
    have hgyx : g ⟨y, hy⟩ ⟨x, hx⟩ = .eq := by rw [hgc.2.1, hgxy]; rfl
    have hgyz : g ⟨y, hy⟩ ⟨z, hz⟩ = r := by
      cases hrz : g ⟨x, hx⟩ ⟨z, hz⟩
      · rw [hrz] at hgxz; subst hgxz
        exact (hgc.2.2 ⟨y, hy⟩ ⟨x, hx⟩ ⟨z, hz⟩ (Or.inr hgyx) (Or.inl hrz)).2 (Or.inr hrz)
      · rw [hrz] at hgxz; subst hgxz
        have hzx : g ⟨z, hz⟩ ⟨x, hx⟩ = .lt := by rw [hgc.2.1, hrz]; rfl
        have hzy : g ⟨z, hz⟩ ⟨y, hy⟩ = .lt :=
          (hgc.2.2 ⟨z, hz⟩ ⟨x, hx⟩ ⟨y, hy⟩ (Or.inl hzx) (Or.inr hgxy)).2 (Or.inl hzx)
        rw [hgc.2.1 ⟨z, hz⟩ ⟨y, hy⟩, hzy]; rfl
      · rw [hrz] at hgxz; subst hgxz
        cases hyz : g ⟨y, hy⟩ ⟨z, hz⟩
        · have := (hgc.2.2 ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ (Or.inr hgxy) (Or.inl hyz)).1
          rw [hrz] at this; rcases this with h | h <;> cases h
        · have hzy : g ⟨z, hz⟩ ⟨y, hy⟩ = .lt := by rw [hgc.2.1, hyz]; rfl
          have hzx := (hgc.2.2 ⟨z, hz⟩ ⟨y, hy⟩ ⟨x, hx⟩ (Or.inl hzy) (Or.inr hgyx)).2 (Or.inl hzy)
          have hxz' : g ⟨x, hx⟩ ⟨z, hz⟩ = .gt := by rw [hgc.2.1 ⟨z, hz⟩ ⟨x, hx⟩, hzx]; rfl
          rw [hxz'] at hrz; cases hrz
        · rfl
        · have := (hgc.2.2 ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ (Or.inr hgxy) (Or.inr hyz)).1
          rw [hrz] at this; rcases this with h | h <;> cases h
      · rw [hrz] at hgxz; subst hgxz
        have h := (hgc.2.2 ⟨y, hy⟩ ⟨x, hx⟩ ⟨z, hz⟩ (Or.inr hgyx) (Or.inr hrz)).1
        rcases h with hlt | heq
        · exfalso
          have hzx : g ⟨z, hz⟩ ⟨x, hx⟩ = .eq := by rw [hgc.2.1, hrz]; rfl
          have hzy := (hgc.2.2 ⟨z, hz⟩ ⟨x, hx⟩ ⟨y, hy⟩ (Or.inr hzx) (Or.inr hgxy)).1
          have hzy_gt : g ⟨z, hz⟩ ⟨y, hy⟩ = .gt := by rw [hgc.2.1 ⟨y, hy⟩ ⟨z, hz⟩, hlt]; rfl
          rw [hzy_gt] at hzy; rcases hzy with h | h <;> cases h
        · exact heq
    exact hgyz ▸ hmem ⟨y, hy⟩ ⟨z, hz⟩
  · intro hr
    rw [hloc y hy z hz r] at hr
    rcases hr with ⟨g, hg, hmem, hgyz⟩
    have hgc := (isConsistentRelNet_iff g).mp hg
    have hgxy : g ⟨x, hx⟩ ⟨y, hy⟩ = .eq := by
      have := hmem ⟨x, hx⟩ ⟨y, hy⟩
      simpa [hxy] using this
    have hgyx : g ⟨y, hy⟩ ⟨x, hx⟩ = .eq := by rw [hgc.2.1, hgxy]; rfl
    have hgxz : g ⟨x, hx⟩ ⟨z, hz⟩ = r := by
      cases hrz : g ⟨y, hy⟩ ⟨z, hz⟩
      · rw [hrz] at hgyz; subst hgyz
        exact (hgc.2.2 ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ (Or.inr hgxy) (Or.inl hrz)).2 (Or.inr hrz)
      · rw [hrz] at hgyz; subst hgyz
        have hzy : g ⟨z, hz⟩ ⟨y, hy⟩ = .lt := by rw [hgc.2.1, hrz]; rfl
        have hzx : g ⟨z, hz⟩ ⟨x, hx⟩ = .lt :=
          (hgc.2.2 ⟨z, hz⟩ ⟨y, hy⟩ ⟨x, hx⟩ (Or.inl hzy) (Or.inr hgyx)).2 (Or.inl hzy)
        rw [hgc.2.1 ⟨z, hz⟩ ⟨x, hx⟩, hzx]; rfl
      · rw [hrz] at hgyz; subst hgyz
        cases hxz : g ⟨x, hx⟩ ⟨z, hz⟩
        · have := (hgc.2.2 ⟨y, hy⟩ ⟨x, hx⟩ ⟨z, hz⟩ (Or.inr hgyx) (Or.inl hxz)).1
          rw [hrz] at this; rcases this with h | h <;> cases h
        · have hzx : g ⟨z, hz⟩ ⟨x, hx⟩ = .lt := by rw [hgc.2.1, hxz]; rfl
          have hzy := (hgc.2.2 ⟨z, hz⟩ ⟨x, hx⟩ ⟨y, hy⟩ (Or.inl hzx) (Or.inr hgxy)).2 (Or.inl hzx)
          have hyz' : g ⟨y, hy⟩ ⟨z, hz⟩ = .gt := by rw [hgc.2.1 ⟨z, hz⟩ ⟨y, hy⟩, hzy]; rfl
          rw [hyz'] at hrz; cases hrz
        · rfl
        · have := (hgc.2.2 ⟨y, hy⟩ ⟨x, hx⟩ ⟨z, hz⟩ (Or.inr hgyx) (Or.inr hxz)).1
          rw [hrz] at this; rcases this with h | h <;> cases h
      · rw [hrz] at hgyz; subst hgyz
        have h := (hgc.2.2 ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ (Or.inr hgxy) (Or.inr hrz)).1
        rcases h with hlt | heq
        · exfalso
          have hzy : g ⟨z, hz⟩ ⟨y, hy⟩ = .eq := by rw [hgc.2.1, hrz]; rfl
          have hzx := (hgc.2.2 ⟨z, hz⟩ ⟨y, hy⟩ ⟨x, hx⟩ (Or.inr hzy) (Or.inr hgyx)).1
          have hzx_gt : g ⟨z, hz⟩ ⟨x, hx⟩ = .gt := by rw [hgc.2.1 ⟨x, hx⟩ ⟨z, hz⟩, hlt]; rfl
          rw [hzx_gt] at hzx; rcases hzx with h | h <;> cases h
        · exact heq
    exact hgxz ▸ hmem ⟨x, hx⟩ ⟨z, hz⟩

/-- Greedy `∥`-maximal relational network for `T ∘ f`: assigns `.eq` iff `f x y = {.eq}`, else
`.par` iff `.par ∈ f x y`, else `.lt` when `x <_T y` and `.gt` when `y <_T x`. -/
public noncomputable def greedyMaxPar {V : Type u} (T : LinearOrder V) (f : MultiRelNet V) :
    RelNet V := fun x y => by
  classical
  exact if f x y = {.eq} then .eq
    else if .par ∈ f x y then .par
    else if T.lt x y then .lt
    else .gt

/-- **Completeness of 3-consistency for `T ∘ f` (Lemma `lem:todotfpoly`, `main.tex:556-584`)**:
If `f = T ∘ f` is 3-consistent and has all entries nonempty, then `greedyMaxPar T f` is a
consistent relational network satisfying `f` and is the unique `∥`-maximal solution of `f`. -/
public theorem greedyMaxPar_consistent {V : Type u} (T : LinearOrder V) (f : MultiRelNet V)
    (hTf : composePO T.toPartialOrder f = f) (h3 : IsThreeConsistent f)
    (hne : ∀ x y, (f x y).Nonempty) :
    IsConsistentRelNet (greedyMaxPar T f) ∧
    (∀ x y, greedyMaxPar T f x y ∈ f x y) ∧
    (∀ g, IsConsistentRelNet g → (∀ x y, g x y ∈ f x y) → IsParLargerEq (greedyMaxPar T f) g) := by
  classical
  have hmem_Tf : ∀ x y r, r ∈ f x y →
      (T.lt x y → r ≠ .gt) ∧ (T.lt y x → r ≠ .lt) ∧ (x = y → r = .eq) := by
    intro x y r hr
    rw [← hTf, mem_composePO_iff] at hr
    refine ⟨fun h => hr.2.1 ((inducedRel_eq_lt_iff T.toPartialOrder x y).mpr h),
      fun h => hr.2.2.1 ((inducedRel_eq_gt_iff T.toPartialOrder x y).mpr h),
      fun h => hr.2.2.2 ((inducedRel_eq_eq_iff T.toPartialOrder x y).mpr h)⟩
  have hmem : ∀ x y, greedyMaxPar T f x y ∈ f x y := by
    intro x y
    unfold greedyMaxPar
    split_ifs with heq hpar hlt
    · simp [heq]
    · exact hpar
    · by_cases hlt_mem : .lt ∈ f x y
      · exact hlt_mem
      · exfalso
        apply heq
        ext t
        simp only [Finset.mem_singleton]
        constructor
        · intro ht
          cases t
          · exact absurd ht hlt_mem
          · exact absurd rfl ((hmem_Tf x y .gt ht).1 hlt)
          · exact absurd ht hpar
          · rfl
        · rintro rfl
          rcases hne x y with ⟨r, hr⟩
          cases r
          · exact absurd hr hlt_mem
          · exact absurd rfl ((hmem_Tf x y .gt hr).1 hlt)
          · exact absurd hr hpar
          · exact hr
    · -- `¬ T.lt x y`, so either `x = y` or `T.lt y x`
      rcases lt_trichotomy x y with hlt' | rfl | hgt'
      · exact absurd hlt' hlt
      · exact absurd (h3.self_eq hne x) heq
      · by_cases hgt_mem : .gt ∈ f x y
        · exact hgt_mem
        · exfalso; apply heq
          ext t; simp only [Finset.mem_singleton]
          constructor
          · intro ht
            cases t
            · exact absurd rfl ((hmem_Tf x y .lt ht).2.1 hgt')
            · exact absurd ht hgt_mem
            · exact absurd ht hpar
            · rfl
          · rintro rfl
            rcases hne x y with ⟨r, hr⟩
            cases r
            · exact absurd rfl ((hmem_Tf x y .lt hr).2.1 hgt')
            · exact absurd hr hgt_mem
            · exact absurd hr hpar
            · exact hr
  have hcons : IsConsistentRelNet (greedyMaxPar T f) := by
    rw [isConsistentRelNet_iff]
    refine ⟨fun x => ?_, fun x y => ?_, fun x y z hxy hyz => ?_⟩
    · simp [greedyMaxPar, h3.self_eq hne x]
    · unfold greedyMaxPar
      have heq_swap : ∀ u v, f u v = {.eq} → f v u = {.eq} := by
        intro u v h
        ext t
        simp only [Finset.mem_singleton]
        constructor
        · intro ht
          have ht' : t.inv ∈ f u v := (h3.mem_swap_iff u v t.inv).mp (by simpa using ht)
          rw [h, Finset.mem_singleton] at ht'
          simpa using congrArg PotRel.inv ht'
        · rintro rfl
          exact (h3.mem_swap_iff u v .eq).mpr (by simp [h])
      have heq_iff : f y x = {.eq} ↔ f x y = {.eq} :=
        ⟨heq_swap y x, heq_swap x y⟩
      have hpar_iff : .par ∈ f y x ↔ .par ∈ f x y := h3.mem_swap_iff x y .par
      by_cases heq : f x y = {.eq}
      · simp [heq, heq_iff.mpr heq]
      · by_cases hpar : .par ∈ f x y
        · simp [heq, (mt heq_iff.mp heq), hpar, hpar_iff.mpr hpar]
        · rcases lt_trichotomy x y with hlt | rfl | hgt
          · have hnlt : ¬ T.lt y x := not_lt_of_gt hlt
            simp [heq, (mt heq_iff.mp heq), hpar, (mt hpar_iff.mp hpar), hlt, hnlt]
          · exact absurd (h3.self_eq hne x) heq
          · have hnlt : ¬ T.lt x y := not_lt_of_gt hgt
            simp [heq, (mt heq_iff.mp heq), hpar, (mt hpar_iff.mp hpar), hgt, hnlt]
    · -- Transitivity of `greedyMaxPar T f`!
      -- Check all 4 combinations of `hxy, hyz ∈ {lt, eq}`.
      have h_eq : ∀ u v, greedyMaxPar T f u v = .eq ↔ f u v = {.eq} := by
        intro u v; unfold greedyMaxPar
        split_ifs <;> simp_all
      have h_lt : ∀ u v, greedyMaxPar T f u v = .lt ↔
          f u v ≠ {.eq} ∧ .par ∉ f u v ∧ T.lt u v := by
        intro u v; unfold greedyMaxPar
        split_ifs <;> simp_all
      rcases hxy with hxy_lt | hxy_eq <;> rcases hyz with hyz_lt | hyz_eq
      · -- Both `<`!
        rw [h_lt] at hxy_lt hyz_lt
        have hxz_T : T.lt x z := lt_trans hxy_lt.2.2 hyz_lt.2.2
        have hpar_xz : .par ∉ f x z := by
          intro hpar
          have hloc := h3 x y z
          have hx : x ∈ ({x, y, z} : Set V) := by simp
          have hy : y ∈ ({x, y, z} : Set V) := by simp
          have hz : z ∈ ({x, y, z} : Set V) := by simp
          rw [hloc x hx z hz .par] at hpar
          rcases hpar with ⟨g, hg, hgm, hgxz⟩
          have hgc := (isConsistentRelNet_iff g).mp hg
          have h_no_par_xy : g ⟨x, hx⟩ ⟨y, hy⟩ ≠ .par := fun h => hxy_lt.2.1 (h ▸ hgm _ _)
          have h_no_par_yz : g ⟨y, hy⟩ ⟨z, hz⟩ ≠ .par := fun h => hyz_lt.2.1 (h ▸ hgm _ _)
          have h_no_gt_xy : g ⟨x, hx⟩ ⟨y, hy⟩ ≠ .gt :=
            (hmem_Tf x y _ (hgm _ _)).1 hxy_lt.2.2
          have h_no_gt_yz : g ⟨y, hy⟩ ⟨z, hz⟩ ≠ .gt :=
            (hmem_Tf y z _ (hgm _ _)).1 hyz_lt.2.2
          have hle_xy : g ⟨x, hx⟩ ⟨y, hy⟩ = .lt ∨ g ⟨x, hx⟩ ⟨y, hy⟩ = .eq := by
            cases hval : g ⟨x, hx⟩ ⟨y, hy⟩
            · exact Or.inl rfl
            · exact absurd hval h_no_gt_xy
            · exact absurd hval h_no_par_xy
            · exact Or.inr rfl
          have hle_yz : g ⟨y, hy⟩ ⟨z, hz⟩ = .lt ∨ g ⟨y, hy⟩ ⟨z, hz⟩ = .eq := by
            cases hval : g ⟨y, hy⟩ ⟨z, hz⟩
            · exact Or.inl rfl
            · exact absurd hval h_no_gt_yz
            · exact absurd hval h_no_par_yz
            · exact Or.inr rfl
          have hle_xz := (hgc.2.2 ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hle_xy hle_yz).1
          rw [hgxz] at hle_xz; rcases hle_xz with h | h <;> cases h
        have hneq_xz : f x z ≠ {.eq} := by
          intro heq_xz
          have hfxz_eq : f x y = f z y := h3.eq_congr_left heq_xz y
          -- `f x y = f z y`: every `r ∈ f x y` has `r ≠ .gt` (since `x <_T y`) and
          -- `r ∈ f z y` has `r ≠ .lt` (since `y <_T z`) and `r ≠ .par`! So `f x y = {.eq}`!
          apply hxy_lt.1
          ext r; simp only [Finset.mem_singleton]
          constructor
          · intro hr
            have hr_zy : r ∈ f z y := hfxz_eq ▸ hr
            cases r
            · exact absurd rfl ((hmem_Tf z y .lt hr_zy).2.1 hyz_lt.2.2)
            · exact absurd rfl ((hmem_Tf x y .gt hr).1 hxy_lt.2.2)
            · exact absurd hr hxy_lt.2.1
            · rfl
          · rintro rfl
            rcases hne x y with ⟨r, hr⟩
            have hr_zy : r ∈ f z y := hfxz_eq ▸ hr
            cases r
            · exact absurd rfl ((hmem_Tf z y .lt hr_zy).2.1 hyz_lt.2.2)
            · exact absurd rfl ((hmem_Tf x y .gt hr).1 hxy_lt.2.2)
            · exact absurd hr hxy_lt.2.1
            · exact hr
        have hlt_xz : greedyMaxPar T f x z = .lt := (h_lt x z).mpr ⟨hneq_xz, hpar_xz, hxz_T⟩
        exact ⟨Or.inl hlt_xz, fun _ => hlt_xz⟩
      · -- `x < y` and `y = z`: `f y z = {.eq}` so `f x z = f x y`!
        rw [h_lt] at hxy_lt
        rw [h_eq] at hyz_eq
        have hzy_eq : f z y = {.eq} := by
          ext r; simp only [Finset.mem_singleton]
          constructor
          · intro hr
            have hr' : r.inv ∈ f y z := (h3.mem_swap_iff y z r.inv).mp (by simpa using hr)
            rw [hyz_eq, Finset.mem_singleton] at hr'
            simpa using congrArg PotRel.inv hr'
          · rintro rfl; exact (h3.mem_swap_iff y z .eq).mpr (by simp [hyz_eq])
        have hfxz : f x z = f x y := by
          have := h3.eq_congr_left hzy_eq x
          ext r
          rw [← h3.mem_swap_iff x z r, this, h3.mem_swap_iff x y r]
        have hlt_xz : T.lt x z := by
          have hlt_mem : .lt ∈ f x y := by
            have := hmem x y; rwa [(h_lt x y).mpr hxy_lt] at this
          have hlt_xz_mem : .lt ∈ f x z := hfxz.symm ▸ hlt_mem
          rcases lt_trichotomy x z with h | rfl | h
          · exact h
          · exfalso
            have := (hmem_Tf x x .lt hlt_xz_mem).2.2 rfl
            cases this
          · exact absurd rfl ((hmem_Tf x z .lt hlt_xz_mem).2.1 h)
        have hres : greedyMaxPar T f x z = .lt :=
          (h_lt x z).mpr ⟨hfxz ▸ hxy_lt.1, hfxz ▸ hxy_lt.2.1, hlt_xz⟩
        exact ⟨Or.inl hres, fun _ => hres⟩
      · -- `x = y` and `y < z`
        rw [h_eq] at hxy_eq
        rw [h_lt] at hyz_lt
        have hfxz : f x z = f y z := h3.eq_congr_left hxy_eq z
        have hlt_xz : T.lt x z := by
          have hlt_mem : .lt ∈ f y z := by
            have := hmem y z; rwa [(h_lt y z).mpr hyz_lt] at this
          have hlt_xz_mem : .lt ∈ f x z := hfxz.symm ▸ hlt_mem
          rcases lt_trichotomy x z with h | rfl | h
          · exact h
          · exfalso
            have := (hmem_Tf x x .lt hlt_xz_mem).2.2 rfl
            cases this
          · exact absurd rfl ((hmem_Tf x z .lt hlt_xz_mem).2.1 h)
        have hres : greedyMaxPar T f x z = .lt :=
          (h_lt x z).mpr ⟨hfxz ▸ hyz_lt.1, hfxz ▸ hyz_lt.2.1, hlt_xz⟩
        exact ⟨Or.inl hres, fun _ => hres⟩
      · -- `x = y` and `y = z`
        rw [h_eq] at hxy_eq hyz_eq
        have hfxz : f x z = {.eq} := (h3.eq_congr_left hxy_eq z).trans hyz_eq
        exact ⟨Or.inr ((h_eq x z).mpr hfxz), fun h => by
          rcases h with h | h
          · rw [(h_eq x y).mpr hxy_eq] at h; cases h
          · rw [(h_eq y z).mpr hyz_eq] at h; cases h⟩
  have hmax : ∀ g, IsConsistentRelNet g → (∀ x y, g x y ∈ f x y) →
      IsParLargerEq (greedyMaxPar T f) g := by
    intro g hg hgm x y
    unfold greedyMaxPar
    refine ⟨fun hpar => ?_, fun hlt => ?_, fun hgt => ?_⟩
    · have hmem_par : .par ∈ f x y := hpar ▸ hgm x y
      have hneq : f x y ≠ {.eq} := fun h => by rw [h] at hmem_par; simp at hmem_par
      simp [hneq, hmem_par]
    · have hmem_lt : .lt ∈ f x y := hlt ▸ hgm x y
      have hneq : f x y ≠ {.eq} := fun h => by rw [h] at hmem_lt; simp at hmem_lt
      have hTlt : T.lt x y := by
        rcases lt_trichotomy x y with h | rfl | h
        · exact h
        · exact absurd ((hmem_Tf x x .lt hmem_lt).2.2 rfl) (by decide)
        · exact absurd rfl ((hmem_Tf x y .lt hmem_lt).2.1 h)
      by_cases hpar : .par ∈ f x y
      · simp [hneq, hpar]
      · simp [hneq, hpar, hTlt]
    · have hmem_gt : .gt ∈ f x y := hgt ▸ hgm x y
      have hneq : f x y ≠ {.eq} := fun h => by rw [h] at hmem_gt; simp at hmem_gt
      have hTnlt : ¬ T.lt x y := fun h => (hmem_Tf x y .gt hmem_gt).1 h rfl
      by_cases hpar : .par ∈ f x y
      · simp [hneq, hpar]
      · simp [hneq, hpar, hTnlt]
  exact ⟨hcons, hmem, hmax⟩

/-! ### Lemma `lemma:local` (`main.tex:602-612`): Maximally General Local Consistency -/

/-- Exact local-consistency projection on a subset `s ⊆ V`: replaces `f(x, y)` for `x, y ∈ s`
by the union of all consistent relational networks `g ⪯ f` over `s`, leaving pairs outside `s`
unchanged (`main.tex:609`). -/
public noncomputable def localConsistentUpdate {V : Type u} (f : MultiRelNet V) (s : Set V) :
    MultiRelNet V := fun x y => by
  classical
  exact if hx : x ∈ s then
      if hy : y ∈ s then
        Finset.univ.filter fun r =>
          ∃ g : RelNet s, IsConsistentRelNet g ∧ (∀ u v : s, g u v ∈ f u.1 v.1) ∧
            g ⟨x, hx⟩ ⟨y, hy⟩ = r
      else f x y
    else f x y

public theorem localConsistentUpdate_le {V : Type u} (f : MultiRelNet V) (s : Set V) :
    leMrn (localConsistentUpdate f s) f := by
  classical
  intro x y r hr
  unfold localConsistentUpdate at hr
  split_ifs at hr with hx hy
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rcases hr with ⟨g, _, hmem, rfl⟩
    exact hmem ⟨x, hx⟩ ⟨y, hy⟩
  · exact hr
  · exact hr

/-- Membership characterization of `localConsistentUpdate` inside `s`. -/
public theorem mem_localConsistentUpdate_of_mem {V : Type u} (f : MultiRelNet V) (s : Set V)
    {x y : V} (hx : x ∈ s) (hy : y ∈ s) (r : PotRel) :
    r ∈ localConsistentUpdate f s x y ↔
      ∃ g : RelNet s, IsConsistentRelNet g ∧ (∀ u v : s, g u v ∈ f u.1 v.1) ∧
        g ⟨x, hx⟩ ⟨y, hy⟩ = r := by
  classical
  simp [localConsistentUpdate, hx, hy]

/-- Outside `s × s`, `localConsistentUpdate` leaves `f` unchanged. -/
public theorem localConsistentUpdate_of_not_mem {V : Type u} (f : MultiRelNet V) (s : Set V)
    {x y : V} (h : ¬ (x ∈ s ∧ y ∈ s)) :
    localConsistentUpdate f s x y = f x y := by
  classical
  unfold localConsistentUpdate
  by_cases hx : x ∈ s
  · have hy : y ∉ s := fun hy' => h ⟨hx, hy'⟩
    simp [hx, hy]
  · simp [hx]

/-- **Lemma (`lemma:local`, `main.tex:602-612`, mathematical characterization)**:
`localConsistentUpdate f s` is locally consistent on `s`, satisfies `f' ⪯ f`, and is the unique
maximally general multi-relational network `f' ⪯ f` locally consistent on `s`. -/
public theorem localConsistentUpdate_spec {V : Type u} (f : MultiRelNet V) (s : Set V) :
    IsLocallyConsistent (localConsistentUpdate f s) s ∧
    (∀ f' : MultiRelNet V, leMrn f' f → IsLocallyConsistent f' s →
      leMrn f' (localConsistentUpdate f s)) := by
  classical
  have hmem_upd : ∀ x (hx : x ∈ s) y (hy : y ∈ s) r,
      r ∈ localConsistentUpdate f s x y ↔
        ∃ g : RelNet s, IsConsistentRelNet g ∧ (∀ u v : s, g u v ∈ f u.1 v.1) ∧
          g ⟨x, hx⟩ ⟨y, hy⟩ = r := by
    intro x hx y hy r
    simp [localConsistentUpdate, hx, hy]
  constructor
  · intro x hx y hy r
    rw [hmem_upd x hx y hy r]
    constructor
    · rintro ⟨g, hg, hgm, hgr⟩
      refine ⟨g, hg, fun u v => ?_, hgr⟩
      exact (hmem_upd u.1 u.2 v.1 v.2 (g u v)).mpr ⟨g, hg, hgm, rfl⟩
    · rintro ⟨g, hg, hgm, hgr⟩
      exact ⟨g, hg, fun u v => localConsistentUpdate_le f s u.1 v.1 (hgm u v), hgr⟩
  · intro f' hle hloc x y r hr
    by_cases hx : x ∈ s
    · by_cases hy : y ∈ s
      · rw [hmem_upd x hx y hy r]
        rcases (hloc x hx y hy r).mp hr with ⟨g, hg, hgm, hgr⟩
        exact ⟨g, hg, fun u v => hle u.1 v.1 (hgm u v), hgr⟩
      · simp only [localConsistentUpdate, hx, hy, ↓reduceDIte]
        exact hle x y hr
    · simp only [localConsistentUpdate, hx, ↓reduceDIte]
      exact hle x y hr

/-- Maximality corollary of `localConsistentUpdate_spec`. -/
public theorem localConsistentUpdate_isMaxGeneral {V : Type u} (f : MultiRelNet V) (s : Set V) :
    IsMaxGeneral (fun f' => leMrn f' f ∧ IsLocallyConsistent f' s)
      (localConsistentUpdate f s) := by
  have hspec := localConsistentUpdate_spec f s
  refine ⟨⟨localConsistentUpdate_le f s, hspec.1⟩, fun f' ⟨hle, hloc⟩ hlt => ?_⟩
  exact hlt.2 (leMrn_antisymm hlt.1 (hspec.2 f' hle hloc))

/-! ### Finite Fixed-Point 3-Consistency and 4-Consistency Closures -/

/-- If `f ⪯ composePO P g`, then `composePO P f = f`. -/
public theorem composePO_eq_self_of_le {V : Type u} {P : PartialOrder V} {f g : MultiRelNet V}
    (hfg : leMrn f g) (hgP : composePO P g = g) : composePO P f = f := by
  funext x y
  ext r
  rw [mem_composePO_iff]
  constructor
  · exact fun h => h.1
  · intro hr
    have hrg : r ∈ composePO P g x y := by rw [hgP]; exact hfg x y hr
    rw [mem_composePO_iff] at hrg
    exact ⟨hr, hrg.2.1, hrg.2.2.1, hrg.2.2.2⟩

/-- Total number of allowed relations across all pairs of a finite multi-relational network. -/
private def mrnCard {V : Type u} [Fintype V] (f : MultiRelNet V) : ℕ :=
  ∑ x : V, ∑ y : V, (f x y).card

private theorem mrnCard_le_bound {V : Type u} [Fintype V] (f : MultiRelNet V) :
    mrnCard f ≤ 4 * Fintype.card V * Fintype.card V := by
  have h4 : ∀ x y : V, (f x y).card ≤ 4 := fun x y => by
    have : (f x y).card ≤ (Finset.univ : Finset PotRel).card := Finset.card_le_univ _
    simpa using this
  calc mrnCard f
      ≤ ∑ _x : V, ∑ _y : V, 4 :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h4 x y
    _ = 4 * Fintype.card V * Fintype.card V := by
        simp [Finset.sum_const, Finset.card_univ]; ring

private theorem mrnCard_lt_of_le_ne {V : Type u} [Fintype V] {f g : MultiRelNet V}
    (hfg : leMrn f g) (hne : f ≠ g) : mrnCard f < mrnCard g := by
  have hne' : ∃ x y, f x y ≠ g x y := by
    by_contra hall
    push Not at hall
    apply hne
    funext x y
    exact hall x y
  rcases hne' with ⟨x₀, y₀, hxy₀⟩
  have hlt_xy : (f x₀ y₀).card < (g x₀ y₀).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hfg x₀ y₀, hxy₀⟩)
  have hle_y : ∀ x, ∑ y : V, (f x y).card ≤ ∑ y : V, (g x y).card := fun x =>
    Finset.sum_le_sum fun y _ => Finset.card_le_card (hfg x y)
  have hlt_x₀ : ∑ y : V, (f x₀ y).card < ∑ y : V, (g x₀ y).card :=
    Finset.sum_lt_sum (fun y _ => Finset.card_le_card (hfg x₀ y))
      ⟨y₀, Finset.mem_univ y₀, hlt_xy⟩
  exact Finset.sum_lt_sum (fun x _ => hle_y x) ⟨x₀, Finset.mem_univ x₀, hlt_x₀⟩

private theorem iterate_le_fixedPoint {V : Type u} [Fintype V]
    (step : MultiRelNet V → MultiRelNet V) (hdecr : ∀ h, leMrn (step h) h) :
    ∀ m (f : MultiRelNet V), mrnCard f ≤ m → ∀ k, m ≤ k →
      step (step^[k] f) = step^[k] f := by
  intro m
  induction m with
  | zero =>
    intro f hcard k _
    have hfix : step f = f := by
      by_contra hne
      have hlt := mrnCard_lt_of_le_ne (hdecr f) hne
      omega
    have hiter : ∀ n, step^[n] f = f := fun n => Function.iterate_fixed hfix n
    rw [hiter k, hfix]
  | succ m ih =>
    intro f hcard k hk
    by_cases hfix : step f = f
    · have hiter : ∀ n, step^[n] f = f := fun n => Function.iterate_fixed hfix n
      rw [hiter k, hfix]
    · have hlt := mrnCard_lt_of_le_ne (hdecr f) hfix
      have hcard' : mrnCard (step f) ≤ m := by omega
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Function.iterate_succ_apply]
      exact ih (step f) hcard' k' (by omega)

/-- One global sweep of 3-consistency filtering on a finite multi-relational network. -/
public noncomputable def threeConsistentStep {V : Type u} [Fintype V] [DecidableEq V]
    (f : MultiRelNet V) : MultiRelNet V := fun x y => by
  classical
  exact (f x y).filter fun r =>
    ∀ a b c : V, (hx : x ∈ ({a, b, c} : Set V)) → (hy : y ∈ ({a, b, c} : Set V)) →
      ∃ g : RelNet ({a, b, c} : Set V), IsConsistentRelNet g ∧
        (∀ u v, g u v ∈ f u.1 v.1) ∧ g ⟨x, hx⟩ ⟨y, hy⟩ = r

public theorem threeConsistentStep_le {V : Type u} [Fintype V] [DecidableEq V]
    (f : MultiRelNet V) : leMrn (threeConsistentStep f) f := by
  classical
  intro x y r hr
  exact (Finset.mem_filter.mp hr).1

public theorem mem_threeConsistentStep_iff {V : Type u} [Fintype V] [DecidableEq V]
    (f : MultiRelNet V) (x y : V) (r : PotRel) :
    r ∈ threeConsistentStep f x y ↔
      r ∈ f x y ∧ ∀ a b c : V, (hx : x ∈ ({a, b, c} : Set V)) → (hy : y ∈ ({a, b, c} : Set V)) →
        ∃ g : RelNet ({a, b, c} : Set V), IsConsistentRelNet g ∧
          (∀ u v, g u v ∈ f u.1 v.1) ∧ g ⟨x, hx⟩ ⟨y, hy⟩ = r := by
  classical
  simp [threeConsistentStep]

/-- Maximally general 3-consistent restriction of a finite multi-relational network `f`. -/
public noncomputable def threeConsistentClosure {V : Type u} [Fintype V] [DecidableEq V]
    (f : MultiRelNet V) : MultiRelNet V :=
  threeConsistentStep^[4 * Fintype.card V * Fintype.card V] f

public theorem threeConsistentClosure_le {V : Type u} [Fintype V] [DecidableEq V]
    (f : MultiRelNet V) : leMrn (threeConsistentClosure f) f := by
  have h : ∀ k, leMrn (threeConsistentStep^[k] f) f := by
    intro k
    induction k with
    | zero => exact leMrn_refl f
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact leMrn_trans (threeConsistentStep_le _) ih
  exact h _

public theorem threeConsistentClosure_isThreeConsistent {V : Type u} [Fintype V] [DecidableEq V]
    (f : MultiRelNet V) : IsThreeConsistent (threeConsistentClosure f) := by
  have hfix : threeConsistentStep (threeConsistentClosure f) = threeConsistentClosure f :=
    iterate_le_fixedPoint threeConsistentStep threeConsistentStep_le
      (4 * Fintype.card V * Fintype.card V) f (mrnCard_le_bound f) _ (le_refl _)
  intro a b c x hx y hy r
  constructor
  · intro hr
    have hr' : r ∈ threeConsistentStep (threeConsistentClosure f) x y := by rwa [hfix]
    exact ((mem_threeConsistentStep_iff _ x y r).mp hr').2 a b c hx hy
  · rintro ⟨g, _, hgm, rfl⟩
    exact hgm ⟨x, hx⟩ ⟨y, hy⟩

public theorem le_threeConsistentClosure_of_consistent {V : Type u} [Fintype V] [DecidableEq V]
    {f : MultiRelNet V} {g : RelNet V} (hg : IsConsistentRelNet g) (hgm : ∀ x y, g x y ∈ f x y) :
    ∀ x y, g x y ∈ threeConsistentClosure f x y := by
  have hstep : ∀ h : MultiRelNet V, (∀ x y, g x y ∈ h x y) →
      ∀ x y, g x y ∈ threeConsistentStep h x y := by
    intro h hh x y
    rw [mem_threeConsistentStep_iff]
    refine ⟨hh x y, fun a b c hx hy => ?_⟩
    rcases hg with ⟨S, PS, φ, hφ⟩
    exact ⟨fun u v => g u.1 v.1, ⟨S, PS, fun u => φ u.1, fun u v => hφ u.1 v.1⟩,
      fun u v => hh u.1 v.1, rfl⟩
  have hiter : ∀ k, ∀ x y, g x y ∈ threeConsistentStep^[k] f x y := by
    intro k
    induction k with
    | zero => exact hgm
    | succ k ih =>
      intro x y
      rw [Function.iterate_succ_apply']
      exact hstep _ ih x y
  exact hiter _

/-- **Mathematical characterization of Lemma `lem:todotfpoly` (`main.tex:556-584`)**:
For any total order `T` on a finite set `V` and any `f : MultiRelNet V`, `T ∘ f` is consistent iff
every entry of `threeConsistentClosure (composePO T.toPartialOrder f)` is nonempty. -/
public theorem isConsistent_composePO_total_iff {V : Type u} [Fintype V] [DecidableEq V]
    (T : LinearOrder V) (f : MultiRelNet V) :
    IsConsistentMultiRelNet (composePO T.toPartialOrder f) ↔
      ∀ x y : V, (threeConsistentClosure (composePO T.toPartialOrder f) x y).Nonempty := by
  constructor
  · rintro ⟨g, hg, hgm⟩ x y
    exact ⟨g x y, le_threeConsistentClosure_of_consistent hg hgm x y⟩
  · intro hne
    have hTf : composePO T.toPartialOrder (threeConsistentClosure (composePO T.toPartialOrder f)) =
        threeConsistentClosure (composePO T.toPartialOrder f) :=
      composePO_eq_self_of_le (threeConsistentClosure_le _) (composePO_idem _ _)
    have h3 := threeConsistentClosure_isThreeConsistent (composePO T.toPartialOrder f)
    obtain ⟨hcons, hmem, _⟩ := greedyMaxPar_consistent T _ hTf h3 hne
    exact ⟨greedyMaxPar T _, hcons, fun x y => threeConsistentClosure_le _ x y (hmem x y)⟩

/-- One global sweep of 4-consistency filtering on a finite multi-relational network. -/
public noncomputable def fourConsistentStep {V : Type u} [Fintype V]
    (f : MultiRelNet V) : MultiRelNet V := fun x y => by
  classical
  exact (f x y).filter fun r =>
    ∀ a b c d : V, (hx : x ∈ ({a, b, c, d} : Set V)) → (hy : y ∈ ({a, b, c, d} : Set V)) →
      ∃ g : RelNet ({a, b, c, d} : Set V), IsConsistentRelNet g ∧
        (∀ u v, g u v ∈ f u.1 v.1) ∧ g ⟨x, hx⟩ ⟨y, hy⟩ = r

public theorem fourConsistentStep_le {V : Type u} [Fintype V]
    (f : MultiRelNet V) : leMrn (fourConsistentStep f) f := by
  classical
  intro x y r hr
  exact (Finset.mem_filter.mp hr).1

public theorem mem_fourConsistentStep_iff {V : Type u} [Fintype V]
    (f : MultiRelNet V) (x y : V) (r : PotRel) :
    r ∈ fourConsistentStep f x y ↔
      r ∈ f x y ∧ ∀ a b c d : V,
        (hx : x ∈ ({a, b, c, d} : Set V)) → (hy : y ∈ ({a, b, c, d} : Set V)) →
        ∃ g : RelNet ({a, b, c, d} : Set V), IsConsistentRelNet g ∧
          (∀ u v, g u v ∈ f u.1 v.1) ∧ g ⟨x, hx⟩ ⟨y, hy⟩ = r := by
  classical
  simp [fourConsistentStep]

/-- Maximally general 4-consistent restriction of a finite multi-relational network `f`. -/
public noncomputable def fourConsistentClosure {V : Type u} [Fintype V]
    (f : MultiRelNet V) : MultiRelNet V :=
  fourConsistentStep^[4 * Fintype.card V * Fintype.card V] f

public theorem fourConsistentClosure_eq_iterate {V : Type u} [Fintype V]
    (f : MultiRelNet V) :
    fourConsistentClosure f = fourConsistentStep^[4 * Fintype.card V * Fintype.card V] f := by
  unfold fourConsistentClosure
  rfl

public theorem fourConsistentClosure_le {V : Type u} [Fintype V]
    (f : MultiRelNet V) : leMrn (fourConsistentClosure f) f := by
  have h : ∀ k, leMrn (fourConsistentStep^[k] f) f := by
    intro k
    induction k with
    | zero => exact leMrn_refl f
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact leMrn_trans (fourConsistentStep_le _) ih
  exact h _

public theorem fourConsistentClosure_isFourConsistent {V : Type u} [Fintype V]
    (f : MultiRelNet V) : IsFourConsistent (fourConsistentClosure f) := by
  have hfix : fourConsistentStep (fourConsistentClosure f) = fourConsistentClosure f :=
    iterate_le_fixedPoint fourConsistentStep fourConsistentStep_le
      (4 * Fintype.card V * Fintype.card V) f (mrnCard_le_bound f) _ (le_refl _)
  intro a b c d x hx y hy r
  constructor
  · intro hr
    have hr' : r ∈ fourConsistentStep (fourConsistentClosure f) x y := by rwa [hfix]
    exact ((mem_fourConsistentStep_iff _ x y r).mp hr').2 a b c d hx hy
  · rintro ⟨g, _, hgm, rfl⟩
    exact hgm ⟨x, hx⟩ ⟨y, hy⟩

public theorem le_fourConsistentClosure_of_consistent {V : Type u} [Fintype V]
    {f : MultiRelNet V} {g : RelNet V} (hg : IsConsistentRelNet g) (hgm : ∀ x y, g x y ∈ f x y) :
    ∀ x y, g x y ∈ fourConsistentClosure f x y := by
  have hstep : ∀ h : MultiRelNet V, (∀ x y, g x y ∈ h x y) →
      ∀ x y, g x y ∈ fourConsistentStep h x y := by
    intro h hh x y
    rw [mem_fourConsistentStep_iff]
    refine ⟨hh x y, fun a b c d hx hy => ?_⟩
    rcases hg with ⟨S, PS, φ, hφ⟩
    exact ⟨fun u v => g u.1 v.1, ⟨S, PS, fun u => φ u.1, fun u v => hφ u.1 v.1⟩,
      fun u v => hh u.1 v.1, rfl⟩
  have hiter : ∀ k, ∀ x y, g x y ∈ fourConsistentStep^[k] f x y := by
    intro k
    induction k with
    | zero => exact hgm
    | succ k ih =>
      intro x y
      rw [Function.iterate_succ_apply']
      exact hstep _ ih x y
  exact hiter _

public theorem isConsistentMultiRelNet_fourConsistentClosure_iff {V : Type u} [Fintype V]
    (f : MultiRelNet V) :
    IsConsistentMultiRelNet (fourConsistentClosure f) ↔ IsConsistentMultiRelNet f := by
  constructor
  · exact fun h => h.mono (fourConsistentClosure_le f)
  · rintro ⟨g, hg, hgm⟩
    exact ⟨g, hg, le_fourConsistentClosure_of_consistent hg hgm⟩

end Papers.arxiv_2305_15917

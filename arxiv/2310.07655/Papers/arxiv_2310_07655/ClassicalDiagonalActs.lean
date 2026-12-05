module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James East, Victoria Gould, Craig Miller,
   Thomas Quinn‐Gregson, Nik Ruškuc, "On the diameter of semigroups of transformations and
   partitions", arXiv:2310.07655, https://arxiv.org/abs/2310.07655, DOI:
   https://doi.org/10.1112/jlms.12944. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07655.TransformationSemigroups

/-!
# $\kappa$-Transitivity, Gallagher's Splitting/Pairing Maps, and Table 2 Diagonal Acts

This module formalizes the transitivity properties of Section 2.2 (`main.tex:539-557`), the
Gallagher–Ruškuc splitting and pairing constructions (`\widehat{\alpha}, \widehat{\beta},
\widehat{\gamma}` from `main.tex:726-733` and `\widetilde{\nu}, \widetilde{\alpha},
\widetilde{\beta}, \widetilde{\gamma}` from `main.tex:1062-1065`), and every entry of Table 2
together with the Section 2.3 diameter consequences (`main.tex:618-645`) for
$\mathcal{B}_X$, $\mathcal{PT}_X$, $\mathcal{I}_X$, $\mathcal{T}_X$, $\mathcal{S}_X$,
$\mathcal{F}_X$, infinite subsemigroups of $\mathcal{I}\mathit{nj}_X$ and
$\mathcal{S}\mathit{urj}_X$, $\mathcal{T}_X \setminus \mathcal{I}\mathit{nj}_X$, and
$\mathcal{T}_X \setminus \mathcal{S}\mathit{urj}_X$.

## Source correspondence

- `main.tex` (`arXiv:2310.07655`):
  - Definition (`main.tex:539-545`): `IsCardTransitive`, `IsFinitelyTransitive`.
  - Remark (`main.tex:548-557`): `isCardTransitive_iff_forall_le`,
    `isCardTransitive_of_lt_card_iff`, `IsCardTransitive.mono`, `IsFinitelyTransitive.mono`, and
    $|X|$-transitivity of all subsemigroups of $\mathcal{T}_X$ from Section 2.2.
  - Table 2 (`\label{table:da}`, `main.tex:620-645`): monogenicity / non-finite-generation of
    diagonal right and left acts and resulting diameters (`D_r = D_l = 1` for $\mathcal{B}_X,
    \mathcal{PT}_X, \mathcal{T}_X$; `D_r = 1` for $\mathcal{F}_X$; `D_r = D_l = 2` for
    $\mathcal{I}_X$; non-f.g. diagonal acts for infinite subsemigroups of $\mathcal{I}\mathit{nj}_X$
    and $\mathcal{S}\mathit{urj}_X$, $\mathcal{T}_X \setminus \mathcal{I}\mathit{nj}_X$, and
    $\mathcal{T}_X \setminus \mathcal{S}\mathit{urj}_X$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_07655

open Cardinal Semigroup InverseSemigroup

universe u

/-! ### $\kappa$-Transitivity and Finite Transitivity (`main.tex:539-557`) -/

/-- A subsemigroup $S \le \mathcal{T}_X$ is $\kappa$-transitive ($\kappa \le |X|$) if every partial
bijection $\lambda \in \mathcal{I}_X$ with $|\mathrm{dom}\,\lambda| \le \kappa$ and
$|X \setminus \mathrm{dom}\,\lambda| = |X \setminus \mathrm{im}\,\lambda| = |X|$ is extended by some
$\theta \in S$ (`Definition`, `main.tex:541-542`). -/
def IsCardTransitive {X : Type u} (S : Subsemigroup (Transf X)) (κ : Cardinal.{u}) : Prop :=
  ∀ lam : PartialPerm X,
    #(↑(partialPermDom lam)) ≤ κ →
    #(↑(Set.univ \ partialPermDom lam)) = #X →
    #(↑(Set.univ \ partialPermIm lam)) = #X →
    ∃ θ ∈ S, ∀ x y : X, y ∈ lam.toPEquiv x → θ.toFn x = y

lemma isCardTransitive_def {X : Type u} (S : Subsemigroup (Transf X)) (κ : Cardinal.{u}) :
    IsCardTransitive S κ =
      ∀ lam : PartialPerm X,
        #(↑(partialPermDom lam)) ≤ κ →
        #(↑(Set.univ \ partialPermDom lam)) = #X →
        #(↑(Set.univ \ partialPermIm lam)) = #X →
        ∃ θ ∈ S, ∀ x y : X, y ∈ lam.toPEquiv x → θ.toFn x = y := rfl

/-- A subsemigroup $S \le \mathcal{T}_X$ is finitely transitive if it is $\kappa$-transitive for
every finite cardinal $\kappa < \aleph_0$ (`Definition`, `main.tex:543`). -/
def IsFinitelyTransitive {X : Type u} (S : Subsemigroup (Transf X)) : Prop :=
  ∀ κ : Cardinal.{u}, κ < ℵ₀ → IsCardTransitive S κ

lemma isFinitelyTransitive_def {X : Type u} (S : Subsemigroup (Transf X)) :
    IsFinitelyTransitive S = ∀ κ : Cardinal.{u}, κ < ℵ₀ → IsCardTransitive S κ := rfl

/-- Remark (1) (`main.tex:551`): $S$ is $\kappa$-transitive iff it is $\mu$-transitive for every
$\mu \le \kappa$. -/
theorem isCardTransitive_iff_forall_le {X : Type u} {S : Subsemigroup (Transf X)}
    {κ : Cardinal.{u}} :
    IsCardTransitive S κ ↔ ∀ μ : Cardinal.{u}, μ ≤ κ → IsCardTransitive S μ :=
  ⟨fun h _ hμ lam hdom ↦ h lam (hdom.trans hμ), fun h ↦ h κ le_rfl⟩

/-- Remark (2) (`main.tex:552`): if $\kappa < |X|$ on infinite `X`, $S$ is $\kappa$-transitive iff
every $\lambda \in \mathcal{I}_X$ with $|\mathrm{dom}\,\lambda| \le \kappa$ extends to some
$\theta \in S$. -/
theorem isCardTransitive_of_lt_card_iff {X : Type u} [Infinite X] {S : Subsemigroup (Transf X)}
    {κ : Cardinal.{u}} (hκ : κ < #X) :
    IsCardTransitive S κ ↔
      ∀ lam : PartialPerm X, #(↑(partialPermDom lam)) ≤ κ →
        ∃ θ ∈ S, ∀ x y : X, y ∈ lam.toPEquiv x → θ.toFn x = y := by
  refine ⟨fun h lam hdom ↦ ?_, fun h lam hdom _ _ ↦ h lam hdom⟩
  have hdom_lt : #(↑(partialPermDom lam)) < #X := hdom.trans_lt hκ
  have him_eq_dom : #(↑(partialPermIm lam)) = #(↑(partialPermDom lam)) := by
    classical
    let e : ↑(partialPermDom lam) ≃ ↑(partialPermIm lam) :=
      { toFun := fun x ↦
          let y := Classical.choose (mem_partialPermDom_iff.mp x.2)
          ⟨y, mem_partialPermIm_iff.mpr
            ⟨x.1, Classical.choose_spec (mem_partialPermDom_iff.mp x.2)⟩⟩
        invFun := fun y ↦
          let x := Classical.choose (mem_partialPermIm_iff.mp y.2)
          ⟨x, mem_partialPermDom_iff.mpr
            ⟨y.1, Classical.choose_spec (mem_partialPermIm_iff.mp y.2)⟩⟩
        left_inv := fun x ↦ Subtype.ext <| by
          have hy := Classical.choose_spec (mem_partialPermDom_iff.mp x.2)
          have hx := Classical.choose_spec (mem_partialPermIm_iff.mp
            (mem_partialPermIm_iff.mpr ⟨x.1, hy⟩))
          exact lam.toPEquiv.inj hx hy
        right_inv := fun y ↦ Subtype.ext <| by
          have hx := Classical.choose_spec (mem_partialPermIm_iff.mp y.2)
          have hy := Classical.choose_spec (mem_partialPermDom_iff.mp
            (mem_partialPermDom_iff.mpr ⟨y.1, hx⟩))
          exact Option.some.inj (hy.symm.trans hx) }
    exact Cardinal.mk_congr e.symm
  have hcdom : #(↑(Set.univ \ partialPermDom lam)) = #X := by
    have := card_diff_eq_of_lt (B := (Set.univ : Set X)) (A := partialPermDom lam)
      (by rw [Cardinal.mk_univ]; exact Cardinal.aleph0_le_mk X)
      (by rwa [Cardinal.mk_univ])
    simpa only [Cardinal.mk_univ] using this
  have hcim : #(↑(Set.univ \ partialPermIm lam)) = #X := by
    have := card_diff_eq_of_lt (B := (Set.univ : Set X)) (A := partialPermIm lam)
      (by rw [Cardinal.mk_univ]; exact Cardinal.aleph0_le_mk X)
      (by rw [Cardinal.mk_univ, him_eq_dom]; exact hdom_lt)
    simpa only [Cardinal.mk_univ] using this
  exact h lam hdom hcdom hcim

/-- Remark (3) (`main.tex:554`): $\kappa$-transitivity passes to over-subsemigroups. -/
theorem IsCardTransitive.mono {X : Type u} {T S : Subsemigroup (Transf X)} {κ : Cardinal.{u}}
    (hTS : T ≤ S) (hT : IsCardTransitive T κ) : IsCardTransitive S κ :=
  fun lam h1 h2 h3 ↦ let ⟨θ, hθT, hθ⟩ := hT lam h1 h2 h3; ⟨θ, hTS hθT, hθ⟩

/-- Remark (3) (`main.tex:554`): finite transitivity passes to over-subsemigroups. -/
theorem IsFinitelyTransitive.mono {X : Type u} {T S : Subsemigroup (Transf X)}
    (hTS : T ≤ S) (hT : IsFinitelyTransitive T) : IsFinitelyTransitive S :=
  fun κ hκ ↦ (hT κ hκ).mono hTS

theorem IsCardTransitive.isFinitelyTransitive {X : Type u} {S : Subsemigroup (Transf X)}
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (h : IsCardTransitive S κ) : IsFinitelyTransitive S :=
  fun μ hμ ↦ isCardTransitive_iff_forall_le.mp h μ (hμ.le.trans hκ)

theorem IsFinitelyTransitive.nonempty {X : Type u} {S : Subsemigroup (Transf X)}
    (h : IsFinitelyTransitive S) : (S : Set (Transf X)).Nonempty := by
  have h0 : IsCardTransitive S 0 := h 0 Cardinal.aleph0_pos
  obtain ⟨θ, hθ, _⟩ := h0 (emptyPartialPerm X)
    (by rw [partialPermDom_emptyPartialPerm, Cardinal.mk_eq_zero])
    (by rw [partialPermDom_emptyPartialPerm, Set.sdiff_empty, Cardinal.mk_univ])
    (by rw [partialPermIm_emptyPartialPerm, Set.sdiff_empty, Cardinal.mk_univ])
  exact ⟨θ, hθ⟩

private noncomputable def extendPartialPerm {X : Type u} (lam : PartialPerm X)
    (g : ↑(Set.univ \ partialPermDom lam) → X) (x : X) : X := by
  classical
  exact if hx : x ∈ partialPermDom lam then
    Classical.choose (mem_partialPermDom_iff.mp hx)
  else
    g ⟨x, Set.mem_univ x, hx⟩

private lemma extendPartialPerm_of_mem {X : Type u} {lam : PartialPerm X}
    {g : ↑(Set.univ \ partialPermDom lam) → X} {x : X} (hx : x ∈ partialPermDom lam) :
    extendPartialPerm lam g x = Classical.choose (mem_partialPermDom_iff.mp hx) := by
  classical
  simp [extendPartialPerm, hx]

private lemma extendPartialPerm_of_not_mem {X : Type u} {lam : PartialPerm X}
    {g : ↑(Set.univ \ partialPermDom lam) → X} {x : X} (hx : x ∉ partialPermDom lam) :
    extendPartialPerm lam g x = g ⟨x, Set.mem_univ x, hx⟩ := by
  classical
  simp [extendPartialPerm, hx]

private lemma extendPartialPerm_eq_of_mem_toPEquiv {X : Type u} (lam : PartialPerm X)
    (g : ↑(Set.univ \ partialPermDom lam) → X) (x y : X) (hy : y ∈ lam.toPEquiv x) :
    extendPartialPerm lam g x = y := by
  have hx : x ∈ partialPermDom lam := mem_partialPermDom_iff.mpr ⟨y, hy⟩
  rw [extendPartialPerm_of_mem hx]
  have hy' := Classical.choose_spec (mem_partialPermDom_iff.mp hx)
  exact Option.some.inj (hy'.symm.trans hy)

private lemma extendPartialPerm_injective {X : Type u} {lam : PartialPerm X}
    {g : ↑(Set.univ \ partialPermDom lam) → X} (hg_inj : Function.Injective g)
    (hg_disj : ∀ u, g u ∉ partialPermIm lam) :
    Function.Injective (extendPartialPerm lam g) := by
  intro x₁ x₂ h
  by_cases h1 : x₁ ∈ partialPermDom lam <;> by_cases h2 : x₂ ∈ partialPermDom lam
  · rw [extendPartialPerm_of_mem h1, extendPartialPerm_of_mem h2] at h
    have hy1 := Classical.choose_spec (mem_partialPermDom_iff.mp h1)
    have hy2 := Classical.choose_spec (mem_partialPermDom_iff.mp h2)
    rw [h] at hy1
    exact lam.toPEquiv.inj hy1 hy2
  · rw [extendPartialPerm_of_mem h1, extendPartialPerm_of_not_mem h2] at h
    have him1 : Classical.choose (mem_partialPermDom_iff.mp h1) ∈ partialPermIm lam :=
      mem_partialPermIm_iff.mpr ⟨x₁, Classical.choose_spec (mem_partialPermDom_iff.mp h1)⟩
    exact absurd (h ▸ him1) (hg_disj _)
  · rw [extendPartialPerm_of_not_mem h1, extendPartialPerm_of_mem h2] at h
    have him2 : Classical.choose (mem_partialPermDom_iff.mp h2) ∈ partialPermIm lam :=
      mem_partialPermIm_iff.mpr ⟨x₂, Classical.choose_spec (mem_partialPermDom_iff.mp h2)⟩
    exact absurd (h.symm ▸ him2) (hg_disj _)
  · rw [extendPartialPerm_of_not_mem h1, extendPartialPerm_of_not_mem h2] at h
    exact congrArg Subtype.val (hg_inj h)

/-- $\mathcal{S}_X$ is $|X|$-transitive (`main.tex:537`). -/
theorem isCardTransitive_symSubmonoid (X : Type u) :
    IsCardTransitive (symSubmonoid X).toSubsemigroup (#X) := by
  intro lam _ hcdom hcim
  have e : ↑(Set.univ \ partialPermDom lam) ≃ ↑(Set.univ \ partialPermIm lam) :=
    Classical.choice (Cardinal.eq.mp (hcdom.trans hcim.symm))
  let f : X → X := extendPartialPerm lam fun u ↦ (e u).1
  have hf_ext := extendPartialPerm_eq_of_mem_toPEquiv lam fun u ↦ (e u).1
  have hf_inj : Function.Injective f :=
    extendPartialPerm_injective (Subtype.val_injective.comp e.injective) fun u ↦ (e u).2.2
  have hf_surj : Function.Surjective f := fun y ↦ by
    by_cases hy : y ∈ partialPermIm lam
    · obtain ⟨x, hxy⟩ := mem_partialPermIm_iff.mp hy
      exact ⟨x, hf_ext x y hxy⟩
    · obtain ⟨⟨x, hx⟩, he⟩ := e.surjective ⟨y, Set.mem_univ y, hy⟩
      refine ⟨x, ?_⟩
      dsimp only [f]
      rw [extendPartialPerm_of_not_mem hx.2]
      exact congrArg Subtype.val he
  exact ⟨Transf.ofFn f, ⟨hf_inj, hf_surj⟩, hf_ext⟩

/-- Every $\mathcal{BL}_{X,q}$ ($\aleph_0 \le q \le |X|$) is $|X|$-transitive (`main.tex:537`). -/
theorem isCardTransitive_baerLeviSubsemigroup (X : Type u) [Infinite X] (q : Cardinal.{u})
    (hq_inf : ℵ₀ ≤ q) (hq_le : q ≤ #X) :
    IsCardTransitive (baerLeviSubsemigroup X q hq_inf) (#X) := by
  intro lam _ hcdom hcim
  obtain ⟨W₁, W₂, hdisjW, hunionW, hW₁, hW₂⟩ :=
    exists_disjoint_union_eq_card (S := Set.univ \ partialPermIm lam) (q := q)
      (hcim ▸ Cardinal.aleph0_le_mk X) (hcim ▸ hq_le)
  rw [hcim] at hW₁
  have e : ↑(Set.univ \ partialPermDom lam) ≃ W₁ :=
    Classical.choice (Cardinal.eq.mp (hcdom.trans hW₁.symm))
  let f : X → X := extendPartialPerm lam fun u ↦ (e u).1
  have hf_ext := extendPartialPerm_eq_of_mem_toPEquiv lam fun u ↦ (e u).1
  have hf_inj : Function.Injective f :=
    extendPartialPerm_injective (Subtype.val_injective.comp e.injective) fun u ↦
      (hunionW ▸ Or.inl (e u).2 : (e u).1 ∈ Set.univ \ partialPermIm lam).2
  have hf_im : (Transf.ofFn f).im = partialPermIm lam ∪ W₁ := by
    ext y
    simp only [Transf.im_def, Transf.toFn_ofFn, Set.mem_range, Set.mem_union]
    constructor
    · rintro ⟨x, rfl⟩
      dsimp only [f]
      by_cases hx : x ∈ partialPermDom lam
      · rw [extendPartialPerm_of_mem hx]
        exact Or.inl (mem_partialPermIm_iff.mpr
          ⟨x, Classical.choose_spec (mem_partialPermDom_iff.mp hx)⟩)
      · rw [extendPartialPerm_of_not_mem hx]
        exact Or.inr (e _).2
    · rintro (hy | hyW₁)
      · obtain ⟨x, hxy⟩ := mem_partialPermIm_iff.mp hy
        exact ⟨x, hf_ext x y hxy⟩
      · obtain ⟨⟨x, hx⟩, he⟩ := e.surjective ⟨y, hyW₁⟩
        refine ⟨x, ?_⟩
        dsimp only [f]
        rw [extendPartialPerm_of_not_mem hx.2]
        exact congrArg Subtype.val he
  have hf_compl : Set.univ \ (Transf.ofFn f).im = W₂ := by
    rw [hf_im]
    ext y
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union, not_or]
    constructor
    · rintro ⟨hy1, hy2⟩
      have hy : y ∈ Set.univ \ partialPermIm lam := ⟨Set.mem_univ y, hy1⟩
      exact (hunionW ▸ hy).resolve_left hy2
    · intro hyW₂
      have hy : y ∈ Set.univ \ partialPermIm lam := hunionW ▸ Or.inr hyW₂
      exact ⟨hy.2, fun hyW₁ ↦ Set.disjoint_left.mp hdisjW hyW₁ hyW₂⟩
  exact ⟨Transf.ofFn f, ⟨hf_inj, by rw [hf_compl, hW₂]⟩, hf_ext⟩

/-- Every $\mathcal{DBL}_{X,q}$ ($\aleph_0 \le q \le |X|$) is $|X|$-transitive (`main.tex:537`). -/
theorem isCardTransitive_dualBaerLeviSubsemigroup (X : Type u) [Infinite X] (q : Cardinal.{u})
    (hq_inf : ℵ₀ ≤ q) (hq_le : q ≤ #X) :
    IsCardTransitive (dualBaerLeviSubsemigroup X q hq_inf) (#X) := by
  intro lam _ hcdom _
  have hprod : #(X × q.out) = #(↑(Set.univ \ partialPermDom lam)) := by
    rw [hcdom, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_out]
    exact Cardinal.mul_eq_left (Cardinal.aleph0_le_mk X) hq_le
      (Cardinal.aleph0_pos.trans_le hq_inf).ne'
  have e : ↑(Set.univ \ partialPermDom lam) ≃ X × q.out :=
    Classical.choice (Cardinal.eq.mp hprod.symm)
  let f : X → X := extendPartialPerm lam fun u ↦ (e u).1
  have hf_ext := extendPartialPerm_eq_of_mem_toPEquiv lam fun u ↦ (e u).1
  have hf_fib : ∀ y : X, #(↑((Transf.ofFn f).fiber y)) = q := fun y ↦ by
    let Ry : Set X := { x : X | ∃ hx : x ∉ partialPermDom lam, (e ⟨x, Set.mem_univ x, hx⟩).1 = y }
    let Dy : Set X := { x : X | x ∈ partialPermDom lam ∧ f x = y }
    have hsplit : (Transf.ofFn f).fiber y = Ry ∪ Dy := by
      ext x
      simp only [Transf.fiber_def, Transf.toFn_ofFn, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_union, Ry, Dy, Set.mem_ofPred_eq]
      by_cases hx : x ∈ partialPermDom lam
      · simp [hx]
      · simp [hx, f, extendPartialPerm_of_not_mem hx]
    have hdisj : Disjoint Ry Dy := by
      rw [Set.disjoint_left]
      rintro x ⟨hx, _⟩ ⟨hx', _⟩
      exact hx hx'
    have hRy : #Ry = q := by
      let ef : q.out ≃ Ry :=
        { toFun := fun i ↦
            let u := e.symm (y, i)
            ⟨u.1, u.2.2, by
              have hsub :
                  (⟨u.1, Set.mem_univ u.1, u.2.2⟩ : ↑(Set.univ \ partialPermDom lam)) = u :=
                Subtype.ext rfl
              rw [hsub, e.apply_symm_apply]⟩
          invFun := fun u ↦ (e ⟨u.1, Set.mem_univ u.1, u.2.choose⟩).2
          left_inv := fun i ↦ by
            dsimp only
            set u := e.symm (y, i)
            have hsub : (⟨u.1, Set.mem_univ u.1, u.2.2⟩ : ↑(Set.univ \ partialPermDom lam)) = u :=
              rfl
            rw [hsub, e.apply_symm_apply]
          right_inv := fun u ↦ Subtype.ext <| by
            dsimp only
            have hy_eq : (e ⟨u.1, Set.mem_univ u.1, u.2.choose⟩).1 = y := u.2.choose_spec
            have hpair : (y, (e ⟨u.1, Set.mem_univ u.1, u.2.choose⟩).2) =
                e ⟨u.1, Set.mem_univ u.1, u.2.choose⟩ := Prod.ext hy_eq.symm rfl
            rw [hpair, e.symm_apply_apply] }
      rw [← Cardinal.mk_congr ef, Cardinal.mk_out]
    have hDy : #Dy ≤ 1 := by
      have hsub : Dy.Subsingleton := by
        rintro x₁ ⟨hx₁, hf₁⟩ x₂ ⟨hx₂, hf₂⟩
        dsimp only [f] at hf₁ hf₂
        rw [extendPartialPerm_of_mem hx₁] at hf₁
        rw [extendPartialPerm_of_mem hx₂] at hf₂
        have hy₁ := Classical.choose_spec (mem_partialPermDom_iff.mp hx₁)
        have hy₂ := Classical.choose_spec (mem_partialPermDom_iff.mp hx₂)
        rw [hf₁] at hy₁
        rw [hf₂] at hy₂
        exact lam.toPEquiv.inj hy₁ hy₂
      have : Subsingleton Dy := hsub.coe_sort
      exact Cardinal.le_one_iff_subsingleton.mpr inferInstance
    rw [hsplit, Cardinal.mk_union_of_disjoint hdisj, hRy]
    exact Cardinal.add_eq_left hq_inf (hDy.trans (Cardinal.one_le_aleph0.trans hq_inf))
  have hf_surj : Function.Surjective f := fun y ↦ by
    have hne : #(↑((Transf.ofFn f).fiber y)) ≠ 0 := by
      rw [hf_fib y]
      exact (Cardinal.aleph0_pos.trans_le hq_inf).ne'
    obtain ⟨⟨x, hx⟩⟩ := Cardinal.mk_ne_zero_iff.mp hne
    exact ⟨x, hx⟩
  exact ⟨Transf.ofFn f, ⟨hf_surj, hf_fib⟩, hf_ext⟩

theorem isCardTransitive_baerLevi (X : Type u) [Infinite X] :
    IsCardTransitive (baerLevi X) (#X) :=
  isCardTransitive_baerLeviSubsemigroup X (#X) (Cardinal.aleph0_le_mk X) le_rfl

theorem isCardTransitive_dualBaerLevi (X : Type u) [Infinite X] :
    IsCardTransitive (dualBaerLevi X) (#X) :=
  isCardTransitive_dualBaerLeviSubsemigroup X (#X) (Cardinal.aleph0_le_mk X) le_rfl

theorem isCardTransitive_nonInjSubsemigroup (X : Type u) [Infinite X] :
    IsCardTransitive (nonInjSubsemigroup X) (#X) := by
  refine (isCardTransitive_dualBaerLevi X).mono fun α hα hinj ↦ ?_
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hsub : (α.fiber x₀).Subsingleton := fun u₁ hu₁ u₂ hu₂ ↦ hinj (hu₁.trans hu₂.symm)
  have : Subsingleton ↑(α.fiber x₀) := hsub.coe_sort
  have hle : #(↑(α.fiber x₀)) ≤ 1 := Cardinal.le_one_iff_subsingleton.mpr inferInstance
  rw [hα.2 x₀] at hle
  exact ((Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_mk X)).not_ge hle).elim

theorem isCardTransitive_nonSurjSubsemigroup (X : Type u) [Infinite X] :
    IsCardTransitive (nonSurjSubsemigroup X) (#X) := by
  refine (isCardTransitive_baerLevi X).mono fun α hα hsurj ↦ ?_
  have him : α.im = Set.univ := Set.range_eq_univ.mpr hsurj
  have hc := hα.2
  rw [him, Set.sdiff_self, Cardinal.mk_eq_zero] at hc
  exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk X)).ne hc

theorem isCardTransitive_kSubmonoid (X : Type u) [Infinite X] :
    IsCardTransitive (kSubmonoid X).toSubsemigroup (#X) :=
  (isCardTransitive_symSubmonoid X).mono fun α (hα : Function.Bijective α.toFn) ↦
    ⟨injSubmonoid_le_higginsSubmonoid X hα.injective, by
      have him : α.im = Set.univ := Set.range_eq_univ.mpr hα.surjective
      rw [him, Set.sdiff_self, Cardinal.mk_eq_zero]
      exact Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk X)⟩

theorem isCardTransitive_higginsSubmonoid (X : Type u) :
    IsCardTransitive (higginsSubmonoid X).toSubsemigroup (#X) :=
  (isCardTransitive_symSubmonoid X).mono fun _ (hα : Function.Bijective _) ↦
    injSubmonoid_le_higginsSubmonoid X hα.injective

theorem isCardTransitive_finiteToOneSubmonoid (X : Type u) :
    IsCardTransitive (finiteToOneSubmonoid X).toSubsemigroup (#X) :=
  (isCardTransitive_symSubmonoid X).mono fun α (hα : Function.Bijective α.toFn) _ ↦
    Set.Subsingleton.finite fun _ hu₁ _ hu₂ ↦ hα.injective (hu₁.trans hu₂.symm)

theorem isCardTransitive_injSubmonoid (X : Type u) :
    IsCardTransitive (injSubmonoid X).toSubsemigroup (#X) :=
  (isCardTransitive_symSubmonoid X).mono fun _ (hα : Function.Bijective _) ↦ hα.injective

theorem isCardTransitive_surjSubmonoid (X : Type u) :
    IsCardTransitive (surjSubmonoid X).toSubsemigroup (#X) :=
  (isCardTransitive_symSubmonoid X).mono fun _ (hα : Function.Bijective _) ↦ hα.surjective

/-! ### Gallagher–Ruškuc Splitting and Pairing Maps (`main.tex:726-733`, `1062-1065`) -/

/-- Chosen partition of an infinite set `X` into two disjoint subsets of cardinality `#X`. -/
noncomputable def hatSplitData (X : Type u) [Infinite X] :
    { p : Set X × Set X //
      Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = Set.univ ∧ #(p.1) = #X ∧ #(p.2) = #X } :=
  let h := exists_partition_eq_card (X := X)
  ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h)),
    Classical.choose_spec (Classical.choose_spec h)⟩

/-- Chosen bijection between `X` and the first half of `hatSplitData X`. -/
noncomputable def hatEquivA (X : Type u) [Infinite X] : X ≃ (hatSplitData X).1.1 :=
  Classical.choice (Cardinal.eq.mp (hatSplitData X).2.2.2.1.symm)

/-- Chosen bijection between `X` and the second half of `hatSplitData X`. -/
noncomputable def hatEquivB (X : Type u) [Infinite X] : X ≃ (hatSplitData X).1.2 :=
  Classical.choice (Cardinal.eq.mp (hatSplitData X).2.2.2.2.symm)

/-- Fixed injection $\widehat{\alpha} \in \mathcal{BL}_X$ whose image and
$\mathrm{im}\,\widehat{\beta}$ partition `X` (`main.tex:726`). -/
noncomputable def hatAlpha (X : Type u) [Infinite X] : Transf X :=
  Transf.ofFn fun x ↦ (hatEquivA X x).1

/-- Fixed injection $\widehat{\beta} \in \mathcal{BL}_X$ whose image and
$\mathrm{im}\,\widehat{\alpha}$ partition `X` (`main.tex:726`). -/
noncomputable def hatBeta (X : Type u) [Infinite X] : Transf X :=
  Transf.ofFn fun x ↦ (hatEquivB X x).1

theorem hatAlpha_injective (X : Type u) [Infinite X] :
    Function.Injective (hatAlpha X).toFn :=
  Subtype.val_injective.comp (hatEquivA X).injective

theorem hatBeta_injective (X : Type u) [Infinite X] :
    Function.Injective (hatBeta X).toFn :=
  Subtype.val_injective.comp (hatEquivB X).injective

private lemma im_hatAlpha_eq (X : Type u) [Infinite X] :
    (hatAlpha X).im = (hatSplitData X).1.1 := by
  ext y
  simp only [Transf.im_def, hatAlpha, Transf.toFn_ofFn, Set.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (hatEquivA X x).2,
    fun hy ↦ ⟨(hatEquivA X).symm ⟨y, hy⟩, by simp⟩⟩

private lemma im_hatBeta_eq (X : Type u) [Infinite X] :
    (hatBeta X).im = (hatSplitData X).1.2 := by
  ext y
  simp only [Transf.im_def, hatBeta, Transf.toFn_ofFn, Set.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (hatEquivB X x).2,
    fun hy ↦ ⟨(hatEquivB X).symm ⟨y, hy⟩, by simp⟩⟩

theorem disjoint_im_hatAlpha_hatBeta (X : Type u) [Infinite X] :
    Disjoint (hatAlpha X).im (hatBeta X).im := by
  rw [im_hatAlpha_eq, im_hatBeta_eq]
  exact (hatSplitData X).2.1

theorem im_hatAlpha_union_im_hatBeta (X : Type u) [Infinite X] :
    (hatAlpha X).im ∪ (hatBeta X).im = Set.univ := by
  rw [im_hatAlpha_eq, im_hatBeta_eq]
  exact (hatSplitData X).2.2.1

theorem hatAlpha_mem_baerLevi (X : Type u) [Infinite X] :
    hatAlpha X ∈ baerLevi X := by
  refine ⟨hatAlpha_injective X, ?_⟩
  have hcompl : Set.univ \ (hatAlpha X).im = (hatBeta X).im := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_univ, true_and]
    exact ⟨fun hy ↦ (im_hatAlpha_union_im_hatBeta X ▸ Set.mem_univ y).resolve_left hy,
      fun hyB hyA ↦ Set.disjoint_left.mp (disjoint_im_hatAlpha_hatBeta X) hyA hyB⟩
  rw [hcompl, im_hatBeta_eq]
  exact (hatSplitData X).2.2.2.2

theorem hatBeta_mem_baerLevi (X : Type u) [Infinite X] :
    hatBeta X ∈ baerLevi X := by
  refine ⟨hatBeta_injective X, ?_⟩
  have hcompl : Set.univ \ (hatBeta X).im = (hatAlpha X).im := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_univ, true_and]
    exact ⟨fun hy ↦ (im_hatAlpha_union_im_hatBeta X ▸ Set.mem_univ y).resolve_right hy,
      fun hyA hyB ↦ Set.disjoint_left.mp (disjoint_im_hatAlpha_hatBeta X) hyA hyB⟩
  rw [hcompl, im_hatAlpha_eq]
  exact (hatSplitData X).2.2.2.1

/-- Gluing transformation $\widehat{\gamma}(\theta, \varphi) \in \mathcal{T}_X$ satisfying
$\widehat{\alpha}\widehat{\gamma}(\theta, \varphi) = \theta$ and
$\widehat{\beta}\widehat{\gamma}(\theta, \varphi) = \varphi$ (`main.tex:727-732`). -/
noncomputable def hatGamma {X : Type u} [Infinite X] (θ φ : Transf X) : Transf X := by
  classical
  exact Transf.ofFn fun x ↦
    if hx : x ∈ (hatAlpha X).im then
      θ.toFn (Classical.choose hx)
    else
      have hxB : x ∈ (hatBeta X).im :=
        (im_hatAlpha_union_im_hatBeta X ▸ Set.mem_univ x).resolve_left hx
      φ.toFn (Classical.choose hxB)

@[simp] theorem hatAlpha_mul_hatGamma {X : Type u} [Infinite X] (θ φ : Transf X) :
    hatAlpha X * hatGamma θ φ = θ := by
  classical
  ext u
  change (if hx : (hatAlpha X).toFn u ∈ (hatAlpha X).im then _ else _) = θ.toFn u
  have hu : (hatAlpha X).toFn u ∈ (hatAlpha X).im := ⟨u, rfl⟩
  simp only [hu, ↓reduceDIte]
  exact congrArg θ.toFn (hatAlpha_injective X (Classical.choose_spec hu))

@[simp] theorem hatBeta_mul_hatGamma {X : Type u} [Infinite X] (θ φ : Transf X) :
    hatBeta X * hatGamma θ φ = φ := by
  classical
  ext u
  change (if hx : (hatBeta X).toFn u ∈ (hatAlpha X).im then _ else _) = φ.toFn u
  have huB : (hatBeta X).toFn u ∈ (hatBeta X).im := ⟨u, rfl⟩
  have hunotA : (hatBeta X).toFn u ∉ (hatAlpha X).im := fun huA ↦
    Set.disjoint_left.mp (disjoint_im_hatAlpha_hatBeta X) huA huB
  simp only [hunotA, ↓reduceDIte]
  exact congrArg φ.toFn (hatBeta_injective X (Classical.choose_spec huB))

theorem toFn_hatGamma_of_mem_hatAlpha {X : Type u} [Infinite X] (θ φ : Transf X) {u x : X}
    (hx : (hatAlpha X).toFn u = x) : (hatGamma θ φ).toFn x = θ.toFn u := by
  rw [← hx]
  exact congrFun (congrArg Transf.toFn (hatAlpha_mul_hatGamma θ φ)) u

theorem toFn_hatGamma_of_mem_hatBeta {X : Type u} [Infinite X] (θ φ : Transf X) {u x : X}
    (hx : (hatBeta X).toFn u = x) : (hatGamma θ φ).toFn x = φ.toFn u := by
  rw [← hx]
  exact congrFun (congrArg Transf.toFn (hatBeta_mul_hatGamma θ φ)) u

theorem im_hatGamma {X : Type u} [Infinite X] (θ φ : Transf X) :
    (hatGamma θ φ).im = θ.im ∪ φ.im := by
  ext y
  simp only [Transf.im_def, Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨x, rfl⟩
    rcases (im_hatAlpha_union_im_hatBeta X ▸ Set.mem_univ x) with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [toFn_hatGamma_of_mem_hatAlpha θ φ rfl]
      exact Or.inl ⟨u, rfl⟩
    · rw [toFn_hatGamma_of_mem_hatBeta θ φ rfl]
      exact Or.inr ⟨u, rfl⟩
  · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact ⟨(hatAlpha X).toFn u, toFn_hatGamma_of_mem_hatAlpha θ φ rfl⟩
    · exact ⟨(hatBeta X).toFn u, toFn_hatGamma_of_mem_hatBeta θ φ rfl⟩

theorem hatGamma_eq_self {X : Type u} [Infinite X] (γ : Transf X) :
    hatGamma (hatAlpha X * γ) (hatBeta X * γ) = γ := by
  ext x
  rcases (im_hatAlpha_union_im_hatBeta X ▸ Set.mem_univ x) with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rw [toFn_hatGamma_of_mem_hatAlpha _ _ rfl, Transf.toFn_mul_apply]
  · rw [toFn_hatGamma_of_mem_hatBeta _ _ rfl, Transf.toFn_mul_apply]

/-- Fixed bijection $\widetilde{\nu} : X \xrightarrow{\sim} X \times X$ (`main.tex:1062`). -/
noncomputable def tildeNu (X : Type u) [Infinite X] : X ≃ X × X :=
  Classical.choice <| Cardinal.eq.mp <| by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self (Cardinal.aleph0_le_mk X)]

/-- Projection transformation $\widetilde{\alpha} = \widetilde{\nu}\pi_1 \in \mathcal{DBL}_X$
(`main.tex:1062`). -/
noncomputable def tildeAlpha (X : Type u) [Infinite X] : Transf X :=
  Transf.ofFn fun x ↦ (tildeNu X x).1

@[simp] theorem toFn_tildeAlpha (X : Type u) [Infinite X] (x : X) :
    (tildeAlpha X).toFn x = (tildeNu X x).1 := rfl

/-- Projection transformation $\widetilde{\beta} = \widetilde{\nu}\pi_2 \in \mathcal{DBL}_X$
(`main.tex:1062`). -/
noncomputable def tildeBeta (X : Type u) [Infinite X] : Transf X :=
  Transf.ofFn fun x ↦ (tildeNu X x).2

@[simp] theorem toFn_tildeBeta (X : Type u) [Infinite X] (x : X) :
    (tildeBeta X).toFn x = (tildeNu X x).2 := rfl

theorem tildeAlpha_mem_dualBaerLevi (X : Type u) [Infinite X] :
    tildeAlpha X ∈ dualBaerLevi X := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty X)
  refine ⟨fun x ↦ ⟨(tildeNu X).symm (x, y₀), by simp⟩, fun x ↦ ?_⟩
  let e : X ≃ ↑((tildeAlpha X).fiber x) :=
    { toFun := fun y ↦ ⟨(tildeNu X).symm (x, y), by simp [Transf.fiber_def]⟩
      invFun := fun u ↦ (tildeNu X u.1).2
      left_inv := fun y ↦ by simp
      right_inv := fun u ↦ Subtype.ext <| by
        have hx : (tildeNu X u.1).1 = x := u.2
        have hp : (x, (tildeNu X u.1).2) = tildeNu X u.1 := Prod.ext hx.symm rfl
        dsimp only
        rw [hp, (tildeNu X).symm_apply_apply] }
  exact Cardinal.mk_congr e.symm

theorem tildeBeta_mem_dualBaerLevi (X : Type u) [Infinite X] :
    tildeBeta X ∈ dualBaerLevi X := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  refine ⟨fun y ↦ ⟨(tildeNu X).symm (x₀, y), by simp⟩, fun y ↦ ?_⟩
  let e : X ≃ ↑((tildeBeta X).fiber y) :=
    { toFun := fun x ↦ ⟨(tildeNu X).symm (x, y), by simp [Transf.fiber_def]⟩
      invFun := fun u ↦ (tildeNu X u.1).1
      left_inv := fun x ↦ by simp
      right_inv := fun u ↦ Subtype.ext <| by
        have hy : (tildeNu X u.1).2 = y := u.2
        have hp : ((tildeNu X u.1).1, y) = tildeNu X u.1 := Prod.ext rfl hy.symm
        dsimp only
        rw [hp, (tildeNu X).symm_apply_apply] }
  exact Cardinal.mk_congr e.symm

/-- Pairing transformation $\widetilde{\gamma}(\theta, \varphi)(x) =
(x\theta, x\varphi)\widetilde{\nu}^{-1} \in \mathcal{T}_X$ (`main.tex:1063`). -/
noncomputable def tildeGamma {X : Type u} [Infinite X] (θ φ : Transf X) : Transf X :=
  Transf.ofFn fun x ↦ (tildeNu X).symm (θ.toFn x, φ.toFn x)

@[simp] theorem toFn_tildeGamma {X : Type u} [Infinite X] (θ φ : Transf X) (x : X) :
    (tildeGamma θ φ).toFn x = (tildeNu X).symm (θ.toFn x, φ.toFn x) := rfl

@[simp] theorem tildeGamma_mul_tildeAlpha {X : Type u} [Infinite X] (θ φ : Transf X) :
    tildeGamma θ φ * tildeAlpha X = θ := by
  ext x
  simp [tildeGamma, tildeAlpha]

@[simp] theorem tildeGamma_mul_tildeBeta {X : Type u} [Infinite X] (θ φ : Transf X) :
    tildeGamma θ φ * tildeBeta X = φ := by
  ext x
  simp [tildeGamma, tildeBeta]

theorem tildeGamma_injective_iff {X : Type u} [Infinite X] (θ φ : Transf X) :
    Function.Injective (tildeGamma θ φ).toFn ↔
      ∀ x y : X, θ.toFn x = θ.toFn y → φ.toFn x = φ.toFn y → x = y := by
  refine ⟨fun hinj x y h1 h2 ↦ hinj ?_, fun h x y heq ↦ ?_⟩
  · simp [tildeGamma, h1, h2]
  · have hp := (tildeNu X).symm.injective heq
    exact h x y (Prod.mk.inj hp).1 (Prod.mk.inj hp).2

/-! ### Table 2 and Section 2.3 Consequences (`main.tex:620-645`) -/

/-- $\mathcal{T}_X$ has monogenic diagonal right and left acts and `D_r = D_l = 1`
(`Table 2` row 4, `main.tex:629, 644, 732, 1064`). -/
theorem transf_diagonalActs_and_diameters (X : Type u) [Infinite X] :
    IsDiagonalRightMonogenic (Transf X) ∧
      IsDiagonalLeftMonogenic (Transf X) ∧
      rightDiameter (Transf X) = 1 ∧
      leftDiameter (Transf X) = 1 := by
  obtain ⟨hrM, hrD⟩ := rightDiameter_eq_one_of_monoid_pair
    (u := hatAlpha X) (v := hatBeta X)
    (fun θ φ ↦ ⟨hatGamma θ φ, hatAlpha_mul_hatGamma θ φ, hatBeta_mul_hatGamma θ φ⟩)
  obtain ⟨hlM, hlD⟩ := leftDiameter_eq_one_of_monoid_pair
    (u := tildeAlpha X) (v := tildeBeta X)
    (fun θ φ ↦ ⟨tildeGamma θ φ, tildeGamma_mul_tildeAlpha θ φ, tildeGamma_mul_tildeBeta θ φ⟩)
  exact ⟨hrM, hlM, hrD, hlD⟩

/-- $\mathcal{F}_X$ has monogenic diagonal right act and right diameter `1` (`Table 2` row 6,
`main.tex:631, 644, 732`). -/
theorem finiteToOneSubmonoid_diagonalRight_and_diameter (X : Type u) [Infinite X] :
    IsDiagonalRightMonogenic (finiteToOneSubmonoid X) ∧
      rightDiameter (finiteToOneSubmonoid X) = 1 := by
  have haF : hatAlpha X ∈ finiteToOneSubmonoid X := fun y ↦
    Set.Subsingleton.finite fun _ hu₁ _ hu₂ ↦ hatAlpha_injective X (hu₁.trans hu₂.symm)
  have hbF : hatBeta X ∈ finiteToOneSubmonoid X := fun y ↦
    Set.Subsingleton.finite fun _ hu₁ _ hu₂ ↦ hatBeta_injective X (hu₁.trans hu₂.symm)
  have : Nontrivial (finiteToOneSubmonoid X) :=
    ⟨⟨⟨hatAlpha X, haF⟩, ⟨hatBeta X, hbF⟩, fun h ↦ by
      obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
      have heq := congrFun (congrArg (Transf.toFn ∘ Subtype.val) h) x₀
      exact Set.disjoint_left.mp (disjoint_im_hatAlpha_hatBeta X) ⟨x₀, rfl⟩ ⟨x₀, heq.symm⟩⟩⟩
  refine rightDiameter_eq_one_of_monoid_pair
    (u := ⟨hatAlpha X, haF⟩) (v := ⟨hatBeta X, hbF⟩) fun θ φ ↦ ?_
  have hgF : hatGamma θ.1 φ.1 ∈ finiteToOneSubmonoid X := fun y ↦ by
    have hsub : (hatGamma θ.1 φ.1).fiber y ⊆
        ((hatAlpha X).toFn '' θ.1.fiber y) ∪ ((hatBeta X).toFn '' φ.1.fiber y) := by
      intro x hx
      rcases (im_hatAlpha_union_im_hatBeta X ▸ Set.mem_univ x) with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · have hy : θ.1.toFn u = y := (toFn_hatGamma_of_mem_hatAlpha θ.1 φ.1 rfl).symm.trans hx
        exact Or.inl ⟨u, hy, rfl⟩
      · have hy : φ.1.toFn u = y := (toFn_hatGamma_of_mem_hatBeta θ.1 φ.1 rfl).symm.trans hx
        exact Or.inr ⟨u, hy, rfl⟩
    exact (((θ.2 y).image _).union ((φ.2 y).image _)).subset hsub
  exact ⟨⟨hatGamma θ.1 φ.1, hgF⟩,
    Subtype.ext (hatAlpha_mul_hatGamma θ.1 φ.1),
    Subtype.ext (hatBeta_mul_hatGamma θ.1 φ.1)⟩

/-- $\mathcal{B}_X$ has monogenic diagonal right and left acts and `D_r = D_l = 1`
(`Table 2` row 1, `main.tex:626, 644`). -/
theorem binaryRel_diagonalActs_and_diameters (X : Type u) [Infinite X] :
    IsDiagonalRightMonogenic (BinaryRel X) ∧
      IsDiagonalLeftMonogenic (BinaryRel X) ∧
      rightDiameter (BinaryRel X) = 1 ∧
      leftDiameter (BinaryRel X) = 1 := by
  let u : BinaryRel X := Transf.toBinaryRelHom X (hatAlpha X)
  let v : BinaryRel X := Transf.toBinaryRelHom X (hatBeta X)
  have hpair : ∀ θ φ : BinaryRel X, ∃ s : BinaryRel X, u * s = θ ∧ v * s = φ := fun θ φ ↦ by
    let s : BinaryRel X := ⟨(star u * θ).toSetRel ∪ (star v * φ).toSetRel⟩
    refine ⟨s, BinaryRel.ext ?_, BinaryRel.ext ?_⟩
    · ext ⟨x, y⟩
      simp only [BinaryRel.mem_mul_iff, s, Set.mem_union, BinaryRel.mem_star_iff, u, v,
        Transf.mem_toBinaryRelHom_iff]
      constructor
      · rintro ⟨z, rfl, (⟨x', hx', hθ⟩ | ⟨x', hx', _⟩)⟩
        · obtain rfl := hatAlpha_injective X hx'
          exact hθ
        · exact (Set.disjoint_left.mp (disjoint_im_hatAlpha_hatBeta X)
            ⟨x, rfl⟩ ⟨x', hx'⟩).elim
      · intro hθ
        exact ⟨(hatAlpha X).toFn x, rfl, Or.inl ⟨x, rfl, hθ⟩⟩
    · ext ⟨x, y⟩
      simp only [BinaryRel.mem_mul_iff, s, Set.mem_union, BinaryRel.mem_star_iff, u, v,
        Transf.mem_toBinaryRelHom_iff]
      constructor
      · rintro ⟨z, rfl, (⟨x', hx', _⟩ | ⟨x', hx', hφ⟩)⟩
        · exact (Set.disjoint_left.mp (disjoint_im_hatAlpha_hatBeta X)
            ⟨x', hx'⟩ ⟨x, rfl⟩).elim
        · obtain rfl := hatBeta_injective X hx'
          exact hφ
      · intro hφ
        exact ⟨(hatBeta X).toFn x, rfl, Or.inr ⟨x, rfl, hφ⟩⟩
  obtain ⟨hrM, hrD⟩ := rightDiameter_eq_one_of_monoid_pair hpair
  obtain ⟨hlM, hlD⟩ := leftDiameter_eq_one_of_monoid_pair
    (u := star u) (v := star v) fun θ φ ↦ by
      obtain ⟨s, hs1, hs2⟩ := hpair (star θ) (star φ)
      refine ⟨star s, ?_, ?_⟩
      · rw [← star_mul, hs1, star_star]
      · rw [← star_mul, hs2, star_star]
  exact ⟨hrM, hlM, hrD, hlD⟩

/-- $\mathcal{PT}_X$ has monogenic diagonal right and left acts and `D_r = D_l = 1`
(`Table 2` row 2, `main.tex:627, 644`). -/
theorem partialTransf_diagonalActs_and_diameters (X : Type u) [Infinite X] :
    IsDiagonalRightMonogenic (BinaryRel.PartialTransf X) ∧
      IsDiagonalLeftMonogenic (BinaryRel.PartialTransf X) ∧
      rightDiameter (BinaryRel.PartialTransf X) = 1 ∧
      leftDiameter (BinaryRel.PartialTransf X) = 1 := by
  have : Nontrivial (BinaryRel.PartialTransf X) := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    refine ⟨⟨⟨BinaryRel.emptyRel X, fun _ _ _ h _ ↦ h.elim⟩, 1, fun h ↦ ?_⟩⟩
    have hx : (x₀, x₀) ∈ (1 : BinaryRel X).toSetRel := rfl
    have hval : BinaryRel.emptyRel X = 1 := congrArg Subtype.val h
    rw [← hval] at hx
    exact hx
  let uR : BinaryRel.PartialTransf X :=
    ⟨Transf.toBinaryRelHom X (hatAlpha X), fun _ _ _ h1 h2 ↦ h1.symm.trans h2⟩
  let vR : BinaryRel.PartialTransf X :=
    ⟨Transf.toBinaryRelHom X (hatBeta X), fun _ _ _ h1 h2 ↦ h1.symm.trans h2⟩
  obtain ⟨hrM, hrD⟩ := rightDiameter_eq_one_of_monoid_pair (u := uR) (v := vR) fun θ φ ↦ by
    let sRel : BinaryRel X := ⟨(star uR.1 * θ.1).toSetRel ∪ (star vR.1 * φ.1).toSetRel⟩
    have hsPT : BinaryRel.IsPartialTransf sRel := by
      rintro z y₁ y₂ (⟨x₁, hx₁, hy₁⟩ | ⟨x₁, hx₁, hy₁⟩) (⟨x₂, hx₂, hy₂⟩ | ⟨x₂, hx₂, hy₂⟩)
      · obtain rfl := hatAlpha_injective X (hx₁.trans hx₂.symm)
        exact θ.2 hy₁ hy₂
      · exact (Set.disjoint_left.mp (disjoint_im_hatAlpha_hatBeta X)
          ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩).elim
      · exact (Set.disjoint_left.mp (disjoint_im_hatAlpha_hatBeta X)
          ⟨x₂, hx₂⟩ ⟨x₁, hx₁⟩).elim
      · obtain rfl := hatBeta_injective X (hx₁.trans hx₂.symm)
        exact φ.2 hy₁ hy₂
    refine ⟨⟨sRel, hsPT⟩, Subtype.ext (BinaryRel.ext ?_), Subtype.ext (BinaryRel.ext ?_)⟩
    · ext ⟨x, y⟩
      simp only [Submonoid.coe_mul, BinaryRel.mem_mul_iff, sRel, Set.mem_union,
        BinaryRel.mem_star_iff, uR, vR, Transf.mem_toBinaryRelHom_iff]
      exact ⟨fun ⟨_, rfl, h⟩ ↦ h.elim
          (fun ⟨x', hx', hθ⟩ ↦ by obtain rfl := hatAlpha_injective X hx'; exact hθ)
          (fun ⟨x', hx', _⟩ ↦ (Set.disjoint_left.mp (disjoint_im_hatAlpha_hatBeta X)
            ⟨x, rfl⟩ ⟨x', hx'⟩).elim),
        fun hθ ↦ ⟨(hatAlpha X).toFn x, rfl, Or.inl ⟨x, rfl, hθ⟩⟩⟩
    · ext ⟨x, y⟩
      simp only [Submonoid.coe_mul, BinaryRel.mem_mul_iff, sRel, Set.mem_union,
        BinaryRel.mem_star_iff, uR, vR, Transf.mem_toBinaryRelHom_iff]
      exact ⟨fun ⟨_, rfl, h⟩ ↦ h.elim
          (fun ⟨x', hx', _⟩ ↦ (Set.disjoint_left.mp (disjoint_im_hatAlpha_hatBeta X)
            ⟨x', hx'⟩ ⟨x, rfl⟩).elim)
          (fun ⟨x', hx', hφ⟩ ↦ by obtain rfl := hatBeta_injective X hx'; exact hφ),
        fun hφ ↦ ⟨(hatBeta X).toFn x, rfl, Or.inr ⟨x, rfl, hφ⟩⟩⟩
  have hcardOpt : #(Option X × Option X) = #X := by
    have hopt : #(Option X) = #X := by
      rw [Cardinal.mk_option]
      exact Cardinal.add_eq_left (Cardinal.aleph0_le_mk X)
        (Cardinal.one_le_aleph0.trans (Cardinal.aleph0_le_mk X))
    rw [Cardinal.mk_prod, Cardinal.lift_id, hopt, Cardinal.mul_eq_self (Cardinal.aleph0_le_mk X)]
  have eOpt : X ≃ Option X × Option X := Classical.choice (Cardinal.eq.mp hcardOpt.symm)
  let uL : BinaryRel.PartialTransf X :=
    ⟨⟨{ p : X × X | (eOpt p.1).1 = some p.2 }⟩,
      fun _ _ _ h1 h2 ↦ Option.some.inj (h1.symm.trans h2)⟩
  let vL : BinaryRel.PartialTransf X :=
    ⟨⟨{ p : X × X | (eOpt p.1).2 = some p.2 }⟩,
      fun _ _ _ h1 h2 ↦ Option.some.inj (h1.symm.trans h2)⟩
  obtain ⟨hlM, hlD⟩ := leftDiameter_eq_one_of_monoid_pair (u := uL) (v := vL) fun θ φ ↦ by
    classical
    let optEval : BinaryRel.PartialTransf X → X → Option X := fun ψ x ↦
      if h : ∃ y : X, (x, y) ∈ ψ.1.toSetRel then some (Classical.choose h) else none
    have hoptEval : ∀ (ψ : BinaryRel.PartialTransf X) (x y : X),
        optEval ψ x = some y ↔ (x, y) ∈ ψ.1.toSetRel := fun ψ x y ↦ by
      dsimp only [optEval]
      constructor
      · intro h
        split_ifs at h with hex
        obtain rfl := Option.some.inj h
        exact Classical.choose_spec hex
      · intro hxy
        have hex : ∃ y' : X, (x, y') ∈ ψ.1.toSetRel := ⟨y, hxy⟩
        simp only [hex, ↓reduceDIte]
        exact congrArg some (ψ.2 (Classical.choose_spec hex) hxy)
    let gfn : X → X := fun x ↦ eOpt.symm (optEval θ x, optEval φ x)
    let gPT : BinaryRel.PartialTransf X :=
      ⟨Transf.toBinaryRelHom X (Transf.ofFn gfn), fun _ _ _ h1 h2 ↦ h1.symm.trans h2⟩
    refine ⟨gPT, Subtype.ext (BinaryRel.ext ?_), Subtype.ext (BinaryRel.ext ?_)⟩
    · ext ⟨x, y⟩
      simp only [Submonoid.coe_mul, BinaryRel.mem_mul_iff, gPT, uL,
        Transf.mem_toBinaryRelHom_iff, Transf.toFn_ofFn, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, rfl, hy⟩ ↦ (hoptEval θ x y).mp (by simpa [gfn] using hy),
        fun hxy ↦ ⟨gfn x, rfl, by simp [gfn, (hoptEval θ x y).mpr hxy]⟩⟩
    · ext ⟨x, y⟩
      simp only [Submonoid.coe_mul, BinaryRel.mem_mul_iff, gPT, vL,
        Transf.mem_toBinaryRelHom_iff, Transf.toFn_ofFn, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, rfl, hy⟩ ↦ (hoptEval φ x y).mp (by simpa [gfn] using hy),
        fun hxy ↦ ⟨gfn x, rfl, by simp [gfn, (hoptEval φ x y).mpr hxy]⟩⟩
  exact ⟨hrM, hlM, hrD, hlD⟩

/-- $\mathcal{I}_X$ (`PartialPerm X`) has neither diagonal right act nor diagonal left act finitely
generated, and has `D_r(\mathcal{I}_X) = 2` and `D_l(\mathcal{I}_X) = 2` (`Table 2` row 3,
`main.tex:628, 644-645`). -/
theorem partialPerm_diagonalActs_and_diameters (X : Type u) [Infinite X] :
    ¬ IsDiagonalRightFG (PartialPerm X) ∧
      ¬ IsDiagonalLeftFG (PartialPerm X) ∧
      rightDiameter (PartialPerm X) = 2 ∧
      leftDiameter (PartialPerm X) = 2 := by
  have h1_eq : (1 : PartialPerm X) = ⟨PEquiv.refl X⟩ := by
    apply le_antisymm
    · refine PartialPerm.le_iff_mem.mpr fun a b hb ↦ ?_
      have hidem : (1 : PartialPerm X) ∈ idempotents (PartialPerm X) := mul_one 1
      obtain rfl := PartialPerm.mem_idempotents_iff_eq.mp hidem a b hb
      simp
    · have hrefl : (⟨PEquiv.refl X⟩ : PartialPerm X) ∈ idempotents (PartialPerm X) :=
        PartialPerm.mem_idempotents_iff_eq.mpr fun a b hb ↦ by simpa [eq_comm] using hb
      exact (Pseudogroup.mem_idempotents_iff_le_one (P := PartialPerm X)).mp hrefl
  have hinv_unique : ∀ α γ : PartialPerm X, α * γ = 1 → γ = star α := fun α γ h ↦ by
    rw [h1_eq] at h
    refine PartialPerm.ext_mem_iff fun z y ↦ ?_
    have hyy : y ∈ (α * γ).toPEquiv y := by rw [h]; simp
    obtain ⟨z', hz'α, hyγ⟩ := (PEquiv.mem_trans _ _ _ _).mp hyy
    simp only [PartialPerm.toPEquiv_star, PEquiv.mem_iff_mem]
    constructor
    · intro hyz
      obtain rfl : z = z' := γ.toPEquiv.inj hyz hyγ
      exact hz'α
    · intro hzy
      obtain rfl : z' = z := Option.some.inj (hz'α.symm.trans hzy)
      exact hyγ
  have hinf : Infinite (PartialPerm X) := by
    classical
    refine Infinite.of_injective (fun x : X ↦ (⟨PEquiv.single x x⟩ : PartialPerm X))
      fun x₁ x₂ h ↦ ?_
    have hx1 : (PEquiv.single x₁ x₁) x₁ = (PEquiv.single x₂ x₂) x₁ :=
      congrArg (fun p : PartialPerm X ↦ p.toPEquiv x₁) h
    rw [PEquiv.single_apply] at hx1
    by_contra hne
    rw [PEquiv.single_apply_of_ne (Ne.symm hne)] at hx1
    cases hx1
  have : Nontrivial (PartialPerm X) := inferInstance
  have hnotR : ¬ IsDiagonalRightFG (PartialPerm X) := by
    rintro ⟨U, hUfin, hUgen⟩
    have hsub : (Set.univ : Set (PartialPerm X)) ⊆
        (fun p : PartialPerm X × PartialPerm X ↦ p.2 * star p.1) '' U := by
      intro φ _
      obtain ⟨u, v, huv, s, hu1, hvφ⟩ := hUgen 1 φ
      rw [rmulOne_eq_mul_fold] at hu1 hvφ
      have hs : foldWithOneHom s = star u := hinv_unique u (foldWithOneHom s) hu1
      exact ⟨(u, v), huv, by rw [← hvφ, hs]⟩
    have hfinUniv : (Set.univ : Set (PartialPerm X)).Finite := (hUfin.image _).subset hsub
    have : Finite (PartialPerm X) := Set.finite_univ_iff.mp hfinUniv
    exact not_finite (PartialPerm X)
  let starOpEquiv : PartialPerm X ≃* (PartialPerm X)ᵐᵒᵖ :=
    { toFun := fun f ↦ MulOpposite.op (star f)
      invFun := fun f ↦ star f.unop
      left_inv := fun f ↦ star_star f
      right_inv := fun f ↦ MulOpposite.unop_injective (star_star f.unop)
      map_mul' := fun f g ↦ by rw [star_mul, MulOpposite.op_mul] }
  have hDr : rightDiameter (PartialPerm X) = 2 := by
    obtain ⟨_, hle2⟩ := isRightUniversalFG_and_diameter_le_two_of_isLeftZero
      (emptyPartialPerm X) emptyPartialPerm_mul
    have hge1 : (1 : ℕ∞) ≤ rightDiameter (PartialPerm X) := one_le_rightDiameter
    have hne1 : rightDiameter (PartialPerm X) ≠ 1 :=
      mt isDiagonalRightFG_iff_rightDiameter_eq_one.mpr hnotR
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (hle2.trans_lt (ENat.natCast_lt_top 2)).ne
    rw [← hd] at hge1 hle2 hne1 ⊢
    have hd1 : 1 ≤ d := by exact_mod_cast hge1
    have hd2 : d ≤ 2 := by exact_mod_cast hle2
    have hdne : d ≠ 1 := fun h ↦ hne1 (by simp [h])
    have hdeq : d = 2 := by omega
    simp [hdeq]
  have hDl : leftDiameter (PartialPerm X) = 2 := by
    rw [leftDiameter_eq_rightDiameter_op, ← rightDiameter_congr starOpEquiv, hDr]
  have hnotL : ¬ IsDiagonalLeftFG (PartialPerm X) := by
    rw [isDiagonalLeftFG_iff_leftDiameter_eq_one, hDl]
    decide
  exact ⟨hnotR, hnotL, hDr, hDl⟩

/-- $\mathcal{S}_X$ is uncountable (and hence infinite) for any infinite set `X`. -/
theorem not_countable_symSubmonoid (X : Type u) [Infinite X] :
    ¬ Countable (symSubmonoid X) := by
  classical
  let ι : ℕ ↪ X := Infinite.natEmbedding X
  let pairOf : Set ℕ → X → X := fun A x ↦
    if h : ∃ n : ℕ, ι n = x then
      if Classical.choose h / 2 ∈ A then
        if Classical.choose h % 2 = 0 then ι (Classical.choose h + 1)
        else ι (Classical.choose h - 1)
      else x
    else x
  have hpair_inv : ∀ (A : Set ℕ) (x : X), pairOf A (pairOf A x) = x := fun A x ↦ by
    dsimp only [pairOf]
    by_cases hx : ∃ n : ℕ, ι n = x
    · rcases hx with ⟨n, rfl⟩
      have hex : ∃ m : ℕ, ι m = ι n := ⟨n, rfl⟩
      have hch : Classical.choose hex = n := ι.injective (Classical.choose_spec hex)
      simp only [hex, ↓reduceDIte, hch]
      by_cases hA : n / 2 ∈ A
      · simp only [hA, ↓reduceIte]
        by_cases hmod : n % 2 = 0
        · simp only [hmod, ↓reduceIte]
          have hx' : ∃ m : ℕ, ι m = ι (n + 1) := ⟨n + 1, rfl⟩
          have hm : Classical.choose hx' = n + 1 := ι.injective (Classical.choose_spec hx')
          have hdiv : (n + 1) / 2 = n / 2 := by omega
          have hmod' : ¬ (n + 1) % 2 = 0 := by omega
          simp only [hx', ↓reduceDIte, hm, hdiv, hA, hmod', ↓reduceIte]
          rfl
        · simp only [hmod, ↓reduceIte]
          have hx' : ∃ m : ℕ, ι m = ι (n - 1) := ⟨n - 1, rfl⟩
          have hm : Classical.choose hx' = n - 1 := ι.injective (Classical.choose_spec hx')
          have hdiv : (n - 1) / 2 = n / 2 := by omega
          have hmod' : (n - 1) % 2 = 0 := by omega
          simp only [hx', ↓reduceDIte, hm, hdiv, hA, hmod', ↓reduceIte]
          exact congrArg ι (by omega : n - 1 + 1 = n)
      · simp only [hA, ↓reduceIte, hex, ↓reduceDIte, hch]
    · simp only [hx, ↓reduceDIte]
  let emb : Set ℕ → symSubmonoid X := fun A ↦
    ⟨Transf.ofFn (pairOf A), Function.Involutive.bijective (hpair_inv A)⟩
  have hemb_inj : Function.Injective emb := fun A₁ A₂ h ↦ by
    ext k
    have hk := congrFun (congrArg (Transf.toFn ∘ Subtype.val) h) (ι (2 * k))
    change pairOf A₁ (ι (2 * k)) = pairOf A₂ (ι (2 * k)) at hk
    have hex : ∃ n : ℕ, ι n = ι (2 * k) := ⟨2 * k, rfl⟩
    have hch : Classical.choose hex = 2 * k := ι.injective (Classical.choose_spec hex)
    dsimp only [pairOf] at hk
    simp only [hex, ↓reduceDIte, hch] at hk
    have hdiv : 2 * k / 2 = k := by omega
    have hmod : 2 * k % 2 = 0 := by omega
    rw [hdiv, hmod] at hk
    constructor
    · intro hk1
      by_contra hk2
      simp only [hk1, hk2, ↓reduceIte] at hk
      exact absurd (ι.injective hk) (by omega)
    · intro hk2
      by_contra hk1
      simp only [hk1, hk2, ↓reduceIte] at hk
      exact absurd (ι.injective hk) (by omega)
  intro hcnt
  have : Countable (Set ℕ) := hemb_inj.countable
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Set ℕ)
  let D : Set ℕ := { n : ℕ | ∀ A : Set ℕ, f A = n → n ∉ A }
  have hD : f D ∈ D ↔ f D ∉ D :=
    ⟨fun h ↦ h D rfl, fun h A hA ↦ by obtain rfl := hf hA; exact h⟩
  by_cases hmem : f D ∈ D
  · exact hD.mp hmem hmem
  · exact hmem (hD.mpr hmem)

instance instInfiniteSymSubmonoid (X : Type u) [Infinite X] : Infinite (symSubmonoid X) := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  exact not_countable_symSubmonoid X inferInstance

/-- Every subsemigroup $S \le \mathcal{I}\mathit{nj}_X$ is $\mathcal{R}^*$-simple
(`main.tex:1056`). -/
theorem isRStarSimple_of_le_injSubmonoid {X : Type u} {S : Subsemigroup (Transf X)}
    (hS : S ≤ (injSubmonoid X).toSubsemigroup) : IsRStarSimple S := by
  intro a b x y
  let toTransf : WithOne S → Transf X := WithOne.recOneCoe (1 : Transf X) Subtype.val
  have hcancel : ∀ (c : S) (u v : WithOne S),
      u * (c : WithOne S) = v * (c : WithOne S) ↔ toTransf u = toTransf v := fun c u v ↦ by
    cases u with
    | one =>
      cases v with
      | one => simp only [toTransf]
      | coe d =>
        simp only [toTransf, WithOne.recOneCoe_one, WithOne.recOneCoe_coe, one_mul,
          ← WithOne.coe_mul, WithOne.coe_inj]
        refine ⟨fun h ↦ Transf.ext fun z ↦ ?_, fun h ↦ Subtype.ext (Transf.ext fun z ↦ ?_)⟩
        · exact (hS c.2) (congrFun (congrArg (Transf.toFn ∘ Subtype.val) h) z)
        · exact congrArg c.1.toFn (congrFun (congrArg Transf.toFn h) z)
    | coe d₁ =>
      cases v with
      | one =>
        simp only [toTransf, WithOne.recOneCoe_one, WithOne.recOneCoe_coe, one_mul,
          ← WithOne.coe_mul, WithOne.coe_inj]
        refine ⟨fun h ↦ Transf.ext fun z ↦ ?_, fun h ↦ Subtype.ext (Transf.ext fun z ↦ ?_)⟩
        · exact (hS c.2) (congrFun (congrArg (Transf.toFn ∘ Subtype.val) h) z)
        · exact congrArg c.1.toFn (congrFun (congrArg Transf.toFn h) z)
      | coe d₂ =>
        simp only [toTransf, WithOne.recOneCoe_coe, ← WithOne.coe_mul, WithOne.coe_inj]
        refine ⟨fun h ↦ Transf.ext fun z ↦ ?_, fun h ↦ ?_⟩
        · exact (hS c.2) (congrFun (congrArg (Transf.toFn ∘ Subtype.val) h) z)
        · obtain rfl : d₁ = d₂ := Subtype.ext h
          rfl
  exact (hcancel a x y).trans (hcancel b x y).symm

/-- Every subsemigroup $S \le \mathcal{S}\mathit{urj}_X$ is $\mathcal{L}^*$-simple
(`main.tex:716`). -/
theorem isLStarSimple_of_le_surjSubmonoid {X : Type u} {S : Subsemigroup (Transf X)}
    (hS : S ≤ (surjSubmonoid X).toSubsemigroup) : IsLStarSimple S := by
  intro a b x y
  let toTransf : WithOne S → Transf X := WithOne.recOneCoe (1 : Transf X) Subtype.val
  have hcancel : ∀ (c : S) (u v : WithOne S),
      (c : WithOne S) * u = (c : WithOne S) * v ↔ toTransf u = toTransf v := fun c u v ↦ by
    cases u with
    | one =>
      cases v with
      | one => simp only [toTransf]
      | coe d =>
        simp only [toTransf, WithOne.recOneCoe_one, WithOne.recOneCoe_coe, mul_one,
          ← WithOne.coe_mul, WithOne.coe_inj]
        refine ⟨fun h ↦ Transf.ext fun z ↦ ?_, fun h ↦ Subtype.ext (Transf.ext fun z ↦ ?_)⟩
        · obtain ⟨w, rfl⟩ := hS c.2 z
          exact congrFun (congrArg (Transf.toFn ∘ Subtype.val) h) w
        · exact congrFun (congrArg Transf.toFn h) (c.1.toFn z)
    | coe d₁ =>
      cases v with
      | one =>
        simp only [toTransf, WithOne.recOneCoe_one, WithOne.recOneCoe_coe, mul_one,
          ← WithOne.coe_mul, WithOne.coe_inj]
        refine ⟨fun h ↦ Transf.ext fun z ↦ ?_, fun h ↦ Subtype.ext (Transf.ext fun z ↦ ?_)⟩
        · obtain ⟨w, rfl⟩ := hS c.2 z
          exact congrFun (congrArg (Transf.toFn ∘ Subtype.val) h) w
        · exact congrFun (congrArg Transf.toFn h) (c.1.toFn z)
      | coe d₂ =>
        simp only [toTransf, WithOne.recOneCoe_coe, ← WithOne.coe_mul, WithOne.coe_inj]
        refine ⟨fun h ↦ Transf.ext fun z ↦ ?_, fun h ↦ ?_⟩
        · obtain ⟨w, rfl⟩ := hS c.2 z
          exact congrFun (congrArg (Transf.toFn ∘ Subtype.val) h) w
        · obtain rfl : d₁ = d₂ := Subtype.ext h
          rfl
  exact (hcancel a x y).trans (hcancel b x y).symm

/-- For any infinite subsemigroup $S \le \mathcal{I}\mathit{nj}_X$, neither the diagonal right act
nor the diagonal left act of $S$ is finitely generated (`Table 2` rows 5 & 7,
`main.tex:630, 632`). -/
theorem not_isDiagonalActsFG_of_infinite_le_injSubmonoid {X : Type u}
    {S : Subsemigroup (Transf X)} (hS : S ≤ (injSubmonoid X).toSubsemigroup) [Infinite S] :
    ¬ IsDiagonalRightFG S ∧ ¬ IsDiagonalLeftFG S := by
  refine ⟨?_, ?_⟩
  · rintro ⟨U, hUfin, hUgen⟩
    obtain ⟨θ₀⟩ := (inferInstance : Nonempty S)
    have hpair : ∀ φ : S, ∃ p : U,
        ∀ x : X, p.1.1.1.toFn x = p.1.2.1.toFn (φ.1.toFn x) := fun φ ↦ by
      obtain ⟨u, v, huv, s, hu, hv⟩ := hUgen (φ * θ₀) θ₀
      have hfn : ∀ x : X, u.1.toFn x = v.1.toFn (φ.1.toFn x) := fun x ↦ by
        cases s with
        | one =>
          rw [rmulOne_one] at hu hv
          subst hu hv
          rfl
        | coe c =>
          rw [rmulOne_coe] at hu hv
          apply hS c.2
          have hx1 := congrFun (congrArg (Transf.toFn ∘ Subtype.val) hu) x
          have hx2 := congrFun (congrArg (Transf.toFn ∘ Subtype.val) hv) (φ.1.toFn x)
          exact hx1.trans hx2.symm
      exact ⟨⟨(u, v), huv⟩, hfn⟩
    classical
    let f : S → U := fun φ ↦ Classical.choose (hpair φ)
    have hf_inj : Function.Injective f := fun φ₁ φ₂ hf ↦ by
      have h1 := Classical.choose_spec (hpair φ₁)
      have h2 := Classical.choose_spec (hpair φ₂)
      ext x
      have hv_inj := hS (f φ₁).1.2.2
      apply hv_inj
      dsimp only [f] at hf ⊢
      rw [← h1 x, hf, h2 x]
    have : Finite U := hUfin.to_subtype
    have : Finite S := Finite.of_injective f hf_inj
    exact not_finite S
  · intro hL
    have hD1 : leftDiameter S = 1 := isDiagonalLeftFG_iff_leftDiameter_eq_one.mp hL
    have hfin : Finite S :=
      (finite_iff_leftDiameter_lt_top_of_isRStarSimple (isRStarSimple_of_le_injSubmonoid hS)).mpr
        (hD1 ▸ ENat.natCast_lt_top 1)
    exact not_finite S

/-- For any infinite subsemigroup $S \le \mathcal{S}\mathit{urj}_X$, neither the diagonal right act
nor the diagonal left act of $S$ is finitely generated (`Table 2` row 8, `main.tex:633`). -/
theorem not_isDiagonalActsFG_of_infinite_le_surjSubmonoid {X : Type u}
    {S : Subsemigroup (Transf X)} (hS : S ≤ (surjSubmonoid X).toSubsemigroup) [Infinite S] :
    ¬ IsDiagonalRightFG S ∧ ¬ IsDiagonalLeftFG S := by
  refine ⟨?_, ?_⟩
  · intro hR
    have hD1 : rightDiameter S = 1 := isDiagonalRightFG_iff_rightDiameter_eq_one.mp hR
    have hfin : Finite S :=
      (finite_iff_rightDiameter_lt_top_of_isLStarSimple (isLStarSimple_of_le_surjSubmonoid hS)).mpr
        (hD1 ▸ ENat.natCast_lt_top 1)
    exact not_finite S
  · rintro ⟨U, hUfin, hUgen⟩
    obtain ⟨θ₀⟩ := (inferInstance : Nonempty S)
    let relOf : S × S → Set (X × X) := fun p ↦
      { q : X × X | ∃ w : X, p.1.1.toFn w = q.1 ∧ p.2.1.toFn w = q.2 }
    let gf : S → Set (X × X) := fun φ ↦ Function.graph φ.1.toFn
    have hsub : Set.range gf ⊆ relOf '' U := by
      rintro _ ⟨φ, rfl⟩
      obtain ⟨u, v, huv, s, hu, hv⟩ := hUgen θ₀ (θ₀ * φ)
      refine ⟨(u, v), huv, ?_⟩
      ext ⟨y, z⟩
      simp only [gf, relOf, Set.mem_ofPred_eq, Function.mem_graph]
      cases s with
      | one =>
        rw [lmulOne_one] at hu hv
        subst hu hv
        refine ⟨fun ⟨w, hw1, hw2⟩ ↦ ?_, fun h ↦ ?_⟩
        · rw [← hw2]
          change φ.1.toFn y = φ.1.toFn (u.1.toFn w)
          rw [hw1]
        · obtain ⟨w, hw⟩ := hS u.2 y
          refine ⟨w, hw, ?_⟩
          change φ.1.toFn (u.1.toFn w) = z
          rw [hw, h]
      | coe c =>
        rw [lmulOne_coe] at hu hv
        constructor
        · rintro ⟨w, rfl, rfl⟩
          obtain ⟨x, rfl⟩ := hS c.2 w
          have hx1 := congrFun (congrArg (Transf.toFn ∘ Subtype.val) hu) x
          have hx2 := congrFun (congrArg (Transf.toFn ∘ Subtype.val) hv) x
          dsimp only [Function.comp_apply, MulMemClass.coe_mul, Transf.toFn_mul_apply] at hx1 hx2
          rw [hx1]
          exact hx2.symm
        · rintro rfl
          obtain ⟨x, hx⟩ := hS θ₀.2 y
          refine ⟨c.1.toFn x, ?_, ?_⟩
          · have hx1 := congrFun (congrArg (Transf.toFn ∘ Subtype.val) hu) x
            exact hx1.trans hx
          · have hx2 := congrFun (congrArg (Transf.toFn ∘ Subtype.val) hv) x
            dsimp only [Function.comp_apply, MulMemClass.coe_mul, Transf.toFn_mul_apply] at hx2
            rw [hx2, hx]
    have hfinRange : (Set.range gf).Finite := (hUfin.image relOf).subset hsub
    have hinj : Function.Injective gf := fun φ₁ φ₂ h ↦
      Subtype.ext (Transf.ext (funext_iff.mp (Function.graph_injective h)))
    have : Finite ↑(Set.range gf) := hfinRange.to_subtype
    have : Finite S := Finite.of_injective (Set.rangeFactorization gf)
      fun a b hab ↦ hinj (congrArg Subtype.val hab)
    exact not_finite S

/-- Neither the diagonal right act nor the diagonal left act of
$\mathcal{T}_X \setminus \mathcal{I}\mathit{nj}_X$ is finitely generated (`Table 2` row 9,
`main.tex:634`). -/
theorem not_isDiagonalActsFG_nonInjSubsemigroup (X : Type u) [Infinite X] :
    ¬ IsDiagonalRightFG (nonInjSubsemigroup X) ∧
      ¬ IsDiagonalLeftFG (nonInjSubsemigroup X) := by
  have hta_mem : tildeAlpha X ∈ nonInjSubsemigroup X := by
    refine isCardTransitive_nonInjSubsemigroup X |> fun _ hinj ↦ ?_
    obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
    have h1 : (tildeAlpha X).toFn ((tildeNu X).symm (x₀, x₀)) = x₀ := by simp [tildeAlpha]
    have h2 : (tildeAlpha X).toFn ((tildeNu X).symm (x₀, x₁)) = x₀ := by simp [tildeAlpha]
    have heq := hinj (h1.trans h2.symm)
    exact hne (Prod.mk.inj ((tildeNu X).symm.injective heq)).2
  have htb_mem : tildeBeta X ∈ nonInjSubsemigroup X := by
    intro hinj
    obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
    have h1 : (tildeBeta X).toFn ((tildeNu X).symm (x₀, x₀)) = x₀ := by simp [tildeBeta]
    have h2 : (tildeBeta X).toFn ((tildeNu X).symm (x₁, x₀)) = x₀ := by simp [tildeBeta]
    have heq := hinj (h1.trans h2.symm)
    exact hne (Prod.mk.inj ((tildeNu X).symm.injective heq)).1
  refine ⟨?_, ?_⟩
  · rintro ⟨U, hUfin, hUgen⟩
    let S := nonInjSubsemigroup X
    let V : Set S := Prod.fst '' U
    have hVfin : V.Finite := hUfin.image Prod.fst
    have : Finite V := hVfin.to_subtype
    classical
    have hpair : ∀ v : V, ∃ p : X × X, p.1 ≠ p.2 ∧ v.1.1.toFn p.1 = v.1.1.toFn p.2 := fun v ↦ by
      by_contra hall
      push Not at hall
      exact v.1.2 fun x y hxy ↦ by_contra fun hne ↦ absurd hxy (hall (x, y) hne)
    let F : Set X := (⋃ v : V, {(Classical.choose (hpair v)).1, (Classical.choose (hpair v)).2})
    have hFfin : F.Finite := Set.finite_iUnion fun _ ↦ (Set.finite_singleton _).insert _
    have : Finite F := hFfin.to_subtype
    have hFlt : #F < #X := (Cardinal.lt_aleph0_of_finite F).trans_le (Cardinal.aleph0_le_mk X)
    let idF : PartialPerm X :=
      ⟨{ toFun := fun x ↦ if x ∈ F then some x else none
         invFun := fun x ↦ if x ∈ F then some x else none
         inv := fun x y ↦ by
           by_cases hx : x ∈ F <;> by_cases hy : y ∈ F
           · simp only [hx, hy, ↓reduceIte, Option.some.injEq, eq_comm]
           · simp only [hx, hy, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_iff]
             rintro rfl
             exact hy hx
           · simp only [hx, hy, ↓reduceIte, Option.some.injEq, reduceCtorEq, iff_false]
             rintro rfl
             exact hx hy
           · simp only [hx, hy, ↓reduceIte, reduceCtorEq] }⟩
    have hdomF : partialPermDom idF = F := by
      ext x; by_cases hx : x ∈ F <;> simp [partialPermDom_def, idF, hx]
    obtain ⟨θ, hθS, hθext⟩ := (isCardTransitive_of_lt_card_iff hFlt).mp
      (isCardTransitive_iff_forall_le.mp (isCardTransitive_nonInjSubsemigroup X) (#F) hFlt.le)
      idF (by rw [hdomF])
    obtain ⟨u, v, huv, s, hu, _⟩ := hUgen ⟨θ, hθS⟩ ⟨θ, hθS⟩
    let uV : V := ⟨u, ⟨(u, v), huv, rfl⟩⟩
    obtain ⟨hne, heq⟩ := Classical.choose_spec (hpair uV)
    set p := Classical.choose (hpair uV)
    have hp1 : p.1 ∈ F := Set.mem_iUnion.mpr ⟨uV, Or.inl rfl⟩
    have hp2 : p.2 ∈ F := Set.mem_iUnion.mpr ⟨uV, Or.inr rfl⟩
    have hθ1 : θ.toFn p.1 = p.1 := hθext p.1 p.1 (by simp [idF, hp1])
    have hθ2 : θ.toFn p.2 = p.2 := hθext p.2 p.2 (by simp [idF, hp2])
    have hus : (rmulOne u s).1.toFn p.1 = (rmulOne u s).1.toFn p.2 := by
      cases s with
      | one => exact heq
      | coe c => exact congrArg c.1.toFn heq
    rw [hu] at hus
    change θ.toFn p.1 = θ.toFn p.2 at hus
    rw [hθ1, hθ2] at hus
    exact hne hus
  · rintro ⟨U, hUfin, hUgen⟩
    let S := nonInjSubsemigroup X
    let b₀ : S := ⟨tildeBeta X, htb_mem⟩
    let f : symSubmonoid X → S × S := fun σ ↦
      (⟨tildeAlpha X * σ.1, fun hinj ↦ hta_mem fun x y hxy ↦ hinj (congrArg σ.1.toFn hxy)⟩, b₀)
    have hsub : Set.range f ⊆ U := by
      rintro _ ⟨σ, rfl⟩
      obtain ⟨u, v, huv, s, hu, hv⟩ := hUgen (f σ).1 (f σ).2
      cases s with
      | one =>
        rw [lmulOne_one] at hu hv
        subst hu hv
        exact huv
      | coe c =>
        exfalso
        apply c.2
        intro x y hxy
        have h1 : (tildeAlpha X * σ.1).toFn x = (tildeAlpha X * σ.1).toFn y := by
          rw [lmulOne_coe, ← Subtype.coe_inj] at hu
          have hx := congrFun (congrArg Transf.toFn hu.symm) x
          have hy := congrFun (congrArg Transf.toFn hu.symm) y
          dsimp only [f, MulMemClass.coe_mul, Transf.toFn_mul_apply] at hx hy ⊢
          rw [hx, hy, hxy]
        have h2 : (tildeBeta X).toFn x = (tildeBeta X).toFn y := by
          rw [lmulOne_coe, ← Subtype.coe_inj] at hv
          have hx := congrFun (congrArg Transf.toFn hv.symm) x
          have hy := congrFun (congrArg Transf.toFn hv.symm) y
          dsimp only [f, b₀, MulMemClass.coe_mul, Transf.toFn_mul_apply] at hx hy ⊢
          rw [hx, hy, hxy]
        have ha : (tildeAlpha X).toFn x = (tildeAlpha X).toFn y := σ.2.injective h1
        exact (tildeNu X).injective (Prod.ext ha h2)
    have hfinR : (Set.range f).Finite := hUfin.subset hsub
    have hf_inj : Function.Injective f := fun σ₁ σ₂ h ↦ by
      have h1 := congrArg (Subtype.val ∘ Prod.fst) h
      ext y
      obtain ⟨x, rfl⟩ := (tildeAlpha_mem_dualBaerLevi X).1 y
      exact congrFun (congrArg Transf.toFn h1) x
    have : Finite ↑(Set.range f) := hfinR.to_subtype
    have : Finite (symSubmonoid X) := Finite.of_injective (Set.rangeFactorization f)
      fun a b hab ↦ hf_inj (congrArg Subtype.val hab)
    exact not_finite (symSubmonoid X)

/-- Neither the diagonal right act nor the diagonal left act of
$\mathcal{T}_X \setminus \mathcal{S}\mathit{urj}_X$ is finitely generated (`Table 2` row 10,
`main.tex:635`). -/
theorem not_isDiagonalActsFG_nonSurjSubsemigroup (X : Type u) [Infinite X] :
    ¬ IsDiagonalRightFG (nonSurjSubsemigroup X) ∧
      ¬ IsDiagonalLeftFG (nonSurjSubsemigroup X) := by
  have ha_mem : hatAlpha X ∈ nonSurjSubsemigroup X := by
    intro hsurj
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    obtain ⟨u, hu⟩ := hsurj ((hatBeta X).toFn x₀)
    exact Set.disjoint_left.mp (disjoint_im_hatAlpha_hatBeta X) ⟨u, hu⟩ ⟨x₀, rfl⟩
  have hb_mem : hatBeta X ∈ nonSurjSubsemigroup X := by
    intro hsurj
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    obtain ⟨u, hu⟩ := hsurj ((hatAlpha X).toFn x₀)
    exact Set.disjoint_left.mp (disjoint_im_hatAlpha_hatBeta X) ⟨x₀, rfl⟩ ⟨u, hu⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨U, hUfin, hUgen⟩
    let S := nonSurjSubsemigroup X
    let b₀ : S := ⟨hatBeta X, hb_mem⟩
    let f : symSubmonoid X → S × S := fun σ ↦
      (⟨σ.1 * hatAlpha X, fun hsurj ↦ ha_mem fun y ↦ let ⟨x, hx⟩ := hsurj y; ⟨σ.1.toFn x, hx⟩⟩, b₀)
    have hsub : Set.range f ⊆ U := by
      rintro _ ⟨σ, rfl⟩
      obtain ⟨u, v, huv, s, hu, hv⟩ := hUgen (f σ).1 (f σ).2
      cases s with
      | one =>
        rw [rmulOne_one] at hu hv
        subst hu hv
        exact huv
      | coe c =>
        exfalso
        apply c.2
        intro y
        have hy : y ∈ (hatAlpha X).im ∪ (hatBeta X).im :=
          im_hatAlpha_union_im_hatBeta X ▸ Set.mem_univ y
        rcases hy with ⟨z, rfl⟩ | ⟨z, rfl⟩
        · obtain ⟨x, hx⟩ := σ.2.surjective z
          have h1 := congrFun (congrArg (Transf.toFn ∘ Subtype.val) hu) x
          dsimp only [f, rmulOne_coe, Function.comp_apply, MulMemClass.coe_mul,
            Transf.toFn_mul_apply] at h1
          rw [hx] at h1
          exact ⟨u.1.toFn x, h1⟩
        · have h2 := congrFun (congrArg (Transf.toFn ∘ Subtype.val) hv) z
          dsimp only [f, b₀, rmulOne_coe, Function.comp_apply, MulMemClass.coe_mul,
            Transf.toFn_mul_apply] at h2
          exact ⟨v.1.toFn z, h2⟩
    have hfinR : (Set.range f).Finite := hUfin.subset hsub
    have hf_inj : Function.Injective f := fun σ₁ σ₂ h ↦ by
      have h1 := congrArg (Subtype.val ∘ Prod.fst) h
      ext x
      exact hatAlpha_injective X (congrFun (congrArg Transf.toFn h1) x)
    have : Finite ↑(Set.range f) := hfinR.to_subtype
    have : Finite (symSubmonoid X) := Finite.of_injective (Set.rangeFactorization f)
      fun a b hab ↦ hf_inj (congrArg Subtype.val hab)
    exact not_finite (symSubmonoid X)
  · rintro ⟨U, hUfin, hUgen⟩
    let S := nonSurjSubsemigroup X
    let V : Set S := Prod.fst '' U
    have hVfin : V.Finite := hUfin.image Prod.fst
    have : Finite V := hVfin.to_subtype
    classical
    have hmiss : ∀ v : V, ∃ y : X, y ∉ v.1.1.im := fun v ↦ by
      by_contra hall
      push Not at hall
      exact v.1.2 fun y ↦ hall y
    let F : Set X := Set.range fun v : V ↦ Classical.choose (hmiss v)
    have hFfin : F.Finite := Set.finite_range _
    have : Finite F := hFfin.to_subtype
    have hFlt : #F < #X := (Cardinal.lt_aleph0_of_finite F).trans_le (Cardinal.aleph0_le_mk X)
    let idF : PartialPerm X :=
      ⟨{ toFun := fun x ↦ if x ∈ F then some x else none
         invFun := fun x ↦ if x ∈ F then some x else none
         inv := fun x y ↦ by
           by_cases hx : x ∈ F <;> by_cases hy : y ∈ F
           · simp only [hx, hy, ↓reduceIte, Option.some.injEq, eq_comm]
           · simp only [hx, hy, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_iff]
             rintro rfl
             exact hy hx
           · simp only [hx, hy, ↓reduceIte, Option.some.injEq, reduceCtorEq, iff_false]
             rintro rfl
             exact hx hy
           · simp only [hx, hy, ↓reduceIte, reduceCtorEq] }⟩
    have hdomF : partialPermDom idF = F := by
      ext x; by_cases hx : x ∈ F <;> simp [partialPermDom_def, idF, hx]
    obtain ⟨θ, hθS, hθext⟩ := (isCardTransitive_of_lt_card_iff hFlt).mp
      (isCardTransitive_iff_forall_le.mp (isCardTransitive_nonSurjSubsemigroup X) (#F) hFlt.le)
      idF (by rw [hdomF])
    obtain ⟨u, v, huv, s, hu, _⟩ := hUgen ⟨θ, hθS⟩ ⟨θ, hθS⟩
    let uV : V := ⟨u, ⟨(u, v), huv, rfl⟩⟩
    have hy_not : Classical.choose (hmiss uV) ∉ u.1.im := Classical.choose_spec (hmiss uV)
    set y := Classical.choose (hmiss uV)
    have hyF : y ∈ F := ⟨uV, rfl⟩
    have hθy : θ.toFn y = y := hθext y y (by simp [idF, hyF])
    have hy_in : y ∈ (lmulOne s u).1.im := by
      rw [hu]
      exact ⟨y, hθy⟩
    cases s with
    | one => exact hy_not hy_in
    | coe c =>
      obtain ⟨w, hw⟩ := hy_in
      exact hy_not ⟨c.1.toFn w, hw⟩

end Papers.arxiv_2310_07655

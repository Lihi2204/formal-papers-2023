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

public import Papers.arxiv_2310_07655.ClassicalDiagonalActs

/-!
# Transformation Semigroups: Right Ideals, Right Congruences, and Inducing Sequences

This module formalizes the first half of Section 3 of `arXiv:2310.07655`
(together with the Green's $\mathcal{J}(=\mathcal{R})$-order and minimal-ideal characterization on
$\mathcal{I}\mathit{nj}_X$ from Section 2.2, `main.tex:463-465`):

- Green's $\mathcal{R}$- and $\mathcal{J}$-orders on $\mathcal{I}\mathit{nj}_X$ and minimality of
  the Baer–Levi ideal $\mathcal{BL}_X$ (`injSubmonoid_rightIdeal_iff_card`,
  `baerLevi_minimal_rightIdeal_injSubmonoid`).
- Right-ideal generation of $\mathcal{T}_X \setminus \mathcal{S}\mathit{urj}_X$ by any element of
  $\mathcal{I}\mathit{nj}_X \setminus \mathcal{S}_X$ (`main.tex:652`) and non-finite-generation of
  $S^r$ for finitely transitive subsemigroups of $\mathcal{T}_X \setminus \mathcal{I}\mathit{nj}_X$.
- Alternating relational products $\Sigma(U) \subseteq \mathcal{B}_X$ (`sigmaRight`),
  non-countable/non-finite generation of $\omega_S^r$ on $\aleph_0$-transitive
  subsemigroups of $\mathcal{K}_X$ (`\label{thm:BL,w^rnotfg}` and Remark `main.tex:712-714`), and
  countability of subsemigroups of $\mathcal{S}\mathit{urj}_X$ with finitely generated $\omega_S^r$.
- $(\widehat{\alpha}, \widehat{\beta}, k)$-inducing sequences (`HasRightInducingSeq`), monogenicity
  of the diagonal right act of $\mathcal{H}_X$, Higgins's universal semigroup embedding into a
  bisimple monoid with monogenic diagonal right act (Corollary `main.tex:791-793`), and
  $D_r(\mathcal{T}_X \setminus \mathcal{S}\mathit{urj}_X) = 2$ (Theorem `main.tex:797-799`).

## Source correspondence

- `main.tex` (`arXiv:2310.07655`):
  - Section 2.2 (`main.tex:463-465`): `injSubmonoid_rightIdeal_iff_card`,
    `injSubmonoid_twoSidedIdeal_iff_card`, `baerLevi_minimal_rightIdeal_injSubmonoid`.
  - Section 3 (`main.tex:652`): `isRightGenSet_singleton_nonSurjSubsemigroup`,
    `isRightIdealFG_nonSurjSubsemigroup`.
  - `\label{thm:rnotfg}` (`main.tex:654-657`):
    `not_isRightIdealFG_of_isFinitelyTransitive_le_nonInj`, `nonInjSubsemigroup_not_isRightIdealFG`,
    `dualBaerLeviSubsemigroup_not_isRightIdealFG`.
  - `\label{prop:w^r}` (`main.tex:674-676`): `exists_sigmaRight_le_of_isRightUniversalSetGen`.
  - `\label{thm:BL,w^rnotfg}` & Remark (`main.tex:697-714`):
    `not_isRightUniversalCG_of_aleph0_transitive_le_kSubmonoid`,
    `not_isRightUniversalFG_of_aleph0_transitive_le_kSubmonoid`,
    `kSubmonoid_not_isRightUniversalFG`, `symSubmonoid_not_isRightUniversalFG`,
    `baerLeviSubsemigroup_not_isRightUniversalFG_of_lt`.
  - `\label{thm:surj,w^rnotfg}` (`main.tex:718-720`):
    `countable_of_le_surjSubmonoid_isRightUniversalFG`, `surjSubmonoid_not_isRightUniversalFG`,
    `dualBaerLeviSubsemigroup_not_isRightUniversalFG`, `dualBaerLeviWithOne_not_isRightUniversalFG`,
    `symUnionDualBaerLevi_not_isRightUniversalFG`.
  - `\label{lem:inducing,right}` & `\label{prop:rightdiameter}` (`main.tex:736-775`):
    `HasRightInducingSeq`, `StrictHatRightSeq`, `hasRightInducingSeq_iff_strictHatRightSeq`,
    `isRightUniversalGen_and_diameter_le_of_inducing`.
  - `\label{thm:H}`, Corollary, Theorem, and `\label{lem:BL}` (`main.tex:779-814`):
    `higginsSubmonoid_diagonalRight_and_diameter`,
    `exists_embedding_bisimple_monoid_diagonalRightMonogenic`,
    `rightDiameter_nonSurjSubsemigroup`, `exists_strictHatRightSeq_two_baerLevi`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_07655

open Cardinal Semigroup InverseSemigroup

universe u

/-! ### Preliminary Helpers on Countable Support and Finite Transitivity -/

/-- `supportSet U` is countable whenever `U` is countable. -/
theorem supportSet_countable {S : Type*} {U : Set (S × S)} (hcnt : U.Countable) :
    (supportSet U).Countable := by
  refine (hcnt.image Prod.fst |>.union (hcnt.image Prod.snd)).mono ?_
  intro v hv
  rcases mem_supportSet_iff.mp hv with ⟨u, h | h⟩
  · exact Or.inr ⟨(u, v), h, rfl⟩
  · exact Or.inl ⟨(v, u), h, rfl⟩

/-- Every finitely transitive subsemigroup of $\mathcal{T}_X$ on an infinite set `X` is
non-trivial. -/
theorem IsFinitelyTransitive.nontrivial {X : Type u} [Infinite X] {S : Subsemigroup (Transf X)}
    (hFT : IsFinitelyTransitive S) : Nontrivial S := by
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  have h1_lt : (1 : Cardinal.{u}) < #X :=
    Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_mk X)
  have h1_tr := (isCardTransitive_of_lt_card_iff h1_lt).mp (hFT 1 Cardinal.one_lt_aleph0)
  classical
  let p₀ : PartialPerm X := ⟨PEquiv.single x₀ x₀⟩
  let p₁ : PartialPerm X := ⟨PEquiv.single x₀ x₁⟩
  have hdom₀ : partialPermDom p₀ = {x₀} := by
    ext x
    by_cases hx : x = x₀
    · subst hx
      simp [partialPermDom_def, p₀]
    · simp [partialPermDom_def, p₀, PEquiv.single_apply_of_ne (Ne.symm hx), hx]
  have hdom₁ : partialPermDom p₁ = {x₀} := by
    ext x
    by_cases hx : x = x₀
    · subst hx
      simp [partialPermDom_def, p₁]
    · simp [partialPermDom_def, p₁, PEquiv.single_apply_of_ne (Ne.symm hx), hx]
  obtain ⟨θ₀, hθ₀, hext₀⟩ := h1_tr p₀ (by rw [hdom₀, Cardinal.mk_singleton])
  obtain ⟨θ₁, hθ₁, hext₁⟩ := h1_tr p₁ (by rw [hdom₁, Cardinal.mk_singleton])
  refine ⟨⟨⟨θ₀, hθ₀⟩, ⟨θ₁, hθ₁⟩, fun heq ↦ hne ?_⟩⟩
  have hv₀ : θ₀.toFn x₀ = x₀ := hext₀ x₀ x₀ (by simp [p₀])
  have hv₁ : θ₁.toFn x₀ = x₁ := hext₁ x₀ x₁ (by simp [p₁])
  rw [← hv₀, ← hv₁]
  exact congrFun (congrArg (Transf.toFn ∘ Subtype.val) heq) x₀

/-! ### Green's $\mathcal{J}(=\mathcal{R})$-Order and Minimal Ideal on $\mathcal{I}\mathit{nj}_X$ -/

/-- In $\mathcal{I}\mathit{nj}_X$, $\alpha \in \beta(\mathcal{I}\mathit{nj}_X)$ iff
$|X \setminus \mathrm{im}\,\alpha| \ge |X \setminus \mathrm{im}\,\beta|$ (`main.tex:463-465`). -/
theorem injSubmonoid_rightIdeal_iff_card {X : Type u} {α β : injSubmonoid X} :
    (∃ γ : injSubmonoid X, α = β * γ) ↔
      #(↑(Set.univ \ β.1.im)) ≤ #(↑(Set.univ \ α.1.im)) := by
  constructor
  · rintro ⟨γ, rfl⟩
    rw [← Cardinal.mk_image_eq_of_injOn γ.1.toFn (Set.univ \ β.1.im) γ.2.injOn]
    refine Cardinal.mk_subtype_mono ?_
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨Set.mem_univ _, ?_⟩
    rintro ⟨x, hx⟩
    exact hz.2 ⟨x, γ.2 hx⟩
  · intro hle
    obtain ⟨emb⟩ := (Cardinal.le_def _ _).mp hle
    classical
    let γfn : X → X := fun y ↦
      if hy : y ∈ β.1.im then
        α.1.toFn (Classical.choose hy)
      else
        (emb ⟨y, Set.mem_univ y, hy⟩).1
    have hγ_inj : Function.Injective γfn := by
      intro y₁ y₂ h
      dsimp only [γfn] at h
      split_ifs at h with h1 h2 h2
      · rw [← Classical.choose_spec h1, ← Classical.choose_spec h2, α.2 h]
      · exfalso
        exact (emb ⟨y₂, Set.mem_univ y₂, h2⟩).2.2 ⟨Classical.choose h1, h⟩
      · exfalso
        exact (emb ⟨y₁, Set.mem_univ y₁, h1⟩).2.2 ⟨Classical.choose h2, h.symm⟩
      · exact congrArg Subtype.val (emb.injective (Subtype.ext h))
    refine ⟨⟨Transf.ofFn γfn, hγ_inj⟩, Subtype.ext (Transf.ext fun x ↦ ?_)⟩
    change α.1.toFn x = γfn (β.1.toFn x)
    have hx : β.1.toFn x ∈ β.1.im := ⟨x, rfl⟩
    dsimp only [γfn]
    simp only [hx, ↓reduceDIte]
    exact congrArg α.1.toFn (β.2 (Classical.choose_spec hx)).symm

/-- In $\mathcal{I}\mathit{nj}_X$, the two-sided ideal order $\alpha \in (\mathcal{I}\mathit{nj}_X)
\beta (\mathcal{I}\mathit{nj}_X)$ coincides with the right-ideal order $\alpha \in
\beta(\mathcal{I}\mathit{nj}_X)$ and with $|X \setminus \mathrm{im}\,\alpha| \ge
|X \setminus \mathrm{im}\,\beta|$ (`main.tex:463-465`). -/
theorem injSubmonoid_twoSidedIdeal_iff_card {X : Type u} {α β : injSubmonoid X} :
    (∃ σ τ : injSubmonoid X, α = σ * β * τ) ↔
      #(↑(Set.univ \ β.1.im)) ≤ #(↑(Set.univ \ α.1.im)) := by
  refine ⟨?_, fun h ↦ let ⟨γ, hγ⟩ := injSubmonoid_rightIdeal_iff_card.mpr h;
    ⟨1, γ, by rw [one_mul, hγ]⟩⟩
  rintro ⟨σ, τ, rfl⟩
  rw [← Cardinal.mk_image_eq_of_injOn τ.1.toFn (Set.univ \ β.1.im) τ.2.injOn]
  refine Cardinal.mk_subtype_mono ?_
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨Set.mem_univ _, ?_⟩
  rintro ⟨x, hx⟩
  exact hz.2 ⟨σ.1.toFn x, τ.2 hx⟩

/-- $\mathcal{BL}_X$ (viewed inside $\mathcal{I}\mathit{nj}_X$) is contained in every nonempty right
ideal (and hence every nonempty two-sided ideal) of $\mathcal{I}\mathit{nj}_X$ (`main.tex:465`). -/
theorem baerLevi_minimal_rightIdeal_injSubmonoid {X : Type u} [Infinite X]
    {I : Set (injSubmonoid X)} (hne : I.Nonempty) (hR : IsRightIdealSet I) :
    { α : injSubmonoid X | α.1 ∈ baerLevi X } ⊆ I := by
  obtain ⟨u₀, hu₀⟩ := hne
  let b₀ : injSubmonoid X := ⟨hatAlpha X, hatAlpha_injective X⟩
  have hcI : u₀ * b₀ ∈ I := isRightIdealSet_iff.mp hR u₀ hu₀ b₀
  have hcBL : (u₀ * b₀).1 ∈ baerLevi X :=
    mul_mem_baerLevi_of_inj u₀.2 b₀.2 (Or.inr (hatAlpha_mem_baerLevi X))
  intro α hα
  have hle : #(↑(Set.univ \ (u₀ * b₀).1.im)) ≤ #(↑(Set.univ \ α.1.im)) := by
    rw [hcBL.2, hα.2]
  obtain ⟨γ, rfl⟩ := injSubmonoid_rightIdeal_iff_card.mpr hle
  exact isRightIdealSet_iff.mp hR (u₀ * b₀) hcI γ

/-! ### Section 3, Part 1: Finite Generation of $S^r$ (`main.tex:652-665`) -/

/-- Any $\alpha \in \mathcal{I}\mathit{nj}_X \setminus \mathcal{S}_X$ generates
$\mathcal{T}_X \setminus \mathcal{S}\mathit{urj}_X$ as a right ideal of itself (`main.tex:652`). -/
theorem isRightGenSet_singleton_nonSurjSubsemigroup {X : Type u} [Infinite X] {α : Transf X}
    (hα_inj : Function.Injective α.toFn) (hα_ns : ¬ Function.Surjective α.toFn) :
    IsRightGenSet ({⟨α, hα_ns⟩} : Set (nonSurjSubsemigroup X)) := by
  rw [isRightGenSet_iff]
  intro θ
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  classical
  let γfn : X → X := fun y ↦
    if hy : y ∈ α.im then θ.1.toFn (Classical.choose hy) else θ.1.toFn x₀
  have hγ_ns : ¬ Function.Surjective γfn := fun hsurj ↦ θ.2 fun z ↦ by
    obtain ⟨y, rfl⟩ := hsurj z
    dsimp only [γfn]
    split_ifs with hy
    · exact ⟨Classical.choose hy, rfl⟩
    · exact ⟨x₀, rfl⟩
  refine ⟨⟨α, hα_ns⟩, rfl, WithOne.coe ⟨Transf.ofFn γfn, hγ_ns⟩,
    Subtype.ext (Transf.ext fun x ↦ ?_)⟩
  change γfn (α.toFn x) = θ.1.toFn x
  have hx : α.toFn x ∈ α.im := ⟨x, rfl⟩
  dsimp only [γfn]
  simp only [hx, ↓reduceDIte]
  exact congrArg θ.1.toFn (hα_inj (Classical.choose_spec hx))

/-- $\mathcal{T}_X \setminus \mathcal{S}\mathit{urj}_X$ is finitely generated as a right ideal of
itself (`main.tex:652`). -/
theorem isRightIdealFG_nonSurjSubsemigroup (X : Type u) [Infinite X] :
    IsRightIdealFG (nonSurjSubsemigroup X) := by
  have ha_ns : ¬ Function.Surjective (hatAlpha X).toFn := fun hsurj ↦ by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    obtain ⟨u, hu⟩ := hsurj ((hatBeta X).toFn x₀)
    exact Set.disjoint_left.mp (disjoint_im_hatAlpha_hatBeta X) ⟨u, hu⟩ ⟨x₀, rfl⟩
  exact isRightIdealFG_iff.mpr ⟨{⟨hatAlpha X, ha_ns⟩}, Set.finite_singleton _,
    isRightGenSet_singleton_nonSurjSubsemigroup (hatAlpha_injective X) ha_ns⟩

/-- If $S \le \mathcal{T}_X \setminus \mathcal{I}\mathit{nj}_X$ is finitely transitive, then
$S^r$ is not finitely generated, $\omega_S^r$ is not finitely generated, and $D_r(S) = \top$
(`\label{thm:rnotfg}`, `main.tex:654-657`). -/
theorem not_isRightIdealFG_of_isFinitelyTransitive_le_nonInj {X : Type u} [Infinite X]
    {S : Subsemigroup (Transf X)} (hS : S ≤ nonInjSubsemigroup X) (hFT : IsFinitelyTransitive S) :
    ¬ IsRightIdealFG S ∧ ¬ IsRightUniversalFG S ∧ rightDiameter S = ⊤ := by
  have hnotI : ¬ IsRightIdealFG S := by
    intro hFG
    obtain ⟨U, hUfin, hUgen⟩ := isRightIdealFG_iff.mp hFG
    have : Finite U := hUfin.to_subtype
    classical
    have hpair : ∀ u : U, ∃ p : X × X, p.1 ≠ p.2 ∧ u.1.1.toFn p.1 = u.1.1.toFn p.2 := fun u ↦ by
      by_contra hall
      push Not at hall
      exact (hS u.1.2) fun x y hxy ↦ by_contra fun hne ↦ absurd hxy (hall (x, y) hne)
    let F : Set X := ⋃ u : U, {(Classical.choose (hpair u)).1, (Classical.choose (hpair u)).2}
    have hFfin : F.Finite := Set.finite_iUnion fun _ ↦ (Set.finite_singleton _).insert _
    have : Finite F := hFfin.to_subtype
    have hF_aleph : #F < ℵ₀ := Cardinal.lt_aleph0_of_finite F
    have hF_X : #F < #X := hF_aleph.trans_le (Cardinal.aleph0_le_mk X)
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
      ext x
      by_cases hx : x ∈ F <;> simp [partialPermDom_def, idF, hx]
    obtain ⟨θ, hθS, hθext⟩ :=
      (isCardTransitive_of_lt_card_iff hF_X).mp (hFT (#F) hF_aleph) idF (by rw [hdomF])
    obtain ⟨u, huU, s, hus⟩ := isRightGenSet_iff.mp hUgen ⟨θ, hθS⟩
    let uSub : U := ⟨u, huU⟩
    obtain ⟨hne, heq⟩ := Classical.choose_spec (hpair uSub)
    set p := Classical.choose (hpair uSub)
    have hp1 : p.1 ∈ F := Set.mem_iUnion.mpr ⟨uSub, Or.inl rfl⟩
    have hp2 : p.2 ∈ F := Set.mem_iUnion.mpr ⟨uSub, Or.inr rfl⟩
    have hθ1 : θ.toFn p.1 = p.1 := hθext p.1 p.1 (by simp [idF, hp1])
    have hθ2 : θ.toFn p.2 = p.2 := hθext p.2 p.2 (by simp [idF, hp2])
    have hrm : (rmulOne u s).1.toFn p.1 = (rmulOne u s).1.toFn p.2 := by
      cases s with
      | one => exact heq
      | coe c => exact congrArg c.1.toFn heq
    rw [hus] at hrm
    change θ.toFn p.1 = θ.toFn p.2 at hrm
    rw [hθ1, hθ2] at hrm
    exact hne hrm
  have : Nontrivial S := hFT.nontrivial
  have hnotW : ¬ IsRightUniversalFG S := fun hw ↦ hnotI (isRightIdealFG_of_isRightUniversalFG hw)
  have htop : rightDiameter S = ⊤ := by
    by_contra hne
    exact hnotW (isRightUniversalFG_of_rightDiameter_lt_top (lt_top_iff_ne_top.mpr hne))
  exact ⟨hnotI, hnotW, htop⟩

/-- $\mathcal{T}_X \setminus \mathcal{I}\mathit{nj}_X$ is not finitely generated as a right ideal of
itself, $\omega^r$ is not finitely generated, and $D_r = \top$. -/
theorem nonInjSubsemigroup_not_isRightIdealFG (X : Type u) [Infinite X] :
    ¬ IsRightIdealFG (nonInjSubsemigroup X) ∧
      ¬ IsRightUniversalFG (nonInjSubsemigroup X) ∧
      rightDiameter (nonInjSubsemigroup X) = ⊤ :=
  not_isRightIdealFG_of_isFinitelyTransitive_le_nonInj le_rfl
    ((isCardTransitive_nonInjSubsemigroup X).isFinitelyTransitive (Cardinal.aleph0_le_mk X))

/-- Every $\mathcal{DBL}_{X,q}$ ($\aleph_0 \le q \le |X|$) is not finitely generated as a right
ideal of itself, $\omega^r$ is not finitely generated, and $D_r = \top$. -/
theorem dualBaerLeviSubsemigroup_not_isRightIdealFG (X : Type u) [Infinite X] (q : Cardinal.{u})
    (hq_inf : ℵ₀ ≤ q) (hq_le : q ≤ #X) :
    ¬ IsRightIdealFG (dualBaerLeviSubsemigroup X q hq_inf) ∧
      ¬ IsRightUniversalFG (dualBaerLeviSubsemigroup X q hq_inf) ∧
      rightDiameter (dualBaerLeviSubsemigroup X q hq_inf) = ⊤ := by
  have hle_nonInj : dualBaerLeviSubsemigroup X q hq_inf ≤ nonInjSubsemigroup X := by
    intro α hα hinj
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    have hsub : (α.fiber x₀).Subsingleton := fun _ hu₁ _ hu₂ ↦ hinj (hu₁.trans hu₂.symm)
    have : Subsingleton ↑(α.fiber x₀) := hsub.coe_sort
    have hle1 : #(↑(α.fiber x₀)) ≤ 1 := Cardinal.le_one_iff_subsingleton.mpr inferInstance
    rw [hα.2 x₀] at hle1
    exact ((Cardinal.one_lt_aleph0.trans_le hq_inf).not_ge hle1).elim
  exact not_isRightIdealFG_of_isFinitelyTransitive_le_nonInj hle_nonInj
    ((isCardTransitive_dualBaerLeviSubsemigroup X q hq_inf hq_le).isFinitelyTransitive
      (Cardinal.aleph0_le_mk X))

/-! ### Section 3, Part 2: $\Sigma(U)$, $\mathcal{K}_X$, and $\mathcal{S}\mathit{urj}_X$ -/

/-- The relation $\theta\varphi^{-1} = \{(x, y) \in X \times X : x\theta = y\varphi\} \in
\mathcal{B}_X$ (`main.tex:672`). -/
def transfPairRel {X : Type u} (θ φ : Transf X) : BinaryRel X :=
  Transf.toBinaryRelHom X θ * star (Transf.toBinaryRelHom X φ)

@[simp] theorem mem_transfPairRel_iff {X : Type u} {θ φ : Transf X} {x y : X} :
    (x, y) ∈ (transfPairRel θ φ).toSetRel ↔ θ.toFn x = φ.toFn y := by
  simp [transfPairRel, eq_comm]

/-- The set $\Sigma(U) = \{\alpha_1\beta_1^{-1}\cdots\alpha_k\beta_k^{-1} : k \ge 1,\,
\alpha_i, \beta_i \in U\} \subseteq \mathcal{B}_X$ (`main.tex:670`). -/
def sigmaRight {X : Type u} {S : Subsemigroup (Transf X)} (U : Set S) : Set (BinaryRel X) :=
  { σ : BinaryRel X | ∃ l : List (S × S), l ≠ [] ∧ (∀ p ∈ l, p.1 ∈ U ∧ p.2 ∈ U) ∧
      (l.map fun p ↦ transfPairRel p.1.1 p.2.1).prod = σ }

private lemma exists_sigmaRight_le_of_uSeq_pos {X : Type u} {S : Subsemigroup (Transf X)}
    {U : Set S} {n : ℕ} {θ φ : S} (hn : 1 ≤ n) (hseq : USeq (U ×ˢ U) n θ φ) :
    ∃ σ ∈ sigmaRight U, σ ≤ transfPairRel θ.1 φ.1 := by
  induction n generalizing θ with
  | zero => omega
  | succ m ih =>
    obtain ⟨ψ, hs, ht⟩ := uSeq_succ_iff.mp hseq
    obtain ⟨u, v, s, huv, hu, hv⟩ := uSeqStep_iff.mp hs
    have huU : u ∈ U := huv.elim And.left And.right
    have hvU : v ∈ U := huv.elim And.right And.left
    have hstep_rel : ∀ x z : X, u.1.toFn x = v.1.toFn z → θ.1.toFn x = ψ.1.toFn z := by
      intro x z hxz
      rw [← hu, ← hv]
      cases s with
      | one => exact hxz
      | coe c => exact congrArg c.1.toFn hxz
    cases m with
    | zero =>
      obtain rfl : ψ = φ := uSeq_zero_iff.mp ht
      refine ⟨transfPairRel u.1 v.1, ⟨[(u, v)], List.cons_ne_nil _ _, ?_, by simp⟩, ?_⟩
      · intro p hp
        obtain rfl := List.mem_singleton.mp hp
        exact ⟨huU, hvU⟩
      · rintro ⟨x, y⟩ hxy
        exact mem_transfPairRel_iff.mpr (hstep_rel x y (mem_transfPairRel_iff.mp hxy))
    | succ m' =>
      obtain ⟨σ', ⟨l', hl'ne, hl'U, rfl⟩, hle'⟩ := ih (Nat.succ_le_succ (Nat.zero_le m')) ht
      refine ⟨transfPairRel u.1 v.1 * (l'.map fun p ↦ transfPairRel p.1.1 p.2.1).prod,
        ⟨(u, v) :: l', List.cons_ne_nil _ _, ?_, by simp⟩, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨huU, hvU⟩
        · exact hl'U p hp'
      · rintro ⟨x, y⟩ ⟨z, hxz, hzy⟩
        have h1 : θ.1.toFn x = ψ.1.toFn z := hstep_rel x z (mem_transfPairRel_iff.mp hxz)
        have h2 : ψ.1.toFn z = φ.1.toFn y := mem_transfPairRel_iff.mp (hle' hzy)
        exact mem_transfPairRel_iff.mpr (h1.trans h2)

/-- Proposition `\label{prop:w^r}` (`main.tex:674-676`): if $U \subseteq S$ generates the universal
right congruence $\omega_S^r$ on a non-trivial subsemigroup $S \le \mathcal{T}_X$, then for any
$\theta, \varphi \in S$ there exists $\sigma \in \Sigma(U)$ with $\sigma \subseteq
\theta\varphi^{-1}$. -/
theorem exists_sigmaRight_le_of_isRightUniversalSetGen {X : Type u} {S : Subsemigroup (Transf X)}
    {U : Set S} (hgen : IsRightUniversalSetGen S U) [Nontrivial S] (θ φ : S) :
    ∃ σ ∈ sigmaRight U, σ ≤ transfPairRel θ.1 φ.1 := by
  by_cases hθφ : θ = φ
  · subst hθφ
    obtain ⟨ψ, hne⟩ := exists_ne θ
    obtain ⟨n, hn⟩ := isRightUniversalGen_iff.mp hgen θ ψ
    cases n with
    | zero => exact absurd (uSeq_zero_iff.mp hn) hne.symm
    | succ m =>
      obtain ⟨_, hs, _⟩ := uSeq_succ_iff.mp hn
      obtain ⟨u, v, s, huv, hu, _⟩ := uSeqStep_iff.mp hs
      have huU : u ∈ U := huv.elim And.left And.right
      refine ⟨transfPairRel u.1 u.1, ⟨[(u, u)], List.cons_ne_nil _ _, ?_, by simp⟩, ?_⟩
      · intro p hp
        obtain rfl := List.mem_singleton.mp hp
        exact ⟨huU, huU⟩
      · rintro ⟨x, y⟩ hxy
        have huxy : u.1.toFn x = u.1.toFn y := mem_transfPairRel_iff.mp hxy
        rw [mem_transfPairRel_iff, ← hu]
        cases s with
        | one => exact huxy
        | coe c => exact congrArg c.1.toFn huxy
  · obtain ⟨n, hn⟩ := isRightUniversalGen_iff.mp hgen θ φ
    cases n with
    | zero => exact absurd (uSeq_zero_iff.mp hn) hθφ
    | succ m => exact exists_sigmaRight_le_of_uSeq_pos (Nat.succ_le_succ (Nat.zero_le m)) hn

private lemma card_actSet_transfPairRel_kSubmonoid {X : Type u} [Infinite X] {α β : Transf X}
    (hα : α ∈ kSubmonoid X) (hβ : β ∈ kSubmonoid X) {Y : Set X} (hY : #Y = #X) :
    #(↑(BinaryRel.actSet Y (transfPairRel α β))) = #X := by
  apply le_antisymm
  · exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
  · let Z : Set X := α.toFn '' Y
    have hZ : #Z = #X := hα.1 Y hY
    have hZdiff_lt : #(↑(Z \ β.im)) < #Z := by
      rw [hZ]
      exact (Cardinal.mk_subtype_mono (Set.sdiff_subset_sdiff_left (Set.subset_univ Z))).trans_lt
        hβ.2
    have hZinter : #(↑(Z ∩ β.im)) = #X := by
      have heq : Z \ (Z \ β.im) = Z ∩ β.im := Set.sdiff_sdiff_right_self Z β.im
      rw [← heq]
      exact (card_diff_eq_of_lt (hZ ▸ Cardinal.aleph0_le_mk X) hZdiff_lt).trans hZ
    have hsub : Z ∩ β.im ⊆ β.toFn '' BinaryRel.actSet Y (transfPairRel α β) := by
      rintro w ⟨⟨u, huY, rfl⟩, ⟨v, hv⟩⟩
      exact ⟨v, ⟨u, huY, mem_transfPairRel_iff.mpr hv.symm⟩, hv⟩
    calc #X = #(↑(Z ∩ β.im)) := hZinter.symm
      _ ≤ #(↑(β.toFn '' BinaryRel.actSet Y (transfPairRel α β))) := Cardinal.mk_subtype_mono hsub
      _ ≤ #(↑(BinaryRel.actSet Y (transfPairRel α β))) := Cardinal.mk_image_le

private lemma card_actSet_prod_kSubmonoid {X : Type u} [Infinite X]
    {l : List (Transf X × Transf X)}
    (hl : ∀ p ∈ l, p.1 ∈ kSubmonoid X ∧ p.2 ∈ kSubmonoid X) {Y : Set X} (hY : #Y = #X) :
    #(↑(BinaryRel.actSet Y ((l.map fun p ↦ transfPairRel p.1 p.2).prod))) = #X := by
  induction l generalizing Y with
  | nil => simpa using hY
  | cons hd tl ih =>
    rw [List.map_cons, List.prod_cons, BinaryRel.actSet_mul]
    have hhd := hl hd (List.mem_cons_self ..)
    exact ih (fun p hp ↦ hl p (List.mem_cons_of_mem _ hp))
      (card_actSet_transfPairRel_kSubmonoid hhd.1 hhd.2 hY)

/-- Remark (`main.tex:712-714`) strengthening Theorem `\label{thm:BL,w^rnotfg}`: for every
$\aleph_0$-transitive subsemigroup $S \le \mathcal{K}_X$, the universal right congruence
$\omega_S^r$ is not countably generated. -/
theorem not_isRightUniversalCG_of_aleph0_transitive_le_kSubmonoid {X : Type u} [Infinite X]
    {S : Subsemigroup (Transf X)} (hSK : S ≤ (kSubmonoid X).toSubsemigroup)
    (hTr : IsCardTransitive S ℵ₀) :
    ¬ IsRightUniversalCG S := by
  have : Nontrivial S := (hTr.isFinitelyTransitive le_rfl).nontrivial
  rintro ⟨W, hWcnt, hWgen⟩
  let U : Set S := supportSet W
  have hUcnt : U.Countable := supportSet_countable hWcnt
  have hUgen : IsRightUniversalSetGen S U := isRightUniversalSetGen_of_isRightUniversalGen hWgen
  have hU_ne : U.Nonempty := by
    obtain ⟨a⟩ := (inferInstance : Nonempty S)
    obtain ⟨u, hu, _, _⟩ := isRightGenSet_of_isRightUniversalGen hWgen a
    exact ⟨u, hu⟩
  have hSigma_cnt : (sigmaRight U).Countable := by
    have : Countable U := hUcnt.to_subtype
    let evalL : List (U × U) → BinaryRel X := fun l ↦
      (l.map fun p ↦ transfPairRel p.1.1.1 p.2.1.1).prod
    refine (Set.countable_range evalL).mono ?_
    rintro _ ⟨l, _, hlU, rfl⟩
    have hlift : ∀ m : List (S × S), (∀ p ∈ m, p.1 ∈ U ∧ p.2 ∈ U) →
        ∃ mU : List (U × U),
          mU.map (fun p ↦ transfPairRel p.1.1.1 p.2.1.1) =
            m.map (fun p ↦ transfPairRel p.1.1 p.2.1) := by
      intro m hm
      induction m with
      | nil => exact ⟨[], rfl⟩
      | cons hd tl ih =>
        have hhd := hm hd (List.mem_cons_self ..)
        obtain ⟨tlU, htlU⟩ := ih fun p hp ↦ hm p (List.mem_cons_of_mem _ hp)
        exact ⟨(⟨hd.1, hhd.1⟩, ⟨hd.2, hhd.2⟩) :: tlU, by simpa using htlU⟩
    obtain ⟨lU, hlU_eq⟩ := hlift l hlU
    exact ⟨lU, congrArg List.prod hlU_eq⟩
  obtain ⟨u₀, hu₀⟩ := hU_ne
  have hSigma_ne : (sigmaRight U).Nonempty :=
    ⟨transfPairRel u₀.1 u₀.1, [(u₀, u₀)], List.cons_ne_nil _ _,
      fun p hp ↦ by obtain rfl := List.mem_singleton.mp hp; exact ⟨hu₀, hu₀⟩, by simp⟩
  have : Countable ↑(sigmaRight U) := hSigma_cnt.to_subtype
  have : Nonempty ↑(sigmaRight U) := hSigma_ne.to_subtype
  obtain ⟨σ, hσ_surj⟩ := exists_surjective_nat ↑(sigmaRight U)
  have hσ_act : ∀ (i : ℕ) (Y : Set X), #Y = #X → #(↑(BinaryRel.actSet Y (σ i).1)) = #X := by
    intro i Y hY
    obtain ⟨l, _, hlU, hprod⟩ := (σ i).2
    rw [← hprod]
    have hl' : ∀ p ∈ l.map (fun q : S × S ↦ (q.1.1, q.2.1)),
        p.1 ∈ kSubmonoid X ∧ p.2 ∈ kSubmonoid X := by
      intro p hmem
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hmem
      exact ⟨hSK q.1.2, hSK q.2.2⟩
    have hmap : (l.map fun p : S × S ↦ transfPairRel p.1.1 p.2.1) =
        ((l.map fun q : S × S ↦ (q.1.1, q.2.1)).map fun p ↦ transfPairRel p.1 p.2) := by
      rw [List.map_map]
      rfl
    rw [hmap]
    exact card_actSet_prod_kSubmonoid hl' hY
  have hex_pairs : ∃ xy : ℕ → X × X,
      (∀ i : ℕ, xy i ∈ (σ i).1.toSetRel) ∧
      #(↑(Set.univ \ Set.range (Prod.fst ∘ xy))) = #X ∧
      #(↑(Set.univ \ Set.range (Prod.snd ∘ xy))) = #X := by
    rcases lt_or_eq_of_le (Cardinal.aleph0_le_mk X) with hX_uncnt | hX_cnt
    · have hne_rel : ∀ i : ℕ, ∃ p : X × X, p ∈ (σ i).1.toSetRel := fun i ↦ by
        have hc := hσ_act i Set.univ Cardinal.mk_univ
        have hne_set : (BinaryRel.actSet Set.univ (σ i).1).Nonempty := by
          rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hc]
          exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk X)).ne'
        obtain ⟨y, x, _, hxy⟩ := hne_set
        exact ⟨(x, y), hxy⟩
      let xy : ℕ → X × X := fun i ↦ Classical.choose (hne_rel i)
      have : Countable ↑(Set.range (Prod.fst ∘ xy)) := (Set.countable_range _).to_subtype
      have : Countable ↑(Set.range (Prod.snd ∘ xy)) := (Set.countable_range _).to_subtype
      have h1 : #(↑(Set.range (Prod.fst ∘ xy))) < #X := Cardinal.mk_le_aleph0.trans_lt hX_uncnt
      have h2 : #(↑(Set.range (Prod.snd ∘ xy))) < #X := Cardinal.mk_le_aleph0.trans_lt hX_uncnt
      refine ⟨xy, fun i ↦ Classical.choose_spec (hne_rel i), ?_, ?_⟩
      · simpa only [Cardinal.mk_univ] using
          card_diff_eq_of_lt (B := Set.univ) (A := Set.range (Prod.fst ∘ xy))
            (by rw [Cardinal.mk_univ]; exact Cardinal.aleph0_le_mk X)
            (by rw [Cardinal.mk_univ]; exact h1)
      · simpa only [Cardinal.mk_univ] using
          card_diff_eq_of_lt (B := Set.univ) (A := Set.range (Prod.snd ∘ xy))
            (by rw [Cardinal.mk_univ]; exact Cardinal.aleph0_le_mk X)
            (by rw [Cardinal.mk_univ]; exact h2)
    · have huN : #(ULift.{u} ℕ) = (ℵ₀ : Cardinal.{u}) := by
        rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
      have e : X ≃ ℕ :=
        (Classical.choice (Cardinal.eq.mp (hX_cnt.symm.trans huN.symm))).trans Equiv.ulift
      have hstep : ∀ (b₁ b₂ : ℕ) (i : ℕ),
          ∃ p : X × X, p ∈ (σ i).1.toSetRel ∧ b₁ ≤ e p.1 ∧ b₂ ≤ e p.2 := fun b₁ b₂ i ↦ by
        let Y : Set X := { x : X | b₁ ≤ e x }
        have hY : #Y = #X := by
          apply le_antisymm
          · exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
          · refine Cardinal.mk_le_of_injective (f := fun z : X ↦ (⟨e.symm (b₁ + e z), ?_⟩ : Y)) ?_
            · simp [Y]
            · intro z₁ z₂ hz
              have heq := e.symm.injective (congrArg Subtype.val hz)
              exact e.injective (by omega : e z₁ = e z₂)
        let F : Set X := (fun m : Fin b₂ ↦ e.symm m.1) '' Set.univ
        have hFfin : F.Finite := Set.finite_univ.image _
        have : Finite F := hFfin.to_subtype
        have hact : #(↑(BinaryRel.actSet Y (σ i).1)) = #X := hσ_act i Y hY
        have hFlt : #F < #(↑(BinaryRel.actSet Y (σ i).1)) := by
          rw [hact, ← hX_cnt]
          exact Cardinal.lt_aleph0_of_finite F
        have hdiff_card := card_diff_eq_of_lt
          (hact ▸ Cardinal.aleph0_le_mk X) hFlt
        have hne_diff : (BinaryRel.actSet Y (σ i).1 \ F).Nonempty := by
          rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hdiff_card, hact]
          exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk X)).ne'
        obtain ⟨y, ⟨x, hxY, hxy⟩, hyF⟩ := hne_diff
        have hyb₂ : b₂ ≤ e y := by
          by_contra hlt
          push Not at hlt
          exact hyF ⟨⟨e y, hlt⟩, Set.mem_univ _, e.symm_apply_apply y⟩
        exact ⟨(x, y), hxy, hxY, hyb₂⟩
      classical
      let xy : ℕ → X × X := Nat.rec
        (Classical.choose (hstep 0 0 0))
        (fun i prev ↦ Classical.choose (hstep (e prev.1 + 2) (e prev.2 + 2) (i + 1)))
      have hxy_mem : ∀ i : ℕ, xy i ∈ (σ i).1.toSetRel := fun i ↦ by
        cases i with
        | zero => exact (Classical.choose_spec (hstep 0 0 0)).1
        | succ j => exact (Classical.choose_spec (hstep _ _ (j + 1))).1
      have hgap₁ : ∀ i j : ℕ, i < j → e (xy i).1 + 2 ≤ e (xy j).1 := by
        intro i j hij
        induction hij with
        | refl => exact (Classical.choose_spec (hstep _ _ (i + 1))).2.1
        | @step m _ ih =>
          have hnext : e (xy m).1 + 2 ≤ e (xy m.succ).1 :=
            (Classical.choose_spec (hstep (e (xy m).1 + 2) (e (xy m).2 + 2) (m + 1))).2.1
          omega
      have hgap₂ : ∀ i j : ℕ, i < j → e (xy i).2 + 2 ≤ e (xy j).2 := by
        intro i j hij
        induction hij with
        | refl => exact (Classical.choose_spec (hstep _ _ (i + 1))).2.2
        | @step m _ ih =>
          have hnext : e (xy m).2 + 2 ≤ e (xy m.succ).2 :=
            (Classical.choose_spec (hstep (e (xy m).1 + 2) (e (xy m).2 + 2) (m + 1))).2.2
          omega
      have hcompl₁ : #(↑(Set.univ \ Set.range (Prod.fst ∘ xy))) = #X := by
        apply le_antisymm
        · exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
        · refine Cardinal.mk_le_of_injective
            (f := fun z : X ↦ (⟨e.symm (e (xy (e z)).1 + 1), Set.mem_univ _, ?_⟩ :
              ↑(Set.univ \ Set.range (Prod.fst ∘ xy)))) ?_
          · rintro ⟨m, hm⟩
            have heq : e (xy m).1 = e (xy (e z)).1 + 1 := by
              simpa [Function.comp_apply] using congrArg e hm
            rcases lt_trichotomy m (e z) with hlt | heqm | hgt
            · have := hgap₁ m (e z) hlt; omega
            · rw [heqm] at heq; omega
            · have := hgap₁ (e z) m hgt; omega
          · intro z₁ z₂ hz
            have hval : e (e.symm (e (xy (e z₁)).1 + 1)) =
                e (e.symm (e (xy (e z₂)).1 + 1)) := congrArg (e ∘ Subtype.val) hz
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hval
            rcases lt_trichotomy (e z₁) (e z₂) with hlt | heq | hgt
            · have := hgap₁ (e z₁) (e z₂) hlt; omega
            · exact e.injective heq
            · have := hgap₁ (e z₂) (e z₁) hgt; omega
      have hcompl₂ : #(↑(Set.univ \ Set.range (Prod.snd ∘ xy))) = #X := by
        apply le_antisymm
        · exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
        · refine Cardinal.mk_le_of_injective
            (f := fun z : X ↦ (⟨e.symm (e (xy (e z)).2 + 1), Set.mem_univ _, ?_⟩ :
              ↑(Set.univ \ Set.range (Prod.snd ∘ xy)))) ?_
          · rintro ⟨m, hm⟩
            have heq : e (xy m).2 = e (xy (e z)).2 + 1 := by
              simpa [Function.comp_apply] using congrArg e hm
            rcases lt_trichotomy m (e z) with hlt | heqm | hgt
            · have := hgap₂ m (e z) hlt; omega
            · rw [heqm] at heq; omega
            · have := hgap₂ (e z) m hgt; omega
          · intro z₁ z₂ hz
            have hval : e (e.symm (e (xy (e z₁)).2 + 1)) =
                e (e.symm (e (xy (e z₂)).2 + 1)) := congrArg (e ∘ Subtype.val) hz
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hval
            rcases lt_trichotomy (e z₁) (e z₂) with hlt | heq | hgt
            · have := hgap₂ (e z₁) (e z₂) hlt; omega
            · exact e.injective heq
            · have := hgap₂ (e z₂) (e z₁) hgt; omega
      exact ⟨xy, hxy_mem, hcompl₁, hcompl₂⟩
  obtain ⟨xy, hxy_mem, hcomplA, hcomplB⟩ := hex_pairs
  let A : Set X := Set.range (Prod.fst ∘ xy)
  let B : Set X := Set.range (Prod.snd ∘ xy)
  have : Countable A := (Set.countable_range _).to_subtype
  have : Countable B := (Set.countable_range _).to_subtype
  have hA_le : #A ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have hB_le : #B ≤ ℵ₀ := Cardinal.mk_le_aleph0
  obtain ⟨P, Q, hdisjPQ, _, hP, hQ⟩ := exists_partition_eq_card (X := X)
  obtain ⟨fA⟩ := (Cardinal.le_def A P).mp
    (hA_le.trans (Cardinal.aleph0_le_mk X |>.trans_eq hP.symm))
  obtain ⟨fB⟩ := (Cardinal.le_def B Q).mp
    (hB_le.trans (Cardinal.aleph0_le_mk X |>.trans_eq hQ.symm))
  classical
  let lam : PartialPerm X :=
    ⟨{ toFun := fun x ↦ if hx : x ∈ A then some (fA ⟨x, hx⟩).1 else none
       invFun := fun y ↦
         if hy : ∃ a : A, (fA a).1 = y then some (Classical.choose hy).1 else none
       inv := fun x y ↦ by
         constructor
         · intro h
           split_ifs at h with hy
           obtain rfl := Option.some.inj h
           have hxA : (Classical.choose hy).1 ∈ A := (Classical.choose hy).2
           simp only [hxA, ↓reduceDIte]
           have hsub : (⟨(Classical.choose hy).1, hxA⟩ : A) = Classical.choose hy :=
             Subtype.ext rfl
           rw [hsub, Classical.choose_spec hy]
         · intro h
           split_ifs at h with hx
           obtain rfl := Option.some.inj h
           have hex : ∃ a : A, (fA a).1 = (fA ⟨x, hx⟩).1 := ⟨⟨x, hx⟩, rfl⟩
           simp only [hex, ↓reduceDIte]
           exact congrArg (some ∘ Subtype.val)
             (fA.injective (Subtype.ext (Classical.choose_spec hex))) }⟩
  let mu : PartialPerm X :=
    ⟨{ toFun := fun x ↦ if hx : x ∈ B then some (fB ⟨x, hx⟩).1 else none
       invFun := fun y ↦
         if hy : ∃ b : B, (fB b).1 = y then some (Classical.choose hy).1 else none
       inv := fun x y ↦ by
         constructor
         · intro h
           split_ifs at h with hy
           obtain rfl := Option.some.inj h
           have hxB : (Classical.choose hy).1 ∈ B := (Classical.choose hy).2
           simp only [hxB, ↓reduceDIte]
           have hsub : (⟨(Classical.choose hy).1, hxB⟩ : B) = Classical.choose hy :=
             Subtype.ext rfl
           rw [hsub, Classical.choose_spec hy]
         · intro h
           split_ifs at h with hx
           obtain rfl := Option.some.inj h
           have hex : ∃ b : B, (fB b).1 = (fB ⟨x, hx⟩).1 := ⟨⟨x, hx⟩, rfl⟩
           simp only [hex, ↓reduceDIte]
           exact congrArg (some ∘ Subtype.val)
             (fB.injective (Subtype.ext (Classical.choose_spec hex))) }⟩
  have hdom_lam : partialPermDom lam = A := by
    ext x; by_cases hx : x ∈ A <;> simp [partialPermDom_def, lam, hx]
  have him_lam_sub : partialPermIm lam ⊆ P := by
    intro y hy
    obtain ⟨x, hxy⟩ := mem_partialPermIm_iff.mp hy
    change y ∈ (if hx : x ∈ A then some (fA ⟨x, hx⟩).1 else none) at hxy
    split_ifs at hxy with hx
    · obtain rfl := Option.some.inj hxy
      exact (fA ⟨x, hx⟩).2
    · cases hxy
  have hcim_lam : #(↑(Set.univ \ partialPermIm lam)) = #X := by
    apply le_antisymm
    · exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
    · rw [← hQ]
      refine Cardinal.mk_subtype_mono fun y hyQ ↦ ⟨Set.mem_univ y, fun hyIm ↦ ?_⟩
      exact Set.disjoint_left.mp hdisjPQ (him_lam_sub hyIm) hyQ
  have hdom_mu : partialPermDom mu = B := by
    ext x; by_cases hx : x ∈ B <;> simp [partialPermDom_def, mu, hx]
  have him_mu_sub : partialPermIm mu ⊆ Q := by
    intro y hy
    obtain ⟨x, hxy⟩ := mem_partialPermIm_iff.mp hy
    change y ∈ (if hx : x ∈ B then some (fB ⟨x, hx⟩).1 else none) at hxy
    split_ifs at hxy with hx
    · obtain rfl := Option.some.inj hxy
      exact (fB ⟨x, hx⟩).2
    · cases hxy
  have hcim_mu : #(↑(Set.univ \ partialPermIm mu)) = #X := by
    apply le_antisymm
    · exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
    · rw [← hP]
      refine Cardinal.mk_subtype_mono fun y hyP ↦ ⟨Set.mem_univ y, fun hyIm ↦ ?_⟩
      exact Set.disjoint_left.mp hdisjPQ hyP (him_mu_sub hyIm)
  obtain ⟨θ, hθS, hθext⟩ := hTr lam (hdom_lam ▸ hA_le) (hdom_lam ▸ hcomplA) hcim_lam
  obtain ⟨φ, hφS, hφext⟩ := hTr mu (hdom_mu ▸ hB_le) (hdom_mu ▸ hcomplB) hcim_mu
  obtain ⟨τ, hτU, hτ_le⟩ := exists_sigmaRight_le_of_isRightUniversalSetGen hUgen ⟨θ, hθS⟩ ⟨φ, hφS⟩
  obtain ⟨i, hi⟩ := hσ_surj ⟨τ, hτU⟩
  have hmem_τ : xy i ∈ τ.toSetRel := by
    have hmem := hxy_mem i
    rwa [hi] at hmem
  have hmem_pair : xy i ∈ (transfPairRel θ φ).toSetRel := hτ_le hmem_τ
  have heq_fn : θ.toFn (xy i).1 = φ.toFn (xy i).2 := mem_transfPairRel_iff.mp hmem_pair
  have hxA : (xy i).1 ∈ A := ⟨i, rfl⟩
  have hyB : (xy i).2 ∈ B := ⟨i, rfl⟩
  have hθ_val : θ.toFn (xy i).1 = (fA ⟨(xy i).1, hxA⟩).1 :=
    hθext (xy i).1 (fA ⟨(xy i).1, hxA⟩).1 (by simp [lam, hxA])
  have hφ_val : φ.toFn (xy i).2 = (fB ⟨(xy i).2, hyB⟩).1 :=
    hφext (xy i).2 (fB ⟨(xy i).2, hyB⟩).1 (by simp [mu, hyB])
  have hP_mem : θ.toFn (xy i).1 ∈ P := hθ_val ▸ (fA ⟨(xy i).1, hxA⟩).2
  have hQ_mem : φ.toFn (xy i).2 ∈ Q := hφ_val ▸ (fB ⟨(xy i).2, hyB⟩).2
  exact Set.disjoint_left.mp hdisjPQ hP_mem (heq_fn ▸ hQ_mem)

/-- Theorem `\label{thm:BL,w^rnotfg}` (`main.tex:697-699`): if $S$ is an $\aleph_0$-transitive
subsemigroup of $\mathcal{K}_X$, then $\omega_S^r$ is not finitely generated and $D_r(S) = \top$. -/
theorem not_isRightUniversalFG_of_aleph0_transitive_le_kSubmonoid {X : Type u} [Infinite X]
    {S : Subsemigroup (Transf X)} (hSK : S ≤ (kSubmonoid X).toSubsemigroup)
    (hTr : IsCardTransitive S ℵ₀) :
    ¬ IsRightUniversalFG S ∧ rightDiameter S = ⊤ := by
  have hnotCG := not_isRightUniversalCG_of_aleph0_transitive_le_kSubmonoid hSK hTr
  have hnotFG : ¬ IsRightUniversalFG S := fun ⟨W, hfin, hgen⟩ ↦ hnotCG ⟨W, hfin.countable, hgen⟩
  refine ⟨hnotFG, ?_⟩
  by_contra hne
  exact hnotFG (isRightUniversalFG_of_rightDiameter_lt_top (lt_top_iff_ne_top.mpr hne))

/-- $\omega_{\mathcal{K}_X}^r$ is neither countably generated nor finitely generated, and
$D_r(\mathcal{K}_X) = \top$. -/
theorem kSubmonoid_not_isRightUniversalFG (X : Type u) [Infinite X] :
    ¬ IsRightUniversalCG (kSubmonoid X) ∧
      ¬ IsRightUniversalFG (kSubmonoid X) ∧
      rightDiameter (kSubmonoid X) = ⊤ := by
  have hTr : IsCardTransitive (kSubmonoid X).toSubsemigroup ℵ₀ :=
    isCardTransitive_iff_forall_le.mp (isCardTransitive_kSubmonoid X) ℵ₀ (Cardinal.aleph0_le_mk X)
  have hnotCG : ¬ IsRightUniversalCG (kSubmonoid X) :=
    not_isRightUniversalCG_of_aleph0_transitive_le_kSubmonoid le_rfl hTr
  obtain ⟨hnotFG, htop⟩ := not_isRightUniversalFG_of_aleph0_transitive_le_kSubmonoid le_rfl hTr
  exact ⟨hnotCG, hnotFG, htop⟩

/-- For any $\aleph_0$-transitive subsemigroup $S \le \mathcal{I}\mathit{nj}_X$ disjoint from
$\mathcal{BL}_X$, $\omega_S^r$ is neither countably nor finitely generated. -/
theorem not_isRightUniversalFG_of_aleph0_transitive_le_inj_disjoint_baerLevi {X : Type u}
    [Infinite X] {S : Subsemigroup (Transf X)} (hInj : S ≤ (injSubmonoid X).toSubsemigroup)
    (hdisj : ∀ α ∈ S, α ∉ baerLevi X) (hTr : IsCardTransitive S ℵ₀) :
    ¬ IsRightUniversalCG S ∧ ¬ IsRightUniversalFG S ∧ rightDiameter S = ⊤ := by
  have hSK : S ≤ (kSubmonoid X).toSubsemigroup := fun α hα ↦
    (mem_kSubmonoid_and_inj_iff.mpr ⟨hInj hα, hdisj α hα⟩).1
  exact ⟨not_isRightUniversalCG_of_aleph0_transitive_le_kSubmonoid hSK hTr,
    not_isRightUniversalFG_of_aleph0_transitive_le_kSubmonoid hSK hTr⟩

/-- $\omega_{\mathcal{S}_X}^r$ is neither countably nor finitely generated, and
$D_r(\mathcal{S}_X) = \top$. -/
theorem symSubmonoid_not_isRightUniversalFG (X : Type u) [Infinite X] :
    ¬ IsRightUniversalCG (symSubmonoid X) ∧
      ¬ IsRightUniversalFG (symSubmonoid X) ∧
      rightDiameter (symSubmonoid X) = ⊤ := by
  have hTr : IsCardTransitive (symSubmonoid X).toSubsemigroup ℵ₀ :=
    isCardTransitive_iff_forall_le.mp (isCardTransitive_symSubmonoid X) ℵ₀ (Cardinal.aleph0_le_mk X)
  have hdisj : ∀ α ∈ (symSubmonoid X).toSubsemigroup, α ∉ baerLevi X := fun α hα hBL ↦ by
    have him : α.im = Set.univ := Set.range_eq_univ.mpr hα.surjective
    have hc := hBL.2
    rw [him, Set.sdiff_self, Cardinal.mk_eq_zero] at hc
    exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk X)).ne hc
  exact not_isRightUniversalFG_of_aleph0_transitive_le_inj_disjoint_baerLevi
    (fun _ hα ↦ hα.injective) hdisj hTr

/-- For $\aleph_0 \le q < |X|$, $\omega_{\mathcal{BL}_{X,q}}^r$ is neither countably nor finitely
generated, and $D_r(\mathcal{BL}_{X,q}) = \top$. -/
theorem baerLeviSubsemigroup_not_isRightUniversalFG_of_lt (X : Type u) [Infinite X]
    (q : Cardinal.{u}) (hq_inf : ℵ₀ ≤ q) (hq_lt : q < #X) :
    ¬ IsRightUniversalCG (baerLeviSubsemigroup X q hq_inf) ∧
      ¬ IsRightUniversalFG (baerLeviSubsemigroup X q hq_inf) ∧
      rightDiameter (baerLeviSubsemigroup X q hq_inf) = ⊤ := by
  have hTr : IsCardTransitive (baerLeviSubsemigroup X q hq_inf) ℵ₀ :=
    isCardTransitive_iff_forall_le.mp
      (isCardTransitive_baerLeviSubsemigroup X q hq_inf hq_lt.le) ℵ₀ (Cardinal.aleph0_le_mk X)
  exact not_isRightUniversalFG_of_aleph0_transitive_le_inj_disjoint_baerLevi
    (fun _ hα ↦ hα.1) (fun _ hα hBL ↦ hq_lt.ne (hα.2.symm.trans hBL.2)) hTr

/-- Theorem `\label{thm:surj,w^rnotfg}` (`main.tex:718-720`): if $S$ is a subsemigroup of
$\mathcal{S}\mathit{urj}_X$ such that $\omega_S^r$ is finitely generated, then $S$ is countable. -/
theorem countable_of_le_surjSubmonoid_isRightUniversalFG {X : Type u}
    {S : Subsemigroup (Transf X)} (hS : S ≤ (surjSubmonoid X).toSubsemigroup)
    (hFG : IsRightUniversalFG S) :
    Countable S :=
  countable_of_isLStarSimple_isRightUniversalFG (isLStarSimple_of_le_surjSubmonoid hS) hFG

/-- Every $\mathcal{DBL}_{X,q}$ ($\aleph_0 \le q \le |X|$) is uncountable on infinite `X`. -/
theorem not_countable_dualBaerLeviSubsemigroup (X : Type u) [Infinite X] (q : Cardinal.{u})
    (hq_inf : ℵ₀ ≤ q) (hq_le : q ≤ #X) :
    ¬ Countable (dualBaerLeviSubsemigroup X q hq_inf) := by
  obtain ⟨α₀, hα₀⟩ := dualBaerLeviSubsemigroup_nonempty X q hq_inf hq_le
  let f : symSubmonoid X → dualBaerLeviSubsemigroup X q hq_inf := fun π ↦
    ⟨α₀ * π.1, π.2.surjective.comp hα₀.1, fun z ↦ by
      let eπ := Equiv.ofBijective π.1.toFn π.2
      have hfib : (α₀ * π.1).fiber z = α₀.fiber (eπ.symm z) := by
        ext u
        simp only [Transf.mem_fiber_iff, Transf.toFn_mul_apply]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have he : eπ (α₀.toFn u) = z := h
          rw [← he, eπ.symm_apply_apply]
        · rw [h]
          exact eπ.apply_symm_apply z
      rw [hfib]
      exact hα₀.2 (eπ.symm z)⟩
  have hf_inj : Function.Injective f := fun π₁ π₂ h ↦ by
    have hmul := congrArg Subtype.val h
    ext y
    obtain ⟨x, rfl⟩ := hα₀.1 y
    exact congrFun (congrArg Transf.toFn hmul) x
  intro hcnt
  exact not_countable_symSubmonoid X hf_inj.countable

/-- $\omega_{\mathcal{DBL}_{X,q}}^r$ ($\aleph_0 \le q \le |X|$) is neither countably nor finitely
generated (`\label{thm:surj,w^rnotfg}`, `main.tex:719-720`). -/
theorem dualBaerLeviSubsemigroup_not_isRightUniversalFG (X : Type u) [Infinite X]
    (q : Cardinal.{u}) (hq_inf : ℵ₀ ≤ q) (hq_le : q ≤ #X) :
    ¬ IsRightUniversalCG (dualBaerLeviSubsemigroup X q hq_inf) ∧
      ¬ IsRightUniversalFG (dualBaerLeviSubsemigroup X q hq_inf) ∧
      rightDiameter (dualBaerLeviSubsemigroup X q hq_inf) = ⊤ := by
  let S := dualBaerLeviSubsemigroup X q hq_inf
  have hnotCG : ¬ IsRightUniversalCG S := fun hCG ↦
    not_countable_dualBaerLeviSubsemigroup X q hq_inf hq_le
      ((countable_iff_isRightUniversalCG_of_isLStarSimple
        (isLStarSimple_of_le_surjSubmonoid (S := S) fun _ hα ↦ hα.1)).mpr hCG)
  have hnotFG : ¬ IsRightUniversalFG S := fun hFG ↦
    not_countable_dualBaerLeviSubsemigroup X q hq_inf hq_le
      (countable_of_le_surjSubmonoid_isRightUniversalFG (fun _ hα ↦ hα.1) hFG)
  refine ⟨hnotCG, hnotFG, ?_⟩
  by_contra hne
  exact hnotFG (isRightUniversalFG_of_rightDiameter_lt_top (lt_top_iff_ne_top.mpr hne))

/-- $\omega_{\mathcal{S}\mathit{urj}_X}^r$ is neither countably nor finitely generated, and
$D_r(\mathcal{S}\mathit{urj}_X) = \top$ (`\label{thm:surj,w^rnotfg}`, `main.tex:719`). -/
theorem surjSubmonoid_not_isRightUniversalFG (X : Type u) [Infinite X] :
    ¬ IsRightUniversalCG (surjSubmonoid X) ∧
      ¬ IsRightUniversalFG (surjSubmonoid X) ∧
      rightDiameter (surjSubmonoid X) = ⊤ := by
  have huncnt : ¬ Countable (surjSubmonoid X) := fun _ ↦ by
    let emb : symSubmonoid X → surjSubmonoid X := fun π ↦ ⟨π.1, π.2.surjective⟩
    have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext (congrArg (fun u ↦ u.1) h)
    exact not_countable_symSubmonoid X hemb.countable
  have hL : IsLStarSimple (surjSubmonoid X) := isLStarSimple_of_le_surjSubmonoid le_rfl
  have hnotCG : ¬ IsRightUniversalCG (surjSubmonoid X) :=
    mt (countable_iff_isRightUniversalCG_of_isLStarSimple hL).mpr huncnt
  have hnotFG : ¬ IsRightUniversalFG (surjSubmonoid X) :=
    mt (countable_of_isLStarSimple_isRightUniversalFG hL) huncnt
  refine ⟨hnotCG, hnotFG, ?_⟩
  by_contra hne
  exact hnotFG (isRightUniversalFG_of_rightDiameter_lt_top (lt_top_iff_ne_top.mpr hne))

/-- $\omega_{\mathcal{DBL}_X^1}^r$ is neither countably nor finitely generated, and
$D_r(\mathcal{DBL}_X^1) = \top$ (`\label{thm:surj,w^rnotfg}`, `main.tex:719`). -/
theorem dualBaerLeviWithOne_not_isRightUniversalFG (X : Type u) [Infinite X] :
    ¬ IsRightUniversalCG (dualBaerLeviWithOne X) ∧
      ¬ IsRightUniversalFG (dualBaerLeviWithOne X) ∧
      rightDiameter (dualBaerLeviWithOne X) = ⊤ := by
  have huncnt : ¬ Countable (dualBaerLeviWithOne X) := fun _ ↦ by
    let emb : dualBaerLevi X → dualBaerLeviWithOne X := fun α ↦ ⟨α.1, Or.inr α.2⟩
    have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext (congrArg (fun u ↦ u.1) h)
    exact not_countable_dualBaerLeviSubsemigroup X (#X) (Cardinal.aleph0_le_mk X) le_rfl
      hemb.countable
  have hle : (dualBaerLeviWithOne X).toSubsemigroup ≤ (surjSubmonoid X).toSubsemigroup := by
    rintro α (rfl | hα)
    · exact Function.surjective_id
    · exact hα.1
  have hL : IsLStarSimple (dualBaerLeviWithOne X) := isLStarSimple_of_le_surjSubmonoid hle
  have hnotCG : ¬ IsRightUniversalCG (dualBaerLeviWithOne X) :=
    mt (countable_iff_isRightUniversalCG_of_isLStarSimple hL).mpr huncnt
  have hnotFG : ¬ IsRightUniversalFG (dualBaerLeviWithOne X) :=
    mt (countable_of_isLStarSimple_isRightUniversalFG hL) huncnt
  refine ⟨hnotCG, hnotFG, ?_⟩
  by_contra hne
  exact hnotFG (isRightUniversalFG_of_rightDiameter_lt_top (lt_top_iff_ne_top.mpr hne))

/-- $\omega_{\mathcal{S}_X \cup \mathcal{DBL}_X}^r$ is neither countably nor finitely generated,
and $D_r(\mathcal{S}_X \cup \mathcal{DBL}_X) = \top$ (`\label{thm:surj,w^rnotfg}`,
`main.tex:719-720`). -/
theorem symUnionDualBaerLevi_not_isRightUniversalFG (X : Type u) [Infinite X] :
    ¬ IsRightUniversalCG (symUnionDualBaerLevi X) ∧
      ¬ IsRightUniversalFG (symUnionDualBaerLevi X) ∧
      rightDiameter (symUnionDualBaerLevi X) = ⊤ := by
  have huncnt : ¬ Countable (symUnionDualBaerLevi X) := fun _ ↦ by
    let emb : symSubmonoid X → symUnionDualBaerLevi X :=
      fun π ↦ ⟨π.1, Or.inl ⟨π, Subgroup.mem_top π, rfl⟩⟩
    have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext (congrArg (fun u ↦ u.1) h)
    exact not_countable_symSubmonoid X hemb.countable
  have hle : (symUnionDualBaerLevi X).toSubsemigroup ≤ (surjSubmonoid X).toSubsemigroup := by
    rintro α (⟨π, _, rfl⟩ | hα)
    · exact π.2.surjective
    · exact hα.1
  have hL : IsLStarSimple (symUnionDualBaerLevi X) := isLStarSimple_of_le_surjSubmonoid hle
  have hnotCG : ¬ IsRightUniversalCG (symUnionDualBaerLevi X) :=
    mt (countable_iff_isRightUniversalCG_of_isLStarSimple hL).mpr huncnt
  have hnotFG : ¬ IsRightUniversalFG (symUnionDualBaerLevi X) :=
    mt (countable_of_isLStarSimple_isRightUniversalFG hL) huncnt
  refine ⟨hnotCG, hnotFG, ?_⟩
  by_contra hne
  exact hnotFG (isRightUniversalFG_of_rightDiameter_lt_top (lt_top_iff_ne_top.mpr hne))

/-! ### Section 3, Part 3: $(\widehat{\alpha}, \widehat{\beta}, k)$-Inducing Sequences -/

/-- An $(\widehat{\alpha}, \widehat{\beta}, k)$-inducing sequence from $\theta$ to $\varphi$ in a
subsemigroup $S \le \mathcal{T}_X$ (`Definition`, `main.tex:736-738`). -/
def HasRightInducingSeq {X : Type u} [Infinite X] (S : Subsemigroup (Transf X)) (k : ℕ)
    (θ φ : S) : Prop :=
  ∃ ψ : Fin (k + 1) → S, ψ 0 = θ ∧ ψ (Fin.last k) = φ ∧
    ∀ i : Fin k, hatGamma (ψ i.castSucc).1 (ψ i.succ).1 ∈ S

/-- Forward-oriented $(\widehat{\alpha}, \widehat{\beta})$-sequence $\theta = \widehat{\alpha}
\gamma_1,\, \widehat{\beta}\gamma_1 = \widehat{\alpha}\gamma_2,\, \dots,\,
\widehat{\beta}\gamma_k = \varphi$ with $\gamma_i \in S$ (`\label{lem:inducing,right}` (2),
`main.tex:748-750`). -/
inductive StrictHatRightSeq {X : Type u} [Infinite X] (S : Subsemigroup (Transf X))
    (ha : hatAlpha X ∈ S) (hb : hatBeta X ∈ S) : ℕ → S → S → Prop where
  | refl (θ : S) : StrictHatRightSeq S ha hb 0 θ θ
  | step {k : ℕ} {θ ψ φ : S} (γ : S) :
      (⟨hatAlpha X, ha⟩ : S) * γ = θ →
      (⟨hatBeta X, hb⟩ : S) * γ = ψ →
      StrictHatRightSeq S ha hb k ψ φ →
      StrictHatRightSeq S ha hb (k + 1) θ φ

/-- Every `StrictHatRightSeq` of length `k` is a `USeq` for `{(⟨hatAlpha X, ha⟩, ⟨hatBeta X, hb⟩)}`
of length `k`. -/
theorem StrictHatRightSeq.toUSeq {X : Type u} [Infinite X] {S : Subsemigroup (Transf X)}
    {ha : hatAlpha X ∈ S} {hb : hatBeta X ∈ S} {k : ℕ} {θ φ : S}
    (h : StrictHatRightSeq S ha hb k θ φ) :
    USeq {((⟨hatAlpha X, ha⟩ : S), (⟨hatBeta X, hb⟩ : S))} k θ φ := by
  induction h with
  | refl _ => exact USeq.refl _
  | step γ h1 h2 _ ih =>
    exact USeq.step (uSeqStep_iff.mpr ⟨⟨hatAlpha X, ha⟩, ⟨hatBeta X, hb⟩, WithOne.coe γ,
      Or.inl rfl, h1, h2⟩) ih

/-- Concatenation of forward-oriented $(\widehat{\alpha}, \widehat{\beta})$-sequences. -/
theorem StrictHatRightSeq.trans {X : Type u} [Infinite X] {S : Subsemigroup (Transf X)}
    {ha : hatAlpha X ∈ S} {hb : hatBeta X ∈ S} {m n : ℕ} {θ ψ φ : S}
    (h₁ : StrictHatRightSeq S ha hb m θ ψ) (h₂ : StrictHatRightSeq S ha hb n ψ φ) :
    StrictHatRightSeq S ha hb (m + n) θ φ := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step γ haγ hbγ _ ih =>
    rw [Nat.succ_add]
    exact StrictHatRightSeq.step γ haγ hbγ (ih h₂)

/-- Lemma `\label{lem:inducing,right}` (`main.tex:742-752`): existence of an
$(\widehat{\alpha}, \widehat{\beta}, k)$-inducing sequence from $\theta$ to $\varphi$ in $S$ is
equivalent to existence of a forward-oriented $(\widehat{\alpha}, \widehat{\beta})$-sequence of
length $k$ in $S$. -/
theorem hasRightInducingSeq_iff_strictHatRightSeq {X : Type u} [Infinite X]
    {S : Subsemigroup (Transf X)} (ha : hatAlpha X ∈ S) (hb : hatBeta X ∈ S) {k : ℕ} {θ φ : S} :
    HasRightInducingSeq S k θ φ ↔ StrictHatRightSeq S ha hb k θ φ := by
  induction k generalizing θ with
  | zero =>
    constructor
    · rintro ⟨ψ, h0, hlast, _⟩
      have heq : θ = φ := h0.symm.trans hlast
      exact heq ▸ StrictHatRightSeq.refl θ
    · intro h
      cases h with
      | refl => exact ⟨fun _ ↦ φ, rfl, rfl, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    constructor
    · rintro ⟨ψ, h0, hlast, hstep⟩
      have hγS : hatGamma θ.1 (ψ 1).1 ∈ S := by
        have h0' := hstep 0
        have hcast : ψ (0 : Fin (m + 1)).castSucc = θ := h0
        rwa [hcast] at h0'
      let γ : S := ⟨hatGamma θ.1 (ψ 1).1, hγS⟩
      have htail : HasRightInducingSeq S m (ψ 1) φ :=
        ⟨fun j ↦ ψ j.succ, rfl, by simpa [Fin.succ_last] using hlast, fun j ↦ by
          have hj := hstep j.succ
          have hc : (j.succ).castSucc = j.castSucc.succ := by ext; simp [Fin.val_castSucc]
          rwa [hc] at hj⟩
      exact StrictHatRightSeq.step γ
        (Subtype.ext (hatAlpha_mul_hatGamma θ.1 (ψ 1).1))
        (Subtype.ext (hatBeta_mul_hatGamma θ.1 (ψ 1).1))
        ((ih (θ := ψ 1)).mp htail)
    · intro h
      cases h with
      | step γ haγ hbγ hrest =>
        obtain ⟨ψ', h0', hlast', hstep'⟩ := ih.mpr hrest
        let seq : Fin (m + 2) → S := Fin.cases (motive := fun _ ↦ S) θ ψ'
        refine ⟨seq, rfl, ?_, fun i ↦ ?_⟩
        · have hl : Fin.last (m + 1) = (Fin.last m).succ := rfl
          rw [hl]
          exact hlast'
        · refine Fin.cases ?_ (fun j ↦ ?_) i
          · have hc0 : (0 : Fin (m + 1)).castSucc = 0 := rfl
            have hs0 : (0 : Fin (m + 1)).succ = Fin.succ 0 := rfl
            change hatGamma (seq (0 : Fin (m + 1)).castSucc).1 (seq (0 : Fin (m + 1)).succ).1 ∈ S
            rw [hc0, hs0]
            change hatGamma θ.1 (ψ' 0).1 ∈ S
            rw [h0', ← haγ, ← hbγ]
            change hatGamma (hatAlpha X * γ.1) (hatBeta X * γ.1) ∈ S
            rw [hatGamma_eq_self]
            exact γ.2
          · have hcj : (j.succ).castSucc = (j.castSucc).succ := by ext; simp [Fin.val_castSucc]
            change hatGamma (seq (j.succ).castSucc).1 (seq j.succ.succ).1 ∈ S
            rw [hcj]
            exact hstep' j

/-- Proposition `\label{prop:rightdiameter}` (`main.tex:768-775`): if $\widehat{\alpha},
\widehat{\beta} \in S$ and every pair $\theta, \varphi \in S$ admits an
$(\widehat{\alpha}, \widehat{\beta}, k)$-inducing sequence for some $k \le n$, then
$\{(\widehat{\alpha}, \widehat{\beta})\}$ generates $\omega_S^r$ and $D_r(S) \le n$; moreover, if
$\widehat{\gamma}(\theta, \varphi) \in S$ for all $\theta, \varphi \in S$ ($n = 1$), then
$(\widehat{\alpha}, \widehat{\beta})$ generates the diagonal right $S$-act. -/
theorem isRightUniversalGen_and_diameter_le_of_inducing {X : Type u} [Infinite X]
    {S : Subsemigroup (Transf X)} (ha : hatAlpha X ∈ S) (hb : hatBeta X ∈ S) {n : ℕ}
    (hind : ∀ θ φ : S, ∃ k ≤ n, HasRightInducingSeq S k θ φ) :
    IsRightUniversalGen S {((⟨hatAlpha X, ha⟩ : S), (⟨hatBeta X, hb⟩ : S))} ∧
      rightDiameter S ≤ (n : ℕ∞) := by
  refine isRightUniversalGen_and_diameter_le_of_pair fun θ φ ↦ ?_
  obtain ⟨k, hkn, hk⟩ := hind θ φ
  exact ⟨k, hkn, ((hasRightInducingSeq_iff_strictHatRightSeq ha hb).mp hk).toUSeq⟩

/-- The $n = 1$ clause of Proposition `\label{prop:rightdiameter}` (`main.tex:774-775`). -/
theorem isDiagonalRightGen_of_hatGamma_mem {X : Type u} [Infinite X]
    {S : Subsemigroup (Transf X)} (ha : hatAlpha X ∈ S) (hb : hatBeta X ∈ S)
    (hγ : ∀ θ φ : S, hatGamma θ.1 φ.1 ∈ S) :
    IsDiagonalRightGen S {((⟨hatAlpha X, ha⟩ : S), (⟨hatBeta X, hb⟩ : S))} ∧
      IsDiagonalRightMonogenic S ∧
      rightDiameter S = 1 := by
  have : Nontrivial S :=
    ⟨⟨⟨hatAlpha X, ha⟩, ⟨hatBeta X, hb⟩, fun heq ↦ by
      obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
      have hx := congrFun (congrArg (Transf.toFn ∘ Subtype.val) heq) x₀
      exact Set.disjoint_left.mp (disjoint_im_hatAlpha_hatBeta X) ⟨x₀, rfl⟩ ⟨x₀, hx.symm⟩⟩⟩
  have hgen : IsDiagonalRightGen S {((⟨hatAlpha X, ha⟩ : S), (⟨hatBeta X, hb⟩ : S))} :=
    fun θ φ ↦ ⟨⟨hatAlpha X, ha⟩, ⟨hatBeta X, hb⟩, rfl, WithOne.coe ⟨hatGamma θ.1 φ.1, hγ θ φ⟩,
      Subtype.ext (hatAlpha_mul_hatGamma θ.1 φ.1),
      Subtype.ext (hatBeta_mul_hatGamma θ.1 φ.1)⟩
  have hmono : IsDiagonalRightMonogenic S := ⟨⟨hatAlpha X, ha⟩, ⟨hatBeta X, hb⟩, hgen⟩
  exact ⟨hgen, hmono, rightDiameter_eq_one_of_isDiagonalRightMonogenic hmono⟩

/-- Theorem `\label{thm:H}` (`main.tex:779-781`): the diagonal right act of $\mathcal{H}_X$ is
generated by $(\widehat{\alpha}, \widehat{\beta})$, and consequently $D_r(\mathcal{H}_X) = 1$. -/
theorem higginsSubmonoid_diagonalRight_and_diameter (X : Type u) [Infinite X] :
    let ha : hatAlpha X ∈ higginsSubmonoid X :=
      injSubmonoid_le_higginsSubmonoid X (hatAlpha_injective X)
    let hb : hatBeta X ∈ higginsSubmonoid X :=
      injSubmonoid_le_higginsSubmonoid X (hatBeta_injective X)
    IsDiagonalRightGen (higginsSubmonoid X) {(⟨hatAlpha X, ha⟩, ⟨hatBeta X, hb⟩)} ∧
      IsDiagonalRightMonogenic (higginsSubmonoid X) ∧
      rightDiameter (higginsSubmonoid X) = 1 := by
  intro ha hb
  have : Nontrivial (higginsSubmonoid X) :=
    ⟨⟨⟨hatAlpha X, ha⟩, ⟨hatBeta X, hb⟩, fun heq ↦ by
      obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
      have hx := congrFun (congrArg (Transf.toFn ∘ Subtype.val) heq) x₀
      exact Set.disjoint_left.mp (disjoint_im_hatAlpha_hatBeta X) ⟨x₀, rfl⟩ ⟨x₀, hx.symm⟩⟩⟩
  have hγH : ∀ θ φ : higginsSubmonoid X, hatGamma θ.1 φ.1 ∈ higginsSubmonoid X := by
    intro θ φ Y hY
    apply le_antisymm
    · exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
    · have hunion : Y = (Y ∩ (hatAlpha X).im) ∪ (Y ∩ (hatBeta X).im) := by
        rw [← Set.inter_union_distrib_left, im_hatAlpha_union_im_hatBeta, Set.inter_univ]
      have hmax : #X ≤ #(↑(Y ∩ (hatAlpha X).im)) + #(↑(Y ∩ (hatBeta X).im)) := by
        conv_lhs => rw [← hY, hunion]
        exact Cardinal.mk_union_le _ _
      rcases le_or_gt #X #(↑(Y ∩ (hatAlpha X).im)) with hA | hA
      · let U : Set X := (hatAlpha X).toFn ⁻¹' Y
        have himU : (hatAlpha X).toFn '' U = Y ∩ (hatAlpha X).im := by
          ext z
          simp only [Set.mem_image, U, Set.mem_preimage, Set.mem_inter_iff, Transf.mem_im_iff]
          exact ⟨fun ⟨u, huY, huz⟩ ↦ ⟨huz ▸ huY, u, huz⟩,
            fun ⟨hzY, u, huz⟩ ↦ ⟨u, huz.symm ▸ hzY, huz⟩⟩
        have hU_card : #U = #X := le_antisymm
          ((Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ)
          (by
            have h1 := Cardinal.mk_image_eq_of_injOn (hatAlpha X).toFn U
              (hatAlpha_injective X).injOn
            rw [himU] at h1
            exact hA.trans_eq h1)
        have hθU : #(↑(θ.1.toFn '' U)) = #X := θ.2 U hU_card
        have hsub : θ.1.toFn '' U ⊆ (hatGamma θ.1 φ.1).toFn '' Y := by
          rintro w ⟨u, huU, rfl⟩
          exact ⟨(hatAlpha X).toFn u, huU, toFn_hatGamma_of_mem_hatAlpha θ.1 φ.1 rfl⟩
        exact hθU ▸ Cardinal.mk_subtype_mono hsub
      · have hB : #X ≤ #(↑(Y ∩ (hatBeta X).im)) := by
          by_contra hltB
          push Not at hltB
          exact (hmax.trans_lt
            (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_mk X) hA hltB)).false
        let U : Set X := (hatBeta X).toFn ⁻¹' Y
        have himU : (hatBeta X).toFn '' U = Y ∩ (hatBeta X).im := by
          ext z
          simp only [Set.mem_image, U, Set.mem_preimage, Set.mem_inter_iff, Transf.mem_im_iff]
          exact ⟨fun ⟨u, huY, huz⟩ ↦ ⟨huz ▸ huY, u, huz⟩,
            fun ⟨hzY, u, huz⟩ ↦ ⟨u, huz.symm ▸ hzY, huz⟩⟩
        have hU_card : #U = #X := le_antisymm
          ((Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ)
          (by
            have h1 := Cardinal.mk_image_eq_of_injOn (hatBeta X).toFn U
              (hatBeta_injective X).injOn
            rw [himU] at h1
            exact hB.trans_eq h1)
        have hφU : #(↑(φ.1.toFn '' U)) = #X := φ.2 U hU_card
        have hsub : φ.1.toFn '' U ⊆ (hatGamma θ.1 φ.1).toFn '' Y := by
          rintro w ⟨u, huU, rfl⟩
          exact ⟨(hatBeta X).toFn u, huU, toFn_hatGamma_of_mem_hatBeta θ.1 φ.1 rfl⟩
        exact hφU ▸ Cardinal.mk_subtype_mono hsub
  have hgen : IsDiagonalRightGen (higginsSubmonoid X) {(⟨hatAlpha X, ha⟩, ⟨hatBeta X, hb⟩)} :=
    fun θ φ ↦ ⟨⟨hatAlpha X, ha⟩, ⟨hatBeta X, hb⟩, rfl,
      WithOne.coe ⟨hatGamma θ.1 φ.1, hγH θ φ⟩,
      Subtype.ext (hatAlpha_mul_hatGamma θ.1 φ.1),
      Subtype.ext (hatBeta_mul_hatGamma θ.1 φ.1)⟩
  have hmono : IsDiagonalRightMonogenic (higginsSubmonoid X) :=
    ⟨⟨hatAlpha X, ha⟩, ⟨hatBeta X, hb⟩, hgen⟩
  exact ⟨hgen, hmono, rightDiameter_eq_one_of_isDiagonalRightMonogenic hmono⟩

/-- Corollary (`main.tex:791-793`, combining Higgins `\cite[Corollary 1]{Higgins}` with
Theorem `\label{thm:H}`): every semigroup `S : Type u` embeds into a bisimple monoid `M : Type u`
whose diagonal right act is monogenic (and hence has right diameter `1`). -/
theorem exists_embedding_bisimple_monoid_diagonalRightMonogenic (S : Type u) [Semigroup S] :
    ∃ (M : Type u) (_ : Monoid M) (_ : Nontrivial M) (f : S →ₙ* M),
      Function.Injective f ∧
        IsBisimple M ∧
        IsDiagonalRightMonogenic M ∧
        rightDiameter M = 1 := by
  let X : Type u := WithOne S × Set (WithOne S) × ULift.{u} ℕ
  have : Infinite X := Infinite.of_injective
    (fun n : ℕ ↦ ((1 : WithOne S), (∅ : Set (WithOne S)), ULift.up n))
    fun n₁ n₂ h ↦ ULift.up.inj (Prod.mk.inj (Prod.mk.inj h).2).2
  have hS_lt_X : #(WithOne S) < #X := by
    have hcantor : #(WithOne S) < #(Set (WithOne S)) := by
      rw [Cardinal.mk_set]
      exact Cardinal.cantor #(WithOne S)
    have hle : #(Set (WithOne S)) ≤ #X :=
      Cardinal.mk_le_of_injective
        (f := fun A : Set (WithOne S) ↦ ((1 : WithOne S), A, ULift.up 0))
        fun A₁ A₂ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1
    exact hcantor.trans_le hle
  let actFn : S → X → X := fun s p ↦ (p.1 * (s : WithOne S), p.2)
  have hactH : ∀ s : S, Transf.ofFn (actFn s) ∈ higginsSubmonoid X := by
    intro s Y hY
    apply le_antisymm
    · exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
    · let Z : Set (Set (WithOne S) × ULift.{u} ℕ) := Prod.snd '' Y
      have hZ_eq : #Z = #X := by
        by_contra hne
        have hZ_lt : #Z < #X := lt_of_le_of_ne
          (Cardinal.mk_image_le.trans_eq hY) hne
        have hY_sub : Y ⊆ (Set.univ : Set (WithOne S)) ×ˢ Z := fun p hp ↦
          ⟨Set.mem_univ p.1, ⟨p, hp, rfl⟩⟩
        have hY_le : #Y ≤ #(WithOne S) * #Z := by
          calc #Y ≤ #(↑((Set.univ : Set (WithOne S)) ×ˢ Z)) := Cardinal.mk_subtype_mono hY_sub
            _ = #(↑(Set.univ : Set (WithOne S))) * #Z := by
              let ep : ↑((Set.univ : Set (WithOne S)) ×ˢ Z) ≃
                  ↑(Set.univ : Set (WithOne S)) × Z :=
                { toFun := fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
                  invFun := fun q ↦ ⟨(q.1.1, q.2.1), q.1.2, q.2.2⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl }
              rw [Cardinal.mk_congr ep, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
            _ = #(WithOne S) * #Z := by rw [Cardinal.mk_univ]
        exact (hY_le.trans_lt
          (Cardinal.mul_lt_of_lt (Cardinal.aleph0_le_mk X) hS_lt_X hZ_lt)).ne hY
      have hproj : Z ⊆ Prod.snd '' (actFn s '' Y) := by
        rintro q ⟨p, hpY, rfl⟩
        exact ⟨actFn s p, ⟨p, hpY, rfl⟩, rfl⟩
      calc #X = #Z := hZ_eq.symm
        _ ≤ #(↑(Prod.snd '' (actFn s '' Y))) := Cardinal.mk_subtype_mono hproj
        _ ≤ #(↑(actFn s '' Y)) := Cardinal.mk_image_le
  let f : S →ₙ* higginsSubmonoid X :=
    { toFun := fun s ↦ ⟨Transf.ofFn (actFn s), hactH s⟩
      map_mul' := fun s₁ s₂ ↦ Subtype.ext <| Transf.ext fun p ↦ by
        simp [actFn, mul_assoc] }
  have hf_inj : Function.Injective f := fun s₁ s₂ h ↦ by
    have hp := congrFun (congrArg (Transf.toFn ∘ Subtype.val) h)
      ((1 : WithOne S), (∅ : Set (WithOne S)), ULift.up 0)
    dsimp only [f, Function.comp_apply, Transf.toFn_ofFn, actFn] at hp
    have h1 := (Prod.mk.inj hp).1
    rw [one_mul, one_mul] at h1
    exact WithOne.coe_inj.mp h1
  obtain ⟨_, hmono, hDr⟩ := higginsSubmonoid_diagonalRight_and_diameter X
  have hnt : Nontrivial (higginsSubmonoid X) := by
    let ha : hatAlpha X ∈ higginsSubmonoid X :=
      injSubmonoid_le_higginsSubmonoid X (hatAlpha_injective X)
    let hb : hatBeta X ∈ higginsSubmonoid X :=
      injSubmonoid_le_higginsSubmonoid X (hatBeta_injective X)
    refine ⟨⟨⟨hatAlpha X, ha⟩, ⟨hatBeta X, hb⟩, fun heq ↦ ?_⟩⟩
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    have hx := congrFun (congrArg (Transf.toFn ∘ Subtype.val) heq) x₀
    exact Set.disjoint_left.mp (disjoint_im_hatAlpha_hatBeta X) ⟨x₀, rfl⟩ ⟨x₀, hx.symm⟩
  exact ⟨higginsSubmonoid X, inferInstance, hnt, f, hf_inj,
    isBisimple_higginsSubmonoid X, hmono, hDr⟩

/-- Theorem (`main.tex:797-799`): the semigroup $\mathcal{T}_X \setminus \mathcal{S}\mathit{urj}_X$
has finitely generated universal right congruence (generated by $(\widehat{\alpha},
\widehat{\beta})$) and right diameter `2`. -/
theorem rightDiameter_nonSurjSubsemigroup (X : Type u) [Infinite X] :
    let ha : hatAlpha X ∈ nonSurjSubsemigroup X := fun hsurj ↦ by
      obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
      obtain ⟨u, hu⟩ := hsurj ((hatBeta X).toFn x₀)
      exact Set.disjoint_left.mp (disjoint_im_hatAlpha_hatBeta X) ⟨u, hu⟩ ⟨x₀, rfl⟩
    let hb : hatBeta X ∈ nonSurjSubsemigroup X := fun hsurj ↦ by
      obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
      obtain ⟨u, hu⟩ := hsurj ((hatAlpha X).toFn x₀)
      exact Set.disjoint_left.mp (disjoint_im_hatAlpha_hatBeta X) ⟨x₀, rfl⟩ ⟨u, hu⟩
    IsRightUniversalGen (nonSurjSubsemigroup X) {(⟨hatAlpha X, ha⟩, ⟨hatBeta X, hb⟩)} ∧
      IsRightUniversalFG (nonSurjSubsemigroup X) ∧
      rightDiameter (nonSurjSubsemigroup X) = 2 := by
  intro ha hb
  let S := nonSurjSubsemigroup X
  have : Nontrivial S :=
    (isCardTransitive_nonSurjSubsemigroup X |>.isFinitelyTransitive
      (Cardinal.aleph0_le_mk X)).nontrivial
  have hind : ∀ θ φ : S, ∃ k ≤ 2, HasRightInducingSeq S k θ φ := by
    intro θ φ
    have hz₁ : ∃ z₁ : X, z₁ ∉ θ.1.im := by
      by_contra hall; push Not at hall; exact θ.2 hall
    have hz₂ : ∃ z₂ : X, z₂ ∉ φ.1.im := by
      by_contra hall; push Not at hall; exact φ.2 hall
    obtain ⟨z₁, hz₁⟩ := hz₁
    obtain ⟨z₂, hz₂⟩ := hz₂
    have hfin12 : ({z₁, z₂} : Set X).Finite := (Set.finite_singleton z₂).insert z₁
    have : Finite ↑({z₁, z₂} : Set X) := hfin12.to_subtype
    have hlt12 : #(↑({z₁, z₂} : Set X)) < #X :=
      (Cardinal.lt_aleph0_of_finite _).trans_le (Cardinal.aleph0_le_mk X)
    have hne_compl : (Set.univ \ ({z₁, z₂} : Set X)).Nonempty := by
      have hc := card_diff_eq_of_lt (B := (Set.univ : Set X)) (A := {z₁, z₂})
        (by rw [Cardinal.mk_univ]; exact Cardinal.aleph0_le_mk X)
        (by rwa [Cardinal.mk_univ])
      rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hc, Cardinal.mk_univ]
      exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk X)).ne'
    obtain ⟨y, _, hy_not⟩ := hne_compl
    have hy₁ : y ≠ z₁ := fun h ↦ hy_not (Or.inl h)
    have hy₂ : y ≠ z₂ := fun h ↦ hy_not (Or.inr h)
    have hcy_mem : Transf.const y ∈ S := fun hsurj ↦ by
      obtain ⟨u, hu⟩ := hsurj z₁
      exact hy₁ hu
    let cy : S := ⟨Transf.const y, hcy_mem⟩
    have hγ₁ : hatGamma θ.1 cy.1 ∈ S := fun hsurj ↦ by
      have him : (hatGamma θ.1 cy.1).im = Set.univ := Set.range_eq_univ.mpr hsurj
      rw [im_hatGamma] at him
      have hz_in : z₁ ∈ θ.1.im ∪ cy.1.im := him ▸ Set.mem_univ z₁
      rcases hz_in with hzθ | ⟨u, hu⟩
      · exact hz₁ hzθ
      · exact hy₁ hu
    have hγ₂ : hatGamma cy.1 φ.1 ∈ S := fun hsurj ↦ by
      have him : (hatGamma cy.1 φ.1).im = Set.univ := Set.range_eq_univ.mpr hsurj
      rw [im_hatGamma] at him
      have hz_in : z₂ ∈ cy.1.im ∪ φ.1.im := him ▸ Set.mem_univ z₂
      rcases hz_in with ⟨u, hu⟩ | hzφ
      · exact hy₂ hu
      · exact hz₂ hzφ
    let seq3 : Fin 3 → S
      | ⟨0, _⟩ => θ
      | ⟨1, _⟩ => cy
      | ⟨2, _⟩ => φ
    refine ⟨2, le_rfl, seq3, rfl, rfl, fun i ↦ ?_⟩
    fin_cases i
    · exact hγ₁
    · exact hγ₂
  obtain ⟨hgen, hle2⟩ := isRightUniversalGen_and_diameter_le_of_inducing ha hb hind
  have hFG : IsRightUniversalFG S := ⟨_, Set.finite_singleton _, hgen⟩
  have hge1 : (1 : ℕ∞) ≤ rightDiameter S := one_le_rightDiameter
  have hne1 : rightDiameter S ≠ 1 :=
    mt isDiagonalRightFG_iff_rightDiameter_eq_one.mpr
      (not_isDiagonalActsFG_nonSurjSubsemigroup X).1
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (hle2.trans_lt (ENat.natCast_lt_top 2)).ne
  rw [← hd] at hge1 hle2 hne1 ⊢
  have hd1 : 1 ≤ d := by exact_mod_cast hge1
  have hd2 : d ≤ 2 := by exact_mod_cast hle2
  have hdne : d ≠ 1 := fun h ↦ hne1 (by simp [h])
  have hdeq : d = 2 := by omega
  exact ⟨hgen, hFG, by simp [hdeq]⟩

/-! ### Lemma `\label{lem:BL}` (`main.tex:810-814`) and Sequence Lifting -/

/-- $\widehat{\gamma}(\theta, \varphi)$ is injective whenever $\theta$ and $\varphi$ are injective
with disjoint images (`main.tex:819`, `921`). -/
theorem hatGamma_injective_of_disjoint {X : Type u} [Infinite X] {θ φ : Transf X}
    (hθ : Function.Injective θ.toFn) (hφ : Function.Injective φ.toFn)
    (hdisj : Disjoint θ.im φ.im) :
    Function.Injective (hatGamma θ φ).toFn := by
  intro x₁ x₂ h
  rcases (im_hatAlpha_union_im_hatBeta X ▸ Set.mem_univ x₁) with ⟨u₁, rfl⟩ | ⟨u₁, rfl⟩ <;>
    rcases (im_hatAlpha_union_im_hatBeta X ▸ Set.mem_univ x₂) with ⟨u₂, rfl⟩ | ⟨u₂, rfl⟩
  · rw [toFn_hatGamma_of_mem_hatAlpha θ φ rfl, toFn_hatGamma_of_mem_hatAlpha θ φ rfl] at h
    exact congrArg (hatAlpha X).toFn (hθ h)
  · rw [toFn_hatGamma_of_mem_hatAlpha θ φ rfl, toFn_hatGamma_of_mem_hatBeta θ φ rfl] at h
    exact (Set.disjoint_left.mp hdisj ⟨u₁, rfl⟩ ⟨u₂, h.symm⟩).elim
  · rw [toFn_hatGamma_of_mem_hatBeta θ φ rfl, toFn_hatGamma_of_mem_hatAlpha θ φ rfl] at h
    exact (Set.disjoint_left.mp hdisj ⟨u₂, h.symm⟩ ⟨u₁, rfl⟩).elim
  · rw [toFn_hatGamma_of_mem_hatBeta θ φ rfl, toFn_hatGamma_of_mem_hatBeta θ φ rfl] at h
    exact congrArg (hatBeta X).toFn (hφ h)

/-- Monotonicity of `StrictHatRightSeq` along an inclusion $K \le S$ of subsemigroups of
$\mathcal{T}_X$. -/
theorem StrictHatRightSeq.mono {X : Type u} [Infinite X] {K S : Subsemigroup (Transf X)}
    (hKS : K ≤ S) {haK : hatAlpha X ∈ K} {hbK : hatBeta X ∈ K} {k : ℕ} {θ φ : K}
    (h : StrictHatRightSeq K haK hbK k θ φ) :
    StrictHatRightSeq S (hKS haK) (hKS hbK) k ⟨θ.1, hKS θ.2⟩ ⟨φ.1, hKS φ.2⟩ := by
  induction h with
  | refl x => exact StrictHatRightSeq.refl ⟨x.1, hKS x.2⟩
  | @step _ θ' ψ' _ γ haγ hbγ _ ih =>
    exact StrictHatRightSeq.step ⟨γ.1, hKS γ.2⟩
      (Subtype.ext (by change hatAlpha X * γ.1 = θ'.1; exact congrArg Subtype.val haγ))
      (Subtype.ext (by change hatBeta X * γ.1 = ψ'.1; exact congrArg Subtype.val hbγ)) ih

/-- Lemma `\label{lem:BL}` (`main.tex:810-814`): for any $\theta, \varphi \in \mathcal{BL}_X$ with
$|X \setminus (\mathrm{im}\,\theta \cup \mathrm{im}\,\varphi)| = |X|$, there exists a
forward-oriented $(\widehat{\alpha}, \widehat{\beta})$-sequence from $\theta$ to $\varphi$ of
length `2` in $\mathcal{BL}_X$. -/
theorem exists_strictHatRightSeq_two_baerLevi {X : Type u} [Infinite X] (θ φ : baerLevi X)
    (hcompl : #(↑(Set.univ \ (θ.1.im ∪ φ.1.im))) = #X) :
    StrictHatRightSeq (baerLevi X) (hatAlpha_mem_baerLevi X) (hatBeta_mem_baerLevi X) 2 θ φ := by
  let Z : Set X := θ.1.im ∪ φ.1.im
  obtain ⟨W₁, W₂, hdisjW, hunionW, hW₁, hW₂⟩ :=
    exists_disjoint_union_eq_card (S := Set.univ \ Z) (q := #X)
      (hcompl ▸ Cardinal.aleph0_le_mk X) (hcompl ▸ le_rfl)
  rw [hcompl] at hW₁
  have e : X ≃ W₁ := Classical.choice (Cardinal.eq.mp hW₁.symm)
  let lam : Transf X := Transf.ofFn fun x ↦ (e x).1
  have hlam_inj : Function.Injective lam.toFn := Subtype.val_injective.comp e.injective
  have hlam_im : lam.im = W₁ := by
    ext y
    simp only [Transf.im_def, lam, Transf.toFn_ofFn, Set.mem_range]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (e x).2, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩⟩
  have hW₁_sub : W₁ ⊆ Set.univ \ Z := fun y hy ↦ hunionW ▸ Or.inl hy
  have hW₂_sub_compl : W₂ ⊆ Set.univ \ (Z ∪ W₁) := fun y hyW₂ ↦
    ⟨Set.mem_univ y, fun hyU ↦ hyU.elim
      (fun hyZ ↦ (hunionW ▸ Or.inr hyW₂ : y ∈ Set.univ \ Z).2 hyZ)
      (fun hyW₁ ↦ Set.disjoint_left.mp hdisjW hyW₁ hyW₂)⟩
  have hlam_BL : lam ∈ baerLevi X := ⟨hlam_inj, le_antisymm
    ((Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ)
    (hW₂ ▸ Cardinal.mk_subtype_mono (hW₂_sub_compl.trans <|
      Set.sdiff_subset_sdiff_right (hlam_im ▸ Set.subset_union_right)))⟩
  have hdisj_θ : Disjoint θ.1.im lam.im := by
    rw [hlam_im, Set.disjoint_left]
    intro y hyθ hyW₁
    exact (hW₁_sub hyW₁).2 (Or.inl hyθ)
  have hdisj_φ : Disjoint lam.im φ.1.im := by
    rw [hlam_im, Set.disjoint_left]
    intro y hyW₁ hyφ
    exact (hW₁_sub hyW₁).2 (Or.inr hyφ)
  have hγ₁_BL : hatGamma θ.1 lam ∈ baerLevi X := ⟨hatGamma_injective_of_disjoint θ.2.1 hlam_inj
    hdisj_θ, le_antisymm
      ((Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ)
      (hW₂ ▸ Cardinal.mk_subtype_mono (hW₂_sub_compl.trans <| by
        rw [im_hatGamma, hlam_im]
        exact Set.sdiff_subset_sdiff_right
          (Set.union_subset_union_left W₁ Set.subset_union_left)))⟩
  have hγ₂_BL : hatGamma lam φ.1 ∈ baerLevi X := ⟨hatGamma_injective_of_disjoint hlam_inj φ.2.1
    hdisj_φ, le_antisymm
      ((Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ)
      (hW₂ ▸ Cardinal.mk_subtype_mono (hW₂_sub_compl.trans <| by
        rw [im_hatGamma, hlam_im]
        exact Set.sdiff_subset_sdiff_right
          (fun y hy ↦ hy.elim (Or.inr) (fun hyφ ↦ Or.inl (Or.inr hyφ)))))⟩
  let seq3 : Fin 3 → baerLevi X
    | ⟨0, _⟩ => θ
    | ⟨1, _⟩ => ⟨lam, hlam_BL⟩
    | ⟨2, _⟩ => φ
  refine (hasRightInducingSeq_iff_strictHatRightSeq
    (hatAlpha_mem_baerLevi X) (hatBeta_mem_baerLevi X)).mp ⟨seq3, rfl, rfl, fun i ↦ ?_⟩
  fin_cases i
  · exact hγ₁_BL
  · exact hγ₂_BL

end Papers.arxiv_2310_07655

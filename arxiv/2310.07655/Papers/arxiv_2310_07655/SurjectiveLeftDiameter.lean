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

public import Papers.arxiv_2310_07655.LeftDiameter

/-!
# Left Diameter of Surjective and Dual Baer–Levi Transformation Monoids

This module formalizes the second half of Section 4 (`\label{sec:left}`, `main.tex:1163-1330`) of
`arXiv:2310.07655`, determining the left diameter of $\mathcal{DBL}_X^1$, $G \cup \mathcal{DBL}_X$
(for finite $G \le \mathcal{S}_X$), $\mathcal{S}_X \cup \mathcal{DBL}_X$,
$\mathcal{S}\mathit{urj}_X$, and intermediate submonoids:

- Colarge subsets (`IsColarge`) and Lemma `\label{lem:colarge}`
  (`subsingleton_not_isColarge_of_pairwise_disjoint`, `subsingleton_not_isColarge_union_fiber`,
  `lem_colarge_iUnion_fiber`).
- Proposition `\label{prop:DBL1,Surj}` (`prop_dblWithOne_le_surjSubmonoid_leftDiameter`): for any
  submonoid $\mathcal{DBL}_X^1 \le S \le \mathcal{S}\mathit{urj}_X$, $\omega_S^l$ is finitely
  generated and $D_l(S) \in \{3, 4\}$.
- Counterexample and sharp repair for the prose remark (`main.tex:1190`):
  `exists_subsemigroup_le_surjSubmonoid_finite_diff_dualBaerLevi_not_sym`,
  `counterexample_surj_diff_dualBaerLevi_nat`, and
  `mem_symSubmonoid_and_inv_mem_of_finite_mulClosed_diffDualBaerLevi`.
- Theorem `\label{thm:DBL1}` (`leftDiameter_groupUnionDualBaerLevi_of_finite`,
  `leftDiameter_dualBaerLeviWithOne`): $D_l(G \cup \mathcal{DBL}_X) = 3$ for finite
  $G \le \mathcal{S}_X$, and $D_l(\mathcal{DBL}_X^1) = 3$.
- Proposition `\label{prop:S,Surj}` (`four_le_leftDiameter_of_symSubmonoid_le_surj`) and Theorem
  `\label{thm:S,Surj}` (`leftDiameter_eq_four_of_symUnionDualBaerLevi_le_surj`,
  `leftDiameter_symUnionDualBaerLevi`, `leftDiameter_surjSubmonoid`).
- Howie–Ruškuc–Higgins invariants $K(\alpha)$ and $k(\alpha)$ (`howieKSet`, `howieKCard`),
  Proposition `\label{prop:containDBL}` (`dualBaerLevi_le_iff_exists_howieKCard_eq`), and the
  proved implications of the closing Open Problem (`main.tex:1321-1330`,
  `surj_submonoid_diameter_implications`).

## Source correspondence

- `main.tex` (`arXiv:2310.07655`):
  - `\label{lem:colarge}` (`main.tex:1165-1173`): `IsColarge`,
    `subsingleton_not_isColarge_of_pairwise_disjoint`, `subsingleton_not_isColarge_union_fiber`,
    `lem_colarge_iUnion_fiber`.
  - `\label{prop:DBL1,Surj}` (`main.tex:1175-1188`):
    `prop_dblWithOne_le_surjSubmonoid_leftDiameter`.
  - Prose remark (`main.tex:1190`):
    `exists_subsemigroup_le_surjSubmonoid_finite_diff_dualBaerLevi_not_sym`,
    `counterexample_surj_diff_dualBaerLevi_nat`,
    `mem_symSubmonoid_and_inv_mem_of_finite_mulClosed_diffDualBaerLevi`.
  - `\label{thm:DBL1}` (`main.tex:1193-1199`): `leftDiameter_groupUnionDualBaerLevi_of_finite`,
    `leftDiameter_dualBaerLeviWithOne`.
  - `\label{prop:S,Surj}` (`main.tex:1209-1293`): `four_le_leftDiameter_of_symSubmonoid_le_surj`.
  - `\label{thm:S,Surj}` (`main.tex:1297-1299`):
    `leftDiameter_eq_four_of_symUnionDualBaerLevi_le_surj`, `leftDiameter_symUnionDualBaerLevi`,
    `leftDiameter_surjSubmonoid`.
  - `\label{prop:containDBL}` & Open Problem (`main.tex:1304-1330`): `howieKSet`, `howieKCard`,
    `mem_dualBaerLevi_iff_howieKSet_eq_univ`, `dualBaerLevi_le_iff_exists_howieKCard_eq`,
    `surj_submonoid_diameter_implications`.

## Formalization Notes

- `main.tex:1190` (`arXiv:2310.07655`): the passing prose remark stating that for a subsemigroup
  $S \le \mathcal{S}\mathit{urj}_X$, if $S \setminus \mathcal{DBL}_X$ is finite and non-empty then
  it is a subgroup of $\mathcal{S}_X$, omits closure of $S \setminus \mathcal{DBL}_X$ under
  multiplication: for every infinite set $X$, there exists $\alpha \in \mathcal{S}\mathit{urj}_X
  \setminus (\mathcal{DBL}_X \cup \mathcal{S}_X)$ with $\alpha^2 \in \mathcal{DBL}_X$, so
  $S = \{\alpha\} \cup \mathcal{DBL}_X$ is a subsemigroup of $\mathcal{S}\mathit{urj}_X$ with
  $S \setminus \mathcal{DBL}_X = \{\alpha\}$ finite and non-empty, yet not contained in
  $\mathcal{S}_X$ (`exists_subsemigroup_le_surjSubmonoid_finite_diff_dualBaerLevi_not_sym`). No
  numbered theorem in the paper uses this remark (`\label{thm:DBL1}` explicitly assumes a finite
  subgroup $G \le \mathcal{S}_X$), and adding multiplicative closure of $S \setminus
  \mathcal{DBL}_X$ makes the statement hold
  (`mem_symSubmonoid_and_inv_mem_of_finite_mulClosed_diffDualBaerLevi`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2310_07655

open Cardinal Semigroup InverseSemigroup

universe u

/-! ### Colarge Subsets and Lemma `\label{lem:colarge}` (`main.tex:1163-1173`) -/

/-- A subset $Y \subseteq X$ is *colarge* in $X$ if $|X \setminus Y| = |X|$ (`main.tex:1163`). -/
def IsColarge {X : Type u} (Y : Set X) : Prop :=
  #(↑(Set.univ \ Y)) = #X

theorem isColarge_empty (X : Type u) : IsColarge (∅ : Set X) := by
  simp [IsColarge]

theorem isColarge_sdiff_right {X : Type u} {Y F : Set X} (hY : IsColarge Y) :
    IsColarge (Y \ F) := by
  refine le_antisymm
    ((Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ) ?_
  rw [← hY]
  exact Cardinal.mk_subtype_mono (Set.sdiff_subset_sdiff_right Set.sdiff_subset)

theorem isColarge_union_finite {X : Type u} [Infinite X] {Y F : Set X}
    (hY : IsColarge Y) (hF : F.Finite) : IsColarge (Y ∪ F) := by
  have heq : Set.univ \ (Y ∪ F) = (Set.univ \ Y) \ F := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union, not_or]
  have : Finite F := hF.to_subtype
  have hFlt : #F < #(↑(Set.univ \ Y)) := by
    rw [hY]
    exact (Cardinal.lt_aleph0_of_finite F).trans_le (Cardinal.aleph0_le_mk X)
  rw [IsColarge, heq]
  exact (card_diff_eq_of_lt (hY ▸ Cardinal.aleph0_le_mk X) hFlt).trans hY

/-- Every fiber of a surjective transformation on an infinite set `X` is colarge
(`main.tex:1239`). -/
theorem isColarge_fiber_of_surjective {X : Type u} [Infinite X] {α : Transf X}
    (hα : α ∈ surjSubmonoid X) (a : X) : IsColarge (α.fiber a) := by
  apply le_antisymm
  · exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
  · classical
    have hc_a : #(↑(Set.univ \ ({a} : Set X))) = #X := by
      simpa only [Cardinal.mk_univ] using card_diff_eq_of_lt (B := (Set.univ : Set X))
        (A := {a}) (by rw [Cardinal.mk_univ]; exact Cardinal.aleph0_le_mk X)
        (by rw [Cardinal.mk_univ, Cardinal.mk_singleton]
            exact Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_mk X))
    rw [← hc_a]
    refine Cardinal.mk_le_of_injective
      (f := fun z : ↑(Set.univ \ ({a} : Set X)) ↦
        (⟨Classical.choose (hα z.1), Set.mem_univ _, fun hmem ↦
          z.2.2 ((Classical.choose_spec (hα z.1)).symm.trans hmem)⟩ :
          ↑(Set.univ \ α.fiber a))) ?_
    intro z₁ z₂ hz
    apply Subtype.ext
    have h1 := Classical.choose_spec (hα z₁.1)
    have h2 := Classical.choose_spec (hα z₂.1)
    rw [← h1, ← h2]
    exact congrArg α.toFn (congrArg Subtype.val hz)

/-- General pairwise-disjoint form of Lemma `\label{lem:colarge}` (`main.tex:1165-1173`): if
$Y \subseteq X$ is colarge and `F : X → Set X` is a pairwise disjoint family of subsets of `X`,
then there is at most one `x : X` such that `Y ∪ F x` is not colarge. -/
theorem subsingleton_not_isColarge_of_pairwise_disjoint {X : Type u} [Infinite X] {Y : Set X}
    (hY : IsColarge Y) {F : X → Set X} (hdisj : ∀ x y : X, x ≠ y → Disjoint (F x) (F y)) :
    { x : X | ¬ IsColarge (Y ∪ F x) }.Subsingleton := by
  intro x hx y hy
  by_contra hne
  have hsub_x : Set.univ \ Y ⊆ (Set.univ \ (Y ∪ F x)) ∪ (F x \ Y) := fun z hz ↦ by
    by_cases hzx : z ∈ F x
    · exact Or.inr ⟨hzx, hz.2⟩
    · exact Or.inl ⟨Set.mem_univ z, fun h ↦ h.elim hz.2 hzx⟩
  have hlt_ux : #(↑(Set.univ \ (Y ∪ F x))) < #X :=
    lt_of_le_of_ne
      ((Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ) hx
  have hFx_card : #(↑(F x \ Y)) = #X := by
    apply le_antisymm
    · exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
    · by_contra hlt_fx
      push Not at hlt_fx
      have hsum : #X ≤ #(↑(Set.univ \ (Y ∪ F x))) + #(↑(F x \ Y)) := by
        rw [← hY]
        exact (Cardinal.mk_subtype_mono hsub_x).trans (Cardinal.mk_union_le _ _)
      exact (hsum.trans_lt (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_mk X) hlt_ux hlt_fx)).false
  have hsub_y : F x \ Y ⊆ Set.univ \ (Y ∪ F y) := fun z ⟨hzx, hzY⟩ ↦
    ⟨Set.mem_univ z, fun h ↦ h.elim hzY (Set.disjoint_left.mp (hdisj x y hne) hzx)⟩
  have hy_col : IsColarge (Y ∪ F y) := le_antisymm
    ((Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ)
    (hFx_card ▸ Cardinal.mk_subtype_mono hsub_y)
  exact hy hy_col

/-- Lemma `\label{lem:colarge}` (`main.tex:1165-1173`) for an arbitrary colarge subset $Y$ and
transformation $\alpha \in \mathcal{T}_X$. -/
theorem subsingleton_not_isColarge_union_fiber {X : Type u} [Infinite X] {Y : Set X}
    (hY : IsColarge Y) (α : Transf X) :
    { x : X | ¬ IsColarge (Y ∪ α.fiber x) }.Subsingleton :=
  subsingleton_not_isColarge_of_pairwise_disjoint hY fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ hx hy ↦ hne (hx.symm.trans hy)

/-- Indexed finite-union statement of Lemma `\label{lem:colarge}` (`main.tex:1165-1167`). -/
theorem lem_colarge_iUnion_fiber {X : Type u} [Infinite X] {m : ℕ}
    (α : Fin m → Transf X) (xPt : Fin m → X) (αLast : Transf X)
    (hY : IsColarge (⋃ i : Fin m, (α i).fiber (xPt i))) :
    { x : X | ¬ IsColarge ((⋃ i : Fin m, (α i).fiber (xPt i)) ∪ αLast.fiber x) }.Subsingleton :=
  subsingleton_not_isColarge_union_fiber hY αLast

/-! ### Inverses in $\mathcal{S}_X$ and Ideal Property of
$\mathcal{S}\mathit{urj}_X \setminus \mathcal{S}_X$ -/

/-- Two-sided inverse of $\alpha \in \mathcal{S}_X$ in `Transf X`. -/
noncomputable def symInv {X : Type u} (α : Transf X) (hα : α ∈ symSubmonoid X) : Transf X :=
  Transf.ofFn (Equiv.ofBijective α.toFn hα).symm

theorem symInv_mem_symSubmonoid {X : Type u} (α : Transf X) (hα : α ∈ symSubmonoid X) :
    symInv α hα ∈ symSubmonoid X :=
  (Equiv.ofBijective α.toFn hα).symm.bijective

@[simp] theorem mul_symInv {X : Type u} (α : Transf X) (hα : α ∈ symSubmonoid X) :
    α * symInv α hα = 1 := by
  ext x
  exact (Equiv.ofBijective α.toFn hα).symm_apply_apply x

@[simp] theorem symInv_mul {X : Type u} (α : Transf X) (hα : α ∈ symSubmonoid X) :
    symInv α hα * α = 1 := by
  ext x
  exact (Equiv.ofBijective α.toFn hα).apply_symm_apply x

theorem toFn_symInv_apply_eq_iff {X : Type u} (α : Transf X) (hα : α ∈ symSubmonoid X)
    (x y : X) : (symInv α hα).toFn y = x ↔ α.toFn x = y :=
  ⟨fun h ↦ by rw [← h]; exact (Equiv.ofBijective α.toFn hα).apply_symm_apply y,
   fun h ↦ by rw [← h]; exact (Equiv.ofBijective α.toFn hα).symm_apply_apply x⟩

/-- Gallagher's ideal property (`main.tex:1187`, `1263`): $\mathcal{S}\mathit{urj}_X \setminus
\mathcal{S}_X$ is a two-sided ideal of $\mathcal{S}\mathit{urj}_X$, i.e., for $\gamma, \alpha \in
\mathcal{S}\mathit{urj}_X$, $\gamma\alpha \in \mathcal{S}_X$ iff $\gamma \in \mathcal{S}_X$ and
$\alpha \in \mathcal{S}_X$. -/
theorem mul_mem_symSubmonoid_iff_of_surj {X : Type u} {γ α : Transf X}
    (hγ : γ ∈ surjSubmonoid X) (hα : α ∈ surjSubmonoid X) :
    γ * α ∈ symSubmonoid X ↔ γ ∈ symSubmonoid X ∧ α ∈ symSubmonoid X := by
  refine ⟨fun hprod ↦ ?_, fun ⟨h1, h2⟩ ↦ (symSubmonoid X).mul_mem h1 h2⟩
  have hγ_inj : Function.Injective γ.toFn := fun x₁ x₂ hx ↦
    hprod.injective (congrArg α.toFn hx)
  have hα_inj : Function.Injective α.toFn := fun y₁ y₂ hy ↦ by
    obtain ⟨x₁, rfl⟩ := hγ y₁
    obtain ⟨x₂, rfl⟩ := hγ y₂
    exact congrArg γ.toFn (hprod.injective hy)
  exact ⟨⟨hγ_inj, hγ⟩, ⟨hα_inj, hα⟩⟩

/-! ### Monoid `LSeq` Padding and Proposition `\label{prop:DBL1,Surj}` (`main.tex:1175-1188`) -/

private lemma lSeqStep_monoid_exists {M : Type*} [Monoid M] {U : Set M} {x y : M}
    (h : LSeqStep (U ×ˢ U) x y) :
    ∃ g : M, ∃ a : U, ∃ b : U, g * a.1 = x ∧ g * b.1 = y := by
  obtain ⟨u, v, s, huv, hu, hv⟩ := lSeqStep_iff.mp h
  have huU : u ∈ U := huv.elim And.left And.right
  have hvU : v ∈ U := huv.elim And.right And.left
  cases s with
  | one =>
    rw [lmulOne_one] at hu hv
    exact ⟨1, ⟨u, huU⟩, ⟨v, hvU⟩, by simpa using hu, by simpa using hv⟩
  | coe c =>
    rw [lmulOne_coe] at hu hv
    exact ⟨c, ⟨u, huU⟩, ⟨v, hvU⟩, hu, hv⟩

private lemma lSeq_pad_of_le {M : Type*} [Monoid M] {U : Set M} (h1 : (1 : M) ∈ U)
    {k n : ℕ} (hkn : k ≤ n) {x y : M} (h : LSeq (U ×ˢ U) k x y) :
    LSeq (U ×ˢ U) n x y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  induction d with
  | zero => simpa using h
  | succ d ih =>
    have hself : LSeqStep (U ×ˢ U) y y :=
      lSeqStep_iff.mpr ⟨1, 1, WithOne.coe y, Or.inl ⟨h1, h1⟩,
        by simp [lmulOne_coe], by simp [lmulOne_coe]⟩
    rw [Nat.add_succ]
    exact (ih (Nat.le_add_right k d)).trans (LSeq.single hself)

private lemma lSeq_two_monoid {M : Type*} [Monoid M] {U : Set M} (h1 : (1 : M) ∈ U)
    {k : ℕ} (hk : k ≤ 2) {θ φ : M} (h : LSeq (U ×ˢ U) k θ φ) :
    ∃ γ δ : M, ∃ a b l m : U,
      γ * a.1 = θ ∧ γ * b.1 = δ * l.1 ∧ δ * m.1 = φ := by
  have h2 := lSeq_pad_of_le h1 hk h
  obtain ⟨ψ₁, hs1, ht1⟩ := lSeq_succ_iff.mp h2
  obtain ⟨ψ₂, hs2, ht2⟩ := lSeq_succ_iff.mp ht1
  obtain rfl : ψ₂ = φ := lSeq_zero_iff.mp ht2
  obtain ⟨γ, a, b, h1a, h1b⟩ := lSeqStep_monoid_exists hs1
  obtain ⟨δ, l, m, h2l, h2m⟩ := lSeqStep_monoid_exists hs2
  exact ⟨γ, δ, a, b, l, m, h1a, h1b.trans h2l.symm, h2m⟩

private lemma lSeq_three_monoid {M : Type*} [Monoid M] {U : Set M} (h1 : (1 : M) ∈ U)
    {k : ℕ} (hk : k ≤ 3) {θ φ : M} (h : LSeq (U ×ˢ U) k θ φ) :
    ∃ γ₁ γ₂ γ₃ : M, ∃ a₁ b₁ a₂ b₂ a₃ b₃ : U,
      γ₁ * a₁.1 = θ ∧ γ₁ * b₁.1 = γ₂ * a₂.1 ∧ γ₂ * b₂.1 = γ₃ * a₃.1 ∧ γ₃ * b₃.1 = φ := by
  have h3 := lSeq_pad_of_le h1 hk h
  obtain ⟨ψ₁, hs1, ht1⟩ := lSeq_succ_iff.mp h3
  obtain ⟨ψ₂, hs2, ht2⟩ := lSeq_succ_iff.mp ht1
  obtain ⟨ψ₃, hs3, ht3⟩ := lSeq_succ_iff.mp ht2
  obtain rfl : ψ₃ = φ := lSeq_zero_iff.mp ht3
  obtain ⟨γ₁, a₁, b₁, h1a, h1b⟩ := lSeqStep_monoid_exists hs1
  obtain ⟨γ₂, a₂, b₂, h2a, h2b⟩ := lSeqStep_monoid_exists hs2
  obtain ⟨γ₃, a₃, b₃, h3a, h3b⟩ := lSeqStep_monoid_exists hs3
  exact ⟨γ₁, γ₂, γ₃, a₁, b₁, a₂, b₂, a₃, b₃, h1a, h1b.trans h2a.symm, h2b.trans h3a.symm, h3b⟩

private lemma exists_colarge_fiber_choice {X : Type u} [Infinite X] {m : ℕ}
    (φ : Fin m → Transf X) :
    ∃ yOf : Fin m → X, IsColarge (⋃ i : Fin m, (φ i).fiber (yOf i)) := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp [IsColarge]
  | succ m ih =>
    obtain ⟨yInit, hCol⟩ := ih (fun i ↦ φ i.castSucc)
    have hsub := subsingleton_not_isColarge_union_fiber hCol (φ (Fin.last m))
    obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
    have hex : ∃ yLast : X,
        IsColarge ((⋃ i : Fin m, (φ i.castSucc).fiber (yInit i)) ∪
          (φ (Fin.last m)).fiber yLast) := by
      by_cases hx₀ : IsColarge
          ((⋃ i : Fin m, (φ i.castSucc).fiber (yInit i)) ∪ (φ (Fin.last m)).fiber x₀)
      · exact ⟨x₀, hx₀⟩
      · refine ⟨x₁, ?_⟩
        by_contra hx₁
        exact hne (hsub hx₀ hx₁)
    obtain ⟨yLast, hyLast⟩ := hex
    refine ⟨Fin.snoc (α := fun _ ↦ X) yInit yLast, ?_⟩
    have hunion : (⋃ i : Fin (m + 1), (φ i).fiber (Fin.snoc (α := fun _ ↦ X) yInit yLast i)) =
        (⋃ i : Fin m, (φ i.castSucc).fiber (yInit i)) ∪ (φ (Fin.last m)).fiber yLast := by
      ext u
      simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ']
      simp [Fin.snoc]
    rwa [hunion]

private lemma exists_iUnion_disjoint_eq_card {X I : Type u}
    {S : Set X} {q : Cardinal.{u}}
    (hq_inf : ℵ₀ ≤ q) (hI : #I = q) (hS : #S = q) :
    ∃ B : I → Set X, (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (⋃ i, B i) = S ∧ ∀ i, #(↑(B i)) = q := by
  have hprod : #(I × q.out) = #S := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hI, Cardinal.mk_out,
      Cardinal.mul_eq_self hq_inf, hS]
  have e : I × q.out ≃ S := Classical.choice (Cardinal.eq.mp hprod)
  refine ⟨fun i ↦ Set.range (fun a : q.out ↦ (e (i, a)).1), ?_, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, h⟩
    exact hij (Prod.mk.inj (e.injective (Subtype.ext h.symm))).1
  · ext u
    simp only [Set.mem_iUnion, Set.mem_range]
    refine ⟨fun ⟨i, a, h⟩ ↦ h ▸ (e (i, a)).2, fun hu ↦ ?_⟩
    obtain ⟨⟨i, a⟩, h⟩ := e.surjective ⟨u, hu⟩
    exact ⟨i, a, congrArg Subtype.val h⟩
  · intro i
    have hinj : Function.Injective (fun a : q.out ↦ (e (i, a)).1) := fun a₁ a₂ h ↦
      (Prod.mk.inj (e.injective (Subtype.ext h))).2
    rw [Cardinal.lift_inj.mp (Cardinal.mk_range_eq_of_injective hinj), Cardinal.mk_out]

/-- Proposition `\label{prop:DBL1,Surj}` (`main.tex:1175-1188`): if $S$ is a submonoid of
$\mathcal{T}_X$ such that $\mathcal{DBL}_X^1 \le S \le \mathcal{S}\mathit{urj}_X$, then $\omega_S^l$
is finitely generated and $D_l(S) \in \{3, 4\}$. -/
theorem prop_dblWithOne_le_surjSubmonoid_leftDiameter {X : Type u} [Infinite X]
    {S : Submonoid (Transf X)} (hDBL : dualBaerLeviWithOne X ≤ S) (hSurj : S ≤ surjSubmonoid X) :
    IsLeftUniversalFG S ∧ (leftDiameter S = 3 ∨ leftDiameter S = 4) := by
  let I : Subsemigroup S :=
    { carrier := { s : S | s.1 ∈ dualBaerLevi X }
      mul_mem' := fun {a b} ha _ ↦ mul_mem_dualBaerLevi_of_surj ha.1 (hSurj b.2) (Or.inl ha) }
  have hI_ideal : IsLeftIdealSet (I : Set S) := isLeftIdealSet_iff.mpr fun s _ ha ↦
    mul_mem_dualBaerLevi_of_surj (hSurj s.2) ha.1 (Or.inr ha)
  let eI : I ≃* dualBaerLevi X :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, hDBL (Or.inr y.2)⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  obtain ⟨_, hDBL_FG, hDBL_diam⟩ := leftDiameter_dualBaerLevi X
  have hI_FG : IsLeftUniversalFG I := (isLeftUniversalFG_congr eI).mpr hDBL_FG
  have hI_diam : leftDiameter I = 2 := (leftDiameter_congr eI).trans hDBL_diam
  have hI_ne : (I : Set S).Nonempty :=
    ⟨⟨tildeAlpha X, hDBL (Or.inr (tildeAlpha_mem_dualBaerLevi X))⟩,
      tildeAlpha_mem_dualBaerLevi X⟩
  obtain ⟨hS_FG, hle_add⟩ :=
    isLeftUniversalFG_and_diameter_le_of_leftIdeal I hI_ne hI_ideal hI_FG
  have hle4 : leftDiameter S ≤ 4 := by
    calc leftDiameter S ≤ leftDiameter I + 2 := hle_add
      _ = 2 + 2 := by rw [hI_diam]
      _ = 4 := rfl
  have hge3 : (3 : ℕ∞) ≤ leftDiameter S := by
    by_contra hlt
    push Not at hlt
    have hle2 : leftDiameter S ≤ 2 := by
      obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (hlt.trans (ENat.natCast_lt_top 3)).ne
      rw [← hd] at hlt ⊢
      have hd3 : d < 3 := by exact_mod_cast hlt
      exact_mod_cast (by omega : d ≤ 2)
    obtain ⟨U₀, hU₀fin, _, hU₀diam⟩ := leftDiameter_le_nat_iff.mp hle2
    let U : Set S := supportSet U₀ ∪ {1}
    have hUfin : U.Finite := (supportSet_finite hU₀fin).union (Set.finite_singleton 1)
    have h1U : (1 : S) ∈ U := Or.inr rfl
    have hU₀_sub : U₀ ⊆ U ×ˢ U := fun ⟨x, y⟩ hxy ↦
      ⟨Or.inl (mem_supportSet_iff.mpr ⟨y, Or.inr hxy⟩),
       Or.inl (mem_supportSet_iff.mpr ⟨x, Or.inl hxy⟩)⟩
    let U_sym : Type u := { u : U // u.1.1 ∈ symSubmonoid X }
    have : Finite U := hUfin.to_subtype
    have : Finite U_sym := Subtype.finite
    let Vset : Set (Transf X) :=
      Set.range fun p : U_sym × U ↦ symInv p.1.1.1.1 p.1.2 * p.2.1.1
    have hVfin : Vset.Finite := Set.finite_range _
    have : Finite Vset := hVfin.to_subtype
    classical
    obtain ⟨m, ⟨eV⟩⟩ := Finite.exists_equiv_fin Vset
    obtain ⟨yIdx, hA_col⟩ := exists_colarge_fiber_choice (fun i : Fin m ↦ (eV.symm i).1)
    let yOf : Vset → X := fun v ↦ yIdx (eV v)
    let A : Set X := ⋃ i : Fin m, (eV.symm i).1.fiber (yIdx i)
    have hmem_A : ∀ (v : Vset) (u : X), v.1.toFn u = yOf v → u ∈ A := fun v u hu ↦
      Set.mem_iUnion.mpr ⟨eV v, by simpa [yOf] using hu⟩
    let zOf : U × U × Vset → X := fun p ↦ Classical.choose (hSurj p.2.1.1.2 (yOf p.2.2))
    have hz_spec : ∀ p : U × U × Vset, p.2.1.1.1.toFn (zOf p) = yOf p.2.2 := fun p ↦
      Classical.choose_spec (hSurj p.2.1.1.2 (yOf p.2.2))
    let xOf : U × U × Vset → X := fun p ↦ p.1.1.1.toFn (zOf p)
    let Kx : Set X := Set.range xOf
    have hKx_fin : Kx.Finite := Set.finite_range xOf
    have : Finite Kx := hKx_fin.to_subtype
    have hKx_lt : #Kx < #X := (Cardinal.lt_aleph0_of_finite Kx).trans_le (Cardinal.aleph0_le_mk X)
    have hcKx_ne : (Set.univ \ Kx).Nonempty := by
      rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff]
      have hc : #(↑(Set.univ \ Kx)) = #X := by
        simpa only [Cardinal.mk_univ] using card_diff_eq_of_lt (B := (Set.univ : Set X)) (A := Kx)
          (by rw [Cardinal.mk_univ]; exact Cardinal.aleph0_le_mk X)
          (by rw [Cardinal.mk_univ]; exact hKx_lt)
      rw [hc]
      exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk X)).ne'
    obtain ⟨xDef, _, hxDef_not⟩ := hcKx_ne
    obtain ⟨B, hBdisj, hBunion, hBcard⟩ :=
      exists_iUnion_disjoint_eq_card (S := Set.univ \ A) (I := X) (q := #X)
        (Cardinal.aleph0_le_mk X) rfl hA_col
    have hexB : ∀ u ∈ Set.univ \ A, ∃ y : X, u ∈ B y := fun u hu ↦
      Set.mem_iUnion.mp (hBunion ▸ hu)
    let θfn : X → X := fun u ↦
      if hu : u ∈ Set.univ \ A then Classical.choose (hexB u hu) else xDef
    let θ : Transf X := Transf.ofFn θfn
    have hθ_fib_sub : ∀ y : X, B y ⊆ θ.fiber y := fun y u huB ↦ by
      have hu : u ∈ Set.univ \ A := hBunion ▸ Set.mem_iUnion.mpr ⟨y, huB⟩
      change θfn u = y
      dsimp only [θfn]
      simp only [hu, ↓reduceDIte]
      by_contra hne
      exact Set.disjoint_left.mp (hBdisj _ y hne) (Classical.choose_spec (hexB u hu)) huB
    have hθ_card : ∀ y : X, #(↑(θ.fiber y)) = #X := fun y ↦
      le_antisymm
        ((Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ)
        ((hBcard y) ▸ Cardinal.mk_subtype_mono (hθ_fib_sub y))
    have hθ_surj : Function.Surjective θ.toFn := fun y ↦ by
      have hne : (B y).Nonempty := by
        rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hBcard y]
        exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk X)).ne'
      obtain ⟨u, hu⟩ := hne
      exact ⟨u, hθ_fib_sub y hu⟩
    have hθS : θ ∈ S := hDBL (Or.inr ⟨hθ_surj, hθ_card⟩)
    obtain ⟨k, hk2, hseq₀⟩ := hU₀diam ⟨θ, hθS⟩ 1
    obtain ⟨γ, δ, α, β, lam, μ, h1, h2, h3⟩ := lSeq_two_monoid h1U hk2 (hseq₀.mono hU₀_sub)
    have hδμ_sym : δ.1 * μ.1.1 ∈ symSubmonoid X := by
      have hval : δ.1 * μ.1.1 = 1 := congrArg Subtype.val h3
      rw [hval]
      exact (symSubmonoid X).one_mem
    obtain ⟨hδ_sym, hμ_sym⟩ :=
      (mul_mem_symSubmonoid_iff_of_surj (hSurj δ.2) (hSurj μ.1.2)).mp hδμ_sym
    have hδ_eq : δ.1 = symInv μ.1.1 hμ_sym := by
      have hval : δ.1 * μ.1.1 = 1 := congrArg Subtype.val h3
      calc δ.1 = (δ.1 * μ.1.1) * symInv μ.1.1 hμ_sym := by
            rw [mul_assoc, mul_symInv, mul_one]
        _ = symInv μ.1.1 hμ_sym := by rw [hval, one_mul]
    let φV : Vset := ⟨symInv μ.1.1 hμ_sym * lam.1.1, ⟨(⟨μ, hμ_sym⟩, lam), rfl⟩⟩
    have hγβ_eq : γ.1 * β.1.1 = φV.1 := by
      have hval : γ.1 * β.1.1 = δ.1 * lam.1.1 := congrArg Subtype.val h2
      rwa [hδ_eq] at hval
    let z := zOf (α, β, φV)
    obtain ⟨u, huγ⟩ := hSurj γ.2 z
    have hu_θ : θ.toFn u = xOf (α, β, φV) := by
      have hval : (γ.1 * α.1.1).toFn u = θ.toFn u :=
        congrFun (congrArg (Transf.toFn ∘ Subtype.val) h1) u
      rw [← hval, Transf.toFn_mul_apply, huγ]
    have hu_φ : φV.1.toFn u = yOf φV := by
      rw [← hγβ_eq, Transf.toFn_mul_apply, huγ]
      exact hz_spec (α, β, φV)
    have huA : u ∈ A := hmem_A φV u hu_φ
    have hθ_def : θ.toFn u = xDef := by
      change θfn u = xDef
      have hnot : u ∉ Set.univ \ A := fun h ↦ h.2 huA
      dsimp only [θfn]
      simp only [hnot, ↓reduceDIte]
    exact hxDef_not (hθ_def ▸ hu_θ ▸ ⟨(α, β, φV), rfl⟩)
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (hle4.trans_lt (ENat.natCast_lt_top 4)).ne
  rw [← hd] at hge3 hle4 ⊢
  have hd3 : 3 ≤ d := by exact_mod_cast hge3
  have hd4 : d ≤ 4 := by exact_mod_cast hle4
  have hcases : d = 3 ∨ d = 4 := by omega
  refine ⟨hS_FG, ?_⟩
  rcases hcases with rfl | rfl <;> simp

/-! ### Prose Remark (`main.tex:1190`): Counterexample and Sharp Repair -/

/-- Disproof of the unguarded prose remark at `main.tex:1190`: on every infinite set `X`, there
exists a subsemigroup $S \le \mathcal{S}\mathit{urj}_X$ such that $S \setminus \mathcal{DBL}_X$ is
finite and non-empty (in fact a singleton $\{\alpha\}$ with $\alpha^2 \in \mathcal{DBL}_X$), yet
$S \setminus \mathcal{DBL}_X$ is neither contained in $\mathcal{S}_X$ nor closed under
multiplication. -/
theorem exists_subsemigroup_le_surjSubmonoid_finite_diff_dualBaerLevi_not_sym
    (X : Type u) [Infinite X] :
    ∃ S : Subsemigroup (Transf X),
      S ≤ (surjSubmonoid X).toSubsemigroup ∧
      ((S : Set (Transf X)) \ (dualBaerLevi X : Set (Transf X))).Finite ∧
      ((S : Set (Transf X)) \ (dualBaerLevi X : Set (Transf X))).Nonempty ∧
      ¬ ((S : Set (Transf X)) \ (dualBaerLevi X : Set (Transf X)) ⊆
        (symSubmonoid X : Set (Transf X))) := by
  obtain ⟨x₀, x₁, hne₀₁⟩ := exists_pair_ne X
  have hc₀ : #(↑(Set.univ \ ({x₀} : Set X))) = #X := by
    simpa only [Cardinal.mk_univ] using card_diff_eq_of_lt (B := (Set.univ : Set X)) (A := {x₀})
      (by rw [Cardinal.mk_univ]; exact Cardinal.aleph0_le_mk X)
      (by rw [Cardinal.mk_univ, Cardinal.mk_singleton]
          exact Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_mk X))
  have hc₁ : #(↑(Set.univ \ ({x₁} : Set X))) = #X := by
    simpa only [Cardinal.mk_univ] using card_diff_eq_of_lt (B := (Set.univ : Set X)) (A := {x₁})
      (by rw [Cardinal.mk_univ]; exact Cardinal.aleph0_le_mk X)
      (by rw [Cardinal.mk_univ, Cardinal.mk_singleton]
          exact Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_mk X))
  obtain ⟨A, hAdisj, hAunion, hAcard⟩ :=
    exists_iUnion_disjoint_eq_card (S := Set.univ \ ({x₁} : Set X))
      (I := ↑(Set.univ \ ({x₀} : Set X))) (q := #X)
      (Cardinal.aleph0_le_mk X) hc₀ hc₁
  classical
  have hexA : ∀ u ∈ Set.univ \ ({x₁} : Set X), ∃ y : ↑(Set.univ \ ({x₀} : Set X)), u ∈ A y :=
    fun u hu ↦ Set.mem_iUnion.mp (hAunion ▸ hu)
  let αfn : X → X := fun u ↦
    if hu : u = x₁ then x₀
    else (Classical.choose (hexA u ⟨Set.mem_univ u, hu⟩)).1
  let α : Transf X := Transf.ofFn αfn
  have hα_fib_ne : ∀ y : ↑(Set.univ \ ({x₀} : Set X)), α.fiber y.1 = A y := fun y ↦ by
    ext u
    simp only [Transf.mem_fiber_iff, α, Transf.toFn_ofFn, αfn]
    by_cases hu : u = x₁
    · simp only [hu, ↓reduceDIte]
      exact ⟨fun h ↦ absurd h.symm y.2.2, fun huA ↦ by
        have hmem : x₁ ∈ Set.univ \ ({x₁} : Set X) := hAunion ▸ Set.mem_iUnion.mpr ⟨y, huA⟩
        exact absurd rfl hmem.2⟩
    · simp only [hu, ↓reduceDIte]
      refine ⟨fun h ↦ ?_, fun huA ↦ ?_⟩
      · have hy_eq : Classical.choose (hexA u ⟨Set.mem_univ u, hu⟩) = y := Subtype.ext h
        exact hy_eq ▸ Classical.choose_spec (hexA u ⟨Set.mem_univ u, hu⟩)
      · by_contra hne_val
        have hne_sub : Classical.choose (hexA u ⟨Set.mem_univ u, hu⟩) ≠ y :=
          fun he ↦ hne_val (congrArg Subtype.val he)
        exact Set.disjoint_left.mp (hAdisj _ y hne_sub)
          (Classical.choose_spec (hexA u ⟨Set.mem_univ u, hu⟩)) huA
  have hα_fib_x₀ : α.fiber x₀ = {x₁} := by
    ext u
    simp only [Transf.mem_fiber_iff, α, Transf.toFn_ofFn, αfn, Set.mem_singleton_iff]
    by_cases hu : u = x₁
    · simp [hu]
    · simp only [hu, ↓reduceDIte]
      exact ⟨(Classical.choose (hexA u ⟨Set.mem_univ u, hu⟩)).2.2, False.elim⟩
  have hα_surj : α ∈ surjSubmonoid X := fun z ↦ by
    by_cases hz : z = x₀
    · rw [hz]
      exact ⟨x₁, by simp [α, αfn]⟩
    · let y : ↑(Set.univ \ ({x₀} : Set X)) := ⟨z, Set.mem_univ z, hz⟩
      have hneA : (A y).Nonempty := by
        rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hAcard y]
        exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk X)).ne'
      obtain ⟨u, hu⟩ := hneA
      exact ⟨u, show u ∈ α.fiber y.1 from (hα_fib_ne y).symm ▸ hu⟩
  have hα_not_DBL : α ∉ dualBaerLevi X := fun hDBL ↦ by
    have hc := hDBL.2 x₀
    rw [hα_fib_x₀, Cardinal.mk_singleton] at hc
    exact (Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_mk X)).ne hc
  have hα_not_sym : α ∉ symSubmonoid X := fun hsym ↦ by
    let y₁ : ↑(Set.univ \ ({x₀} : Set X)) := ⟨x₁, Set.mem_univ x₁, hne₀₁.symm⟩
    have hsub : (α.fiber x₁).Subsingleton :=
      fun _ hu₁ _ hu₂ ↦ hsym.injective (hu₁.trans hu₂.symm)
    have : Subsingleton ↑(α.fiber x₁) := hsub.coe_sort
    have hle1 : #(↑(α.fiber x₁)) ≤ 1 := Cardinal.le_one_iff_subsingleton.mpr inferInstance
    rw [hα_fib_ne y₁, hAcard y₁] at hle1
    exact ((Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_mk X)).not_ge hle1).elim
  have hα2_DBL : α * α ∈ dualBaerLevi X := by
    refine ⟨(surjSubmonoid X).mul_mem hα_surj hα_surj, fun z ↦ ?_⟩
    apply le_antisymm
    · exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
    · by_cases hz : z = x₀
      · rw [hz]
        let y₁ : ↑(Set.univ \ ({x₀} : Set X)) := ⟨x₁, Set.mem_univ x₁, hne₀₁.symm⟩
        have hsub : A y₁ ⊆ (α * α).fiber x₀ := fun u hu ↦ by
          have hu1 : α.toFn u = x₁ := show u ∈ α.fiber y₁.1 from (hα_fib_ne y₁).symm ▸ hu
          change α.toFn (α.toFn u) = x₀
          rw [hu1, ← Transf.mem_fiber_iff, hα_fib_x₀]
          rfl
        exact (hAcard y₁) ▸ Cardinal.mk_subtype_mono hsub
      · let yz : ↑(Set.univ \ ({x₀} : Set X)) := ⟨z, Set.mem_univ z, hz⟩
        have hcAy : #(↑(A yz \ ({x₀} : Set X))) = #X :=
          (card_diff_eq_of_lt (hAcard yz ▸ Cardinal.aleph0_le_mk X)
            (by rw [hAcard yz, Cardinal.mk_singleton]
                exact Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_mk X))).trans (hAcard yz)
        have hneW : (A yz \ ({x₀} : Set X)).Nonempty := by
          rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hcAy]
          exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk X)).ne'
        obtain ⟨w, hwA, hw_ne₀⟩ := hneW
        let yw : ↑(Set.univ \ ({x₀} : Set X)) := ⟨w, Set.mem_univ w, hw_ne₀⟩
        have hwz : α.toFn w = z := show w ∈ α.fiber yz.1 from (hα_fib_ne yz).symm ▸ hwA
        have hsub : A yw ⊆ (α * α).fiber z := fun u hu ↦ by
          have huw : α.toFn u = w := show u ∈ α.fiber yw.1 from (hα_fib_ne yw).symm ▸ hu
          change α.toFn (α.toFn u) = z
          rw [huw, hwz]
        exact (hAcard yw) ▸ Cardinal.mk_subtype_mono hsub
  let S : Subsemigroup (Transf X) :=
    { carrier := {α} ∪ (dualBaerLevi X : Set (Transf X))
      mul_mem' := by
        rintro u v (rfl | hu) (rfl | hv)
        · exact Or.inr hα2_DBL
        · exact Or.inr (mul_mem_dualBaerLevi_of_surj hα_surj hv.1 (Or.inr hv))
        · exact Or.inr (mul_mem_dualBaerLevi_of_surj hu.1 hα_surj (Or.inl hu))
        · exact Or.inr ((dualBaerLevi X).mul_mem hu hv) }
  have hS_diff : (S : Set (Transf X)) \ (dualBaerLevi X : Set (Transf X)) = {α} := by
    ext β
    simp only [S, Subsemigroup.coe_set_mk, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
    exact ⟨fun ⟨h, hnot⟩ ↦ h.resolve_right hnot, fun h ↦ ⟨Or.inl h, h ▸ hα_not_DBL⟩⟩
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · rintro β (rfl | hβ)
    · exact hα_surj
    · exact hβ.1
  · rw [hS_diff]
    exact Set.finite_singleton α
  · rw [hS_diff]
    exact Set.singleton_nonempty α
  · rw [hS_diff]
    intro hsub
    exact hα_not_sym (hsub rfl)

/-- Concrete non-vacuity witness on `X = ℕ` for the `main.tex:1190` counterexample. -/
theorem counterexample_surj_diff_dualBaerLevi_nat :
    ∃ S : Subsemigroup (Transf ℕ),
      S ≤ (surjSubmonoid ℕ).toSubsemigroup ∧
      ((S : Set (Transf ℕ)) \ (dualBaerLevi ℕ : Set (Transf ℕ))).Finite ∧
      ((S : Set (Transf ℕ)) \ (dualBaerLevi ℕ : Set (Transf ℕ))).Nonempty ∧
      ¬ ((S : Set (Transf ℕ)) \ (dualBaerLevi ℕ : Set (Transf ℕ)) ⊆
        (symSubmonoid ℕ : Set (Transf ℕ))) :=
  exists_subsemigroup_le_surjSubmonoid_finite_diff_dualBaerLevi_not_sym ℕ

/-- Sharp repaired form of the `main.tex:1190` remark: if $S \le \mathcal{S}\mathit{urj}_X$ has
$D = S \setminus \mathcal{DBL}_X$ finite, non-empty, and closed under multiplication, then every
$\alpha \in D$ belongs to $\mathcal{S}_X$, $1 \in D$, and $\alpha^{-1} \in D$ (so $D$ is a finite
subgroup of $\mathcal{S}_X$). -/
theorem mem_symSubmonoid_and_inv_mem_of_finite_mulClosed_diffDualBaerLevi
    {X : Type u} [Infinite X] {S : Subsemigroup (Transf X)}
    (hSurj : S ≤ (surjSubmonoid X).toSubsemigroup)
    (hfin : ((S : Set (Transf X)) \ (dualBaerLevi X : Set (Transf X))).Finite)
    (hmul : ∀ α ∈ (S : Set (Transf X)) \ (dualBaerLevi X : Set (Transf X)),
      ∀ β ∈ (S : Set (Transf X)) \ (dualBaerLevi X : Set (Transf X)),
        α * β ∈ (S : Set (Transf X)) \ (dualBaerLevi X : Set (Transf X)))
    {α : Transf X} (hα : α ∈ (S : Set (Transf X)) \ (dualBaerLevi X : Set (Transf X))) :
    ∃ hsym : α ∈ symSubmonoid X,
      (1 : Transf X) ∈ (S : Set (Transf X)) \ (dualBaerLevi X : Set (Transf X)) ∧
        symInv α hsym ∈ (S : Set (Transf X)) \ (dualBaerLevi X : Set (Transf X)) := by
  let D : Subsemigroup (Transf X) :=
    { carrier := (S : Set (Transf X)) \ (dualBaerLevi X : Set (Transf X))
      mul_mem' := fun ha hb ↦ hmul _ ha _ hb }
  have : Finite D := hfin.to_subtype
  let a : D := ⟨α, hα⟩
  have hpow_mem : ∀ r : ℕ, α ^ (r + 1) ∈ (S : Set (Transf X)) \ (dualBaerLevi X : Set (Transf X)) :=
    fun r ↦ by
      induction r with
      | zero => simpa using hα
      | succ r ih => simpa [pow_succ] using hmul _ ih _ hα
  have hnot_inj : ¬ Function.Injective (fun r : ℕ ↦ (⟨α ^ (r + 1), hpow_mem r⟩ : D)) :=
    fun hinj ↦ by
      have : Finite ℕ := Finite.of_injective _ hinj
      exact not_finite ℕ
  rw [Function.not_injective_iff] at hnot_inj
  obtain ⟨m, n, hmn_eq, hmn_ne⟩ := hnot_inj
  have hex_k : ∃ p k : ℕ, 1 ≤ k ∧ α ^ (p + 1) = α ^ (p + 1 + k) := by
    rcases lt_or_gt_of_ne hmn_ne with hlt | hgt
    · exact ⟨m, n - m, by omega, by
        have hval := congrArg Subtype.val hmn_eq
        simpa [show m + 1 + (n - m) = n + 1 by omega] using hval⟩
    · exact ⟨n, m - n, by omega, by
        have hval := (congrArg Subtype.val hmn_eq).symm
        simpa [show n + 1 + (m - n) = m + 1 by omega] using hval⟩
  obtain ⟨p, k, hk1, hp_eq⟩ := hex_k
  let aSurj : surjSubmonoid X := ⟨α, hSurj hα.1⟩
  have hpow_surj : aSurj ^ (p + 1) * 1 = aSurj ^ (p + 1) * aSurj ^ k := by
    apply Subtype.ext
    simpa [mul_one, ← pow_add] using hp_eq
  have h1_eq_pow : (1 : Transf X) = α ^ k :=
    congrArg Subtype.val (surjSubmonoid_mul_left_cancel hpow_surj)
  have h1_mem : (1 : Transf X) ∈ (S : Set (Transf X)) \ (dualBaerLevi X : Set (Transf X)) := by
    rw [h1_eq_pow, show k = (k - 1) + 1 by omega]
    exact hpow_mem (k - 1)
  have hmul_inv : α * α ^ (k - 1) = 1 := by
    rw [← pow_succ', show k - 1 + 1 = k by omega, ← h1_eq_pow]
  have hpow_in_surj : α ^ (k - 1) ∈ surjSubmonoid X := (surjSubmonoid X).pow_mem (hSurj hα.1) _
  have hsym : α ∈ symSubmonoid X :=
    ((mul_mem_symSubmonoid_iff_of_surj (hSurj hα.1) hpow_in_surj).mp
      (hmul_inv.symm ▸ (symSubmonoid X).one_mem)).1
  have hinv_eq : symInv α hsym = α ^ (k - 1) := by
    calc symInv α hsym = symInv α hsym * (α * α ^ (k - 1)) := by rw [hmul_inv, mul_one]
      _ = (symInv α hsym * α) * α ^ (k - 1) := by rw [mul_assoc]
      _ = α ^ (k - 1) := by rw [symInv_mul, one_mul]
  refine ⟨hsym, h1_mem, ?_⟩
  rw [hinv_eq]
  rcases Nat.eq_or_lt_of_le hk1 with rfl | hgt1
  · simpa using h1_mem
  · rw [show k - 1 = (k - 2) + 1 by omega]
    exact hpow_mem (k - 2)

/-! ### Theorem `\label{thm:DBL1}` (`main.tex:1193-1199`) -/

/-- Theorem `\label{thm:DBL1}` (`main.tex:1193-1199`): for any finite subgroup $G$ of
$\mathcal{S}_X$, the monoid $G \cup \mathcal{DBL}_X$ has finitely generated $\omega^l$ and left
diameter `3`. -/
theorem leftDiameter_groupUnionDualBaerLevi_of_finite (X : Type u) [Infinite X]
    (G : Subgroup (symSubmonoid X)) [Finite G] :
    IsLeftUniversalFG (groupUnionDualBaerLevi X G) ∧
      leftDiameter (groupUnionDualBaerLevi X G) = 3 := by
  let S := groupUnionDualBaerLevi X G
  have hDBL1_le : dualBaerLeviWithOne X ≤ S := by
    rintro α (rfl | hα)
    · exact Or.inl ⟨1, G.one_mem, rfl⟩
    · exact Or.inr hα
  have hSurj : S ≤ surjSubmonoid X := by
    rintro α (⟨g, _, rfl⟩ | hα)
    · exact g.2.surjective
    · exact hα.1
  obtain ⟨hFG, h34⟩ := prop_dblWithOne_le_surjSubmonoid_leftDiameter hDBL1_le hSurj
  let taS : S := ⟨tildeAlpha X, Or.inr (tildeAlpha_mem_dualBaerLevi X)⟩
  let tbS : S := ⟨tildeBeta X, Or.inr (tildeBeta_mem_dualBaerLevi X)⟩
  let gSet : Set S := Set.range fun g : G ↦ (⟨g.1.1, Or.inl ⟨g.1, g.2, rfl⟩⟩ : S)
  let W : Set S := gSet ∪ {taS, tbS}
  have hWfin : W.Finite := (Set.finite_range _).union ((Set.finite_singleton _).insert _)
  have htaW : taS ∈ W := Or.inr (Or.inl rfl)
  have htbW : tbS ∈ W := Or.inr (Or.inr rfl)
  have hBL_le : dualBaerLevi X ≤ S.toSubsemigroup := fun _ hα ↦ Or.inr hα
  have hbl_seq : ∀ {u v : S}, u.1 ∈ dualBaerLevi X → v.1 ∈ dualBaerLevi X →
      LSeq (W ×ˢ W) 2 u v := fun {u v} hu hv ↦
    ((exists_strictTildeLeftSeq_two_dualBaerLevi ⟨u.1, hu⟩ ⟨v.1, hv⟩).mono hBL_le).toLSeq.mono
      (by rintro _ rfl; exact ⟨htaW, htbW⟩)
  have hseq3 : ∀ θ φ : S, ∃ k ≤ 3, LSeq (W ×ˢ W) k θ φ := fun θ φ ↦ by
    rcases θ.2 with ⟨g₁, hg₁, hθg⟩ | hθBL <;> rcases φ.2 with ⟨g₂, hg₂, hφg⟩ | hφBL
    · have hθW : θ ∈ W := Or.inl ⟨⟨g₁, hg₁⟩, Subtype.ext hθg⟩
      have hφW : φ ∈ W := Or.inl ⟨⟨g₂, hg₂⟩, Subtype.ext hφg⟩
      exact ⟨1, by omega, LSeq.single
        (lSeqStep_iff.mpr ⟨θ, φ, 1, Or.inl ⟨hθW, hφW⟩, rfl, rfl⟩)⟩
    · have hθW : θ ∈ W := Or.inl ⟨⟨g₁, hg₁⟩, Subtype.ext hθg⟩
      have hs1 : LSeqStep (W ×ˢ W) θ taS :=
        lSeqStep_iff.mpr ⟨θ, taS, 1, Or.inl ⟨hθW, htaW⟩, rfl, rfl⟩
      exact ⟨3, le_rfl, LSeq.step hs1 (hbl_seq (tildeAlpha_mem_dualBaerLevi X) hφBL)⟩
    · have hφW : φ ∈ W := Or.inl ⟨⟨g₂, hg₂⟩, Subtype.ext hφg⟩
      have hs3 : LSeqStep (W ×ˢ W) taS φ :=
        lSeqStep_iff.mpr ⟨taS, φ, 1, Or.inl ⟨htaW, hφW⟩, rfl, rfl⟩
      exact ⟨3, le_rfl, (hbl_seq hθBL (tildeAlpha_mem_dualBaerLevi X)).trans (LSeq.single hs3)⟩
    · exact ⟨2, by omega, hbl_seq hθBL hφBL⟩
  have hWgen : IsLeftUniversalGen S (W ×ˢ W) :=
    isLeftUniversalGen_iff.mpr fun θ φ ↦ let ⟨k, _, hk⟩ := hseq3 θ φ; ⟨k, hk⟩
  have hle3 : leftDiameter S ≤ 3 :=
    leftDiameter_le_nat_iff.mpr ⟨W ×ˢ W, hWfin.prod hWfin, hWgen, hseq3⟩
  refine ⟨hFG, ?_⟩
  rcases h34 with h3 | h4
  · exact h3
  · rw [h4] at hle3
    exact absurd hle3 (by decide)

/-- In particular, $\mathcal{DBL}_X^1$ has finitely generated $\omega^l$ and left diameter `3`
(`\label{thm:DBL1}`, `main.tex:1194`). -/
theorem leftDiameter_dualBaerLeviWithOne (X : Type u) [Infinite X] :
    IsLeftUniversalFG (dualBaerLeviWithOne X) ∧ leftDiameter (dualBaerLeviWithOne X) = 3 := by
  have heq : groupUnionDualBaerLevi X (⊥ : Subgroup (symSubmonoid X)) = dualBaerLeviWithOne X := by
    ext α
    simp only [mem_groupUnionDualBaerLevi_iff, mem_dualBaerLeviWithOne_iff, Subgroup.mem_bot]
    refine or_congr ⟨?_, ?_⟩ Iff.rfl
    · rintro ⟨g, rfl, rfl⟩
      rfl
    · rintro rfl
      exact ⟨1, rfl, rfl⟩
  obtain ⟨hFG, hD⟩ :=
    leftDiameter_groupUnionDualBaerLevi_of_finite X (⊥ : Subgroup (symSubmonoid X))
  let e : groupUnionDualBaerLevi X (⊥ : Subgroup (symSubmonoid X)) ≃* dualBaerLeviWithOne X :=
    MulEquiv.submonoidCongr heq
  exact ⟨(isLeftUniversalFG_congr e).mp hFG, (leftDiameter_congr e).symm.trans hD⟩

/-! ### Proposition `\label{prop:S,Surj}` and Theorem `\label{thm:S,Surj}` (`main.tex:1209-1299`) -/

private abbrev relPt {X : Type u} (β α : Transf X) (z : X) : Set X :=
  α.toFn '' β.fiber z

private lemma relPt_eq_fiber_of_sym {X : Type u} {β α : Transf X} (hα : α ∈ symSubmonoid X)
    (z : X) : relPt β α z = (symInv α hα * β).fiber z := by
  ext y
  simp only [relPt, Set.mem_image, Transf.mem_fiber_iff, Transf.toFn_mul_apply]
  constructor
  · rintro ⟨w, hwz, rfl⟩
    have hsw : (symInv α hα).toFn (α.toFn w) = w := (toFn_symInv_apply_eq_iff α hα w _).mpr rfl
    rw [hsw, hwz]
  · intro hy
    exact ⟨(symInv α hα).toFn y, hy, (toFn_symInv_apply_eq_iff α hα _ y).mp rfl⟩

private structure GoodSix {X : Type u} {S : Submonoid (Transf X)} (U : Set S) where
  a1 : U
  b1 : U
  a2 : U
  b2 : U
  a3 : U
  b3 : U
  ha1 : a1.1.1 ∈ symSubmonoid X
  hb3 : b3.1.1 ∈ symSubmonoid X

private instance instFiniteGoodSix {X : Type u} {S : Submonoid (Transf X)} {U : Set S}
    [Finite U] : Finite (GoodSix U) := by
  let e : GoodSix U ≃
      { t : U × U × U × U × U × U //
        t.1.1.1 ∈ symSubmonoid X ∧ t.2.2.2.2.2.1.1 ∈ symSubmonoid X } :=
    { toFun := fun g ↦ ⟨(g.a1, g.b1, g.a2, g.b2, g.a3, g.b3), g.ha1, g.hb3⟩
      invFun := fun t ↦ ⟨t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2.1, t.1.2.2.2.2.1,
        t.1.2.2.2.2.2, t.2.1, t.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Finite.of_equiv _ e.symm

private lemma claim1_prop_S_Surj {X : Type u} [Infinite X] {n : ℕ}
    (a1 b1 a3 b3 : Fin n → Transf X)
    (ha1 : ∀ i, a1 i ∈ symSubmonoid X) (hb1 : ∀ i, b1 i ∈ surjSubmonoid X)
    (ha3 : ∀ i, a3 i ∈ surjSubmonoid X) (hb3 : ∀ i, b3 i ∈ symSubmonoid X)
    {W L : Set X} (hW : W.Finite) (hL : L.Finite) :
    ∃ uOf vOf xOf yOf : Fin n → X,
      (∀ i, uOf i ∉ W) ∧ (∀ i, vOf i ∉ L) ∧
      (∀ i, xOf i ∈ relPt (a3 i) (b3 i) (uOf i)) ∧
      (∀ i, yOf i ∈ relPt (b1 i) (a1 i) (vOf i)) ∧
      Function.Injective xOf ∧ Function.Injective yOf := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    obtain ⟨uInit, vInit, xInit, yInit, huW, hvL, hxR, hyR, hxInj, hyInj⟩ :=
      ih (fun i ↦ a1 i.castSucc) (fun i ↦ b1 i.castSucc)
         (fun i ↦ a3 i.castSucc) (fun i ↦ b3 i.castSucc)
         (fun i ↦ ha1 i.castSucc) (fun i ↦ hb1 i.castSucc)
         (fun i ↦ ha3 i.castSucc) (fun i ↦ hb3 i.castSucc)
    let fk3 : Transf X := symInv (b3 (Fin.last k)) (hb3 (Fin.last k)) * a3 (Fin.last k)
    let fk1 : Transf X := symInv (a1 (Fin.last k)) (ha1 (Fin.last k)) * b1 (Fin.last k)
    let ForbidU : Set X := W ∪ Set.range (fun i : Fin k ↦ fk3.toFn (xInit i))
    let ForbidV : Set X := L ∪ Set.range (fun i : Fin k ↦ fk1.toFn (yInit i))
    have hFU_fin : ForbidU.Finite := hW.union (Set.finite_range _)
    have hFV_fin : ForbidV.Finite := hL.union (Set.finite_range _)
    have : Finite ForbidU := hFU_fin.to_subtype
    have : Finite ForbidV := hFV_fin.to_subtype
    have hcFU : (Set.univ \ ForbidU).Nonempty := by
      rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff]
      have hc : #(↑(Set.univ \ ForbidU)) = #X := by
        simpa only [Cardinal.mk_univ] using card_diff_eq_of_lt (B := (Set.univ : Set X))
          (A := ForbidU) (by rw [Cardinal.mk_univ]; exact Cardinal.aleph0_le_mk X)
          (by rw [Cardinal.mk_univ]
              exact (Cardinal.lt_aleph0_of_finite ForbidU).trans_le (Cardinal.aleph0_le_mk X))
      rw [hc]
      exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk X)).ne'
    have hcFV : (Set.univ \ ForbidV).Nonempty := by
      rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff]
      have hc : #(↑(Set.univ \ ForbidV)) = #X := by
        simpa only [Cardinal.mk_univ] using card_diff_eq_of_lt (B := (Set.univ : Set X))
          (A := ForbidV) (by rw [Cardinal.mk_univ]; exact Cardinal.aleph0_le_mk X)
          (by rw [Cardinal.mk_univ]
              exact (Cardinal.lt_aleph0_of_finite ForbidV).trans_le (Cardinal.aleph0_le_mk X))
      rw [hc]
      exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk X)).ne'
    obtain ⟨uLast, _, huLast_not⟩ := hcFU
    obtain ⟨vLast, _, hvLast_not⟩ := hcFV
    obtain ⟨zU, hzU⟩ := ha3 (Fin.last k) uLast
    obtain ⟨zV, hzV⟩ := hb1 (Fin.last k) vLast
    let xLast : X := (b3 (Fin.last k)).toFn zU
    let yLast : X := (a1 (Fin.last k)).toFn zV
    have hxLast_mem : xLast ∈ relPt (a3 (Fin.last k)) (b3 (Fin.last k)) uLast := ⟨zU, hzU, rfl⟩
    have hyLast_mem : yLast ∈ relPt (b1 (Fin.last k)) (a1 (Fin.last k)) vLast := ⟨zV, hzV, rfl⟩
    have hxLast_ne : ∀ i : Fin k, xInit i ≠ xLast := fun i heq ↦ by
      have hfk : fk3.toFn xLast = uLast := by
        have hm := hxLast_mem
        rw [relPt_eq_fiber_of_sym (hb3 (Fin.last k))] at hm
        exact hm
      exact huLast_not (Or.inr ⟨i, (congrArg fk3.toFn heq).trans hfk⟩)
    have hyLast_ne : ∀ i : Fin k, yInit i ≠ yLast := fun i heq ↦ by
      have hfk : fk1.toFn yLast = vLast := by
        have hm := hyLast_mem
        rw [relPt_eq_fiber_of_sym (ha1 (Fin.last k))] at hm
        exact hm
      exact hvLast_not (Or.inr ⟨i, (congrArg fk1.toFn heq).trans hfk⟩)
    refine ⟨Fin.snoc (α := fun _ ↦ X) uInit uLast, Fin.snoc (α := fun _ ↦ X) vInit vLast,
      Fin.snoc (α := fun _ ↦ X) xInit xLast, Fin.snoc (α := fun _ ↦ X) yInit yLast,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [Fin.snoc] using fun h ↦ huLast_not (Or.inl h)
      · simpa [Fin.snoc] using huW j
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [Fin.snoc] using fun h ↦ hvLast_not (Or.inl h)
      · simpa [Fin.snoc] using hvL j
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [Fin.snoc] using hxLast_mem
      · simpa [Fin.snoc] using hxR j
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [Fin.snoc] using hyLast_mem
      · simpa [Fin.snoc] using hyR j
    · intro i₁ i₂
      refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁ <;> refine Fin.lastCases ?_ (fun j₂ ↦ ?_) i₂
      · intro _; rfl
      · intro heq
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
        exact absurd heq.symm (hxLast_ne j₂)
      · intro heq
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
        exact absurd heq (hxLast_ne j₁)
      · intro heq
        simp only [Fin.snoc_castSucc] at heq
        exact congrArg Fin.castSucc (hxInj heq)
    · intro i₁ i₂
      refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁ <;> refine Fin.lastCases ?_ (fun j₂ ↦ ?_) i₂
      · intro _; rfl
      · intro heq
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
        exact absurd heq.symm (hyLast_ne j₂)
      · intro heq
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
        exact absurd heq (hyLast_ne j₁)
      · intro heq
        simp only [Fin.snoc_castSucc] at heq
        exact congrArg Fin.castSucc (hyInj heq)

private lemma claim2_prop_S_Surj {X : Type u} [Infinite X] {r : ℕ}
    (a1 b1 a2 b2 a3 b3 : Fin r → Transf X)
    (ha1 : ∀ j, a1 j ∈ symSubmonoid X) (ha2 : ∀ j, a2 j ∈ surjSubmonoid X)
    (hb3 : ∀ j, b3 j ∈ symSubmonoid X)
    (hnotFin : ∀ (j : Fin r) (w : X), ¬ (⋃ z ∈ Set.univ \ ({w} : Set X),
      relPt (b2 j) (a2 j) z).Finite)
    {K : Set X} (hK : K.Finite) :
    ∃ aOf bOf : Fin r → X,
      (∀ j, bOf j ∈ relPt (b2 j) (a2 j) (aOf j) \ K) ∧
      IsColarge (⋃ j : Fin r, relPt (a3 j) (b3 j) (aOf j)) ∧
      IsColarge (⋃ j : Fin r, relPt (b1 j) (a1 j) (bOf j)) := by
  induction r with
  | zero =>
    refine ⟨Fin.elim0, Fin.elim0, fun j ↦ j.elim0, ?_, ?_⟩ <;> simp [IsColarge]
  | succ m ih =>
    obtain ⟨aInit, bInit, hbMem, hACol, hBCol⟩ :=
      ih (fun j ↦ a1 j.castSucc) (fun j ↦ b1 j.castSucc)
         (fun j ↦ a2 j.castSucc) (fun j ↦ b2 j.castSucc)
         (fun j ↦ a3 j.castSucc) (fun j ↦ b3 j.castSucc)
         (fun j ↦ ha1 j.castSucc) (fun j ↦ ha2 j.castSucc)
         (fun j ↦ hb3 j.castSucc) (fun j ↦ hnotFin j.castSucc)
    let Aprev : Set X := ⋃ j : Fin m, relPt (a3 j.castSucc) (b3 j.castSucc) (aInit j)
    let Bprev : Set X := ⋃ j : Fin m, relPt (b1 j.castSucc) (a1 j.castSucc) (bInit j)
    let fA : Transf X := symInv (b3 (Fin.last m)) (hb3 (Fin.last m)) * a3 (Fin.last m)
    let fB : Transf X := symInv (a1 (Fin.last m)) (ha1 (Fin.last m)) * b1 (Fin.last m)
    have hbadA : { c : X | ¬ IsColarge (Aprev ∪ relPt (a3 (Fin.last m)) (b3 (Fin.last m)) c) }
        |>.Subsingleton := by
      simp_rw [relPt_eq_fiber_of_sym (hb3 (Fin.last m))]
      exact subsingleton_not_isColarge_union_fiber hACol fA
    have hbadB : { d : X | ¬ IsColarge (Bprev ∪ relPt (b1 (Fin.last m)) (a1 (Fin.last m)) d) }
        |>.Subsingleton := by
      simp_rw [relPt_eq_fiber_of_sym (ha1 (Fin.last m))]
      exact subsingleton_not_isColarge_union_fiber hBCol fB
    let BadB : Set X :=
      { d : X | ¬ IsColarge (Bprev ∪ relPt (b1 (Fin.last m)) (a1 (Fin.last m)) d) }
    let K' : Set X := K ∪ BadB
    have hK'_fin : K'.Finite := hK.union hbadB.finite
    let BadA : Set X :=
      { c : X | ¬ IsColarge (Aprev ∪ relPt (a3 (Fin.last m)) (b3 (Fin.last m)) c) }
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    classical
    let wAvoid : X := if h : BadA.Nonempty then Classical.choose h else x₀
    have hwAvoid : ∀ z : X, z ≠ wAvoid → z ∉ BadA := fun z hne hzBad ↦ by
      have hneA : BadA.Nonempty := ⟨z, hzBad⟩
      have heq_w : wAvoid = Classical.choose hneA := by
        dsimp only [wAvoid]
        simp only [hneA, ↓reduceDIte]
      exact hne (hbadA hzBad (Classical.choose_spec hneA) |>.trans heq_w.symm)
    have hex_a : ∃ aLast : X, aLast ≠ wAvoid ∧
        ¬ (relPt (b2 (Fin.last m)) (a2 (Fin.last m)) aLast ⊆ K') := by
      by_contra hall
      push Not at hall
      have hsub_u : (⋃ z ∈ Set.univ \ ({wAvoid} : Set X),
          relPt (b2 (Fin.last m)) (a2 (Fin.last m)) z) ⊆ K' := by
        intro y hy
        simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
          true_and] at hy
        obtain ⟨z, hz_ne, hyz⟩ := hy
        exact hall z hz_ne hyz
      exact hnotFin (Fin.last m) wAvoid (hK'_fin.subset hsub_u)
    obtain ⟨aLast, ha_ne, hnotSub⟩ := hex_a
    obtain ⟨bLast, hb_rel, hb_notK'⟩ := Set.not_subset.mp hnotSub
    have ha_col : IsColarge (Aprev ∪ relPt (a3 (Fin.last m)) (b3 (Fin.last m)) aLast) :=
      by_contra fun hnot ↦ hwAvoid aLast ha_ne hnot
    have hb_col : IsColarge (Bprev ∪ relPt (b1 (Fin.last m)) (a1 (Fin.last m)) bLast) :=
      by_contra fun hnot ↦ hb_notK' (Or.inr hnot)
    refine ⟨Fin.snoc (α := fun _ ↦ X) aInit aLast, Fin.snoc (α := fun _ ↦ X) bInit bLast,
      ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa [Fin.snoc] using ⟨hb_rel, fun hKmem ↦ hb_notK' (Or.inl hKmem)⟩
      · simpa [Fin.snoc] using hbMem i
    · have hunion : (⋃ j : Fin (m + 1),
          relPt (a3 j) (b3 j) (Fin.snoc (α := fun _ ↦ X) aInit aLast j)) =
          Aprev ∪ relPt (a3 (Fin.last m)) (b3 (Fin.last m)) aLast := by
        ext u
        simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ', Aprev]
        simp [Fin.snoc]
      rwa [hunion]
    · have hunion : (⋃ j : Fin (m + 1),
          relPt (b1 j) (a1 j) (Fin.snoc (α := fun _ ↦ X) bInit bLast j)) =
          Bprev ∪ relPt (b1 (Fin.last m)) (a1 (Fin.last m)) bLast := by
        ext u
        simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ', Bprev]
        simp [Fin.snoc]
      rwa [hunion]

/-- Proposition `\label{prop:S,Surj}` (`main.tex:1209-1293`): for any submonoid $S$ with
$\mathcal{S}_X \le S \le \mathcal{S}\mathit{urj}_X$, $4 \le D_l(S)$ (in particular, whenever
$\omega_S^l$ is finitely generated, $D_l(S) \ge 4$). -/
theorem four_le_leftDiameter_of_symSubmonoid_le_surj {X : Type u} [Infinite X]
    {S : Submonoid (Transf X)} (hSym : symSubmonoid X ≤ S) (hSurj : S ≤ surjSubmonoid X) :
    (4 : ℕ∞) ≤ leftDiameter S := by
  by_contra hlt
  push Not at hlt
  have hle3 : leftDiameter S ≤ 3 := by
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (hlt.trans (ENat.natCast_lt_top 4)).ne
    rw [← hd] at hlt ⊢
    have hd4 : d < 4 := by exact_mod_cast hlt
    exact_mod_cast (by omega : d ≤ 3)
  obtain ⟨U₀, hU₀fin, _, hU₀diam⟩ := leftDiameter_le_nat_iff.mp hle3
  let U : Set S := supportSet U₀ ∪ {1}
  have hUfin : U.Finite := (supportSet_finite hU₀fin).union (Set.finite_singleton 1)
  have h1U : (1 : S) ∈ U := Or.inr rfl
  have hU₀_sub : U₀ ⊆ U ×ˢ U := fun ⟨x, y⟩ hxy ↦
    ⟨Or.inl (mem_supportSet_iff.mpr ⟨y, Or.inr hxy⟩),
     Or.inl (mem_supportSet_iff.mpr ⟨x, Or.inl hxy⟩)⟩
  have : Finite U := hUfin.to_subtype
  classical
  let isType1 : GoodSix U → Prop := fun t ↦
    ∃ w : X, (⋃ z ∈ Set.univ \ ({w} : Set X), relPt t.b2.1.1 t.a2.1.1 z).Finite
  let T1 := { t : GoodSix U // isType1 t }
  let T2 := { t : GoodSix U // ¬ isType1 t }
  have : Finite T1 := Subtype.finite
  have : Finite T2 := Subtype.finite
  obtain ⟨n, ⟨e1⟩⟩ := Finite.exists_equiv_fin T1
  obtain ⟨r, ⟨e2⟩⟩ := Finite.exists_equiv_fin T2
  let p1 : Fin n → T1 := e1.symm
  let p2 : Fin r → T2 := e2.symm
  let wOf : Fin n → X := fun i ↦ Classical.choose (p1 i).2
  let W : Set X := Set.range wOf
  have hW_fin : W.Finite := Set.finite_range wOf
  let L : Set X := ⋃ i : Fin n,
    (⋃ z ∈ Set.univ \ ({wOf i} : Set X), relPt (p1 i).1.b2.1.1 (p1 i).1.a2.1.1 z)
  have hL_fin : L.Finite := Set.finite_iUnion fun i ↦ Classical.choose_spec (p1 i).2
  obtain ⟨uOf, vOf, xOf, yOf, huW, hvL, hxR, hyR, hxInj, hyInj⟩ :=
    claim1_prop_S_Surj
      (fun i ↦ (p1 i).1.a1.1.1) (fun i ↦ (p1 i).1.b1.1.1)
      (fun i ↦ (p1 i).1.a3.1.1) (fun i ↦ (p1 i).1.b3.1.1)
      (fun i ↦ (p1 i).1.ha1) (fun i ↦ hSurj (p1 i).1.b1.1.2)
      (fun i ↦ hSurj (p1 i).1.a3.1.2) (fun i ↦ (p1 i).1.hb3) hW_fin hL_fin
  let K : Set X := Set.range fun ij : Fin n × Fin r ↦
    (p2 ij.2).1.b1.1.1.toFn
      ((symInv (p2 ij.2).1.a1.1.1 (p2 ij.2).1.ha1).toFn (yOf ij.1))
  have hK_fin : K.Finite := Set.finite_range _
  obtain ⟨aOf, bOf, hbMem, hACol, hBCol⟩ :=
    claim2_prop_S_Surj
      (fun j ↦ (p2 j).1.a1.1.1) (fun j ↦ (p2 j).1.b1.1.1)
      (fun j ↦ (p2 j).1.a2.1.1) (fun j ↦ (p2 j).1.b2.1.1)
      (fun j ↦ (p2 j).1.a3.1.1) (fun j ↦ (p2 j).1.b3.1.1)
      (fun j ↦ (p2 j).1.ha1) (fun j ↦ hSurj (p2 j).1.a2.1.2)
      (fun j ↦ (p2 j).1.hb3)
      (fun j w hw ↦ (p2 j).2 ⟨w, hw⟩) hK_fin
  let A : Set X := ⋃ j : Fin r, relPt (p2 j).1.a3.1.1 (p2 j).1.b3.1.1 (aOf j)
  let B : Set X := ⋃ j : Fin r, relPt (p2 j).1.b1.1.1 (p2 j).1.a1.1.1 (bOf j)
  let Xfin : Set X := Set.range xOf
  let Yfin : Set X := Set.range yOf
  let A' : Set X := A \ Xfin
  let Bc : Set X := Set.univ \ (B ∪ Yfin)
  have hBc_col : #Bc = #X := isColarge_union_finite hBCol (Set.finite_range yOf)
  obtain ⟨B₁, B₂, hdisjB, hunionB, hB₁card, hB₂card⟩ :=
    exists_disjoint_union_eq_card (S := Bc) (q := #X)
      (hBc_col ▸ Cardinal.aleph0_le_mk X) (hBc_col ▸ le_rfl)
  have hA'_le : #A' ≤ #B₁ := by
    rw [hB₁card, hBc_col]
    exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
  obtain ⟨f₁⟩ := (Cardinal.le_def A' B₁).mp hA'_le
  let Im₁ : Set X := Set.range (Subtype.val ∘ f₁)
  let RestDom : Set X := Set.univ \ (A ∪ Xfin)
  let RestCod : Set X := Set.univ \ (Yfin ∪ Im₁)
  have hRestDom_card : #RestDom = #X := isColarge_union_finite hACol (Set.finite_range xOf)
  have hB₂_sub : B₂ ⊆ RestCod := fun y hyB₂ ↦ by
    have hyBc : y ∈ Bc := hunionB ▸ Or.inr hyB₂
    refine ⟨Set.mem_univ y, fun h ↦ h.elim (fun hyY ↦ hyBc.2 (Or.inr hyY)) ?_⟩
    rintro ⟨u, rfl⟩
    exact Set.disjoint_left.mp hdisjB (f₁ u).2 hyB₂
  have hRestCod_card : #RestCod = #X := le_antisymm
    ((Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ)
    (hB₂card ▸ Cardinal.mk_subtype_mono hB₂_sub)
  have eRest : RestDom ≃ RestCod :=
    Classical.choice (Cardinal.eq.mp (hRestDom_card.trans hRestCod_card.symm))
  let θfn : X → X := fun x ↦
    if hx : x ∈ Xfin then
      yOf (Classical.choose hx)
    else if hxA : x ∈ A then
      (f₁ ⟨x, hxA, hx⟩).1
    else
      (eRest ⟨x, Set.mem_univ x, fun h ↦ h.elim hxA hx⟩).1
  have hIm₁_not_Y : ∀ u : A', (f₁ u).1 ∉ Yfin := fun u hyY ↦ by
    have hmem : (f₁ u).1 ∈ Bc := hunionB ▸ Or.inl (f₁ u).2
    exact hmem.2 (Or.inr hyY)
  have hθ_bij : Function.Bijective θfn := by
    refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩
    · dsimp only [θfn] at h
      split_ifs at h with h1x h2x h2A h1A h2x h2A h2x h2A
      · have hi := hyInj h
        rw [← Classical.choose_spec h1x, ← Classical.choose_spec h2x, hi]
      · exact (hIm₁_not_Y ⟨x₂, h2A, h2x⟩ ⟨_, h⟩).elim
      · exact ((eRest ⟨x₂, Set.mem_univ x₂, fun hu ↦ hu.elim h2A h2x⟩).2.2
          (Or.inl ⟨_, h⟩)).elim
      · exact (hIm₁_not_Y ⟨x₁, h1A, h1x⟩ ⟨_, h.symm⟩).elim
      · exact congrArg Subtype.val (f₁.injective (Subtype.ext h))
      · exact ((eRest ⟨x₂, Set.mem_univ x₂, fun hu ↦ hu.elim h2A h2x⟩).2.2
          (Or.inr ⟨⟨x₁, h1A, h1x⟩, h⟩)).elim
      · exact ((eRest ⟨x₁, Set.mem_univ x₁, fun hu ↦ hu.elim h1A h1x⟩).2.2
          (Or.inl ⟨_, h.symm⟩)).elim
      · exact ((eRest ⟨x₁, Set.mem_univ x₁, fun hu ↦ hu.elim h1A h1x⟩).2.2
          (Or.inr ⟨⟨x₂, h2A, h2x⟩, h.symm⟩)).elim
      · exact congrArg Subtype.val (eRest.injective (Subtype.ext h))
    · by_cases hyY : y ∈ Yfin
      · obtain ⟨i, rfl⟩ := hyY
        refine ⟨xOf i, ?_⟩
        have hx : xOf i ∈ Xfin := ⟨i, rfl⟩
        dsimp only [θfn]
        simp only [hx, ↓reduceDIte]
        exact congrArg yOf (hxInj (Classical.choose_spec hx))
      · by_cases hyIm : y ∈ Im₁
        · obtain ⟨⟨x, hxA, hxX⟩, rfl⟩ := hyIm
          refine ⟨x, ?_⟩
          dsimp only [θfn]
          simp only [hxX, hxA, ↓reduceDIte, Function.comp_apply]
        · obtain ⟨⟨x, _, hxNot⟩, he⟩ :=
            eRest.surjective ⟨y, Set.mem_univ y, fun h ↦ h.elim hyY hyIm⟩
          have hxX : x ∉ Xfin := fun h ↦ hxNot (Or.inr h)
          have hxA : x ∉ A := fun h ↦ hxNot (Or.inl h)
          refine ⟨x, ?_⟩
          dsimp only [θfn]
          simp only [hxX, hxA, ↓reduceDIte]
          exact congrArg Subtype.val he
  let θ : Transf X := Transf.ofFn θfn
  have hθ_xi : ∀ i : Fin n, θ.toFn (xOf i) = yOf i := fun i ↦ by
    have hx : xOf i ∈ Xfin := ⟨i, rfl⟩
    change θfn (xOf i) = yOf i
    dsimp only [θfn]
    simp only [hx, ↓reduceDIte]
    exact congrArg yOf (hxInj (Classical.choose_spec hx))
  have hθ_A' : ∀ x ∈ A', θ.toFn x ∉ B := fun x ⟨hxA, hxX⟩ hyB ↦ by
    have hval : θ.toFn x = (f₁ ⟨x, hxA, hxX⟩).1 := by
      change θfn x = _
      dsimp only [θfn]
      simp only [hxX, hxA, ↓reduceDIte]
    have hmem : (f₁ ⟨x, hxA, hxX⟩).1 ∈ Bc := hunionB ▸ Or.inl (f₁ ⟨x, hxA, hxX⟩).2
    exact hmem.2 (Or.inl (hval ▸ hyB))
  obtain ⟨k, hk3, hseq₀⟩ := hU₀diam ⟨θ, hSym hθ_bij⟩ 1
  obtain ⟨γ₁, γ₂, γ₃, α₁, β₁, α₂, β₂, α₃, β₃, h1, h2, h3, h4⟩ :=
    lSeq_three_monoid h1U hk3 (hseq₀.mono hU₀_sub)
  have h1_sym : γ₁.1 * α₁.1.1 ∈ symSubmonoid X := by
    have hval : γ₁.1 * α₁.1.1 = θ := congrArg Subtype.val h1
    exact hval.symm ▸ hθ_bij
  obtain ⟨_, ha₁_sym⟩ :=
    (mul_mem_symSubmonoid_iff_of_surj (hSurj γ₁.2) (hSurj α₁.1.2)).mp h1_sym
  have hγ₁_eq : γ₁.1 = θ * symInv α₁.1.1 ha₁_sym := by
    have hval : γ₁.1 * α₁.1.1 = θ := congrArg Subtype.val h1
    calc γ₁.1 = (γ₁.1 * α₁.1.1) * symInv α₁.1.1 ha₁_sym := by
          rw [mul_assoc, mul_symInv, mul_one]
      _ = θ * symInv α₁.1.1 ha₁_sym := by rw [hval]
  have h4_sym : γ₃.1 * β₃.1.1 ∈ symSubmonoid X := by
    have hval : γ₃.1 * β₃.1.1 = 1 := congrArg Subtype.val h4
    exact hval.symm ▸ (symSubmonoid X).one_mem
  obtain ⟨_, hb₃_sym⟩ :=
    (mul_mem_symSubmonoid_iff_of_surj (hSurj γ₃.2) (hSurj β₃.1.2)).mp h4_sym
  have hγ₃_eq : γ₃.1 = symInv β₃.1.1 hb₃_sym := by
    have hval : γ₃.1 * β₃.1.1 = 1 := congrArg Subtype.val h4
    calc γ₃.1 = (γ₃.1 * β₃.1.1) * symInv β₃.1.1 hb₃_sym := by
          rw [mul_assoc, mul_symInv, mul_one]
      _ = symInv β₃.1.1 hb₃_sym := by rw [hval, one_mul]
  let t₀ : GoodSix U := ⟨α₁, β₁, α₂, β₂, α₃, β₃, ha₁_sym, hb₃_sym⟩
  have heq_surj : ∀ z y : X, y ∈ relPt β₂.1.1 α₂.1.1 z ↔
      ∃ x' : X, x' ∈ relPt α₃.1.1 β₃.1.1 z ∧
        β₁.1.1.toFn ((symInv α₁.1.1 ha₁_sym).toFn (θ.toFn x')) = y := fun z y ↦ by
    have h2v : γ₂.1 * α₂.1.1 = θ * symInv α₁.1.1 ha₁_sym * β₁.1.1 := by
      have hv : γ₂.1 * α₂.1.1 = γ₁.1 * β₁.1.1 := congrArg Subtype.val h2.symm
      rwa [hγ₁_eq] at hv
    have h3v : γ₂.1 * β₂.1.1 = symInv β₃.1.1 hb₃_sym * α₃.1.1 := by
      have hv : γ₂.1 * β₂.1.1 = γ₃.1 * α₃.1.1 := congrArg Subtype.val h3
      rwa [hγ₃_eq] at hv
    rw [relPt_eq_fiber_of_sym hb₃_sym z]
    constructor
    · rintro ⟨w, hwz, rfl⟩
      obtain ⟨x', rfl⟩ := hSurj γ₂.2 w
      refine ⟨x', ?_, ?_⟩
      · change (symInv β₃.1.1 hb₃_sym * α₃.1.1).toFn x' = z
        rw [← h3v, Transf.toFn_mul_apply, hwz]
      · have hv := congrFun (congrArg Transf.toFn h2v) x'
        simpa [Transf.toFn_mul_apply] using hv.symm
    · rintro ⟨x', hx'z, rfl⟩
      refine ⟨γ₂.1.toFn x', ?_, ?_⟩
      · change β₂.1.1.toFn (γ₂.1.toFn x') = z
        rw [← Transf.toFn_mul_apply, h3v]
        exact hx'z
      · have hv := congrFun (congrArg Transf.toFn h2v) x'
        simpa [Transf.toFn_mul_apply] using hv
  by_cases ht1 : isType1 t₀
  · let i : Fin n := e1 ⟨t₀, ht1⟩
    have hp1_eq : (p1 i).1 = t₀ := congrArg Subtype.val (e1.symm_apply_apply ⟨t₀, ht1⟩)
    have hvi_rel : vOf i ∈ relPt (p1 i).1.b2.1.1 (p1 i).1.a2.1.1 (uOf i) := by
      have hx_mem : xOf i ∈ relPt α₃.1.1 β₃.1.1 (uOf i) := by
        simpa [hp1_eq, t₀] using hxR i
      have hy_mem : yOf i ∈ relPt β₁.1.1 α₁.1.1 (vOf i) := by
        simpa [hp1_eq, t₀] using hyR i
      rw [relPt_eq_fiber_of_sym ha₁_sym] at hy_mem
      have h_eq_v : β₁.1.1.toFn ((symInv α₁.1.1 ha₁_sym).toFn (θ.toFn (xOf i))) = vOf i := by
        rw [hθ_xi i]
        exact hy_mem
      have hv_t₀ := (heq_surj (uOf i) (vOf i)).mpr ⟨xOf i, hx_mem, h_eq_v⟩
      simpa [hp1_eq, t₀] using hv_t₀
    have hu_ne_w : uOf i ≠ wOf i := fun heq ↦ huW i ⟨i, heq.symm⟩
    have hv_in_L : vOf i ∈ L :=
      Set.mem_iUnion.mpr ⟨i, Set.mem_biUnion ⟨Set.mem_univ _, hu_ne_w⟩ hvi_rel⟩
    exact hvL i hv_in_L
  · let j : Fin r := e2 ⟨t₀, ht1⟩
    have hp2_eq : (p2 j).1 = t₀ := congrArg Subtype.val (e2.symm_apply_apply ⟨t₀, ht1⟩)
    obtain ⟨hbj_rel_p, hbj_notK⟩ := hbMem j
    have hbj_rel : bOf j ∈ relPt β₂.1.1 α₂.1.1 (aOf j) := by
      simpa [hp2_eq, t₀] using hbj_rel_p
    obtain ⟨x', hx'z, hx'b⟩ := (heq_surj (aOf j) (bOf j)).mp hbj_rel
    have hx'A : x' ∈ A := Set.mem_iUnion.mpr ⟨j, by simpa [hp2_eq, t₀] using hx'z⟩
    by_cases hx'X : x' ∈ Xfin
    · obtain ⟨i, rfl⟩ := hx'X
      rw [hθ_xi i] at hx'b
      have hbj_K : bOf j ∈ K := ⟨(i, j), by
        dsimp only [K]
        simp only [hp2_eq, t₀]
        exact hx'b⟩
      exact hbj_notK hbj_K
    · have hnotB : θ.toFn x' ∉ B := hθ_A' x' ⟨hx'A, hx'X⟩
      have hinB : θ.toFn x' ∈ B := by
        refine Set.mem_iUnion.mpr ⟨j, ?_⟩
        have hmem_t₀ : θ.toFn x' ∈ relPt β₁.1.1 α₁.1.1 (bOf j) := by
          rw [relPt_eq_fiber_of_sym ha₁_sym]
          exact hx'b
        simpa [hp2_eq, t₀] using hmem_t₀
      exact hnotB hinB

/-- Theorem `\label{thm:S,Surj}` (`main.tex:1297-1299`): if $S$ is a submonoid such that
$\mathcal{S}_X \cup \mathcal{DBL}_X \le S \le \mathcal{S}\mathit{urj}_X$, then $\omega_S^l$ is
finitely generated and $D_l(S) = 4$. -/
theorem leftDiameter_eq_four_of_symUnionDualBaerLevi_le_surj {X : Type u} [Infinite X]
    {S : Submonoid (Transf X)} (hSymDBL : symUnionDualBaerLevi X ≤ S)
    (hSurj : S ≤ surjSubmonoid X) :
    IsLeftUniversalFG S ∧ leftDiameter S = 4 := by
  have hDBL1_le : dualBaerLeviWithOne X ≤ S := fun α hα ↦ hSymDBL <| by
    rcases hα with rfl | hBL
    · exact Or.inl ⟨1, Subgroup.mem_top _, rfl⟩
    · exact Or.inr hBL
  have hSym_le : symSubmonoid X ≤ S := fun α hα ↦
    hSymDBL (Or.inl ⟨⟨α, hα⟩, Subgroup.mem_top _, rfl⟩)
  obtain ⟨hFG, h34⟩ := prop_dblWithOne_le_surjSubmonoid_leftDiameter hDBL1_le hSurj
  have hge4 := four_le_leftDiameter_of_symSubmonoid_le_surj hSym_le hSurj
  refine ⟨hFG, ?_⟩
  rcases h34 with h3 | h4
  · rw [h3] at hge4
    exact absurd hge4 (by decide)
  · exact h4

/-- In particular, $\mathcal{S}_X \cup \mathcal{DBL}_X$ has finitely generated $\omega^l$ and left
diameter `4` (`\label{thm:S,Surj}`, `main.tex:1298`). -/
theorem leftDiameter_symUnionDualBaerLevi (X : Type u) [Infinite X] :
    IsLeftUniversalFG (symUnionDualBaerLevi X) ∧ leftDiameter (symUnionDualBaerLevi X) = 4 :=
  leftDiameter_eq_four_of_symUnionDualBaerLevi_le_surj le_rfl (by
    rintro α (⟨g, _, rfl⟩ | hα)
    · exact g.2.surjective
    · exact hα.1)

/-- In particular, $\mathcal{S}\mathit{urj}_X$ has finitely generated $\omega^l$ and left diameter
`4` (`\label{thm:S,Surj}`, `main.tex:1298`). -/
theorem leftDiameter_surjSubmonoid (X : Type u) [Infinite X] :
    IsLeftUniversalFG (surjSubmonoid X) ∧ leftDiameter (surjSubmonoid X) = 4 :=
  leftDiameter_eq_four_of_symUnionDualBaerLevi_le_surj
    (fun _ h ↦ h.elim (fun ⟨g, _, hg⟩ ↦ hg ▸ g.2.surjective) fun hα ↦ hα.1) le_rfl

/-! ### Howie–Ruškuc–Higgins $K(\alpha)$, $k(\alpha)$, and `\label{prop:containDBL}` -/

/-- Set $K(\alpha) = \{x \in X : |x\alpha^{-1}| = |X|\}$ of full-size fibers of
$\alpha \in \mathcal{T}_X$ (`main.tex:1305`). -/
def howieKSet {X : Type u} (α : Transf X) : Set X :=
  { x : X | #(↑(α.fiber x)) = #X }

/-- Cardinality $k(\alpha) = |K(\alpha)|$ (`main.tex:1306`). -/
def howieKCard {X : Type u} (α : Transf X) : Cardinal.{u} :=
  #(↑(howieKSet α))

/-- $\mathcal{DBL}_X = \{\alpha \in \mathcal{S}\mathit{urj}_X : K(\alpha) = X\}$
(`main.tex:1307`). -/
theorem mem_dualBaerLevi_iff_howieKSet_eq_univ {X : Type u} [Infinite X] (α : Transf X) :
    α ∈ dualBaerLevi X ↔ howieKSet α = Set.univ := by
  refine ⟨fun h ↦ Set.eq_univ_of_forall h.2, fun h ↦ ?_⟩
  have hfib : ∀ y : X, #(↑(α.fiber y)) = #X := fun y ↦
    show y ∈ howieKSet α from h.symm ▸ Set.mem_univ y
  refine ⟨fun y ↦ ?_, hfib⟩
  have hne : (α.fiber y).Nonempty := by
    rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hfib y]
    exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk X)).ne'
  obtain ⟨u, hu⟩ := hne
  exact ⟨u, hu⟩

/-- Proposition `\label{prop:containDBL}` (`main.tex:1309-1319`): for a submonoid $S$ such that
$\mathcal{S}_X \le S \le \mathcal{S}\mathit{urj}_X$, $S$ contains $\mathcal{DBL}_X$ if and only if
there exists $\alpha \in S$ such that $k(\alpha) = |X|$. -/
theorem dualBaerLevi_le_iff_exists_howieKCard_eq {X : Type u} [Infinite X]
    {S : Submonoid (Transf X)} (hSym : symSubmonoid X ≤ S) (hSurj : S ≤ surjSubmonoid X) :
    (dualBaerLevi X : Set (Transf X)) ⊆ S ↔ ∃ α ∈ S, howieKCard α = #X := by
  refine ⟨fun hsub ↦ ⟨tildeAlpha X, hsub (tildeAlpha_mem_dualBaerLevi X), ?_⟩, ?_⟩
  · rw [howieKCard, (mem_dualBaerLevi_iff_howieKSet_eq_univ _).mp (tildeAlpha_mem_dualBaerLevi X),
      Cardinal.mk_univ]
  · rintro ⟨α, hαS, hKcard⟩
    rw [howieKCard] at hKcard
    obtain ⟨Y, Y', hdisjY, hunionY, hYcard, hY'card⟩ :=
      exists_disjoint_union_eq_card (S := howieKSet α) (q := #X)
        (hKcard ▸ Cardinal.aleph0_le_mk X) (hKcard ▸ le_rfl)
    have hY_sub_K : Y ⊆ howieKSet α := fun y hy ↦ hunionY ▸ Or.inl hy
    have hY'_sub_cY : Y' ⊆ Set.univ \ Y := fun y hy ↦
      ⟨Set.mem_univ y, fun hyY ↦ Set.disjoint_left.mp hdisjY hyY hy⟩
    have hcY_card : #(↑(Set.univ \ Y)) = #X := le_antisymm
      ((Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ)
      (hY'card ▸ Cardinal.mk_subtype_mono hY'_sub_cY)
    have eY : X ≃ Y := Classical.choice (Cardinal.eq.mp (hKcard.symm.trans hYcard.symm))
    classical
    let aOf : X → X := fun x ↦ Classical.choose (hSurj hαS x)
    have ha_spec : ∀ x : X, α.toFn (aOf x) = x := fun x ↦ Classical.choose_spec (hSurj hαS x)
    have ha_inj : Function.Injective aOf := fun x₁ x₂ h ↦ by
      rw [← ha_spec x₁, ← ha_spec x₂, h]
    let A : Set X := Set.range aOf
    have hA_card : #A = #X := Cardinal.lift_inj.mp (Cardinal.mk_range_eq_of_injective ha_inj)
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    let z₀ : X := (eY x₀).1
    have hz₀_K : #(↑(α.fiber z₀)) = #X := hY_sub_K (eY x₀).2
    have hfib_sub_cA : α.fiber z₀ \ {aOf z₀} ⊆ Set.univ \ A := by
      rintro u ⟨hu_fib, hu_ne⟩
      refine ⟨Set.mem_univ u, ?_⟩
      rintro ⟨x, rfl⟩
      have hxz : x = z₀ := (ha_spec x).symm.trans hu_fib
      exact hu_ne (congrArg aOf hxz)
    have hcA_card : #(↑(Set.univ \ A)) = #X := by
      apply le_antisymm
      · exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
      · have hdiff_z : #(↑(α.fiber z₀ \ {aOf z₀})) = #X :=
          (card_diff_eq_of_lt (hz₀_K ▸ Cardinal.aleph0_le_mk X)
            (by rw [hz₀_K, Cardinal.mk_singleton]
                exact Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_mk X))).trans hz₀_K
        exact hdiff_z ▸ Cardinal.mk_subtype_mono hfib_sub_cA
    have eCompl : ↑(Set.univ \ Y) ≃ ↑(Set.univ \ A) :=
      Classical.choice (Cardinal.eq.mp (hcY_card.trans hcA_card.symm))
    let πfn : X → X := fun y ↦
      if hy : y ∈ Y then aOf (eY.symm ⟨y, hy⟩) else (eCompl ⟨y, Set.mem_univ y, hy⟩).1
    have hπ_bij : Function.Bijective πfn := by
      refine ⟨fun y₁ y₂ h ↦ ?_, fun u ↦ ?_⟩
      · dsimp only [πfn] at h
        split_ifs at h with h1 h2 h2
        · exact congrArg Subtype.val (eY.symm.injective (ha_inj h))
        · exact ((eCompl ⟨y₂, Set.mem_univ y₂, h2⟩).2.2 ⟨_, h⟩).elim
        · exact ((eCompl ⟨y₁, Set.mem_univ y₁, h1⟩).2.2 ⟨_, h.symm⟩).elim
        · exact congrArg Subtype.val (eCompl.injective (Subtype.ext h))
      · by_cases hu : u ∈ A
        · obtain ⟨x, rfl⟩ := hu
          refine ⟨(eY x).1, ?_⟩
          have hy : (eY x).1 ∈ Y := (eY x).2
          dsimp only [πfn]
          simp only [hy, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        · obtain ⟨⟨y, _, hyNot⟩, he⟩ := eCompl.surjective ⟨u, Set.mem_univ u, hu⟩
          refine ⟨y, ?_⟩
          dsimp only [πfn]
          simp only [hyNot, ↓reduceDIte]
          exact congrArg Subtype.val he
    let π : Transf X := Transf.ofFn πfn
    have hπS : π ∈ S := hSym hπ_bij
    let β : Transf X := α * π * α
    have hβS : β ∈ S := S.mul_mem (S.mul_mem hαS hπS) hαS
    have hβ_DBL : β ∈ dualBaerLevi X := by
      rw [mem_dualBaerLevi_iff_howieKSet_eq_univ]
      refine Set.eq_univ_of_forall fun x ↦ ?_
      apply le_antisymm
      · exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
      · have hyx_K : #(↑(α.fiber (eY x).1)) = #X := hY_sub_K (eY x).2
        have hsub_fib : α.fiber (eY x).1 ⊆ β.fiber x := fun u hu ↦ by
          change α.toFn (πfn (α.toFn u)) = x
          rw [hu]
          have hy : (eY x).1 ∈ Y := (eY x).2
          dsimp only [πfn]
          simp only [hy, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
          exact ha_spec x
        exact hyx_K ▸ Cardinal.mk_subtype_mono hsub_fib
    intro γ hγDBL
    let ex : ∀ x : X, ↑(γ.fiber x) ≃ ↑(β.fiber x) := fun x ↦
      Classical.choice (Cardinal.eq.mp ((hγDBL.2 x).trans (hβ_DBL.2 x).symm))
    let ψfn : X → X := fun u ↦ (ex (γ.toFn u) ⟨u, rfl⟩).1
    let ψinv : X → X := fun v ↦ ((ex (β.toFn v)).symm ⟨v, rfl⟩).1
    have hψ_left : Function.LeftInverse ψinv ψfn := fun u ↦ by
      dsimp only [ψfn, ψinv]
      have hβ_eq : β.toFn (ex (γ.toFn u) ⟨u, rfl⟩).1 = γ.toFn u := (ex (γ.toFn u) ⟨u, rfl⟩).2
      have hfib_cast :
          ∀ (z : X) (hz : z = γ.toFn u) (w : ↑(β.fiber z)),
            ((ex z).symm w).1 = ((ex (γ.toFn u)).symm ⟨w.1, hz ▸ w.2⟩).1 := by
        rintro _ rfl _
        rfl
      rw [hfib_cast (β.toFn (ex (γ.toFn u) ⟨u, rfl⟩).1) hβ_eq ⟨_, rfl⟩]
      simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
    have hψ_right : Function.RightInverse ψinv ψfn := fun v ↦ by
      dsimp only [ψfn, ψinv]
      have hγ_eq : γ.toFn ((ex (β.toFn v)).symm ⟨v, rfl⟩).1 = β.toFn v :=
        ((ex (β.toFn v)).symm ⟨v, rfl⟩).2
      have hfib_cast :
          ∀ (z : X) (hz : z = β.toFn v) (w : ↑(γ.fiber z)),
            (ex z w).1 = (ex (β.toFn v) ⟨w.1, hz ▸ w.2⟩).1 := by
        rintro _ rfl _
        rfl
      rw [hfib_cast (γ.toFn ((ex (β.toFn v)).symm ⟨v, rfl⟩).1) hγ_eq ⟨_, rfl⟩]
      simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
    have hψ_bij : Function.Bijective ψfn := ⟨hψ_left.injective, hψ_right.surjective⟩
    let ψ : Transf X := Transf.ofFn ψfn
    have hmul_eq : ψ * β = γ := by
      ext u
      exact (ex (γ.toFn u) ⟨u, rfl⟩).2
    exact hmul_eq ▸ S.mul_mem (hSym hψ_bij) hβS

/-- Proved chain of implications `(4) → (1) → (2)` and `(3) ↔ (4)` in the closing Open Problem
(`main.tex:1321-1330`). -/
theorem surj_submonoid_diameter_implications {X : Type u} [Infinite X]
    {S : Submonoid (Transf X)} (hSym : symSubmonoid X ≤ S) (hSurj : S ≤ surjSubmonoid X) :
    (leftDiameter S = 4 → IsLeftUniversalFG S) ∧
    ((∃ α ∈ S, howieKCard α = #X) ↔ (dualBaerLevi X : Set (Transf X)) ⊆ S) ∧
    ((dualBaerLevi X : Set (Transf X)) ⊆ S → leftDiameter S = 4) := by
  refine ⟨fun h4 ↦ isLeftUniversalFG_of_leftDiameter_lt_top (h4 ▸ ENat.natCast_lt_top 4),
    (dualBaerLevi_le_iff_exists_howieKCard_eq hSym hSurj).symm, fun hDBL ↦ ?_⟩
  have hSymDBL : symUnionDualBaerLevi X ≤ S := by
    rintro α (⟨g, _, rfl⟩ | hα)
    · exact hSym g.2
    · exact hDBL hα
  exact (leftDiameter_eq_four_of_symUnionDualBaerLevi_le_surj hSymDBL hSurj).2

end Papers.arxiv_2310_07655

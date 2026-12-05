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

public import Papers.arxiv_2310_07655.InjectiveRightDiameter

/-!
# Transformation Semigroups: Left Ideals, Left Congruences, and $\mathcal{DBL}$-Partitions

This module formalizes the first half of Section 4 (`\label{sec:left}`, `main.tex:979-1162`) of
`arXiv:2310.07655` (together with the minimal-ideal characterization of $\mathcal{DBL}_X$ inside
$\mathcal{S}\mathit{urj}_X$ from Section 2.2, `main.tex:503`):

- Minimality of $\mathcal{DBL}_X$ among nonempty left (and two-sided) ideals of
  $\mathcal{S}\mathit{urj}_X$ (`dualBaerLevi_minimal_leftIdeal_surjSubmonoid`).
- Left-ideal generation of $\mathcal{T}_X \setminus \mathcal{I}\mathit{nj}_X$ by any element of
  $\mathcal{S}\mathit{urj}_X \setminus \mathcal{S}_X$ (`main.tex:984`) and non-finite-generation of
  $S^l$ for finitely transitive subsemigroups of
  $\mathcal{T}_X \setminus \mathcal{S}\mathit{urj}_X$.
- Alternating relational products $\Sigma'(U) \subseteq \mathcal{B}_X$ (`sigmaLeft`), and
  Remarks (1)–(2) (`main.tex:1052-1058`) proving non-countable/non-finite generation of
  $\omega_S^l$ for $\aleph_0$-transitive subsemigroups of $\mathcal{H}_X$ and uncountable
  subsemigroups of $\mathcal{I}\mathit{nj}_X$.
- $(\widetilde{\alpha}, \widetilde{\beta}, k)$-inducing sequences (`HasLeftInducingSeq`),
  $D_l(\mathcal{T}_X \setminus \mathcal{I}\mathit{nj}_X) = 2$ (Theorem `main.tex:1102-1104`),
  $\mathcal{DBL}$-partitions (`IsDBLPartition`), Truss's common-refinement lemma, and
  $D_l(\mathcal{DBL}_X) = 2$.

## Source correspondence

- `main.tex` (`arXiv:2310.07655`):
  - Section 2.2 (`main.tex:503`): `dualBaerLevi_minimal_leftIdeal_surjSubmonoid`.
  - Section 4 (`main.tex:984`): `isLeftGenSet_singleton_nonInjSubsemigroup`,
    `isLeftIdealFG_nonInjSubsemigroup`.
  - `\label{thm:lnotfg}` (`main.tex:986-989`):
    `not_isLeftIdealFG_of_isFinitelyTransitive_le_nonSurj`, `nonSurjSubsemigroup_not_isLeftIdealFG`,
    `baerLeviSubsemigroup_not_isLeftIdealFG`.
  - `\label{prop:w^l}` (`main.tex:1003-1005`): `exists_le_sigmaLeft_of_isLeftUniversalSetGen`.
  - `\label{lem:w^lnotfg}`, & Remarks (`main.tex:1020-1058`):
    `not_isLeftUniversalCG_of_sigmaLeft_compl_infinite`,
    `not_isLeftUniversalFG_of_sigmaLeft_compl_infinite`,
    `not_isLeftUniversalCG_of_aleph0_transitive_le_higginsSubmonoid`,
    `not_isLeftUniversalFG_of_aleph0_transitive_le_higginsSubmonoid`,
    `not_isLeftUniversalCG_of_uncountable_le_injSubmonoid`.
  - `\label{lem:inducing,left}` & `\label{prop:leftdiameter}` (`main.tex:1068-1098`):
    `HasLeftInducingSeq`, `StrictTildeLeftSeq`, `strictTildeLeftSeq_of_hasLeftInducingSeq`,
    `isLeftUniversalGen_and_diameter_le_of_inducing`, `isDiagonalLeftGen_of_tildeGamma_mem`.
  - Theorem (`main.tex:1102-1104`): `leftDiameter_nonInjSubsemigroup`.
  - `\label{lem:DBL}` & `\label{thm:DBL}` (`main.tex:1115-1161`): `IsDBLPartition`,
    `exists_dblPartition_refining_pair`, `leftDiameter_dualBaerLevi`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_07655

open Cardinal Semigroup InverseSemigroup

universe u

/-! ### Minimal Ideal of $\mathcal{S}\mathit{urj}_X$ (`main.tex:503`) -/

/-- $\mathcal{DBL}_X$ (viewed inside $\mathcal{S}\mathit{urj}_X$) is contained in every nonempty
left ideal (and hence every nonempty two-sided ideal) of $\mathcal{S}\mathit{urj}_X$
(`main.tex:503`). -/
theorem dualBaerLevi_minimal_leftIdeal_surjSubmonoid {X : Type u} [Infinite X]
    {I : Set (surjSubmonoid X)} (hne : I.Nonempty) (hL : IsLeftIdealSet I) :
    { α : surjSubmonoid X | α.1 ∈ dualBaerLevi X } ⊆ I := by
  obtain ⟨u₀, hu₀⟩ := hne
  let d₀ : surjSubmonoid X := ⟨tildeAlpha X, (tildeAlpha_mem_dualBaerLevi X).1⟩
  have hcI : d₀ * u₀ ∈ I := isLeftIdealSet_iff.mp hL d₀ u₀ hu₀
  have hcDBL : (d₀ * u₀).1 ∈ dualBaerLevi X :=
    mul_mem_dualBaerLevi_of_surj d₀.2 u₀.2 (Or.inl (tildeAlpha_mem_dualBaerLevi X))
  intro α hα
  obtain ⟨_, hL_dbl, _⟩ :=
    dualBaerLeviSubsemigroup_properties X (#X) (Cardinal.aleph0_le_mk X) le_rfl
  obtain ⟨⟨w, hw⟩, _⟩ := hL_dbl ⟨α.1, hα⟩ ⟨(d₀ * u₀).1, hcDBL⟩
  cases w with
  | one =>
    have hw' : (⟨(d₀ * u₀).1, hcDBL⟩ :
        dualBaerLeviSubsemigroup X (#X) (Cardinal.aleph0_le_mk X)) = ⟨α.1, hα⟩ :=
      WithOne.coe_inj.mp ((one_mul _).symm.trans hw)
    have heq : α = d₀ * u₀ := Subtype.ext (congrArg Subtype.val hw').symm
    exact heq ▸ hcI
  | coe g =>
    have hval : g.1 * (d₀ * u₀).1 = α.1 := congrArg Subtype.val (WithOne.coe_inj.mp hw)
    have heq : α = ⟨g.1, g.2.1⟩ * (d₀ * u₀) := Subtype.ext hval.symm
    exact heq ▸ isLeftIdealSet_iff.mp hL ⟨g.1, g.2.1⟩ (d₀ * u₀) hcI

/-! ### Section 4, Part 1: Finite Generation of $S^l$ (`main.tex:984-994`) -/

/-- Any $\alpha \in \mathcal{S}\mathit{urj}_X \setminus \mathcal{S}_X$ generates
$\mathcal{T}_X \setminus \mathcal{I}\mathit{nj}_X$ as a left ideal of itself (`main.tex:984`). -/
theorem isLeftGenSet_singleton_nonInjSubsemigroup {X : Type u} {α : Transf X}
    (hα_surj : Function.Surjective α.toFn) (hα_ni : ¬ Function.Injective α.toFn) :
    IsLeftGenSet ({⟨α, hα_ni⟩} : Set (nonInjSubsemigroup X)) := by
  rw [isLeftGenSet_iff]
  intro θ
  classical
  let sec : X → X := fun y ↦ Classical.choose (hα_surj y)
  let γfn : X → X := fun x ↦ sec (θ.1.toFn x)
  have hγ_ni : ¬ Function.Injective γfn := fun hinj ↦
    θ.2 fun x₁ x₂ hxy ↦ hinj (congrArg sec hxy)
  refine ⟨⟨α, hα_ni⟩, rfl, WithOne.coe ⟨Transf.ofFn γfn, hγ_ni⟩,
    Subtype.ext (Transf.ext fun x ↦ ?_)⟩
  change α.toFn (sec (θ.1.toFn x)) = θ.1.toFn x
  exact Classical.choose_spec (hα_surj (θ.1.toFn x))

/-- $\mathcal{T}_X \setminus \mathcal{I}\mathit{nj}_X$ is finitely generated as a left ideal of
itself (`main.tex:984`). -/
theorem isLeftIdealFG_nonInjSubsemigroup (X : Type u) [Infinite X] :
    IsLeftIdealFG (nonInjSubsemigroup X) := by
  have hta_ni : ¬ Function.Injective (tildeAlpha X).toFn := fun hinj ↦ by
    obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
    have h1 : (tildeAlpha X).toFn ((tildeNu X).symm (x₀, x₀)) = x₀ := by simp
    have h2 : (tildeAlpha X).toFn ((tildeNu X).symm (x₀, x₁)) = x₀ := by simp
    exact hne (Prod.mk.inj ((tildeNu X).symm.injective (hinj (h1.trans h2.symm)))).2
  exact isLeftIdealFG_iff.mpr ⟨{⟨tildeAlpha X, hta_ni⟩}, Set.finite_singleton _,
    isLeftGenSet_singleton_nonInjSubsemigroup (tildeAlpha_mem_dualBaerLevi X).1 hta_ni⟩

/-- Theorem `\label{thm:lnotfg}` (`main.tex:986-989`): if $S \le
\mathcal{T}_X \setminus \mathcal{S}\mathit{urj}_X$ is finitely transitive, then $S^l$ is not
finitely generated, $\omega_S^l$ is not finitely generated, and $D_l(S) = \top$. -/
theorem not_isLeftIdealFG_of_isFinitelyTransitive_le_nonSurj {X : Type u} [Infinite X]
    {S : Subsemigroup (Transf X)} (hS : S ≤ nonSurjSubsemigroup X) (hFT : IsFinitelyTransitive S) :
    ¬ IsLeftIdealFG S ∧ ¬ IsLeftUniversalFG S ∧ leftDiameter S = ⊤ := by
  have hnotI : ¬ IsLeftIdealFG S := by
    intro hFG
    obtain ⟨U, hUfin, hUgen⟩ := isLeftIdealFG_iff.mp hFG
    have : Finite U := hUfin.to_subtype
    classical
    have hmiss : ∀ u : U, ∃ x : X, x ∉ u.1.1.im := fun u ↦ by
      by_contra hall
      push Not at hall
      exact (hS u.1.2) hall
    let F : Set X := Set.range fun u : U ↦ Classical.choose (hmiss u)
    have hFfin : F.Finite := Set.finite_range _
    have : Finite F := hFfin.to_subtype
    have hF_aleph : #F < ℵ₀ := Cardinal.lt_aleph0_of_finite F
    have hF_X : #F < #X := hF_aleph.trans_le (Cardinal.aleph0_le_mk X)
    let idF : PartialPerm X := ⟨PEquiv.ofSet F⟩
    have hdomF : partialPermDom idF = F := by
      ext x
      by_cases hx : x ∈ F <;> simp [partialPermDom_def, idF, PEquiv.ofSet, hx]
    obtain ⟨θ, hθS, hθext⟩ :=
      (isCardTransitive_of_lt_card_iff hF_X).mp (hFT (#F) hF_aleph) idF (by rw [hdomF])
    obtain ⟨u, huU, s, hsu⟩ := isLeftGenSet_iff.mp hUgen ⟨θ, hθS⟩
    let uSub : U := ⟨u, huU⟩
    set z := Classical.choose (hmiss uSub)
    have hz_not : z ∉ u.1.im := Classical.choose_spec (hmiss uSub)
    have hzF : z ∈ F := ⟨uSub, rfl⟩
    have hθz : θ.toFn z = z :=
      hθext z z ((PEquiv.mem_ofSet_self_iff (a := z)).mpr hzF)
    have hz_in : z ∈ (lmulOne s u).1.im := by
      rw [hsu]
      exact ⟨z, hθz⟩
    cases s with
    | one => exact hz_not hz_in
    | coe c =>
      obtain ⟨w, hw⟩ := hz_in
      exact hz_not ⟨c.1.toFn w, hw⟩
  have : Nontrivial S := hFT.nontrivial
  have hnotW : ¬ IsLeftUniversalFG S := fun hw ↦ hnotI (isLeftIdealFG_of_isLeftUniversalFG hw)
  have htop : leftDiameter S = ⊤ := by
    by_contra hne
    exact hnotW (isLeftUniversalFG_of_leftDiameter_lt_top (lt_top_iff_ne_top.mpr hne))
  exact ⟨hnotI, hnotW, htop⟩

/-- $\mathcal{T}_X \setminus \mathcal{S}\mathit{urj}_X$ is not finitely generated as a left ideal of
itself, $\omega^l$ is not finitely generated, and $D_l = \top$. -/
theorem nonSurjSubsemigroup_not_isLeftIdealFG (X : Type u) [Infinite X] :
    ¬ IsLeftIdealFG (nonSurjSubsemigroup X) ∧
      ¬ IsLeftUniversalFG (nonSurjSubsemigroup X) ∧
      leftDiameter (nonSurjSubsemigroup X) = ⊤ :=
  not_isLeftIdealFG_of_isFinitelyTransitive_le_nonSurj le_rfl
    ((isCardTransitive_nonSurjSubsemigroup X).isFinitelyTransitive (Cardinal.aleph0_le_mk X))

/-- Every $\mathcal{BL}_{X,q}$ ($\aleph_0 \le q \le |X|$) is not finitely generated as a left ideal
of itself, $\omega^l$ is not finitely generated, and $D_l = \top$. -/
theorem baerLeviSubsemigroup_not_isLeftIdealFG (X : Type u) [Infinite X] (q : Cardinal.{u})
    (hq_inf : ℵ₀ ≤ q) (hq_le : q ≤ #X) :
    ¬ IsLeftIdealFG (baerLeviSubsemigroup X q hq_inf) ∧
      ¬ IsLeftUniversalFG (baerLeviSubsemigroup X q hq_inf) ∧
      leftDiameter (baerLeviSubsemigroup X q hq_inf) = ⊤ := by
  have hle_ns : baerLeviSubsemigroup X q hq_inf ≤ nonSurjSubsemigroup X := fun α hα hsurj ↦ by
    have him : α.im = Set.univ := Set.range_eq_univ.mpr hsurj
    have hc := hα.2
    rw [him, Set.sdiff_self, Cardinal.mk_eq_zero] at hc
    exact (Cardinal.aleph0_pos.trans_le hq_inf).ne hc
  exact not_isLeftIdealFG_of_isFinitelyTransitive_le_nonSurj hle_ns
    ((isCardTransitive_baerLeviSubsemigroup X q hq_inf hq_le).isFinitelyTransitive
      (Cardinal.aleph0_le_mk X))

/-! ### Section 4, Part 2: $\Sigma'(U)$, Lemma `\label{lem:w^lnotfg}`, and $\mathcal{H}_X$ -/

/-- The relation $\theta^{-1}\varphi = \{(x\theta, x\varphi) : x \in X\} \in \mathcal{B}_X$
(`main.tex:1001`). -/
def transfInvPairRel {X : Type u} (θ φ : Transf X) : BinaryRel X :=
  star (Transf.toBinaryRelHom X θ) * Transf.toBinaryRelHom X φ

@[simp] theorem mem_transfInvPairRel_iff {X : Type u} {θ φ : Transf X} {x y : X} :
    (x, y) ∈ (transfInvPairRel θ φ).toSetRel ↔ ∃ z : X, θ.toFn z = x ∧ φ.toFn z = y := by
  simp [transfInvPairRel]

/-- The set $\Sigma'(U) = \{\alpha_1^{-1}\beta_1\cdots\alpha_k^{-1}\beta_k : k \ge 1,\,
\alpha_i, \beta_i \in U\} \subseteq \mathcal{B}_X$ (`main.tex:999`). -/
def sigmaLeft {X : Type u} {S : Subsemigroup (Transf X)} (U : Set S) : Set (BinaryRel X) :=
  { σ : BinaryRel X | ∃ l : List (S × S), l ≠ [] ∧ (∀ p ∈ l, p.1 ∈ U ∧ p.2 ∈ U) ∧
      (l.map fun p ↦ transfInvPairRel p.1.1 p.2.1).prod = σ }

private lemma exists_le_sigmaLeft_of_lSeq_pos {X : Type u} {S : Subsemigroup (Transf X)}
    {U : Set S} {n : ℕ} {θ φ : S} (hn : 1 ≤ n) (hseq : LSeq (U ×ˢ U) n θ φ) :
    ∃ σ ∈ sigmaLeft U, transfInvPairRel θ.1 φ.1 ≤ σ := by
  induction n generalizing θ with
  | zero => omega
  | succ m ih =>
    obtain ⟨ψ, hs, ht⟩ := lSeq_succ_iff.mp hseq
    obtain ⟨u, v, s, huv, hu, hv⟩ := lSeqStep_iff.mp hs
    have huU : u ∈ U := huv.elim And.left And.right
    have hvU : v ∈ U := huv.elim And.right And.left
    have hstep_rel : ∀ z : X,
        (θ.1.toFn z, ψ.1.toFn z) ∈ (transfInvPairRel u.1 v.1).toSetRel := fun z ↦ by
      rw [mem_transfInvPairRel_iff, ← hu, ← hv]
      cases s with
      | one => exact ⟨z, rfl, rfl⟩
      | coe c => exact ⟨c.1.toFn z, rfl, rfl⟩
    cases m with
    | zero =>
      obtain rfl : ψ = φ := lSeq_zero_iff.mp ht
      refine ⟨transfInvPairRel u.1 v.1, ⟨[(u, v)], List.cons_ne_nil _ _, ?_, by simp⟩, ?_⟩
      · intro p hp
        obtain rfl := List.mem_singleton.mp hp
        exact ⟨huU, hvU⟩
      · rintro ⟨x, y⟩ hxy
        obtain ⟨z, rfl, rfl⟩ := mem_transfInvPairRel_iff.mp hxy
        exact hstep_rel z
    | succ m' =>
      obtain ⟨σ', ⟨l', _, hl'U, rfl⟩, hle'⟩ := ih (Nat.succ_le_succ (Nat.zero_le m')) ht
      refine ⟨transfInvPairRel u.1 v.1 * (l'.map fun p ↦ transfInvPairRel p.1.1 p.2.1).prod,
        ⟨(u, v) :: l', List.cons_ne_nil _ _, ?_, by simp⟩, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨huU, hvU⟩
        · exact hl'U p hp'
      · rintro ⟨x, y⟩ hxy
        obtain ⟨z, rfl, rfl⟩ := mem_transfInvPairRel_iff.mp hxy
        exact ⟨ψ.1.toFn z, hstep_rel z,
          hle' (mem_transfInvPairRel_iff.mpr ⟨z, rfl, rfl⟩)⟩

/-- Proposition `\label{prop:w^l}` (`main.tex:1003-1005`): if $U \subseteq S$ generates the
universal left congruence $\omega_S^l$ on a non-trivial subsemigroup $S \le \mathcal{T}_X$, then for
any $\theta, \varphi \in S$ there exists $\sigma \in \Sigma'(U)$ with
$\theta^{-1}\varphi \subseteq \sigma$. -/
theorem exists_le_sigmaLeft_of_isLeftUniversalSetGen {X : Type u} {S : Subsemigroup (Transf X)}
    {U : Set S} (hgen : IsLeftUniversalSetGen S U) [Nontrivial S] (θ φ : S) :
    ∃ σ ∈ sigmaLeft U, transfInvPairRel θ.1 φ.1 ≤ σ := by
  by_cases hθφ : θ = φ
  · subst hθφ
    obtain ⟨ψ, hne⟩ := exists_ne θ
    obtain ⟨n, hn⟩ := isLeftUniversalGen_iff.mp hgen θ ψ
    cases n with
    | zero => exact absurd (lSeq_zero_iff.mp hn) hne.symm
    | succ m =>
      obtain ⟨_, hs, _⟩ := lSeq_succ_iff.mp hn
      obtain ⟨u, v, s, huv, hu, _⟩ := lSeqStep_iff.mp hs
      have huU : u ∈ U := huv.elim And.left And.right
      refine ⟨transfInvPairRel u.1 u.1, ⟨[(u, u)], List.cons_ne_nil _ _, ?_, by simp⟩, ?_⟩
      · intro p hp
        obtain rfl := List.mem_singleton.mp hp
        exact ⟨huU, huU⟩
      · rintro ⟨x, y⟩ hxy
        obtain ⟨z, rfl, hzy⟩ := mem_transfInvPairRel_iff.mp hxy
        rw [← hzy, mem_transfInvPairRel_iff, ← hu]
        cases s with
        | one => exact ⟨z, rfl, rfl⟩
        | coe c => exact ⟨c.1.toFn z, rfl, rfl⟩
  · obtain ⟨n, hn⟩ := isLeftUniversalGen_iff.mp hgen θ φ
    cases n with
    | zero => exact absurd (lSeq_zero_iff.mp hn) hθφ
    | succ m => exact exists_le_sigmaLeft_of_lSeq_pos (Nat.succ_le_succ (Nat.zero_le m)) hn

private lemma exists_two_outside_finite {X : Type u} {Z F : Set X}
    (hZ : Z.Infinite) (hF : F.Finite) :
    ∃ p : X × X, p.1 ∈ Z \ F ∧ p.2 ∈ Z \ F ∧ p.1 ≠ p.2 := by
  have hZF : (Z \ F).Infinite := hZ.sdiff hF
  obtain ⟨a, ha⟩ := hZF.nonempty
  have hZFa : ((Z \ F) \ {a}).Infinite := hZF.sdiff (Set.finite_singleton a)
  obtain ⟨b, hb, hba⟩ := hZFa.nonempty
  exact ⟨(a, b), ha, hb, Ne.symm hba⟩

private lemma not_isLeftUniversalSetGen_of_countable_compl_infinite {X : Type u} [Infinite X]
    {S : Subsemigroup (Transf X)} (hTr : IsCardTransitive S ℵ₀) {U : Set S}
    (hUcnt : U.Countable) (hU_ne : U.Nonempty)
    (hX'_inf : { x : X | ∀ τ ∈ sigmaLeft U, (Set.univ \ BinaryRel.actPt x τ).Infinite }.Infinite) :
    ¬ IsLeftUniversalSetGen S U := by
  have : Nontrivial S := (hTr.isFinitelyTransitive le_rfl).nontrivial
  intro hUgen
  have hSigma_cnt : (sigmaLeft U).Countable := by
    have : Countable U := hUcnt.to_subtype
    let evalL : List (U × U) → BinaryRel X := fun l ↦
      (l.map fun p ↦ transfInvPairRel p.1.1.1 p.2.1.1).prod
    refine (Set.countable_range evalL).mono ?_
    rintro _ ⟨l, _, hlU, rfl⟩
    have hlift : ∀ m : List (S × S), (∀ p ∈ m, p.1 ∈ U ∧ p.2 ∈ U) →
        ∃ mU : List (U × U),
          mU.map (fun p ↦ transfInvPairRel p.1.1.1 p.2.1.1) =
            m.map (fun p ↦ transfInvPairRel p.1.1 p.2.1) := by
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
  have hSigma_ne : (sigmaLeft U).Nonempty :=
    ⟨transfInvPairRel u₀.1 u₀.1, [(u₀, u₀)], List.cons_ne_nil _ _,
      fun p hp ↦ by obtain rfl := List.mem_singleton.mp hp; exact ⟨hu₀, hu₀⟩, by simp⟩
  have : Countable ↑(sigmaLeft U) := hSigma_cnt.to_subtype
  have : Nonempty ↑(sigmaLeft U) := hSigma_ne.to_subtype
  obtain ⟨σ, hσ_surj⟩ := exists_surjective_nat ↑(sigmaLeft U)
  let X' : Set X := { x : X | ∀ τ ∈ sigmaLeft U, (Set.univ \ BinaryRel.actPt x τ).Infinite }
  classical
  let recStep : ∀ n : ℕ, { v : Fin n → (X × X) × (X × X) //
      (∀ i : Fin n, (v i).1.1 ∈ X' ∧ (v i).1.2 ∈ X' ∧ (v i).1.1 ≠ (v i).1.2 ∧
        ((v i).1.1, (v i).2.1) ∉ (σ i.1).1.toSetRel ∧ (v i).2.1 ≠ (v i).2.2) ∧
      (∀ i j : Fin n, i ≠ j →
        (v i).1.1 ≠ (v j).1.1 ∧ (v i).1.1 ≠ (v j).1.2 ∧ (v i).1.2 ≠ (v j).1.2 ∧
        (v i).2.1 ≠ (v j).2.1 ∧ (v i).2.1 ≠ (v j).2.2 ∧ (v i).2.2 ≠ (v j).2.2) } :=
    Nat.rec
      ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
      fun k prev ↦ by
        let q' := prev.1
        let FX : Set X := (Set.range fun i : Fin k ↦ (q' i).1.1) ∪
          (Set.range fun i : Fin k ↦ (q' i).1.2)
        let FY : Set X := (Set.range fun i : Fin k ↦ (q' i).2.1) ∪
          (Set.range fun i : Fin k ↦ (q' i).2.2)
        have hFX_fin : FX.Finite := (Set.finite_range _).union (Set.finite_range _)
        have hFY_fin : FY.Finite := (Set.finite_range _).union (Set.finite_range _)
        let hpx := exists_two_outside_finite hX'_inf hFX_fin
        let px := Classical.choose hpx
        have hpx1 := (Classical.choose_spec hpx).1
        have hpx2 := (Classical.choose_spec hpx).2.1
        have hpx_ne := (Classical.choose_spec hpx).2.2
        have hCompl_inf : (Set.univ \ BinaryRel.actPt px.1 (σ k).1).Infinite :=
          hpx1.1 (σ k).1 (σ k).2
        let hpy := exists_two_outside_finite hCompl_inf hFY_fin
        let py := Classical.choose hpy
        have hpy1 := (Classical.choose_spec hpy).1
        have hpy2 := (Classical.choose_spec hpy).2.1
        have hpy_ne := (Classical.choose_spec hpy).2.2
        refine ⟨Fin.snoc q' (px, py), ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · simp only [Fin.snoc_last, Fin.val_last]
            exact ⟨hpx1.1, hpx2.1, hpx_ne, fun hm ↦ hpy1.1.2 ⟨px.1, rfl, hm⟩, hpy_ne⟩
          · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using prev.2.1 i'
        · intro i j
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
            · intro hij
              exact absurd rfl hij
            · intro _
              simp only [Fin.snoc_last, Fin.snoc_castSucc]
              exact ⟨fun h ↦ hpx1.2 (Or.inl ⟨j', h.symm⟩),
                fun h ↦ hpx1.2 (Or.inr ⟨j', h.symm⟩),
                fun h ↦ hpx2.2 (Or.inr ⟨j', h.symm⟩),
                fun h ↦ hpy1.2 (Or.inl ⟨j', h.symm⟩),
                fun h ↦ hpy1.2 (Or.inr ⟨j', h.symm⟩),
                fun h ↦ hpy2.2 (Or.inr ⟨j', h.symm⟩)⟩
          · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
            · intro _
              simp only [Fin.snoc_last, Fin.snoc_castSucc]
              exact ⟨fun h ↦ hpx1.2 (Or.inl ⟨i', h⟩),
                fun h ↦ hpx2.2 (Or.inl ⟨i', h⟩),
                fun h ↦ hpx2.2 (Or.inr ⟨i', h⟩),
                fun h ↦ hpy1.2 (Or.inl ⟨i', h⟩),
                fun h ↦ hpy2.2 (Or.inl ⟨i', h⟩),
                fun h ↦ hpy2.2 (Or.inr ⟨i', h⟩)⟩
            · intro hij
              simp only [Fin.snoc_castSucc]
              exact prev.2.2 i' j' fun heq ↦ hij (congrArg Fin.castSucc heq)
  have hcoh : ∀ m n : ℕ, ∀ (hm : m < n),
      (recStep n).1 ⟨m, hm⟩ = (recStep (m + 1)).1 (Fin.last m) := by
    intro m n hm
    induction hm with
    | refl => rfl
    | @step k hlt ih =>
      have hsnoc : (recStep (k + 1)).1 ⟨m, Nat.lt_succ_of_lt hlt⟩ =
          (recStep k).1 ⟨m, hlt⟩ := by
        change Fin.snoc (α := fun _ ↦ (X × X) × (X × X)) (recStep k).1 _
          (Fin.castSucc ⟨m, hlt⟩) = (recStep k).1 ⟨m, hlt⟩
        simp only [Fin.snoc_castSucc]
      exact hsnoc.trans ih
  let seq : ℕ → (X × X) × (X × X) := fun n ↦ (recStep (n + 1)).1 (Fin.last n)
  let xSeq : ℕ → X := fun n ↦ (seq n).1.1
  let rxSeq : ℕ → X := fun n ↦ (seq n).1.2
  let ySeq : ℕ → X := fun n ↦ (seq n).2.1
  let rySeq : ℕ → X := fun n ↦ (seq n).2.2
  have hnot_σ : ∀ n : ℕ, (xSeq n, ySeq n) ∉ (σ n).1.toSetRel := fun n ↦ by
    have hp := (recStep (n + 1)).2.1 (Fin.last n)
    simpa only [Fin.val_last] using hp.2.2.2.1
  have hpair_at : ∀ m n : ℕ, m ≠ n →
      xSeq m ≠ xSeq n ∧ xSeq m ≠ rxSeq n ∧ rxSeq m ≠ rxSeq n ∧
      ySeq m ≠ ySeq n ∧ ySeq m ≠ rySeq n ∧ rySeq m ≠ rySeq n := by
    intro m n hmn
    let N := max m n + 1
    have hmN : m < N := by omega
    have hnN : n < N := by omega
    have hm_eq : seq m = (recStep N).1 ⟨m, hmN⟩ := (hcoh m N hmN).symm
    have hn_eq : seq n = (recStep N).1 ⟨n, hnN⟩ := (hcoh n N hnN).symm
    have h12 := (recStep N).2.2 ⟨m, hmN⟩ ⟨n, hnN⟩ fun h ↦ hmn (Fin.mk.inj h)
    dsimp only [xSeq, rxSeq, ySeq, rySeq]
    rw [hm_eq, hn_eq]
    exact h12
  have hx_inj : Function.Injective xSeq := fun m n h ↦ by
    by_contra hmn; exact (hpair_at m n hmn).1 h
  have hy_inj : Function.Injective ySeq := fun m n h ↦ by
    by_contra hmn; exact (hpair_at m n hmn).2.2.2.1 h
  have hrx_inj : Function.Injective rxSeq := fun m n h ↦ by
    by_contra hmn; exact (hpair_at m n hmn).2.2.1 h
  have hry_inj : Function.Injective rySeq := fun m n h ↦ by
    by_contra hmn; exact (hpair_at m n hmn).2.2.2.2.2 h
  have hrx_not_x : ∀ m n : ℕ, rxSeq n ≠ xSeq m := fun m n h ↦ by
    by_cases hmn : m = n
    · subst hmn
      exact (recStep (m + 1)).2.1 (Fin.last m) |>.2.2.1 h.symm
    · exact (hpair_at m n hmn).2.1 h.symm
  have hry_not_y : ∀ m n : ℕ, rySeq n ≠ ySeq m := fun m n h ↦ by
    by_cases hmn : m = n
    · subst hmn
      exact (recStep (m + 1)).2.1 (Fin.last m) |>.2.2.2.2 h.symm
    · exact (hpair_at m n hmn).2.2.2.2.1 h.symm
  have : Countable ↑(Set.range xSeq) := (Set.countable_range xSeq).to_subtype
  have : Countable ↑(Set.range ySeq) := (Set.countable_range ySeq).to_subtype
  have hcompl_x : #(↑(Set.univ \ Set.range xSeq)) = #X := by
    rcases lt_or_eq_of_le (Cardinal.aleph0_le_mk X) with hlt | heq
    · have hle : #(↑(Set.range xSeq)) < #X := Cardinal.mk_le_aleph0.trans_lt hlt
      simpa only [Cardinal.mk_univ] using card_diff_eq_of_lt (B := (Set.univ : Set X))
        (A := Set.range xSeq)
        (by rw [Cardinal.mk_univ]; exact Cardinal.aleph0_le_mk X)
        (by rw [Cardinal.mk_univ]; exact hle)
    · apply le_antisymm
      · exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
      · have huN : #(ULift.{u} ℕ) = (ℵ₀ : Cardinal.{u}) := by
          rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
        rw [← heq, ← huN]
        refine Cardinal.mk_le_of_injective
          (f := fun k : ULift.{u} ℕ ↦ (⟨rxSeq k.down, Set.mem_univ _, fun ⟨m, hm⟩ ↦
            hrx_not_x m k.down hm.symm⟩ : ↑(Set.univ \ Set.range xSeq)))
          fun k₁ k₂ h ↦ ULift.ext (hrx_inj (congrArg Subtype.val h))
  have hcompl_y : #(↑(Set.univ \ Set.range ySeq)) = #X := by
    rcases lt_or_eq_of_le (Cardinal.aleph0_le_mk X) with hlt | heq
    · have hle : #(↑(Set.range ySeq)) < #X := Cardinal.mk_le_aleph0.trans_lt hlt
      simpa only [Cardinal.mk_univ] using card_diff_eq_of_lt (B := (Set.univ : Set X))
        (A := Set.range ySeq)
        (by rw [Cardinal.mk_univ]; exact Cardinal.aleph0_le_mk X)
        (by rw [Cardinal.mk_univ]; exact hle)
    · apply le_antisymm
      · exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
      · have huN : #(ULift.{u} ℕ) = (ℵ₀ : Cardinal.{u}) := by
          rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
        rw [← heq, ← huN]
        refine Cardinal.mk_le_of_injective
          (f := fun k : ULift.{u} ℕ ↦ (⟨rySeq k.down, Set.mem_univ _, fun ⟨m, hm⟩ ↦
            hry_not_y m k.down hm.symm⟩ : ↑(Set.univ \ Set.range ySeq)))
          fun k₁ k₂ h ↦ ULift.ext (hry_inj (congrArg Subtype.val h))
  let lam₁ : PartialPerm X := ⟨PEquiv.ofSet (Set.range xSeq)⟩
  have hdom₁ : partialPermDom lam₁ = Set.range xSeq := by
    ext z
    by_cases hz : ∃ n : ℕ, xSeq n = z <;>
      simp [partialPermDom_def, lam₁, PEquiv.ofSet, Set.mem_range, hz]
  have him₁ : partialPermIm lam₁ = Set.range xSeq := by
    ext z
    rw [mem_partialPermIm_iff]
    exact ⟨fun ⟨_, hw⟩ ↦ ((PEquiv.mem_ofSet_iff (s := Set.range xSeq)).mp hw).2,
      fun hz ↦ ⟨z, (PEquiv.mem_ofSet_self_iff (a := z)).mpr hz⟩⟩
  have hdom₁_le : #(↑(partialPermDom lam₁)) ≤ ℵ₀ := by
    rw [hdom₁]; exact Cardinal.mk_le_aleph0
  obtain ⟨θ, hθS, hθext⟩ := hTr lam₁ hdom₁_le (hdom₁ ▸ hcompl_x) (him₁ ▸ hcompl_x)
  let lam₂ : PartialPerm X :=
    ⟨{ toFun := fun z ↦
         if hz : ∃ n : ℕ, xSeq n = z then some (ySeq (Classical.choose hz)) else none
       invFun := fun w ↦
         if hw : ∃ n : ℕ, ySeq n = w then some (xSeq (Classical.choose hw)) else none
       inv := fun z w ↦ by
         constructor
         · intro h
           split_ifs at h with hw
           obtain rfl := Option.some.inj h
           have hz : ∃ n : ℕ, xSeq n = xSeq (Classical.choose hw) := ⟨Classical.choose hw, rfl⟩
           simp only [hz, ↓reduceDIte]
           rw [hx_inj (Classical.choose_spec hz), Classical.choose_spec hw]
         · intro h
           split_ifs at h with hz
           obtain rfl := Option.some.inj h
           have hw : ∃ n : ℕ, ySeq n = ySeq (Classical.choose hz) := ⟨Classical.choose hz, rfl⟩
           simp only [hw, ↓reduceDIte]
           rw [hy_inj (Classical.choose_spec hw), Classical.choose_spec hz] }⟩
  have hdom₂ : partialPermDom lam₂ = Set.range xSeq := by
    ext z; by_cases hz : ∃ n : ℕ, xSeq n = z <;> simp [partialPermDom_def, lam₂, Set.mem_range, hz]
  have him₂ : partialPermIm lam₂ = Set.range ySeq := by
    ext w
    rw [mem_partialPermIm_iff]
    constructor
    · rintro ⟨z, hzw⟩
      change w ∈ (if hz : ∃ n : ℕ, xSeq n = z then some (ySeq (Classical.choose hz))
        else none) at hzw
      split_ifs at hzw with hz
      · obtain rfl := Option.some.inj hzw
        exact ⟨Classical.choose hz, rfl⟩
      · cases hzw
    · rintro ⟨n, rfl⟩
      refine ⟨xSeq n, ?_⟩
      have hz : ∃ m : ℕ, xSeq m = xSeq n := ⟨n, rfl⟩
      change ySeq n ∈ (if h : ∃ m : ℕ, xSeq m = xSeq n then some (ySeq (Classical.choose h))
        else none)
      simp only [hz, ↓reduceDIte]
      exact congrArg (some ∘ ySeq) (hx_inj (Classical.choose_spec hz))
  have hdom₂_le : #(↑(partialPermDom lam₂)) ≤ ℵ₀ := by
    rw [hdom₂]; exact Cardinal.mk_le_aleph0
  obtain ⟨φ, hφS, hφext⟩ := hTr lam₂ hdom₂_le (hdom₂ ▸ hcompl_x) (him₂ ▸ hcompl_y)
  obtain ⟨τ, hτU, hτ_le⟩ := exists_le_sigmaLeft_of_isLeftUniversalSetGen hUgen ⟨θ, hθS⟩ ⟨φ, hφS⟩
  obtain ⟨n, hn⟩ := hσ_surj ⟨τ, hτU⟩
  have hθ_xn : θ.toFn (xSeq n) = xSeq n :=
    hθext (xSeq n) (xSeq n) ((PEquiv.mem_ofSet_self_iff (a := xSeq n)).mpr ⟨n, rfl⟩)
  have hφ_xn : φ.toFn (xSeq n) = ySeq n := by
    apply hφext
    have hz : ∃ m : ℕ, xSeq m = xSeq n := ⟨n, rfl⟩
    change ySeq n ∈ (if h : ∃ m : ℕ, xSeq m = xSeq n then some (ySeq (Classical.choose h))
      else none)
    simp only [hz, ↓reduceDIte]
    exact congrArg (some ∘ ySeq) (hx_inj (Classical.choose_spec hz))
  have hmem_inv : (xSeq n, ySeq n) ∈ (transfInvPairRel θ φ).toSetRel :=
    mem_transfInvPairRel_iff.mpr ⟨xSeq n, hθ_xn, hφ_xn⟩
  have hmem_σ : (xSeq n, ySeq n) ∈ (σ n).1.toSetRel := by
    rw [congrArg Subtype.val hn]
    exact hτ_le hmem_inv
  exact hnot_σ n hmem_σ

/-- Remark (1) (`main.tex:1054`) strengthening Lemma `\label{lem:w^lnotfg}` (`main.tex:1020-1022`):
if $S \le \mathcal{T}_X$ is $\aleph_0$-transitive and for every countable subset $U \subseteq S$
there are infinitely many $x \in X$ such that $X \setminus x\sigma$ is infinite for all
$\sigma \in \Sigma'(U)$, then $\omega_S^l$ is not countably generated. -/
theorem not_isLeftUniversalCG_of_sigmaLeft_compl_infinite {X : Type u} [Infinite X]
    {S : Subsemigroup (Transf X)} (hTr : IsCardTransitive S ℵ₀)
    (hInf : ∀ U : Set S, U.Countable →
      { x : X | ∀ σ ∈ sigmaLeft U, (Set.univ \ BinaryRel.actPt x σ).Infinite }.Infinite) :
    ¬ IsLeftUniversalCG S := by
  have : Nontrivial S := (hTr.isFinitelyTransitive le_rfl).nontrivial
  rintro ⟨W, hWcnt, hWgen⟩
  obtain ⟨a⟩ := (inferInstance : Nonempty S)
  obtain ⟨u, hu, _, _⟩ := isLeftGenSet_of_isLeftUniversalGen hWgen a
  exact not_isLeftUniversalSetGen_of_countable_compl_infinite hTr (supportSet_countable hWcnt)
    ⟨u, hu⟩ (hInf _ (supportSet_countable hWcnt))
    (isLeftUniversalSetGen_of_isLeftUniversalGen hWgen)

/-- Lemma `\label{lem:w^lnotfg}` (`main.tex:1020-1022`): if $S \le \mathcal{T}_X$ is
$\aleph_0$-transitive and for every finite subset $U \subseteq S$ there are infinitely many
$x \in X$ such that $X \setminus x\sigma$ is infinite for all $\sigma \in \Sigma'(U)$, then
$\omega_S^l$ is not finitely generated. -/
theorem not_isLeftUniversalFG_of_sigmaLeft_compl_infinite {X : Type u} [Infinite X]
    {S : Subsemigroup (Transf X)} (hTr : IsCardTransitive S ℵ₀)
    (hInf : ∀ U : Set S, U.Finite →
      { x : X | ∀ σ ∈ sigmaLeft U, (Set.univ \ BinaryRel.actPt x σ).Infinite }.Infinite) :
    ¬ IsLeftUniversalFG S := by
  have : Nontrivial S := (hTr.isFinitelyTransitive le_rfl).nontrivial
  rintro ⟨W, hWfin, hWgen⟩
  obtain ⟨a⟩ := (inferInstance : Nonempty S)
  obtain ⟨u, hu, _, _⟩ := isLeftGenSet_of_isLeftUniversalGen hWgen a
  exact not_isLeftUniversalSetGen_of_countable_compl_infinite hTr
    (supportSet_finite hWfin).countable ⟨u, hu⟩ (hInf _ (supportSet_finite hWfin))
    (isLeftUniversalSetGen_of_isLeftUniversalGen hWgen)

private lemma card_actSet_transfInvPairRel_lt_of_higgins {X : Type u} {α β : Transf X}
    (hα : α ∈ higginsSubmonoid X) {Y : Set X} (hY : #Y < #X) :
    #(↑(BinaryRel.actSet Y (transfInvPairRel α β))) < #X := by
  let W : Set X := { z : X | α.toFn z ∈ Y }
  have hW_lt : #W < #X := by
    by_contra hge
    push Not at hge
    have hW_eq : #W = #X := le_antisymm
      ((Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ) hge
    have himW : #(↑(α.toFn '' W)) = #X := hα W hW_eq
    have hsub : α.toFn '' W ⊆ Y := by
      rintro y ⟨z, hzW, rfl⟩
      exact hzW
    exact ((Cardinal.mk_subtype_mono hsub).trans_lt hY).ne himW
  have hact_sub : BinaryRel.actSet Y (transfInvPairRel α β) ⊆ β.toFn '' W := by
    rintro v ⟨u, huY, huv⟩
    obtain ⟨z, rfl, rfl⟩ := mem_transfInvPairRel_iff.mp huv
    exact ⟨z, huY, rfl⟩
  exact (Cardinal.mk_subtype_mono hact_sub).trans_lt (Cardinal.mk_image_le.trans_lt hW_lt)

private lemma card_actSet_prod_sigmaLeft_lt_of_higgins {X : Type u}
    {l : List (Transf X × Transf X)}
    (hl : ∀ p ∈ l, p.1 ∈ higginsSubmonoid X) {Y : Set X} (hY : #Y < #X) :
    #(↑(BinaryRel.actSet Y ((l.map fun p ↦ transfInvPairRel p.1 p.2).prod))) < #X := by
  induction l generalizing Y with
  | nil => simpa using hY
  | cons hd tl ih =>
    rw [List.map_cons, List.prod_cons, BinaryRel.actSet_mul]
    exact ih (fun p hp ↦ hl p (List.mem_cons_of_mem _ hp))
      (card_actSet_transfInvPairRel_lt_of_higgins (hl hd (List.mem_cons_self ..)) hY)

/-- Remark (1) (`main.tex:1054`) strengthening Theorem `\label{thm:w^lnotfg}`
(`main.tex:1038-1041`): for every $\aleph_0$-transitive subsemigroup $S \le \mathcal{H}_X$,
$\omega_S^l$ is not countably generated. -/
theorem not_isLeftUniversalCG_of_aleph0_transitive_le_higginsSubmonoid {X : Type u} [Infinite X]
    {S : Subsemigroup (Transf X)} (hSH : S ≤ (higginsSubmonoid X).toSubsemigroup)
    (hTr : IsCardTransitive S ℵ₀) :
    ¬ IsLeftUniversalCG S := by
  refine not_isLeftUniversalCG_of_sigmaLeft_compl_infinite hTr fun U _ ↦ ?_
  have huniv : { x : X | ∀ σ ∈ sigmaLeft U, (Set.univ \ BinaryRel.actPt x σ).Infinite } =
      Set.univ := by
    refine Set.eq_univ_of_forall fun x σ hσ ↦ ?_
    obtain ⟨l, _, hlU, rfl⟩ := hσ
    have hmap : (l.map fun p : S × S ↦ transfInvPairRel p.1.1 p.2.1) =
        ((l.map fun q : S × S ↦ (q.1.1, q.2.1)).map fun p ↦ transfInvPairRel p.1 p.2) := by
      rw [List.map_map]
      rfl
    have hl' : ∀ p ∈ l.map (fun q : S × S ↦ (q.1.1, q.2.1)), p.1 ∈ higginsSubmonoid X := by
      intro p hp
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
      exact hSH q.1.2
    have hsingleton_lt : #(↑({x} : Set X)) < #X := by
      rw [Cardinal.mk_singleton]
      exact Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_mk X)
    have hact_lt : #(↑(BinaryRel.actPt x
        ((l.map fun p : S × S ↦ transfInvPairRel p.1.1 p.2.1).prod))) < #X := by
      rw [BinaryRel.actPt_def, hmap]
      exact card_actSet_prod_sigmaLeft_lt_of_higgins hl' hsingleton_lt
    have hc_eq : #(↑(Set.univ \ BinaryRel.actPt x
        ((l.map fun p : S × S ↦ transfInvPairRel p.1.1 p.2.1).prod))) = #X := by
      simpa only [Cardinal.mk_univ] using card_diff_eq_of_lt (B := (Set.univ : Set X))
        (by rw [Cardinal.mk_univ]; exact Cardinal.aleph0_le_mk X)
        (by rw [Cardinal.mk_univ]; exact hact_lt)
    have hinf_sub : Infinite ↑(Set.univ \ BinaryRel.actPt x
        ((l.map fun p : S × S ↦ transfInvPairRel p.1.1 p.2.1).prod)) := by
      rw [← Cardinal.aleph0_le_mk_iff, hc_eq]
      exact Cardinal.aleph0_le_mk X
    exact Set.infinite_coe_iff.mp hinf_sub
  rw [huniv]
  exact Set.infinite_univ

/-- Theorem `\label{thm:w^lnotfg}` (`main.tex:1038-1041`): if $S$ is an $\aleph_0$-transitive
subsemigroup of $\mathcal{H}_X$, then $\omega_S^l$ is not finitely generated and $D_l(S) = \top$. -/
theorem not_isLeftUniversalFG_of_aleph0_transitive_le_higginsSubmonoid {X : Type u} [Infinite X]
    {S : Subsemigroup (Transf X)} (hSH : S ≤ (higginsSubmonoid X).toSubsemigroup)
    (hTr : IsCardTransitive S ℵ₀) :
    ¬ IsLeftUniversalFG S ∧ leftDiameter S = ⊤ := by
  have hnotCG := not_isLeftUniversalCG_of_aleph0_transitive_le_higginsSubmonoid hSH hTr
  have hnotFG : ¬ IsLeftUniversalFG S := fun ⟨W, hfin, hgen⟩ ↦ hnotCG ⟨W, hfin.countable, hgen⟩
  refine ⟨hnotFG, ?_⟩
  by_contra hne
  exact hnotFG (isLeftUniversalFG_of_leftDiameter_lt_top (lt_top_iff_ne_top.mpr hne))

/-- Explicit instantiations of Theorem `\label{thm:w^lnotfg}` (`main.tex:1040`) on
$\mathcal{S}_X$, $\mathcal{F}_X$, $\mathcal{I}\mathit{nj}_X$, $\mathcal{BL}_X^1$,
$\mathcal{S}_X \cup \mathcal{BL}_X$, $\mathcal{H}_X$, and $\mathcal{K}_X$. -/
theorem higgins_family_not_isLeftUniversalFG (X : Type u) [Infinite X] :
    (¬ IsLeftUniversalFG (symSubmonoid X) ∧ leftDiameter (symSubmonoid X) = ⊤) ∧
    (¬ IsLeftUniversalFG (finiteToOneSubmonoid X) ∧ leftDiameter (finiteToOneSubmonoid X) = ⊤) ∧
    (¬ IsLeftUniversalFG (injSubmonoid X) ∧ leftDiameter (injSubmonoid X) = ⊤) ∧
    (¬ IsLeftUniversalFG (baerLeviWithOne X) ∧ leftDiameter (baerLeviWithOne X) = ⊤) ∧
    (¬ IsLeftUniversalFG (symUnionBaerLevi X) ∧ leftDiameter (symUnionBaerLevi X) = ⊤) ∧
    (¬ IsLeftUniversalFG (higginsSubmonoid X) ∧ leftDiameter (higginsSubmonoid X) = ⊤) ∧
    (¬ IsLeftUniversalFG (kSubmonoid X) ∧ leftDiameter (kSubmonoid X) = ⊤) := by
  have haleph : ℵ₀ ≤ #X := Cardinal.aleph0_le_mk X
  have hSym := not_isLeftUniversalFG_of_aleph0_transitive_le_higginsSubmonoid
    (S := (symSubmonoid X).toSubsemigroup)
    (fun _ hα ↦ injSubmonoid_le_higginsSubmonoid X hα.injective)
    (isCardTransitive_iff_forall_le.mp (isCardTransitive_symSubmonoid X) ℵ₀ haleph)
  have hFin := not_isLeftUniversalFG_of_aleph0_transitive_le_higginsSubmonoid
    (finiteToOneSubmonoid_le_higginsSubmonoid X)
    (isCardTransitive_iff_forall_le.mp (isCardTransitive_finiteToOneSubmonoid X) ℵ₀ haleph)
  have hInj := not_isLeftUniversalFG_of_aleph0_transitive_le_higginsSubmonoid
    (injSubmonoid_le_higginsSubmonoid X)
    (isCardTransitive_iff_forall_le.mp (isCardTransitive_injSubmonoid X) ℵ₀ haleph)
  have hBL1 := not_isLeftUniversalFG_of_aleph0_transitive_le_higginsSubmonoid
    (S := (baerLeviWithOne X).toSubsemigroup)
    (by rintro α (rfl | hα); · exact (higginsSubmonoid X).one_mem
        · exact injSubmonoid_le_higginsSubmonoid X hα.1)
    (isCardTransitive_iff_forall_le.mp
      ((isCardTransitive_baerLevi X).mono fun _ hα ↦ Or.inr hα) ℵ₀ haleph)
  have hSymBL := not_isLeftUniversalFG_of_aleph0_transitive_le_higginsSubmonoid
    (S := (symUnionBaerLevi X).toSubsemigroup)
    (by rintro α (⟨g, _, rfl⟩ | hα); · exact injSubmonoid_le_higginsSubmonoid X g.2.injective
        · exact injSubmonoid_le_higginsSubmonoid X hα.1)
    (isCardTransitive_iff_forall_le.mp
      ((isCardTransitive_baerLevi X).mono fun _ hα ↦ Or.inr hα) ℵ₀ haleph)
  have hH := not_isLeftUniversalFG_of_aleph0_transitive_le_higginsSubmonoid
    le_rfl (isCardTransitive_iff_forall_le.mp (isCardTransitive_higginsSubmonoid X) ℵ₀ haleph)
  have hK := not_isLeftUniversalFG_of_aleph0_transitive_le_higginsSubmonoid
    (S := (kSubmonoid X).toSubsemigroup)
    (fun _ hα ↦ hα.1) (isCardTransitive_iff_forall_le.mp (isCardTransitive_kSubmonoid X) ℵ₀ haleph)
  exact ⟨hSym, hFin, hInj, hBL1, hSymBL, hH, hK⟩

/-- For $\aleph_0 \le q < |X|$, $\omega_{\mathcal{DBL}_{X,q}}^l$ is neither countably nor finitely
generated, and $D_l(\mathcal{DBL}_{X,q}) = \top$ (`\label{thm:w^lnotfg}`, `main.tex:1040`). -/
theorem dualBaerLeviSubsemigroup_not_isLeftUniversalFG_of_lt (X : Type u) [Infinite X]
    (q : Cardinal.{u}) (hq_inf : ℵ₀ ≤ q) (hq_lt : q < #X) :
    ¬ IsLeftUniversalCG (dualBaerLeviSubsemigroup X q hq_inf) ∧
      ¬ IsLeftUniversalFG (dualBaerLeviSubsemigroup X q hq_inf) ∧
      leftDiameter (dualBaerLeviSubsemigroup X q hq_inf) = ⊤ := by
  have hSH := dualBaerLeviSubsemigroup_le_higginsSubmonoid X q hq_inf hq_lt
  have hTr := isCardTransitive_iff_forall_le.mp
    (isCardTransitive_dualBaerLeviSubsemigroup X q hq_inf hq_lt.le) ℵ₀ (Cardinal.aleph0_le_mk X)
  exact ⟨not_isLeftUniversalCG_of_aleph0_transitive_le_higginsSubmonoid hSH hTr,
    not_isLeftUniversalFG_of_aleph0_transitive_le_higginsSubmonoid hSH hTr⟩

/-- Remark (2) (`main.tex:1056`): for any uncountable subsemigroup $S \le \mathcal{I}\mathit{nj}_X$,
$\omega_S^l$ is neither countably nor finitely generated, and $D_l(S) = \top$. -/
theorem not_isLeftUniversalCG_of_uncountable_le_injSubmonoid {X : Type u}
    {S : Subsemigroup (Transf X)} (hInj : S ≤ (injSubmonoid X).toSubsemigroup)
    (huncnt : ¬ Countable S) :
    ¬ IsLeftUniversalCG S ∧ ¬ IsLeftUniversalFG S ∧ leftDiameter S = ⊤ := by
  have hR : IsRStarSimple S := isRStarSimple_of_le_injSubmonoid hInj
  have hnotCG : ¬ IsLeftUniversalCG S :=
    mt (countable_iff_isLeftUniversalCG_of_isRStarSimple hR).mpr huncnt
  have hnotFG : ¬ IsLeftUniversalFG S := fun ⟨W, hfin, hgen⟩ ↦ hnotCG ⟨W, hfin.countable, hgen⟩
  refine ⟨hnotCG, hnotFG, ?_⟩
  by_contra hne
  exact hnotFG (isLeftUniversalFG_of_leftDiameter_lt_top (lt_top_iff_ne_top.mpr hne))

/-! ### Section 4, Part 3: $(\widetilde{\alpha}, \widetilde{\beta}, k)$-Inducing Sequences and
$\mathcal{DBL}_X$ -/

/-- An $(\widetilde{\alpha}, \widetilde{\beta}, k)$-inducing sequence from $\theta$ to $\varphi$ in
a subsemigroup $S \le \mathcal{T}_X$ (`Definition`, `main.tex:1068-1070`). -/
def HasLeftInducingSeq {X : Type u} [Infinite X] (S : Subsemigroup (Transf X)) (k : ℕ)
    (θ φ : S) : Prop :=
  ∃ ψ : Fin (k + 1) → S, ψ 0 = θ ∧ ψ (Fin.last k) = φ ∧
    ∀ i : Fin k, tildeGamma (ψ i.castSucc).1 (ψ i.succ).1 ∈ S

/-- Forward-oriented $(\widetilde{\alpha}, \widetilde{\beta})$-sequence $\theta = \gamma_1
\widetilde{\alpha},\, \gamma_1\widetilde{\beta} = \gamma_2\widetilde{\alpha},\, \dots,\,
\gamma_k\widetilde{\beta} = \varphi$ with $\gamma_i \in S$ (`\label{lem:inducing,left}`,
`main.tex:1079-1080`). -/
inductive StrictTildeLeftSeq {X : Type u} [Infinite X] (S : Subsemigroup (Transf X))
    (ha : tildeAlpha X ∈ S) (hb : tildeBeta X ∈ S) : ℕ → S → S → Prop where
  | refl (θ : S) : StrictTildeLeftSeq S ha hb 0 θ θ
  | step {k : ℕ} {θ ψ φ : S} (γ : S) :
      γ * (⟨tildeAlpha X, ha⟩ : S) = θ →
      γ * (⟨tildeBeta X, hb⟩ : S) = ψ →
      StrictTildeLeftSeq S ha hb k ψ φ →
      StrictTildeLeftSeq S ha hb (k + 1) θ φ

/-- Every `StrictTildeLeftSeq` of length `k` is an `LSeq` for
`{(⟨tildeAlpha X, ha⟩, ⟨tildeBeta X, hb⟩)}` of length `k`. -/
theorem StrictTildeLeftSeq.toLSeq {X : Type u} [Infinite X] {S : Subsemigroup (Transf X)}
    {ha : tildeAlpha X ∈ S} {hb : tildeBeta X ∈ S} {k : ℕ} {θ φ : S}
    (h : StrictTildeLeftSeq S ha hb k θ φ) :
    LSeq {((⟨tildeAlpha X, ha⟩ : S), (⟨tildeBeta X, hb⟩ : S))} k θ φ := by
  induction h with
  | refl _ => exact LSeq.refl _
  | step γ h1 h2 _ ih =>
    exact LSeq.step (lSeqStep_iff.mpr ⟨⟨tildeAlpha X, ha⟩, ⟨tildeBeta X, hb⟩, WithOne.coe γ,
      Or.inl rfl, h1, h2⟩) ih

/-- Lemma `\label{lem:inducing,left}` (`main.tex:1075-1081`): every
$(\widetilde{\alpha}, \widetilde{\beta}, k)$-inducing sequence in $S$ yields a forward-oriented
$(\widetilde{\alpha}, \widetilde{\beta})$-sequence of length $k$ in $S$. -/
theorem strictTildeLeftSeq_of_hasLeftInducingSeq {X : Type u} [Infinite X]
    {S : Subsemigroup (Transf X)} (ha : tildeAlpha X ∈ S) (hb : tildeBeta X ∈ S)
    {k : ℕ} {θ φ : S} (h : HasLeftInducingSeq S k θ φ) :
    StrictTildeLeftSeq S ha hb k θ φ := by
  induction k generalizing θ with
  | zero =>
    obtain ⟨ψ, h0, hlast, _⟩ := h
    have heq : θ = φ := h0.symm.trans hlast
    exact heq ▸ StrictTildeLeftSeq.refl θ
  | succ m ih =>
    obtain ⟨ψ, h0, hlast, hstep⟩ := h
    have hγS : tildeGamma θ.1 (ψ 1).1 ∈ S := by
      have h0' := hstep 0
      have hcast : ψ (0 : Fin (m + 1)).castSucc = θ := h0
      rwa [hcast] at h0'
    let γ : S := ⟨tildeGamma θ.1 (ψ 1).1, hγS⟩
    have htail : HasLeftInducingSeq S m (ψ 1) φ :=
      ⟨fun j ↦ ψ j.succ, rfl, by simpa [Fin.succ_last] using hlast, fun j ↦ by
        have hj := hstep j.succ
        have hc : (j.succ).castSucc = j.castSucc.succ := by ext; simp [Fin.val_castSucc]
        rwa [hc] at hj⟩
    exact StrictTildeLeftSeq.step γ
      (Subtype.ext (tildeGamma_mul_tildeAlpha θ.1 (ψ 1).1))
      (Subtype.ext (tildeGamma_mul_tildeBeta θ.1 (ψ 1).1))
      (ih htail)

/-- Proposition `\label{prop:leftdiameter}` (`main.tex:1091-1098`): if $\widetilde{\alpha},
\widetilde{\beta} \in S$ and every pair $\theta, \varphi \in S$ admits an
$(\widetilde{\alpha}, \widetilde{\beta}, k)$-inducing sequence for some $k \le n$, then
$\{(\widetilde{\alpha}, \widetilde{\beta})\}$ generates $\omega_S^l$ and $D_l(S) \le n$. -/
theorem isLeftUniversalGen_and_diameter_le_of_inducing {X : Type u} [Infinite X]
    {S : Subsemigroup (Transf X)} (ha : tildeAlpha X ∈ S) (hb : tildeBeta X ∈ S) {n : ℕ}
    (hind : ∀ θ φ : S, ∃ k ≤ n, HasLeftInducingSeq S k θ φ) :
    IsLeftUniversalGen S {((⟨tildeAlpha X, ha⟩ : S), (⟨tildeBeta X, hb⟩ : S))} ∧
      leftDiameter S ≤ (n : ℕ∞) := by
  refine isLeftUniversalGen_and_diameter_le_of_pair fun θ φ ↦ ?_
  obtain ⟨k, hkn, hk⟩ := hind θ φ
  exact ⟨k, hkn, (strictTildeLeftSeq_of_hasLeftInducingSeq ha hb hk).toLSeq⟩

/-- The $n = 1$ clause of Proposition `\label{prop:leftdiameter}` (`main.tex:1097-1098`). -/
theorem isDiagonalLeftGen_of_tildeGamma_mem {X : Type u} [Infinite X]
    {S : Subsemigroup (Transf X)} (ha : tildeAlpha X ∈ S) (hb : tildeBeta X ∈ S)
    (hγ : ∀ θ φ : S, tildeGamma θ.1 φ.1 ∈ S) :
    IsDiagonalLeftGen S {((⟨tildeAlpha X, ha⟩ : S), (⟨tildeBeta X, hb⟩ : S))} ∧
      IsDiagonalLeftMonogenic S ∧
      leftDiameter S = 1 := by
  have : Nontrivial S :=
    ⟨⟨⟨tildeAlpha X, ha⟩, ⟨tildeBeta X, hb⟩, fun heq ↦ by
      obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
      let u := (tildeNu X).symm (x₀, x₁)
      have h1 : (tildeAlpha X).toFn u = x₀ := by simp [u]
      have h2 : (tildeBeta X).toFn u = x₁ := by simp [u]
      have hx := congrFun (congrArg (Transf.toFn ∘ Subtype.val) heq) u
      exact hne (h1.symm.trans (hx.trans h2))⟩⟩
  have hgen : IsDiagonalLeftGen S {((⟨tildeAlpha X, ha⟩ : S), (⟨tildeBeta X, hb⟩ : S))} :=
    fun θ φ ↦ ⟨⟨tildeAlpha X, ha⟩, ⟨tildeBeta X, hb⟩, rfl, WithOne.coe ⟨tildeGamma θ.1 φ.1, hγ θ φ⟩,
      Subtype.ext (tildeGamma_mul_tildeAlpha θ.1 φ.1),
      Subtype.ext (tildeGamma_mul_tildeBeta θ.1 φ.1)⟩
  have hmono : IsDiagonalLeftMonogenic S := ⟨⟨tildeAlpha X, ha⟩, ⟨tildeBeta X, hb⟩, hgen⟩
  exact ⟨hgen, hmono, leftDiameter_eq_one_of_isDiagonalLeftMonogenic hmono⟩

/-- Theorem (`main.tex:1102-1104`): the semigroup $\mathcal{T}_X \setminus \mathcal{I}\mathit{nj}_X$
has finitely generated universal left congruence (generated by $(\widetilde{\alpha},
\widetilde{\beta})$) and left diameter `2`. -/
theorem leftDiameter_nonInjSubsemigroup (X : Type u) [Infinite X] :
    let ha : tildeAlpha X ∈ nonInjSubsemigroup X := fun hinj ↦ by
      obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
      have h1 : (tildeAlpha X).toFn ((tildeNu X).symm (x₀, x₀)) = x₀ := by simp
      have h2 : (tildeAlpha X).toFn ((tildeNu X).symm (x₀, x₁)) = x₀ := by simp
      exact hne (Prod.mk.inj ((tildeNu X).symm.injective (hinj (h1.trans h2.symm)))).2
    let hb : tildeBeta X ∈ nonInjSubsemigroup X := fun hinj ↦ by
      obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
      have h1 : (tildeBeta X).toFn ((tildeNu X).symm (x₀, x₀)) = x₀ := by simp
      have h2 : (tildeBeta X).toFn ((tildeNu X).symm (x₁, x₀)) = x₀ := by simp
      exact hne (Prod.mk.inj ((tildeNu X).symm.injective (hinj (h1.trans h2.symm)))).1
    IsLeftUniversalGen (nonInjSubsemigroup X) {(⟨tildeAlpha X, ha⟩, ⟨tildeBeta X, hb⟩)} ∧
      IsLeftUniversalFG (nonInjSubsemigroup X) ∧
      leftDiameter (nonInjSubsemigroup X) = 2 := by
  intro ha hb
  let S := nonInjSubsemigroup X
  have : Nontrivial S :=
    (isCardTransitive_nonInjSubsemigroup X |>.isFinitelyTransitive
      (Cardinal.aleph0_le_mk X)).nontrivial
  obtain ⟨x₀, x₁, hne₀₁⟩ := exists_pair_ne X
  let cx : S := ⟨Transf.const x₀, fun hinj ↦ hne₀₁ (hinj rfl)⟩
  have hind : ∀ θ φ : S, ∃ k ≤ 2, HasLeftInducingSeq S k θ φ := fun θ φ ↦ by
    have hγ₁ : tildeGamma θ.1 cx.1 ∈ S := fun hinj ↦ θ.2 fun u v huv ↦
      (tildeGamma_injective_iff θ.1 cx.1).mp hinj u v huv rfl
    have hγ₂ : tildeGamma cx.1 φ.1 ∈ S := fun hinj ↦ φ.2 fun u v huv ↦
      (tildeGamma_injective_iff cx.1 φ.1).mp hinj u v rfl huv
    let seq3 : Fin 3 → S
      | ⟨0, _⟩ => θ
      | ⟨1, _⟩ => cx
      | ⟨2, _⟩ => φ
    refine ⟨2, le_rfl, seq3, rfl, rfl, fun i ↦ ?_⟩
    fin_cases i
    · exact hγ₁
    · exact hγ₂
  obtain ⟨hgen, hle2⟩ := isLeftUniversalGen_and_diameter_le_of_inducing ha hb hind
  have hFG : IsLeftUniversalFG S := ⟨_, Set.finite_singleton _, hgen⟩
  have hge1 : (1 : ℕ∞) ≤ leftDiameter S := one_le_leftDiameter
  have hne1 : leftDiameter S ≠ 1 :=
    mt isDiagonalLeftFG_iff_leftDiameter_eq_one.mpr
      (not_isDiagonalActsFG_nonInjSubsemigroup X).2
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (hle2.trans_lt (ENat.natCast_lt_top 2)).ne
  rw [← hd] at hge1 hle2 hne1 ⊢
  have hd1 : 1 ≤ d := by exact_mod_cast hge1
  have hd2 : d ≤ 2 := by exact_mod_cast hle2
  have hdne : d ≠ 1 := fun h ↦ hne1 (by simp [h])
  have hdeq : d = 2 := by omega
  exact ⟨hgen, hFG, by simp [hdeq]⟩

/-! ### $\mathcal{DBL}$-Partitions, Lemma `\label{lem:DBL}`, and Theorem `\label{thm:DBL}` -/

/-- A family `P : I → Set X` is a $\mathcal{DBL}$-partition of `Y ⊆ X` indexed by `I` (`|I| = |Y|`)
if its blocks are pairwise disjoint, cover `Y`, and each block has cardinality `#Y`
(`main.tex:1115`). -/
def IsDBLPartition {X : Type u} (Y : Set X) (P : X → Set X) : Prop :=
  (∀ i j : X, i ≠ j → Disjoint (P i) (P j)) ∧
    (⋃ i : X, P i) = Y ∧
    ∀ i : X, #(P i) = #Y

/-- Lemma `\label{lem:DBL}` (`main.tex:1119-1121`): for any two $\mathcal{DBL}$-partitions
`{A x : x ∈ X}` and `{B x : x ∈ X}` of `X`, there exists a third $\mathcal{DBL}$-partition
`{C x : x ∈ X}` of `X` such that for every `x ∈ X`, `{A x ∩ C y : y ∈ X}` is a
$\mathcal{DBL}$-partition of `A x` and `{B x ∩ C y : y ∈ X}` is a $\mathcal{DBL}$-partition of
`B x`. -/
theorem exists_dblPartition_refining_pair {X : Type u} [Infinite X] {A B : X → Set X}
    (hA : IsDBLPartition Set.univ A) (hB : IsDBLPartition Set.univ B) :
    ∃ C : X → Set X,
      IsDBLPartition Set.univ C ∧
      (∀ x : X, IsDBLPartition (A x) (fun y ↦ A x ∩ C y)) ∧
      (∀ x : X, IsDBLPartition (B x) (fun y ↦ B x ∩ C y)) := by
  have hA_card : ∀ a : X, #(A a) = #X := fun a ↦ (hA.2.2 a).trans Cardinal.mk_univ
  have hB_card : ∀ b : X, #(B b) = #X := fun b ↦ (hB.2.2 b).trans Cardinal.mk_univ
  obtain ⟨linX, wfX, hord⟩ := Cardinal.exists_ord_eq_type_lt X
  let T : Type u := (X × X × X) ⊕ (X × X × X)
  have hT_card : #T = #X := by
    simp only [T, Cardinal.mk_sum, Cardinal.mk_prod, Cardinal.lift_id,
      Cardinal.mul_eq_self (Cardinal.aleph0_le_mk X),
      Cardinal.add_eq_self (Cardinal.aleph0_le_mk X)]
  have tOf : X ≃ T := Classical.choice (Cardinal.eq.mp hT_card.symm)
  let targetSet : T → Set X := fun t ↦
    match t with
    | Sum.inl (a, _, _) => A a
    | Sum.inr (b, _, _) => B b
  have htarget_card : ∀ t : T, #(targetSet t) = #X := fun t ↦ by
    cases t with
    | inl p => exact hA_card p.1
    | inr p => exact hB_card p.1
  let coordC : T → X := fun t ↦
    match t with
    | Sum.inl (_, _, c) => c
    | Sum.inr (_, _, c) => c
  classical
  have hstep_ne : ∀ (lam : X) (prev : ∀ mu : X, linX.lt mu lam → X),
      (targetSet (tOf lam) \
        Set.range (fun m : { mu : X // linX.lt mu lam } ↦ prev m.1 m.2)).Nonempty := by
    intro lam prev
    let Y : Set X := Set.range fun m : { mu : X // linX.lt mu lam } ↦ prev m.1 m.2
    have hIio_lt : #({ mu : X // linX.lt mu lam }) < #X :=
      @Cardinal.mk_Iio_lt X linX wfX lam hord
    have hY_lt : #Y < #X :=
      (Cardinal.mk_le_of_surjective Set.rangeFactorization_surjective).trans_lt hIio_lt
    have htc := htarget_card (tOf lam)
    have hdiff := (card_diff_eq_of_lt (htc ▸ Cardinal.aleph0_le_mk X) (htc.symm ▸ hY_lt)).trans htc
    rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hdiff]
    exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk X)).ne'
  let stepFn : ∀ (lam : X), (∀ mu : X, linX.lt mu lam → X) → X :=
    fun lam prev ↦ Classical.choose (hstep_ne lam prev)
  let xSeq : X → X := wfX.fix stepFn
  have hx_mem : ∀ lam : X, xSeq lam ∈ targetSet (tOf lam) := fun lam ↦ by
    have hfix := wfX.fix_eq stepFn lam
    dsimp only [xSeq]
    rw [hfix]
    exact (Classical.choose_spec (hstep_ne lam fun y _ ↦ wfX.fix stepFn y)).1
  have hx_lt_ne : ∀ mu lam : X, linX.lt mu lam → xSeq mu ≠ xSeq lam := fun mu lam hlt heq ↦ by
    have hfix := wfX.fix_eq stepFn lam
    have hnot := (Classical.choose_spec (hstep_ne lam fun y _ ↦ wfX.fix stepFn y)).2
    apply hnot
    refine ⟨⟨mu, hlt⟩, ?_⟩
    dsimp only [xSeq] at heq
    rw [hfix] at heq
    exact heq
  have hx_inj : Function.Injective xSeq := fun u v huv ↦ by
    rcases @lt_trichotomy X linX u v with hlt | heq | hgt
    · exact absurd huv (hx_lt_ne u v hlt)
    · exact heq
    · exact absurd huv.symm (hx_lt_ne v u hgt)
  obtain ⟨c₀⟩ := (inferInstance : Nonempty X)
  let BaseC : X → Set X := fun c ↦ xSeq '' { mu : X | coordC (tOf mu) = c }
  let C : X → Set X := fun c ↦
    if c = c₀ then BaseC c ∪ (Set.univ \ Set.range xSeq) else BaseC c
  have hBase_sub : ∀ c : X, BaseC c ⊆ C c := fun c ↦ by
    dsimp only [C]
    split_ifs
    · exact Set.subset_union_left
    · exact le_rfl
  have hC_disj : ∀ c₁ c₂ : X, c₁ ≠ c₂ → Disjoint (C c₁) (C c₂) := by
    intro c₁ c₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have hBase_disj : ∀ u ∈ BaseC c₁, u ∉ BaseC c₂ := by
      rintro _ ⟨mu₁, hmu₁, rfl⟩ ⟨mu₂, hmu₂, hseq⟩
      obtain rfl := hx_inj hseq
      exact hne (hmu₁.symm.trans hmu₂)
    dsimp only [C] at hz₁ hz₂
    by_cases hc₁ : c₁ = c₀
    · subst hc₁
      simp only [↓reduceIte] at hz₁
      simp only [hne.symm, ↓reduceIte] at hz₂
      rcases hz₁ with hzB₁ | hzr
      · exact hBase_disj z hzB₁ hz₂
      · obtain ⟨mu₂, _, rfl⟩ := hz₂
        exact hzr.2 ⟨mu₂, rfl⟩
    · simp only [hc₁, ↓reduceIte] at hz₁
      by_cases hc₂ : c₂ = c₀
      · subst hc₂
        simp only [↓reduceIte] at hz₂
        rcases hz₂ with hzB₂ | hzr
        · exact hBase_disj z hz₁ hzB₂
        · obtain ⟨mu₁, _, rfl⟩ := hz₁
          exact hzr.2 ⟨mu₁, rfl⟩
      · simp only [hc₂, ↓reduceIte] at hz₂
        exact hBase_disj z hz₁ hz₂
  have hC_union : (⋃ c : X, C c) = Set.univ := by
    refine Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.mpr ?_
    by_cases hzr : z ∈ Set.range xSeq
    · obtain ⟨mu, rfl⟩ := hzr
      exact ⟨coordC (tOf mu), hBase_sub _ ⟨mu, rfl, rfl⟩⟩
    · refine ⟨c₀, ?_⟩
      dsimp only [C]
      simp only [↓reduceIte]
      exact Or.inr ⟨Set.mem_univ z, hzr⟩
  have hAC_card : ∀ a c : X, #(↑(A a ∩ C c)) = #X := fun a c ↦ by
    apply le_antisymm
    · exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
    · refine Cardinal.mk_le_of_injective
        (f := fun b : X ↦ (⟨xSeq (tOf.symm (Sum.inl (a, b, c))), ?_⟩ : ↑(A a ∩ C c))) ?_
      · refine ⟨?_, hBase_sub c ⟨tOf.symm (Sum.inl (a, b, c)), ?_, rfl⟩⟩
        · have hm := hx_mem (tOf.symm (Sum.inl (a, b, c)))
          simpa [targetSet] using hm
        · simp [coordC]
      · intro b₁ b₂ hb
        have heq := tOf.symm.injective (hx_inj (congrArg Subtype.val hb))
        exact (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj heq)).2).1
  have hBC_card : ∀ b c : X, #(↑(B b ∩ C c)) = #X := fun b c ↦ by
    apply le_antisymm
    · exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
    · refine Cardinal.mk_le_of_injective
        (f := fun a : X ↦ (⟨xSeq (tOf.symm (Sum.inr (b, a, c))), ?_⟩ : ↑(B b ∩ C c))) ?_
      · refine ⟨?_, hBase_sub c ⟨tOf.symm (Sum.inr (b, a, c)), ?_, rfl⟩⟩
        · have hm := hx_mem (tOf.symm (Sum.inr (b, a, c)))
          simpa [targetSet] using hm
        · simp [coordC]
      · intro a₁ a₂ ha
        have heq := tOf.symm.injective (hx_inj (congrArg Subtype.val ha))
        exact (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj heq)).2).1
  have hC_card : ∀ c : X, #(C c) = #(↑(Set.univ : Set X)) := fun c ↦ by
    rw [Cardinal.mk_univ]
    exact le_antisymm
      ((Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ)
      ((hAC_card c₀ c).symm.trans_le (Cardinal.mk_subtype_mono Set.inter_subset_right))
  refine ⟨C, ⟨hC_disj, hC_union, hC_card⟩, fun x ↦ ?_, fun x ↦ ?_⟩
  · refine ⟨fun y₁ y₂ hne ↦ (hC_disj y₁ y₂ hne).mono Set.inter_subset_right Set.inter_subset_right,
      ?_, fun y ↦ (hAC_card x y).trans (hA_card x).symm⟩
    rw [← Set.inter_iUnion, hC_union, Set.inter_univ]
  · refine ⟨fun y₁ y₂ hne ↦ (hC_disj y₁ y₂ hne).mono Set.inter_subset_right Set.inter_subset_right,
      ?_, fun y ↦ (hBC_card x y).trans (hB_card x).symm⟩
    rw [← Set.inter_iUnion, hC_union, Set.inter_univ]

/-- Theorem `\label{thm:DBL}` (`main.tex:1140-1142`): the dual Baer–Levi semigroup
$\mathcal{DBL}_X$ has finitely generated universal left congruence (generated by
$(\widetilde{\alpha}, \widetilde{\beta})$) and left diameter `2`. -/
theorem leftDiameter_dualBaerLevi (X : Type u) [Infinite X] :
    IsLeftUniversalGen (dualBaerLevi X)
      {(⟨tildeAlpha X, tildeAlpha_mem_dualBaerLevi X⟩,
        ⟨tildeBeta X, tildeBeta_mem_dualBaerLevi X⟩)} ∧
      IsLeftUniversalFG (dualBaerLevi X) ∧
      leftDiameter (dualBaerLevi X) = 2 := by
  let S := dualBaerLevi X
  let ha := tildeAlpha_mem_dualBaerLevi X
  let hb := tildeBeta_mem_dualBaerLevi X
  have : Nontrivial S :=
    (isCardTransitive_dualBaerLevi X |>.isFinitelyTransitive
      (Cardinal.aleph0_le_mk X)).nontrivial
  have hfib_dbl : ∀ ψ : S, IsDBLPartition Set.univ ψ.1.fiber := fun ψ ↦
    ⟨fun i j hne ↦ Set.disjoint_left.mpr fun _ hi hj ↦ hne (hi.symm.trans hj),
     Set.eq_univ_of_forall fun u ↦ Set.mem_iUnion.mpr ⟨ψ.1.toFn u, rfl⟩,
     fun i ↦ (ψ.2.2 i).trans Cardinal.mk_univ.symm⟩
  have hind : ∀ θ φ : S, ∃ k ≤ 2, HasLeftInducingSeq S k θ φ := fun θ φ ↦ by
    obtain ⟨C, hC, hAC, hBC⟩ :=
      exists_dblPartition_refining_pair (hfib_dbl θ) (hfib_dbl φ)
    classical
    have hexC : ∀ u : X, ∃ y : X, u ∈ C y := fun u ↦
      Set.mem_iUnion.mp (hC.2.1.symm ▸ Set.mem_univ u)
    let lam : Transf X := Transf.ofFn fun u ↦ Classical.choose (hexC u)
    have hlam_fib : ∀ y : X, lam.fiber y = C y := fun y ↦ by
      ext u
      simp only [Transf.mem_fiber_iff, lam, Transf.toFn_ofFn]
      exact ⟨fun h ↦ h ▸ Classical.choose_spec (hexC u), fun huCy ↦ by
        by_contra hne
        exact Set.disjoint_left.mp (hC.1 _ y hne) (Classical.choose_spec (hexC u)) huCy⟩
    have hlam_card : ∀ y : X, #(↑(lam.fiber y)) = #X := fun y ↦ by
      rw [hlam_fib y]
      exact (hC.2.2 y).trans Cardinal.mk_univ
    have hlam_surj : Function.Surjective lam.toFn := fun y ↦ by
      have hne : (lam.fiber y).Nonempty := by
        rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hlam_card y]
        exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk X)).ne'
      obtain ⟨u, hu⟩ := hne
      exact ⟨u, hu⟩
    let lamS : S := ⟨lam, hlam_surj, hlam_card⟩
    have hγ₁_fib : ∀ z : X, (tildeGamma θ.1 lam).fiber z =
        θ.1.fiber ((tildeAlpha X).toFn z) ∩ C ((tildeBeta X).toFn z) := fun z ↦ by
      ext u
      rw [← hlam_fib ((tildeBeta X).toFn z)]
      simp only [Transf.mem_fiber_iff, toFn_tildeGamma, toFn_tildeAlpha, toFn_tildeBeta,
        Set.mem_inter_iff]
      constructor
      · intro h
        have hp := (congrArg (tildeNu X) h).symm
        rw [Equiv.apply_symm_apply] at hp
        exact ⟨(Prod.mk.inj hp).1.symm, (Prod.mk.inj hp).2.symm⟩
      · rintro ⟨h1, h2⟩
        have hp : (θ.1.toFn u, lam.toFn u) = tildeNu X z := Prod.ext h1 h2
        rw [hp, Equiv.symm_apply_apply]
    have hγ₁_card : ∀ z : X, #(↑((tildeGamma θ.1 lam).fiber z)) = #X := fun z ↦ by
      rw [hγ₁_fib z]
      exact ((hAC ((tildeAlpha X).toFn z)).2.2 ((tildeBeta X).toFn z)).trans (θ.2.2 _)
    have hγ₁_surj : Function.Surjective (tildeGamma θ.1 lam).toFn := fun z ↦ by
      have hne : ((tildeGamma θ.1 lam).fiber z).Nonempty := by
        rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hγ₁_card z]
        exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk X)).ne'
      obtain ⟨u, hu⟩ := hne
      exact ⟨u, hu⟩
    have hγ₂_fib : ∀ z : X, (tildeGamma lam φ.1).fiber z =
        φ.1.fiber ((tildeBeta X).toFn z) ∩ C ((tildeAlpha X).toFn z) := fun z ↦ by
      ext u
      rw [← hlam_fib ((tildeAlpha X).toFn z)]
      simp only [Transf.mem_fiber_iff, toFn_tildeGamma, toFn_tildeAlpha, toFn_tildeBeta,
        Set.mem_inter_iff]
      constructor
      · intro h
        have hp := (congrArg (tildeNu X) h).symm
        rw [Equiv.apply_symm_apply] at hp
        exact ⟨(Prod.mk.inj hp).2.symm, (Prod.mk.inj hp).1.symm⟩
      · rintro ⟨h2, h1⟩
        have hp : (lam.toFn u, φ.1.toFn u) = tildeNu X z := Prod.ext h1 h2
        rw [hp, Equiv.symm_apply_apply]
    have hγ₂_card : ∀ z : X, #(↑((tildeGamma lam φ.1).fiber z)) = #X := fun z ↦ by
      rw [hγ₂_fib z]
      exact ((hBC ((tildeBeta X).toFn z)).2.2 ((tildeAlpha X).toFn z)).trans (φ.2.2 _)
    have hγ₂_surj : Function.Surjective (tildeGamma lam φ.1).toFn := fun z ↦ by
      have hne : ((tildeGamma lam φ.1).fiber z).Nonempty := by
        rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hγ₂_card z]
        exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk X)).ne'
      obtain ⟨u, hu⟩ := hne
      exact ⟨u, hu⟩
    let seq3 : Fin 3 → S
      | ⟨0, _⟩ => θ
      | ⟨1, _⟩ => lamS
      | ⟨2, _⟩ => φ
    refine ⟨2, le_rfl, seq3, rfl, rfl, fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨hγ₁_surj, hγ₁_card⟩
    · exact ⟨hγ₂_surj, hγ₂_card⟩
  obtain ⟨hgen, hle2⟩ := isLeftUniversalGen_and_diameter_le_of_inducing ha hb hind
  have hFG : IsLeftUniversalFG S := ⟨_, Set.finite_singleton _, hgen⟩
  have hinfS : Infinite S := by
    by_contra hfin
    exact not_countable_dualBaerLeviSubsemigroup X (#X) (Cardinal.aleph0_le_mk X) le_rfl
      (@Finite.to_countable _ (not_infinite_iff_finite.mp hfin))
  have hge1 : (1 : ℕ∞) ≤ leftDiameter S := one_le_leftDiameter
  have hne1 : leftDiameter S ≠ 1 :=
    mt isDiagonalLeftFG_iff_leftDiameter_eq_one.mpr
      (not_isDiagonalActsFG_of_infinite_le_surjSubmonoid (S := S) fun _ hα ↦ hα.1).2
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (hle2.trans_lt (ENat.natCast_lt_top 2)).ne
  rw [← hd] at hge1 hle2 hne1 ⊢
  have hd1 : 1 ≤ d := by exact_mod_cast hge1
  have hd2 : d ≤ 2 := by exact_mod_cast hle2
  have hdne : d ≠ 1 := fun h ↦ hne1 (by simp [h])
  have hdeq : d = 2 := by omega
  exact ⟨hgen, hFG, by simp [hdeq]⟩

/-- Monotonicity of `StrictTildeLeftSeq` along an inclusion $K \le S$ of subsemigroups of
$\mathcal{T}_X$. -/
theorem StrictTildeLeftSeq.mono {X : Type u} [Infinite X] {K S : Subsemigroup (Transf X)}
    (hKS : K ≤ S) {haK : tildeAlpha X ∈ K} {hbK : tildeBeta X ∈ K} {k : ℕ} {θ φ : K}
    (h : StrictTildeLeftSeq K haK hbK k θ φ) :
    StrictTildeLeftSeq S (hKS haK) (hKS hbK) k ⟨θ.1, hKS θ.2⟩ ⟨φ.1, hKS φ.2⟩ := by
  induction h with
  | refl x => exact StrictTildeLeftSeq.refl ⟨x.1, hKS x.2⟩
  | @step _ θ' ψ' _ γ haγ hbγ _ ih =>
    exact StrictTildeLeftSeq.step ⟨γ.1, hKS γ.2⟩
      (Subtype.ext (show γ.1 * tildeAlpha X = θ'.1 from congrArg Subtype.val haγ))
      (Subtype.ext (show γ.1 * tildeBeta X = ψ'.1 from congrArg Subtype.val hbγ)) ih

/-- Explicit length-`2` $(\widetilde{\alpha}, \widetilde{\beta})$-sequence between any two elements
of $\mathcal{DBL}_X$ (`\label{thm:DBL}`, `main.tex:1144-1161`). -/
theorem exists_strictTildeLeftSeq_two_dualBaerLevi {X : Type u} [Infinite X]
    (θ φ : dualBaerLevi X) :
    StrictTildeLeftSeq (dualBaerLevi X)
      (tildeAlpha_mem_dualBaerLevi X) (tildeBeta_mem_dualBaerLevi X) 2 θ φ := by
  have hfib : ∀ ψ : dualBaerLevi X, IsDBLPartition Set.univ ψ.1.fiber := fun ψ ↦
    ⟨fun i j hne ↦ Set.disjoint_left.mpr fun _ hi hj ↦ hne (hi.symm.trans hj),
     Set.eq_univ_of_forall fun u ↦ Set.mem_iUnion.mpr ⟨ψ.1.toFn u, rfl⟩,
     fun i ↦ (ψ.2.2 i).trans Cardinal.mk_univ.symm⟩
  obtain ⟨C, hC, hAC, hBC⟩ := exists_dblPartition_refining_pair (hfib θ) (hfib φ)
  classical
  have hexC : ∀ u : X, ∃ y : X, u ∈ C y := fun u ↦
    Set.mem_iUnion.mp (hC.2.1.symm ▸ Set.mem_univ u)
  let lam : Transf X := Transf.ofFn fun u ↦ Classical.choose (hexC u)
  have hlam_fib : ∀ y : X, lam.fiber y = C y := fun y ↦ by
    ext u
    simp only [Transf.mem_fiber_iff, lam, Transf.toFn_ofFn]
    exact ⟨fun h ↦ h ▸ Classical.choose_spec (hexC u), fun huCy ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hC.1 _ y hne) (Classical.choose_spec (hexC u)) huCy⟩
  have hlam_card : ∀ y : X, #(↑(lam.fiber y)) = #X := fun y ↦
    (hlam_fib y).symm ▸ (hC.2.2 y).trans Cardinal.mk_univ
  have hlam_surj : Function.Surjective lam.toFn := fun y ↦ by
    have hne : (lam.fiber y).Nonempty := by
      rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hlam_card y]
      exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk X)).ne'
    obtain ⟨u, hu⟩ := hne
    exact ⟨u, hu⟩
  have hγ₁_card : ∀ z : X, #(↑((tildeGamma θ.1 lam).fiber z)) = #X := fun z ↦ by
    have hfib₁ : (tildeGamma θ.1 lam).fiber z =
        θ.1.fiber ((tildeAlpha X).toFn z) ∩ C ((tildeBeta X).toFn z) := by
      ext u
      rw [← hlam_fib ((tildeBeta X).toFn z)]
      simp only [Transf.mem_fiber_iff, toFn_tildeGamma, toFn_tildeAlpha, toFn_tildeBeta,
        Set.mem_inter_iff]
      exact ⟨fun h ↦ by
          have hp := (congrArg (tildeNu X) h).symm
          rw [Equiv.apply_symm_apply] at hp
          exact ⟨(Prod.mk.inj hp).1.symm, (Prod.mk.inj hp).2.symm⟩,
        fun ⟨h1, h2⟩ ↦ by
          have hp : (θ.1.toFn u, lam.toFn u) = tildeNu X z := Prod.ext h1 h2
          rw [hp, Equiv.symm_apply_apply]⟩
    rw [hfib₁]
    exact ((hAC ((tildeAlpha X).toFn z)).2.2 ((tildeBeta X).toFn z)).trans (θ.2.2 _)
  have hγ₁_surj : Function.Surjective (tildeGamma θ.1 lam).toFn := fun z ↦ by
    have hne : ((tildeGamma θ.1 lam).fiber z).Nonempty := by
      rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hγ₁_card z]
      exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk X)).ne'
    obtain ⟨u, hu⟩ := hne
    exact ⟨u, hu⟩
  have hγ₂_card : ∀ z : X, #(↑((tildeGamma lam φ.1).fiber z)) = #X := fun z ↦ by
    have hfib₂ : (tildeGamma lam φ.1).fiber z =
        φ.1.fiber ((tildeBeta X).toFn z) ∩ C ((tildeAlpha X).toFn z) := by
      ext u
      rw [← hlam_fib ((tildeAlpha X).toFn z)]
      simp only [Transf.mem_fiber_iff, toFn_tildeGamma, toFn_tildeAlpha, toFn_tildeBeta,
        Set.mem_inter_iff]
      exact ⟨fun h ↦ by
          have hp := (congrArg (tildeNu X) h).symm
          rw [Equiv.apply_symm_apply] at hp
          exact ⟨(Prod.mk.inj hp).2.symm, (Prod.mk.inj hp).1.symm⟩,
        fun ⟨h2, h1⟩ ↦ by
          have hp : (lam.toFn u, φ.1.toFn u) = tildeNu X z := Prod.ext h1 h2
          rw [hp, Equiv.symm_apply_apply]⟩
    rw [hfib₂]
    exact ((hBC ((tildeBeta X).toFn z)).2.2 ((tildeAlpha X).toFn z)).trans (φ.2.2 _)
  have hγ₂_surj : Function.Surjective (tildeGamma lam φ.1).toFn := fun z ↦ by
    have hne : ((tildeGamma lam φ.1).fiber z).Nonempty := by
      rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hγ₂_card z]
      exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk X)).ne'
    obtain ⟨u, hu⟩ := hne
    exact ⟨u, hu⟩
  let seq3 : Fin 3 → dualBaerLevi X
    | ⟨0, _⟩ => θ
    | ⟨1, _⟩ => ⟨lam, hlam_surj, hlam_card⟩
    | ⟨2, _⟩ => φ
  refine strictTildeLeftSeq_of_hasLeftInducingSeq
    (tildeAlpha_mem_dualBaerLevi X) (tildeBeta_mem_dualBaerLevi X)
    ⟨seq3, rfl, rfl, fun i ↦ ?_⟩
  fin_cases i
  · exact ⟨hγ₁_surj, hγ₁_card⟩
  · exact ⟨hγ₂_surj, hγ₂_card⟩

end Papers.arxiv_2310_07655

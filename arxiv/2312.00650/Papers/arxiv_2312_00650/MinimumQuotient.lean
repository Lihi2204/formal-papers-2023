module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Bašić, Paul Ellis, Dana C. Ernst,
   Danijela Popović, Nándor Sieben, "Categories of impartial rulegraphs and gamegraphs",
   arXiv:2312.00650, https://arxiv.org/abs/2312.00650v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.SetTheory.ZFC.Rank
public import Papers.arxiv_2312_00650.Basic
public import Papers.arxiv_2312_00650.OptionPreserving
public import Papers.arxiv_2312_00650.Quotients

import Mathlib.Tactic.FinCases

/-!
# Minimum Quotients, Simple Rulegraphs, and Mostowski Collapse

This module formalizes the first half of Section 7 of `arXiv:2312.00650`, covering simple
rulegraphs, the Mostowski collapse to canonical
ZFC sets, the unique minimum quotient, and the traditional set-of-options realization:

1. **Simple rulegraphs**: `Rulegraph.IsSimple`, injectivity of option-preserving maps
   (`isSimple_iff_forall_injective`), injectivity of `R.opt` (`isSimple_iff_opt_injective`), and
   uniqueness of simple quotients (`con_eq_of_isSimple_quotient`).
2. **Mostowski collapse and minimum quotient**: `canonicalPSet`, `canonicalSet`,
   `mem_canonicalSet_iff`, `canonicalSet_map`, `canonicalSet_eq_of_con`, `Con.bowtie`,
   `Rulegraph.minimumQuotient`, `Gamegraph.minimumQuotient`, `isSimple_minimumQuotient`,
   `existsUnique_con_isSimple_quotient`, `con_le_bowtie`, `bowtie_iff_exists_con`,
   `iso_minimumQuotient_of_surjective_isSimple`, and the traditional set-game realization
   `zfSetGamegraph`.
3. **Sums of simple gamegraphs**: `Rulegraph.bowtie_of_only_terminal_options`,
   `Gamegraph.sum_not_isSimple_of_nontrivial`, and
   `Gamegraph.sum_isSimple_iff_subsingleton_or_subsingleton`.
4. **Examples**: infinite slimification (`fig12G`, `fig12S`), finite one-pile NIM rulegraphs
   (`nimLT_omega0_iso_sigma_minimumQuotient`, `nimGamegraph_isSimple`), stepwise slimification
   (`figSlim0`..`figSlim4`, `figSlimAlt1`, `figSlim_steps_and_minimumQuotient`), the non-simple sum
   `★1 + ★2` (`star1PlusStar2_not_isSimple`, `fig13Quot`, `star1PlusStar2_minimumQuotient_card`),
   and recursive option-set identification (`figIdentG`, `figIdent_canonicalSet_and_nim2`,
   `figSlim4Gamegraph`, `figSlim4Gamegraph_canonicalSet_and_not_nim`).

## Main declarations

- `Rulegraph.IsSimple`, `isSimple_iff_forall_injective`, `isSimple_iff_opt_injective`,
  `con_eq_of_isSimple_quotient`
- `canonicalPSet`, `canonicalSet`, `mem_canonicalSet_iff`, `canonicalSet_eq_of_con`,
  `canonicalSet_map`, `Con.bowtie`, `Rulegraph.minimumQuotient`, `Gamegraph.minimumQuotient`,
  `isSimple_minimumQuotient`, `existsUnique_con_isSimple_quotient`, `con_le_bowtie`,
  `bowtie_iff_exists_con`, `iso_minimumQuotient_of_surjective_isSimple`, `zfSetGamegraph`,
  `minimumQuotient_iso_zfSetGamegraph`
- `Rulegraph.bowtie_of_only_terminal_options`, `Gamegraph.sum_not_isSimple_of_nontrivial`,
  `Gamegraph.sum_isSimple_iff_subsingleton_or_subsingleton`
- `fig12G`, `fig12S`, `nimLT_omega0_iso_sigma_minimumQuotient`, `figSlim0`..`figSlim4`,
  `figSlim_steps_and_minimumQuotient`, `star1PlusStar2_not_isSimple`, `fig13Quot`,
  `star1PlusStar2_minimumQuotient_card`, `nimGamegraph_isSimple`, `figIdentG`,
  `figIdent_canonicalSet_and_nim2`, `figSlim4Gamegraph`,
  `figSlim4Gamegraph_canonicalSet_and_not_nim`

## Source correspondence

- `main.tex`:
  - Simple rulegraphs: `Rulegraph.IsSimple`, `\label{prop:slim iff injective}`
    (`isSimple_iff_forall_injective`), `\label{prop:injective}` (`isSimple_iff_opt_injective`),
    `\label{prop:uniqueSlim}` (`con_eq_of_isSimple_quotient`).
  - Mostowski collapse and minimum quotient: `canonicalPSet`, `canonicalSet`, `Con.bowtie`,
    `Rulegraph.minimumQuotient`, `\label{prop:unique simplification}`
    (`existsUnique_con_isSimple_quotient`), `\label{rem:altBowtie}` (`bowtie_iff_exists_con`),
    `\label{rem:slim equal traditional}` (`zfSetGamegraph`, `minimumQuotient_iso_zfSetGamegraph`).
  - Examples & simple sums: `\label{fig:slimificationInf}` (`fig12G`, `fig12S`, `fig12Alpha`),
    `\label{exa:NIM}` (`nimLT_omega0_iso_sigma_minimumQuotient`),
    `\label{ex:slimifaction}` / `\label{fig:slimification}` (`figSlim_steps_and_minimumQuotient`),
    simple sum dichotomy (`Gamegraph.sum_isSimple_iff_subsingleton_or_subsingleton`,
    `Gamegraph.sum_not_isSimple_of_nontrivial`),
    `\label{fig:sum of slims}` (`star1PlusStar2_not_isSimple`, `fig13Quot`), and
    `\label{fig;identification}` (`figIdent_canonicalSet_and_nim2`,
    `figSlim4Gamegraph_canonicalSet_and_not_nim`).

## Formalization Notes

None.
-/

@[expose] public section

open Function Relation Set

namespace Papers.arxiv_2312_00650

universe u

/-! ### 1. Simple rulegraphs -/

section SimpleRulegraphs

/-- A rulegraph `R` is *simple* if every congruence relation on `R` is the diagonal `Con.diag R`.
-/
def Rulegraph.IsSimple (R : Rulegraph.{u}) : Prop := ∀ c : Con R, c = Con.diag R

/-- Definitional unfolding of `Rulegraph.IsSimple`. -/
lemma Rulegraph.isSimple_def (R : Rulegraph.{u}) :
    R.IsSimple = ∀ c : Con R, c = Con.diag R := rfl

/-- Characterization of `Rulegraph.IsSimple`. -/
@[grind =] theorem Rulegraph.isSimple_iff {R : Rulegraph.{u}} :
    R.IsSimple ↔ ∀ c : Con R, c = Con.diag R := .rfl

/-- A rulegraph `R` is simple iff every option-preserving rulegraph map `α : R → S` is injective.
-/
theorem isSimple_iff_forall_injective {R : Rulegraph.{u}} :
    R.IsSimple ↔
      ∀ (S : Rulegraph.{u}) (α : R → S),
        IsOptionPreserving R.digraph S.digraph α → Function.Injective α := by
  constructor
  · intro hR S α hα p q hpq
    have hker : Con.ker α (fun x ↦ hα x) = Con.diag R := hR _
    have hrel : Con.ker α (fun x ↦ hα x) p q := hpq
    rw [hker, Con.diag_apply] at hrel
    exact hrel
  · intro hinj c
    ext p q
    constructor
    · intro hpq
      have hmk := hinj (R.quotient c) (Quotient.mk c.toSetoid) (quotient_mk_optionPreserving R c)
      exact hmk (Quotient.eq.mpr hpq)
    · rintro rfl
      exact c.refl p

/-- A rulegraph `R` is simple iff its option-set map `R.opt : R → Set R` is injective. -/
theorem isSimple_iff_opt_injective {R : Rulegraph.{u}} :
    R.IsSimple ↔ Function.Injective R.opt := by
  constructor
  · intro hR
    by_contra hninj
    rw [Function.Injective] at hninj
    push Not at hninj
    obtain ⟨p, q, hopt, hne⟩ := hninj
    let r : R → R → Prop := fun x y ↦ x = y ∨ ((x = p ∨ x = q) ∧ (y = p ∨ y = q))
    have hr : Equivalence r :=
      ⟨fun x ↦ .inl rfl,
        fun h ↦ h.elim (fun h' ↦ .inl h'.symm) fun ⟨hx, hy⟩ ↦ .inr ⟨hy, hx⟩,
        fun h₁ h₂ ↦ match h₁, h₂ with
          | .inl hxy, _ => hxy ▸ h₂
          | _, .inl hyz => hyz ▸ h₁
          | .inr ⟨hx, _⟩, .inr ⟨_, hz⟩ => .inr ⟨hx, hz⟩⟩
    let c : Con R := Con.mk' ⟨r, hr⟩ fun {a b} hab x hax ↦ by
      rcases hab with rfl | ⟨ha, hb⟩
      · exact ⟨x, hax, .inl rfl⟩
      · have heq : R.opt a = R.opt b := by
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · rfl
          · exact hopt
          · exact hopt.symm
          · rfl
        have hbx : x ∈ R.opt b := by rw [← heq]; exact hax
        exact ⟨x, hbx, .inl rfl⟩
    have hc : c = Con.diag R := hR c
    have hpq : c p q := .inr ⟨.inl rfl, .inr rfl⟩
    rw [hc, Con.diag_apply] at hpq
    exact hne hpq
  · intro hinj c
    by_contra hc
    have hne_exists : ∃ p q : R, p ≠ q ∧ c p q := by
      by_contra hno
      push Not at hno
      apply hc
      ext p q
      constructor
      · intro hpq; by_contra hne; exact hno p q hne hpq
      · rintro rfl; exact c.refl p
    let S : Set R := {p : R | ∃ q : R, p ≠ q ∧ c p q}
    have hSne : S.Nonempty := by
      obtain ⟨p, q, hne, hpq⟩ := hne_exists
      exact ⟨p, q, hne, hpq⟩
    obtain ⟨p₀, hp₀S, hp₀min⟩ := R.wellFounded_flip.has_min S hSne
    obtain ⟨q₀, hpq_ne, hpq_con⟩ := hp₀S
    have hdisj : ∀ r ∈ R.opt p₀, ∀ s : R, c r s → r = s := by
      intro r hr s hrs
      by_contra hne
      exact hp₀min r ⟨s, hne, hrs⟩ hr
    have hopt := opt_eq_of_nontrivial_disjoint c hdisj hpq_con
    exact hpq_ne (hinj hopt)

/-- Isomorphisms of rulegraph digraphs preserve simplicity. -/
theorem Rulegraph.IsSimple.of_iso {R S : Rulegraph.{u}} (φ : R.digraph.Iso S.digraph)
    (hR : R.IsSimple) : S.IsSimple := by
  rw [isSimple_iff_opt_injective] at hR ⊢
  intro x y hxy
  obtain ⟨p, rfl⟩ := φ.surjective x
  obtain ⟨q, rfl⟩ := φ.surjective y
  have hopt : R.opt p = R.opt q := by
    apply Set.image_injective.mpr φ.injective
    have hp : S.opt (φ p) = φ '' R.opt p := φ.outNeighborSet_apply p
    have hq : S.opt (φ q) = φ '' R.opt q := φ.outNeighborSet_apply q
    rw [← hp, ← hq, hxy]
  exact congrArg φ (hR hopt)

/-- Simplicity transfers across rulegraph digraph isomorphisms. -/
theorem Digraph.Iso.isSimple_iff {R S : Rulegraph.{u}} (φ : R.digraph.Iso S.digraph) :
    R.IsSimple ↔ S.IsSimple :=
  ⟨fun h ↦ h.of_iso φ, fun h ↦ h.of_iso φ.symm⟩

/-- Any congruence relation `c₂` is bounded above by any congruence relation `c₁` whose quotient
`R.quotient c₁` is simple. -/
theorem le_of_isSimple_quotient {R : Rulegraph.{u}} {c₁ : Con R}
    (h₁ : (R.quotient c₁).IsSimple) (c₂ : Con R) : c₂ ≤ c₁ := by
  rw [isSimple_iff_opt_injective] at h₁
  intro p q hpq
  induction p using R.wellFounded_flip.induction generalizing q with
  | h p ih =>
    rw [← Con.quotient_mk_eq_iff]
    refine h₁ ?_
    rw [quotient_opt_eq, quotient_opt_eq]
    ext z
    obtain ⟨w, rfl⟩ := Quotient.exists_rep z
    simp only [Set.mem_image, Rulegraph.mem_opt_iff, Quotient.eq]
    constructor
    · rintro ⟨x, hpx, hxw⟩
      obtain ⟨y, hqy, hxy⟩ := c₂.exists_adj_of_con hpq hpx
      exact ⟨y, hqy, c₁.trans (c₁.symm (ih x hpx y hxy)) hxw⟩
    · rintro ⟨y, hqy, hyw⟩
      obtain ⟨x, hpx, hyx⟩ := c₂.exists_adj_of_con (c₂.symm hpq) hqy
      exact ⟨x, hpx, c₁.trans (ih x hpx y (c₂.symm hyx)) hyw⟩

/-- If both `R.quotient c₁` and `R.quotient c₂` are simple, then `c₁ = c₂`. -/
theorem con_eq_of_isSimple_quotient {R : Rulegraph.{u}} {c₁ c₂ : Con R}
    (h₁ : (R.quotient c₁).IsSimple) (h₂ : (R.quotient c₂).IsSimple) : c₁ = c₂ :=
  le_antisymm (le_of_isSimple_quotient h₂ c₁) (le_of_isSimple_quotient h₁ c₂)

end SimpleRulegraphs

/-! ### 2. Mostowski collapse, minimum quotient, and traditional set-game model -/

section MostowskiCollapse

/-- The Mostowski collapse pre-set `canonicalPSet R p : PSet.{u}` of a position `p` in `R`. -/
noncomputable def canonicalPSet (R : Rulegraph.{u}) (p : R) : PSet.{u} :=
  R.wellFounded_flip.fix (fun x ih ↦ PSet.mk (R.opt x) fun q ↦ ih q.1 q.2) p

/-- Recursive unfolding of `canonicalPSet`. -/
theorem canonicalPSet_eq (R : Rulegraph.{u}) (p : R) :
    canonicalPSet R p = PSet.mk (R.opt p) fun q ↦ canonicalPSet R q.1 := by
  conv_lhs => rw [canonicalPSet, WellFounded.fix_eq]
  rfl

/-- The Mostowski collapse `canonicalSet R p : ZFSet.{u}` assigning each position `p : R` the
ZFC set of canonical sets of its options. -/
noncomputable def canonicalSet (R : Rulegraph.{u}) (p : R) : ZFSet.{u} :=
  ⟦canonicalPSet R p⟧

/-- Membership characterization for `canonicalSet`: `z ∈ canonicalSet R p` iff
`z = canonicalSet R q` for some option `q ∈ R.opt p`. -/
theorem mem_canonicalSet_iff {R : Rulegraph.{u}} {p : R} {z : ZFSet.{u}} :
    z ∈ canonicalSet R p ↔ ∃ q ∈ R.opt p, canonicalSet R q = z := by
  obtain ⟨w, rfl⟩ := Quotient.exists_rep z
  change w ∈ canonicalPSet R p ↔ ∃ q ∈ R.opt p, canonicalSet R q = ⟦w⟧
  rw [PSet.mem_def, canonicalPSet_eq]
  simp only [Subtype.exists, Rulegraph.mem_opt_iff]
  constructor
  · rintro ⟨q, hq, hwq⟩
    exact ⟨q, hq, (ZFSet.sound hwq).symm⟩
  · rintro ⟨q, hq, hqw⟩
    exact ⟨q, hq, ZFSet.exact hqw.symm⟩

/-- Option-preserving maps preserve the Mostowski collapse `canonicalSet`. -/
theorem canonicalSet_map {R S : Rulegraph.{u}} {α : R → S}
    (hα : IsOptionPreserving R.digraph S.digraph α) (p : R) :
    canonicalSet S (α p) = canonicalSet R p := by
  induction p using R.wellFounded_flip.induction with
  | h p ih =>
    ext z
    rw [mem_canonicalSet_iff, mem_canonicalSet_iff, hα.opt_eq p]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, hqz⟩
      exact ⟨q, hq, (ih q hq).symm.trans hqz⟩
    · rintro ⟨q, hq, hqz⟩
      exact ⟨α q, ⟨q, hq, rfl⟩, (ih q hq).trans hqz⟩

/-- Congruent positions have identical Mostowski collapses. -/
theorem canonicalSet_eq_of_con {R : Rulegraph.{u}} {c : Con R} {p q : R} (hpq : c p q) :
    canonicalSet R p = canonicalSet R q := by
  have hp := canonicalSet_map (quotient_mk_optionPreserving R c) p
  have hq := canonicalSet_map (quotient_mk_optionPreserving R c) q
  rw [← hp, ← hq, Quotient.eq.mpr hpq]

/-- The ZFC set-theoretic rank of `canonicalSet R p` equals its formal birthday `R.fbd p`. -/
theorem canonicalSet_rank_eq_fbd (R : Rulegraph.{u}) (p : R) :
    (canonicalSet R p).rank = R.fbd p := by
  induction p using R.wellFounded_flip.induction with
  | h p ih =>
    refine le_antisymm (ZFSet.rank_le_iff.mpr fun z hz ↦ ?_) (R.fbd_le_iff.mpr fun q hq ↦ ?_)
    · obtain ⟨q, hq, rfl⟩ := mem_canonicalSet_iff.mp hz
      rw [ih q hq]
      exact R.fbd_lt_of_adj hq
    · rw [← ih q hq]
      exact ZFSet.rank_lt_of_mem (mem_canonicalSet_iff.mpr ⟨q, hq, rfl⟩)

/-- Membership digraph on `ZFSet.{u}` with directed arcs `x → y` whenever `y ∈ x`. -/
def zfSetMemDigraph : Digraph ZFSet.{u} where
  Adj x y := y ∈ x

/-- Out-neighborhoods of `canonicalSet R p` in `zfSetMemDigraph` are images of `R.opt p`. -/
theorem canonicalSet_outNeighborSet (R : Rulegraph.{u}) (p : R) :
    zfSetMemDigraph.outNeighborSet (canonicalSet R p) = canonicalSet R '' R.opt p := by
  ext z
  change z ∈ canonicalSet R p ↔ z ∈ canonicalSet R '' R.opt p
  exact mem_canonicalSet_iff

/-- The maximum congruence relation `Con.bowtie R` (`⋈`), relating positions iff their Mostowski
collapses coincide. -/
noncomputable def Con.bowtie (R : Rulegraph.{u}) : Con R :=
  Con.ker (D := zfSetMemDigraph) (canonicalSet R) (canonicalSet_outNeighborSet R)

/-- Characterization of `Con.bowtie R p q`. -/
@[simp] theorem Con.bowtie_apply {R : Rulegraph.{u}} (p q : R) :
    Con.bowtie R p q ↔ canonicalSet R p = canonicalSet R q := .rfl

/-- The minimum quotient rulegraph `R / ⋈`. -/
noncomputable def Rulegraph.minimumQuotient (R : Rulegraph.{u}) : Rulegraph.{u} :=
  R.quotient (Con.bowtie R)

/-- The minimum quotient gamegraph `G / ⋈`. -/
noncomputable def Gamegraph.minimumQuotient (G : Gamegraph.{u}) : Gamegraph.{u} :=
  G.quotient (Con.bowtie G.toRulegraph)

/-- The underlying rulegraph of `G.minimumQuotient` is `G.toRulegraph.minimumQuotient`. -/
theorem Gamegraph.minimumQuotient_toRulegraph (G : Gamegraph.{u}) :
    G.minimumQuotient.toRulegraph = G.toRulegraph.minimumQuotient := rfl

/-- The minimum quotient rulegraph `R.minimumQuotient` is simple. -/
theorem isSimple_minimumQuotient (R : Rulegraph.{u}) : R.minimumQuotient.IsSimple := by
  rw [isSimple_iff_opt_injective]
  intro x y hxy
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  obtain ⟨q, rfl⟩ := Quotient.exists_rep y
  change Quotient.mk (Con.bowtie R).toSetoid p = Quotient.mk (Con.bowtie R).toSetoid q
  rw [Quotient.eq]
  change canonicalSet R p = canonicalSet R q
  ext z
  rw [mem_canonicalSet_iff, mem_canonicalSet_iff]
  constructor
  · rintro ⟨r, hpr, rfl⟩
    have hmem : Quotient.mk (Con.bowtie R).toSetoid r ∈
        (R.quotient (Con.bowtie R)).opt (Quotient.mk (Con.bowtie R).toSetoid q) := by
      have hxy' : (R.quotient (Con.bowtie R)).opt (Quotient.mk (Con.bowtie R).toSetoid p) =
          (R.quotient (Con.bowtie R)).opt (Quotient.mk (Con.bowtie R).toSetoid q) := hxy
      rw [← hxy', quotient_opt_eq]
      exact ⟨r, hpr, rfl⟩
    rw [quotient_opt_eq] at hmem
    obtain ⟨s, hqs, hrs⟩ := hmem
    exact ⟨s, hqs, Quotient.eq.mp hrs⟩
  · rintro ⟨s, hqs, rfl⟩
    have hmem : Quotient.mk (Con.bowtie R).toSetoid s ∈
        (R.quotient (Con.bowtie R)).opt (Quotient.mk (Con.bowtie R).toSetoid p) := by
      have hxy' : (R.quotient (Con.bowtie R)).opt (Quotient.mk (Con.bowtie R).toSetoid p) =
          (R.quotient (Con.bowtie R)).opt (Quotient.mk (Con.bowtie R).toSetoid q) := hxy
      rw [hxy', quotient_opt_eq]
      exact ⟨s, hqs, rfl⟩
    rw [quotient_opt_eq] at hmem
    obtain ⟨r, hpr, hsr⟩ := hmem
    exact ⟨r, hpr, Quotient.eq.mp hsr⟩

/-- Every rulegraph `R` admits a unique congruence relation `c` (`Con.bowtie R`) whose quotient
`R.quotient c` is simple. -/
theorem existsUnique_con_isSimple_quotient (R : Rulegraph.{u}) :
    ∃! c : Con R, (R.quotient c).IsSimple :=
  ⟨Con.bowtie R, isSimple_minimumQuotient R,
    fun _ hc ↦ con_eq_of_isSimple_quotient hc (isSimple_minimumQuotient R)⟩

/-- `Con.bowtie R` is the greatest congruence relation on `R`. -/
theorem con_le_bowtie {R : Rulegraph.{u}} (c : Con R) : c ≤ Con.bowtie R :=
  fun _ _ h ↦ canonicalSet_eq_of_con h

/-- Two positions are related by `Con.bowtie R` iff they are related by some congruence on `R`. -/
theorem bowtie_iff_exists_con {R : Rulegraph.{u}} {p q : R} :
    Con.bowtie R p q ↔ ∃ c : Con R, c p q :=
  ⟨fun h ↦ ⟨Con.bowtie R, h⟩, fun ⟨c, hc⟩ ↦ con_le_bowtie c _ _ hc⟩

/-- Explicit isomorphism between `R.minimumQuotient` and `S` induced by any surjective
option-preserving map `α : R → S` into a simple rulegraph `S`. -/
noncomputable def minimumQuotientIsoOfSurjectiveIsSimple {R S : Rulegraph.{u}} {α : R → S}
    (hα : IsOptionPreserving R.digraph S.digraph α) (hsurj : Function.Surjective α)
    (hS : S.IsSimple) :
    R.minimumQuotient.digraph.Iso S.digraph := by
  classical
  have hrel : ∀ p q : R, Con.bowtie R p q ↔ α p = α q := by
    intro p q
    constructor
    · intro hpq
      have hS_bow : Con.bowtie S = Con.diag S := hS (Con.bowtie S)
      have hrelS : Con.bowtie S (α p) (α q) := by
        rw [Con.bowtie_apply, canonicalSet_map hα p, canonicalSet_map hα q]
        exact hpq
      rw [hS_bow, Con.diag_apply] at hrelS
      exact hrelS
    · intro hpq
      rw [Con.bowtie_apply, ← canonicalSet_map hα p, ← canonicalSet_map hα q, hpq]
  exact {
    toFun := Quotient.lift α fun _ _ h ↦ (hrel _ _).mp h
    invFun := fun s ↦ Quotient.mk (Con.bowtie R).toSetoid (Classical.choose (hsurj s))
    left_inv := fun x ↦ by
      obtain ⟨p, rfl⟩ := Quotient.exists_rep x
      exact Quotient.eq.mpr ((hrel _ _).mpr (Classical.choose_spec (hsurj (α p))))
    right_inv := fun s ↦ Classical.choose_spec (hsurj s)
    map_rel_iff' := @fun x y ↦ by
      obtain ⟨p, rfl⟩ := Quotient.exists_rep x
      obtain ⟨q, rfl⟩ := Quotient.exists_rep y
      change S.digraph.Adj (α p) (α q) ↔
        (R.quotient (Con.bowtie R)).digraph.Adj
          (Quotient.mk (Con.bowtie R).toSetoid p) (Quotient.mk (Con.bowtie R).toSetoid q)
      rw [Rulegraph.quotient_adj_mk]
      have hmem : S.digraph.Adj (α p) (α q) ↔ α q ∈ S.digraph.outNeighborSet (α p) := .rfl
      rw [hmem, hα p]
      constructor
      · rintro ⟨r, hpr, hrq⟩
        exact ⟨r, hpr, (hrel r q).mpr hrq⟩
      · rintro ⟨r, hpr, hrq⟩
        exact ⟨r, hpr, (hrel r q).mp hrq⟩
  }

/-- If `α : R → S` is surjective and option preserving and `S` is simple, then `R.minimumQuotient`
is isomorphic to `S`. -/
theorem iso_minimumQuotient_of_surjective_isSimple {R S : Rulegraph.{u}} {α : R → S}
    (hα : IsOptionPreserving R.digraph S.digraph α) (hsurj : Function.Surjective α)
    (hS : S.IsSimple) :
    Nonempty (R.minimumQuotient.digraph.Iso S.digraph) :=
  ⟨minimumQuotientIsoOfSurjectiveIsSimple hα hsurj hS⟩

/-- Transitive closure of `x : ZFSet.{u}` under the membership relation `b ∈ a`. -/
def ZFSetTransClosure (x : ZFSet.{u}) : Set ZFSet.{u} :=
  {y : ZFSet.{u} | Relation.ReflTransGen (fun a b : ZFSet.{u} ↦ b ∈ a) x y}

/-- The membership transitive closure `ZFSetTransClosure x` of any `x : ZFSet.{u}` is `u`-small.
-/
instance instSmallZFSetTransClosure (x : ZFSet.{u}) :
    Small.{u} (ZFSetTransClosure x) := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
    let f : Unit ⊕ (Σ z : x, ZFSetTransClosure z.1) → ZFSetTransClosure x
      | .inl () => ⟨x, .refl⟩
      | .inr ⟨z, y⟩ => ⟨y.1, .head z.2 y.2⟩
    have hsurj : Function.Surjective f := by
      rintro ⟨y, hy⟩
      cases hy using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨.inl (), rfl⟩
      | head hxz hzy _ => exact ⟨.inr ⟨⟨_, hxz⟩, ⟨y, hzy⟩⟩, rfl⟩
    have : ∀ z : x, Small.{u} (ZFSetTransClosure z.1) := fun z ↦ ih z.1 z.2
    exact small_of_surjective hsurj

private lemma zfSet_rank_le_of_reflTransGen {x y : ZFSet.{u}}
    (h : Relation.ReflTransGen (fun a b : ZFSet.{u} ↦ b ∈ a) x y) : y.rank ≤ x.rank := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact (ZFSet.rank_lt_of_mem hstep).le.trans ih

/-- Canonical hereditarily-transitive gamegraph `zfSetGamegraph x` associated to any
`x : ZFSet.{u}` via `Shrink.{u} (ZFSetTransClosure x)`. -/
noncomputable def zfSetGamegraph (x : ZFSet.{u}) : Gamegraph.{u} where
  carrier := Shrink.{u} (ZFSetTransClosure x)
  digraph := ⟨fun a b ↦ ((equivShrink (ZFSetTransClosure x)).symm b).1 ∈
    ((equivShrink (ZFSetTransClosure x)).symm a).1⟩
  wellFounded_flip :=
    InvImage.wf (fun a ↦ ((equivShrink (ZFSetTransClosure x)).symm a).1) ZFSet.mem_wf
  start := equivShrink (ZFSetTransClosure x) ⟨x, .refl⟩
  isSource_start := by
    intro a ha
    dsimp only at ha
    rw [Equiv.symm_apply_apply] at ha
    have h1 : x.rank < ((equivShrink (ZFSetTransClosure x)).symm a).1.rank :=
      ZFSet.rank_lt_of_mem ha
    have h2 : ((equivShrink (ZFSetTransClosure x)).symm a).1.rank ≤ x.rank :=
      zfSet_rank_le_of_reflTransGen ((equivShrink (ZFSetTransClosure x)).symm a).2
    exact (h1.trans_le h2).false
  unique_source := by
    intro s hs
    by_contra hne
    have hne' : ((equivShrink (ZFSetTransClosure x)).symm s).1 ≠ x := by
      intro heq
      apply hne
      apply (equivShrink (ZFSetTransClosure x)).symm.injective
      rw [Equiv.symm_apply_apply]
      exact Subtype.ext heq
    rcases ((equivShrink (ZFSetTransClosure x)).symm s).2.cases_tail with heq | ⟨r, hxr, hrs⟩
    · exact hne' heq
    · refine hs (equivShrink (ZFSetTransClosure x) ⟨r, hxr⟩) ?_
      dsimp only
      rw [Equiv.symm_apply_apply]
      exact hrs
  reachable := by
    intro p
    have hp := ((equivShrink (ZFSetTransClosure x)).symm p).2
    suffices ∀ (y : ZFSet.{u}) (hy : Relation.ReflTransGen (fun a b : ZFSet.{u} ↦ b ∈ a) x y),
        Relation.ReflTransGen
          (fun a b : Shrink.{u} (ZFSetTransClosure x) ↦
            ((equivShrink (ZFSetTransClosure x)).symm b).1 ∈
              ((equivShrink (ZFSetTransClosure x)).symm a).1)
          (equivShrink (ZFSetTransClosure x) ⟨x, .refl⟩)
          (equivShrink (ZFSetTransClosure x) ⟨y, hy⟩) by
      have h := this ((equivShrink (ZFSetTransClosure x)).symm p).1 hp
      simpa using h
    intro y hy
    induction hy with
    | refl => exact .refl
    | @tail b c hb hbc ih =>
      refine ih.tail ?_
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hbc

/-- Canonical equivalence between the positions of `zfSetGamegraph x` and `ZFSetTransClosure x`.
-/
noncomputable def zfSetGamegraphEquiv (x : ZFSet.{u}) :
    zfSetGamegraph x ≃ ZFSetTransClosure x :=
  (equivShrink (ZFSetTransClosure x)).symm

/-- Adjacency in `zfSetGamegraph x` is reverse ZFC membership. -/
@[simp] theorem zfSetGamegraph_adj_iff (x : ZFSet.{u}) (a b : zfSetGamegraph x) :
    (zfSetGamegraph x).digraph.Adj a b ↔
      (zfSetGamegraphEquiv x b).1 ∈ (zfSetGamegraphEquiv x a).1 := .rfl

/-- The starting position of `zfSetGamegraph x` corresponds to `x`. -/
@[simp] theorem zfSetGamegraphEquiv_start (x : ZFSet.{u}) :
    (zfSetGamegraphEquiv x (zfSetGamegraph x).start).1 = x := by
  change ((equivShrink (ZFSetTransClosure x)).symm
    (equivShrink (ZFSetTransClosure x) ⟨x, .refl⟩)).1 = x
  rw [Equiv.symm_apply_apply]

/-- Every traditional set gamegraph `zfSetGamegraph x` is simple. -/
theorem zfSetGamegraph_isSimple (x : ZFSet.{u}) :
    (zfSetGamegraph x).toRulegraph.IsSimple := by
  rw [isSimple_iff_opt_injective]
  intro a b hopt
  apply (zfSetGamegraphEquiv x).injective
  apply Subtype.ext
  ext z
  constructor
  · intro hz
    have hzc : z ∈ ZFSetTransClosure x := (zfSetGamegraphEquiv x a).2.tail hz
    let c : zfSetGamegraph x := (zfSetGamegraphEquiv x).symm ⟨z, hzc⟩
    have hca : c ∈ (zfSetGamegraph x).toRulegraph.opt a := by
      change (zfSetGamegraphEquiv x c).1 ∈ (zfSetGamegraphEquiv x a).1
      simpa [c] using hz
    rw [hopt] at hca
    change (zfSetGamegraphEquiv x c).1 ∈ (zfSetGamegraphEquiv x b).1 at hca
    simpa [c] using hca
  · intro hz
    have hzc : z ∈ ZFSetTransClosure x := (zfSetGamegraphEquiv x b).2.tail hz
    let c : zfSetGamegraph x := (zfSetGamegraphEquiv x).symm ⟨z, hzc⟩
    have hcb : c ∈ (zfSetGamegraph x).toRulegraph.opt b := by
      change (zfSetGamegraphEquiv x c).1 ∈ (zfSetGamegraphEquiv x b).1
      simpa [c] using hz
    rw [← hopt] at hcb
    change (zfSetGamegraphEquiv x c).1 ∈ (zfSetGamegraphEquiv x a).1 at hcb
    simpa [c] using hcb

/-- The Mostowski collapse of any position `a` in `zfSetGamegraph x` recovers the set
`(zfSetGamegraphEquiv x a).1`. -/
theorem canonicalSet_zfSetGamegraph (x : ZFSet.{u}) (a : zfSetGamegraph x) :
    canonicalSet (zfSetGamegraph x).toRulegraph a = (zfSetGamegraphEquiv x a).1 := by
  induction a using (zfSetGamegraph x).wellFounded_flip.induction with
  | h a ih =>
    ext z
    rw [mem_canonicalSet_iff]
    constructor
    · rintro ⟨b, hba, rfl⟩
      rw [ih b hba]
      exact hba
    · intro hz
      have hzc : z ∈ ZFSetTransClosure x := (zfSetGamegraphEquiv x a).2.tail hz
      let b : zfSetGamegraph x := (zfSetGamegraphEquiv x).symm ⟨z, hzc⟩
      have hba : (zfSetGamegraph x).digraph.Adj a b := by
        rw [zfSetGamegraph_adj_iff]
        simpa [b] using hz
      refine ⟨b, hba, ?_⟩
      rw [ih b hba]
      simp [b]

/-- The Mostowski collapse of the starting position of `zfSetGamegraph x` equals `x`. -/
@[simp] theorem canonicalSet_zfSetGamegraph_start (x : ZFSet.{u}) :
    canonicalSet (zfSetGamegraph x).toRulegraph (zfSetGamegraph x).start = x := by
  rw [canonicalSet_zfSetGamegraph, zfSetGamegraphEquiv_start]

private lemma canonicalSet_reflTransGen_of_subposition (R : Rulegraph.{u}) {p q : R}
    (hpq : Relation.ReflTransGen R.digraph.Adj p q) :
    Relation.ReflTransGen (fun a b : ZFSet.{u} ↦ b ∈ a) (canonicalSet R p) (canonicalSet R q) := by
  induction hpq with
  | refl => exact .refl
  | @tail r s _ hrs ih => exact ih.tail (mem_canonicalSet_iff.mpr ⟨s, hrs, rfl⟩)

/-- Every gamegraph `G` has minimum quotient `G.minimumQuotient` isomorphic to the traditional
set gamegraph `zfSetGamegraph (canonicalSet G.toRulegraph G.start)`. -/
theorem minimumQuotient_iso_zfSetGamegraph (G : Gamegraph.{u}) :
    Nonempty
      (G.minimumQuotient.digraph.Iso
        (zfSetGamegraph (canonicalSet G.toRulegraph G.start)).digraph) := by
  let x := canonicalSet G.toRulegraph G.start
  let α : G → zfSetGamegraph x := fun p ↦
    (zfSetGamegraphEquiv x).symm
      ⟨canonicalSet G.toRulegraph p, canonicalSet_reflTransGen_of_subposition G.toRulegraph
        (G.reachable p)⟩
  have hopt : IsOptionPreserving G.digraph (zfSetGamegraph x).digraph α := by
    intro p; ext b
    rw [Digraph.mem_outNeighborSet_iff, zfSetGamegraph_adj_iff]
    simp only [α, Equiv.apply_symm_apply, Set.mem_image, Digraph.mem_outNeighborSet_iff]
    rw [mem_canonicalSet_iff]
    constructor
    · rintro ⟨q, hqp, hqb⟩
      refine ⟨q, hqp, (zfSetGamegraphEquiv x).injective (Subtype.ext ?_)⟩
      simpa [α] using hqb
    · rintro ⟨q, hqp, rfl⟩
      exact ⟨q, hqp, by simp⟩
  have hsrc : IsSourcePreserving G (zfSetGamegraph x) α := by
    apply (zfSetGamegraphEquiv x).injective
    apply Subtype.ext
    simp [α, x]
  have hsurj : Function.Surjective α := (isSourcePreserving_iff_surjective hopt).mp hsrc
  exact iso_minimumQuotient_of_surjective_isSimple hopt hsurj (zfSetGamegraph_isSimple x)

end MostowskiCollapse

/-! ### 3. Sums of simple and nontrivial gamegraphs -/

section SimpleSums

/-- In a rulegraph, every terminal position has Mostowski collapse `∅`. -/
theorem Rulegraph.canonicalSet_eq_empty_of_isTerminal {R : Rulegraph.{u}} {p : R}
    (hp : R.IsTerminal p) : canonicalSet R p = ∅ := by
  ext z; simp only [mem_canonicalSet_iff, ZFSet.notMem_empty, iff_false, not_exists, not_and]
  intro q hq
  rw [(R.isTerminal_iff_opt_eq_empty (p := p)).mp hp] at hq
  exact absurd hq (Set.notMem_empty q)

/-- In a rulegraph, every non-terminal position whose options are all terminal has Mostowski
collapse `{∅}`. -/
theorem Rulegraph.canonicalSet_eq_singleton_empty_of_terminal_options {R : Rulegraph.{u}} {p : R}
    (hnt : ¬ R.IsTerminal p) (hterm : ∀ q ∈ R.opt p, R.IsTerminal q) :
    canonicalSet R p = ({∅} : ZFSet.{u}) := by
  ext z; rw [mem_canonicalSet_iff, ZFSet.mem_singleton]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact R.canonicalSet_eq_empty_of_isTerminal (hterm q hq)
  · rintro rfl
    have hne : (R.opt p).Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦
      hnt ((R.isTerminal_iff_opt_eq_empty (p := p)).mpr h)
    obtain ⟨q, hq⟩ := hne
    exact ⟨q, hq, R.canonicalSet_eq_empty_of_isTerminal (hterm q hq)⟩

private lemma Rulegraph.sum_isTerminal_iff (R S : Rulegraph.{u}) (p : R) (q : S) :
    (R.sum S).IsTerminal (p, q) ↔ R.IsTerminal p ∧ S.IsTerminal q := by
  simp only [Rulegraph.isTerminal_iff_opt_eq_empty, Set.eq_empty_iff_forall_notMem,
    Rulegraph.mem_opt_iff]
  constructor
  · intro h
    exact ⟨fun a hpa ↦ h (a, q) ((Rulegraph.sum_adj_iff R S).mpr (.inl ⟨hpa, rfl⟩)),
      fun b hqb ↦ h (p, b) ((Rulegraph.sum_adj_iff R S).mpr (.inr ⟨rfl, hqb⟩))⟩
  · rintro ⟨hp, hq⟩ ⟨a, b⟩ hab
    rcases (Rulegraph.sum_adj_iff R S).mp hab with ⟨hpa, _⟩ | ⟨_, hqb⟩
    · exact hp a hpa
    · exact hq b hqb

private lemma exists_terminal_and_only_terminal_options_of_nontrivial (G : Gamegraph.{u})
    [Nontrivial G] :
    (∃ t : G, G.toRulegraph.IsTerminal t) ∧
      ∃ p : G, ¬ G.toRulegraph.IsTerminal p ∧
        ∀ q ∈ G.toRulegraph.opt p, G.toRulegraph.IsTerminal q := by
  obtain ⟨t, -, htmin⟩ := G.wellFounded_flip.has_min Set.univ ⟨G.start, trivial⟩
  have ht : G.toRulegraph.IsTerminal t := (G.toRulegraph.isTerminal_iff_opt_eq_empty (p := t)).mpr
    (Set.eq_empty_iff_forall_notMem.mpr fun q hq ↦ htmin q trivial hq)
  have hstart : ¬ G.toRulegraph.IsTerminal G.start := fun hst ↦ by
    rw [G.toRulegraph.isTerminal_iff_opt_eq_empty, Set.eq_empty_iff_forall_notMem] at hst
    obtain ⟨x, y, hxy⟩ := exists_pair_ne G
    have hpt : ∀ z : G, z = G.start := fun z ↦ by
      rcases (G.reachable z).cases_head with rfl | ⟨q, hsq, _⟩
      · rfl
      · exact (hst q hsq).elim
    exact hxy ((hpt x).trans (hpt y).symm)
  obtain ⟨p, hpnt, hpmin⟩ :=
    G.wellFounded_flip.has_min {q : G | ¬ G.toRulegraph.IsTerminal q} ⟨G.start, hstart⟩
  exact ⟨⟨t, ht⟩, p, hpnt, fun q hq ↦ by by_contra hqnt; exact hpmin q hqnt hq⟩

/-- Pairing a non-terminal position having only terminal options with a terminal position in the
other factor produces a non-terminal position in `R.sum S` whose options are all terminal. -/
theorem Rulegraph.sum_only_terminal_options_left {R S : Rulegraph.{u}} {p : R} {t : S}
    (hp : ¬ R.IsTerminal p) (hpopt : ∀ q ∈ R.opt p, R.IsTerminal q) (ht : S.IsTerminal t) :
    ¬ (R.sum S).IsTerminal (p, t) ∧
      ∀ x ∈ (R.sum S).opt (p, t), (R.sum S).IsTerminal x := by
  refine ⟨fun hterm ↦ hp ((R.sum_isTerminal_iff S p t).mp hterm).1, ?_⟩
  rintro ⟨a, b⟩ (⟨hpa, rfl⟩ | ⟨rfl, htb⟩)
  · exact (R.sum_isTerminal_iff S a t).mpr ⟨hpopt a hpa, ht⟩
  · exact ((S.isTerminal_iff_opt_eq_empty.mp ht ▸ htb : b ∈ (∅ : Set S))).elim

/-- Pairing a terminal position with a non-terminal position having only terminal options in the
second factor produces a non-terminal position in `R.sum S` whose options are all terminal. -/
theorem Rulegraph.sum_only_terminal_options_right {R S : Rulegraph.{u}} {t : R} {p : S}
    (ht : R.IsTerminal t) (hp : ¬ S.IsTerminal p) (hpopt : ∀ q ∈ S.opt p, S.IsTerminal q) :
    ¬ (R.sum S).IsTerminal (t, p) ∧
      ∀ x ∈ (R.sum S).opt (t, p), (R.sum S).IsTerminal x := by
  refine ⟨fun hterm ↦ hp ((R.sum_isTerminal_iff S t p).mp hterm).2, ?_⟩
  rintro ⟨a, b⟩ (⟨hta, rfl⟩ | ⟨rfl, hpb⟩)
  · exact ((R.isTerminal_iff_opt_eq_empty.mp ht ▸ hta : a ∈ (∅ : Set R))).elim
  · exact (R.sum_isTerminal_iff S t b).mpr ⟨ht, hpopt b hpb⟩

/-- Any two non-terminal positions in a rulegraph whose options are all terminal are identified by
`Con.bowtie` (and hence in the minimum quotient). -/
theorem Rulegraph.bowtie_of_only_terminal_options {R : Rulegraph.{u}} {p q : R}
    (hp : ¬ R.IsTerminal p) (hpopt : ∀ x ∈ R.opt p, R.IsTerminal x)
    (hq : ¬ R.IsTerminal q) (hqopt : ∀ y ∈ R.opt q, R.IsTerminal y) :
    Con.bowtie R p q := by
  rw [Con.bowtie_apply, R.canonicalSet_eq_singleton_empty_of_terminal_options hp hpopt,
    R.canonicalSet_eq_singleton_empty_of_terminal_options hq hqopt]

/-- The disjunctive sum `G.sum H` of two nontrivial gamegraphs is never simple; moreover, any
terminal position in one factor paired with a position whose options are all terminal in the other
is identified in the minimum quotient. -/
theorem Gamegraph.sum_not_isSimple_of_nontrivial {G H : Gamegraph.{u}}
    [Nontrivial G] [Nontrivial H] :
    ¬ (G.sum H).toRulegraph.IsSimple ∧
      ∃ (p₁ t₁ : G) (p₂ t₂ : H),
        G.toRulegraph.IsTerminal t₁ ∧ ¬ G.toRulegraph.IsTerminal p₁ ∧
        (∀ x ∈ G.toRulegraph.opt p₁, G.toRulegraph.IsTerminal x) ∧
        H.toRulegraph.IsTerminal t₂ ∧ ¬ H.toRulegraph.IsTerminal p₂ ∧
        (∀ y ∈ H.toRulegraph.opt p₂, H.toRulegraph.IsTerminal y) ∧
        (p₁, t₂) ≠ (t₁, p₂) ∧ Con.bowtie (G.sum H).toRulegraph (p₁, t₂) (t₁, p₂) := by
  obtain ⟨⟨t₁, ht₁⟩, p₁, hp₁, hp₁opt⟩ := exists_terminal_and_only_terminal_options_of_nontrivial G
  obtain ⟨⟨t₂, ht₂⟩, p₂, hp₂, hp₂opt⟩ := exists_terminal_and_only_terminal_options_of_nontrivial H
  have hL := G.toRulegraph.sum_only_terminal_options_left hp₁ hp₁opt ht₂
  have hR := G.toRulegraph.sum_only_terminal_options_right ht₁ hp₂ hp₂opt
  have hbow := (G.sum H).toRulegraph.bowtie_of_only_terminal_options hL.1 hL.2 hR.1 hR.2
  have hne : (p₁, t₂) ≠ (t₁, p₂) := fun h ↦ hp₁ <| by
    have h1 : p₁ = t₁ := congrArg Prod.fst h
    rwa [h1]
  refine ⟨fun hsimp ↦ hne ?_, p₁, t₁, p₂, t₂, ht₁, hp₁, hp₁opt, ht₂, hp₂, hp₂opt, hne, hbow⟩
  have hdiag : Con.diag (G.sum H).toRulegraph (p₁, t₂) (t₁, p₂) :=
    hsimp (Con.bowtie (G.sum H).toRulegraph) ▸ hbow
  exact Prod.ext (congrArg Prod.fst ((Con.diag_apply _ _).mp hdiag))
    (congrArg Prod.snd ((Con.diag_apply _ _).mp hdiag))

private lemma sum_isSimple_of_subsingleton_left {G H : Gamegraph.{u}} [Subsingleton G]
    (hH : H.toRulegraph.IsSimple) : (G.sum H).toRulegraph.IsSimple := by
  refine hH.of_iso (RelIso.symm
    { toFun := fun p : G × H ↦ p.2
      invFun := fun y : H ↦ (G.start, y)
      left_inv := fun ⟨x, y⟩ ↦ Prod.ext (Subsingleton.elim G.start x) rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := @fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
        change H.digraph.Adj b₁ b₂ ↔
          (G.toRulegraph.sum H.toRulegraph).digraph.Adj (a₁, b₁) (a₂, b₂)
        rw [Rulegraph.sum_adj_iff]
        refine ⟨fun hb ↦ .inr ⟨Subsingleton.elim a₁ a₂, hb⟩, ?_⟩
        rintro (⟨ha, _⟩ | ⟨_, hb⟩)
        · rw [Subsingleton.elim a₂ a₁] at ha
          exact (G.isAcyclic.isLoopless.not_adj_self a₁ ha).elim
        · exact hb })

/-- The sum of two simple gamegraphs is simple iff at least one of the gamegraphs is trivial
(`Subsingleton`). -/
theorem Gamegraph.sum_isSimple_iff_subsingleton_or_subsingleton {G H : Gamegraph.{u}}
    (hG : G.toRulegraph.IsSimple) (hH : H.toRulegraph.IsSimple) :
    (G.sum H).toRulegraph.IsSimple ↔ Subsingleton G ∨ Subsingleton H := by
  constructor
  · intro hsum; by_contra hno
    rw [not_or, not_subsingleton_iff_nontrivial, not_subsingleton_iff_nontrivial] at hno
    obtain ⟨hGnt, hHnt⟩ := hno
    exact (@Gamegraph.sum_not_isSimple_of_nontrivial G H hGnt hHnt).1 hsum
  · rintro (hsub | hsub)
    · exact sum_isSimple_of_subsingleton_left hH
    · refine (sum_isSimple_of_subsingleton_left hG).of_iso
        { toEquiv := Equiv.prodComm H G
          map_rel_iff' := @fun a b ↦ by
            let a' : H × G := a; let b' : H × G := b
            have h1 := Rulegraph.sum_adj_iff G.toRulegraph H.toRulegraph
              (p := (a'.2, a'.1)) (q := (b'.2, b'.1))
            have h2 := Rulegraph.sum_adj_iff H.toRulegraph G.toRulegraph (p := a') (q := b')
            change (G.toRulegraph.sum H.toRulegraph).digraph.Adj (a'.2, a'.1) (b'.2, b'.1) ↔
              (H.toRulegraph.sum G.toRulegraph).digraph.Adj a' b'
            rw [h1, h2]; tauto }

end SimpleSums

/-! ### 4. Concrete minimum quotient examples -/

section Examples

/-- Carrier type for the infinite branching gamegraph with paths of arbitrary finite length glued
at the root `none`. -/
abbrev Fig12Pos : Type := Option (Σ n : ℕ, Fin (n + 1))

/-- Move digraph for the infinite branching gamegraph `fig12G`. -/
def fig12GDigraph : Digraph Fig12Pos where
  Adj u v :=
    (∃ n : ℕ, u = none ∧ v = some ⟨n, ⟨n, Nat.lt_succ_self n⟩⟩) ∨
      ∃ (n : ℕ) (k k' : Fin (n + 1)), u = some ⟨n, k⟩ ∧ v = some ⟨n, k'⟩ ∧ k'.1 + 1 = k.1

/-- Infinite gamegraph `fig12G` formed by gluing paths of all finite lengths at a single start.
-/
def fig12G : Gamegraph.{0} where
  carrier := Fig12Pos
  digraph := fig12GDigraph
  wellFounded_flip := by
    have hsome : ∀ (n k : ℕ) (hk : k < n + 1),
        Acc (flip fig12GDigraph.Adj) (some ⟨n, ⟨k, hk⟩⟩) := by
      intro n k
      induction k with
      | zero =>
        intro hk
        refine Acc.intro (some ⟨n, ⟨0, hk⟩⟩ : Fig12Pos) fun v hv ↦ ?_
        rcases hv with ⟨_, hnone, _⟩ | ⟨m, km, k', hu, _, hstep⟩
        · cases hnone
        · cases Option.some.inj hu; dsimp at hstep; omega
      | succ m ih =>
        intro hm
        refine Acc.intro (some ⟨n, ⟨m + 1, hm⟩⟩ : Fig12Pos) fun v hv ↦ ?_
        rcases hv with ⟨_, hnone, _⟩ | ⟨n', k, k', hu, hv, hstep⟩
        · cases hnone
        · cases Option.some.inj hu
          have hk'm : k'.1 = m := by dsimp at hstep; omega
          have hk'eq : k' = ⟨m, Nat.lt_of_succ_lt hm⟩ := Fin.ext hk'm
          subst hk'eq; subst hv
          exact ih (Nat.lt_of_succ_lt hm)
    refine ⟨fun u ↦ ?_⟩
    cases u with
    | none =>
      refine Acc.intro none fun v hv ↦ ?_
      rcases hv with ⟨n, _, rfl⟩ | ⟨_, _, _, h, _⟩
      · exact hsome n n (Nat.lt_succ_self n)
      · cases h
    | some p => exact hsome p.1 p.2.1 p.2.2
  start := none
  isSource_start := fun u hu ↦ by
    rcases hu with ⟨_, _, h⟩ | ⟨_, _, _, _, h, _⟩ <;> cases h
  unique_source := fun s hs ↦ by
    cases s with
    | none => rfl
    | some p =>
      rcases p with ⟨n, ⟨k, hk⟩⟩
      by_cases hkn : k = n
      · subst hkn; exact (hs none (.inl ⟨k, rfl, rfl⟩)).elim
      · have hsucc : k + 1 < n + 1 := by omega
        exact (hs (some ⟨n, ⟨k + 1, hsucc⟩⟩)
          (.inr ⟨n, ⟨k + 1, hsucc⟩, ⟨k, hk⟩, rfl, rfl, rfl⟩)).elim
  reachable := fun u ↦ by
    cases u with
    | none => exact .refl
    | some p =>
      rcases p with ⟨n, ⟨k, hk⟩⟩
      have hstep : ∀ d : ℕ, ∀ (hd : d ≤ n),
          Relation.ReflTransGen fig12GDigraph.Adj
            (some ⟨n, ⟨n, Nat.lt_succ_self n⟩⟩)
            (some ⟨n, ⟨n - d, by omega⟩⟩) := by
        intro d
        induction d with
        | zero => intro _; simpa using Relation.ReflTransGen.refl
        | succ d ih =>
          intro hd
          refine (ih (by omega)).tail (.inr ⟨n, ⟨n - d, by omega⟩, ⟨n - (d + 1), by omega⟩,
            rfl, rfl, by dsimp; omega⟩)
      have hsub : n - (n - k) = k := by omega
      have heq : (⟨n - (n - k), by omega⟩ : Fin (n + 1)) = ⟨k, hk⟩ := Fin.ext hsub
      exact Relation.ReflTransGen.head (.inl ⟨n, rfl, rfl⟩)
        (by simpa [heq] using hstep (n - k) (by omega))

/-- Move digraph for the simple infinite gamegraph `fig12S` on `Option ℕ`. -/
def fig12SDigraph : Digraph (Option ℕ) where
  Adj u v := (u = none ∧ ∃ n : ℕ, v = some n) ∨ ∃ n : ℕ, u = some (n + 1) ∧ v = some n

/-- Simple infinite gamegraph `fig12S` on `Option ℕ` (`none → some n`, `some (n+1) → some n`). -/
def fig12S : Gamegraph.{0} where
  carrier := Option ℕ
  digraph := fig12SDigraph
  wellFounded_flip := by
    have hsome : ∀ n : ℕ, Acc (flip fig12SDigraph.Adj) (some n) := by
      intro n
      induction n with
      | zero =>
        refine Acc.intro (some 0) fun v hv ↦ ?_
        rcases hv with ⟨h, _⟩ | ⟨_, h, _⟩ <;> cases h
      | succ n ih =>
        refine Acc.intro (some (n + 1)) fun v hv ↦ ?_
        rcases hv with ⟨h, _⟩ | ⟨m, hm, rfl⟩
        · cases h
        · cases Option.some.inj hm; exact ih
    refine ⟨fun u ↦ ?_⟩
    cases u with
    | none =>
      refine Acc.intro none fun v hv ↦ ?_
      rcases hv with ⟨_, n, rfl⟩ | ⟨_, h, _⟩
      · exact hsome n
      · cases h
    | some n => exact hsome n
  start := none
  isSource_start := fun u hu ↦ by
    rcases hu with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  unique_source := fun s hs ↦ by
    cases s with
    | none => rfl
    | some n => exact (hs none (.inl ⟨rfl, n, rfl⟩)).elim
  reachable := fun u ↦ by
    cases u with
    | none => exact .refl
    | some n => exact .single (.inl ⟨rfl, n, rfl⟩)

/-- The infinite simple gamegraph `fig12S` is simple. -/
theorem fig12S_isSimple : fig12S.toRulegraph.IsSimple := by
  rw [isSimple_iff_opt_injective]
  have hnone : ∀ m : ℕ, fig12S.toRulegraph.opt none ≠ fig12S.toRulegraph.opt (some m) := by
    intro m h
    have hmem : (some (m + 1) : Option ℕ) ∈ fig12S.toRulegraph.opt none := .inl ⟨rfl, m + 1, rfl⟩
    rw [h] at hmem; rcases hmem with ⟨h0, _⟩ | ⟨k, hk, heq⟩
    · cases h0
    · have h1 := Option.some.inj hk; have h2 := Option.some.inj heq; omega
  rintro (none | m) (none | n) huv
  · rfl
  · exact (hnone n huv).elim
  · exact (hnone m huv.symm).elim
  · wlog hmn : m ≤ n generalizing m n
    · exact (this n m huv.symm (le_of_not_ge hmn)).symm
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · cases n with
      | zero => omega
      | succ n' =>
        have hmem : (some n' : Option ℕ) ∈ fig12S.toRulegraph.opt (some (n' + 1)) :=
          .inr ⟨n', rfl, rfl⟩
        rw [← huv] at hmem; rcases hmem with ⟨h0, _⟩ | ⟨k, hk, heq⟩
        · cases h0
        · have h1 := Option.some.inj hk; have h2 := Option.some.inj heq; omega

/-- Option- and source-preserving map `fig12Alpha : fig12G → fig12S`. -/
def fig12Alpha : fig12G → fig12S
  | none => none
  | some p => some p.2.1

/-- `fig12Alpha` is option preserving. -/
theorem fig12Alpha_isOptionPreserving :
    IsOptionPreserving fig12G.digraph fig12S.digraph fig12Alpha := by
  rintro (none | ⟨n, ⟨k, hk⟩⟩) <;> ext w
  · simp only [fig12Alpha, fig12S, fig12G, fig12SDigraph, fig12GDigraph]
    constructor
    · rintro (⟨_, m, rfl⟩ | ⟨_, h, _⟩)
      · exact ⟨some ⟨m, ⟨m, Nat.lt_succ_self m⟩⟩, .inl ⟨m, rfl, rfl⟩, rfl⟩
      · cases h
    · rintro ⟨_, (⟨m, _, rfl⟩ | ⟨_, _, _, h, _⟩), rfl⟩; · exact .inl ⟨rfl, m, rfl⟩
      cases h
  · cases k with
    | zero =>
      simp only [fig12Alpha, fig12S, fig12G, fig12SDigraph, fig12GDigraph]
      constructor
      · rintro (⟨h, _⟩ | ⟨_, h, _⟩) <;> cases h
      · rintro ⟨_, (⟨_, h, _⟩ | ⟨_, _, _, h1, _, hs⟩), _⟩; · cases h
        cases Option.some.inj h1; dsimp at hs; omega
    | succ m =>
      simp only [fig12Alpha, fig12S, fig12G, fig12SDigraph, fig12GDigraph]
      constructor
      · rintro (⟨h, _⟩ | ⟨j, hj, rfl⟩); · cases h
        cases Option.some.inj hj
        exact ⟨some ⟨n, ⟨m, Nat.lt_of_succ_lt hk⟩⟩,
          .inr ⟨n, ⟨m + 1, hk⟩, ⟨m, Nat.lt_of_succ_lt hk⟩, rfl, rfl, rfl⟩, rfl⟩
      · rintro ⟨_, (⟨_, h, _⟩ | ⟨_, _, k'', h1, rfl, hs⟩), rfl⟩; · cases h
        cases Option.some.inj h1; have hk'' : k''.1 = m := by dsimp at hs; omega
        exact .inr ⟨m, rfl, by dsimp [fig12Alpha]; rw [hk'']⟩

/-- `fig12Alpha` is source preserving and surjective, so `fig12G.minimumQuotient` is isomorphic
to `fig12S`. -/
noncomputable def fig12_minimumQuotient_iso :
    fig12G.minimumQuotient.digraph.Iso fig12S.digraph :=
  minimumQuotientIsoOfSurjectiveIsSimple fig12Alpha_isOptionPreserving
    ((isSourcePreserving_iff_surjective fig12Alpha_isOptionPreserving).mp rfl) fig12S_isSimple

/-- Every truncated one-pile NIM rulegraph `nimLT ξ` is simple. -/
theorem nimLT_isSimple (ξ : Ordinal.{u}) : (nimLT ξ).IsSimple := by
  rw [isSimple_iff_opt_injective]
  intro a b hopt; apply (nimLTEquiv ξ).injective; apply Subtype.ext; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hmem : a ∈ (nimLT ξ).opt b := (nimLT_adj_iff ξ b a).mpr hlt
    rw [← hopt, Rulegraph.mem_opt_iff, nimLT_adj_iff] at hmem; exact hmem.false
  · have hmem : b ∈ (nimLT ξ).opt a := (nimLT_adj_iff ξ a b).mpr hlt
    rw [hopt, Rulegraph.mem_opt_iff, nimLT_adj_iff] at hmem; exact hmem.false

/-- The minimum quotient of the disjoint union `Rulegraph.sigma (fun n : ℕ ↦ nimGamegraph n)`
is isomorphic to `nimLT Ordinal.omega0`. -/
noncomputable def nimLT_omega0_iso_sigma_minimumQuotient :
    (Rulegraph.sigma (fun n : ℕ ↦ nimGamegraph (n : Ordinal.{0}))).minimumQuotient.digraph.Iso
      (nimLT Ordinal.omega0).digraph := by
  let α : (Rulegraph.sigma fun n : ℕ ↦ nimGamegraph (n : Ordinal.{0})) →
      nimLT Ordinal.omega0 := fun ⟨n, a⟩ ↦
    (nimLTEquiv Ordinal.omega0).symm
      ⟨(nimGamegraphEquiv (n : Ordinal.{0}) a).1,
        (nimGamegraphEquiv (n : Ordinal.{0}) a).2.trans_lt (Ordinal.natCast_lt_omega0 n)⟩
  have hopt : IsOptionPreserving
      (Rulegraph.sigma fun n : ℕ ↦ nimGamegraph (n : Ordinal.{0})).digraph
      (nimLT Ordinal.omega0).digraph α := by
    rintro ⟨n, a⟩; ext w
    rw [Digraph.mem_outNeighborSet_iff, nimLT_adj_iff]
    simp only [α, Equiv.apply_symm_apply, Set.mem_image]
    constructor
    · intro hlt
      have hle : (nimLTEquiv Ordinal.omega0 w).1 ≤ (n : Ordinal.{0}) :=
        hlt.le.trans (nimGamegraphEquiv (n : Ordinal.{0}) a).2
      let b : nimGamegraph (n : Ordinal.{0}) :=
        (nimGamegraphEquiv (n : Ordinal.{0})).symm ⟨(nimLTEquiv Ordinal.omega0 w).1, hle⟩
      refine ⟨⟨n, b⟩, ?_, (nimLTEquiv Ordinal.omega0).injective (Subtype.ext ?_)⟩
      · change ∃ h : n = n, (nimGamegraph (n : Ordinal.{0})).digraph.Adj (h ▸ a) b
        exact ⟨rfl, by rw [nimGamegraph_adj_iff]; simp [b, hlt]⟩
      · simp [b]
    · rintro ⟨⟨m, b⟩, hmb, rfl⟩
      change ∃ h : n = m, (nimGamegraph (m : Ordinal.{0})).digraph.Adj (h ▸ a) b at hmb
      obtain ⟨rfl, hba⟩ := hmb
      rw [nimGamegraph_adj_iff] at hba
      simpa using hba
  have hsurj : Function.Surjective α := by
    intro w
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (nimLTEquiv Ordinal.omega0 w).2
    refine ⟨⟨n, (nimGamegraph (n : Ordinal.{0})).start⟩,
      (nimLTEquiv Ordinal.omega0).injective (Subtype.ext ?_)⟩
    simp [α, hn.symm]
  exact minimumQuotientIsoOfSurjectiveIsSimple hopt hsurj (nimLT_isSimple Ordinal.omega0)

private lemma nim_nat_eq {ξ : Ordinal.{0}} {n : ℕ} (hξ : ξ = n) (a : nimGamegraph ξ) :
    ∃ m : Fin (n + 1), (nimGamegraphEquiv ξ a).1 = (m.1 : Ordinal.{0}) := by
  have ha : (nimGamegraphEquiv ξ a).1 ≤ (n : Ordinal.{0}) :=
    hξ ▸ Set.mem_Iic.mp (nimGamegraphEquiv ξ a).2
  obtain ⟨m, hm⟩ := Ordinal.eq_natCast_of_le_natCast ha
  exact ⟨⟨m, Nat.lt_succ_of_le (Nat.cast_le.mp (hm ▸ ha))⟩, hm⟩

/-- The sum `★1 + ★2` is not simple because `(1, 0)` and `(0, 1)` are distinct positions with the
same option set `{(0, 0)}`. -/
theorem star1PlusStar2_not_isSimple :
    ¬ ((nimGamegraph (1 : Ordinal.{0})).sum
        (nimGamegraph (2 : Ordinal.{0}))).toRulegraph.IsSimple := by
  have hne1 : (nimGamegraphEquiv (1 : Ordinal.{0})).symm ⟨0, Set.mem_Iic.mpr zero_le_one⟩ ≠
      (nimGamegraphEquiv (1 : Ordinal.{0})).symm ⟨1, Set.mem_Iic.mpr le_rfl⟩ := by
    intro h; have h' := congrArg (fun x ↦ (nimGamegraphEquiv 1 x).1) h; simp at h'
  have hne2 : (nimGamegraphEquiv (2 : Ordinal.{0})).symm ⟨0, Set.mem_Iic.mpr zero_le⟩ ≠
      (nimGamegraphEquiv (2 : Ordinal.{0})).symm ⟨1, Set.mem_Iic.mpr one_le_two⟩ := by
    intro h; have h' := congrArg (fun x ↦ (nimGamegraphEquiv 2 x).1) h; simp at h'
  exact (@Gamegraph.sum_not_isSimple_of_nontrivial (nimGamegraph (1 : Ordinal.{0}))
    (nimGamegraph (2 : Ordinal.{0})) ⟨⟨_, _, hne1⟩⟩ ⟨⟨_, _, hne2⟩⟩).1

/-- Decidable adjacency relation for the 5-vertex simple quotient `(★1 + ★2) / ⋈`. -/
abbrev fig13QuotAdj (u v : Fin 5) : Prop :=
  (u = 4 ∧ (v = 3 ∨ v = 2 ∨ v = 1)) ∨
  (u = 3 ∧ v = 1) ∨
  (u = 2 ∧ (v = 1 ∨ v = 0)) ∨
  (u = 1 ∧ v = 0)

/-- Digraph for the 5-vertex simple quotient `(★1 + ★2) / ⋈`. -/
def fig13QuotDigraph : Digraph (Fin 5) where
  Adj := fig13QuotAdj

instance : DecidableRel fig13QuotDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (fig13QuotAdj u v))

/-- The 5-vertex simple gamegraph representing `(★1 + ★2) / ⋈`. -/
def fig13Quot : Gamegraph.{0} :=
  Gamegraph.ofFiniteUniqueSource
    { carrier := Fin 5
      digraph := fig13QuotDigraph
      wellFounded_flip := Digraph.wellFounded_flip_of_measure (f := Fin.val) fun {u v} h ↦ by
        rcases h with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
          decide }
    4
    (fun u hu ↦ by
      rcases hu with ⟨_, h | h | h⟩ | ⟨_, h⟩ | ⟨_, h | h⟩ | ⟨_, h⟩ <;> cases h)
    (fun s hs ↦ by
      fin_cases s <;> first | rfl | exact (hs 1 (by decide)).elim |
        exact (hs 3 (by decide)).elim | exact (hs 4 (by decide)).elim)

/-- `fig13Quot` is simple. -/
theorem fig13Quot_isSimple : fig13Quot.toRulegraph.IsSimple := by
  rw [isSimple_iff_opt_injective]
  intro (p : Fin 5) (q : Fin 5) hopt
  have hiff : ∀ w : Fin 5, fig13QuotDigraph.Adj p w ↔ fig13QuotDigraph.Adj q w :=
    fun w ↦ Set.ext_iff.mp hopt w
  have hdec : ∀ (a b : Fin 5), (∀ w : Fin 5, fig13QuotDigraph.Adj a w ↔ fig13QuotDigraph.Adj b w) →
      a = b := by decide
  exact hdec p q hiff

/-- Quotient projection `(★1 + ★2) → fig13Quot` collapsing `(1, 0)` and `(0, 1)` to `1`. -/
noncomputable def fig13Map
    (p : (nimGamegraph (1 : Ordinal.{0})).sum (nimGamegraph (2 : Ordinal.{0}))) : Fin 5 := by
  classical
  exact if (nimGamegraphEquiv 1 p.1).1 = 1 then
    if (nimGamegraphEquiv 2 p.2).1 = 2 then 4
    else if (nimGamegraphEquiv 2 p.2).1 = 1 then 3
    else 1
  else
    if (nimGamegraphEquiv 2 p.2).1 = 2 then 2
    else if (nimGamegraphEquiv 2 p.2).1 = 1 then 1
    else 0

/-- `fig13Map` is option preserving. -/
theorem fig13Map_isOptionPreserving :
    IsOptionPreserving
      ((nimGamegraph (1 : Ordinal.{0})).sum (nimGamegraph (2 : Ordinal.{0}))).digraph
      fig13Quot.digraph fig13Map := by
  classical
  let e1 : Fin 2 → nimGamegraph (1 : Ordinal.{0}) := fun i ↦
    (nimGamegraphEquiv 1).symm ⟨i.1, Set.mem_Iic.mpr (by exact_mod_cast Nat.le_of_lt_succ i.2)⟩
  let e2 : Fin 3 → nimGamegraph (2 : Ordinal.{0}) := fun j ↦
    (nimGamegraphEquiv 2).symm ⟨j.1, Set.mem_Iic.mpr (by exact_mod_cast Nat.le_of_lt_succ j.2)⟩
  have hval1 (i : Fin 2) : (nimGamegraphEquiv 1 (e1 i)).1 = (i.1 : Ordinal.{0}) := by simp [e1]
  have hval2 (j : Fin 3) : (nimGamegraphEquiv 2 (e2 j)).1 = (j.1 : Ordinal.{0}) := by simp [e2]
  have h1_eq : ∀ u : nimGamegraph (1 : Ordinal.{0}), ∃ i : Fin 2, u = e1 i := fun u ↦ by
    obtain ⟨i, hi⟩ := nim_nat_eq (n := 1) (by simp) u
    exact ⟨i, (nimGamegraphEquiv 1).injective (Subtype.ext (by simp [e1, hi]))⟩
  have h2_eq : ∀ v : nimGamegraph (2 : Ordinal.{0}), ∃ j : Fin 3, v = e2 j := fun v ↦ by
    obtain ⟨j, hj⟩ := nim_nat_eq (n := 2) (by simp) v
    exact ⟨j, (nimGamegraphEquiv 2).injective (Subtype.ext (by simp [e2, hj]))⟩
  have he1_inj : ∀ i i' : Fin 2, e1 i = e1 i' ↔ i = i' := fun i i' ↦
    ⟨fun h ↦ Fin.ext <| Nat.cast_injective (R := Ordinal.{0}) <|
      (hval1 i).symm.trans ((congrArg (fun x ↦ (nimGamegraphEquiv 1 x).1) h).trans (hval1 i')),
     congrArg e1⟩
  have he2_inj : ∀ j j' : Fin 3, e2 j = e2 j' ↔ j = j' := fun j j' ↦
    ⟨fun h ↦ Fin.ext <| Nat.cast_injective (R := Ordinal.{0}) <|
      (hval2 j).symm.trans ((congrArg (fun x ↦ (nimGamegraphEquiv 2 x).1) h).trans (hval2 j')),
     congrArg e2⟩
  have hm : ∀ (i : Fin 2) (j : Fin 3),
      fig13Map (e1 i, e2 j) = ![![0, 1, 2], ![1, 3, 4]] i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [fig13Map, hval1, hval2]
  have hadj : ∀ (i i' : Fin 2) (j j' : Fin 3),
      ((nimGamegraph (1 : Ordinal.{0})).toRulegraph.sum
          (nimGamegraph (2 : Ordinal.{0})).toRulegraph).digraph.Adj
        (e1 i, e2 j) (e1 i', e2 j') ↔ (i'.1 < i.1 ∧ j = j') ∨ (i = i' ∧ j'.1 < j.1) := by
    intro i i' j j'
    rw [Rulegraph.sum_adj_iff, nimGamegraph_adj_iff, nimGamegraph_adj_iff, he1_inj, he2_inj,
      hval1, hval1, hval2, hval2]
    norm_cast
  intro ⟨u, v⟩; ext (w : Fin 5)
  obtain ⟨i, rfl⟩ := h1_eq u; obtain ⟨j, rfl⟩ := h2_eq v
  change fig13QuotAdj (fig13Map (e1 i, e2 j)) w ↔
    ∃ q, ((nimGamegraph 1).sum (nimGamegraph 2)).digraph.Adj (e1 i, e2 j) q ∧ fig13Map q = w
  rw [hm i j]; constructor
  · intro hw
    have hdec : ∀ (i : Fin 2) (j : Fin 3) (w : Fin 5),
        fig13QuotAdj (![![0, 1, 2], ![1, 3, 4]] i j) w →
        ∃ i' : Fin 2, ∃ j' : Fin 3, ((i'.1 < i.1 ∧ j = j') ∨ (i = i' ∧ j'.1 < j.1)) ∧
          ![![0, 1, 2], ![1, 3, 4]] i' j' = w := by decide
    obtain ⟨i', j', hrel, hval⟩ := hdec i j w hw
    exact ⟨(e1 i', e2 j'), (hadj i i' j j').mpr hrel, (hm i' j').trans hval⟩
  · rintro ⟨⟨u', v'⟩, huv, rfl⟩
    obtain ⟨i', rfl⟩ := h1_eq u'; obtain ⟨j', rfl⟩ := h2_eq v'
    rw [hm i' j']
    have hrel := (hadj i i' j j').mp huv
    have hdec : ∀ (i i' : Fin 2) (j j' : Fin 3),
        ((i'.1 < i.1 ∧ j = j') ∨ (i = i' ∧ j'.1 < j.1)) →
        fig13QuotAdj (![![0, 1, 2], ![1, 3, 4]] i j) (![![0, 1, 2], ![1, 3, 4]] i' j') := by decide
    exact hdec i i' j j' hrel

/-- Explicit isomorphism between the minimum quotient `(★1 + ★2).minimumQuotient` and the
5-vertex simple gamegraph `fig13Quot`. -/
noncomputable def star1PlusStar2_minimumQuotient_iso :
    ((nimGamegraph (1 : Ordinal.{0})).sum
      (nimGamegraph (2 : Ordinal.{0}))).minimumQuotient.digraph.Iso fig13Quot.digraph := by
  have hsrc : IsSourcePreserving
      ((nimGamegraph (1 : Ordinal.{0})).sum (nimGamegraph (2 : Ordinal.{0})))
      fig13Quot fig13Map := by
    change fig13Map ((nimGamegraph 1).start, (nimGamegraph 2).start) = (4 : Fin 5)
    simp [fig13Map, nimGamegraphEquiv_start]
  exact minimumQuotientIsoOfSurjectiveIsSimple fig13Map_isOptionPreserving
    ((isSourcePreserving_iff_surjective fig13Map_isOptionPreserving).mp hsrc) fig13Quot_isSimple

/-- The minimum quotient `(★1 + ★2).minimumQuotient` has exactly 5 positions. -/
theorem star1PlusStar2_minimumQuotient_card :
    Nat.card ((nimGamegraph (1 : Ordinal.{0})).sum
      (nimGamegraph (2 : Ordinal.{0}))).minimumQuotient = 5 ∧
    ∀ [Fintype ((nimGamegraph (1 : Ordinal.{0})).sum
        (nimGamegraph (2 : Ordinal.{0}))).minimumQuotient],
      Fintype.card ((nimGamegraph (1 : Ordinal.{0})).sum
        (nimGamegraph (2 : Ordinal.{0}))).minimumQuotient = 5 := by
  have hnat : Nat.card ((nimGamegraph (1 : Ordinal.{0})).sum
      (nimGamegraph (2 : Ordinal.{0}))).minimumQuotient = 5 := by
    rw [Nat.card_congr star1PlusStar2_minimumQuotient_iso.toEquiv]
    exact Nat.card_fin 5
  exact ⟨hnat, fun {_} ↦ Fintype.card_eq_nat_card.trans hnat⟩

/-- Build a `Rulegraph.{0}` on `Fin n` from a strictly decreasing boolean adjacency table. -/
abbrev finRulegraph {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hwf : ∀ u v : Fin n, adj u v = true → v.1 < u.1) : Rulegraph.{0} where
  carrier := Fin n
  digraph := ⟨fun u v ↦ adj u v = true⟩
  wellFounded_flip := Digraph.wellFounded_flip_of_measure (f := Fin.val) fun {u v} h ↦ hwf u v h

private lemma fin_optPred {n m : ℕ} (a₁ : Fin n → Fin n → Bool) (a₂ : Fin m → Fin m → Bool)
    (α : Fin n → Fin m) (h : ∀ u w, a₂ (α u) w = true ↔ ∃ v, a₁ u v = true ∧ α v = w) :
    IsOptionPreserving (⟨fun u v ↦ a₁ u v = true⟩ : Digraph (Fin n))
      ⟨fun u v ↦ a₂ u v = true⟩ α := fun u ↦ by ext w; exact h u w

private lemma fin_isSimple {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hwf : ∀ u v, adj u v = true → v.1 < u.1)
    (hinj : ∀ p q : Fin n, (∀ w : Fin n, adj p w = adj q w) → p = q) :
    (finRulegraph adj hwf).IsSimple := by
  rw [isSimple_iff_opt_injective]
  exact fun p q h ↦ hinj p q fun w ↦ Bool.eq_iff_iff.mpr (Set.ext_iff.mp h w)

private lemma fin_isTerminal {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hwf : ∀ u v, adj u v = true → v.1 < u.1) (p : Fin n) (h : ∀ q, adj p q = false) :
    (finRulegraph adj hwf).IsTerminal p :=
  ((finRulegraph adj hwf).isTerminal_iff_opt_eq_empty (p := p)).mpr
    (Set.eq_empty_iff_forall_notMem.mpr fun q hq ↦ by
      have h' : adj p q = true := hq; rw [h q] at h'; cases h')

private lemma fin_canonicalSet_eq {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hwf : ∀ u v, adj u v = true → v.1 < u.1) (p : Fin n) (S : ZFSet.{0})
    (h1 : ∀ q : Fin n, adj p q = true → canonicalSet (finRulegraph adj hwf) q ∈ S)
    (h2 : ∀ z ∈ S, ∃ q : Fin n, adj p q = true ∧ canonicalSet (finRulegraph adj hwf) q = z) :
    canonicalSet (finRulegraph adj hwf) p = S := by
  ext z; rw [mem_canonicalSet_iff]; exact ⟨fun ⟨q, hq, hzq⟩ ↦ hzq ▸ h1 q hq, h2 z⟩

private lemma fin_nimNumber_eq {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hwf : ∀ u v, adj u v = true → v.1 < u.1) (p : Fin n) (k : Ordinal.{0})
    (h1 : ∀ q : Fin n, adj p q = true → (finRulegraph adj hwf).nimNumber q ≠ k)
    (h2 : ∀ c < k, ∃ q : Fin n, adj p q = true ∧ (finRulegraph adj hwf).nimNumber q = c) :
    (finRulegraph adj hwf).nimNumber p = k :=
  (finRulegraph adj hwf).nimNumber_eq_iff.mpr ⟨h1, h2⟩

/-- Adjacency table for `figSlim0` (`fig:slimification`, 8 positions). -/
abbrev figSlim0Adj (u v : Fin 8) : Bool :=
  (u.1 == 3 && v.1 < 3) || (u.1 == 4 && v.1 == 2) || (5 ≤ u.1 && (v.1 == 3 || v.1 == 4))
/-- Adjacency table for `figSlim1` (`fig:slimification`, 7 positions). -/
abbrev figSlim1Adj (u v : Fin 7) : Bool :=
  (u.1 == 3 && v.1 < 3) || (u.1 == 4 && v.1 == 2) || (5 ≤ u.1 && (v.1 == 3 || v.1 == 4))
/-- Adjacency table for `figSlim2` (`fig:slimification`, 5 positions). -/
abbrev figSlim2Adj (u v : Fin 5) : Bool :=
  ((u.1 == 1 || u.1 == 2) && v.1 == 0) || ((u.1 == 3 || u.1 == 4) && (v.1 == 1 || v.1 == 2))
/-- Adjacency table for `figSlim3` (`fig:slimification`, 4 positions). -/
abbrev figSlim3Adj (u v : Fin 4) : Bool :=
  ((u.1 == 1 || u.1 == 2) && v.1 == 0) || (u.1 == 3 && (v.1 == 1 || v.1 == 2))
/-- Adjacency table for `figSlim4` (`fig:slimification`, 3-position chain `2 → 1 → 0`). -/
abbrev figSlim4Adj (u v : Fin 3) : Bool :=
  (u.1 == 1 && v.1 == 0) || (u.1 == 2 && v.1 == 1)
/-- Adjacency table for `figSlimAlt1` (alternative first step collapsing top row). -/
abbrev figSlimAlt1Adj (u v : Fin 6) : Bool :=
  (u.1 == 3 && v.1 < 3) || (u.1 == 4 && v.1 == 2) || (u.1 == 5 && (v.1 == 3 || v.1 == 4))
/-- Adjacency table for `figIdentG` (`fig;identification`, 5 positions). -/
abbrev figIdentAdj (u v : Fin 5) : Bool :=
  (u.1 == 2 && v.1 == 1) || (u.1 == 3 && (v.1 == 0 || v.1 == 1)) ||
    (u.1 == 4 && (v.1 == 1 || v.1 == 2 || v.1 == 3))

/-- Initial 8-position rulegraph from the stepwise slimification chain (`fig:slimification`). -/
def figSlim0 : Rulegraph.{0} := finRulegraph figSlim0Adj (by decide)
/-- Rulegraph after collapsing `{6, 7}` in step 1 of `fig:slimification`. -/
def figSlim1 : Rulegraph.{0} := finRulegraph figSlim1Adj (by decide)
/-- Rulegraph after collapsing `{0, 1, 2}` in step 2 of `fig:slimification`. -/
def figSlim2 : Rulegraph.{0} := finRulegraph figSlim2Adj (by decide)
/-- Rulegraph after collapsing `{3, 4}` in step 3 of `fig:slimification`. -/
def figSlim3 : Rulegraph.{0} := finRulegraph figSlim3Adj (by decide)
/-- Simple 3-position chain rulegraph `2 → 1 → 0` at the end of `fig:slimification`. -/
def figSlim4 : Rulegraph.{0} := finRulegraph figSlim4Adj (by decide)
/-- Alternative first-step quotient identifying all three top-row positions `{5, 6, 7}`. -/
def figSlimAlt1 : Rulegraph.{0} := finRulegraph figSlimAlt1Adj (by decide)

/-- Stepwise single-class quotient reduction `figSlim0 → figSlim1 → figSlim2 → figSlim3 → figSlim4`
and alternative top-row reduction `figSlim0 → figSlimAlt1 → figSlim3` yielding
`figSlim0.minimumQuotient ≅ figSlim4`. -/
theorem figSlim_steps_and_minimumQuotient :
    let s1 : Fin 8 → Fin 7 := fun x ↦ ⟨min x.1 6, by omega⟩
    let s2 : Fin 7 → Fin 5 := fun x ↦ ⟨x.1 - 2, by omega⟩
    let s3 : Fin 5 → Fin 4 := fun x ↦ ⟨min x.1 3, by omega⟩
    let s4 : Fin 4 → Fin 3 := ![0, 1, 1, 2]
    let a1 : Fin 8 → Fin 6 := fun x ↦ ⟨min x.1 5, by omega⟩
    let a2 : Fin 6 → Fin 4 := fun x ↦ ⟨x.1 - 2, by omega⟩
    IsOptionPreserving figSlim0.digraph figSlim1.digraph s1 ∧ Function.Surjective s1 ∧
    (∀ y, (∃ u v, u ≠ v ∧ s1 u = y ∧ s1 v = y) ↔ y = 6) ∧
    IsOptionPreserving figSlim1.digraph figSlim2.digraph s2 ∧ Function.Surjective s2 ∧
    (∀ y, (∃ u v, u ≠ v ∧ s2 u = y ∧ s2 v = y) ↔ y = 0) ∧
    IsOptionPreserving figSlim2.digraph figSlim3.digraph s3 ∧ Function.Surjective s3 ∧
    (∀ y, (∃ u v, u ≠ v ∧ s3 u = y ∧ s3 v = y) ↔ y = 3) ∧
    IsOptionPreserving figSlim3.digraph figSlim4.digraph s4 ∧ Function.Surjective s4 ∧
    (∀ y, (∃ u v, u ≠ v ∧ s4 u = y ∧ s4 v = y) ↔ y = 1) ∧
    IsOptionPreserving figSlim0.digraph figSlimAlt1.digraph a1 ∧ Function.Surjective a1 ∧
    (∀ y, (∃ u v, u ≠ v ∧ a1 u = y ∧ a1 v = y) ↔ y = 5) ∧
    IsOptionPreserving figSlimAlt1.digraph figSlim3.digraph a2 ∧ Function.Surjective a2 ∧
    (∀ y, (∃ u v, u ≠ v ∧ a2 u = y ∧ a2 v = y) ↔ y = 0) ∧
    figSlim4.IsSimple ∧ Nonempty (figSlim0.minimumQuotient.digraph.Iso figSlim4.digraph) := by
  intro s1 s2 s3 s4 a1 a2
  have hs1 : IsOptionPreserving figSlim0.digraph figSlim1.digraph s1 :=
    fin_optPred figSlim0Adj figSlim1Adj s1 (by decide)
  have hs2 : IsOptionPreserving figSlim1.digraph figSlim2.digraph s2 :=
    fin_optPred figSlim1Adj figSlim2Adj s2 (by decide)
  have hs3 : IsOptionPreserving figSlim2.digraph figSlim3.digraph s3 :=
    fin_optPred figSlim2Adj figSlim3Adj s3 (by decide)
  have hs4 : IsOptionPreserving figSlim3.digraph figSlim4.digraph s4 :=
    fin_optPred figSlim3Adj figSlim4Adj s4 (by decide)
  have hsimp : figSlim4.IsSimple := fin_isSimple figSlim4Adj (by decide) (by decide)
  exact ⟨hs1, by decide, by decide, hs2, by decide, by decide, hs3, by decide, by decide,
    hs4, by decide, by decide, fin_optPred figSlim0Adj figSlimAlt1Adj a1 (by decide), by decide,
    by decide, fin_optPred figSlimAlt1Adj figSlim3Adj a2 (by decide), by decide, by decide, hsimp,
    iso_minimumQuotient_of_surjective_isSimple (hs4.comp (hs3.comp (hs2.comp hs1)))
      ((by decide : Function.Surjective s4).comp
        ((by decide : Function.Surjective s3).comp
          ((by decide : Function.Surjective s2).comp (by decide : Function.Surjective s1))))
      hsimp⟩

/-- Every one-pile NIM gamegraph `nimGamegraph ξ` is simple. -/
theorem nimGamegraph_isSimple (ξ : Ordinal.{u}) : (nimGamegraph ξ).toRulegraph.IsSimple := by
  rw [isSimple_iff_opt_injective]
  intro a b hopt; apply (nimGamegraphEquiv ξ).injective; apply Subtype.ext; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hmem : a ∈ (nimGamegraph ξ).toRulegraph.opt b := (nimGamegraph_adj_iff ξ b a).mpr hlt
    rw [← hopt, Rulegraph.mem_opt_iff, nimGamegraph_adj_iff] at hmem; exact hmem.false
  · have hmem : b ∈ (nimGamegraph ξ).toRulegraph.opt a := (nimGamegraph_adj_iff ξ a b).mpr hlt
    rw [hopt, Rulegraph.mem_opt_iff, nimGamegraph_adj_iff] at hmem; exact hmem.false

/-- The 5-position gamegraph from the recursive option-set identification (`fig;identification`). -/
def figIdentG : Gamegraph.{0} where
  toRulegraph := finRulegraph figIdentAdj (by decide)
  start := (4 : Fin 5)
  isSource_start := fun (u : Fin 5) hu ↦ by fin_cases u <;> cases hu
  unique_source := fun (s : Fin 5) hs ↦ by
    fin_cases s <;> first | rfl | exact (hs (3 : Fin 5) rfl).elim | exact (hs (4 : Fin 5) rfl).elim
  reachable := fun (p : Fin 5) ↦ by
    fin_cases p
    · exact .tail (b := (3 : Fin 5)) (.single (rfl : figIdentAdj 4 3 = true))
        (rfl : figIdentAdj 3 0 = true)
    · exact .single (rfl : figIdentAdj 4 1 = true)
    · exact .single (rfl : figIdentAdj 4 2 = true)
    · exact .single (rfl : figIdentAdj 4 3 = true)
    · exact .refl

/-- Recursive option-set identification of `figIdentG` yields `{∅, {∅}}` (`★2`). -/
theorem figIdent_canonicalSet_and_nim2 :
    canonicalSet figIdentG.toRulegraph figIdentG.start =
        insert (∅ : ZFSet.{0}) {({∅} : ZFSet.{0})} ∧
      Nonempty
        (figIdentG.minimumQuotient.digraph.Iso (nimGamegraph (2 : Ordinal.{0})).digraph) := by
  let hwf : ∀ u v : Fin 5, figIdentAdj u v = true → v.1 < u.1 := by decide
  have hc0 : canonicalSet (finRulegraph figIdentAdj hwf) 0 = ∅ :=
    Rulegraph.canonicalSet_eq_empty_of_isTerminal (fin_isTerminal figIdentAdj hwf 0 (by decide))
  have hc1 : canonicalSet (finRulegraph figIdentAdj hwf) 1 = ∅ :=
    Rulegraph.canonicalSet_eq_empty_of_isTerminal (fin_isTerminal figIdentAdj hwf 1 (by decide))
  have hc2 : canonicalSet (finRulegraph figIdentAdj hwf) 2 = {∅} :=
    fin_canonicalSet_eq figIdentAdj hwf 2 {∅}
      (fun q hq ↦ by
        rcases (by decide : ∀ x : Fin 5, figIdentAdj 2 x = true → x = 1) q hq with rfl
        exact ZFSet.mem_singleton.mpr hc1)
      (fun z hz ↦ ⟨1, rfl, by rw [ZFSet.mem_singleton.mp hz, hc1]⟩)
  have hc3 : canonicalSet (finRulegraph figIdentAdj hwf) 3 = {∅} :=
    fin_canonicalSet_eq figIdentAdj hwf 3 {∅}
      (fun q hq ↦ by
        rcases (by decide : ∀ x : Fin 5, figIdentAdj 3 x = true → x = 0 ∨ x = 1) q hq with
          rfl | rfl
        · exact ZFSet.mem_singleton.mpr hc0
        · exact ZFSet.mem_singleton.mpr hc1)
      (fun z hz ↦ ⟨0, rfl, by rw [ZFSet.mem_singleton.mp hz, hc0]⟩)
  have hc4 : canonicalSet (finRulegraph figIdentAdj hwf) 4 =
      insert (∅ : ZFSet.{0}) {({∅} : ZFSet.{0})} :=
    fin_canonicalSet_eq figIdentAdj hwf 4 _
      (fun q hq ↦ by
        rcases (by decide : ∀ x : Fin 5,
            figIdentAdj 4 x = true → x = 1 ∨ x = 2 ∨ x = 3) q hq with rfl | rfl | rfl
        · exact ZFSet.mem_insert_iff.mpr (.inl hc1)
        · exact ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr hc2))
        · exact ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr hc3)))
      (fun z hz ↦ by
        rcases ZFSet.mem_insert_iff.mp hz with rfl | hz
        · exact ⟨1, rfl, hc1⟩
        · exact ⟨2, rfl, by rw [ZFSet.mem_singleton.mp hz, hc2]⟩)
  let vals : Fin 5 → ℕ := ![0, 0, 1, 1, 2]
  have hle2 : ∀ q : Fin 5, vals q ≤ 2 := by decide
  let α : figIdentG → nimGamegraph (2 : Ordinal.{0}) := fun p ↦
    (nimGamegraphEquiv 2).symm ⟨(vals (p : Fin 5) : ℕ), Set.mem_Iic.mpr (by exact_mod_cast hle2 p)⟩
  have hdec : ∀ (p : Fin 5) (k : Fin 3),
      k.1 < vals p ↔ ∃ q : Fin 5, figIdentAdj p q = true ∧ vals q = k.1 := by decide
  have hopt : IsOptionPreserving figIdentG.digraph (nimGamegraph (2 : Ordinal.{0})).digraph α := by
    intro p; ext w
    rw [Digraph.mem_outNeighborSet_iff, nimGamegraph_adj_iff, Set.mem_image]
    obtain ⟨k, hk⟩ := nim_nat_eq (n := 2) (by simp) w
    have hval : (nimGamegraphEquiv 2 (α p)).1 = ((vals p : ℕ) : Ordinal.{0}) := by
      dsimp only [α]; rw [Equiv.apply_symm_apply]
    have hmem : ∀ q : figIdentG, (q ∈ figIdentG.digraph.outNeighborSet p ∧ α q = w) ↔
        (figIdentAdj p q = true ∧ vals q = k.1) :=
      fun q ↦ and_congr .rfl
        ⟨fun h ↦ Nat.cast_injective (R := Ordinal.{0}) <| by
           rw [← hk, ← h]; dsimp only [α]; rw [Equiv.apply_symm_apply],
         fun h ↦ (nimGamegraphEquiv 2).injective (Subtype.ext (by
           rw [hk]; dsimp only [α]; rw [Equiv.apply_symm_apply]
           exact congrArg Nat.cast h))⟩
    rw [hval, hk]
    exact (Nat.cast_lt.trans (hdec p k)).trans (exists_congr fun q ↦ (hmem q).symm)
  have hsrc : IsSourcePreserving figIdentG (nimGamegraph (2 : Ordinal.{0})) α :=
    (nimGamegraphEquiv 2).injective (Subtype.ext (by
      rw [nimGamegraphEquiv_start]; dsimp only [α]; rw [Equiv.apply_symm_apply]
      change ((vals (4 : Fin 5) : ℕ) : Ordinal.{0}) = 2; simp [vals]))
  exact ⟨hc4, iso_minimumQuotient_of_surjective_isSimple hopt
    ((isSourcePreserving_iff_surjective hopt).mp hsrc) (nimGamegraph_isSimple 2)⟩

/-- The 3-position path gamegraph `2 → 1 → 0` at the end of `fig:slimification`. -/
def figSlim4Gamegraph : Gamegraph.{0} where
  toRulegraph := figSlim4
  start := (2 : Fin 3)
  isSource_start := fun (u : Fin 3) hu ↦ by fin_cases u <;> cases hu
  unique_source := fun (s : Fin 3) hs ↦ by
    fin_cases s <;> first | rfl | exact (hs (1 : Fin 3) rfl).elim | exact (hs (2 : Fin 3) rfl).elim
  reachable := fun (p : Fin 3) ↦ by
    fin_cases p
    · exact .tail (b := (1 : Fin 3)) (.single (rfl : figSlim4Adj 2 1 = true))
        (rfl : figSlim4Adj 1 0 = true)
    · exact .single (rfl : figSlim4Adj 2 1 = true)
    · exact .refl

/-- Option-set identification of `figSlim4Gamegraph` yields `{{∅}}`, which has nim-number `0` yet
is not isomorphic to any nimber gamegraph `★ξ`. -/
theorem figSlim4Gamegraph_canonicalSet_and_not_nim :
    canonicalSet figSlim4Gamegraph.toRulegraph figSlim4Gamegraph.start = ({{∅}} : ZFSet.{0}) ∧
      figSlim4Gamegraph.nimNumber = 0 ∧ (zfSetGamegraph ({{∅}} : ZFSet.{0})).nimNumber = 0 ∧
      ∀ ξ : Ordinal.{0},
        IsEmpty ((zfSetGamegraph ({{∅}} : ZFSet.{0})).digraph.Iso (nimGamegraph ξ).digraph) ∧
        IsEmpty (figSlim4Gamegraph.digraph.Iso (nimGamegraph ξ).digraph) := by
  let hwf : ∀ u v : Fin 3, figSlim4Adj u v = true → v.1 < u.1 := by decide
  have hc0 : canonicalSet (finRulegraph figSlim4Adj hwf) 0 = ∅ :=
    Rulegraph.canonicalSet_eq_empty_of_isTerminal (fin_isTerminal figSlim4Adj hwf 0 (by decide))
  have hc1 : canonicalSet (finRulegraph figSlim4Adj hwf) 1 = {∅} :=
    fin_canonicalSet_eq figSlim4Adj hwf 1 {∅}
      (fun q hq ↦ by
        rcases (by decide : ∀ x : Fin 3, figSlim4Adj 1 x = true → x = 0) q hq with rfl
        exact ZFSet.mem_singleton.mpr hc0)
      (fun z hz ↦ ⟨0, rfl, by rw [ZFSet.mem_singleton.mp hz, hc0]⟩)
  have hc2 : canonicalSet (finRulegraph figSlim4Adj hwf) 2 = ({{∅}} : ZFSet.{0}) :=
    fin_canonicalSet_eq figSlim4Adj hwf 2 {{∅}}
      (fun q hq ↦ by
        rcases (by decide : ∀ x : Fin 3, figSlim4Adj 2 x = true → x = 1) q hq with rfl
        exact ZFSet.mem_singleton.mpr hc1)
      (fun z hz ↦ ⟨1, rfl, by rw [ZFSet.mem_singleton.mp hz, hc1]⟩)
  have hnim0 : (finRulegraph figSlim4Adj hwf).nimNumber 0 = 0 :=
    Rulegraph.nimNumber_eq_zero_of_isSink (fin_isTerminal figSlim4Adj hwf 0 (by decide))
  have hnim1 : (finRulegraph figSlim4Adj hwf).nimNumber 1 = 1 :=
    fin_nimNumber_eq figSlim4Adj hwf 1 1
      (fun q hq ↦ by
        rcases (by decide : ∀ x : Fin 3, figSlim4Adj 1 x = true → x = 0) q hq with rfl
        rw [hnim0]; exact zero_ne_one)
      (fun c hc ↦ ⟨0, rfl, by rw [hnim0]; exact (Order.lt_one_iff.mp hc).symm⟩)
  have hnim2 : (finRulegraph figSlim4Adj hwf).nimNumber 2 = 0 :=
    fin_nimNumber_eq figSlim4Adj hwf 2 0
      (fun q hq ↦ by
        rcases (by decide : ∀ x : Fin 3, figSlim4Adj 2 x = true → x = 1) q hq with rfl
        rw [hnim1]; exact one_ne_zero)
      (fun c hc ↦ (not_lt_zero hc).elim)
  have hzfNim : (zfSetGamegraph ({{∅}} : ZFSet.{0})).nimNumber = 0 := by
    obtain ⟨φ⟩ := minimumQuotient_iso_zfSetGamegraph figSlim4Gamegraph
    have hopt := (Digraph.Iso.isOptionPreserving φ).comp
      (quotient_mk_optionPreserving figSlim4Gamegraph.toRulegraph _)
    have hsrc : IsSourcePreserving figSlim4Gamegraph
        (zfSetGamegraph (canonicalSet figSlim4Gamegraph.toRulegraph figSlim4Gamegraph.start))
        (φ ∘ Quotient.mk _) :=
      (isSourcePreserving_iff_surjective hopt).mpr (φ.surjective.comp Quotient.mk_surjective)
    have hval := (gamegraph_valuations_eq_of_isOptionPreserving_isSourcePreserving hopt hsrc).1
    have hc2' : canonicalSet figSlim4Gamegraph.toRulegraph figSlim4Gamegraph.start =
        ({{∅}} : ZFSet.{0}) := hc2
    have hnim2' : figSlim4Gamegraph.nimNumber = 0 := hnim2
    rw [← hc2', ← hval, hnim2']
  have hs0 : (nimGamegraph (0 : Ordinal.{0})).digraph.IsSink
      (nimGamegraph (0 : Ordinal.{0})).start := fun b hb ↦ by
    rw [nimGamegraph_adj_iff, nimGamegraphEquiv_start] at hb; exact (not_lt_zero hb).elim
  refine ⟨hc2, hnim2, hzfNim, fun ξ ↦ ⟨⟨fun φ ↦ ?_⟩, ⟨fun ψ ↦ ?_⟩⟩⟩
  · have hopt := Digraph.Iso.isOptionPreserving φ
    have hsrc := (isSourcePreserving_iff_surjective hopt).mpr φ.surjective
    have hξ : ξ = 0 := by
      have hval := (gamegraph_valuations_eq_of_isOptionPreserving_isSourcePreserving hopt hsrc).1
      simpa [hzfNim, nimGamegraph_nimNumber] using hval.symm
    subst hξ
    have hsink := (hopt.isSink_iff (zfSetGamegraph ({{∅}} : ZFSet.{0})).start).mp (hsrc ▸ hs0)
    have hmem : ({∅} : ZFSet.{0}) ∈ ZFSetTransClosure ({{∅}} : ZFSet.{0}) :=
      Relation.ReflTransGen.single (ZFSet.mem_singleton.mpr rfl)
    have hadj : (zfSetGamegraph ({{∅}} : ZFSet.{0})).digraph.Adj
        (zfSetGamegraph ({{∅}} : ZFSet.{0})).start
        ((zfSetGamegraphEquiv ({{∅}} : ZFSet.{0})).symm ⟨{∅}, hmem⟩) := by
      rw [zfSetGamegraph_adj_iff]; simp [ZFSet.mem_singleton]
    exact hsink _ hadj
  · have hopt := Digraph.Iso.isOptionPreserving ψ
    have hsrc := (isSourcePreserving_iff_surjective hopt).mpr ψ.surjective
    have hξ : ξ = 0 := by
      have hval := (gamegraph_valuations_eq_of_isOptionPreserving_isSourcePreserving hopt hsrc).1
      have hnim2' : figSlim4Gamegraph.nimNumber = 0 := hnim2
      simpa [hnim2', nimGamegraph_nimNumber] using hval.symm
    subst hξ
    exact (hopt.isSink_iff figSlim4Gamegraph.start).mp (hsrc ▸ hs0) (1 : Fin 3)
      (rfl : figSlim4Adj 2 1 = true)

end Examples

end Papers.arxiv_2312_00650

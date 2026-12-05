module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Clader, Chiara Damiolini, Christopher
   Eur, Daoji Huang, Shiyue Li, "Multimatroids and Rational Curves with Cyclic Action",
   arXiv:2311.09314, https://arxiv.org/abs/2311.09314v2, DOI:
   https://doi.org/10.1093/imrn/rnae069. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09314.ColoredNormalComplex
public import Papers.arxiv_2311_09314.ColoredCubical

import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Examples of Cubical and Pseudo-Cubical Divisors on `Σ^π`

Formalizes Examples 3.6, 3.7, and 3.9 (`ex:cubical`, `ex:sumHnotcubical`) of Clader, Damiolini,
Eur, Huang, and Li, *Multimatroids and Rational Curves with Cyclic Action* (`arXiv:2311.09314`,
compiled source `CDEHLV2.tex`).

## Main declarations

- `exCubical_hfib`, `exCubical_coeff`, `exCubical_isCubical`, `exCubical_volPi`,
  `exCubical_coloredDeg` (`ex:cubical`, `eq:SigmaB2cubical`).
- `exNonuniformPi`, `exNonuniform_hfib`, `exNonuniform_coeff`,
  `exNonuniform_isPseudoCubical_not_isCubical` (`ex:sumHnotcubical`).
-/

@[expose] public section

namespace Papers.arxiv_2311_09314

open Multimatroid SimplicialFan

section Examples

private lemma fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  rcases k with ⟨_ | _ | _, _⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma card_colored_inter_eq_of_fin2 {E : Type} [Fintype E] [DecidableEq E]
    (π : E → Fin 2) (e : E) :
    (Finset.univ.filter fun U : NonemptyColored π ↦ e ∈ U.1.1).card =
      1 + (fiber π (if π e = 0 then 1 else 0)).card := by
  let j : Fin 2 := if π e = 0 then 1 else 0
  have hjne : j ≠ π e := by
    rcases fin2_cases (π e) with h | h <;> simp [j, h]
  let singles : Finset (NonemptyColored π) := {NonemptyColored.singleton π e}
  let pairs : Finset (NonemptyColored π) := (fiber π j).attach.image fun x ↦
    ⟨⟨{e, x.1}, (isColored_singleton π x.1).insert_iff.mpr fun y hy hpy ↦ by
      rw [Finset.mem_singleton.mp hy] at hpy
      exact absurd ((mem_fiber.mp x.2).symm.trans hpy) hjne⟩, Finset.insert_nonempty e _⟩
  have hdisj : Disjoint singles pairs := by
    rw [Finset.disjoint_left]; intro U hU1 hU2
    rw [Finset.mem_singleton.mp hU1] at hU2
    obtain ⟨x, _, hEq⟩ := Finset.mem_image.mp hU2
    have hset : ({e, x.1} : Finset E) = {e} := congrArg (fun S : NonemptyColored π ↦ S.1.1) hEq
    have hx : x.1 ∈ ({e} : Finset E) :=
      hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact hjne ((mem_fiber.mp x.2).symm.trans (congrArg π (Finset.mem_singleton.mp hx)))
  have hEq : Finset.univ.filter (fun U : NonemptyColored π ↦ e ∈ U.1.1) = singles ∪ pairs := by
    ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_attach, true_and, singles, pairs]
    constructor
    · intro heU
      have hcard : U.1.1.card ≤ 2 := by simpa using U.card_le
      have hpos : 1 ≤ U.1.1.card := U.card_pos
      rcases (Nat.le_iff_lt_or_eq.mp hcard) with hlt | h2
      · left
        have h1 : U.1.1.card = 1 := by omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
        have hxe : e = x := Finset.mem_singleton.mp (hx ▸ heU)
        exact Subtype.ext (ColoredFinset.ext (by rw [hx, ← hxe]; rfl))
      · right
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
          (by rw [Finset.card_erase_of_mem heU, h2] : (U.1.1.erase e).card = 1)
        obtain ⟨hxe, hxU⟩ := Finset.mem_erase.mp (hx.symm ▸ Finset.mem_singleton_self x)
        have hpx : π x = j := by
          have hne : π x ≠ π e := fun h ↦ hxe (U.1.isColored hxU heU h)
          rcases fin2_cases (π x) with h1 | h1 <;>
            rcases fin2_cases (π e) with h2 | h2 <;> simp_all [j]
        refine ⟨⟨x, mem_fiber.mpr hpx⟩, Subtype.ext (ColoredFinset.ext ?_)⟩
        ext y; simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hye : y = e
        · subst hye; simp [heU]
        · have hyer : y ∈ U.1.1.erase e ↔ y = x := by rw [hx, Finset.mem_singleton]
          simp [hye, ← hyer, Finset.mem_erase]
    · rintro (rfl | ⟨x, rfl⟩) <;> simp
  rw [hEq, Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
    Finset.card_image_of_injective _ (fun x₁ x₂ h ↦ by
      have hset : ({e, x₁.1} : Finset E) = {e, x₂.1} :=
        congrArg (fun S : NonemptyColored π ↦ S.1.1) h
      have hx1 : x₁.1 ∈ ({e, x₂.1} : Finset E) :=
        hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp hx1 with h1e | h12
      · exact False.elim (hjne ((mem_fiber.mp x₁.2).symm.trans (congrArg π h1e)))
      · exact Subtype.ext (Finset.mem_singleton.mp h12)),
    Finset.card_attach]

private lemma hCoordEquiv_symm_ones_fin2 {E : Type} [Fintype E] [DecidableEq E]
    (π : E → Fin 2) (S : NonemptyColored π) :
    (hCoordEquiv π).symm (fun _ ↦ (1 : ℝ)) S =
      if h1 : S.1.1.card = 1 then
        let e := (Finset.card_eq_one.mp h1).choose
        (1 + (fiber π (if π e = 0 then 1 else 0)).card : ℝ)
      else
        (1 + (fiber π 0).card + (fiber π 1).card : ℝ) := by
  rw [hCoordEquiv_symm_apply]
  have hsum_card : ∑ U : NonemptyColored π with (S.1.1 ∩ U.1.1).Nonempty, (1 : ℝ) =
      ((Finset.univ.filter fun U : NonemptyColored π ↦ (S.1.1 ∩ U.1.1).Nonempty).card : ℝ) := by
    simp
  rw [hsum_card]
  split_ifs with h1
  · let e := (Finset.card_eq_one.mp h1).choose
    have hSe : S.1.1 = {e} := (Finset.card_eq_one.mp h1).choose_spec
    have hfil : Finset.univ.filter (fun U : NonemptyColored π ↦ (S.1.1 ∩ U.1.1).Nonempty) =
        Finset.univ.filter (fun U : NonemptyColored π ↦ e ∈ U.1.1) := by
      ext U; simp [hSe, Finset.Nonempty]
    rw [hfil, card_colored_inter_eq_of_fin2 π e]; push_cast; rfl
  · have h2 : S.1.1.card = 2 := by
      have hpos := S.card_pos
      have hle : S.1.1.card ≤ 2 := by simpa using S.card_le
      omega
    obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp h2
    have hneπ : π a ≠ π b := fun h ↦ hab (S.1.isColored (by simp [hSab]) (by simp [hSab]) h)
    let Fa := Finset.univ.filter (fun U : NonemptyColored π ↦ a ∈ U.1.1)
    let Fb := Finset.univ.filter (fun U : NonemptyColored π ↦ b ∈ U.1.1)
    have hunion : Finset.univ.filter (fun U : NonemptyColored π ↦ (S.1.1 ∩ U.1.1).Nonempty) =
        Fa ∪ Fb := by
      ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.Nonempty, Finset.mem_inter, hSab, Finset.mem_insert, Finset.mem_singleton, Fa, Fb]
      exact ⟨fun ⟨x, hx, hxU⟩ ↦ hx.elim (fun h ↦ Or.inl (h ▸ hxU)) (fun h ↦ Or.inr (h ▸ hxU)),
        fun h ↦ h.elim (fun ha ↦ ⟨a, Or.inl rfl, ha⟩) (fun hb ↦ ⟨b, Or.inr rfl, hb⟩)⟩
    have hinter : Fa ∩ Fb = {S} := by
      ext U; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fa, Fb]
      constructor
      · rintro ⟨haU, hbU⟩
        have hsub : S.1.1 ⊆ U.1.1 := by
          rw [hSab]; intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hUle : U.1.1.card ≤ 2 := by simpa using U.card_le
        exact Subtype.ext (ColoredFinset.ext (Finset.eq_of_subset_of_card_le hsub (by omega)).symm)
      · rintro rfl; simp [hSab]
    have hcard_u : (Fa ∪ Fb).card + 1 = Fa.card + Fb.card := by
      have := Finset.card_union_add_card_inter Fa Fb
      rw [hinter, Finset.card_singleton] at this; exact this
    rw [hunion, show (Fa ∪ Fb).card = Fa.card + Fb.card - 1 by omega,
      card_colored_inter_eq_of_fin2 π a, card_colored_inter_eq_of_fin2 π b]
    have hfibs : (fiber π (if π a = 0 then 1 else 0)).card +
        (fiber π (if π b = 0 then 1 else 0)).card = (fiber π 0).card + (fiber π 1).card := by
      rcases fin2_cases (π a) with ha | ha <;>
        rcases fin2_cases (π b) with hb | hb <;> simp_all [add_comm]
    have hnat : 1 + (fiber π (if π a = 0 then 1 else 0)).card +
        (1 + (fiber π (if π b = 0 then 1 else 0)).card) - 1 =
        1 + (fiber π 0).card + (fiber π 1).card := by omega
    rw [hnat]; push_cast; rfl

/-- Fiber-size lower bound for the uniform example `Prod.snd : Bool × Fin 2 → Fin 2`
(`ex:cubical`). -/
theorem exCubical_hfib : ∀ i : Fin 2, 2 ≤ (fiber (Prod.snd : Bool × Fin 2 → Fin 2) i).card := by
  intro i
  have hcard : (fiber (Prod.snd : Bool × Fin 2 → Fin 2) i).card = 2 := by
    have hEq : fiber (Prod.snd : Bool × Fin 2 → Fin 2) i = {(false, i), (true, i)} := by
      ext ⟨b, j⟩; cases b <;> simp [eq_comm]
    rw [hEq, Finset.card_pair (by simp)]
  omega

/-- **Example 3.6 (`eq:SigmaB2cubical`)**: for `π = Prod.snd : Bool × Fin 2 → Fin 2`, the
`x_S`-coefficients of `D = ∑ h_S` are `3` for `|S| = 1` and `5` for `|S| = 2`. -/
theorem exCubical_coeff (S : NonemptyColored (Prod.snd : Bool × Fin 2 → Fin 2)) :
    (hCoordEquiv (Prod.snd : Bool × Fin 2 → Fin 2)).symm (fun _ ↦ (1 : ℝ)) S =
      if S.1.1.card = 1 then 3 else 5 := by
  let π : Bool × Fin 2 → Fin 2 := Prod.snd
  have hfcard : ∀ i : Fin 2, (fiber π i).card = 2 := fun i ↦ by
    have hEq : fiber π i = {(false, i), (true, i)} := by ext ⟨b, j⟩; cases b <;> simp [π, eq_comm]
    rw [hEq, Finset.card_pair (by simp)]
  rw [hCoordEquiv_symm_ones_fin2 π S]
  split_ifs with h1 <;> simp [hfcard] <;> norm_num

/-- **Examples 3.6 & 3.9 (`ex:cubical`)**: on `π = Prod.snd : Bool × Fin 2 → Fin 2`, the divisor
`D = ∑ h_S` is cubical. -/
theorem exCubical_isCubical :
    (coloredRealizedFan (Prod.snd : Bool × Fin 2 → Fin 2) exCubical_hfib).IsCubical
      ((hCoordEquiv (Prod.snd : Bool × Fin 2 → Fin 2)).symm (fun _ ↦ (1 : ℝ))) := by
  let π : Bool × Fin 2 → Fin 2 := Prod.snd
  let c := (hCoordEquiv π).symm (fun _ ↦ (1 : ℝ))
  rw [isCubical_coloredRealizedFan_iff,
    isStrictChainConcaveMono_iff_steps (surjective_of_two_le_card_fiber exCubical_hfib)]
  have hc_val : ∀ S : ColoredFinset π,
      cExt c S = if S.1.card = 0 then 0 else if S.1.card = 1 then 3 else 5 := fun S ↦ by
    by_cases hne : S.1.Nonempty
    · have hne0 : S.1.card ≠ 0 := (Finset.card_pos.mpr hne).ne'
      have hce : cExt c S = c ⟨S, hne⟩ := cExt_of_nonempty c ⟨S, hne⟩
      rw [hce]; dsimp only [c]; rw [exCubical_coeff]
      simp only [hne0, ↓reduceIte]
    · have h0 : S.1.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      have hbot : S = ⊥ := ColoredFinset.ext (Finset.not_nonempty_iff_eq_empty.mp hne)
      rw [hbot, cExt_bot]; simp
  refine ⟨fun S₀ S₁ S₂ _ _ hc1 hc2 ↦ ?_, fun S₀ S₁ _ hc1 ↦ ?_⟩
  · have hle2 : S₂.1.card ≤ 2 := by simpa using S₂.isColored.card_le
    have h0 : S₀.1.card = 0 := by omega
    have h1 : S₁.1.card = 1 := by omega
    have h2 : S₂.1.card = 2 := by omega
    rw [hc_val S₀, hc_val S₁, hc_val S₂, h0, h1, h2]; norm_num
  · have hle2 : S₁.1.card ≤ 2 := by simpa using S₁.isColored.card_le
    have h01 : S₀.1.card = 0 ∨ S₀.1.card = 1 := by omega
    rcases h01 with h0 | h0
    · rw [hc_val S₀, hc_val S₁, h0, show S₁.1.card = 1 by omega]; norm_num
    · rw [hc_val S₀, hc_val S₁, h0, show S₁.1.card = 2 by omega]; norm_num

/-- **Example 3.6 (`ex:cubical`)**: for `π = Prod.snd : Bool × Fin 2 → Fin 2` and `D = ∑ h_S`,
the normal complex volume equals `68`. -/
theorem exCubical_volPi :
    volPi (Prod.snd : Bool × Fin 2 → Fin 2) exCubical_hfib
      ((hCoordEquiv (Prod.snd : Bool × Fin 2 → Fin 2)).symm (fun _ ↦ (1 : ℝ))) = 68 := by
  let π : Bool × Fin 2 → Fin 2 := Prod.snd
  let c := (hCoordEquiv π).symm (fun _ ↦ (1 : ℝ))
  let F := coloredRealizedFan π exCubical_hfib
  have hT_vol : ∀ T ∈ maxColoredFinset π,
      volT π exCubical_hfib T (⋃ σ ∈ maxChainsWithTop π T, F.conePolytope σ c) = 17 := by
    intro T hTmem
    have hT : IsMaxColored π T.1 := (mem_maxColoredFinset_iff).mp hTmem
    have hTcard : T.1.card = 2 := by simpa using hT.card_eq
    obtain ⟨a, b, hab, hTab⟩ := Finset.card_eq_two.mp hTcard
    have haT : a ∈ T.1 := by simp [hTab]
    have hbT : b ∈ T.1 := by simp [hTab]
    let Sa : NonemptyColored π := NonemptyColored.singleton π a
    let Sb : NonemptyColored π := NonemptyColored.singleton π b
    let ST : NonemptyColored π := ⟨T, ⟨a, haT⟩⟩
    have hST_card : ST.1.1.card = 2 := hTcard
    let σa : Finset (NonemptyColored π) := {Sa, ST}
    let σb : Finset (NonemptyColored π) := {Sb, ST}
    have hSaT : Sa.1.1 ⊆ T.1 := Finset.singleton_subset_iff.mpr haT
    have hSbT : Sb.1.1 ⊆ T.1 := Finset.singleton_subset_iff.mpr hbT
    have hSa_ne_ST : Sa ≠ ST := fun h ↦ by
      have := congrArg (fun S : NonemptyColored π ↦ S.1.1.card) h; simp [Sa, ST, hTcard] at this
    have hSb_ne_ST : Sb ≠ ST := fun h ↦ by
      have := congrArg (fun S : NonemptyColored π ↦ S.1.1.card) h; simp [Sb, ST, hTcard] at this
    have hσaT : σa ∈ maxChainsWithTop π T := by
      rw [mem_maxChainsWithTop_iff, mem_maxChains_iff]
      refine ⟨⟨fun U hU V hV ↦ ?_, by rw [Finset.card_pair hSa_ne_ST]; simp⟩, fun U hU ↦ ?_⟩
      · simp only [σa, Finset.mem_insert, Finset.mem_singleton] at hU hV
        rcases hU with rfl | rfl <;> rcases hV with rfl | rfl
        · exact Or.inl Finset.Subset.rfl
        · exact Or.inl hSaT
        · exact Or.inr hSaT
        · exact Or.inl Finset.Subset.rfl
      · simp only [σa, Finset.mem_insert, Finset.mem_singleton] at hU
        rcases hU with rfl | rfl
        · exact hSaT
        · exact Finset.Subset.rfl
    have hσbT : σb ∈ maxChainsWithTop π T := by
      rw [mem_maxChainsWithTop_iff, mem_maxChains_iff]
      refine ⟨⟨fun U hU V hV ↦ ?_, by rw [Finset.card_pair hSb_ne_ST]; simp⟩, fun U hU ↦ ?_⟩
      · simp only [σb, Finset.mem_insert, Finset.mem_singleton] at hU hV
        rcases hU with rfl | rfl <;> rcases hV with rfl | rfl
        · exact Or.inl Finset.Subset.rfl
        · exact Or.inl hSbT
        · exact Or.inr hSbT
        · exact Or.inl Finset.Subset.rfl
      · simp only [σb, Finset.mem_insert, Finset.mem_singleton] at hU
        rcases hU with rfl | rfl
        · exact hSbT
        · exact Finset.Subset.rfl
    let Q : Set (↥T.1 → ℝ) := {y | (∀ e, 0 ≤ y e) ∧ (∀ e, y e ≤ 3) ∧ ∑ e : ↥T.1, y e ≤ 5}
    have himg_eq : coordT π exCubical_hfib T ''
        (⋃ σ ∈ maxChainsWithTop π T, F.conePolytope σ c) = Q := by
      rw [Set.image_iUnion₂]
      have hcard_univ : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
      ext y; simp only [Set.mem_iUnion, Q, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨σ, hσT, hy⟩
        rw [coordT_image_conePolytope_eq π exCubical_hfib hT hσT c] at hy
        let hσ := (mem_maxChainsWithTop_iff.mp hσT).1
        let eT := chainElemEquiv hT hσT
        have hc0 : c (chainMem hσ ⟨0, by omega⟩) = 3 := by
          have hc0c := chainMem_card hσ ⟨0, by omega⟩
          dsimp only [c]
          rw [exCubical_coeff]
          change (if (chainMem hσ ⟨0, by omega⟩).1.1.card = 1 then 3 else 5) = 3
          rw [hc0c]; norm_num
        have hc1 : c (chainMem hσ ⟨1, by omega⟩) = 5 := by
          have hc1c := chainMem_card hσ ⟨1, by omega⟩
          dsimp only [c]
          rw [exCubical_coeff]
          change (if (chainMem hσ ⟨1, by omega⟩).1.1.card = 1 then 3 else 5) = 5
          rw [hc1c]; norm_num
        refine ⟨fun e ↦ by simpa [eT] using hy.1 (eT.symm e), fun e ↦ ?_, ?_⟩
        · have hle0 := hy.2.1 ⟨0, by omega⟩ (eT.symm e) (Fin.zero_le _)
          have hbd0 := hy.2.2 ⟨0, by omega⟩
          have hfil0 : Finset.univ.filter (fun i : Fin (Fintype.card (Fin 2)) ↦
              i ≤ ⟨0, by omega⟩) = {⟨0, by omega⟩} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff, Fin.le_def]
            omega
          rw [hfil0, Finset.sum_singleton, hc0] at hbd0
          rw [eT.apply_symm_apply] at hle0; linarith
        · have hbd1 := hy.2.2 ⟨1, by omega⟩
          have hfil1 : Finset.univ.filter (fun i : Fin (Fintype.card (Fin 2)) ↦
              i ≤ ⟨1, by omega⟩) = Finset.univ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
            omega
          rw [hfil1, hc1, eT.sum_comp] at hbd1; exact hbd1
      · rintro ⟨hnn, hle3, hsum5⟩
        have hmem_of : ∀ (σ : Finset (NonemptyColored π)) (hσT : σ ∈ maxChainsWithTop π T),
            y (chainElemEquiv hT hσT ⟨1, by omega⟩) ≤
              y (chainElemEquiv hT hσT ⟨0, by omega⟩) →
            y ∈ coordT π exCubical_hfib T '' F.conePolytope σ c := by
          intro σ hσT hord
          rw [coordT_image_conePolytope_eq π exCubical_hfib hT hσT c]
          let hσ := (mem_maxChainsWithTop_iff.mp hσT).1
          let eT := chainElemEquiv hT hσT
          refine ⟨fun k ↦ hnn _, fun i j hij ↦ ?_, fun k ↦ ?_⟩
          · fin_cases i <;> fin_cases j
            · exact le_rfl
            · exact hord
            · exact absurd hij (by decide)
            · exact le_rfl
          · fin_cases k
            · have hfil0 : Finset.univ.filter (fun i : Fin (Fintype.card (Fin 2)) ↦
                  i ≤ ⟨0, by omega⟩) = {⟨0, by omega⟩} := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  Fin.ext_iff, Fin.le_def]
                omega
              rw [hfil0, Finset.sum_singleton]
              have hc0c := chainMem_card hσ ⟨0, by omega⟩
              dsimp only [c]
              rw [exCubical_coeff]
              change _ ≤ if (chainMem hσ ⟨0, by omega⟩).1.1.card = 1 then 3 else 5
              rw [hc0c]; norm_num; exact hle3 _
            · have hfil1 : Finset.univ.filter (fun i : Fin (Fintype.card (Fin 2)) ↦
                  i ≤ ⟨1, by omega⟩) = Finset.univ := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
                omega
              rw [hfil1, eT.sum_comp]
              have hc1c := chainMem_card hσ ⟨1, by omega⟩
              dsimp only [c]
              rw [exCubical_coeff]
              change _ ≤ if (chainMem hσ ⟨1, by omega⟩).1.1.card = 1 then 3 else 5
              rw [hc1c]; norm_num; exact hsum5
        have hσa0 : chainElemEquiv hT hσaT ⟨0, by omega⟩ = ⟨a, haT⟩ := by
          apply Subtype.ext
          have hmem0 := chainElem_mem_succ (mem_maxChainsWithTop_iff.mp hσaT).1 ⟨0, by omega⟩
          rw [chainSet_succ] at hmem0
          have heq : chainMem (mem_maxChainsWithTop_iff.mp hσaT).1 ⟨0, by omega⟩ = Sa :=
            (chainMem_unique (mem_maxChainsWithTop_iff.mp hσaT).1 (by simp [σa])
              (by simp [Sa])).symm
          rw [heq] at hmem0; exact Finset.mem_singleton.mp hmem0
        have hσa1 : chainElemEquiv hT hσaT ⟨1, by omega⟩ = ⟨b, hbT⟩ := by
          have hne01 : chainElemEquiv hT hσaT ⟨1, by omega⟩ ≠ ⟨a, haT⟩ := by
            rw [← hσa0]
            exact (chainElemEquiv hT hσaT).injective.ne (by simp [Fin.ext_iff])
          set x := (chainElemEquiv hT hσaT ⟨1, by omega⟩).1
          have hmem : x ∈ ({a, b} : Finset _) := by
            rw [← hTab]; exact (chainElemEquiv hT hσaT ⟨1, by omega⟩).2
          rw [Finset.mem_insert, Finset.mem_singleton] at hmem
          exact Subtype.ext (hmem.resolve_left fun h ↦ hne01 (Subtype.ext h))
        have hσb0 : chainElemEquiv hT hσbT ⟨0, by omega⟩ = ⟨b, hbT⟩ := by
          apply Subtype.ext
          have hmem0 := chainElem_mem_succ (mem_maxChainsWithTop_iff.mp hσbT).1 ⟨0, by omega⟩
          rw [chainSet_succ] at hmem0
          have heq : chainMem (mem_maxChainsWithTop_iff.mp hσbT).1 ⟨0, by omega⟩ = Sb :=
            (chainMem_unique (mem_maxChainsWithTop_iff.mp hσbT).1 (by simp [σb])
              (by simp [Sb])).symm
          rw [heq] at hmem0; exact Finset.mem_singleton.mp hmem0
        have hσb1 : chainElemEquiv hT hσbT ⟨1, by omega⟩ = ⟨a, haT⟩ := by
          have hne01 : chainElemEquiv hT hσbT ⟨1, by omega⟩ ≠ ⟨b, hbT⟩ := by
            rw [← hσb0]
            exact (chainElemEquiv hT hσbT).injective.ne (by simp [Fin.ext_iff])
          set x := (chainElemEquiv hT hσbT ⟨1, by omega⟩).1
          have hmem : x ∈ ({a, b} : Finset _) := by
            rw [← hTab]; exact (chainElemEquiv hT hσbT ⟨1, by omega⟩).2
          rw [Finset.mem_insert, Finset.mem_singleton] at hmem
          exact Subtype.ext (hmem.resolve_right fun h ↦ hne01 (Subtype.ext h))
        rcases le_total (y ⟨b, hbT⟩) (y ⟨a, haT⟩) with hba | hab'
        · exact ⟨σa, hσaT, hmem_of σa hσaT (by rw [hσa0, hσa1]; exact hba)⟩
        · exact ⟨σb, hσbT, hmem_of σb hσbT (by rw [hσb0, hσb1]; exact hab')⟩
    change (T.1.card.factorial : ℝ) *
        MeasureTheory.volume.real
          (coordT π exCubical_hfib T '' ⋃ σ ∈ maxChainsWithTop π T, F.conePolytope σ c) =
      17
    rw [himg_eq, hTcard]
    let Sq : Set (↥T.1 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 3
    let flip : (↥T.1 → ℝ) → (↥T.1 → ℝ) := fun y e ↦ 3 - y e
    let Δ : Set (↥T.1 → ℝ) := {z : ↥T.1 → ℝ | (∀ e, 0 ≤ z e) ∧ ∑ e : ↥T.1, z e ≤ 1}
    let C : Set (↥T.1 → ℝ) := flip ⁻¹' Δ
    have hsum_pair : ∀ f : ↥T.1 → ℝ, ∑ e : ↥T.1, f e = f ⟨a, haT⟩ + f ⟨b, hbT⟩ := fun f ↦ by
      have huniv : (Finset.univ : Finset ↥T.1) = {⟨a, haT⟩, ⟨b, hbT⟩} := by
        ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          Subtype.mk.injEq, true_iff]
        exact Finset.mem_insert.mp (hTab ▸ hx) |>.imp_right Finset.mem_singleton.mp
      rw [huniv, Finset.sum_pair (fun h ↦ hab (congrArg Subtype.val h))]
    have hSq_eq : Q ∪ C = Sq := by
      ext y; simp only [Set.mem_union, Q, C, Δ, flip, Set.mem_preimage, Set.mem_ofPred_eq,
        Sq, Set.mem_univ_pi, Set.mem_Icc]
      constructor
      · rintro (⟨h0, h3, _⟩ | ⟨h0, h1⟩) e
        · exact ⟨h0 e, h3 e⟩
        · have h3a : y ⟨a, haT⟩ ≤ 3 := by linarith [h0 ⟨a, haT⟩]
          have h3b : y ⟨b, hbT⟩ ≤ 3 := by linarith [h0 ⟨b, hbT⟩]
          rw [hsum_pair] at h1
          have he : e.1 ∈ ({a, b} : Finset _) := by rw [← hTab]; exact e.2
          rcases Finset.mem_insert.mp he with hae | hbe
          · have : e = ⟨a, haT⟩ := Subtype.ext hae; rw [this]; constructor <;> linarith
          · have : e = ⟨b, hbT⟩ := Subtype.ext (Finset.mem_singleton.mp hbe)
            rw [this]; constructor <;> linarith
      · intro h
        by_cases hs : ∑ e : ↥T.1, y e ≤ 5
        · exact Or.inl ⟨fun e ↦ (h e).1, fun e ↦ (h e).2, hs⟩
        · right; refine ⟨fun e ↦ sub_nonneg.mpr (h e).2, ?_⟩
          rw [hsum_pair] at hs ⊢; linarith
    have hΔ_eq : Δ = convexHull ℝ (insert (0 : ↥T.1 → ℝ)
        (Set.range fun e : ↥T.1 ↦ Pi.single e (1 : ℝ))) := by
      refine Set.Subset.antisymm ?_ (convexHull_min ?_ fun x ⟨hx0, hxs⟩ y ⟨hy0, hys⟩ s t hs ht hst ↦
        ⟨fun e ↦ add_nonneg (mul_nonneg hs (hx0 e)) (mul_nonneg ht (hy0 e)), by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]; nlinarith⟩)
      · intro z ⟨hz0, hzs⟩
        let w : Option ↥T.1 → ℝ := fun o ↦ match o with | none => 1 - ∑ e, z e | some e => z e
        let pts : Option ↥T.1 → (↥T.1 → ℝ) := fun o ↦
          match o with | none => 0 | some e => Pi.single e 1
        have hwsum : ∑ o : Option ↥T.1, w o = 1 := by rw [Fintype.sum_option]; dsimp [w]; ring
        have hcm := Finset.centerMass_mem_convexHull (R := ℝ) (Finset.univ : Finset (Option ↥T.1))
          (w := w) (z := pts)
          (s := insert (0 : ↥T.1 → ℝ) (Set.range fun e : ↥T.1 ↦ Pi.single e (1 : ℝ)))
          (fun o _ ↦ by
            cases o with
            | none => exact sub_nonneg.mpr hzs
            | some e => exact hz0 e)
          (by rw [hwsum]; positivity)
          (fun o _ ↦ by
            cases o with
            | none => exact Set.mem_insert _ _
            | some e => exact Set.mem_insert_of_mem _ (Set.mem_range.mpr ⟨e, rfl⟩))
        have heq : Finset.univ.centerMass w pts = z := by
          rw [Finset.centerMass, hwsum, inv_one, one_smul, Fintype.sum_option]
          dsimp [w, pts]; rw [smul_zero, zero_add]
          ext e; rw [Finset.sum_apply, Finset.sum_eq_single e] <;> simp +contextual [Ne.symm]
        rwa [heq] at hcm
      · rintro _ (rfl | ⟨e, rfl⟩)
        · exact ⟨fun _ ↦ le_rfl, by simp⟩
        · exact ⟨fun e' ↦ by by_cases h : e' = e <;> simp [h], by simp⟩
    have hΔ_meas : MeasurableSet Δ := by
      rw [hΔ_eq]
      exact ((Set.finite_range _).insert 0).isCompact_convexHull (𝕜 := ℝ) |>.isClosed.measurableSet
    have hC_meas : MeasurableSet C := hΔ_meas.preimage
      (continuous_pi fun e ↦ continuous_const.sub (continuous_apply e)).measurable
    have hvol_C : MeasureTheory.volume C = MeasureTheory.volume Δ := by
      let negLM : (↥T.1 → ℝ) →ₗ[ℝ] (↥T.1 → ℝ) := -LinearMap.id
      have hpre : C = (fun y : ↥T.1 → ℝ ↦ (fun _ ↦ (-3 : ℝ)) + y) ⁻¹' (negLM '' Δ) := by
        ext y; simp only [C, Set.mem_preimage, Set.mem_image, negLM, LinearMap.neg_apply,
          LinearMap.id_apply]
        constructor
        · intro hy; refine ⟨flip y, hy, ?_⟩; ext e; simp [flip]; ring
        · rintro ⟨z, hz, hzEq⟩
          have hzf : flip y = z := by
            ext e; have he := congrFun hzEq e
            simp only [Pi.neg_apply, Pi.add_apply] at he
            simp only [flip]; linarith
          rwa [hzf]
      rw [hpre, MeasureTheory.measure_preimage_add, MeasureTheory.Measure.addHaar_image_linearMap]
      have hdet : LinearMap.det negLM = (-1 : ℝ) ^ Module.finrank ℝ (↥T.1 → ℝ) := by
        have hsm : negLM = (-1 : ℝ) • (LinearMap.id : (↥T.1 → ℝ) →ₗ[ℝ] _) := by
          ext; simp [negLM]
        rw [hsm, LinearMap.det_smul, LinearMap.det_id, mul_one]
      rw [hdet, abs_pow, abs_neg, abs_one, one_pow, ENNReal.ofReal_one, one_mul]
    have hvol_Δ_real : MeasureTheory.volume.real Δ = 1 / 2 := by
      have h1 := factorial_mul_volume_stdSimplex (α := ↥T.1)
      rw [Fintype.card_coe, hTcard, ← hΔ_eq] at h1
      norm_num at h1; linarith
    have hvol_Sq : MeasureTheory.volume Sq = ENNReal.ofReal 9 := by
      change MeasureTheory.Measure.pi
          (fun _ : ↥T.1 ↦ (MeasureTheory.volume : MeasureTheory.Measure ℝ))
          (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 3) = _
      rw [MeasureTheory.Measure.pi_pi]
      simp [Real.volume_Icc, hTcard]
      norm_num
    have hvol_inter : MeasureTheory.volume (Q ∩ C) = 0 := by
      let L : (↥T.1 → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun y ↦ ∑ e : ↥T.1, y e
          map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
      let v0 : ↥T.1 → ℝ := Pi.single ⟨a, haT⟩ 5
      have hsub : Q ∩ C ⊆ (fun y ↦ (-v0) + y) ⁻¹' (LinearMap.ker L : Set (↥T.1 → ℝ)) := by
        rintro y ⟨⟨_, _, hle5⟩, ⟨_, hge5⟩⟩
        change ∑ e : ↥T.1, ((-v0) + y) e = 0
        rw [show ∑ e : ↥T.1, ((-v0) + y) e = (∑ e : ↥T.1, y e) - 5 by
          simp [v0, Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring]
        rw [hsum_pair] at hle5 hge5 ⊢; linarith
      refine MeasureTheory.measure_mono_null hsub ?_
      rw [MeasureTheory.measure_preimage_add]
      exact MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume _ fun htop ↦ by
        have hmem : Pi.single ⟨a, haT⟩ (1 : ℝ) ∈ LinearMap.ker L := htop ▸ trivial
        change ∑ e : ↥T.1, (Pi.single ⟨a, haT⟩ (1 : ℝ) : ↥T.1 → ℝ) e = 0 at hmem
        simp at hmem
    have hadd := MeasureTheory.measure_union_add_inter (μ := MeasureTheory.volume) (s := Q) (t := C)
      hC_meas
    rw [hSq_eq, hvol_Sq, hvol_inter, add_zero] at hadd
    have hQ_fin : MeasureTheory.volume Q ≠ ⊤ :=
      (lt_of_le_of_lt (MeasureTheory.measure_mono (Set.subset_union_left (s := Q) (t := C)))
        (by rw [hSq_eq, hvol_Sq]; exact ENNReal.ofReal_lt_top)).ne
    have hC_fin : MeasureTheory.volume C ≠ ⊤ := by
      rw [hvol_C, hΔ_eq]
      exact ((Set.finite_range _).insert 0).isCompact_convexHull (𝕜 := ℝ) |>.measure_lt_top.ne
    have hadd_real : MeasureTheory.volume.real Q + MeasureTheory.volume.real C = 9 := by
      rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
        ← ENNReal.toReal_add hQ_fin hC_fin, ← hadd, ENNReal.toReal_ofReal (by norm_num)]
    have hC_real : MeasureTheory.volume.real C = 1 / 2 := by
      rw [MeasureTheory.measureReal_def, hvol_C, ← MeasureTheory.measureReal_def, hvol_Δ_real]
    have hQ_real : MeasureTheory.volume.real Q = 17 / 2 := by linarith
    rw [hQ_real]; norm_num
  change (∑ T ∈ maxColoredFinset π,
      volT π exCubical_hfib T (⋃ σ ∈ maxChainsWithTop π T, F.conePolytope σ c)) = 68
  rw [Finset.sum_congr rfl hT_vol, Finset.sum_const, nsmul_eq_mul]
  have hcard4 : (maxColoredFinset π).card = 4 := by
    let f : Bool × Bool → ColoredFinset π := fun p ↦
      ⟨{(p.1, (0 : Fin 2)), (p.2, (1 : Fin 2))}, by
        rw [isColored_insert_iff]; refine ⟨isColored_singleton π _, fun x hx hpx ↦ ?_⟩
        rw [Finset.mem_singleton.mp hx] at hpx; simp [π] at hpx⟩
    have hbij : (maxColoredFinset π).card = (Finset.univ : Finset (Bool × Bool)).card :=
      (Finset.card_bij (fun p _ ↦ f p)
        (fun p _ ↦ by
          rw [mem_maxColoredFinset_iff, isMaxColored_iff_isColored_and_card_eq]
          refine ⟨(f p).isColored, ?_⟩
          change ({(p.1, (0 : Fin 2)), (p.2, (1 : Fin 2))} : Finset (Bool × Fin 2)).card = _
          rw [Finset.card_pair (by intro h; have := congrArg Prod.snd h; simp at this)]
          simp)
        (fun p₁ _ p₂ _ hEq ↦ by
          have hset : ({(p₁.1, (0 : Fin 2)), (p₁.2, (1 : Fin 2))} : Finset (Bool × Fin 2)) =
              {(p₂.1, 0), (p₂.2, 1)} := congrArg ColoredFinset.val hEq
          have h0 : (p₁.1, (0 : Fin 2)) ∈ ({(p₂.1, (0 : Fin 2)), (p₂.2, 1)} : Finset _) :=
            hset ▸ Finset.mem_insert_self _ _
          have h1 : (p₁.2, (1 : Fin 2)) ∈ ({(p₂.1, (0 : Fin 2)), (p₂.2, 1)} : Finset _) :=
            hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h0 h1
          exact Prod.ext (h0.resolve_right (by simp)).1 (h1.resolve_left (by simp)).1)
        (fun T hTmem ↦ by
          have hT := (mem_maxColoredFinset_iff).mp hTmem
          obtain ⟨⟨b0, i0⟩, h0T, hi0⟩ := hT.surjOn (Set.mem_univ (0 : Fin 2))
          obtain ⟨⟨b1, i1⟩, h1T, hi1⟩ := hT.surjOn (Set.mem_univ (1 : Fin 2))
          have hi0' : i0 = 0 := hi0; have hi1' : i1 = 1 := hi1
          subst hi0' hi1'
          refine ⟨(b0, b1), Finset.mem_univ _, ColoredFinset.ext ?_⟩
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro x hx; simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          · rw [hT.card_eq, Fintype.card_fin]
            change 2 ≤ ({(b0, (0 : Fin 2)), (b1, (1 : Fin 2))} : Finset _).card
            rw [Finset.card_pair (by intro h; have := congrArg Prod.snd h; simp at this)])).symm
    rw [hbij]; decide
  rw [hcard4]; norm_num

/-- **Example 3.6 (`ex:cubical`)**: the top-degree Chow intersection number `∫_{Σ^π} (∑ h_S)^2`
equals `68`. -/
theorem exCubical_coloredDeg :
    coloredDeg (Prod.snd : Bool × Fin 2 → Fin 2) exCubical_hfib
      ⟨((coloredRealizedFan (Prod.snd : Bool × Fin 2 → Fin 2) exCubical_hfib).divisorClass
          ((hCoordEquiv (Prod.snd : Bool × Fin 2 → Fin 2)).symm (fun _ ↦ (1 : ℝ)))) ^
            Fintype.card (Fin 2),
        (coloredRealizedFan (Prod.snd : Bool × Fin 2 → Fin 2)
          exCubical_hfib).divisorClass_pow_mem_piece _ _⟩ = 68 := by
  rw [coloredDeg_divisorClass_pow_eq_volPi _ exCubical_hfib _ exCubical_isCubical.isPseudoCubical]
  exact exCubical_volPi

/-- The non-uniform partition `E = {a, b, c} ⊔ {1, 2}` of Example 3.7 (`ex:sumHnotcubical`). -/
def exNonuniformPi : Fin 3 ⊕ Fin 2 → Fin 2 :=
  Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

/-- Fiber-size lower bound for `exNonuniformPi` (`ex:sumHnotcubical`). -/
theorem exNonuniform_hfib : ∀ i : Fin 2, 2 ≤ (fiber exNonuniformPi i).card := by
  intro i
  fin_cases i
  · have hEq : fiber exNonuniformPi 0 = Finset.univ.image Sum.inl := by
      ext x; cases x <;> simp [exNonuniformPi]
    change 2 ≤ (fiber exNonuniformPi 0).card
    rw [hEq, Finset.card_image_of_injective _ Sum.inl_injective]; decide
  · have hEq : fiber exNonuniformPi 1 = Finset.univ.image Sum.inr := by
      ext x; cases x <;> simp [exNonuniformPi]
    change 2 ≤ (fiber exNonuniformPi 1).card
    rw [hEq, Finset.card_image_of_injective _ Sum.inr_injective]; decide

/-- **Example 3.7 (`ex:sumHnotcubical`)**: for `E = {a, b, c} ⊔ {1, 2}`, the `x_S`-coefficients of
`D = ∑ h_S` are `3` for color-`0` singletons, `4` for color-`1` singletons, and `6` for pairs. -/
theorem exNonuniform_coeff (S : NonemptyColored exNonuniformPi) :
    (hCoordEquiv exNonuniformPi).symm (fun _ ↦ (1 : ℝ)) S =
      if h1 : S.1.1.card = 1 then
        if exNonuniformPi (Finset.card_eq_one.mp h1).choose = 0 then 3 else 4
      else 6 := by
  have hf0 : (fiber exNonuniformPi 0).card = 3 := by
    have hEq : fiber exNonuniformPi 0 = Finset.univ.image Sum.inl := by
      ext x; cases x <;> simp [exNonuniformPi]
    rw [hEq, Finset.card_image_of_injective _ Sum.inl_injective]; decide
  have hf1 : (fiber exNonuniformPi 1).card = 2 := by
    have hEq : fiber exNonuniformPi 1 = Finset.univ.image Sum.inr := by
      ext x; cases x <;> simp [exNonuniformPi]
    rw [hEq, Finset.card_image_of_injective _ Sum.inr_injective]; decide
  rw [hCoordEquiv_symm_ones_fin2 exNonuniformPi S]
  split_ifs with h1 h0
  · simp [h0, hf1]; norm_num
  · simp [h0, hf0]; norm_num
  · simp [hf0, hf1]; norm_num

/-- **Examples 3.7 & 3.9 (`ex:sumHnotcubical`)**: for `E = {a, b, c} ⊔ {1, 2}`, the divisor
`D = ∑ h_S` is pseudo-cubical but not cubical. -/
theorem exNonuniform_isPseudoCubical_not_isCubical :
    let F := coloredRealizedFan exNonuniformPi exNonuniform_hfib
    let c := (hCoordEquiv exNonuniformPi).symm (fun _ ↦ (1 : ℝ))
    F.IsPseudoCubical c ∧ ¬ F.IsCubical c := by
  intro F c
  have hsurj := surjective_of_two_le_card_fiber exNonuniform_hfib
  constructor
  · rw [isPseudoCubical_coloredRealizedFan_iff, isChainConcaveMono_iff_steps hsurj]
    refine ⟨fun S₀ S₁ S₂ _ _ hc1 hc2 ↦ ?_, fun S₀ S₁ _ hc1 ↦ ?_⟩
    · have hle2 : S₂.1.card ≤ 2 := by simpa using S₂.isColored.card_le
      have h0 : S₀ = ⊥ := ColoredFinset.ext (Finset.card_eq_zero.mp (by omega))
      have h1 : S₁.1.card = 1 := by omega
      have h2 : S₂.1.card = 2 := by omega
      have hS1ne : S₁.1.Nonempty := Finset.card_pos.mp (by omega)
      have hS2ne : S₂.1.Nonempty := Finset.card_pos.mp (by omega)
      dsimp only [c]
      rw [h0, cExt_bot, cExt_of_nonempty _ ⟨S₁, hS1ne⟩, cExt_of_nonempty _ ⟨S₂, hS2ne⟩,
        exNonuniform_coeff ⟨S₁, hS1ne⟩, exNonuniform_coeff ⟨S₂, hS2ne⟩]
      simp only [h1, h2, dite_true, show (2 : ℕ) ≠ 1 by decide, dite_false]
      split_ifs <;> norm_num
    · have hle2 : S₁.1.card ≤ 2 := by simpa using S₁.isColored.card_le
      have hS1ne : S₁.1.Nonempty := Finset.card_pos.mp (by omega)
      rcases (show S₀.1.card = 0 ∨ S₀.1.card = 1 by omega) with h0 | h0
      · have hbot : S₀ = ⊥ := ColoredFinset.ext (Finset.card_eq_zero.mp h0)
        dsimp only [c]
        rw [hbot, cExt_bot, cExt_of_nonempty _ ⟨S₁, hS1ne⟩, exNonuniform_coeff ⟨S₁, hS1ne⟩]
        split_ifs <;> norm_num
      · have hS0ne : S₀.1.Nonempty := Finset.card_pos.mp (by omega)
        have h2 : S₁.1.card = 2 := by omega
        dsimp only [c]
        rw [cExt_of_nonempty _ ⟨S₀, hS0ne⟩, cExt_of_nonempty _ ⟨S₁, hS1ne⟩,
          exNonuniform_coeff ⟨S₀, hS0ne⟩, exNonuniform_coeff ⟨S₁, hS1ne⟩]
        simp only [h0, h2, dite_true, show (2 : ℕ) ≠ 1 by decide, dite_false]
        split_ifs <;> norm_num
  · rw [isCubical_coloredRealizedFan_iff, isStrictChainConcaveMono_iff_steps hsurj]
    rintro ⟨hconc, _⟩
    let S₁ : ColoredFinset exNonuniformPi := ColoredFinset.singleton exNonuniformPi (Sum.inl 0)
    let S₂ : ColoredFinset exNonuniformPi :=
      ⟨{Sum.inl 0, Sum.inr 0}, by
        rw [isColored_insert_iff]; refine ⟨isColored_singleton _ _, fun x hx hpx ↦ ?_⟩
        rw [Finset.mem_singleton.mp hx] at hpx; simp [exNonuniformPi] at hpx⟩
    have hlt := hconc ⊥ S₁ S₂ bot_le (by simp [S₁, S₂]) (by simp [S₁]) (by
      change ({Sum.inl 0, Sum.inr 0} : Finset (Fin 3 ⊕ Fin 2)).card = _
      rw [Finset.card_pair (by decide)]; simp [S₁])
    have hS1ne : S₁.1.Nonempty := Finset.singleton_nonempty _
    have hS2ne : S₂.1.Nonempty := Finset.insert_nonempty _ _
    dsimp only [c] at hlt
    rw [cExt_bot, cExt_of_nonempty _ ⟨S₁, hS1ne⟩, cExt_of_nonempty _ ⟨S₂, hS2ne⟩,
      exNonuniform_coeff ⟨S₁, hS1ne⟩, exNonuniform_coeff ⟨S₂, hS2ne⟩] at hlt
    have h1c : (⟨S₁, hS1ne⟩ : NonemptyColored exNonuniformPi).1.1.card = 1 := by simp [S₁]
    have h2c : (⟨S₂, hS2ne⟩ : NonemptyColored exNonuniformPi).1.1.card = 2 := by
      change ({Sum.inl 0, Sum.inr 0} : Finset (Fin 3 ⊕ Fin 2)).card = 2
      rw [Finset.card_pair (by decide)]
    have hch : (Finset.card_eq_one.mp h1c).choose = Sum.inl 0 := by
      have hspec := (Finset.card_eq_one.mp h1c).choose_spec
      simp only [S₁, ColoredFinset.coe_singleton] at hspec
      exact Finset.singleton_injective hspec.symm
    simp only [h1c, h2c, dite_true, show (2 : ℕ) ≠ 1 by decide, dite_false, hch,
      exNonuniformPi, Sum.elim_inl, ite_true] at hlt
    norm_num at hlt

end Examples

end Papers.arxiv_2311_09314

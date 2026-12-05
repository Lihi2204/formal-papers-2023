module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: António Girão, Freddie Illingworth, Lukas
   Michel, Michael Savery, Alex Scott, "Flashes and Rainbows in Tournaments", arXiv:2305.13422,
   https://arxiv.org/abs/2305.13422, DOI: https://doi.org/10.1007/s00493-024-00090-7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13422.RobustThreshold

import PaperLib.Combinatorics.Digraph.FeedbackOrdering
import Mathlib.Tactic.Positivity

/-!
# Strongly Robust Vertices and Few-Color Flash Reduction

This module formalizes the three Section 3 structural lemmas of
Girão–Illingworth–Michel–Savery–Scott (`arxiv-2305.13422`),
reducing large tournaments without `l`-flashes or `k`-rainbows to the `l = 2` regime via
strongly `(k - 2)`-robust vertices:

1. **Few-color `m`-flash reduction**:
   a discrete uniform-expectation averaging theorem `exists_subset_not_hasFlash_and_card_ge`
   extracting an `m`-flash-free induced subdigraph of size at least `|V| * (m / l) ^ d`, yielding
   both general tournament and transitive tournament upper bounds
   (`card_le_tournamentWalkRamseyNumber_mul_div_pow_of_ncard_flashColorSet_le`,
   `card_le_transitiveWalkRamseyNumber_mul_div_pow_of_ncard_flashColorSet_le`).
2. **Strongly `(k - 2)`-robust vertex bounds `2`-flash colors**:
   `hasColorFlash_two_subset_of_isStronglyRobust`,
   `ncard_twoFlashColorSet_le_of_exists_isStronglyRobust`, and
   `ncard_flashColorSet_two_le_of_exists_isStronglyRobust`.
3. **Size threshold forcing a strongly `(k - 2)`-robust vertex**:
   `exists_isStronglyRobust_of_card_ge`, combining maximum forward-arc orderings
   (`Digraph.exists_isMaxForwardOrdering`, `Digraph.exists_minimal_prefixSet_pos`),
   the in-robustness threshold `g(l, k, k - 2)`, and flash-potential slicing.
4. **Concrete `[Nontrivial]` witnesses**:
   `exists_stronglyRobust_witnesses` exercising `\label{lem:fewcolflash}` and
   `\label{lem:stronglyrobustflash}` on concrete nontrivial finite tournaments.

## Main declarations

- Few-color `m`-flash reduction:
  `exists_subset_not_hasFlash_and_card_ge`,
  `card_le_tournamentWalkRamseyNumber_mul_div_pow_of_ncard_flashColorSet_le`,
  `card_le_transitiveWalkRamseyNumber_mul_div_pow_of_ncard_flashColorSet_le`
- Strongly robust `2`-flash color bound:
  `hasColorFlash_two_subset_of_isStronglyRobust`,
  `ncard_twoFlashColorSet_le_of_exists_isStronglyRobust`,
  `ncard_flashColorSet_two_le_of_exists_isStronglyRobust`
- Size threshold for strong robustness:
  `exists_isStronglyRobust_of_card_ge`
- Concrete witnesses:
  `exists_stronglyRobust_witnesses`

## Source correspondence

- `main.tex`:
  - `\label{lem:fewcolflash}`: `exists_subset_not_hasFlash_and_card_ge`,
    `card_le_tournamentWalkRamseyNumber_mul_div_pow_of_ncard_flashColorSet_le`,
    `card_le_transitiveWalkRamseyNumber_mul_div_pow_of_ncard_flashColorSet_le`.
  - `\label{lem:stronglyrobustflash}`: `hasColorFlash_two_subset_of_isStronglyRobust`,
    `ncard_twoFlashColorSet_le_of_exists_isStronglyRobust`,
    `ncard_flashColorSet_two_le_of_exists_isStronglyRobust`.
  - `\label{lem:sizestronglyrobust}`: `exists_isStronglyRobust_of_card_ge`.

## Formalization Notes

None.
-/

@[expose] public section

open TauCeti _root_.Digraph PaperLib.Digraph

namespace Papers.arxiv_2305_13422

/-! ### 1. Few-Color `m`-Flash Reduction -/

section FewColorFlash

private lemma length_vertices_arrowWalk {V : Type*} {D : Digraph V} {s t : V}
    (w : TauCeti.ArrowWalk D.AdjHom s t) : w.vertices.length = w.length + 1 := by
  induction w with
  | nil => simp
  | cons p e ih => simp [ih]

private lemma start_mem_vertices_arrowWalk {V : Type*} {D : Digraph V} {s t : V}
    (w : TauCeti.ArrowWalk D.AdjHom s t) : s ∈ w.vertices := by
  induction w with
  | nil => simp
  | cons p e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
    exact Or.inl ih

private lemma flashPotential_le_end_of_isWalkColorFlash {V κ : Type*} {D : Digraph V}
    {c : TauCeti.Assignment D.AdjHom κ} {l : ℕ} (hl : 2 ≤ l) (hno : ¬ HasFlash D c l)
    {a : κ} {s t : V} (w : TauCeti.ArrowWalk D.AdjHom s t) (hw : IsWalkColorFlash c a w) :
    ∀ v ∈ w.vertices, flashPotential D c l a v ≤ flashPotential D c l a t := by
  induction w with
  | nil =>
    intro v hv
    have hvs : v = s := by simpa using hv
    exact hvs ▸ le_rfl
  | @cons x y p e ih =>
    obtain ⟨hp, hce⟩ := (isWalkColorFlash_cons_iff c a p e).mp hw
    have hxy : flashPotential D c l a x < flashPotential D c l a y :=
      flashPotential_lt_of_adj hl hno e.down hce
    intro v hv
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hv
    rcases hv with hvp | rfl
    · exact le_of_lt (lt_of_le_of_lt (ih hp v hvp) hxy)
    · exact le_rfl

private lemma nodup_map_flashPotential_of_isWalkColorFlash {V κ : Type*} {D : Digraph V}
    {c : TauCeti.Assignment D.AdjHom κ} {l : ℕ} (hl : 2 ≤ l) (hno : ¬ HasFlash D c l)
    {a : κ} {s t : V} (w : TauCeti.ArrowWalk D.AdjHom s t) (hw : IsWalkColorFlash c a w) :
    (w.vertices.map (flashPotential D c l a)).Nodup := by
  induction w with
  | nil => simp
  | @cons x y p e ih =>
    obtain ⟨hp, hce⟩ := (isWalkColorFlash_cons_iff c a p e).mp hw
    have hxy : flashPotential D c l a x < flashPotential D c l a y :=
      flashPotential_lt_of_adj hl hno e.down hce
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.map_append, List.map_singleton,
      List.nodup_append]
    refine ⟨ih hp, List.nodup_singleton _, fun b hb d hd heq ↦ ?_⟩
    rw [List.mem_map] at hb
    rw [List.mem_singleton] at hd
    obtain ⟨v, hv, rfl⟩ := hb
    have hle := flashPotential_le_end_of_isWalkColorFlash hl hno p hp v hv
    omega

private lemma card_filter_mem_powersetCard_mul {l m : ℕ} (x₀ : Fin l) :
    l * ((Finset.powersetCard m (Finset.univ : Finset (Fin l))).filter
      fun A : Finset (Fin l) ↦ x₀ ∈ A).card =
      (Finset.powersetCard m (Finset.univ : Finset (Fin l))).card * m := by
  let SubM : Finset (Finset (Fin l)) := Finset.powersetCard m Finset.univ
  have hconst : ∀ x : Fin l,
      (SubM.filter fun A ↦ x ∈ A).card = (SubM.filter fun A ↦ x₀ ∈ A).card := by
    intro x
    let σ : Equiv.Perm (Fin l) := Equiv.swap x x₀
    refine Finset.card_bij (fun A _ ↦ A.map σ.toEmbedding) (fun A hA ↦ ?_)
      (fun A₁ _ A₂ _ h ↦ Finset.map_injective σ.toEmbedding h) (fun B hB ↦ ?_)
    · simp only [SubM, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at hA ⊢
      refine ⟨by simpa using hA.1, Finset.mem_map.mpr ⟨x, hA.2, ?_⟩⟩
      simp [σ]
    · simp only [SubM, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at hB
      refine ⟨B.map σ.toEmbedding, ?_, ?_⟩
      · simp only [SubM, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨by simpa using hB.1, Finset.mem_map.mpr ⟨x₀, hB.2, ?_⟩⟩
        simp [σ]
      · ext y
        simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        refine ⟨?_, fun hy ↦ ⟨σ y, ⟨y, hy, rfl⟩, by simp [σ]⟩⟩
        rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        simpa [σ] using hz
  calc l * (SubM.filter fun A ↦ x₀ ∈ A).card
      = ∑ _x : Fin l, (SubM.filter fun A ↦ x₀ ∈ A).card := by simp
    _ = ∑ x : Fin l, (SubM.filter fun A ↦ x ∈ A).card :=
          Finset.sum_congr rfl fun x _ ↦ (hconst x).symm
    _ = ∑ x : Fin l, ∑ A ∈ SubM, if x ∈ A then 1 else 0 :=
          Finset.sum_congr rfl fun x _ ↦ by rw [Finset.card_filter]
    _ = ∑ A ∈ SubM, ∑ x : Fin l, if x ∈ A then 1 else 0 := Finset.sum_comm
    _ = ∑ A ∈ SubM, A.card := Finset.sum_congr rfl fun A _ ↦ by simp
    _ = ∑ _A ∈ SubM, m := Finset.sum_congr rfl fun A hA ↦ (Finset.mem_powersetCard.mp hA).2
    _ = SubM.card * m := by simp

private lemma card_filter_coe_eq_ncard {α : Type*} (C : Finset α) (S : Set α)
    [DecidablePred fun a : C ↦ a.1 ∈ S] (hS : ∀ a ∈ S, a ∈ C) :
    (Finset.univ.filter fun a : C ↦ a.1 ∈ S).card = S.ncard := by
  rw [← Set.ncard_coe_finset]
  have himg :
      Subtype.val '' (((Finset.univ.filter fun a : C ↦ a.1 ∈ S) : Finset C) : Set C) = S := by
    ext a
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨b, hb, hba⟩ ↦ hba ▸ hb, fun ha ↦ ⟨⟨a, hS a ha⟩, ha, rfl⟩⟩
  exact (Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans (congrArg Set.ncard himg)

/-- **Probabilistic-averaging `m`-flash reduction**: in any finite edge-colored digraph `T` with no
`l`-flash (`1 ≤ m ≤ l`) where every vertex lies in `m`-flashes of at most `d` colors, there exists
a vertex subset `U` whose induced subdigraph contains no `m`-flash and satisfies
`|V| * (m / l) ^ d ≤ |U|`. -/
theorem exists_subset_not_hasFlash_and_card_ge
    {V κ : Type*} [Fintype V] {T : Digraph V} {c : TauCeti.Assignment T.AdjHom κ}
    {m l d : ℕ} (hm : 1 ≤ m) (hml : m ≤ l) (hnoF : ¬ HasFlash T c l)
    (hcol : ∀ v : V, (flashColorSet T c m v).ncard ≤ d) :
    ∃ U : Set V, ¬ HasFlash (T.induce U) (Assignment.induce c U) m ∧
      (Fintype.card V : ℝ) * ((m : ℝ) / (l : ℝ)) ^ d ≤ (U.ncard : ℝ) := by
  rcases eq_or_lt_of_le (le_trans hm hml) with rfl | hl1
  · obtain rfl : m = 1 := by omega
    refine ⟨Set.univ, fun hF ↦ hnoF (HasFlash.of_induce hF), ?_⟩
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    simp
  · classical
    have hl2 : 2 ≤ l := hl1
    have hl0 : 0 < l := by omega
    have hm0 : 0 < m := by omega
    let C : Finset κ :=
      Finset.univ.biUnion fun v : V ↦ (flashColorSet_finite T c hm0 v).toFinset
    have hmemC : ∀ (v : V) {a : κ}, a ∈ flashColorSet T c m v → a ∈ C := fun v {a} ha ↦
      Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, (Set.Finite.mem_toFinset _).mpr ha⟩
    let SubM : Finset (Finset (Fin l)) := Finset.powersetCard m Finset.univ
    have hSubM_card : SubM.card = l.choose m := by
      simp [SubM, Finset.card_powersetCard]
    have hSubM_pos : 0 < SubM.card := by
      rw [hSubM_card]; exact Nat.choose_pos hml
    have hSubM_ne : Nonempty SubM := by
      obtain ⟨A, hA⟩ := Finset.card_pos.mp hSubM_pos
      exact ⟨⟨A, hA⟩⟩
    let Ω := C → SubM
    have hΩ_ne : (Finset.univ : Finset Ω).Nonempty := by
      obtain ⟨A₀⟩ := hSubM_ne
      exact ⟨fun _ ↦ A₀, Finset.mem_univ _⟩
    let I : V → Finset C := fun v ↦
      Finset.univ.filter fun a : C ↦ a.1 ∈ flashColorSet T c m v
    let val : V → C → Fin l := fun v a ↦
      ⟨flashPotential T c l a.1 v, flashPotential_lt c hl0 a.1 v⟩
    let U : Ω → Finset V := fun L ↦
      Finset.univ.filter fun v : V ↦ ∀ a ∈ I v, val v a ∈ (L a).1
    have hno_mflash : ∀ L : Ω,
        ¬ HasFlash (T.induce (U L : Set V)) (Assignment.induce c (U L : Set V)) m := by
      intro L hF
      obtain ⟨a, haF⟩ := (hasFlash_iff_exists_hasColorFlash _ (Or.inl hm0)).mp hF
      obtain ⟨s, t, w, hlen, hflash⟩ := hasColorFlash_iff.mp haF
      let w' : TauCeti.ArrowWalk T.AdjHom s.1 t.1 := walkMapInduce w
      have hlen' : w'.length = m := by simpa [w'] using hlen
      have hflash' : IsWalkColorFlash c a w' := (isWalkColorFlash_mapInduce_iff c a w).mpr hflash
      have hv_mem : ∀ v ∈ w'.vertices, v ∈ U L ∧ a ∈ flashColorSet T c m v := by
        intro v hv
        have hvU : v ∈ U L := by
          rw [vertices_walkMapInduce, List.mem_map] at hv
          obtain ⟨u, _, rfl⟩ := hv
          exact u.2
        exact ⟨hvU, mem_flashColorSet_iff.mpr ⟨s.1, t.1, w', hlen', hflash', hv⟩⟩
      have haC : a ∈ C := hmemC s.1 (hv_mem s.1 (start_mem_vertices_arrowWalk w')).2
      let a' : C := ⟨a, haC⟩
      let f : V → Fin l := fun v ↦ ⟨flashPotential T c l a v, flashPotential_lt c hl0 a v⟩
      have hnodup_val : (w'.vertices.map (flashPotential T c l a)).Nodup :=
        nodup_map_flashPotential_of_isWalkColorFlash hl2 hnoF w' hflash'
      have hnodup_f : (w'.vertices.map f).Nodup := by
        have hcomp :
            (w'.vertices.map f).map Fin.val = w'.vertices.map (flashPotential T c l a) := by
          rw [List.map_map]; rfl
        exact List.Nodup.of_map Fin.val (hcomp ▸ hnodup_val)
      have hsub_L : (w'.vertices.map f).toFinset ⊆ (L a').1 := by
        intro x hx
        rw [List.mem_toFinset, List.mem_map] at hx
        obtain ⟨v, hv, rfl⟩ := hx
        obtain ⟨hvU, hva⟩ := hv_mem v hv
        have hv_cond := (Finset.mem_filter.mp hvU).2
        exact hv_cond a' (Finset.mem_filter.mpr ⟨Finset.mem_univ a', hva⟩)
      have hcard_le : m + 1 ≤ (L a').1.card := by
        calc m + 1 = w'.vertices.length := by rw [length_vertices_arrowWalk w', hlen']
          _ = (w'.vertices.map f).length := (List.length_map f).symm
          _ = (w'.vertices.map f).toFinset.card := (List.toFinset_card_of_nodup hnodup_f).symm
          _ ≤ (L a').1.card := Finset.card_le_card hsub_L
      have hcard_eq : (L a').1.card = m := (Finset.mem_powersetCard.mp (L a').2).2
      omega
    have hfrac : ∀ x : Fin l,
        ((SubM.filter fun A : Finset (Fin l) ↦ x ∈ A).card : ℝ) =
          (SubM.card : ℝ) * ((m : ℝ) / (l : ℝ)) := by
      intro x
      have hnat : l * (SubM.filter fun A : Finset (Fin l) ↦ x ∈ A).card = SubM.card * m :=
        card_filter_mem_powersetCard_mul x
      have hreal : (l : ℝ) * ((SubM.filter fun A : Finset (Fin l) ↦ x ∈ A).card : ℝ) =
          (SubM.card : ℝ) * (m : ℝ) := by exact_mod_cast hnat
      have hl_ne : (l : ℝ) ≠ 0 := by positivity
      field_simp [hl_ne]
      linarith
    have hΩ_card : (Fintype.card Ω : ℝ) = ∏ _a : C, (SubM.card : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Nat.cast_pow,
        Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    have hv_count : ∀ v : V,
        ∑ L : Ω, (if v ∈ U L then (1 : ℝ) else 0) =
          (Fintype.card Ω : ℝ) * ((m : ℝ) / (l : ℝ)) ^ (I v).card := by
      intro v
      let ind : C → SubM → ℝ := fun a A ↦
        if a ∈ I v then (if val v a ∈ A.1 then 1 else 0) else 1
      have hprod_ind : ∀ L : Ω,
          ∏ a : C, ind a (L a) = if v ∈ U L then (1 : ℝ) else 0 := by
        intro L
        by_cases hv : v ∈ U L
        · simp only [hv, ↓reduceIte]
          have hcond := (Finset.mem_filter.mp hv).2
          refine Finset.prod_eq_one fun a _ ↦ ?_
          dsimp only [ind]
          split_ifs with ha hmem
          · rfl
          · exact absurd (hcond a ha) hmem
          · rfl
        · simp only [hv, ↓reduceIte]
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hv
          obtain ⟨a, ha, hnot⟩ := hv
          exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ind, ha, hnot])
      have hinner : ∀ a : C,
          ∑ A : SubM, ind a A =
            (SubM.card : ℝ) * (if a ∈ I v then (m : ℝ) / (l : ℝ) else 1) := by
        intro a
        by_cases ha : a ∈ I v
        · simp only [ind, ha, ↓reduceIte]
          have hsum_eq : (∑ A : SubM, if val v a ∈ A.1 then (1 : ℝ) else 0) =
              ((SubM.filter fun A : Finset (Fin l) ↦ val v a ∈ A).card : ℝ) := by
            rw [Finset.sum_boole, Finset.card_filter]
            have hcard_bij : (Finset.univ.filter fun A : SubM ↦ val v a ∈ A.1).card =
                (SubM.filter fun A : Finset (Fin l) ↦ val v a ∈ A).card :=
              Finset.card_bij (fun A _ ↦ A.1)
                (fun A hA ↦ Finset.mem_filter.mpr ⟨A.2, (Finset.mem_filter.mp hA).2⟩)
                (fun _ _ _ _ h ↦ Subtype.ext h)
                (fun A hA ↦ ⟨⟨A, (Finset.mem_filter.mp hA).1⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2⟩, rfl⟩)
            rw [← hcard_bij, Finset.card_filter]
          rw [hsum_eq, hfrac (val v a)]
        · simp [ind, ha]
      calc ∑ L : Ω, (if v ∈ U L then (1 : ℝ) else 0)
          = ∑ L : Ω, ∏ a : C, ind a (L a) := Finset.sum_congr rfl fun L _ ↦ (hprod_ind L).symm
        _ = ∏ a : C, ∑ A : SubM, ind a A := (Fintype.prod_sum ind).symm
        _ = ∏ a : C, (SubM.card : ℝ) * (if a ∈ I v then (m : ℝ) / (l : ℝ) else 1) :=
              Finset.prod_congr rfl fun a _ ↦ hinner a
        _ = (∏ _a : C, (SubM.card : ℝ)) *
              ∏ a : C, (if a ∈ I v then (m : ℝ) / (l : ℝ) else 1) := Finset.prod_mul_distrib
        _ = (Fintype.card Ω : ℝ) * ((m : ℝ) / (l : ℝ)) ^ (I v).card := by
              rw [← hΩ_card, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    have hI_le : ∀ v : V, (I v).card ≤ d := fun v ↦ by
      rw [card_filter_coe_eq_ncard C (flashColorSet T c m v) (fun _ ha ↦ hmemC v ha)]
      exact hcol v
    have hratio_nonneg : (0 : ℝ) ≤ (m : ℝ) / (l : ℝ) := by positivity
    have hratio_le_one : (m : ℝ) / (l : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (l : ℝ))]
      exact_mod_cast hml
    let target : ℝ := (Fintype.card V : ℝ) * ((m : ℝ) / (l : ℝ)) ^ d
    have hsum_ge : ∑ _L : Ω, target ≤ ∑ L : Ω, ((U L).card : ℝ) := by
      calc ∑ _L : Ω, target
          = (Fintype.card Ω : ℝ) * target := by simp
        _ = ∑ _v : V, (Fintype.card Ω : ℝ) * ((m : ℝ) / (l : ℝ)) ^ d := by
              simp [target, mul_left_comm]
        _ ≤ ∑ v : V, (Fintype.card Ω : ℝ) * ((m : ℝ) / (l : ℝ)) ^ (I v).card :=
              Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one hratio_nonneg hratio_le_one (hI_le v)) (by positivity)
        _ = ∑ v : V, ∑ L : Ω, (if v ∈ U L then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun v _ ↦ (hv_count v).symm
        _ = ∑ L : Ω, ∑ v : V, (if v ∈ U L then (1 : ℝ) else 0) := Finset.sum_comm
        _ = ∑ L : Ω, ((U L).card : ℝ) := Finset.sum_congr rfl fun L _ ↦ by simp
    have hex : ∃ L₀ : Ω, target ≤ ((U L₀).card : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hstrict : ∑ L : Ω, ((U L).card : ℝ) < ∑ _L : Ω, target :=
        Finset.sum_lt_sum_of_nonempty hΩ_ne fun L _ ↦ hlt L
      linarith
    obtain ⟨L₀, hL₀⟩ := hex
    refine ⟨(U L₀ : Set V), hno_mflash L₀, ?_⟩
    rw [Set.ncard_coe_finset]
    exact hL₀

/-- **Few-color `m`-flash reduction for general tournaments**:
in a finite tournament without `l`-flashes or `k`-rainbows (`1 ≤ m ≤ l`) where every vertex lies in
`m`-flashes of at most `d` colors, `|V| ≤ t(m, k) * (l / m) ^ d`. -/
theorem card_le_tournamentWalkRamseyNumber_mul_div_pow_of_ncard_flashColorSet_le
    {V κ : Type*} [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    {c : TauCeti.Assignment T.AdjHom κ} {m l k d : ℕ}
    (hm : 1 ≤ m) (hml : m ≤ l) (hnoF : ¬ HasFlash T c l) (hnoR : ¬ HasRainbow T c k)
    (hcol : ∀ v : V, (flashColorSet T c m v).ncard ≤ d) :
    (Fintype.card V : ℝ) ≤ (tournamentWalkRamseyNumber m k : ℝ) * ((l : ℝ) / (m : ℝ)) ^ d := by
  classical
  obtain ⟨U, hnoFU, hcard⟩ := exists_subset_not_hasFlash_and_card_ge hm hml hnoF hcol
  have hnoRU : ¬ HasRainbow (T.induce U) (Assignment.induce c U) k :=
    fun hR ↦ hnoR (HasRainbow.of_induce hR)
  have hU_le : Fintype.card U ≤ tournamentWalkRamseyNumber m k :=
    card_le_tournamentWalkRamseyNumber_of_not_hasFlash_not_hasRainbow (hT.induce U) hnoFU hnoRU
  have hUncard : U.ncard = Fintype.card U := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hU_real : (U.ncard : ℝ) ≤ (tournamentWalkRamseyNumber m k : ℝ) := by
    rw [hUncard]; exact_mod_cast hU_le
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (le_trans hm hml)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hl_ne : (l : ℝ) ≠ 0 := hl_pos.ne'
  have hinv : ((m : ℝ) / (l : ℝ)) ^ d * ((l : ℝ) / (m : ℝ)) ^ d = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ hl_ne, div_self hm_ne, one_pow]
  calc (Fintype.card V : ℝ)
      = (Fintype.card V : ℝ) * (((m : ℝ) / (l : ℝ)) ^ d * ((l : ℝ) / (m : ℝ)) ^ d) := by
          rw [hinv, mul_one]
    _ = ((Fintype.card V : ℝ) * ((m : ℝ) / (l : ℝ)) ^ d) * ((l : ℝ) / (m : ℝ)) ^ d := by
          rw [mul_assoc]
    _ ≤ (tournamentWalkRamseyNumber m k : ℝ) * ((l : ℝ) / (m : ℝ)) ^ d :=
          mul_le_mul_of_nonneg_right (hcard.trans hU_real) (by positivity)

/-- **Few-color `m`-flash reduction for transitive tournaments**:
in a finite transitive tournament without `l`-flashes or `k`-rainbows (`1 ≤ m ≤ l`) where every
vertex lies in `m`-flashes of at most `d` colors, `|V| ≤ f(m, k) * (l / m) ^ d`. -/
theorem card_le_transitiveWalkRamseyNumber_mul_div_pow_of_ncard_flashColorSet_le
    {V κ : Type*} [Fintype V] {T : Digraph V} (hT : T.IsTournament) (htrans : IsTrans V T.Adj)
    {c : TauCeti.Assignment T.AdjHom κ} {m l k d : ℕ}
    (hm : 1 ≤ m) (hml : m ≤ l) (hnoF : ¬ HasFlash T c l) (hnoR : ¬ HasRainbow T c k)
    (hcol : ∀ v : V, (flashColorSet T c m v).ncard ≤ d) :
    (Fintype.card V : ℝ) ≤ (transitiveWalkRamseyNumber m k : ℝ) * ((l : ℝ) / (m : ℝ)) ^ d := by
  classical
  obtain ⟨U, hnoFU, hcard⟩ := exists_subset_not_hasFlash_and_card_ge hm hml hnoF hcol
  have hnoRU : ¬ HasRainbow (T.induce U) (Assignment.induce c U) k :=
    fun hR ↦ hnoR (HasRainbow.of_induce hR)
  have htransU : IsTrans U (T.induce U).Adj :=
    ⟨fun _ _ _ h₁ h₂ ↦ induce_adj.mpr (htrans.trans _ _ _ (induce_adj.mp h₁) (induce_adj.mp h₂))⟩
  have hU_le : Fintype.card U ≤ transitiveWalkRamseyNumber m k :=
    card_le_transitiveWalkRamseyNumber_of_not_hasFlash_not_hasRainbow
      (hT.induce U) htransU hnoFU hnoRU
  have hUncard : U.ncard = Fintype.card U := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hU_real : (U.ncard : ℝ) ≤ (transitiveWalkRamseyNumber m k : ℝ) := by
    rw [hUncard]; exact_mod_cast hU_le
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (le_trans hm hml)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hl_ne : (l : ℝ) ≠ 0 := hl_pos.ne'
  have hinv : ((m : ℝ) / (l : ℝ)) ^ d * ((l : ℝ) / (m : ℝ)) ^ d = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ hl_ne, div_self hm_ne, one_pow]
  calc (Fintype.card V : ℝ)
      = (Fintype.card V : ℝ) * (((m : ℝ) / (l : ℝ)) ^ d * ((l : ℝ) / (m : ℝ)) ^ d) := by
          rw [hinv, mul_one]
    _ = ((Fintype.card V : ℝ) * ((m : ℝ) / (l : ℝ)) ^ d) * ((l : ℝ) / (m : ℝ)) ^ d := by
          rw [mul_assoc]
    _ ≤ (transitiveWalkRamseyNumber m k : ℝ) * ((l : ℝ) / (m : ℝ)) ^ d :=
          mul_le_mul_of_nonneg_right (hcard.trans hU_real) (by positivity)

end FewColorFlash

/-! ### 2. Strongly `(k - 2)`-Robust Vertices Bound `2`-Flash Colors -/

section StronglyRobustFlash

/-- Every color appearing in a `2`-flash of a `k`-rainbow-free tournament (`2 ≤ k`) belongs to the
witnessing color set `C` of any strongly `(k - 2)`-robust vertex `u`. -/
theorem hasColorFlash_two_subset_of_isStronglyRobust
    {V κ : Type*} {T : Digraph V} (hT : T.IsTournament)
    {c : TauCeti.Assignment T.AdjHom κ} {k : ℕ} (hk : 2 ≤ k)
    (hnoR : ¬ HasRainbow T c k) {u : V} {C : Set κ}
    (hinc : incidentColorSet T c u ⊆ C)
    (hrob : ∀ a ∈ C,
      (∃ (s : V) (w : TauCeti.ArrowWalk T.AdjHom s u),
        w.length = k - 2 ∧ IsWalkRainbow c w ∧ {x | x ∈ walkColors c w} = C \ {a}) ∧
      (∃ (t : V) (w : TauCeti.ArrowWalk T.AdjHom u t),
        w.length = k - 2 ∧ IsWalkRainbow c w ∧ {x | x ∈ walkColors c w} = C \ {a})) :
    {b : κ | HasColorFlash T c b 2} ⊆ C := by
  intro b hb
  by_contra hbC
  obtain ⟨v₀, v₂, w, hlen, hflash⟩ := hasColorFlash_iff.mp hb
  cases w with
  | nil => simp at hlen
  | @cons v₁ _ p e₂ =>
    cases p with
    | nil => simp at hlen
    | @cons z _ q e₁ =>
      obtain ⟨hp_flash, hce₂⟩ := (isWalkColorFlash_cons_iff c b _ e₂).mp hflash
      obtain ⟨_, hce₁⟩ := (isWalkColorFlash_cons_iff c b q e₁).mp hp_flash
      by_cases huv₁ : u = v₁
      · subst huv₁
        have hbout : b ∈ outColorSet T c u := mem_outColorSet_iff.mpr ⟨v₂, e₂.down, hce₂⟩
        exact hbC (hinc (mem_incidentColorSet_iff.mpr (Or.inr hbout)))
      · rcases hT.adj_or_adj huv₁ with huv | hvu
        · let a : κ := c ⟨huv⟩
          have haC : a ∈ C :=
            hinc (mem_incidentColorSet_iff.mpr (Or.inr (mem_outColorSet_iff.mpr ⟨v₁, huv, rfl⟩)))
          have hba : b ≠ a := fun h ↦ hbC (h ▸ haC)
          obtain ⟨s, r, hr_len, hr_rain, hr_cols⟩ := (hrob a haC).1
          have ha_not : a ∉ walkColors c r := fun hm ↦
            ((show a ∈ C \ {a} from hr_cols ▸ hm).2) rfl
          have hb_not : b ∉ walkColors c r := fun hm ↦
            hbC (show b ∈ C \ {a} from hr_cols ▸ hm).1
          have hr1 : IsWalkRainbow c (r.cons ⟨huv⟩) :=
            (isWalkRainbow_cons_iff c r ⟨huv⟩).mpr ⟨hr_rain, ha_not⟩
          have hr2 : IsWalkRainbow c ((r.cons ⟨huv⟩).cons e₂) := by
            rw [isWalkRainbow_cons_iff]
            refine ⟨hr1, fun hm ↦ ?_⟩
            rw [hce₂, walkColors_cons, List.mem_append, List.mem_singleton] at hm
            exact hm.elim hb_not hba
          refine hnoR (hasRainbow_iff.mpr ⟨s, v₂, (r.cons ⟨huv⟩).cons e₂, ?_, hr2⟩)
          rw [← length_walkColors c, walkColors_cons, walkColors_cons, List.length_append,
            List.length_append, List.length_singleton, List.length_singleton, length_walkColors,
            hr_len]
          omega
        · let a : κ := c ⟨hvu⟩
          have haC : a ∈ C :=
            hinc (mem_incidentColorSet_iff.mpr (Or.inl (mem_inColorSet_iff.mpr ⟨v₁, hvu, rfl⟩)))
          have hba : b ≠ a := fun h ↦ hbC (h ▸ haC)
          obtain ⟨t, r, hr_len, hr_rain, hr_cols⟩ := (hrob a haC).2
          have ha_not : a ∉ walkColors c r := fun hm ↦
            ((show a ∈ C \ {a} from hr_cols ▸ hm).2) rfl
          have hb_not : b ∉ walkColors c r := fun hm ↦
            hbC (show b ∈ C \ {a} from hr_cols ▸ hm).1
          let r₁ : TauCeti.ArrowWalk T.AdjHom v₁ t := ((TauCeti.ArrowWalk.nil v₁).cons ⟨hvu⟩).comp r
          have hr₁_rain : IsWalkRainbow c r₁ :=
            (isWalkRainbow_nil_cons_comp_iff c ⟨hvu⟩ r).mpr ⟨hr_rain, ha_not⟩
          let r₂ : TauCeti.ArrowWalk T.AdjHom z t := ((TauCeti.ArrowWalk.nil z).cons e₁).comp r₁
          have hr₂_rain : IsWalkRainbow c r₂ := by
            rw [isWalkRainbow_nil_cons_comp_iff]
            refine ⟨hr₁_rain, fun hm ↦ ?_⟩
            simp only [r₁, hce₁, walkColors_comp, walkColors_cons, walkColors_nil, List.nil_append,
              List.singleton_append, List.mem_cons] at hm
            exact hm.elim hba hb_not
          refine hnoR (hasRainbow_iff.mpr ⟨z, t, r₂, ?_, hr₂_rain⟩)
          rw [← length_walkColors c]
          simp only [r₂, r₁, walkColors_comp, walkColors_cons, walkColors_nil, List.nil_append,
            List.singleton_append, List.length_cons, length_walkColors, hr_len]
          omega

/-- **Strongly robust `2`-flash color bound**:
if a tournament (`2 ≤ k`) has no `k`-rainbow and contains a strongly `(k - 2)`-robust vertex,
then at most `k - 1` colors occur in `2`-flashes. -/
theorem ncard_twoFlashColorSet_le_of_exists_isStronglyRobust
    {V κ : Type*} {T : Digraph V} (hT : T.IsTournament)
    {c : TauCeti.Assignment T.AdjHom κ} {k : ℕ} (hk : 2 ≤ k)
    (hnoR : ¬ HasRainbow T c k) (hstrong : ∃ u : V, IsStronglyRobust T c (k - 2) u) :
    ({b : κ | HasColorFlash T c b 2}).Finite ∧
      ({b : κ | HasColorFlash T c b 2}).ncard ≤ k - 1 := by
  obtain ⟨u, hu⟩ := hstrong
  obtain ⟨C, hCfin, hCcard, hinc, hrob⟩ := isStronglyRobust_iff.mp hu
  have hsub : {b : κ | HasColorFlash T c b 2} ⊆ C :=
    hasColorFlash_two_subset_of_isStronglyRobust hT hk hnoR hinc hrob
  refine ⟨hCfin.subset hsub, ?_⟩
  have hle : ({b : κ | HasColorFlash T c b 2}).ncard ≤ C.ncard := Set.ncard_le_ncard hsub hCfin
  omega

/-- Local vertex form of `\label{lem:stronglyrobustflash}`: if a tournament (`2 ≤ k`) has no
`k`-rainbow and contains a strongly `(k - 2)`-robust vertex, then every vertex `v` lies in
`2`-flashes of at most `k - 1` colors. -/
theorem ncard_flashColorSet_two_le_of_exists_isStronglyRobust
    {V κ : Type*} {T : Digraph V} (hT : T.IsTournament)
    {c : TauCeti.Assignment T.AdjHom κ} {k : ℕ} (hk : 2 ≤ k)
    (hnoR : ¬ HasRainbow T c k) (hstrong : ∃ u : V, IsStronglyRobust T c (k - 2) u) (v : V) :
    (flashColorSet T c 2 v).ncard ≤ k - 1 := by
  obtain ⟨hfin, hle⟩ := ncard_twoFlashColorSet_le_of_exists_isStronglyRobust hT hk hnoR hstrong
  have hsub : flashColorSet T c 2 v ⊆ {b : κ | HasColorFlash T c b 2} := by
    intro b hb
    obtain ⟨s, t, w, hlen, hw, _⟩ := mem_flashColorSet_iff.mp hb
    exact hasColorFlash_iff.mpr ⟨s, t, w, hlen, hw⟩
  exact (Set.ncard_le_ncard hsub hfin).trans hle

end StronglyRobustFlash

/-! ### 3. Size Threshold Forcing a Strongly `(k - 2)`-Robust Vertex -/

section SizeStronglyRobust

private def walkMapSubset {V : Type*} {D : Digraph V} {A B : Set V} (hAB : A ⊆ B) {s : A} :
    ∀ {t : A}, TauCeti.ArrowWalk (D.induce A).AdjHom s t →
      TauCeti.ArrowWalk (D.induce B).AdjHom ⟨s.1, hAB s.2⟩ ⟨t.1, hAB t.2⟩
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil _
  | _, @Quiver.Path.cons _ .(_) _ b x w e =>
    (walkMapSubset hAB w).cons
      ⟨(@induce_adj V D B ⟨b.1, hAB b.2⟩ ⟨x.1, hAB x.2⟩).mpr
        ((@induce_adj V D A b x).mp e.down)⟩

private lemma length_walkMapSubset {V : Type*} {D : Digraph V} {A B : Set V} (hAB : A ⊆ B)
    {s t : A} (w : TauCeti.ArrowWalk (D.induce A).AdjHom s t) :
    (walkMapSubset hAB w).length = w.length := by
  induction w with
  | nil => rfl
  | cons p e ih => simp [walkMapSubset, ih]

private lemma walkColors_walkMapSubset {V κ : Type*} {D : Digraph V}
    (c : TauCeti.Assignment D.AdjHom κ) {A B : Set V} (hAB : A ⊆ B) {s t : A}
    (w : TauCeti.ArrowWalk (D.induce A).AdjHom s t) :
    walkColors (Assignment.induce c B) (walkMapSubset hAB w) =
      walkColors (Assignment.induce c A) w := by
  induction w with
  | nil => simp [walkMapSubset]
  | cons p e ih => simp [walkMapSubset, ih]

private lemma mem_walkColors_induce_exists {V κ : Type*} {D : Digraph V}
    (c : TauCeti.Assignment D.AdjHom κ) {A : Set V} {s t : A}
    (w : TauCeti.ArrowWalk (D.induce A).AdjHom s t) {b : κ}
    (hb : b ∈ walkColors (Assignment.induce c A) w) :
    ∃ (x y : A) (h : D.Adj x.1 y.1), c ⟨h⟩ = b := by
  induction w with
  | nil => simp at hb
  | @cons x y p e ih =>
    simp only [walkColors_cons, List.mem_append, List.mem_singleton] at hb
    rcases hb with hp | rfl
    · exact ih hp
    · exact ⟨x, y, induce_adj.mp e.down, rfl⟩

private lemma card_le_one_of_not_hasFlash_one {V κ : Type*} [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) {c : TauCeti.Assignment T.AdjHom κ} (hno : ¬ HasFlash T c 1) :
    Fintype.card V ≤ 1 := by
  refine Fintype.card_le_one_iff.mpr fun u v ↦ ?_
  by_contra huv
  rcases hT.adj_or_adj huv with h | h
  · exact hno (hasFlash_iff.mpr ⟨u, v, (TauCeti.ArrowWalk.nil u).cons ⟨h⟩, rfl,
      isWalkFlash_singleton c _⟩)
  · exact hno (hasFlash_iff.mpr ⟨v, u, (TauCeti.ArrowWalk.nil v).cons ⟨h⟩, rfl,
      isWalkFlash_singleton c _⟩)

private lemma ncard_le_mul_tournamentWalkRamseyNumber_of_avoiding_slice
    {V κ : Type*} [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {c : TauCeti.Assignment T.AdjHom κ} {l r : ℕ} (hl2 : 2 ≤ l) (hnoF : ¬ HasFlash T c l)
    {b : κ} {Q : Set V}
    (hslice : ∀ m : Fin l,
      ¬ HasRainbow (T.induce {u ∈ Q | flashPotential T c l b u = m.1})
          (Assignment.induce c {u ∈ Q | flashPotential T c l b u = m.1}) r) :
    Q.ncard ≤ l * tournamentWalkRamseyNumber l r := by
  classical
  have hl0 : 0 < l := by omega
  let slice : Fin l → Set V := fun m ↦ {u ∈ Q | flashPotential T c l b u = m.1}
  let finSlice : Fin l → Finset V := fun m ↦ (Set.toFinite (slice m)).toFinset
  have hcover : (Set.toFinite Q).toFinset ⊆ Finset.univ.biUnion finSlice := by
    intro u hu
    have huQ : u ∈ Q := (Set.Finite.mem_toFinset _).mp hu
    refine Finset.mem_biUnion.mpr ⟨⟨flashPotential T c l b u, flashPotential_lt c hl0 b u⟩,
      Finset.mem_univ _, (Set.Finite.mem_toFinset _).mpr ⟨huQ, rfl⟩⟩
  have hslice_le : ∀ m : Fin l, (finSlice m).card ≤ tournamentWalkRamseyNumber l r := by
    intro m
    let instF : Fintype (slice m) := Fintype.ofFinite _
    have hcard := @card_le_tournamentWalkRamseyNumber_of_not_hasFlash_not_hasRainbow
      (slice m) κ instF (T.induce (slice m)) (hT.induce (slice m))
      (Assignment.induce c (slice m)) l r
      (fun hF ↦ hnoF (HasFlash.of_induce hF)) (hslice m)
    have hcard_eq : (finSlice m).card = @Fintype.card (slice m) instF := by
      rw [← Set.ncard_coe_finset]
      have hset : ((finSlice m : Finset V) : Set V) = slice m := by
        ext u; simp [finSlice]
      rw [hset, ← @Nat.card_coe_set_eq V (slice m), @Nat.card_eq_fintype_card (slice m) instF]
    omega
  have hQcard : Q.ncard = ((Set.toFinite Q).toFinset).card := by
    rw [← Set.ncard_coe_finset]
    exact congrArg Set.ncard (Set.Finite.coe_toFinset _).symm
  calc Q.ncard
      = ((Set.toFinite Q).toFinset).card := hQcard
    _ ≤ (Finset.univ.biUnion finSlice).card := Finset.card_le_card hcover
    _ ≤ ∑ m : Fin l, (finSlice m).card := Finset.card_biUnion_le
    _ ≤ ∑ _m : Fin l, tournamentWalkRamseyNumber l r :=
          Finset.sum_le_sum fun m _ ↦ hslice_le m
    _ = l * tournamentWalkRamseyNumber l r := by simp

/-- **Size threshold forcing a strongly `(k - 2)`-robust vertex**: for `1 ≤ l` and `2 ≤ k`,
every edge-colored tournament without `l`-flashes or `k`-rainbows of size at least
`t(l, k - 1) + g(l, k, k - 2) + 2(k - 1)(t(l, k - 1) + 2(k - 1)l * t(l, k - 2)) + 2`
contains a strongly `(k - 2)`-robust vertex. -/
theorem exists_isStronglyRobust_of_card_ge
    {V κ : Type*} [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    {c : TauCeti.Assignment T.AdjHom κ} {l k : ℕ} (hl : 1 ≤ l) (hk : 2 ≤ k)
    (hnoF : ¬ HasFlash T c l) (hnoR : ¬ HasRainbow T c k)
    (hcard : tournamentWalkRamseyNumber l (k - 1) + inRobustThreshold l k (k - 2) +
      2 * (k - 1) *
        (tournamentWalkRamseyNumber l (k - 1) +
          2 * (k - 1) * l * tournamentWalkRamseyNumber l (k - 2)) + 2 ≤ Fintype.card V) :
    ∃ u : V, IsStronglyRobust T c (k - 2) u := by
  rcases eq_or_lt_of_le hl with rfl | hl1
  · have hle1 := card_le_one_of_not_hasFlash_one hT hnoF
    omega
  · classical
    have hl2 : 2 ≤ l := hl1
    let M : ℕ := tournamentWalkRamseyNumber l (k - 1) +
      2 * (k - 1) * l * tournamentWalkRamseyNumber l (k - 2)
    have hcardM : tournamentWalkRamseyNumber l (k - 1) + inRobustThreshold l k (k - 2) +
        2 * (k - 1) * M + 2 ≤ Fintype.card V := hcard
    -- Step 1: vertices `R` with no `(k - 1)`-rainbow ending at them
    let R : Set V := {v : V | ¬ HasRainbowEndingAt T c v (k - 1)}
    let S₀ : Set V := Rᶜ
    have hR_le : R.ncard ≤ tournamentWalkRamseyNumber l (k - 1) := by
      have hnoFR : ¬ HasFlash (T.induce R) (Assignment.induce c R) l :=
        fun hF ↦ hnoF (HasFlash.of_induce hF)
      have hnoRR : ¬ HasRainbow (T.induce R) (Assignment.induce c R) (k - 1) := by
        intro hR
        obtain ⟨t, ht⟩ := (hasRainbow_iff_exists_hasRainbowEndingAt _ (k - 1)).mp hR
        exact t.2 (HasRainbowEndingAt.of_induce ht)
      have hle := card_le_tournamentWalkRamseyNumber_of_not_hasFlash_not_hasRainbow
        (hT.induce R) hnoFR hnoRR
      rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hle
    have hout_S₀ : ∀ v ∈ S₀, (outColorSet T c v).ncard ≤ k - 1 := by
      intro v hv
      have hrain : HasRainbowEndingAt T c v (k - 1) := by
        by_contra h; exact hv h
      exact (outColorSet_finite_and_ncard_le_of_hasRainbowEndingAt hnoR (by omega) hrain).2
    have hout_induce : ∀ {Q : Set V}, Q ⊆ S₀ → ∀ v : Q,
        (outColorSet (T.induce Q) (Assignment.induce c Q) v).ncard ≤ k - 1 := fun {Q} hQ v ↦
      (Set.ncard_le_ncard (outColorSet_induce_subset c Q v)
        (outColorSet_finite T c v.1)).trans (hout_S₀ v.1 (hQ v.2))
    have hR_add_S₀ : R.ncard + S₀.ncard = Fintype.card V := by
      have h := Set.ncard_add_ncard_compl R
      rwa [Nat.card_eq_fintype_card] at h
    -- Step 2: max forward ordering of `T[S₀]` and minimal prefix with a `(k - 2)`-in-robust vertex
    let m : ℕ := Fintype.card S₀
    have hm_eq : m = S₀.ncard := by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    obtain ⟨e, he⟩ := exists_isMaxForwardOrdering (T.induce S₀)
    let Pred : Set V → Prop :=
      fun Q ↦ ∃ v : Q, IsInRobust (T.induce Q) (Assignment.induce c Q) (k - 2) v
    have hPred0 : ¬ Pred ∅ := fun ⟨v, _⟩ ↦ v.2
    have hPredS₀ : Pred S₀ := by
      by_contra hnot
      have hnorob : ∀ v : S₀, ¬ IsInRobust (T.induce S₀) (Assignment.induce c S₀) (k - 2) v :=
        fun v hv ↦ hnot ⟨v, hv⟩
      have hm_le : m ≤ inRobustThreshold l k (k - 2) :=
        card_le_inRobustThreshold_of_not_hasFlash_not_hasRainbow_not_isInRobust (hT.induce S₀)
          (hout_induce Set.Subset.rfl) (fun hF ↦ hnoF (HasFlash.of_induce hF))
          (fun hR ↦ hnoR (HasRainbow.of_induce hR)) hnorob
      omega
    obtain ⟨t, ht1, htm, hPt, hmin⟩ := exists_minimal_prefixSet_pos e Pred hPred0 hPredS₀
    have ht_le : t ≤ inRobustThreshold l k (k - 2) + 1 := by
      let P' : Set V := prefixSet e (t - 1)
      have hnoP' : ∀ v : P', ¬ IsInRobust (T.induce P') (Assignment.induce c P') (k - 2) v :=
        fun v hv ↦ hmin (t - 1) (by omega) ⟨v, hv⟩
      have hP'card : Fintype.card P' ≤ inRobustThreshold l k (k - 2) :=
        card_le_inRobustThreshold_of_not_hasFlash_not_hasRainbow_not_isInRobust (hT.induce P')
          (hout_induce (prefixSet_subset e (t - 1))) (fun hF ↦ hnoF (HasFlash.of_induce hF))
          (fun hR ↦ hnoR (HasRainbow.of_induce hR)) hnoP'
      have hP'eq : Fintype.card P' = t - 1 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ncard_prefixSet_of_le e (by omega)]
      omega
    obtain ⟨vP, hvP_rob⟩ := hPt
    let v : V := vP.1
    have hvP : v ∈ prefixSet e t := vP.2
    have hvS₀ : v ∈ S₀ := prefixSet_subset e t hvP
    have hv_rob : IsInRobust T c (k - 2) v := IsInRobust.of_induce hvP_rob
    have hdeg_ge : (k - 1) * M + 1 ≤ T.outDegree v := by
      have hsdiff := he.ncard_sdiff_prefixSet_le_two_mul_outDegree hT htm hvP
      rw [ncard_sdiff_prefixSet e htm] at hsdiff
      have hsub : 2 * ((k - 1) * M) + 1 ≤ 2 * T.outDegree v := by
        have hM_mul : 2 * (k - 1) * M = 2 * ((k - 1) * M) := by ring
        omega
      omega
    -- Step 3: pigeonhole on outgoing colors of `v`
    let UaSet : κ → Set V := fun a ↦ {u : V | ∃ h : T.Adj v u, c ⟨h⟩ = a}
    have hex_a : ∃ a ∈ outColorSet T c v, M + 1 ≤ (UaSet a).ncard := by
      let Ufin : Finset V := (Set.toFinite (T.outNeighborSet v)).toFinset
      let Ofin : Finset κ := (outColorSet_finite T c v).toFinset
      let Uafin : κ → Finset V := fun a ↦ (Set.toFinite (UaSet a)).toFinset
      have hUfin_card : Ufin.card = T.outDegree v := by
        rw [outDegree_def, ← Set.ncard_coe_finset]
        exact congrArg Set.ncard (Set.Finite.coe_toFinset _)
      have hOfin_card : Ofin.card ≤ k - 1 := by
        have heq : Ofin.card = (outColorSet T c v).ncard := by
          rw [← Set.ncard_coe_finset]
          exact congrArg Set.ncard (Set.Finite.coe_toFinset _)
        rw [heq]; exact hout_S₀ v hvS₀
      have hUafin_card : ∀ a : κ, (Uafin a).card = (UaSet a).ncard := fun a ↦ by
        rw [← Set.ncard_coe_finset]
        exact congrArg Set.ncard (Set.Finite.coe_toFinset _)
      have hU_sub : Ufin ⊆ Ofin.biUnion Uafin := by
        intro u hu
        have hadj : T.Adj v u := mem_outNeighborSet_iff.mp ((Set.Finite.mem_toFinset _).mp hu)
        refine Finset.mem_biUnion.mpr ⟨c ⟨hadj⟩,
          (Set.Finite.mem_toFinset _).mpr (mem_outColorSet_iff.mpr ⟨u, hadj, rfl⟩),
          (Set.Finite.mem_toFinset _).mpr ⟨hadj, rfl⟩⟩
      by_contra hnot
      push Not at hnot
      have hle_sum : T.outDegree v ≤ (k - 1) * M := by
        calc T.outDegree v
            = Ufin.card := hUfin_card.symm
          _ ≤ (Ofin.biUnion Uafin).card := Finset.card_le_card hU_sub
          _ ≤ ∑ a ∈ Ofin, (Uafin a).card := Finset.card_biUnion_le
          _ = ∑ a ∈ Ofin, (UaSet a).ncard := Finset.sum_congr rfl fun a _ ↦ hUafin_card a
          _ ≤ ∑ _a ∈ Ofin, M := Finset.sum_le_sum fun a ha ↦
                Nat.le_of_lt_succ (hnot a ((Set.Finite.mem_toFinset _).mp ha))
          _ = Ofin.card * M := by simp
          _ ≤ (k - 1) * M := Nat.mul_le_mul_right M hOfin_card
      omega
    obtain ⟨a, _, hUa_card⟩ := hex_a
    let Ua : Set V := UaSet a
    -- Step 4: `(k - 2)`-rainbow ending at `v` avoiding `a` gives `(k - 1)`-color set `C`
    obtain ⟨sW, W, hW_len, hW_rain, hW_noa⟩ :=
      hasRainbowAvoidingEndingAt_iff.mp (isInRobust_iff.mp hv_rob a)
    let C : Set κ := insert a {x : κ | x ∈ walkColors c W}
    have hWset_eq : {x : κ | x ∈ walkColors c W} = ((walkColors c W).toFinset : Set κ) := by
      ext x; simp
    have hWset_fin : ({x : κ | x ∈ walkColors c W}).Finite :=
      hWset_eq ▸ (walkColors c W).toFinset.finite_toSet
    have hC_fin : C.Finite := hWset_fin.insert a
    have hWset_card : ({x : κ | x ∈ walkColors c W}).ncard = k - 2 := by
      rw [hWset_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hW_rain,
        length_walkColors, hW_len]
    have hC_card : C.ncard = k - 1 := by
      rw [Set.ncard_insert_of_notMem hW_noa hWset_fin, hWset_card]
      omega
    have hout_Ua : ∀ u ∈ Ua, outColorSet T c u ⊆ C := by
      intro u hu b hb
      obtain ⟨hvu, hcva⟩ := hu
      obtain ⟨w, huw, rfl⟩ := mem_outColorSet_iff.mp hb
      by_contra hbC
      have hb_ne_a : c ⟨huw⟩ ≠ a := fun h ↦ hbC (h ▸ Set.mem_insert a _)
      have hb_not_W : c ⟨huw⟩ ∉ walkColors c W := fun hm ↦ hbC (Set.mem_insert_of_mem a hm)
      have hWu_rain : IsWalkRainbow c (W.cons ⟨hvu⟩) :=
        (isWalkRainbow_cons_iff c W ⟨hvu⟩).mpr ⟨hW_rain, hcva.symm ▸ hW_noa⟩
      have hWuw_rain : IsWalkRainbow c ((W.cons ⟨hvu⟩).cons ⟨huw⟩) := by
        rw [isWalkRainbow_cons_iff]
        refine ⟨hWu_rain, fun hm ↦ ?_⟩
        rw [walkColors_cons, List.mem_append, List.mem_singleton] at hm
        exact hm.elim hb_not_W (hcva ▸ hb_ne_a)
      refine hnoR (hasRainbow_iff.mpr ⟨sW, w, (W.cons ⟨hvu⟩).cons ⟨huw⟩, ?_, hWuw_rain⟩)
      rw [← length_walkColors c, walkColors_cons, walkColors_cons, List.length_append,
        List.length_append, List.length_singleton, List.length_singleton, length_walkColors,
        hW_len]
      omega
    have hUa_walk_cols : ∀ {s t : Ua} (w : TauCeti.ArrowWalk (T.induce Ua).AdjHom s t),
        ∀ b ∈ walkColors (Assignment.induce c Ua) w, b ∈ C := by
      intro s t w b hb
      obtain ⟨x, y, hxy, rfl⟩ := mem_walkColors_induce_exists c w hb
      exact hout_Ua x.1 x.2 (mem_outColorSet_iff.mpr ⟨y.1, hxy, rfl⟩)
    -- Step 5: `S`, `U_{a, b}`, `V_{a, b}` inside `Ua`
    let S : Set V := {u : V | ∃ hu : u ∈ Ua,
      ¬ HasRainbowAt (T.induce Ua) (Assignment.induce c Ua) ⟨u, hu⟩ (k - 1)}
    have hS_sub : S ⊆ Ua := fun _ ⟨hu, _⟩ ↦ hu
    have hS_le : S.ncard ≤ tournamentWalkRamseyNumber l (k - 1) := by
      have hnoFS : ¬ HasFlash (T.induce S) (Assignment.induce c S) l :=
        fun hF ↦ hnoF (HasFlash.of_induce hF)
      have hnoRS : ¬ HasRainbow (T.induce S) (Assignment.induce c S) (k - 1) := by
        intro hR
        obtain ⟨s, t, w, hlen, hw⟩ := hasRainbow_iff.mp hR
        obtain ⟨hu, hnoAt⟩ := s.2
        refine hnoAt (hasRainbowAt_iff.mpr ⟨⟨t.1, hS_sub t.2⟩, walkMapSubset hS_sub w,
          by rw [length_walkMapSubset, hlen], ?_⟩)
        rwa [isWalkRainbow_iff, walkColors_walkMapSubset]
      have hle := card_le_tournamentWalkRamseyNumber_of_not_hasFlash_not_hasRainbow
        (hT.induce S) hnoFS hnoRS
      rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hle
    have hin_Ua_diff_S : ∀ u ∈ Ua \ S, inColorSet T c u ⊆ C := by
      intro u ⟨huUa, huS⟩ b hb
      have hstart : HasRainbowAt (T.induce Ua) (Assignment.induce c Ua) ⟨u, huUa⟩ (k - 1) := by
        by_contra h; exact huS ⟨huUa, h⟩
      obtain ⟨t, p, hp_len, hp_rain⟩ := hasRainbowAt_iff.mp hstart
      obtain ⟨x, hxu, rfl⟩ := mem_inColorSet_iff.mp hb
      by_contra hbC
      have hb_not_p : c ⟨hxu⟩ ∉ walkColors c (walkMapInduce p) := fun hm ↦
        hbC (hUa_walk_cols p (c ⟨hxu⟩) (by rwa [walkColors_mapInduce] at hm))
      have hp'_rain : IsWalkRainbow c (walkMapInduce p) :=
        (isWalkRainbow_mapInduce_iff c p).mpr hp_rain
      let q : TauCeti.ArrowWalk T.AdjHom x t.1 :=
        ((TauCeti.ArrowWalk.nil x).cons ⟨hxu⟩).comp (walkMapInduce p)
      have hq_rain : IsWalkRainbow c q :=
        (isWalkRainbow_nil_cons_comp_iff c ⟨hxu⟩ (walkMapInduce p)).mpr ⟨hp'_rain, hb_not_p⟩
      refine hnoR (hasRainbow_iff.mpr ⟨x, t.1, q, ?_, hq_rain⟩)
      rw [← length_walkColors c]
      simp only [q, walkColors_comp, walkColors_cons, walkColors_nil, List.nil_append,
        List.singleton_append, List.length_cons, length_walkColors, length_walkMapInduce, hp_len]
      omega
    let Uab : κ → Set V := fun b ↦ {u : V | ∃ hu : u ∈ Ua,
      ¬ HasRainbowAvoidingEndingAt (T.induce Ua) (Assignment.induce c Ua) ⟨u, hu⟩ (k - 2) b}
    let Vab : κ → Set V := fun b ↦ {u : V | ∃ hu : u ∈ Ua,
      ¬ HasRainbowAvoidingAt (T.induce Ua) (Assignment.induce c Ua) ⟨u, hu⟩ (k - 2) b}
    have hUab_le : ∀ b : κ, (Uab b).ncard ≤ l * tournamentWalkRamseyNumber l (k - 2) := by
      intro b
      refine ncard_le_mul_tournamentWalkRamseyNumber_of_avoiding_slice hT hl2 hnoF (b := b)
        fun j hR ↦ ?_
      obtain ⟨s, t, w, hlen, hw⟩ := hasRainbow_iff.mp hR
      have hsub : {u ∈ Uab b | flashPotential T c l b u = j.1} ⊆ Ua := fun _ h ↦ h.1.1
      have hnob : b ∉ walkColors (Assignment.induce c _) w := by
        intro hb
        obtain ⟨x, y, hxy, hcxy⟩ := mem_walkColors_induce_exists c w hb
        have hlt := flashPotential_lt_of_adj hl2 hnoF hxy hcxy
        have hx := x.2.2
        have hy := y.2.2
        omega
      obtain ⟨htUa, hnoEnd⟩ := t.2.1
      refine hnoEnd (hasRainbowAvoidingEndingAt_iff.mpr
        ⟨⟨s.1, hsub s.2⟩, walkMapSubset hsub w, by rw [length_walkMapSubset, hlen],
          by rwa [isWalkRainbow_iff, walkColors_walkMapSubset],
          by rwa [walkColors_walkMapSubset]⟩)
    have hVab_le : ∀ b : κ, (Vab b).ncard ≤ l * tournamentWalkRamseyNumber l (k - 2) := by
      intro b
      refine ncard_le_mul_tournamentWalkRamseyNumber_of_avoiding_slice hT hl2 hnoF (b := b)
        fun j hR ↦ ?_
      obtain ⟨s, t, w, hlen, hw⟩ := hasRainbow_iff.mp hR
      have hsub : {u ∈ Vab b | flashPotential T c l b u = j.1} ⊆ Ua := fun _ h ↦ h.1.1
      have hnob : b ∉ walkColors (Assignment.induce c _) w := by
        intro hb
        obtain ⟨x, y, hxy, hcxy⟩ := mem_walkColors_induce_exists c w hb
        have hlt := flashPotential_lt_of_adj hl2 hnoF hxy hcxy
        have hx := x.2.2
        have hy := y.2.2
        omega
      obtain ⟨hsUa, hnoAt⟩ := s.2.1
      refine hnoAt (hasRainbowAvoidingAt_iff.mpr
        ⟨⟨t.1, hsub t.2⟩, walkMapSubset hsub w, by rw [length_walkMapSubset, hlen],
          by rwa [isWalkRainbow_iff, walkColors_walkMapSubset],
          by rwa [walkColors_walkMapSubset]⟩)
    -- Step 6: remove `S ∪ ⋃ b ∈ C, (Uab b ∪ Vab b)` from `Ua`
    let Cfin : Finset κ := hC_fin.toFinset
    have hCfin_card : Cfin.card = k - 1 := by
      rw [← Set.ncard_coe_finset]
      simpa [Cfin] using hC_card
    let Sfin : Finset V := (Set.toFinite S).toFinset
    let UabFin : κ → Finset V := fun b ↦ (Set.toFinite (Uab b)).toFinset
    let VabFin : κ → Finset V := fun b ↦ (Set.toFinite (Vab b)).toFinset
    let Bad : Set V := S ∪ ⋃ b ∈ C, (Uab b ∪ Vab b)
    let Badfin : Finset V := (Set.toFinite Bad).toFinset
    have hBadfin_sub : Badfin ⊆ Sfin ∪ Cfin.biUnion fun b ↦ UabFin b ∪ VabFin b := by
      intro u hu
      have huBad : u ∈ Bad := (Set.Finite.mem_toFinset _).mp hu
      rcases huBad with huS | huUV
      · exact Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr huS)
      · rw [Set.mem_iUnion₂] at huUV
        obtain ⟨b, hbC, hbUV⟩ := huUV
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b,
          (Set.Finite.mem_toFinset _).mpr hbC, ?_⟩)
        rcases hbUV with hbU | hbV
        · exact Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hbU)
        · exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hbV)
    have hSfin_card : Sfin.card = S.ncard := by
      rw [← Set.ncard_coe_finset]; exact congrArg Set.ncard (Set.Finite.coe_toFinset _)
    have hUabFin_card : ∀ b : κ, (UabFin b).card = (Uab b).ncard := fun b ↦ by
      rw [← Set.ncard_coe_finset]; exact congrArg Set.ncard (Set.Finite.coe_toFinset _)
    have hVabFin_card : ∀ b : κ, (VabFin b).card = (Vab b).ncard := fun b ↦ by
      rw [← Set.ncard_coe_finset]; exact congrArg Set.ncard (Set.Finite.coe_toFinset _)
    have hBadfin_card : Badfin.card = Bad.ncard := by
      rw [← Set.ncard_coe_finset]; exact congrArg Set.ncard (Set.Finite.coe_toFinset _)
    have hBad_le : Bad.ncard ≤ M := by
      have hbi : (Cfin.biUnion fun b ↦ UabFin b ∪ VabFin b).card ≤
          2 * (k - 1) * l * tournamentWalkRamseyNumber l (k - 2) := by
        calc (Cfin.biUnion fun b ↦ UabFin b ∪ VabFin b).card
            ≤ ∑ b ∈ Cfin, (UabFin b ∪ VabFin b).card := Finset.card_biUnion_le
          _ ≤ ∑ b ∈ Cfin, ((UabFin b).card + (VabFin b).card) :=
                Finset.sum_le_sum fun b _ ↦ Finset.card_union_le _ _
          _ = ∑ b ∈ Cfin, ((Uab b).ncard + (Vab b).ncard) :=
                Finset.sum_congr rfl fun b _ ↦ by rw [hUabFin_card b, hVabFin_card b]
          _ ≤ ∑ _b ∈ Cfin,
                (l * tournamentWalkRamseyNumber l (k - 2) +
                  l * tournamentWalkRamseyNumber l (k - 2)) :=
                Finset.sum_le_sum fun b _ ↦ Nat.add_le_add (hUab_le b) (hVab_le b)
          _ = Cfin.card *
                (l * tournamentWalkRamseyNumber l (k - 2) +
                  l * tournamentWalkRamseyNumber l (k - 2)) := by simp
          _ = 2 * (k - 1) * l * tournamentWalkRamseyNumber l (k - 2) := by
                rw [hCfin_card]; ring
      calc Bad.ncard
          = Badfin.card := hBadfin_card.symm
        _ ≤ (Sfin ∪ Cfin.biUnion fun b ↦ UabFin b ∪ VabFin b).card :=
              Finset.card_le_card hBadfin_sub
        _ ≤ Sfin.card + (Cfin.biUnion fun b ↦ UabFin b ∪ VabFin b).card :=
              Finset.card_union_le _ _
        _ = S.ncard + (Cfin.biUnion fun b ↦ UabFin b ∪ VabFin b).card := by rw [hSfin_card]
        _ ≤ M := by dsimp only [M]; omega
    have hne : (Ua \ Bad).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hle := Set.ncard_le_ncard hempty (Set.toFinite Bad)
      have hUa_eq : Ua.ncard = (UaSet a).ncard := rfl
      omega
    obtain ⟨u, huUa, huNotBad⟩ := hne
    have huNotS : u ∉ S := fun h ↦ huNotBad (Or.inl h)
    have huNotUab : ∀ b ∈ C, u ∉ Uab b := fun b hb h ↦
      huNotBad (Or.inr (Set.mem_biUnion hb (Or.inl h)))
    have huNotVab : ∀ b ∈ C, u ∉ Vab b := fun b hb h ↦
      huNotBad (Or.inr (Set.mem_biUnion hb (Or.inr h)))
    -- Step 7: conclude `u` is strongly `(k - 2)`-robust with color set `C`
    refine ⟨u, isStronglyRobust_iff.mpr ⟨C, hC_fin, by omega, ?_, fun b hb ↦ ?_⟩⟩
    · rw [incidentColorSet_def]
      exact Set.union_subset (hin_Ua_diff_S u ⟨huUa, huNotS⟩) (hout_Ua u huUa)
    · have hCb_fin : (C \ {b}).Finite := hC_fin.sdiff
      have hCb_card : (C \ {b}).ncard = k - 2 := by
        rw [Set.ncard_sdiff_singleton_of_mem hb, hC_card]
        omega
      have hcols_eq : ∀ {s t : Ua} (w : TauCeti.ArrowWalk (T.induce Ua).AdjHom s t),
          w.length = k - 2 → IsWalkRainbow (Assignment.induce c Ua) w →
          b ∉ walkColors (Assignment.induce c Ua) w →
          {x | x ∈ walkColors c (walkMapInduce w)} = C \ {b} := by
        intro s t w hlen hrain hnob
        have hsub : {x | x ∈ walkColors c (walkMapInduce w)} ⊆ C \ {b} := by
          intro x hx
          have hx' : x ∈ walkColors (Assignment.induce c Ua) w := by
            simpa [walkColors_mapInduce] using hx
          exact ⟨hUa_walk_cols w x hx', fun hxb ↦ hnob (hxb ▸ hx')⟩
        have hcard_w : ({x | x ∈ walkColors c (walkMapInduce w)}).ncard = k - 2 := by
          have heq : {x | x ∈ walkColors c (walkMapInduce w)} =
              ((walkColors c (walkMapInduce w)).toFinset : Set κ) := by ext x; simp
          rw [heq, Set.ncard_coe_finset,
            List.toFinset_card_of_nodup ((isWalkRainbow_mapInduce_iff c w).mpr hrain),
            length_walkColors, length_walkMapInduce, hlen]
        exact Set.eq_of_subset_of_ncard_le hsub (by omega) hCb_fin
      constructor
      · have hend : HasRainbowAvoidingEndingAt (T.induce Ua)
            (Assignment.induce c Ua) ⟨u, huUa⟩ (k - 2) b := by
          by_contra h; exact huNotUab b hb ⟨huUa, h⟩
        obtain ⟨s, w, hlen, hrain, hnob⟩ := hasRainbowAvoidingEndingAt_iff.mp hend
        exact ⟨s.1, walkMapInduce w, by rw [length_walkMapInduce, hlen],
          (isWalkRainbow_mapInduce_iff c w).mpr hrain, hcols_eq w hlen hrain hnob⟩
      · have hstart : HasRainbowAvoidingAt (T.induce Ua)
            (Assignment.induce c Ua) ⟨u, huUa⟩ (k - 2) b := by
          by_contra h; exact huNotVab b hb ⟨huUa, h⟩
        obtain ⟨t, w, hlen, hrain, hnob⟩ := hasRainbowAvoidingAt_iff.mp hstart
        exact ⟨t.1, walkMapInduce w, by rw [length_walkMapInduce, hlen],
          (isWalkRainbow_mapInduce_iff c w).mpr hrain, hcols_eq w hlen hrain hnob⟩

end SizeStronglyRobust

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witnesses on `Fin 5` exercising `\label{lem:stronglyrobustflash}` and
`\label{lem:fewcolflash}` (both general and transitive forms), together with positive and negative
witnesses for `Digraph.IsStronglyRobust`. -/
theorem exists_stronglyRobust_witnesses :
    Nontrivial (Fin 5) ∧
      ∃ (T : Digraph (Fin 5)) (c : TauCeti.Assignment T.AdjHom (Fin 2)),
        T.IsTournament ∧ IsTrans (Fin 5) T.Adj ∧
        ¬ HasFlash T c 3 ∧ ¬ HasRainbow T c 3 ∧
        IsStronglyRobust T c 1 2 ∧ ¬ IsStronglyRobust T c 1 0 ∧
        ({b : Fin 2 | HasColorFlash T c b 2}).ncard = 2 ∧
        (∀ v : Fin 5, (flashColorSet T c 2 v).ncard ≤ 2) ∧
        (∃ U : Set (Fin 5), ¬ HasFlash (T.induce U) (Assignment.induce c U) 2 ∧
          (5 : ℝ) * ((2 : ℝ) / (3 : ℝ)) ^ 2 ≤ (U.ncard : ℝ)) ∧
        ((5 : ℝ) ≤ (transitiveWalkRamseyNumber 2 3 : ℝ) * ((3 : ℝ) / (2 : ℝ)) ^ 2) ∧
        ((5 : ℝ) ≤ (tournamentWalkRamseyNumber 2 3 : ℝ) * ((3 : ℝ) / (2 : ℝ)) ^ 2) := by
  let T : Digraph (Fin 5) := ofLinearOrder (inferInstance : LinearOrder (Fin 5))
  let c : TauCeti.Assignment T.AdjHom (Fin 2) :=
    Assignment.ofRelFun fun u v ↦ if u = 1 ∨ v = 4 then 1 else 0
  have hT : T.IsTournament := isTournament_ofLinearOrder _
  have htrans : IsTrans (Fin 5) T.Adj := isTrans_ofLinearOrder _
  have hnoR : ¬ HasRainbow T c 3 := by
    intro hR
    obtain ⟨_, _, w, hlen, hw⟩ := hasRainbow_iff.mp hR
    have hle : (walkColors c w).length ≤ Fintype.card (Fin 2) :=
      (isWalkRainbow_iff c w).mp hw |>.length_le_card
    rw [length_walkColors, hlen, Fintype.card_fin] at hle
    omega
  have hnoF : ¬ HasFlash T c 3 := by
    intro hF
    obtain ⟨s₀, s₄, w, hlen, hw⟩ := hasFlash_iff.mp hF
    cases w with
    | nil => simp at hlen
    | @cons x₃ _ p₃ e₃ =>
      cases p₃ with
      | nil => simp at hlen
      | @cons x₂ _ p₂ e₂ =>
        cases p₂ with
        | nil => simp at hlen
        | @cons x₁ _ p₁ e₁ =>
          have h12 : x₁.1 < x₂.1 := (ofLinearOrder_adj _ _ _).mp e₁.down
          have h23 : x₂.1 < x₃.1 := (ofLinearOrder_adj _ _ _).mp e₂.down
          have h34 : x₃.1 < s₄.1 := (ofLinearOrder_adj _ _ _).mp e₃.down
          have hc12 : c e₁ = c e₂ :=
            (isWalkFlash_iff c _).mp hw (c e₁) (by simp) (c e₂) (by simp)
          have hc23 : c e₂ = c e₃ :=
            (isWalkFlash_iff c _).mp hw (c e₂) (by simp) (c e₃) (by simp)
          simp only [c, Assignment.ofRelFun_apply] at hc12 hc23
          have hx₂_cases : x₂ = 1 ∨ x₂ = 2 := by
            rcases (show x₂.1 = 1 ∨ x₂.1 = 2 by omega) with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          rcases hx₂_cases with rfl | rfl
          · have hx₁ : x₁ = 0 := Fin.ext (by omega)
            subst hx₁
            simp at hc12
          · have hx₃ : x₃ = 3 := Fin.ext (by omega)
            have hs₄ : s₄ = 4 := Fin.ext (by omega)
            subst hx₃; subst hs₄
            simp at hc23
  have hstrong : IsStronglyRobust T c (3 - 2) 2 := by
    refine isStronglyRobust_iff.mpr ⟨Set.univ, Set.finite_univ, by simp, Set.subset_univ _, ?_⟩
    intro a _
    fin_cases a
    · refine ⟨⟨1, (TauCeti.ArrowWalk.nil 1).cons ⟨(ofLinearOrder_adj _ _ _).mpr (by decide)⟩,
          rfl, isWalkRainbow_singleton c _, ?_⟩,
        ⟨4, (TauCeti.ArrowWalk.nil 2).cons ⟨(ofLinearOrder_adj _ _ _).mpr (by decide)⟩,
          rfl, isWalkRainbow_singleton c _, ?_⟩⟩ <;>
      · ext x; fin_cases x <;> simp [c]
    · refine ⟨⟨0, (TauCeti.ArrowWalk.nil 0).cons ⟨(ofLinearOrder_adj _ _ _).mpr (by decide)⟩,
          rfl, isWalkRainbow_singleton c _, ?_⟩,
        ⟨3, (TauCeti.ArrowWalk.nil 2).cons ⟨(ofLinearOrder_adj _ _ _).mpr (by decide)⟩,
          rfl, isWalkRainbow_singleton c _, ?_⟩⟩ <;>
      · ext x; fin_cases x <;> simp [c]
  have hnot_strong : ¬ IsStronglyRobust T c 1 0 := by
    intro h
    obtain ⟨C, _, hCcard, _, hrob⟩ := isStronglyRobust_iff.mp h
    obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (by omega : C.ncard ≠ 0)
    obtain ⟨⟨s, w, hlen, _, _⟩, _⟩ := hrob a ha
    cases w with
    | nil => simp at hlen
    | @cons x _ _ e =>
      have hlt : x < (0 : Fin 5) := (ofLinearOrder_adj _ _ _).mp e.down
      exact Fin.not_lt_zero x hlt
  have htwo_eq : ({b : Fin 2 | HasColorFlash T c b 2}).ncard = 2 := by
    have hle := (ncard_twoFlashColorSet_le_of_exists_isStronglyRobust hT (by omega) hnoR
      ⟨2, hstrong⟩).2
    have h0 : HasColorFlash T c 0 2 := by
      have h02 : T.Adj 0 2 := (ofLinearOrder_adj _ _ _).mpr (by decide)
      have h23 : T.Adj 2 3 := (ofLinearOrder_adj _ _ _).mpr (by decide)
      refine hasColorFlash_iff.mpr
        ⟨0, 3, ((TauCeti.ArrowWalk.nil 0).cons ⟨h02⟩).cons ⟨h23⟩, rfl, ?_⟩
      simp [isWalkColorFlash_iff, c]
    have h1 : HasColorFlash T c 1 2 := by
      have h12 : T.Adj 1 2 := (ofLinearOrder_adj _ _ _).mpr (by decide)
      have h24 : T.Adj 2 4 := (ofLinearOrder_adj _ _ _).mpr (by decide)
      refine hasColorFlash_iff.mpr
        ⟨1, 4, ((TauCeti.ArrowWalk.nil 1).cons ⟨h12⟩).cons ⟨h24⟩, rfl, ?_⟩
      simp [isWalkColorFlash_iff, c]
    have huniv : {b : Fin 2 | HasColorFlash T c b 2} = Set.univ := by
      ext b; fin_cases b <;> simp [h0, h1]
    have hge : 2 ≤ ({b : Fin 2 | HasColorFlash T c b 2}).ncard := by
      rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have hcol : ∀ v : Fin 5, (flashColorSet T c 2 v).ncard ≤ 2 :=
    ncard_flashColorSet_two_le_of_exists_isStronglyRobust hT (by omega) hnoR ⟨2, hstrong⟩
  have hsub := exists_subset_not_hasFlash_and_card_ge (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
    hnoF hcol
  have htrans_bd := card_le_transitiveWalkRamseyNumber_mul_div_pow_of_ncard_flashColorSet_le
    hT htrans (by omega : 1 ≤ 2) (by omega : 2 ≤ 3) hnoF hnoR hcol
  have htourn_bd := card_le_tournamentWalkRamseyNumber_mul_div_pow_of_ncard_flashColorSet_le
    hT (by omega : 1 ≤ 2) (by omega : 2 ≤ 3) hnoF hnoR hcol
  refine ⟨inferInstance, T, c, hT, htrans, hnoF, hnoR, hstrong, hnot_strong, htwo_eq, hcol,
      ?_, ?_, ?_⟩
  · simpa using hsub
  · simpa using htrans_bd
  · simpa using htourn_bd

end Witnesses

end Papers.arxiv_2305_13422

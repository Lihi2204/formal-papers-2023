module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2311_17010.ChainDecompositionBuild
import Papers.arxiv_2311_17010.Obstructions
import Mathlib.Data.Finset.Card

/-!
# Chain Decomposition Theorem (`Theorem~\ref{thm:ChainDecomposition}`)

Completes the proof of `Theorem~\ref{thm:ChainDecomposition}` (`main.tex:120-124`), packaging
`findChainDecompositionData` and `buildComponent_spec` into `findChainDecompositionData_spec`,
`findChainDecomposition`, and `theorem_ChainDecomposition`.

## Main results

* `Papers.arxiv_2311_17010.findChainDecompositionData_spec`
* `Papers.arxiv_2311_17010.findChainDecomposition`
* `Papers.arxiv_2311_17010.theorem_ChainDecomposition`
-/

public section

namespace Papers.arxiv_2311_17010

/-- Full soundness and completeness specification for `findChainDecompositionData` on any
`5`-obstruction-free graph `G : SimpleGraph (Fin n)`. -/
theorem findChainDecompositionData_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hno5 : ∀ A B : Finset (Fin n), ¬ IsObstruction G 5 A B) :
    let (comps, lon) := findChainDecompositionData G
    (∀ c ∈ comps, c.IsValid G) ∧
    (comps.Pairwise fun c₁ c₂ => Disjoint c₁.verts c₂.verts) ∧
    (∀ c ∈ comps, Disjoint lon c.verts) ∧
    (∀ v : Fin n, v ∈ lon ∨ ∃ c ∈ comps, v ∈ c.verts) ∧
    (∀ v ∈ lon, IsLonely G v) ∧
    (∀ a b c d : Fin n, IsSquare G a b c d →
      ∃ comp ∈ comps, a ∈ comp.verts ∧ b ∈ comp.verts ∧ c ∈ comp.verts ∧ d ∈ comp.verts) := by
  obtain ⟨hdeg, hk23⟩ := (no_obstruction_five_iff G).mp hno5
  set step : Finset (Fin n) × List (ChainComponent (Fin n)) × Finset (Fin n) → Fin n →
      Finset (Fin n) × List (ChainComponent (Fin n)) × Finset (Fin n) :=
    fun acc v =>
      let (vis, comps, lon) := acc
      if v ∈ vis then (vis, comps, lon)
      else
        match findSquareContaining G v with
        | none => (insert v vis, comps, insert v lon)
        | some _ =>
          let comp := buildComponent G v
          (vis ∪ comp.verts, comps ++ [comp], lon)
  -- Invariant over prefix list `L`:
  have hfold : ∀ (L : List (Fin n)),
      let acc := L.foldl step (∅, [], ∅)
      (∀ v ∈ L, v ∈ acc.1) ∧
      (∀ v, v ∈ acc.1 ↔ v ∈ acc.2.2 ∨ ∃ c ∈ acc.2.1, v ∈ c.verts) ∧
      (∀ c ∈ acc.2.1, c.IsValid G ∧ ∃ u, c.verts = sqComponent G u) ∧
      (acc.2.1.Pairwise fun c₁ c₂ => Disjoint c₁.verts c₂.verts) ∧
      (∀ c ∈ acc.2.1, Disjoint acc.2.2 c.verts) ∧
      (∀ v ∈ acc.2.2, IsLonely G v) := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      refine ⟨(fun _ h => by cases h), (fun v => by simp), (fun _ h => by cases h),
        List.Pairwise.nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | append_singleton xs v ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := xs.foldl step (∅, [], ∅)
      obtain ⟨hcov, hvis_iff, hvalid, hpair, hldisj, hlon⟩ := ih
      dsimp only [step]
      by_cases hv : v ∈ acc.1
      · simp only [hv, ↓reduceIte]
        refine ⟨fun x hx => ?_, hvis_iff, hvalid, hpair, hldisj, hlon⟩
        rcases List.mem_append.mp hx with h | h
        · exact hcov x h
        · rw [List.mem_singleton.mp h]; exact hv
      · simp only [hv, ↓reduceIte]
        cases hsq : findSquareContaining G v with
        | none =>
          have hv_lon : IsLonely G v := (findSquareContaining_none_iff G v).mp hsq
          refine ⟨fun x hx => ?_, fun x => ?_, hvalid, hpair, fun c hc => ?_, fun x hx => ?_⟩
          · rcases List.mem_append.mp hx with h | h
            · exact Finset.mem_insert_of_mem (hcov x h)
            · rw [List.mem_singleton.mp h]; exact Finset.mem_insert_self v acc.1
          · simp only [Finset.mem_insert, hvis_iff]
            tauto
          · rw [Finset.disjoint_insert_left]
            exact ⟨fun hvc => hv ((hvis_iff v).mpr (Or.inr ⟨c, hc, hvc⟩)), hldisj c hc⟩
          · rcases Finset.mem_insert.mp hx with rfl | h
            · exact hv_lon
            · exact hlon x h
        | some q =>
          rcases q with ⟨a, b, c, d⟩
          obtain ⟨hcomp_val, hcomp_eq⟩ := buildComponent_spec G hdeg hk23 hsq
          set comp := buildComponent G v
          have hv_in_comp : v ∈ comp.verts := hcomp_eq ▸ self_mem_sqComponent G v
          have hdisj_old : ∀ c' ∈ acc.2.1, Disjoint c'.verts comp.verts := by
            intro c' hc'
            obtain ⟨-, u, hu_eq⟩ := hvalid c' hc'
            rw [hu_eq, hcomp_eq]
            refine sqComponent_disjoint_of_not_mem G fun hvu => hv ?_
            exact (hvis_iff v).mpr (Or.inr ⟨c', hc', hu_eq ▸ hvu⟩)
          have hdisj_lon : Disjoint acc.2.2 comp.verts := by
            rw [Finset.disjoint_left]
            intro x hxl hxc
            rw [hcomp_eq] at hxc
            have hxv := (mem_sqComponent_iff G v x).mp hxc
            obtain ⟨hav, hsqv⟩ := findSquareContaining_some G hsq
            have hnot_lon : ¬ IsLonely G x := by
              by_cases hxe : x = v
              · subst hxe; intro hl; exact (hl a b c d hsqv).1 hav.symm
              · cases hxv with
                | refl => exact absurd rfl hxe
                | @tail w _ _ hwx =>
                  obtain ⟨-, p, q', r, s, hs, -, hxm⟩ := (sqShareBool_eq_true_iff G w x).mp hwx
                  intro hl
                  have h4 := hl p q' r s hs
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxm
                  rcases hxm with rfl | rfl | rfl | rfl <;> tauto
            exact hnot_lon (hlon x hxl)
          refine ⟨fun x hx => ?_, fun x => ?_, fun c' hc' => ?_, ?_, fun c' hc' => ?_, hlon⟩
          · rcases List.mem_append.mp hx with h | h
            · exact Finset.mem_union_left _ (hcov x h)
            · rw [List.mem_singleton.mp h]; exact Finset.mem_union_right _ hv_in_comp
          · simp only [Finset.mem_union, hvis_iff, List.mem_append, List.mem_singleton]
            constructor
            · rintro ((h1 | ⟨c', hc', hxc'⟩) | h2)
              · exact Or.inl h1
              · exact Or.inr ⟨c', Or.inl hc', hxc'⟩
              · exact Or.inr ⟨comp, Or.inr rfl, h2⟩
            · rintro (h1 | ⟨c', hc' | rfl, hxc'⟩)
              · exact Or.inl (Or.inl h1)
              · exact Or.inl (Or.inr ⟨c', hc', hxc'⟩)
              · exact Or.inr hxc'
          · rcases List.mem_append.mp hc' with h | h
            · exact hvalid c' h
            · rw [List.mem_singleton.mp h]; exact ⟨hcomp_val, v, hcomp_eq⟩
          · rw [List.pairwise_append]
            exact ⟨hpair, List.pairwise_singleton _ _, fun c' hc' c'' hc'' => by
              rw [List.mem_singleton.mp hc'']; exact hdisj_old c' hc'⟩
          · rcases List.mem_append.mp hc' with h | h
            · exact hldisj c' h
            · rw [List.mem_singleton.mp h]; exact hdisj_lon
  have hfin := hfold (List.finRange n)
  obtain ⟨hcov, hvis_iff, hvalid, hpair, hldisj, hlon⟩ := hfin
  refine ⟨fun c hc => (hvalid c hc).1, hpair, hldisj,
    fun v => (hvis_iff v).mp (hcov v (List.mem_finRange v)), hlon, ?_⟩
  intro a b c d hsq
  rcases (hvis_iff a).mp (hcov a (List.mem_finRange a)) with halon | ⟨comp, hcomp, hac⟩
  · exact absurd rfl (hlon a halon a b c d hsq).1
  · obtain ⟨-, u, hu_eq⟩ := hvalid comp hcomp
    rw [hu_eq] at hac
    have h4 := square_subset_sqComponent G hsq hac
    exact ⟨comp, hcomp, hu_eq ▸ h4.1, hu_eq ▸ h4.2.1, hu_eq ▸ h4.2.2.1, hu_eq ▸ h4.2.2.2⟩

/-- Constructive `Theorem~\ref{thm:ChainDecomposition}`: builds a verified
`ChainDecomposition (Fin n) G` for any `5`-obstruction-free graph `G : SimpleGraph (Fin n)`. -/
def findChainDecomposition {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hno5 : ∀ A B : Finset (Fin n), ¬ IsObstruction G 5 A B) :
    ChainDecomposition (Fin n) G :=
  let data := findChainDecompositionData G
  have h := findChainDecompositionData_spec G hno5
  ⟨data.1, data.2, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- `Theorem~\ref{thm:ChainDecomposition}` (`main.tex:180,203,231,254`): every `5`-obstruction-free
graph `G : SimpleGraph (Fin n)` admits a chain decomposition into vertex-disjoint ladders and
hexagons plus lonely nodes containing every `4`-cycle. -/
theorem theorem_ChainDecomposition {n : ℕ} (G : SimpleGraph (Fin n))
    (hno5 : ∀ A B : Finset (Fin n), ¬ IsObstruction G 5 A B) :
    Nonempty (ChainDecomposition (Fin n) G) := by
  classical
  exact ⟨findChainDecomposition G hno5⟩

end Papers.arxiv_2311_17010

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Draganić, Abhishek Methuku, David
   Munhá Correia, Benny Sudakov, "Cycles with many chords", arXiv:2306.09157,
   https://arxiv.org/abs/2306.09157, DOI: https://doi.org/10.1002/rsa.21207. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09157.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Hall.Basic

/-!
# Almost-Regular Subgraphs (Lemma 2.3, Section 2.1)

This module formalizes Lemma 2.3 (Bucić–Kwan–Pokrovskiy–Sudakov–Tran–Wagner, 2020) of
Draganić–Methuku–Munhá Correia–Sudakov (2024), *Cycles with many chords* (`arXiv:2306.09157`),
together with the graph-peeling helpers used in Section 2.1:

* `lemma_almostregsubgraph` (Lemma 2.3): every graph on `n ≥ 2` vertices contains a
  `6`-almost-regular subgraph with average degree at least `d(G) / (100 log n)`.
-/

public section

namespace Papers.arxiv_2306_09157

open Finset SimpleGraph

variable {V : Type*}

/-- Graph isomorphisms preserve average degree. -/
theorem avgDegree_congr_iso {W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : avgDegree G = avgDegree H := by
  rw [avgDegree_def, avgDegree_def, e.card_edgeFinset_eq, Fintype.card_congr e.toEquiv]

/-- The degree of a vertex in an induced subgraph `G[S]` equals the number of its neighbors in
`S`. -/
theorem card_neighborFinset_induce (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : S) :
    (G.induce (S : Set V)).degree v = (S.filter (G.Adj v.1)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w.1)
    (fun w hw => Finset.mem_filter.mpr ⟨w.2, by simpa [SimpleGraph.mem_neighborFinset] using hw⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun w hw => let ⟨hwS, hadj⟩ := Finset.mem_filter.mp hw
      ⟨⟨w, hwS⟩, by simpa [SimpleGraph.mem_neighborFinset] using hadj, rfl⟩)

private def induceUnivIso (G : SimpleGraph V) [Fintype V] :
    G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
  { toFun := Subtype.val, invFun := fun v => ⟨v, Finset.mem_univ v⟩
    left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }

private lemma card_edgeFinset_induce_erase_add_degree [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {x : V} (hx : x ∈ S) :
    (G.induce ((S.erase x : Finset V) : Set V)).edgeFinset.card +
      (G.induce (S : Set V)).degree ⟨x, hx⟩ = (G.induce (S : Set V)).edgeFinset.card := by
  let e : (G.induce ((S.erase x : Finset V) : Set V)) ≃g
      (G.induce (S : Set V)).induce ({⟨x, hx⟩}ᶜ : Set S) :=
    { toFun := fun ⟨y, hy⟩ => ⟨⟨y, Finset.mem_of_mem_erase hy⟩, by
        simpa [Subtype.ext_iff] using Finset.ne_of_mem_erase hy⟩
      invFun := fun ⟨⟨y, hyS⟩, hne⟩ => ⟨y, Finset.mem_erase.mpr
        ⟨by simpa [Subtype.ext_iff] using hne, hyS⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, map_rel_iff' := Iff.rfl }
  have h1 : (G.induce ((S.erase x : Finset V) : Set V)).edgeFinset.card =
      ((G.induce (S : Set V)).deleteIncidenceSet ⟨x, hx⟩).edgeFinset.card := by
    rw [e.card_edgeFinset_eq,
      ← SimpleGraph.card_edgeFinset_induce_compl_singleton (G.induce (S : Set V)) ⟨x, hx⟩]
    exact congrArg Finset.card (by ext a; simp only [SimpleGraph.mem_edgeFinset]; rfl)
  rw [h1, SimpleGraph.card_edgeFinset_deleteIncidenceSet]
  refine Nat.sub_add_cancel ?_
  rw [← SimpleGraph.card_incidenceFinset_eq_degree]
  exact Finset.card_le_card ((G.induce (S : Set V)).incidenceFinset_subset ⟨x, hx⟩)

/-- Deleting a vertex of degree strictly less than `d(G[S]) / 2` from a graph of positive average
degree leaves a nonempty graph whose average degree does not decrease. -/
theorem avgDegree_induce_erase_ge [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {x : V} (hx : x ∈ S) (hpos : 0 < avgDegree (G.induce (S : Set V)))
    (hdeg : ((G.induce (S : Set V)).degree ⟨x, hx⟩ : ℝ) < avgDegree (G.induce (S : Set V)) / 2) :
    (S.erase x).Nonempty ∧
      avgDegree (G.induce (S : Set V)) ≤ avgDegree (G.induce ((S.erase x : Finset V) : Set V)) := by
  have hcS : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
  have hcSe : Fintype.card ((S.erase x : Finset V) : Set V) = (S.erase x).card :=
    Fintype.card_coe (S.erase x)
  have hS2 : 2 ≤ S.card := by
    by_contra hlt
    have hch := (G.induce (S : Set V)).card_edgeFinset_le_card_choose_two
    rw [hcS, Nat.choose_eq_zero_of_lt (by omega)] at hch
    rw [avgDegree_def, Nat.le_zero.mp hch] at hpos; simp at hpos
  have hne : (S.erase x).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega)
  refine ⟨hne, ?_⟩
  conv_rhs => rw [avgDegree_def]
  rw [hcSe, le_div_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hne))]
  have hsplitR : ((G.induce ((S.erase x : Finset V) : Set V)).edgeFinset.card : ℝ) +
      ((G.induce (S : Set V)).degree ⟨x, hx⟩ : ℝ) =
      ((G.induce (S : Set V)).edgeFinset.card : ℝ) := by
    exact_mod_cast card_edgeFinset_induce_erase_add_degree G S hx
  have hcard : ((S.erase x).card : ℝ) = (S.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hx, Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one]
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  have h2e : avgDegree (G.induce (S : Set V)) * (S.card : ℝ) =
      2 * ((G.induce (S : Set V)).edgeFinset.card : ℝ) := by
    rw [avgDegree_def, hcS, div_mul_cancel₀ _ hSpos.ne']
  rw [hcard]; linarith

private lemma peel_to_almost_regular [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (hpos : 0 < avgDegree F) (hmax : (F.maxDegree : ℝ) ≤ 3 * avgDegree F) :
    ∃ T : Finset V, T.Nonempty ∧
      avgDegree F ≤ avgDegree (F.induce (T : Set V)) ∧
      IsKAlmostRegular (F.induce (T : Set V)) 6 := by
  classical
  have haux : ∀ (n : ℕ) (T : Finset V), T.card = n → T.Nonempty →
      avgDegree F ≤ avgDegree (F.induce (T : Set V)) →
      ∃ T' ⊆ T, T'.Nonempty ∧ avgDegree F ≤ avgDegree (F.induce (T' : Set V)) ∧
        ∀ v : T', avgDegree (F.induce (T' : Set V)) / 2 ≤
          ((F.induce (T' : Set V)).degree v : ℝ) := fun n => by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro T hcard hTne havg
      by_cases hall : ∀ v : T, avgDegree (F.induce (T : Set V)) / 2 ≤
          ((F.induce (T : Set V)).degree v : ℝ)
      · exact ⟨T, Finset.Subset.rfl, hTne, havg, hall⟩
      · push Not at hall; obtain ⟨⟨v, hv⟩, hdeg⟩ := hall
        obtain ⟨hne', havg'⟩ := avgDegree_induce_erase_ge F T hv (lt_of_lt_of_le hpos havg) hdeg
        have hcard' : (T.erase v).card < n := by
          rw [Finset.card_erase_of_mem hv, hcard]
          exact Nat.sub_lt (hcard ▸ Finset.card_pos.mpr hTne) Nat.zero_lt_one
        obtain ⟨T', hT'sub, hT'ne, hT'avg, hT'deg⟩ :=
          ih (T.erase v).card hcard' (T.erase v) rfl hne' (havg.trans havg')
        exact ⟨T', hT'sub.trans (Finset.erase_subset v T), hT'ne, hT'avg, hT'deg⟩
  have huniv_ne : (Finset.univ : Finset V).Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have : IsEmpty V := ⟨fun v => by simpa [h] using Finset.mem_univ v⟩
    rw [avgDegree_def, Fintype.card_eq_zero] at hpos; simp at hpos
  obtain ⟨T, _, hTne, hTavg, hTdeg⟩ := haux (Finset.univ : Finset V).card Finset.univ rfl huniv_ne
    (by rw [avgDegree_congr_iso (induceUnivIso F)])
  refine ⟨T, hTne, hTavg, ?_⟩
  rw [isKAlmostRegular_iff]; have : Nonempty T := hTne.to_subtype
  obtain ⟨u, hu⟩ := (F.induce (T : Set V)).exists_maximal_degree_vertex
  obtain ⟨w, hw⟩ := (F.induce (T : Set V)).exists_minimal_degree_vertex
  have hmaxT : ((F.induce (T : Set V)).maxDegree : ℝ) ≤ (F.maxDegree : ℝ) := by
    rw [hu]; exact_mod_cast (show (F.induce (T : Set V)).degree u ≤ F.degree u.1 by
      rw [card_neighborFinset_induce, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun z hz => by
        simpa [SimpleGraph.mem_neighborFinset] using (Finset.mem_filter.mp hz).2).trans
      (F.degree_le_maxDegree u.1)
  have hminT : avgDegree F / 2 ≤ ((F.induce (T : Set V)).minDegree : ℝ) :=
    hw ▸ (div_le_div_of_nonneg_right hTavg (by norm_num)).trans (hTdeg w)
  linarith

private lemma exists_two_regular_subgraph [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (he : Fintype.card V ≤ G.edgeFinset.card) :
    ∃ (S : Finset V) (G' : SimpleGraph S) (_ : DecidableRel G'.Adj),
      S.Nonempty ∧ (∀ u v : S, G'.Adj u v → G.Adj u.1 v.1) ∧
      ∀ v : S, G'.degree v = 2 := by
  classical
  have hpeel : ∀ (n : ℕ) (S : Finset V), S.card = n → S.Nonempty →
      S.card ≤ (G.induce (S : Set V)).edgeFinset.card →
      ∃ T ⊆ S, T.Nonempty ∧ ∀ v : T, 2 ≤ (G.induce (T : Set V)).degree v := fun n => by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro S hcard hSne hSe
      by_cases hall : ∀ v : S, 2 ≤ (G.induce (S : Set V)).degree v
      · exact ⟨S, Finset.Subset.rfl, hSne, hall⟩
      · push Not at hall; obtain ⟨⟨v, hv⟩, hdeg⟩ := hall
        have hS2 : 2 ≤ S.card := by
          by_contra hlt; have hch := (G.induce (S : Set V)).card_edgeFinset_le_card_choose_two
          have hcS : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
          rw [hcS, Nat.choose_eq_zero_of_lt (by omega)] at hch
          have := Finset.card_pos.mpr hSne; omega
        have hsplit := card_edgeFinset_induce_erase_add_degree G S hv
        have hcard' : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hv
        obtain ⟨T, hTsub, hTne, hTdeg⟩ := ih (S.erase v).card (by omega) (S.erase v) rfl
          (Finset.card_pos.mp (by omega)) (by omega)
        exact ⟨T, hTsub.trans (Finset.erase_subset v S), hTne, hTdeg⟩
  obtain ⟨T, _, hTne, hTdeg⟩ := hpeel (Finset.univ : Finset V).card Finset.univ rfl
    Finset.univ_nonempty (by rw [Finset.card_univ, (induceUnivIso G).card_edgeFinset_eq]; exact he)
  let H : SimpleGraph T := G.induce (T : Set V)
  let IsPathLen : ℕ → Prop := fun k => 1 ≤ k ∧ ∃ f : Fin k → T, Function.Injective f ∧
    ∀ (i : ℕ) (hi : i + 1 < k), H.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)
  have h1 : IsPathLen 1 := let ⟨v, hv⟩ := hTne
    ⟨le_rfl, fun _ => ⟨v, hv⟩, fun a b _ => Subsingleton.elim a b, fun _ hi => by omega⟩
  have hbd : ∀ k, IsPathLen k → k ≤ Fintype.card T := fun k ⟨_, f, hinj, _⟩ => by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hinj
  obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image
    ((Finset.range (Fintype.card T + 1)).filter IsPathLen) id
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbd 1 h1)), h1⟩⟩
  obtain ⟨hk1, f, hfinj, hfadj⟩ := (Finset.mem_filter.mp hk_mem).2
  let last : T := f ⟨k - 1, by omega⟩
  have hnbr_in_range : ∀ w : T, H.Adj last w → ∃ j : Fin k, f j = w := fun w hw => by
    by_contra hnot; push Not at hnot
    let f' : Fin (k + 1) → T := fun j => if h : j.1 < k then f ⟨j.1, h⟩ else w
    have hf'inj : Function.Injective f' := fun a b hab => by
      dsimp only [f'] at hab; split_ifs at hab with ha hb hb
      · exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) (hfinj hab))
      · exact absurd hab (hnot ⟨a.1, ha⟩)
      · exact absurd hab.symm (hnot ⟨b.1, hb⟩)
      · exact Fin.ext (by omega)
    have hf'adj : ∀ (i : ℕ) (hi : i + 1 < k + 1), H.Adj (f' ⟨i, by omega⟩) (f' ⟨i + 1, hi⟩) :=
      fun i hi => by
        dsimp only [f']; by_cases hlt : i + 1 < k
        · simp only [show i < k by omega, ↓reduceDIte, hlt]; exact hfadj i hlt
        · simp only [show i < k by omega, ↓reduceDIte, hlt]
          simpa [last, show i = k - 1 by omega] using hw
    have hp : IsPathLen (k + 1) := ⟨by omega, f', hf'inj, hf'adj⟩
    have hle := hk_max (k + 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbd _ hp)), hp⟩)
    dsimp only [id] at hle; omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hwne⟩ := Finset.one_lt_card.mp (show 1 < (H.neighborFinset last).card by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; have : 2 ≤ H.degree last := hTdeg last; omega)
  rw [SimpleGraph.mem_neighborFinset] at hw₁ hw₂
  obtain ⟨j₁, hj₁⟩ := hnbr_in_range w₁ hw₁; obtain ⟨j₂, hj₂⟩ := hnbr_in_range w₂ hw₂
  have hlt_last : ∀ (j : Fin k) (w : T), f j = w → H.Adj last w → j.1 < k - 1 := fun j w hj hw => by
    have hne : j.1 ≠ k - 1 := fun h => H.loopless.irrefl last
      (by rw [← hj, show j = ⟨k - 1, by omega⟩ from Fin.ext h] at hw; exact hw)
    omega
  have hj1_lt := hlt_last j₁ w₁ hj₁ hw₁; have hj2_lt := hlt_last j₂ w₂ hj₂ hw₂
  have hj_ne : j₁.1 ≠ j₂.1 := fun h => hwne (by rw [← hj₁, ← hj₂, Fin.ext h])
  obtain ⟨i₀, hi₀, hi₀_adj⟩ : ∃ i : Fin k, i.1 + 2 ≤ k - 1 ∧ H.Adj last (f i) :=
    (lt_or_gt_of_ne hj_ne).elim (fun _ => ⟨j₁, by omega, hj₁ ▸ hw₁⟩)
      (fun _ => ⟨j₂, by omega, hj₂ ▸ hw₂⟩)
  let m : ℕ := k - i₀.1
  have hm3 : 3 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  let g : Fin m → V := fun j => (f ⟨i₀.1 + j.1, by omega⟩).1
  have hginj : Function.Injective g := fun a b hab => by
    have hval := congrArg Fin.val (hfinj (Subtype.ext hab)); exact Fin.ext (by dsimp at hval; omega)
  let S : Finset V := Finset.univ.image g
  have hS_eq : ∀ j : Fin m, g j ∈ S := fun j => Finset.mem_image_of_mem g (Finset.mem_univ j)
  let e : Fin m ≃ S := Equiv.ofBijective (fun j => ⟨g j, hS_eq j⟩)
    ⟨fun _ _ h => hginj (by simpa using congrArg Subtype.val h), fun ⟨_, hv⟩ => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact ⟨j, rfl⟩⟩
  have h1v : ((1 : Fin m) : ℕ) = 1 := show (1 : ℕ) % m = 1 from Nat.mod_eq_of_lt (by omega)
  have h2v : ((2 : Fin m) : ℕ) = 2 := show (2 : ℕ) % m = 2 from Nat.mod_eq_of_lt (by omega)
  have h1ne0 : (1 : Fin m) ≠ 0 := fun h => by
    have := congrArg Fin.val h; rw [h1v, Fin.val_zero] at this; omega
  have h2ne0 : (2 : Fin m) ≠ 0 := fun h => by
    have := congrArg Fin.val h; rw [h2v, Fin.val_zero] at this; omega
  let C : SimpleGraph (Fin m) :=
    { Adj := fun a b => a + 1 = b ∨ b + 1 = a, symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => h.elim (fun h1 => h1ne0 (by simpa using congrArg (· - a) h1))
        (fun h1 => h1ne0 (by simpa using congrArg (· - a) h1))⟩ }
  let G' : SimpleGraph S := SimpleGraph.comap e.symm C
  refine ⟨S, G', inferInstance, ⟨g 0, hS_eq 0⟩, fun u v huv => ?_, fun u => ?_⟩
  · change C.Adj (e.symm u) (e.symm v) at huv
    have hstep : ∀ a b : Fin m, a + 1 = b → G.Adj (g a) (g b) := fun a b hab => by
      have hval : (a.1 + 1) % m = b.1 := by rw [← hab, Fin.val_add, h1v]
      have ha2 : a.1 < m := a.2
      by_cases ha : a.1 + 1 < m
      · have hb : b.1 = a.1 + 1 := by rw [← hval, Nat.mod_eq_of_lt ha]
        have h1 := hfadj (i₀.1 + a.1) (by omega)
        rwa [show (⟨i₀.1 + a.1 + 1, by omega⟩ : Fin k) = ⟨i₀.1 + b.1, by omega⟩ from
          Fin.ext (by dsimp; omega)] at h1
      · have hb0 : b.1 = 0 := by rw [← hval, show a.1 + 1 = m by omega, Nat.mod_self]
        change G.Adj (f ⟨i₀.1 + a.1, by omega⟩).1 (f ⟨i₀.1 + b.1, by omega⟩).1
        rw [show (⟨i₀.1 + a.1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ from
              Fin.ext (by dsimp; omega),
          show (⟨i₀.1 + b.1, by omega⟩ : Fin k) = i₀ from Fin.ext (by dsimp; omega)]
        exact hi₀_adj
    rw [show u.1 = g (e.symm u) from (congrArg Subtype.val (e.apply_symm_apply u)).symm,
      show v.1 = g (e.symm v) from (congrArg Subtype.val (e.apply_symm_apply v)).symm]
    exact huv.elim (hstep _ _) (fun h => (hstep _ _ h).symm)
  · let iso : G' ≃g C := { toEquiv := e.symm, map_rel_iff' := Iff.rfl }
    rw [← iso.degree_eq u, ← SimpleGraph.card_neighborFinset_eq_degree]
    let a : Fin m := e.symm u
    have hset : C.neighborFinset a = {a + 1, a - 1} := by
      ext b; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, C]
      exact ⟨fun h => h.elim (fun h1 => Or.inl h1.symm) (fun h1 => Or.inr (eq_sub_of_add_eq h1)),
        fun h => h.elim (fun h1 => Or.inl h1.symm) (fun h1 => Or.inr (by rw [h1, sub_add_cancel]))⟩
    have hne : a + 1 ≠ a - 1 := fun h => h2ne0 (add_left_cancel (show a + 2 = a + 0 by
      rw [add_zero, show (2 : Fin m) = 1 + 1 from Fin.ext (by
        rw [h2v, Fin.val_add, h1v, Nat.mod_eq_of_lt (by omega)]), ← add_assoc, h, sub_add_cancel]))
    change (C.neighborFinset a).card = 2; rw [hset, Finset.card_pair hne]

private lemma inducedEdgeCount_eq_card_induce [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    inducedEdgeCount G S = (G.induce (S : Set V)).edgeFinset.card := by
  rw [inducedEdgeCount_def]
  refine (Finset.card_bij (fun e _ => Sym2.map Subtype.val e) (fun e he => ?_)
    (fun _ _ _ _ h => Sym2.map.injective Subtype.val_injective h) (fun e he => ?_)).symm
  · rcases e with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    rw [SimpleGraph.mem_edgeFinset] at he; rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    exact ⟨he, fun v hv => (Sym2.mem_iff.mp hv).elim (· ▸ ha) (· ▸ hb)⟩
  · rcases e with ⟨a, b⟩; obtain ⟨heG, hsub⟩ := Finset.mem_filter.mp he
    rw [SimpleGraph.mem_edgeFinset] at heG
    exact ⟨s(⟨a, hsub a (Sym2.mem_mk_left a b)⟩, ⟨b, hsub b (Sym2.mem_mk_right a b)⟩),
      SimpleGraph.mem_edgeFinset.mpr heG, rfl⟩

private lemma exists_hakimi_orientation [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (D : ℕ)
    (hden : ∀ T : Finset V, inducedEdgeCount H T ≤ D * T.card) :
    ∃ (tail head : Sym2 V → V),
      (∀ e ∈ H.edgeFinset, e = s(tail e, head e) ∧ tail e ≠ head e) ∧
      (∀ v : V, (H.edgeFinset.filter (fun e => tail e = v)).card ≤ D) := by
  classical
  let ι := {e : Sym2 V // e ∈ H.edgeFinset}
  let t : ι → Finset (V × ℕ) := fun e => e.1.toFinset ×ˢ Finset.range D
  have hhall : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card := fun s => by
    let T : Finset V := s.biUnion (fun e => e.1.toFinset)
    have hsub : T ×ˢ Finset.range D ⊆ s.biUnion t := fun ⟨v, j⟩ hvj => by
      obtain ⟨hvT, hj⟩ := Finset.mem_product.mp hvj
      obtain ⟨e, hes, hve⟩ := Finset.mem_biUnion.mp hvT
      exact Finset.mem_biUnion.mpr ⟨e, hes, Finset.mem_product.mpr ⟨hve, hj⟩⟩
    have hs_le : s.card ≤ inducedEdgeCount H T := by
      rw [inducedEdgeCount_def]
      exact Finset.card_le_card_of_injOn Subtype.val
        (fun e hes => Finset.mem_filter.mpr ⟨e.2, fun v hv =>
          Finset.mem_biUnion.mpr ⟨e, hes, Sym2.mem_toFinset.mpr hv⟩⟩)
        (fun _ _ _ _ h => Subtype.ext h)
    have h1 := hden T; have h2 := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_range, mul_comm] at h2; omega
  obtain ⟨f, hfinj, hft⟩ := Finset.all_card_le_biUnion_card_iff_exists_injective t |>.mp hhall
  let v₀ : V := Classical.arbitrary V
  let tail : Sym2 V → V := fun e => if h : e ∈ H.edgeFinset then (f ⟨e, h⟩).1 else v₀
  have htail_mem : ∀ e (h : e ∈ H.edgeFinset), tail e ∈ e := fun e h => by
    simp only [tail, h, ↓reduceDIte]
    exact Sym2.mem_toFinset.mp (Finset.mem_product.mp (hft ⟨e, h⟩)).1
  let head : Sym2 V → V := fun e =>
    if h : e ∈ H.edgeFinset then Sym2.Mem.other (htail_mem e h) else v₀
  refine ⟨tail, head, fun e he => ?_, fun v => ?_⟩
  · have hspec : s(tail e, head e) = e := by
      simp only [head, he, ↓reduceDIte]; exact Sym2.other_spec (htail_mem e he)
    refine ⟨hspec.symm, fun heq => H.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)
      (by rw [← hspec, heq]; exact Sym2.mk_isDiag_iff.mpr rfl)⟩
  · have hcard : (H.edgeFinset.filter (fun e => tail e = v)).card ≤ (Finset.range D).card :=
      Finset.card_le_card_of_injOn (fun e => if h : e ∈ H.edgeFinset then (f ⟨e, h⟩).2 else 0)
        (fun e he => by
          have heH := (Finset.mem_filter.mp he).1; simp only [heH, ↓reduceDIte]
          exact (Finset.mem_product.mp (hft ⟨e, heH⟩)).2)
        (fun e₁ he₁ e₂ he₂ hval => by
          obtain ⟨he1, ht1⟩ := Finset.mem_filter.mp he₁
          obtain ⟨he2, ht2⟩ := Finset.mem_filter.mp he₂
          simp only [he1, he2, ↓reduceDIte] at hval
          simp only [tail, he1, he2, ↓reduceDIte] at ht1 ht2
          exact congrArg Subtype.val (hfinj (Prod.ext (ht1.trans ht2.symm) hval)))
    rwa [Finset.card_range] at hcard

private lemma card_edgeFinset_induce_bipartite [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {U B : Finset V} (hdisj : Disjoint U B)
    (hbip : ∀ u v, F.Adj u v → (u ∈ U ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ U)) :
    (F.induce ((U ∪ B : Finset V) : Set V)).edgeFinset.card = edgeCut F U B := by
  rw [edgeCut_def]
  let mkE : ∀ p ∈ (U ×ˢ B).filter fun p => F.Adj p.1 p.2, Sym2 ((U ∪ B : Finset V) : Set V) :=
    fun p hp =>
      s(⟨p.1, Finset.mem_union_left B (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩,
        ⟨p.2, Finset.mem_union_right U (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩)
  refine (Finset.card_bij mkE
    (fun _ hp => by
      dsimp only [mkE]; exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2)
    (fun ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq => by
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, _⟩
      · exact Prod.ext (Subtype.mk.inj ha) (Subtype.mk.inj hb)
      · exact absurd (Subtype.mk.inj ha ▸ (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2)
          (Finset.disjoint_left.mp hdisj (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1))
    (fun e he => by
      rcases e with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have hadj : F.Adj a b := SimpleGraph.mem_edgeFinset.mp he
      rcases hbip a b hadj with ⟨haU, hbB⟩ | ⟨haB, hbU⟩
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haU, hbB⟩, hadj⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbU, haB⟩, hadj.symm⟩,
          Sym2.eq_swap⟩)).symm

private lemma bipartite_cap_one_side (F : SimpleGraph V) [DecidableRel F.Adj]
    {U B : Finset V} (hdisj : Disjoint U B) (M : ℕ) :
    ∃ (F' : SimpleGraph V) (_ : DecidableRel F'.Adj),
      (∀ u v, F'.Adj u v → F.Adj u v) ∧
      (∀ u v, F'.Adj u v → (u ∈ U ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ U)) ∧
      (∀ u ∈ U, (B.filter (F'.Adj u)).card ≤ (B.filter (F.Adj u)).card) ∧
      (∀ v ∈ B, (U.filter (F'.Adj v)).card = min (U.filter (F.Adj v)).card M) ∧
      edgeCut F' U B + ∑ v ∈ B, ((U.filter (F.Adj v)).card - M) = edgeCut F U B := by
  classical
  choose N' hN'sub hN'card using fun v : V =>
    Finset.exists_subset_card_eq (Nat.min_le_left (U.filter (F.Adj v)).card M)
  let F' : SimpleGraph V :=
    { Adj := fun u v => (u ∈ U ∧ v ∈ B ∧ u ∈ N' v) ∨ (v ∈ U ∧ u ∈ B ∧ v ∈ N' u)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u h => h.elim (fun p => Finset.disjoint_left.mp hdisj p.1 p.2.1)
        (fun p => Finset.disjoint_left.mp hdisj p.1 p.2.1)⟩ }
  have hsubF : ∀ u v, F'.Adj u v → F.Adj u v := fun u v h => h.elim
    (fun p => (Finset.mem_filter.mp (hN'sub v p.2.2)).2.symm)
    (fun p => (Finset.mem_filter.mp (hN'sub u p.2.2)).2)
  have hdegB : ∀ v ∈ B, (U.filter (F'.Adj v)).card = min (U.filter (F.Adj v)).card M := by
    intro v hv
    rw [show U.filter (F'.Adj v) = N' v by
      ext u; simp only [Finset.mem_filter, F']
      exact ⟨fun ⟨_, h⟩ => h.elim (fun p => absurd p.1 (Finset.disjoint_right.mp hdisj hv))
        (fun p => p.2.2), fun huN => ⟨(Finset.mem_filter.mp (hN'sub v huN)).1,
          Or.inr ⟨(Finset.mem_filter.mp (hN'sub v huN)).1, hv, huN⟩⟩⟩, hN'card v]
  refine ⟨F', inferInstance, hsubF,
    fun _ _ h => h.elim (fun p => Or.inl ⟨p.1, p.2.1⟩) (fun p => Or.inr ⟨p.2.1, p.1⟩),
    fun u _ => Finset.card_le_card fun v hv =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, hsubF u v (Finset.mem_filter.mp hv).2⟩,
    hdegB, ?_⟩
  rw [edgeCut_comm F' U B, edgeCut_comm F U B, edgeCut_eq_sum_card_filter,
    edgeCut_eq_sum_card_filter, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v hv => by rw [hdegB v hv]; omega

private lemma f_half_excess_bound (F : SimpleGraph V) [DecidableRel F.Adj]
    {U B : Finset V} (hUne : U.Nonempty) (hBne : B.Nonempty) (hepos : 0 < edgeCut F U B)
    (hmax : ∀ X ⊆ U, X.Nonempty →
      (edgeCut F X B : ℝ) / Real.sqrt ((X.card : ℝ) * (B.card : ℝ)) ≤
      (edgeCut F U B : ℝ) / Real.sqrt ((U.card : ℝ) * (B.card : ℝ)))
    {M : ℕ} (hM : 0 < M) :
    ∑ u ∈ U, (((B.filter (F.Adj u)).card - M : ℕ) : ℝ) ≤
      ((edgeCut F U B : ℝ) / (U.card : ℝ)) / (4 * (M : ℝ)) * (edgeCut F U B : ℝ) := by
  classical
  let Ubig : Finset V := U.filter (fun u => M < (B.filter (F.Adj u)).card)
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hUne)
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hBne)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have heposR : (0 : ℝ) < (edgeCut F U B : ℝ) := Nat.cast_pos.mpr hepos
  have hsum_eq : ∑ u ∈ U, (((B.filter (F.Adj u)).card - M : ℕ) : ℝ) =
      (edgeCut F Ubig B : ℝ) - (M : ℝ) * (Ubig.card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not U (fun u => M < (B.filter (F.Adj u)).card),
      show ∑ u ∈ U.filter (fun u => ¬ M < (B.filter (F.Adj u)).card),
        (((B.filter (F.Adj u)).card - M : ℕ) : ℝ) = 0 from Finset.sum_eq_zero fun u hu => by
          simp [Nat.sub_eq_zero_of_le (not_lt.mp (Finset.mem_filter.mp hu).2)], add_zero,
      Finset.sum_congr rfl (fun u hu => Nat.cast_sub (le_of_lt (Finset.mem_filter.mp hu).2)),
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm,
      edgeCut_eq_sum_card_filter, Nat.cast_sum]
  rw [hsum_eq]
  by_cases hne : Ubig.Nonempty
  · have hstep := hmax Ubig (Finset.filter_subset _ _) hne
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)] at hstep
    have hsqrtB : 0 < Real.sqrt (B.card : ℝ) := Real.sqrt_pos.mpr hBpos
    have hsqrtUb : 0 < Real.sqrt (Ubig.card : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hne))
    have hcut_le : (edgeCut F Ubig B : ℝ) ≤
        Real.sqrt ((Ubig.card : ℝ) / (U.card : ℝ)) * (edgeCut F U B : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hstep hsqrtB.le
      rw [div_mul_eq_div_div, div_mul_cancel₀ _ hsqrtB.ne', div_mul_eq_div_div,
        div_mul_cancel₀ _ hsqrtB.ne', div_le_iff₀ hsqrtUb] at hm
      rw [Real.sqrt_div (Nat.cast_nonneg _)]
      linarith [show (edgeCut F U B : ℝ) / Real.sqrt (U.card : ℝ) * Real.sqrt (Ubig.card : ℝ) =
        Real.sqrt (Ubig.card : ℝ) / Real.sqrt (U.card : ℝ) * (edgeCut F U B : ℝ) by ring]
    let x : ℝ := Real.sqrt ((Ubig.card : ℝ) / (U.card : ℝ))
    let dU : ℝ := (edgeCut F U B : ℝ) / (U.card : ℝ)
    have hdU_pos : 0 < dU := by positivity
    let c : ℝ := (M : ℝ) / dU; have hc_pos : 0 < c := by positivity
    have hMx : (M : ℝ) * (Ubig.card : ℝ) = c * x ^ 2 * (edgeCut F U B : ℝ) := by
      rw [Real.sq_sqrt (by positivity)]; dsimp only [c, dU]; field_simp [hUpos.ne', heposR.ne']
    have hquad : x - c * x ^ 2 ≤ dU / (4 * (M : ℝ)) := by
      have h14c : 1 / (4 * c) = dU / (4 * (M : ℝ)) := by
        dsimp only [c]; field_simp [hdU_pos.ne', hMpos.ne']
      have hsq : 0 ≤ (2 * c * x - 1) ^ 2 / (4 * c) := by positivity
      linarith [show (2 * c * x - 1) ^ 2 / (4 * c) = 1 / (4 * c) - (x - c * x ^ 2) by
        field_simp [hc_pos.ne']; ring]
    exact (by linarith : (edgeCut F Ubig B : ℝ) - (M : ℝ) * (Ubig.card : ℝ) ≤
      (x - c * x ^ 2) * (edgeCut F U B : ℝ)).trans (mul_le_mul_of_nonneg_right hquad heposR.le)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, edgeCut_def, Finset.empty_product, Finset.filter_empty,
      Finset.card_empty]; simp only [Nat.cast_zero, mul_zero, sub_self]; positivity

private noncomputable def bernoulliW (U U' : Finset V) (p : ℝ) : ℝ :=
  p ^ U'.card * (1 - p) ^ (U.card - U'.card)

private lemma bernoulliW_nonneg (U U' : Finset V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ bernoulliW U U' p := mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

private lemma bernoulli_sum_one (U : Finset V) (p : ℝ) :
    ∑ U' ∈ U.powerset, bernoulliW U U' p = 1 := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [bernoulliW]
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union (Finset.disjoint_left.mpr fun U' hU' himg => by
      obtain ⟨V', _, rfl⟩ := Finset.mem_image.mp himg
      exact ha (Finset.mem_powerset.mp hU' (Finset.mem_insert_self a V')))]
    have h1 : ∑ U' ∈ s.powerset, bernoulliW (insert a s) U' p =
        (1 - p) * ∑ U' ∈ s.powerset, bernoulliW s U' p := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun U' hU' => ?_
      unfold bernoulliW; rw [Finset.card_insert_of_notMem ha,
        Nat.succ_sub (Finset.card_le_card (Finset.mem_powerset.mp hU')), pow_succ]; ring
    have h2 : ∑ U' ∈ s.powerset.image (insert a), bernoulliW (insert a s) U' p =
        p * ∑ U' ∈ s.powerset, bernoulliW s U' p := by
      rw [Finset.sum_image fun U₁ h1 U₂ h2 heq => by
            simpa [Finset.erase_insert (fun h => ha (Finset.mem_powerset.mp h1 h)),
              Finset.erase_insert (fun h => ha (Finset.mem_powerset.mp h2 h))] using
              congrArg (fun t => t.erase a) heq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun U' hU' => ?_
      unfold bernoulliW; rw [Finset.card_insert_of_notMem ha,
        Finset.card_insert_of_notMem (fun h => ha (Finset.mem_powerset.mp hU' h)),
        Nat.succ_sub_succ_eq_sub, pow_succ]; ring
    rw [h1, h2, ih]; ring

private lemma bernoulli_sum_mem_mul [DecidableEq V] (U : Finset V) (p : ℝ) {u : V} (hu : u ∈ U)
    (g : Finset V → ℝ) :
    ∑ U' ∈ U.powerset, (if u ∈ U' then bernoulliW U U' p * g U' else 0) =
      p * ∑ V' ∈ (U.erase u).powerset, bernoulliW (U.erase u) V' p * g (insert u V') := by
  rw [← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_bij (fun U' _ => U'.erase u)
    (fun _ hU' => Finset.mem_powerset.mpr (Finset.erase_subset_erase u
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hU').1)))
    (fun _ h1 _ h2 heq => by
      rw [← Finset.insert_erase (Finset.mem_filter.mp h1).2,
        ← Finset.insert_erase (Finset.mem_filter.mp h2).2, heq])
    (fun V' hV' => ⟨insert u V', Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.insert_subset hu ((Finset.mem_powerset.mp hV').trans (Finset.erase_subset u U))),
      Finset.mem_insert_self u V'⟩,
      Finset.erase_insert fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hV' h)).1 rfl⟩)
    (fun U' hU' => by
      have huU' := (Finset.mem_filter.mp hU').2; rw [Finset.insert_erase huU']; unfold bernoulliW
      rw [← Finset.card_erase_add_one huU', ← Finset.card_erase_add_one hu,
        Nat.add_sub_add_right, pow_succ]; ring)

private lemma bernoulli_sum_mem [DecidableEq V] (U : Finset V) (p : ℝ) {u : V} (hu : u ∈ U) :
    ∑ U' ∈ U.powerset, (if u ∈ U' then bernoulliW U U' p else 0) = p := by
  simpa [bernoulli_sum_one] using bernoulli_sum_mem_mul U p hu (fun _ => 1)

private lemma bernoulli_sum_mem_pair [DecidableEq V] (U : Finset V) (p : ℝ)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hne : u₁ ≠ u₂) :
    ∑ U' ∈ U.powerset, (if u₁ ∈ U' ∧ u₂ ∈ U' then bernoulliW U U' p else 0) = p * p := by
  rw [Finset.sum_congr rfl fun U' _ => show (if u₁ ∈ U' ∧ u₂ ∈ U' then bernoulliW U U' p else 0) =
      (if u₁ ∈ U' then bernoulliW U U' p * (if u₂ ∈ U' then (1 : ℝ) else 0) else 0) by
        by_cases a : u₁ ∈ U' <;> by_cases b : u₂ ∈ U' <;> simp [a, b],
    bernoulli_sum_mem_mul U p hu₁,
    Finset.sum_congr rfl fun V' _ => show bernoulliW (U.erase u₁) V' p *
      (if u₂ ∈ insert u₁ V' then (1 : ℝ) else 0) =
      (if u₂ ∈ V' then bernoulliW (U.erase u₁) V' p else 0) by simp [Finset.mem_insert, hne.symm],
    bernoulli_sum_mem (U.erase u₁) p (Finset.mem_erase.mpr ⟨hne.symm, hu₂⟩)]

private lemma bernoulli_card_sum (U : Finset V) (p : ℝ) :
    ∑ U' ∈ U.powerset, bernoulliW U U' p * (U'.card : ℝ) = (U.card : ℝ) * p := by
  classical
  rw [Finset.sum_congr rfl fun U' hU' => show bernoulliW U U' p * (U'.card : ℝ) =
        ∑ u ∈ U, if u ∈ U' then bernoulliW U U' p else 0 by
      rw [show (U'.card : ℝ) = ∑ u ∈ U, if u ∈ U' then (1 : ℝ) else 0 by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hU'), Finset.sum_const, nsmul_eq_mul,
          mul_one], Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring,
    Finset.sum_comm, Finset.sum_congr rfl fun u hu => bernoulli_sum_mem U p hu,
    Finset.sum_const, nsmul_eq_mul]

private lemma bernoulli_inter_sq [DecidableEq V] (U N : Finset V) (hNU : N ⊆ U) (p : ℝ) :
    ∑ U' ∈ U.powerset, bernoulliW U U' p * (((N ∩ U').card : ℝ) - (N.card : ℝ) * p) ^ 2 =
      (N.card : ℝ) * p * (1 - p) := by
  rw [Finset.sum_congr rfl fun U' _ => show bernoulliW U U' p *
        (((N ∩ U').card : ℝ) - (N.card : ℝ) * p) ^ 2 =
        ∑ u₁ ∈ N, ∑ u₂ ∈ N, bernoulliW U U' p *
          ((if u₁ ∈ U' then (1 : ℝ) else 0) - p) * ((if u₂ ∈ U' then (1 : ℝ) else 0) - p) by
      rw [show ((N ∩ U').card : ℝ) - (N.card : ℝ) * p =
            ∑ u ∈ N, ((if u ∈ U' then (1 : ℝ) else 0) - p) by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
            Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul, mul_one],
        sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
    Finset.sum_comm]
  rw [Finset.sum_congr rfl fun u₁ hu₁ => show ∑ U' ∈ U.powerset, ∑ u₂ ∈ N, bernoulliW U U' p *
      ((if u₁ ∈ U' then (1 : ℝ) else 0) - p) * ((if u₂ ∈ U' then (1 : ℝ) else 0) - p) =
      p * (1 - p) by
    rw [Finset.sum_comm, Finset.sum_eq_single u₁]
    · rw [Finset.sum_congr rfl fun U' _ => show bernoulliW U U' p *
          ((if u₁ ∈ U' then (1 : ℝ) else 0) - p) * ((if u₁ ∈ U' then (1 : ℝ) else 0) - p) =
          (1 - 2 * p) * (if u₁ ∈ U' then bernoulliW U U' p else 0) + p ^ 2 * bernoulliW U U' p by
            by_cases h : u₁ ∈ U' <;> simp [h] <;> ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        bernoulli_sum_mem U p (hNU hu₁), bernoulli_sum_one U p]; ring
    · intro u₂ hu₂ hne
      rw [Finset.sum_congr rfl fun U' _ => show bernoulliW U U' p *
          ((if u₁ ∈ U' then (1 : ℝ) else 0) - p) * ((if u₂ ∈ U' then (1 : ℝ) else 0) - p) =
          (if u₁ ∈ U' ∧ u₂ ∈ U' then bernoulliW U U' p else 0) -
          p * (if u₁ ∈ U' then bernoulliW U U' p else 0) -
          p * (if u₂ ∈ U' then bernoulliW U U' p else 0) + p ^ 2 * bernoulliW U U' p by
            by_cases h1 : u₁ ∈ U' <;> by_cases h2 : u₂ ∈ U' <;> simp [h1, h2] <;> ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        bernoulli_sum_mem_pair U p (hNU hu₁) (hNU hu₂) hne.symm,
        bernoulli_sum_mem U p (hNU hu₁), bernoulli_sum_mem U p (hNU hu₂),
        bernoulli_sum_one U p]; ring
    · exact fun h => absurd hu₁ h, Finset.sum_const, nsmul_eq_mul]; ring

private lemma bernoulli_excess_le [DecidableEq V] (U N : Finset V) (hNU : N ⊆ U)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (M : ℕ) (hδ : 0 < (M : ℝ) - (N.card : ℝ) * p) :
    ∑ U' ∈ U.powerset, bernoulliW U U' p * (((N ∩ U').card - M : ℕ) : ℝ) ≤
      (N.card : ℝ) * p * (1 - p) / (4 * ((M : ℝ) - (N.card : ℝ) * p)) := by
  set δ : ℝ := (M : ℝ) - (N.card : ℝ) * p
  calc ∑ U' ∈ U.powerset, bernoulliW U U' p * (((N ∩ U').card - M : ℕ) : ℝ)
      ≤ ∑ U' ∈ U.powerset, (1 / (4 * δ)) *
          (bernoulliW U U' p * (((N ∩ U').card : ℝ) - (N.card : ℝ) * p) ^ 2) :=
        Finset.sum_le_sum fun U' _ => by
          have hineq : (((N ∩ U').card - M : ℕ) : ℝ) ≤
              (((N ∩ U').card : ℝ) - (N.card : ℝ) * p) ^ 2 / (4 * δ) := by
            by_cases hle : (N ∩ U').card ≤ M
            · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]; positivity
            · rw [Nat.cast_sub (le_of_not_ge hle)]
              set x : ℝ := ((N ∩ U').card : ℝ) - (N.card : ℝ) * p
              have hsq : 0 ≤ (x - 2 * δ) ^ 2 / (4 * δ) := by positivity
              linarith [show (x - 2 * δ) ^ 2 / (4 * δ) = x ^ 2 / (4 * δ) - (x - δ) by
                field_simp [hδ.ne']; ring,
                show ((N ∩ U').card : ℝ) - (M : ℝ) = x - δ by simp [x, δ]]
          linarith [mul_le_mul_of_nonneg_left hineq (bernoulliW_nonneg U U' hp0 hp1),
            show bernoulliW U U' p * ((((N ∩ U').card : ℝ) - (N.card : ℝ) * p) ^ 2 / (4 * δ)) =
              (1 / (4 * δ)) * (bernoulliW U U' p * (((N ∩ U').card : ℝ) - (N.card : ℝ) * p) ^ 2) by
              ring]
    _ = (N.card : ℝ) * p * (1 - p) / (4 * δ) := by
        rw [← Finset.mul_sum, bernoulli_inter_sq U N hNU p]; ring

private lemma lift_subgraph_from_induce {T : Finset V} {G : SimpleGraph V}
    {S' : Finset T} {H' : SimpleGraph S'} [DecidableRel H'.Adj] {K c : ℝ}
    (hSne : S'.Nonempty) (hsub : ∀ u v : S', H'.Adj u v → (G.induce (T : Set V)).Adj u.1 v.1)
    (har : IsKAlmostRegular H' K) (havg : c ≤ avgDegree H') :
    ∃ (S : Finset V) (G' : SimpleGraph S) (_ : DecidableRel G'.Adj),
      S.Nonempty ∧ (∀ u v : S, G'.Adj u v → G.Adj u.1 v.1) ∧
      IsKAlmostRegular G' K ∧ c ≤ avgDegree G' := by
  classical
  let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS_ne : S.Nonempty := hSne.map
  let e : S' ≃ S := Equiv.ofBijective (fun w => ⟨w.1.1, Finset.mem_map.mpr ⟨w.1, w.2, rfl⟩⟩)
    ⟨fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
     fun ⟨_, hv⟩ => by obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv; exact ⟨⟨w, hw⟩, rfl⟩⟩
  let G' : SimpleGraph S := SimpleGraph.comap e.symm H'
  let iso : G' ≃g H' := { toEquiv := e.symm, map_rel_iff' := Iff.rfl }
  refine ⟨S, G', inferInstance, hS_ne, fun u v huv => ?_, ?_, avgDegree_congr_iso iso ▸ havg⟩
  · have h1 : G.Adj (e.symm u).1.1 (e.symm v).1.1 := hsub (e.symm u) (e.symm v) huv
    rwa [show (e.symm u).1.1 = u.1 from congrArg Subtype.val (e.apply_symm_apply u),
      show (e.symm v).1.1 = v.1 from congrArg Subtype.val (e.apply_symm_apply v)] at h1
  · rw [isKAlmostRegular_iff] at har ⊢
    have : Nonempty S := hS_ne.to_subtype; have : Nonempty S' := hSne.to_subtype
    have hmax : G'.maxDegree = H'.maxDegree := le_antisymm
      (by obtain ⟨u, hu⟩ := G'.exists_maximal_degree_vertex
          rw [hu, ← iso.degree_eq u]; exact H'.degree_le_maxDegree _)
      (by obtain ⟨u, hu⟩ := H'.exists_maximal_degree_vertex
          rw [hu, ← iso.symm.degree_eq u]; exact G'.degree_le_maxDegree _)
    have hmin : G'.minDegree = H'.minDegree := le_antisymm
      (by obtain ⟨u, hu⟩ := H'.exists_minimal_degree_vertex
          rw [hu, ← iso.symm.degree_eq u]; exact G'.minDegree_le_degree _)
      (by obtain ⟨u, hu⟩ := G'.exists_minimal_degree_vertex
          rw [hu, ← iso.degree_eq u]; exact H'.minDegree_le_degree _)
    rwa [hmax, hmin]

private lemma peel_induce_lift (F : SimpleGraph V) [DecidableRel F.Adj] (S0 : Finset V)
    (hpos : 0 < avgDegree (F.induce (S0 : Set V)))
    (hmax : ((F.induce (S0 : Set V)).maxDegree : ℝ) ≤ 3 * avgDegree (F.induce (S0 : Set V))) :
    ∃ (S : Finset V) (G' : SimpleGraph S) (_ : DecidableRel G'.Adj),
      S.Nonempty ∧ (∀ u v : S, G'.Adj u v → F.Adj u.1 v.1) ∧
      IsKAlmostRegular G' 6 ∧ avgDegree (F.induce (S0 : Set V)) ≤ avgDegree G' := by
  obtain ⟨T, hTne, hTavg, hTar⟩ := peel_to_almost_regular (F.induce (S0 : Set V)) hpos hmax
  exact lift_subgraph_from_induce hTne (fun _ _ h => h) hTar hTavg

private lemma maxDegree_induce_bipartite_le [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {U B : Finset V} (hdisj : Disjoint U B) (hne : (U ∪ B).Nonempty)
    (hbip : ∀ u v, F.Adj u v → (u ∈ U ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ U)) {M : ℕ}
    (hU : ∀ u ∈ U, (B.filter (F.Adj u)).card ≤ M)
    (hB : ∀ v ∈ B, (U.filter (F.Adj v)).card ≤ M) :
    ((F.induce ((U ∪ B : Finset V) : Set V)).maxDegree : ℝ) ≤ (M : ℝ) := by
  have : Nonempty ((U ∪ B : Finset V) : Set V) := hne.to_subtype
  obtain ⟨v, hv⟩ := (F.induce ((U ∪ B : Finset V) : Set V)).exists_maximal_degree_vertex
  rw [hv]; exact_mod_cast (show (F.induce ((U ∪ B : Finset V) : Set V)).degree v ≤ M by
    rw [card_neighborFinset_induce]
    rcases Finset.mem_union.mp v.2 with hvU | hvB
    · exact (Finset.card_le_card fun w hw => (hbip v.1 w (Finset.mem_filter.mp hw).2).elim
        (fun p => Finset.mem_filter.mpr ⟨p.2, (Finset.mem_filter.mp hw).2⟩)
        (fun p => absurd p.1 (Finset.disjoint_left.mp hdisj hvU))).trans (hU v.1 hvU)
    · exact (Finset.card_le_card fun w hw => (hbip v.1 w (Finset.mem_filter.mp hw).2).elim
        (fun p => absurd p.1 (Finset.disjoint_right.mp hdisj hvB))
        (fun p => Finset.mem_filter.mpr ⟨p.2, (Finset.mem_filter.mp hw).2⟩)).trans (hB v.1 hvB))

private lemma almostreg_of_f_half_maximizer (F : SimpleGraph V)
    [DecidableRel F.Adj] {U B : Finset V} (hdisj : Disjoint U B)
    (hUne : U.Nonempty) (hBne : B.Nonempty)
    (hUleB : (edgeCut F U B : ℝ) / (U.card : ℝ) ≤ (edgeCut F U B : ℝ) / (B.card : ℝ))
    (hdU13 : (138 : ℝ) / 10 < (edgeCut F U B : ℝ) / (U.card : ℝ))
    (hmaxU : ∀ X ⊆ U, X.Nonempty →
      (edgeCut F X B : ℝ) / Real.sqrt ((X.card : ℝ) * (B.card : ℝ)) ≤
      (edgeCut F U B : ℝ) / Real.sqrt ((U.card : ℝ) * (B.card : ℝ)))
    (hmaxB : ∀ Y ⊆ B, Y.Nonempty →
      (edgeCut F U Y : ℝ) / Real.sqrt ((U.card : ℝ) * (Y.card : ℝ)) ≤
      (edgeCut F U B : ℝ) / Real.sqrt ((U.card : ℝ) * (B.card : ℝ))) :
    ∃ (S : Finset V) (G' : SimpleGraph S) (_ : DecidableRel G'.Adj),
      S.Nonempty ∧ (∀ u v : S, G'.Adj u v → F.Adj u.1 v.1) ∧
      IsKAlmostRegular G' 6 ∧ ((edgeCut F U B : ℝ) / (U.card : ℝ)) / 2 ≤ avgDegree G' := by
  classical
  let e : ℕ := edgeCut F U B; let dU : ℝ := (e : ℝ) / (U.card : ℝ)
  let dB : ℝ := (e : ℝ) / (B.card : ℝ)
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hUne)
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hBne)
  have hdU_pos : 0 < dU := lt_trans (by norm_num) hdU13
  have hdB_pos : 0 < dB := lt_of_lt_of_le hdU_pos hUleB
  have hdU_mul : dU * (U.card : ℝ) = (e : ℝ) := div_mul_cancel₀ _ hUpos.ne'
  have hdB_mul : dB * (B.card : ℝ) = (e : ℝ) := div_mul_cancel₀ _ hBpos.ne'
  have heposR : (0 : ℝ) < (e : ℝ) := hdU_mul ▸ mul_pos hdU_pos hUpos
  have hepos : 0 < e := by exact_mod_cast heposR
  have hmaxB' : ∀ Y ⊆ B, Y.Nonempty →
      (edgeCut F Y U : ℝ) / Real.sqrt ((Y.card : ℝ) * (U.card : ℝ)) ≤
      (edgeCut F B U : ℝ) / Real.sqrt ((B.card : ℝ) * (U.card : ℝ)) := fun Y hY hYne => by
    rw [edgeCut_comm F Y U, edgeCut_comm F B U, mul_comm (Y.card : ℝ), mul_comm (B.card : ℝ)]
    exact hmaxB Y hY hYne
  have hcap_two : ∀ (MU MB : ℕ), 0 < MU → 0 < MB →
      ∃ (F1 : SimpleGraph V) (_ : DecidableRel F1.Adj),
        (∀ u v, F1.Adj u v → F.Adj u v) ∧
        (∀ u v, F1.Adj u v → (u ∈ U ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ U)) ∧
        (∀ u ∈ U, (B.filter (F1.Adj u)).card ≤ MU) ∧
        (∀ v ∈ B, (U.filter (F1.Adj v)).card ≤ MB) ∧
        (1 - dU / (4 * (MU : ℝ)) - dB / (4 * (MB : ℝ))) * (e : ℝ) ≤ (edgeCut F1 U B : ℝ) := by
    intro MU MB hMU hMB
    obtain ⟨F0, _, hF0sub, _, hF0B, hF0U, hF0e⟩ := bipartite_cap_one_side F hdisj.symm MU
    obtain ⟨F1, _, hF1sub, hF1bip, hF1U, hF1B, hF1e⟩ := bipartite_cap_one_side F0 hdisj MB
    refine ⟨F1, inferInstance, fun u v h => hF0sub u v (hF1sub u v h), hF1bip,
      fun u hu => (hF1U u hu).trans (by rw [hF0U u hu]; exact Nat.min_le_right _ _),
      fun v hv => by rw [hF1B v hv]; exact Nat.min_le_right _ _, ?_⟩
    have hexU := f_half_excess_bound F hUne hBne hepos hmaxU hMU
    have hexB : ∑ v ∈ B, (((U.filter (F.Adj v)).card - MB : ℕ) : ℝ) ≤
        dB / (4 * (MB : ℝ)) * (e : ℝ) := by
      simpa [edgeCut_comm, dB, e] using
        f_half_excess_bound F hBne hUne (by rwa [edgeCut_comm]) hmaxB' hMB
    have hF0eR : (edgeCut F0 U B : ℝ) + ∑ u ∈ U, (((B.filter (F.Adj u)).card - MU : ℕ) : ℝ) =
        (e : ℝ) := by rw [edgeCut_comm F0 B U, edgeCut_comm F B U] at hF0e; exact_mod_cast hF0e
    have hF1eR : (edgeCut F1 U B : ℝ) + ∑ v ∈ B, (((U.filter (F0.Adj v)).card - MB : ℕ) : ℝ) =
        (edgeCut F0 U B : ℝ) := by exact_mod_cast hF1e
    have hleB : ∑ v ∈ B, (((U.filter (F0.Adj v)).card - MB : ℕ) : ℝ) ≤
        ∑ v ∈ B, (((U.filter (F.Adj v)).card - MB : ℕ) : ℝ) :=
      Finset.sum_le_sum fun v hv => by exact_mod_cast Nat.sub_le_sub_right (hF0B v hv) MB
    nlinarith
  let MU : ℕ := ⌊(17 : ℝ) / 10 * dU⌋₊
  have hMU_le : (MU : ℝ) ≤ (17 : ℝ) / 10 * dU := Nat.floor_le (by positivity)
  have hMU_lb : (162 : ℝ) / 100 * dU < (MU : ℝ) := by
    nlinarith [Nat.sub_one_lt_floor ((17 : ℝ) / 10 * dU)]
  have hMU_pos : 0 < MU := by exact_mod_cast (by linarith : (0 : ℝ) < (MU : ℝ))
  by_cases hbal : dB ≤ (6 : ℝ) / 5 * dU
  · obtain ⟨F1, _, hF1sub, hF1bip, hF1U, hF1B, hF1e⟩ := hcap_two MU MU hMU_pos hMU_pos
    have hdU_q : dU / (4 * (MU : ℝ)) ≤ 155 / 1000 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (MU : ℝ))]; nlinarith
    have hdB_q : dB / (4 * (MU : ℝ)) ≤ 186 / 1000 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (MU : ℝ))]; nlinarith
    have he1 : (659 : ℝ) / 1000 * (e : ℝ) ≤ (edgeCut F1 U B : ℝ) := by nlinarith
    have hBle : (B.card : ℝ) ≤ (U.card : ℝ) := by nlinarith
    have hH1_avg : (659 : ℝ) / 1000 * dU ≤ avgDegree (F1.induce ((U ∪ B : Finset V) : Set V)) := by
      have hcUB : Fintype.card ((U ∪ B : Finset V) : Set V) = (U ∪ B).card := Fintype.card_coe _
      rw [avgDegree_def, hcUB, Finset.card_union_of_disjoint hdisj,
        card_edgeFinset_induce_bipartite F1 hdisj hF1bip,
        le_div_iff₀ (by positivity : (0 : ℝ) < ((U.card + B.card : ℕ) : ℝ)), Nat.cast_add]
      nlinarith
    have hH1_max := maxDegree_induce_bipartite_le F1 hdisj (hUne.mono Finset.subset_union_left)
      hF1bip hF1U hF1B
    obtain ⟨S, G', _, hSne, hG'sub, hG'ar, hG'avg⟩ :=
      peel_induce_lift F1 (U ∪ B) (by linarith) (by linarith)
    exact ⟨S, G', inferInstance, hSne, fun u v h => hF1sub u.1 v.1 (hG'sub u v h), hG'ar,
      by linarith⟩
  · push Not at hbal
    let MB : ℕ := ⌊(11 : ℝ) / 10 * dB⌋₊
    have hMB_le : (MB : ℝ) ≤ (11 : ℝ) / 10 * dB := Nat.floor_le (by positivity)
    have hMB_lb : (1039 : ℝ) / 1000 * dB < (MB : ℝ) := by
      linarith only [Nat.sub_one_lt_floor ((11 : ℝ) / 10 * dB), hbal, hdU13]
    have hMB_pos : 0 < MB := by
      exact_mod_cast (by linarith only [hMB_lb, hdB_pos] : (0 : ℝ) < (MB : ℝ))
    obtain ⟨F1, _, hF1sub, hF1bip, hF1U, hF1B, hF1e⟩ := hcap_two MU MB hMU_pos hMB_pos
    have hdU_q : dU / (4 * (MU : ℝ)) ≤ 155 / 1000 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (MU : ℝ))]; linarith only [hMU_lb, hdU_pos]
    have hdB_q : dB / (4 * (MB : ℝ)) ≤ 241 / 1000 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (MB : ℝ))]; linarith only [hMB_lb, hdB_pos]
    have he1 : (604 : ℝ) / 1000 * (e : ℝ) ≤ (edgeCut F1 U B : ℝ) := by
      nlinarith only [hF1e, hdU_q, hdB_q, heposR]
    let p : ℝ := (6 : ℝ) / 5 * (dU / dB)
    have hp0 : 0 < p := by positivity
    have hp1 : p < 1 := by
      have : dU / dB < 5 / 6 := (div_lt_iff₀ hdB_pos).mpr (by linarith only [hbal])
      dsimp only [p]; linarith
    have hp_dB : p * dB = (6 : ℝ) / 5 * dU := by
      dsimp only [p]; rw [mul_assoc, div_mul_cancel₀ _ hdB_pos.ne']
    let N1 : V → Finset V := fun v => U.filter (F1.Adj v)
    let score : Finset V → ℝ := fun U' =>
      2 * ((edgeCut F1 U' B : ℝ) - ∑ v ∈ B, (((N1 v ∩ U').card - MU : ℕ) : ℝ)) -
        ((MU : ℝ) / 3) * ((U'.card : ℝ) + (B.card : ℝ))
    have hE_edges : ∑ U' ∈ U.powerset, bernoulliW U U' p * (edgeCut F1 U' B : ℝ) =
        p * (edgeCut F1 U B : ℝ) := by
      rw [Finset.sum_congr rfl fun U' hU' => show bernoulliW U U' p * (edgeCut F1 U' B : ℝ) =
            ∑ u ∈ U, (if u ∈ U' then bernoulliW U U' p else 0) * ((B.filter (F1.Adj u)).card : ℝ) by
            rw [edgeCut_eq_sum_card_filter, Nat.cast_sum, Finset.mul_sum,
              show ∑ u ∈ U', bernoulliW U U' p * ((B.filter (F1.Adj u)).card : ℝ) =
                ∑ u ∈ U, if u ∈ U' then
                  bernoulliW U U' p * ((B.filter (F1.Adj u)).card : ℝ) else 0 by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hU')]]
            exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring,
        Finset.sum_comm, edgeCut_eq_sum_card_filter, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u hu => by rw [← Finset.sum_mul, bernoulli_sum_mem U p hu]
    have hE_exc : ∑ U' ∈ U.powerset, bernoulliW U U' p *
        (∑ v ∈ B, (((N1 v ∩ U').card - MU : ℕ) : ℝ)) ≤ (11 : ℝ) / 10 * (B.card : ℝ) := by
      rw [show ∑ U' ∈ U.powerset, bernoulliW U U' p *
            (∑ v ∈ B, (((N1 v ∩ U').card - MU : ℕ) : ℝ)) =
          ∑ v ∈ B, ∑ U' ∈ U.powerset, bernoulliW U U' p * (((N1 v ∩ U').card - MU : ℕ) : ℝ) by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm]
      calc ∑ v ∈ B, ∑ U' ∈ U.powerset, bernoulliW U U' p * (((N1 v ∩ U').card - MU : ℕ) : ℝ)
          ≤ ∑ _v ∈ B, (11 : ℝ) / 10 := Finset.sum_le_sum fun v hv => by
            have hdeg : ((N1 v).card : ℝ) ≤ (MB : ℝ) := by exact_mod_cast hF1B v hv
            have hμ : ((N1 v).card : ℝ) * p ≤ (132 : ℝ) / 100 * dU := by
              nlinarith only [hdeg, hMB_le, hp0, hp_dB]
            have hδ : (30 : ℝ) / 100 * dU < (MU : ℝ) - ((N1 v).card : ℝ) * p := by
              linarith only [hMU_lb, hμ]
            have hδpos : 0 < (MU : ℝ) - ((N1 v).card : ℝ) * p := by linarith only [hδ, hdU_pos]
            have hnum : ((N1 v).card : ℝ) * p * (1 - p) ≤ (132 : ℝ) / 100 * dU := by
              nlinarith only [hμ, hp0, hp1, show 0 ≤ ((N1 v).card : ℝ) * p by positivity]
            refine (bernoulli_excess_le U (N1 v) (Finset.filter_subset _ _) hp0.le hp1.le MU
              hδpos).trans ?_
            rw [div_le_iff₀ (by linarith only [hδpos] :
              0 < 4 * ((MU : ℝ) - ((N1 v).card : ℝ) * p))]
            linarith only [hnum, hδ]
        _ = (11 : ℝ) / 10 * (B.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hE_size : ∑ U' ∈ U.powerset, bernoulliW U U' p * ((U'.card : ℝ) + (B.card : ℝ)) =
        (11 : ℝ) / 5 * (B.card : ℝ) := by
      rw [Finset.sum_congr rfl fun U' _ => show bernoulliW U U' p * ((U'.card : ℝ) + (B.card : ℝ)) =
            bernoulliW U U' p * (U'.card : ℝ) + (B.card : ℝ) * bernoulliW U U' p by ring,
        Finset.sum_add_distrib, bernoulli_card_sum U p, ← Finset.mul_sum, bernoulli_sum_one U p,
        mul_one]
      have hUp : (U.card : ℝ) * p = (6 : ℝ) / 5 * (B.card : ℝ) := mul_right_cancel₀ hdB_pos.ne' (by
        calc (U.card : ℝ) * p * dB = (U.card : ℝ) * (p * dB) := by ring
          _ = (6 : ℝ) / 5 * (dU * (U.card : ℝ)) := by rw [hp_dB]; ring
          _ = (6 : ℝ) / 5 * (B.card : ℝ) * dB := by rw [hdU_mul, ← hdB_mul]; ring)
      linarith only [hUp]
    have hE_score : 0 < ∑ U' ∈ U.powerset, bernoulliW U U' p * score U' := by
      rw [Finset.sum_congr rfl fun U' _ => show bernoulliW U U' p * score U' =
            2 * (bernoulliW U U' p * (edgeCut F1 U' B : ℝ)) -
            2 * (bernoulliW U U' p * ∑ v ∈ B, (((N1 v ∩ U').card - MU : ℕ) : ℝ)) -
            ((MU : ℝ) / 3) * (bernoulliW U U' p * ((U'.card : ℝ) + (B.card : ℝ))) by
              dsimp only [score]; ring,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, hE_edges, hE_size]
      have hpe : p * (e : ℝ) = (6 : ℝ) / 5 * dU * (B.card : ℝ) := by
        rw [← hdB_mul]; calc p * (dB * (B.card : ℝ)) = (p * dB) * (B.card : ℝ) := by ring
          _ = (6 : ℝ) / 5 * dU * (B.card : ℝ) := by rw [hp_dB]
      have hpe1 : (604 : ℝ) / 1000 * ((6 : ℝ) / 5 * dU * (B.card : ℝ)) ≤
          p * (edgeCut F1 U B : ℝ) := by rw [← hpe]; nlinarith only [he1, hp0]
      nlinarith only [hpe1, hE_exc, hMU_le, hBpos, hdU13]
    obtain ⟨U', hU'mem, hU'pos⟩ : ∃ U' ∈ U.powerset, 0 < score U' := by
      by_contra hall; push Not at hall
      linarith only [hE_score, Finset.sum_nonpos fun U' hU' =>
        mul_nonpos_of_nonneg_of_nonpos (bernoulliW_nonneg U U' hp0.le hp1.le) (hall U' hU')]
    have hU'sub : U' ⊆ U := Finset.mem_powerset.mp hU'mem
    have hdisj' : Disjoint U' B := hdisj.mono_left hU'sub
    obtain ⟨F2, _, hF2sub, hF2bip, hF2U, hF2B, hF2e⟩ := bipartite_cap_one_side F1 hdisj' MU
    have hF2e_eq : (edgeCut F2 U' B : ℝ) =
        (edgeCut F1 U' B : ℝ) - ∑ v ∈ B, (((N1 v ∩ U').card - MU : ℕ) : ℝ) := by
      have h2R : (edgeCut F2 U' B : ℝ) + ∑ v ∈ B, (((N1 v ∩ U').card - MU : ℕ) : ℝ) =
          (edgeCut F1 U' B : ℝ) := by
        exact_mod_cast (show edgeCut F2 U' B + ∑ v ∈ B, ((N1 v ∩ U').card - MU) =
          edgeCut F1 U' B by
          rw [← hF2e]; congr 1; exact Finset.sum_congr rfl fun v _ => congrArg (· - MU)
            (congrArg Finset.card (by
              ext u; simp only [N1, Finset.mem_filter, Finset.mem_inter]
              exact ⟨fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨hU'sub h1, h2⟩, h1⟩⟩)))
      linarith only [h2R]
    have hH2_avg : (MU : ℝ) / 3 < avgDegree (F2.induce ((U' ∪ B : Finset V) : Set V)) := by
      have hcU'B : Fintype.card ((U' ∪ B : Finset V) : Set V) = (U' ∪ B).card := Fintype.card_coe _
      rw [avgDegree_def, hcU'B, Finset.card_union_of_disjoint hdisj',
        card_edgeFinset_induce_bipartite F2 hdisj' hF2bip,
        lt_div_iff₀ (by push_cast; positivity : (0 : ℝ) < ((U'.card + B.card : ℕ) : ℝ)),
        Nat.cast_add]
      dsimp only [score] at hU'pos; linarith only [hU'pos, hF2e_eq]
    have hH2_max := maxDegree_induce_bipartite_le F2 hdisj' (hBne.mono Finset.subset_union_right)
      hF2bip (fun u hu => (hF2U u hu).trans (hF1U u (hU'sub hu)))
      (fun v hv => by rw [hF2B v hv]; exact Nat.min_le_right _ _)
    obtain ⟨S, G', _, hSne, hG'sub, hG'ar, hG'avg⟩ :=
      peel_induce_lift F2 (U' ∪ B) (by linarith only [hH2_avg, hMU_lb, hdU_pos])
        (by linarith only [hH2_max, hH2_avg])
    exact ⟨S, G', inferInstance, hSne,
      fun u v h => hF1sub u.1 v.1 (hF2sub u.1 v.1 (hG'sub u v h)), hG'ar,
      by linarith only [hG'avg, hH2_avg, hMU_lb]⟩

private lemma log_ge_of_two_pow_le {x : ℝ} {a b : ℕ} (hb : 0 < b)
    (h : (2 : ℝ) ^ a ≤ x ^ b) : ((a : ℝ) / (b : ℝ)) * Real.log 2 ≤ Real.log x := by
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hb)]; linarith

private lemma log_gt_six_of_two_hundred_log_lt {n : ℕ} (hn2 : 2 ≤ n)
    (hlt : 200 * Real.log (n : ℝ) < (n : ℝ)) :
    (693147 : ℝ) / 100000 < Real.log (n : ℝ) ∧ (1386 : ℝ) < (n : ℝ) := by
  have hl2 : (693147 : ℝ) / 1000000 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1 : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
  have hstep : ∀ a : ℕ, (2 : ℝ) ^ a ≤ (n : ℝ) → (a : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) :=
    fun a ha => by simpa using log_ge_of_two_pow_le (a := a) (b := 1) (by omega) (by simpa using ha)
  have h2 : 7 * Real.log 2 ≤ Real.log (n : ℝ) := by
    simpa using hstep 7 (by linarith [show (2 : ℝ) ^ 7 = 128 by norm_num])
  have h3 : 9 * Real.log 2 ≤ Real.log (n : ℝ) := by
    simpa using hstep 9 (by linarith [show (2 : ℝ) ^ 9 = 512 by norm_num])
  have h4 : 10 * Real.log 2 ≤ Real.log (n : ℝ) := by
    simpa using hstep 10 (by linarith [show (2 : ℝ) ^ 10 = 1024 by norm_num])
  exact ⟨by linarith, by linarith⟩

private lemma bucic_montgomery_weight_sum {n D K : ℕ} (hn2 : 2 ≤ n)
    (hlt : 200 * Real.log (n : ℝ) < (n : ℝ)) (hD : 100 * Real.log (n : ℝ) < (D : ℝ))
    (hK1 : 1 ≤ K) (hKlt : D * 3 ^ (K - 1) < n) :
    ∑ j ∈ Finset.range K, (if j = 0 then (9 : ℝ) else if j = 1 then 9 / 4 else 81 / 64) ≤
      (148 : ℝ) / 100 * Real.log (n : ℝ) := by
  have hl2 : (693147 : ℝ) / 1000000 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have ⟨hln, _⟩ := log_gt_six_of_two_hundred_log_lt hn2 hlt
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  by_cases hK_eq1 : K = 1
  · subst hK_eq1; simp only [Finset.sum_range_one, ↓reduceIte]; linarith
  by_cases hK_eq2 : K = 2
  · subst hK_eq2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ↓reduceIte, one_ne_zero]
    have hD3 : (D : ℝ) * 3 < (n : ℝ) := by exact_mod_cast hKlt
    have hln11 : 11 * Real.log 2 ≤ Real.log (n : ℝ) := by
      simpa using log_ge_of_two_pow_le (x := (n : ℝ)) (a := 11) (b := 1) (by omega)
        (by rw [pow_one]; linarith [show (2 : ℝ) ^ 11 = 2048 by norm_num])
    linarith
  · have hK3 : 3 ≤ K := by omega
    have hsum_eq : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 2),
        (if j = 0 then (9 : ℝ) else if j = 1 then 9 / 4 else 81 / 64) =
        9 + 9 / 4 + (m : ℝ) * (81 / 64) := fun m => by
      induction m with
      | zero => simp [Finset.sum_range_succ]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
          show m + 2 ≠ 1 by omega, Nat.cast_succ]; ring
    have hsum : ∑ j ∈ Finset.range K,
        (if j = 0 then (9 : ℝ) else if j = 1 then 9 / 4 else 81 / 64) =
        (81 : ℝ) / 64 * ((K - 1 : ℕ) : ℝ) + 639 / 64 := by
      conv_lhs => rw [show K = (K - 2) + 2 by omega]
      rw [hsum_eq (K - 2)]
      have : ((K - 1 : ℕ) : ℝ) = ((K - 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : K - 1 = K - 2 + 1)
      linarith
    have hD9 : (D : ℝ) * 9 < (n : ℝ) := by
      have := Nat.pow_le_pow_right (show 1 ≤ 3 by omega) (show 2 ≤ K - 1 by omega)
      exact_mod_cast lt_of_le_of_lt (Nat.mul_le_mul_left D (show 9 ≤ 3 ^ (K - 1) by omega)) hKlt
    have hln12 : 12 * Real.log 2 ≤ Real.log (n : ℝ) := by
      simpa using log_ge_of_two_pow_le (x := (n : ℝ)) (a := 12) (b := 1) (by omega)
        (by rw [pow_one]; linarith [show (2 : ℝ) ^ 12 = 4096 by norm_num])
    have hlD := log_ge_of_two_pow_le (x := (D : ℝ)) (a := 19) (b := 2) (by omega)
      (by nlinarith [show (2 : ℝ) ^ 19 = 524288 by norm_num])
    have hl3 := log_ge_of_two_pow_le (x := (3 : ℝ)) (a := 19) (b := 12) (by omega) (by norm_num)
    have hlog_lt : Real.log (D : ℝ) + ((K - 1 : ℕ) : ℝ) * Real.log 3 < Real.log (n : ℝ) := by
      have h1 := Real.log_lt_log (by positivity)
        (by exact_mod_cast hKlt : (D : ℝ) * (3 : ℝ) ^ (K - 1) < (n : ℝ))
      rwa [Real.log_mul hD_pos.ne' (by positivity), Real.log_pow] at h1
    rw [hsum]; have : (0 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; nlinarith

private lemma sum_card_filter_eq_card_filter_mem {α β : Type*} [DecidableEq β]
    (E : Finset α) (f : α → β) (S : Finset β) :
    ∑ v ∈ S, (E.filter (fun e => f e = v)).card = (E.filter (fun e => f e ∈ S)).card := by
  classical
  rw [← Finset.card_biUnion]
  · congr 1; ext e; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨v, hvS, heE, hfv⟩ => ⟨heE, hfv ▸ hvS⟩, fun ⟨heE, hfS⟩ => ⟨f e, hfS, heE, rfl⟩⟩
  · intro u _ v _ huv; change Disjoint _ _; rw [Finset.disjoint_left]
    intro e h1 h2; exact huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

private lemma almostreg_of_bipartite_bucket [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] {A₀ B₀ : Finset V} (hdisj0 : Disjoint A₀ B₀)
    (hBne : B₀.Nonempty) {D j e_b : ℕ} {d logn w c_j : ℝ}
    (hD_pos : 0 < D) (hlogn_pos : 0 < logn) (hd_gt : 200 * logn < d)
    (hw_pos : 0 < w) (hc_pos : 0 < c_j) (hcw : c_j ^ 2 * w = 1) (hej_pos : 0 < e_b)
    (hj_rat : d * (Fintype.card V : ℝ) / ((4736 : ℝ) / 1000 * logn) ≤ (e_b : ℝ) / w)
    (hB_lt : D * 3 ^ j * B₀.card < e_b) (hcut_lb : c_j * (e_b : ℝ) ≤ (edgeCut F A₀ B₀ : ℝ))
    (hdegA0 : ∀ u ∈ A₀, (B₀.filter (F.Adj u)).card ≤ D)
    (hdegB0 : ∀ v ∈ B₀, (A₀.filter (F.Adj v)).card ≤ D * 3 ^ (j + 1)) :
    ∃ (S : Finset V) (G' : SimpleGraph S) (_ : DecidableRel G'.Adj),
      S.Nonempty ∧ (∀ u v : S, G'.Adj u v → F.Adj u.1 v.1) ∧
      IsKAlmostRegular G' 6 ∧ d / (100 * logn) ≤ avgDegree G' := by
  classical
  have hcut0_pos : 0 < edgeCut F A₀ B₀ := by
    exact_mod_cast (lt_of_lt_of_le (by positivity) hcut_lb : (0 : ℝ) < (edgeCut F A₀ B₀ : ℝ))
  have hA0ne : A₀.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, edgeCut_def, Finset.empty_product, Finset.filter_empty, Finset.card_empty] at hcut0_pos
    omega
  let Pairs := A₀.powerset.filter Finset.Nonempty ×ˢ B₀.powerset.filter Finset.Nonempty
  have hAB_mem : (A₀, B₀) ∈ Pairs := Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hA0ne⟩,
     Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hBne⟩⟩
  let fval : Finset V × Finset V → ℝ :=
    fun p => (edgeCut F p.1 p.2 : ℝ) / Real.sqrt ((p.1.card : ℝ) * (p.2.card : ℝ))
  obtain ⟨⟨U, B'⟩, hUBmem, hUBmax⟩ := Finset.exists_max_image Pairs fval ⟨(A₀, B₀), hAB_mem⟩
  obtain ⟨hUm, hBm⟩ := Finset.mem_product.mp hUBmem
  have hUsub : U ⊆ A₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hUm).1
  have hUne : U.Nonempty := (Finset.mem_filter.mp hUm).2
  have hBsub : B' ⊆ B₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hBm).1
  have hB'ne : B'.Nonempty := (Finset.mem_filter.mp hBm).2
  have hdisj' : Disjoint U B' := hdisj0.mono hUsub hBsub
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hUne)
  have hB'pos : (0 : ℝ) < (B'.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hB'ne)
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Finset.card_pos.mpr hA0ne) (Finset.card_le_univ A₀))
  have hf_sq : (d / ((4736 : ℝ) / 1000 * logn)) * ((D : ℝ) * (3 : ℝ) ^ j) ≤
      ((edgeCut F U B' : ℝ) / (U.card : ℝ)) * ((edgeCut F U B' : ℝ) / (B'.card : ℝ)) := by
    have hA0pos : (0 : ℝ) < (A₀.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA0ne)
    have hB0pos : (0 : ℝ) < (B₀.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hBne)
    have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
    have h3j_pos : (0 : ℝ) < (3 : ℝ) ^ j := by positivity
    have hej_posR : (0 : ℝ) < (e_b : ℝ) := Nat.cast_pos.mpr hej_pos
    have hsq1 : (fval (A₀, B₀)) ^ 2 ≤ (fval (U, B')) ^ 2 :=
      sq_le_sq' (by have : 0 ≤ fval (A₀, B₀) := by dsimp only [fval]; positivity
                    linarith [hUBmax (A₀, B₀) hAB_mem]) (hUBmax (A₀, B₀) hAB_mem)
    rw [show (fval (U, B')) ^ 2 = ((edgeCut F U B' : ℝ) / (U.card : ℝ)) *
        ((edgeCut F U B' : ℝ) / (B'.card : ℝ)) by
          dsimp only [fval]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring,
      show (fval (A₀, B₀)) ^ 2 = (edgeCut F A₀ B₀ : ℝ) ^ 2 / ((A₀.card : ℝ) * (B₀.card : ℝ)) by
          dsimp only [fval]; rw [div_pow, Real.sq_sqrt (by positivity)]] at hsq1
    refine le_trans ?_ hsq1
    have hnum : (e_b : ℝ) ^ 2 / w ≤ (edgeCut F A₀ B₀ : ℝ) ^ 2 := by
      have h1 := sq_le_sq' (by linarith [mul_pos hc_pos hej_posR]) hcut_lb
      rw [mul_pow, show c_j ^ 2 = 1 / w from (eq_div_iff hw_pos.ne').mpr hcw] at h1
      linarith [show 1 / w * (e_b : ℝ) ^ 2 = (e_b : ℝ) ^ 2 / w by ring]
    have hden : (A₀.card : ℝ) * (B₀.card : ℝ) ≤
        (Fintype.card V : ℝ) * ((e_b : ℝ) / ((D : ℝ) * (3 : ℝ) ^ j)) :=
      mul_le_mul (by exact_mod_cast Finset.card_le_univ A₀)
        ((le_div_iff₀ (by positivity)).mpr (by
          have : (D : ℝ) * (3 : ℝ) ^ j * (B₀.card : ℝ) < (e_b : ℝ) := by exact_mod_cast hB_lt
          linarith)) hB0pos.le hVpos.le
    have h1 := div_le_div₀ (by positivity) hnum (by positivity) hden
    rw [show ((e_b : ℝ) ^ 2 / w) /
        ((Fintype.card V : ℝ) * ((e_b : ℝ) / ((D : ℝ) * (3 : ℝ) ^ j))) =
        ((e_b : ℝ) / w / (Fintype.card V : ℝ)) * ((D : ℝ) * (3 : ℝ) ^ j) by
          field_simp [hVpos.ne', hej_posR.ne', hD_posR.ne', h3j_pos.ne', hw_pos.ne']] at h1
    exact (mul_le_mul_of_nonneg_right
      ((le_div_iff₀ hVpos).mpr (by simpa [div_mul_eq_mul_div] using hj_rat))
      (by positivity)).trans h1
  have hdU_le : (edgeCut F U B' : ℝ) / (U.card : ℝ) ≤ (D : ℝ) := by
    rw [div_le_iff₀ hUpos, edgeCut_eq_sum_card_filter, Nat.cast_sum]
    calc ∑ u ∈ U, ((B'.filter (F.Adj u)).card : ℝ) ≤ ∑ _u ∈ U, (D : ℝ) := Finset.sum_le_sum
          fun u hu => by exact_mod_cast
            (Finset.card_le_card (Finset.filter_subset_filter _ hBsub)).trans (hdegA0 u (hUsub hu))
      _ = (D : ℝ) * (U.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hdB_le : (edgeCut F U B' : ℝ) / (B'.card : ℝ) ≤ 3 * ((D : ℝ) * (3 : ℝ) ^ j) := by
    rw [div_le_iff₀ hB'pos, edgeCut_comm, edgeCut_eq_sum_card_filter, Nat.cast_sum]
    calc ∑ v ∈ B', ((U.filter (F.Adj v)).card : ℝ)
        ≤ ∑ _v ∈ B', (3 * ((D : ℝ) * (3 : ℝ) ^ j)) := Finset.sum_le_sum fun v hv => by
          have hle : ((U.filter (F.Adj v)).card : ℝ) ≤ ((D * 3 ^ (j + 1) : ℕ) : ℝ) := by
            exact_mod_cast (Finset.card_le_card (Finset.filter_subset_filter _ hUsub)).trans
              (hdegB0 v (hBsub hv))
          push_cast [pow_succ] at hle; linarith
      _ = 3 * ((D : ℝ) * (3 : ℝ) ^ j) * (B'.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hd_pos : 0 < d := by linarith
  have hdB_ge : d / ((4736 : ℝ) / 1000 * logn) ≤ (edgeCut F U B' : ℝ) / (B'.card : ℝ) := by
    have h3ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ j := by exact_mod_cast Nat.one_le_pow j 3 (by omega)
    have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
    have : 0 ≤ (edgeCut F U B' : ℝ) / (B'.card : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left (show (D : ℝ) ≤ (D : ℝ) * (3 : ℝ) ^ j by nlinarith)
      (show 0 ≤ d / ((4736 : ℝ) / 1000 * logn) by positivity)
    nlinarith
  have hdU_ge : d / ((14208 : ℝ) / 1000 * logn) ≤ (edgeCut F U B' : ℝ) / (U.card : ℝ) := by
    have : (0 : ℝ) < (D : ℝ) * (3 : ℝ) ^ j := by positivity
    have : 0 ≤ (edgeCut F U B' : ℝ) / (U.card : ℝ) := by positivity
    have : (d / ((14208 : ℝ) / 1000 * logn)) * (3 * ((D : ℝ) * (3 : ℝ) ^ j)) =
        (d / ((4736 : ℝ) / 1000 * logn)) * ((D : ℝ) * (3 : ℝ) ^ j) := by
      field_simp [hlogn_pos.ne']; ring
    nlinarith
  have h138_lt : (138 : ℝ) / 10 < d / ((14208 : ℝ) / 1000 * logn) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have h100_le : d / (100 * logn) ≤ (d / ((14208 : ℝ) / 1000 * logn)) / 2 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hmaxU : ∀ X ⊆ U, X.Nonempty →
      (edgeCut F X B' : ℝ) / Real.sqrt ((X.card : ℝ) * (B'.card : ℝ)) ≤
      (edgeCut F U B' : ℝ) / Real.sqrt ((U.card : ℝ) * (B'.card : ℝ)) := fun X hXU hXne =>
    hUBmax (X, B') (Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hXU.trans hUsub), hXne⟩, hBm⟩)
  have hmaxB : ∀ Y ⊆ B', Y.Nonempty →
      (edgeCut F U Y : ℝ) / Real.sqrt ((U.card : ℝ) * (Y.card : ℝ)) ≤
      (edgeCut F U B' : ℝ) / Real.sqrt ((U.card : ℝ) * (B'.card : ℝ)) := fun Y hYB hYne =>
    hUBmax (U, Y) (Finset.mem_product.mpr
      ⟨hUm, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hYB.trans hBsub), hYne⟩⟩)
  rcases le_total ((edgeCut F U B' : ℝ) / (U.card : ℝ))
      ((edgeCut F U B' : ℝ) / (B'.card : ℝ)) with hle | hle
  · obtain ⟨S, G', _, hSne, hsub, har, havg⟩ :=
      almostreg_of_f_half_maximizer F hdisj' hUne hB'ne hle (by linarith) hmaxU hmaxB
    exact ⟨S, G', inferInstance, hSne, hsub, har, by linarith⟩
  · have hdB_ge' : d / ((14208 : ℝ) / 1000 * logn) ≤ (edgeCut F B' U : ℝ) / (B'.card : ℝ) := by
      rw [edgeCut_comm]
      exact (div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)).trans hdB_ge
    obtain ⟨S, G', _, hSne, hsub, har, havg⟩ :=
      almostreg_of_f_half_maximizer F hdisj'.symm hB'ne hUne (by rwa [edgeCut_comm]) (by linarith)
        (fun X hX hXne => by
          rw [edgeCut_comm F X U, edgeCut_comm F B' U, mul_comm (X.card : ℝ),
            mul_comm (B'.card : ℝ)]; exact hmaxB X hX hXne)
        (fun Y hY hYne => by
          rw [edgeCut_comm F B' Y, edgeCut_comm F B' U, mul_comm (B'.card : ℝ),
            mul_comm (B'.card : ℝ)]; exact hmaxU Y hY hYne)
    exact ⟨S, G', inferInstance, hSne, hsub, har, by linarith⟩

private lemma almostreg_of_high_indeg [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {n D : ℕ} (hn2 : 2 ≤ n) (hVle : Fintype.card V ≤ n)
    (hD_pos : 0 < D) (hD_lt_n : D < n) (hD_ge : avgDegree H / 2 ≤ (D : ℝ))
    (hD_gt_100 : 100 * Real.log (n : ℝ) < (D : ℝ))
    (hd_gt_200 : 200 * Real.log (n : ℝ) < avgDegree H)
    (hn_log_lt : 200 * Real.log (n : ℝ) < (n : ℝ))
    (tail head : Sym2 V → V)
    (horient : ∀ e ∈ H.edgeFinset, e = s(tail e, head e) ∧ tail e ≠ head e)
    (hout : ∀ v : V, (H.edgeFinset.filter (fun e => tail e = v)).card ≤ D)
    (hhigh : (5 : ℝ) / 8 * (H.edgeFinset.card : ℝ) <
      ∑ v ∈ (Finset.univ.filter (fun v => (H.edgeFinset.filter (fun e => head e = v)).card ≤ D))ᶜ,
        ((H.edgeFinset.filter (fun e => head e = v)).card : ℝ)) :
    ∃ (S : Finset V) (G' : SimpleGraph S) (_ : DecidableRel G'.Adj),
      S.Nonempty ∧ (∀ u v : S, G'.Adj u v → H.Adj u.1 v.1) ∧
      IsKAlmostRegular G' 6 ∧ avgDegree H / (100 * Real.log (n : ℝ)) ≤ avgDegree G' := by
  classical
  let indeg : V → ℕ := fun v => (H.edgeFinset.filter (fun e => head e = v)).card
  let outdeg : V → ℕ := fun v => (H.edgeFinset.filter (fun e => tail e = v)).card
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    lt_of_lt_of_le (b := Real.log 2) (by linarith [Real.log_two_gt_d9])
      (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h2eH : avgDegree H * (Fintype.card V : ℝ) = 2 * (H.edgeFinset.card : ℝ) := by
    rw [avgDegree_def, div_mul_cancel₀ _ hVpos.ne']
  have hexK : ∃ k : ℕ, n ≤ D * 3 ^ k :=
    ⟨n, le_trans (by simpa using (Nat.lt_pow_self (a := 3) (by omega)).le)
      (Nat.mul_le_mul_right _ hD_pos)⟩
  let K : ℕ := Nat.find hexK; have hK_spec : n ≤ D * 3 ^ K := Nat.find_spec hexK
  have hK1 : 1 ≤ K := by by_contra h0; have : K = 0 := by omega
                         rw [this, pow_zero, mul_one] at hK_spec; omega
  have hKlt : D * 3 ^ (K - 1) < n := by have := Nat.find_min hexK (by omega : K - 1 < K); omega
  let B : ℕ → Finset V := fun j =>
    Finset.univ.filter (fun v => D * 3 ^ j < indeg v ∧ indeg v ≤ D * 3 ^ (j + 1))
  let w : ℕ → ℝ := fun j => if j = 0 then 9 else if j = 1 then 9 / 4 else 81 / 64
  have hw_pos : ∀ j, 0 < w j := fun j => by dsimp only [w]; split_ifs <;> norm_num
  have hw_sum : ∑ j ∈ Finset.range K, w j ≤ (148 : ℝ) / 100 * Real.log (n : ℝ) :=
    bucic_montgomery_weight_sum hn2 hn_log_lt hD_gt_100 hK1 hKlt
  have hVhigh_eq : (Finset.univ.filter (fun v => indeg v ≤ D))ᶜ = (Finset.range K).biUnion B := by
    ext v; simp only [B, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le,
      Finset.mem_biUnion, Finset.mem_range]
    refine ⟨fun hgt => ?_, fun ⟨j, _, h1, _⟩ => by
      have := Nat.one_le_pow j 3 (by omega); nlinarith⟩
    have hind_le : indeg v ≤ D * 3 ^ K := by
      have h1 : indeg v ≤ H.degree v := by
        rw [← SimpleGraph.card_incidenceFinset_eq_degree]
        exact Finset.card_le_card fun e he => by
          obtain ⟨heH, hhv⟩ := Finset.mem_filter.mp he
          exact SimpleGraph.mem_incidenceFinset.mpr ⟨SimpleGraph.mem_edgeFinset.mp heH,
            by rw [(horient e heH).1, hhv]; exact Sym2.mem_mk_right _ _⟩
      have := H.degree_lt_card_verts v; omega
    let S_k : ∃ k, indeg v ≤ D * 3 ^ k := ⟨K, hind_le⟩; let k0 := Nat.find S_k
    have hk0_spec : indeg v ≤ D * 3 ^ k0 := Nat.find_spec S_k
    have hk0_pos : 1 ≤ k0 := by by_contra h0; have : k0 = 0 := by omega
                                rw [this, pow_zero, mul_one] at hk0_spec; omega
    have hk0_le : k0 ≤ K := Nat.find_min' S_k hind_le
    refine ⟨k0 - 1, by omega, ?_, by rwa [Nat.sub_add_cancel hk0_pos]⟩
    have := Nat.find_min S_k (by omega : k0 - 1 < k0); omega
  have hB_disj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) B := fun i _ j _ hij => by
    change Disjoint _ _; rw [Finset.disjoint_left]; intro v hvi hvj
    obtain ⟨_, hi1, hi2⟩ := Finset.mem_filter.mp hvi
    obtain ⟨_, hj1, hj2⟩ := Finset.mem_filter.mp hvj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have : D * 3 ^ (i + 1) ≤ D * 3 ^ j :=
        Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by omega) hlt); omega
    · have : D * 3 ^ (j + 1) ≤ D * 3 ^ i :=
        Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by omega) hlt); omega
  let e_b : ℕ → ℕ := fun j => ∑ v ∈ B j, indeg v
  have hsum_eb : ∑ j ∈ Finset.range K, (e_b j : ℝ) =
      ∑ v ∈ (Finset.univ.filter (fun v => indeg v ≤ D))ᶜ, (indeg v : ℝ) := by
    rw [hVhigh_eq, Finset.sum_biUnion hB_disj]
    exact Finset.sum_congr rfl fun _ _ => Nat.cast_sum _ _
  have hd_pos : 0 < avgDegree H := by linarith
  obtain ⟨j, _, hj_rat⟩ : ∃ j ∈ Finset.range K,
      avgDegree H * (Fintype.card V : ℝ) / ((4736 : ℝ) / 1000 * Real.log (n : ℝ)) ≤
        (e_b j : ℝ) / w j := by
    by_contra hall; push Not at hall
    set R := avgDegree H * (Fintype.card V : ℝ) / ((4736 : ℝ) / 1000 * Real.log (n : ℝ))
    have hsum_le : ∑ j ∈ Finset.range K, (e_b j : ℝ) ≤ R * ∑ j ∈ Finset.range K, w j := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j hj => by
        have := hall j hj; rw [div_lt_iff₀ (hw_pos j)] at this; linarith
    have hprod : R * ((148 : ℝ) / 100 * Real.log (n : ℝ)) =
        (5 : ℝ) / 8 * (H.edgeFinset.card : ℝ) := by
      dsimp only [R]; rw [h2eH]; field_simp [hlogn_pos.ne']; ring
    have : 0 < R := by positivity
    nlinarith
  have hej_pos : 0 < e_b j := by
    exact_mod_cast ((div_pos_iff_of_pos_right (hw_pos j)).mp
      (lt_of_lt_of_le (by positivity) hj_rat) : (0 : ℝ) < (e_b j : ℝ))
  have hBne : (B j).Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    dsimp only [e_b] at hej_pos; rw [h, Finset.sum_empty] at hej_pos; omega
  let e_int : ℕ := (H.edgeFinset.filter (fun e => tail e ∈ B j ∧ head e ∈ B j)).card
  have heint_le_D : e_int ≤ D * (B j).card := by
    have h1 : e_int ≤ ∑ v ∈ B j, outdeg v := by
      rw [sum_card_filter_eq_card_filter_mem H.edgeFinset tail (B j)]
      exact Finset.card_le_card fun e he =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.1⟩
    calc e_int ≤ ∑ _v ∈ B j, D := h1.trans (Finset.sum_le_sum fun v _ => hout v)
      _ = D * (B j).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hB_card_lt : D * 3 ^ j * (B j).card < e_b j := by
    have h1 := Finset.sum_lt_sum_of_nonempty hBne fun v hv => (Finset.mem_filter.mp hv).2.1
    rwa [Finset.sum_const, smul_eq_mul, mul_comm] at h1
  by_cases hj0_int : j = 0 ∧ (2 : ℝ) / 3 * (e_b j : ℝ) ≤ (e_int : ℝ)
  · obtain ⟨rfl, hint_ge⟩ := hj0_int
    have hint_le : e_int ≤ (H.induce ((B 0 : Finset V) : Set V)).edgeFinset.card := by
      rw [← inducedEdgeCount_eq_card_induce H (B 0), inducedEdgeCount_def]
      refine Finset.card_le_card fun e he => ?_
      obtain ⟨heH, ht, hh⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨heH, fun v hv => by
        rw [(horient e heH).1, Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> assumption⟩
    have havg_B0 : (4 : ℝ) / 3 * (D : ℝ) < avgDegree (H.induce ((B 0 : Finset V) : Set V)) := by
      have hcB : Fintype.card ((B 0 : Finset V) : Set V) = (B 0).card := Fintype.card_coe (B 0)
      rw [avgDegree_def, hcB, lt_div_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hBne))]
      have h1 : (D : ℝ) * ((B 0).card : ℝ) < (e_b 0 : ℝ) := by
        exact_mod_cast (by simpa using hB_card_lt : D * (B 0).card < e_b 0)
      have h2' : (e_int : ℝ) ≤ ((H.induce ((B 0 : Finset V) : Set V)).edgeFinset.card : ℝ) := by
        exact_mod_cast hint_le
      nlinarith
    have hmax_B0 : ((H.induce ((B 0 : Finset V) : Set V)).maxDegree : ℝ) ≤ 4 * (D : ℝ) := by
      have : Nonempty (B 0) := hBne.to_subtype
      obtain ⟨v, hv⟩ := (H.induce ((B 0 : Finset V) : Set V)).exists_maximal_degree_vertex
      rw [hv]; exact_mod_cast (show (H.induce ((B 0 : Finset V) : Set V)).degree v ≤ 4 * D by
        have h1 : (H.induce ((B 0 : Finset V) : Set V)).degree v ≤ H.degree v.1 := by
          rw [card_neighborFinset_induce, ← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_le_card fun w hw => by
            simpa [SimpleGraph.mem_neighborFinset] using (Finset.mem_filter.mp hw).2
        have h2' : H.degree v.1 ≤ outdeg v.1 + indeg v.1 := by
          rw [← SimpleGraph.card_incidenceFinset_eq_degree]
          refine (Finset.card_le_card fun e he => ?_).trans (Finset.card_union_le _ _)
          have heH := H.incidenceFinset_subset v.1 he
          have hv' := (SimpleGraph.mem_incidenceFinset.mp he).2
          rw [(horient e heH).1, Sym2.mem_iff] at hv'
          exact hv'.elim (fun h => Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heH, h.symm⟩))
            (fun h => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heH, h.symm⟩))
        have h3 : outdeg v.1 ≤ D := hout v.1
        have h4 : indeg v.1 ≤ D * 3 := by simpa using (Finset.mem_filter.mp v.2).2.2
        omega)
    obtain ⟨S', G', _, hS'ne, hS'sub, hS'ar, hS'avg⟩ :=
      peel_induce_lift H (B 0) (by linarith) (by linarith)
    have hbd : avgDegree H / (100 * Real.log (n : ℝ)) ≤ (4 : ℝ) / 3 * (D : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have ⟨hln, _⟩ := log_gt_six_of_two_hundred_log_lt hn2 hn_log_lt; nlinarith
    exact ⟨S', G', inferInstance, hS'ne, hS'sub, hS'ar, by linarith⟩
  · let B₀ : Finset V := B j; let A₀ : Finset V := B₀ᶜ
    have hdisj0 : Disjoint A₀ B₀ := disjoint_compl_left
    let F : SimpleGraph V :=
      { Adj := fun u v => H.Adj u v ∧
          ((tail s(u, v) = u ∧ head s(u, v) = v ∧ u ∈ A₀ ∧ v ∈ B₀) ∨
           (tail s(u, v) = v ∧ head s(u, v) = u ∧ v ∈ A₀ ∧ u ∈ B₀))
        symm := ⟨fun u v ⟨hadj, hor⟩ => ⟨hadj.symm, by rw [Sym2.eq_swap]; exact hor.symm⟩⟩
        loopless := ⟨fun u ⟨hadj, _⟩ => H.loopless.irrefl u hadj⟩ }
    have hcut_eq : edgeCut F A₀ B₀ + e_int = e_b j := by
      have hcut_card : edgeCut F A₀ B₀ =
          (H.edgeFinset.filter (fun e => tail e ∈ A₀ ∧ head e ∈ B₀)).card := by
        rw [edgeCut_def]; refine Finset.card_bij (fun p _ => s(p.1, p.2))
          (fun ⟨u, v⟩ hp => by
            obtain ⟨huv, hadj, hor⟩ := Finset.mem_filter.mp hp
            obtain ⟨huA, hvB⟩ := Finset.mem_product.mp huv
            exact hor.elim (fun p => Finset.mem_filter.mpr
              ⟨SimpleGraph.mem_edgeFinset.mpr hadj, p.1.symm ▸ huA, p.2.1.symm ▸ hvB⟩)
              (fun p => absurd p.2.2.1 (Finset.disjoint_right.mp hdisj0 hvB)))
          (fun ⟨u₁, v₁⟩ hp1 ⟨u₂, v₂⟩ hp2 hseq => (Sym2.eq_iff.mp hseq).elim
            (fun ⟨h1, h2⟩ => Prod.ext h1 h2)
            (fun ⟨h1, _⟩ => absurd (h1 ▸ (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1)
              (Finset.disjoint_right.mp hdisj0
                (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).2))) ?_
        · intro e he; obtain ⟨heH, htA, hhB⟩ := Finset.mem_filter.mp he
          obtain ⟨heq, _⟩ := horient e heH
          exact ⟨(tail e, head e), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨htA, hhB⟩,
            SimpleGraph.mem_edgeFinset.mp (heq ▸ heH),
            Or.inl ⟨by rw [← heq], by rw [← heq], htA, hhB⟩⟩, heq.symm⟩
      have heb_eq : e_b j = (H.edgeFinset.filter (fun e => head e ∈ B₀)).card :=
        sum_card_filter_eq_card_filter_mem H.edgeFinset head B₀
      rw [hcut_card, heb_eq, ← Finset.card_union_of_disjoint
        (Finset.disjoint_left.mpr fun e h1 h2 => Finset.disjoint_left.mp hdisj0
          (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1)]
      congr 1; ext e; simp only [A₀, B₀, Finset.mem_union, Finset.mem_filter, Finset.mem_compl]
      tauto
    let c_j : ℝ := if j = 0 then 1 / 3 else if j = 1 then 2 / 3 else 8 / 9
    have hcut_lb : c_j * (e_b j : ℝ) ≤ (edgeCut F A₀ B₀ : ℝ) := by
      have hcutR : (edgeCut F A₀ B₀ : ℝ) + (e_int : ℝ) = (e_b j : ℝ) := by exact_mod_cast hcut_eq
      dsimp only [c_j]; split_ifs with hj0 hj1
      · have : (e_int : ℝ) < (2 : ℝ) / 3 * (e_b j : ℝ) := by
          by_contra hge; exact hj0_int ⟨hj0, not_lt.mp hge⟩
        linarith
      · have h3R : ((3 : ℝ) ^ j) * (e_int : ℝ) < (e_b j : ℝ) := by
          exact_mod_cast lt_of_le_of_lt (show 3 ^ j * e_int ≤ D * 3 ^ j * (B j).card by
            calc 3 ^ j * e_int ≤ 3 ^ j * (D * (B j).card) := Nat.mul_le_mul_left _ heint_le_D
              _ = D * 3 ^ j * (B j).card := by ring) hB_card_lt
        rw [hj1, pow_one] at h3R; rw [hj1] at hcutR ⊢; linarith
      · have : (9 : ℝ) * (e_int : ℝ) < (e_b j : ℝ) := by
          have := Nat.pow_le_pow_right (show 1 ≤ 3 by omega) (show 2 ≤ j by omega)
          exact_mod_cast lt_of_le_of_lt (show 9 * e_int ≤ D * 3 ^ j * (B j).card by
            calc 9 * e_int ≤ 3 ^ j * e_int := Nat.mul_le_mul_right _ (by omega)
              _ ≤ 3 ^ j * (D * (B j).card) := Nat.mul_le_mul_left _ heint_le_D
              _ = D * 3 ^ j * (B j).card := by ring) hB_card_lt
        linarith
    have hdegA0 : ∀ u ∈ A₀, (B₀.filter (F.Adj u)).card ≤ D := fun u _ =>
      (Finset.card_le_card_of_injOn (fun v => s(u, v)) (fun v hv => by
        obtain ⟨hvB, hadj, hor⟩ := Finset.mem_filter.mp hv
        exact hor.elim (fun p => Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, p.1⟩)
          (fun p => absurd p.2.2.1 (Finset.disjoint_right.mp hdisj0 hvB)))
        (fun _ _ _ _ heq => by rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)).trans
          (hout u)
    have hdegB0 : ∀ v ∈ B₀, (A₀.filter (F.Adj v)).card ≤ D * 3 ^ (j + 1) := fun v hv =>
      (Finset.card_le_card_of_injOn (fun u => s(v, u)) (fun u hu => by
        obtain ⟨_, hadj, hor⟩ := Finset.mem_filter.mp hu
        exact hor.elim (fun p => absurd p.2.2.1 (Finset.disjoint_right.mp hdisj0 hv))
          (fun p => Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, p.2.1⟩))
        (fun _ _ _ _ heq => by rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)).trans
          (Finset.mem_filter.mp hv).2.2
    obtain ⟨S', G', _, hS'ne, hS'sub, hS'ar, hS'avg⟩ :=
      almostreg_of_bipartite_bucket F hdisj0 hBne hD_pos hlogn_pos hd_gt_200 (hw_pos j)
        (by dsimp only [c_j]; split_ifs <;> norm_num)
        (by dsimp only [c_j, w]; split_ifs <;> norm_num) hej_pos hj_rat hB_card_lt hcut_lb
        hdegA0 hdegB0
    exact ⟨S', G', inferInstance, hS'ne, fun u v h => (hS'sub u v h).1, hS'ar, hS'avg⟩

private lemma almostreg_of_large_avgDegree [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h2 : 2 ≤ Fintype.card V)
    (hbig : 200 * Real.log (Fintype.card V : ℝ) < avgDegree G) :
    ∃ (S : Finset V) (G' : SimpleGraph S) (_ : DecidableRel G'.Adj),
      S.Nonempty ∧ (∀ u v : S, G'.Adj u v → G.Adj u.1 v.1) ∧
      IsKAlmostRegular G' 6 ∧
      avgDegree G / (100 * Real.log (Fintype.card V : ℝ)) ≤ avgDegree G' := by
  classical
  set n : ℕ := Fintype.card V; have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (b := Real.log 2)
    (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) (by exact_mod_cast h2))
  let Cands := (Finset.univ : Finset V).powerset.filter Finset.Nonempty
  obtain ⟨T, hTmem, hTmax⟩ := Finset.exists_max_image Cands
    (fun S => avgDegree (G.induce (S : Set V))) ⟨Finset.univ,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, Finset.univ_nonempty⟩⟩
  have hTne : T.Nonempty := (Finset.mem_filter.mp hTmem).2; have : Nonempty T := hTne.to_subtype
  let H : SimpleGraph T := G.induce (T : Set V); let d : ℝ := avgDegree H
  have hd_ge_G : avgDegree G ≤ d := by
    rw [← avgDegree_congr_iso (induceUnivIso G)]
    exact hTmax Finset.univ (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, Finset.univ_nonempty⟩)
  have hd_gt_200 : 200 * Real.log (n : ℝ) < d := lt_of_lt_of_le hbig hd_ge_G
  have hTcard_le : Fintype.card T ≤ n := by
    rw [Fintype.card_coe]; simpa [n] using Finset.card_le_univ T
  have hd_lt_n : d < (n : ℝ) := lt_of_le_of_lt (avgDegree_le_maxDegree H)
    (by exact_mod_cast lt_of_lt_of_le H.maxDegree_lt_card_verts hTcard_le)
  have hn_log_lt : 200 * Real.log (n : ℝ) < (n : ℝ) := lt_trans hd_gt_200 hd_lt_n
  have ⟨hln_gt, _⟩ := log_gt_six_of_two_hundred_log_lt h2 hn_log_lt
  let D : ℕ := ⌈d / 2⌉₊; have hD_ge : d / 2 ≤ (D : ℝ) := Nat.le_ceil (d / 2)
  have hD_lt : (D : ℝ) < d / 2 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hD_gt_100 : 100 * Real.log (n : ℝ) < (D : ℝ) := by linarith
  have hD_pos : 0 < D := by exact_mod_cast (by linarith : (0 : ℝ) < (D : ℝ))
  have hden : ∀ S' : Finset T, inducedEdgeCount H S' ≤ D * S'.card := fun S' => by
    by_cases hS' : S'.Nonempty
    · let S0 : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
      let iso : H.induce (S' : Set T) ≃g G.induce (S0 : Set V) :=
        { toEquiv := Equiv.ofBijective (fun w => ⟨w.1.1, Finset.mem_map.mpr ⟨w.1, w.2, rfl⟩⟩)
            ⟨fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
             fun ⟨_, hv⟩ => let ⟨w, hw, h⟩ := Finset.mem_map.mp hv; ⟨⟨w, hw⟩, Subtype.ext h⟩⟩
          map_rel_iff' := Iff.rfl }
      have havg_le : avgDegree (H.induce (S' : Set T)) ≤ d := avgDegree_congr_iso iso ▸
        hTmax S0 (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hS'.map⟩)
      have hcS' : Fintype.card (S' : Set T) = S'.card := Fintype.card_coe S'
      rw [avgDegree_def, hcS', ← inducedEdgeCount_eq_card_induce,
        div_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hS'))] at havg_le
      exact_mod_cast (by nlinarith : (inducedEdgeCount H S' : ℝ) ≤ (D : ℝ) * (S'.card : ℝ))
    · rw [Finset.not_nonempty_iff_eq_empty] at hS'; subst hS'
      rw [inducedEdgeCount_eq_card_induce, Finset.card_empty, mul_zero]
      have hch := (H.induce ((∅ : Finset T) : Set T)).card_edgeFinset_le_card_choose_two
      have hc0 : Fintype.card ((∅ : Finset T) : Set T) = 0 := Fintype.card_coe ∅
      rw [hc0] at hch; simpa using hch
  obtain ⟨tail, head, horient, hout⟩ := exists_hakimi_orientation H D hden
  let indeg : T → ℕ := fun v => (H.edgeFinset.filter (fun e => head e = v)).card
  have hsum_indeg_all : ∑ v : T, indeg v = H.edgeFinset.card := by
    rw [sum_card_filter_eq_card_filter_mem H.edgeFinset head Finset.univ]; simp
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hTne)
  have h2eH : d * (T.card : ℝ) = 2 * (H.edgeFinset.card : ℝ) := by
    dsimp only [d]; rw [avgDegree_def, Fintype.card_coe, div_mul_cancel₀ _ hTpos.ne']
  let V_low : Finset T := Finset.univ.filter (fun v => indeg v ≤ D)
  by_cases hlow : (3 : ℝ) / 8 * (H.edgeFinset.card : ℝ) ≤ ∑ v ∈ V_low, (indeg v : ℝ)
  · let H0 : SimpleGraph T :=
      { Adj := fun u v => H.Adj u v ∧ head s(u, v) ∈ V_low
        symm := ⟨fun u v ⟨hadj, hh⟩ => ⟨hadj.symm, by rwa [Sym2.eq_swap]⟩⟩
        loopless := ⟨fun u ⟨hadj, _⟩ => H.loopless.irrefl u hadj⟩ }
    have hH0_edges : H0.edgeFinset = H.edgeFinset.filter (fun e => head e ∈ V_low) := by
      ext e; rcases e with ⟨u, v⟩; simp [H0, SimpleGraph.mem_edgeFinset]
    have hH0_avg : (3 : ℝ) / 8 * d ≤ avgDegree H0 := by
      rw [avgDegree_def, Fintype.card_coe, hH0_edges,
        ← sum_card_filter_eq_card_filter_mem H.edgeFinset head V_low, Nat.cast_sum,
        le_div_iff₀ hTpos]; linarith
    have hH0_max : (H0.maxDegree : ℝ) ≤ 2 * (D : ℝ) := by
      obtain ⟨v, hv⟩ := H0.exists_maximal_degree_vertex; rw [hv]
      exact_mod_cast (show H0.degree v ≤ 2 * D by
        rw [← SimpleGraph.card_incidenceFinset_eq_degree]
        have hsub : H0.incidenceFinset v ⊆ H.edgeFinset.filter (fun e => tail e = v) ∪
            (if v ∈ V_low then H.edgeFinset.filter (fun e => head e = v) else ∅) := fun e he => by
          have he0 := H0.incidenceFinset_subset v he; rw [hH0_edges] at he0
          obtain ⟨heH, hhV⟩ := Finset.mem_filter.mp he0
          have hv' := (SimpleGraph.mem_incidenceFinset.mp he).2
          rw [(horient e heH).1, Sym2.mem_iff] at hv'
          exact hv'.elim (fun h => Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heH, h.symm⟩))
            (fun h => Finset.mem_union_right _ (by simp [h ▸ hhV, heH, h.symm]))
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2' : (if v ∈ V_low then H.edgeFinset.filter (fun e => head e = v) else ∅).card ≤
            D := by
          split_ifs with hvL
          · exact (Finset.mem_filter.mp hvL).2
          · simp
        have h3 := hout v; omega)
    obtain ⟨S', hS'ne, hS'avg, hS'ar⟩ := peel_to_almost_regular H0 (by linarith) (by linarith)
    exact lift_subgraph_from_induce (H' := H0.induce (S' : Set T)) hS'ne (fun _ _ h => h.1) hS'ar
      (by have : avgDegree G / (100 * Real.log (n : ℝ)) ≤ (3 : ℝ) / 8 * d := by
            rw [div_le_iff₀ (by positivity)]; nlinarith
          linarith)
  · push Not at hlow
    have hhigh : (5 : ℝ) / 8 * (H.edgeFinset.card : ℝ) < ∑ v ∈ V_lowᶜ, (indeg v : ℝ) := by
      have : (∑ v ∈ V_low, (indeg v : ℝ)) + ∑ v ∈ V_lowᶜ, (indeg v : ℝ) = (H.edgeFinset.card : ℝ) :=
        by rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl, ← Nat.cast_sum,
          hsum_indeg_all]
      linarith
    obtain ⟨S', H', _, hS'ne, hS'sub, hS'ar, hS'avg⟩ :=
      almostreg_of_high_indeg H h2 hTcard_le hD_pos
        (by exact_mod_cast (by linarith : (D : ℝ) < (n : ℝ))) hD_ge hD_gt_100 hd_gt_200 hn_log_lt
        tail head horient hout hhigh
    exact lift_subgraph_from_induce hS'ne hS'sub hS'ar
      ((div_le_div_of_nonneg_right hd_ge_G (by positivity)).trans hS'avg)

/-- **Lemma 2.3** (Bucić–Kwan–Pokrovskiy–Sudakov–Tran–Wagner, 2020): Every graph `G` on `n ≥ 2`
vertices contains a `6`-almost-regular subgraph `G' ⊆ G` with average degree at least
`d(G) / (100 log n)`. -/
theorem lemma_almostregsubgraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h2 : 2 ≤ Fintype.card V) :
    ∃ (S : Finset V) (G' : SimpleGraph S) (_ : DecidableRel G'.Adj),
      S.Nonempty ∧ (∀ u v : S, G'.Adj u v → G.Adj u.1 v.1) ∧
      IsKAlmostRegular G' 6 ∧
      avgDegree G / (100 * Real.log (Fintype.card V : ℝ)) ≤ avgDegree G' := by
  classical
  set n : ℕ := Fintype.card V; have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2 : (69 : ℝ) / 100 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast h2)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hreg_ar : ∀ {S : Finset V} (G' : SimpleGraph S) [DecidableRel G'.Adj] (k : ℕ),
      S.Nonempty → (∀ v : S, G'.degree v = k) →
      IsKAlmostRegular G' 6 ∧ avgDegree G' = (k : ℝ) := fun {S} G' _ k hSne hreg => by
    have : Nonempty S := hSne.to_subtype
    have hmax : G'.maxDegree = k :=
      let ⟨x, hx⟩ := G'.exists_maximal_degree_vertex; hx.trans (hreg x)
    have hmin : G'.minDegree = k :=
      let ⟨x, hx⟩ := G'.exists_minimal_degree_vertex; hx.trans (hreg x)
    refine ⟨by rw [isKAlmostRegular_iff, hmax, hmin]; linarith [Nat.cast_nonneg (α := ℝ) k], ?_⟩
    rw [avgDegree_eq_sum_degrees]; simp_rw [hreg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card S : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by rw [Fintype.card_coe S]; exact (Finset.card_pos.mpr hSne).ne')
    field_simp [hc]
  by_cases hd0 : avgDegree G = 0
  · let v₀ : V := Classical.arbitrary V; let G' := G.induce (({v₀} : Finset V) : Set V)
    have hreg0 : ∀ v : ({v₀} : Finset V), G'.degree v = 0 := fun v => by
      have hc1 : Fintype.card (({v₀} : Finset V) : Set V) = ({v₀} : Finset V).card :=
        Fintype.card_coe {v₀}
      have := G'.degree_lt_card_verts v; rw [hc1, Finset.card_singleton] at this; omega
    obtain ⟨har, havg0⟩ := hreg_ar G' 0 (Finset.singleton_nonempty v₀) hreg0
    exact ⟨{v₀}, G', inferInstance, Finset.singleton_nonempty v₀, fun _ _ h => h, har,
      by rw [hd0, havg0, Nat.cast_zero, zero_div]⟩
  have hd_pos : 0 < avgDegree G := lt_of_le_of_ne (avgDegree_nonneg G) (Ne.symm hd0)
  by_cases hsmall : avgDegree G ≤ 200 * Real.log (n : ℝ)
  · by_cases hlt2 : avgDegree G < 2
    · have he_pos : 0 < G.edgeFinset.card := by
        by_contra h0; rw [avgDegree_def, Nat.le_zero.mp (not_lt.mp h0)] at hd_pos; simp at hd_pos
      obtain ⟨e, he⟩ := Finset.card_pos.mp he_pos; rcases e with ⟨u, v⟩
      have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      let S : Finset V := {u, v}; let G' := G.induce (S : Set V)
      have hdeg1 : ∀ y : S, G'.degree y = 1 := fun y => by
        rw [card_neighborFinset_induce]
        rcases Finset.mem_insert.mp y.2 with hy | hy
        · rw [hy, show S.filter (G.Adj u) = {v} by
            ext w; simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hw, hadj⟩ => hw.elim (fun h => absurd (h ▸ hadj) (G.loopless.irrefl u)) id,
              fun h => ⟨Or.inr h, h ▸ huv⟩⟩, Finset.card_singleton]
        · rw [Finset.mem_singleton.mp hy, show S.filter (G.Adj v) = {u} by
            ext w; simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hw, hadj⟩ => hw.elim id (fun h => absurd (h ▸ hadj) (G.loopless.irrefl v)),
              fun h => ⟨Or.inl h, h ▸ huv.symm⟩⟩, Finset.card_singleton]
      obtain ⟨har, havg1⟩ := hreg_ar G' 1 ⟨u, Finset.mem_insert_self u {v}⟩ hdeg1
      exact ⟨S, G', inferInstance, ⟨u, Finset.mem_insert_self u {v}⟩, fun _ _ h => h, har,
        by rw [havg1, Nat.cast_one, div_le_iff₀ (by positivity)]; linarith⟩
    · push Not at hlt2
      have hne_edges : Fintype.card V ≤ G.edgeFinset.card := by
        rw [avgDegree_def, le_div_iff₀ hn_pos] at hlt2
        exact_mod_cast (by linarith : (n : ℝ) ≤ (G.edgeFinset.card : ℝ))
      obtain ⟨S, G', _, hSne, hsub, hreg2⟩ := exists_two_regular_subgraph G hne_edges
      obtain ⟨har, havg2⟩ := hreg_ar G' 2 hSne hreg2
      exact ⟨S, G', inferInstance, hSne, hsub, har,
        by rw [havg2, Nat.cast_ofNat, div_le_iff₀ (by positivity)]; linarith⟩
  · push Not at hsmall; exact almostreg_of_large_avgDegree G h2 hsmall

end Papers.arxiv_2306_09157

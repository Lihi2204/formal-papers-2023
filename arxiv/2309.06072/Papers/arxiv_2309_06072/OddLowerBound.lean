module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lech Duraj, Ross J. Kang, Hoang La, Jonathan Narboni, Filip Pokrývka, Clément Rambaud, and
Amadeus Reinald, "The χ-binding function of d-directional segment graphs", arXiv:2309.06072,
https://arxiv.org/abs/2309.06072v2 (published in Discrete & Computational Geometry, 2025,
https://doi.org/10.1007/s00454-025-00737-2). Original paper copyright (c) 2023-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Order.CompleteLattice.Basic
public import Papers.arxiv_2309_06072.EvenLowerBound
public import Papers.arxiv_2309_06072.UpperBound

import Mathlib.Tactic.Linarith

/-!
# Odd-$\omega$ Lower Bound and Exact $\chi$-Binding Function of $d$-DIR

This module proves the odd-$\omega$ lower bound construction via variable $(t, t+1)$-blowups along
bipartite single-slope fibers (`exists_odd_cliqueNum_dir_segment_graph`) and combines the upper and
lower bounds across both parities to establish the exact $\chi$-binding function of the class of
$d$-directional segment graphs (`isOptimalChiBindingDir`,
`sSup_chromaticNumber_dir_eq_chiBindingDir`).

## Main declarations

* `Papers.arxiv_2309_06072.exists_odd_cliqueNum_dir_segment_graph`: for every $t \ge 0$ and $d \ge
  1$, there
  exists a finite $d$-directional segment graph (realized by a variable multiset blowup of segments
  inside the unit square) with clique number $2t + 1$ and chromatic number at least $2td + 1$.
* `Papers.arxiv_2309_06072.exists_dir_segment_graph_attaining_chiBindingDir`: for every $d \ge 1$
  and
  $\omega \ge 0$, there exists a finite $d$-directional segment graph with clique number $\omega$
  and chromatic number equal to `chiBindingDir d ω`.
* `Papers.arxiv_2309_06072.isOptimalChiBindingDir`: optimality of `chiBindingDir d` among all
  $\chi$-binding
  functions for $d$-DIR (`d ≥ 1`): a function `g : ℕ → ℕ` satisfies `χ(G) ≤ g(ω(G))` for all
  finite $d$-directional segment graphs `G` if and only if `chiBindingDir d ω ≤ g ω` for all `ω`.
* `Papers.arxiv_2309_06072.sSup_chromaticNumber_dir_eq_chiBindingDir` and
  `Papers.arxiv_2309_06072.sSup_chromaticNumber_dir_le_eq_chiBindingDir`: for every $d \ge 1$ and
  $\omega \ge 0$, the supremum in `ℕ∞` of `G.chromaticNumber` over all finite $d$-directional
  segment graphs `G` with `G.cliqueNum = ω` (as well as with `G.cliqueNum ≤ ω`) equals
  `chiBindingDir d ω`.

## Source correspondence

* Section 4:
  `Papers.arxiv_2309_06072.exists_odd_cliqueNum_dir_segment_graph`.
* Section 1:
  `Papers.arxiv_2309_06072.exists_dir_segment_graph_attaining_chiBindingDir`,
  `Papers.arxiv_2309_06072.isOptimalChiBindingDir`,
  `Papers.arxiv_2309_06072.sSup_chromaticNumber_dir_eq_chiBindingDir`,
  `Papers.arxiv_2309_06072.sSup_chromaticNumber_dir_le_eq_chiBindingDir`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06072

open SimpleGraph

/-! ### Odd-$\omega$ lower bound construction -/

section OddLowerBound

/-- Auxiliary colour palette used when lifting a $k$-colouring of the variable $(t, t+1)$-blowup
to a $(t + 1)$-fold colouring of $\mathcal{C}_{t+1,d}$ with at most $k + 2d - 1$ colours:
either an original colour in `Fin k`, a paired slope-side colour `(i, side)` for `i : Fin (d - 1)`,
or the single special colour for the first side of the last slope class. -/
private abbrev AuxColor (k d : ℕ) : Type :=
  Fin k ⊕ (Fin (d - 1) × Bool) ⊕ Unit

private lemma fintype_card_auxColor (k : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    Fintype.card (AuxColor k d) = k + 2 * d - 1 := by
  simp only [AuxColor, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  omega

/-- Lower bound for odd clique numbers: for every nonnegative integer `t` and positive integer `d`,
there exists a finite multiset (indexed family) of planar segments inside the unit square with
slope number at most `d` whose intersection graph has clique number `2 * t + 1` and chromatic
number at least `2 * t * d + 1`. -/
theorem exists_odd_cliqueNum_dir_segment_graph (t : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ∃ (V : Type) (_ : Fintype V) (f : V → PlaneSegment),
      (∀ v, (f v).toSet ⊆ unitSquare.toSet) ∧
      slopeNumber f ≤ d ∧
      (segmentIntersectionGraph f).cliqueNum = 2 * t + 1 ∧
      ((2 * t * d + 1 : ℕ) : ℕ∞) ≤ (segmentIntersectionGraph f).chromaticNumber := by
  classical
  obtain ⟨C, hcf, hsl, hcol⟩ :=
    exists_triangleFree_config_tFold_lower_bound (t := t + 1) (d := d) (by omega)
  -- Index the distinct slopes of `C` into `Fin d`.
  let slopes : Finset (Option ℝ) := C.segments.image PlaneSegment.slope
  have hsl_card : slopes.card ≤ d := hsl
  let eSlopes : slopes ≃ Fin (Fintype.card slopes) := Fintype.equivFin slopes
  have hsl_fcard : Fintype.card slopes ≤ d := by
    rw [Fintype.card_coe]; exact hsl_card
  let slopeIdx : C.segments → Fin d := fun v ↦
    let sv : slopes := ⟨v.1.slope, Finset.mem_image_of_mem _ v.2⟩
    ⟨(eSlopes sv).val, (eSlopes sv).isLt.trans_le hsl_fcard⟩
  have hslopeIdx_eq : ∀ {u v : C.segments}, slopeIdx u = slopeIdx v → u.1.slope = v.1.slope := by
    intro u v h
    have hval : (eSlopes ⟨u.1.slope, Finset.mem_image_of_mem _ u.2⟩).val =
        (eSlopes ⟨v.1.slope, Finset.mem_image_of_mem _ v.2⟩).val := by
      simpa [slopeIdx] using congrArg Fin.val h
    exact Subtype.mk.inj (eSlopes.injective (Fin.ext hval))
  -- Each slope fiber `slopeIdx v = i` is a triangle-free single-slope segment graph, hence admits
  -- a bipartition `side i : {v // slopeIdx v = i} → Bool` into two independent sets.
  have hbip : ∀ i : Fin d, ∃ side : {v : C.segments // slopeIdx v = i} → Bool,
      (segmentIntersectionGraph (fun x : {v : C.segments // slopeIdx v = i} ↦ x.1.1)).IsIndepSet
        {x | side x = false} ∧
      (segmentIntersectionGraph (fun x : {v : C.segments // slopeIdx v = i} ↦ x.1.1)).IsIndepSet
        {x | side x = true} := by
    intro i
    by_cases hne : ∃ v : C.segments, slopeIdx v = i
    · obtain ⟨v₀, hv₀⟩ := hne
      have hsame : ∀ x : {v : C.segments // slopeIdx v = i}, x.1.1.slope = v₀.1.slope :=
        fun x ↦ hslopeIdx_eq (x.2.trans hv₀.symm)
      have hcf_i : (segmentIntersectionGraph
          (fun x : {v : C.segments // slopeIdx v = i} ↦ x.1.1)).CliqueFree 3 := by
        let emb : segmentIntersectionGraph
            (fun x : {v : C.segments // slopeIdx v = i} ↦ x.1.1) ↪g C.graph :=
          { toFun := Subtype.val
            inj' := Subtype.val_injective
            map_rel_iff' := by
              intro a b
              rw [SegmentConfig.graph_adj, segmentIntersectionGraph_adj]
              exact ⟨fun ⟨h, hi⟩ ↦ ⟨fun hab ↦ h (congrArg Subtype.val hab), hi⟩,
                fun ⟨h, hi⟩ ↦ ⟨fun hab ↦ h (Subtype.ext hab), hi⟩⟩ }
        exact hcf.comap ⟨emb.toCopy⟩
      exact exists_bipartition_of_same_slope_of_cliqueFree_three hsame hcf_i
    · refine ⟨fun _ ↦ false, ?_, ?_⟩ <;>
        (intro x _ _ _ _ _; exfalso; exact hne ⟨x.1, x.2⟩)
  let sideFn : ∀ i : Fin d, {v : C.segments // slopeIdx v = i} → Bool := fun i ↦ (hbip i).choose
  have hsideFn_spec : ∀ i : Fin d,
      (segmentIntersectionGraph (fun x : {v : C.segments // slopeIdx v = i} ↦ x.1.1)).IsIndepSet
        {x | sideFn i x = false} ∧
      (segmentIntersectionGraph (fun x : {v : C.segments // slopeIdx v = i} ↦ x.1.1)).IsIndepSet
        {x | sideFn i x = true} := fun i ↦ (hbip i).choose_spec
  let vSide : C.segments → Bool := fun v ↦ sideFn (slopeIdx v) ⟨v, rfl⟩
  have hind_fiber : ∀ {u v : C.segments}, C.graph.Adj u v →
      slopeIdx u = slopeIdx v → vSide u = vSide v → False := by
    intro u v huv hsi hvs
    set i := slopeIdx u
    have hv_i : slopeIdx v = i := hsi.symm
    let u' : {w : C.segments // slopeIdx w = i} := ⟨u, rfl⟩
    let v' : {w : C.segments // slopeIdx w = i} := ⟨v, hv_i⟩
    have hadj' : (segmentIntersectionGraph
        (fun x : {w : C.segments // slopeIdx w = i} ↦ x.1.1)).Adj u' v' := by
      rw [segmentIntersectionGraph_adj]
      exact ⟨fun h ↦ huv.ne (congrArg Subtype.val h), huv.2⟩
    have hvs' : sideFn i u' = sideFn i v' := by
      have hcongr : ∀ (j₁ j₂ : Fin d) (hj : j₁ = j₂) (h₁ : slopeIdx v = j₁)
          (h₂ : slopeIdx v = j₂), sideFn j₁ ⟨v, h₁⟩ = sideFn j₂ ⟨v, h₂⟩ := by
        intro j₁ j₂ hj h₁ h₂; subst hj; rfl
      exact hvs.trans (hcongr (slopeIdx v) i hv_i rfl hv_i)
    cases hsu : sideFn i u' with
    | false =>
      exact (hsideFn_spec i).1 (by simp [hsu]) (by simp [← hvs', hsu]) hadj'.ne hadj'
    | true =>
      exact (hsideFn_spec i).2 (by simp [hsu]) (by simp [← hvs', hsu]) hadj'.ne hadj'
  -- Multiplicity function: `t + 1` on `(slopeIdx v = d - 1 ∧ vSide v = true)`, and `t` otherwise.
  let isBig : C.segments → Prop := fun v ↦ (slopeIdx v).val = d - 1 ∧ vSide v = true
  let mult : C.segments → ℕ := fun v ↦ if isBig v then t + 1 else t
  have hmult_le : ∀ v, mult v ≤ t + 1 := fun v ↦ by
    dsimp only [mult]; split_ifs <;> omega
  have hind_big : C.graph.IsIndepSet {v | mult v = t + 1} := by
    intro u hu v hv huv hadj
    simp only [Set.mem_ofPred_eq, mult] at hu hv
    have hub : isBig u := by by_contra h; simp [h] at hu
    have hvb : isBig v := by by_contra h; simp [h] at hv
    exact hind_fiber hadj (Fin.ext (hub.1.trans hvb.1.symm)) (hub.2.trans hvb.2.symm)
  let V := Σ v : C.segments, Fin (mult v)
  let f : V → PlaneSegment := fun x ↦ x.1.1
  have hGeq : segmentIntersectionGraph f = varBlowup C.graph mult := by
    ext ⟨u, i⟩ ⟨v, j⟩
    simp only [segmentIntersectionGraph_adj, varBlowup_adj, f, SegmentConfig.graph_adj]
    constructor
    · rintro ⟨hne, hinter⟩
      refine ⟨hne, ?_⟩
      by_cases huv : u = v
      · exact Or.inl huv
      · exact Or.inr ⟨huv, hinter⟩
    · rintro ⟨hne, huv | ⟨_, hinter⟩⟩
      · subst huv
        exact ⟨hne, by simpa using u.1.nonempty_toSet⟩
      · exact ⟨hne, hinter⟩
  -- Lower bound on chromatic number via auxiliary `(t + 1)`-fold colouring with `k + 2d - 1`
  -- colours.
  have hnot_col : ∀ k : ℕ, (varBlowup C.graph mult).Colorable k → 2 * t * d + 1 ≤ k := by
    intro k ⟨φ⟩
    let ψFun : C.segments → Finset (AuxColor k d) := fun v ↦
      let base : Finset (AuxColor k d) :=
        (Finset.univ : Finset (Fin (mult v))).image fun j ↦ Sum.inl (φ ⟨v, j⟩)
      if hb : isBig v then base
      else if hlast : (slopeIdx v).val = d - 1 then
        insert (Sum.inr (Sum.inr ())) base
      else
        insert (Sum.inr (Sum.inl (⟨(slopeIdx v).val, by
          have := (slopeIdx v).isLt; omega⟩, vSide v))) base
    have hbase_card : ∀ v : C.segments,
        ((Finset.univ : Finset (Fin (mult v))).image fun j ↦
          (Sum.inl (φ ⟨v, j⟩) : AuxColor k d)).card = mult v := by
      intro v
      rw [Finset.card_image_of_injective]
      · simp
      · intro j₁ j₂ heq
        have hφeq : φ ⟨v, j₁⟩ = φ ⟨v, j₂⟩ := Sum.inl.inj heq
        by_contra hne
        exact φ.valid (show (varBlowup C.graph mult).Adj ⟨v, j₁⟩ ⟨v, j₂⟩ from
          ⟨fun h ↦ hne (Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq), Or.inl rfl⟩) hφeq
    have hψ_card : ∀ v : C.segments, (ψFun v).card = t + 1 := by
      intro v
      dsimp only [ψFun]
      by_cases hb : isBig v
      · simp [hb, hbase_card, mult]
      · simp only [hb, ↓reduceDIte]
        have hm_eq : mult v = t := by simp [mult, hb]
        by_cases hlast : (slopeIdx v).val = d - 1
        · simp only [hlast, ↓reduceDIte]
          rw [Finset.card_insert_of_notMem]
          · rw [hbase_card, hm_eq]
          · simp
        · simp only [hlast, ↓reduceDIte]
          rw [Finset.card_insert_of_notMem]
          · rw [hbase_card, hm_eq]
          · simp
    have hψ_disj : ∀ ⦃u v : C.segments⦄, C.graph.Adj u v → Disjoint (ψFun u) (ψFun v) := by
      intro u v huv
      rw [Finset.disjoint_left]
      intro c hcu hcv
      have hmem_iff : ∀ (w : C.segments) (x : AuxColor k d), x ∈ ψFun w ↔
          (∃ j : Fin (mult w), Sum.inl (φ ⟨w, j⟩) = x) ∨
          (¬ isBig w ∧ (slopeIdx w).val = d - 1 ∧ x = Sum.inr (Sum.inr ())) ∨
          (∃ hlt : (slopeIdx w).val < d - 1, ¬ isBig w ∧
            x = Sum.inr (Sum.inl (⟨(slopeIdx w).val, hlt⟩, vSide w))) := by
        intro w x
        dsimp only [ψFun]
        by_cases hb : isBig w
        · rw [dite_eq_left hb]
          simp only [Finset.mem_image, Finset.mem_univ, true_and, hb, not_true_eq_false,
            false_and, exists_false, or_false]
        · by_cases hlast : (slopeIdx w).val = d - 1
          · rw [dite_eq_right hb, dite_eq_left hlast]
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro (rfl | h)
              · exact Or.inr (Or.inl ⟨hb, hlast, rfl⟩)
              · exact Or.inl h
            · rintro (h | ⟨_, _, rfl⟩ | ⟨hlt, _, _⟩)
              · exact Or.inr h
              · exact Or.inl rfl
              · omega
          · have hlt : (slopeIdx w).val < d - 1 := by have := (slopeIdx w).isLt; omega
            rw [dite_eq_right hb, dite_eq_right hlast]
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro (rfl | h)
              · exact Or.inr (Or.inr ⟨hlt, hb, rfl⟩)
              · exact Or.inl h
            · rintro (h | ⟨_, heq, _⟩ | ⟨_, _, rfl⟩)
              · exact Or.inr h
              · exact (hlast heq).elim
              · exact Or.inl rfl
      have hcv' := (hmem_iff v c).mp hcv
      rcases (hmem_iff u c).mp hcu with ⟨ju, rfl⟩ | ⟨hub, hul, rfl⟩ | ⟨hult, _, rfl⟩ <;>
        rcases hcv' with ⟨jv, hjv⟩ | ⟨hvb, hvl, h2⟩ | ⟨hvlt, _, h3⟩
      · have hφeq : φ ⟨u, ju⟩ = φ ⟨v, jv⟩ := (Sum.inl.inj hjv).symm
        exact φ.valid (show (varBlowup C.graph mult).Adj ⟨u, ju⟩ ⟨v, jv⟩ from
          ⟨fun h ↦ huv.ne (congrArg Sigma.fst h), Or.inr huv⟩) hφeq
      · cases h2
      · cases h3
      · cases hjv
      · have hsu : vSide u = false := by
          cases h : vSide u with
          | false => rfl
          | true => exact (hub ⟨hul, h⟩).elim
        have hsv : vSide v = false := by
          cases h : vSide v with
          | false => rfl
          | true => exact (hvb ⟨hvl, h⟩).elim
        exact hind_fiber huv (Fin.ext (hul.trans hvl.symm)) (hsu.trans hsv.symm)
      · cases h3
      · cases hjv
      · cases h2
      · have heq_pair := Sum.inl.inj (Sum.inr.inj h3)
        have hsi : slopeIdx u = slopeIdx v :=
          Fin.ext (congrArg (fun p : Fin (d - 1) × Bool ↦ p.1.val) heq_pair)
        have hvs : vSide u = vSide v := congrArg Prod.snd heq_pair
        exact hind_fiber huv hsi hvs
    let ψ : TFoldColoring C.graph (t + 1) (AuxColor k d) := ⟨ψFun, hψ_card, hψ_disj⟩
    obtain ⟨P, _, hPcard⟩ := hcol ψ
    have hcard_le : (ψ.colorsOn (C.hittingSub P)).card ≤ k + 2 * d - 1 :=
      (ψ.card_colorsOn_le_fintype_card (C.hittingSub P)).trans (fintype_card_auxColor k hd).le
    have : 2 * (t + 1) * d = 2 * t * d + 2 * d := by ring
    omega
  have hchi : ((2 * t * d + 1 : ℕ) : ℕ∞) ≤ (segmentIntersectionGraph f).chromaticNumber := by
    rw [le_chromaticNumber_iff_colorable]
    intro k hk
    rw [hGeq] at hk
    exact hnot_col k hk
  have hω_le : (segmentIntersectionGraph f).cliqueNum ≤ 2 * t + 1 := by
    rw [hGeq]
    exact cliqueNum_varBlowup_le_of_cliqueFree_three hcf hmult_le hind_big
  -- Since `χ(G) ≤ d * (ω(G) - 1) + 1` for odd `ω` and `χ(G) ≤ d * ω(G)` for even `ω`, having
  -- `χ(G) ≥ 2 * t * d + 1` and `ω(G) ≤ 2 * t + 1` forces `ω(G) = 2 * t + 1`!
  have hsl_f : slopeNumber f ≤ d := by
    have hsub : Finset.univ.image (fun x : V ↦ (f x).slope) ⊆ slopes := by
      intro s hs
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_image_of_mem _ x.1.2
    exact (Finset.card_le_card hsub).trans hsl_card
  have hdir_f : IsDirectionalSegmentGraph d (segmentIntersectionGraph f) :=
    isDirectionalSegmentGraph_iff_fintype.mpr ⟨f, hsl_f, rfl⟩
  have hω_ge : 2 * t + 1 ≤ (segmentIntersectionGraph f).cliqueNum := by
    by_contra hlt
    have hle_2t : (segmentIntersectionGraph f).cliqueNum ≤ 2 * t := by omega
    have hcol_2td : (segmentIntersectionGraph f).Colorable (d * (2 * t)) :=
      (colorable_mul_cliqueNum_of_isDirectionalSegmentGraph hdir_f).mono
        (Nat.mul_le_mul_left d hle_2t)
    have hge := hnot_col (d * (2 * t)) (hGeq ▸ hcol_2td)
    have : d * (2 * t) = 2 * t * d := by ring
    omega
  exact ⟨V, inferInstance, f, fun x ↦ C.segments_subset x.1.1 x.1.2,
    hsl_f, le_antisymm hω_le hω_ge, hchi⟩

end OddLowerBound

/-! ### Exact $\chi$-binding function of $d$-DIR (Main Theorem) -/

section MainTheorem

/-- For every positive integer `d` and every nonnegative integer `ω`, there exists a finite
$d$-directional segment graph (realized inside the unit square) with clique number `ω` and
chromatic number equal to `chiBindingDir d ω`. -/
theorem exists_dir_segment_graph_attaining_chiBindingDir {d : ℕ} (hd : 1 ≤ d) (ω : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      IsDirectionalSegmentGraph d G ∧
      G.cliqueNum = ω ∧
      G.chromaticNumber = (chiBindingDir d ω : ℕ∞) := by
  rcases Nat.even_or_odd ω with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · cases t with
    | zero =>
      refine ⟨Empty, inferInstance, segmentIntersectionGraph Empty.elim,
        ⟨Empty.elim, ∅, by simp, fun v ↦ v.elim, rfl⟩, ?_, ?_⟩
      · simp
      · simp
    | succ t' =>
      have h2t : t' + 1 + (t' + 1) = 2 * (t' + 1) := by ring
      rw [h2t]
      obtain ⟨V, hfin, f, _, hsl, hω, hchi_ge⟩ :=
        exists_even_cliqueNum_dir_segment_graph (t := t' + 1) (d := d) (by omega) hd
      have hdir : IsDirectionalSegmentGraph d (segmentIntersectionGraph f) :=
        isDirectionalSegmentGraph_iff_fintype.mpr ⟨f, hsl, rfl⟩
      have hchi_le := chromaticNumber_le_chiBindingDir_of_isDirectionalSegmentGraph hdir
      rw [hω] at hchi_le
      have hev : Even (2 * (t' + 1)) := ⟨t' + 1, by ring⟩
      have hbd : chiBindingDir d (2 * (t' + 1)) = 2 * (t' + 1) * d := by
        rw [chiBindingDir_even hev]; ring
      refine ⟨V, hfin, segmentIntersectionGraph f, hdir, hω, le_antisymm hchi_le ?_⟩
      rwa [hbd]
  · obtain ⟨V, hfin, f, _, hsl, hω, hchi_ge⟩ := exists_odd_cliqueNum_dir_segment_graph t hd
    have hdir : IsDirectionalSegmentGraph d (segmentIntersectionGraph f) :=
      isDirectionalSegmentGraph_iff_fintype.mpr ⟨f, hsl, rfl⟩
    have hchi_le := chromaticNumber_le_chiBindingDir_of_isDirectionalSegmentGraph hdir
    rw [hω] at hchi_le
    have hodd : Odd (2 * t + 1) := ⟨t, rfl⟩
    have hbd : chiBindingDir d (2 * t + 1) = 2 * t * d + 1 := by
      rw [chiBindingDir_odd hodd]
      have : 2 * t + 1 - 1 = 2 * t := by omega
      rw [this]; ring
    refine ⟨V, hfin, segmentIntersectionGraph f, hdir, hω, le_antisymm hchi_le ?_⟩
    rwa [hbd]

/-- Exact characterization of all $\chi$-binding functions of $d$-DIR (`d ≥ 1`): a function
`g : ℕ → ℕ` upper-bounds the chromatic number in terms of the clique number across all finite
$d$-directional segment graphs if and only if `chiBindingDir d ω ≤ g ω` for every `ω : ℕ`. -/
theorem isOptimalChiBindingDir {d : ℕ} (hd : 1 ≤ d) (g : ℕ → ℕ) :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      IsDirectionalSegmentGraph d G → G.chromaticNumber ≤ (g G.cliqueNum : ℕ∞)) ↔
    ∀ ω : ℕ, chiBindingDir d ω ≤ g ω := by
  constructor
  · intro hg ω
    obtain ⟨V, hfin, G, hdir, hω, hchi⟩ := exists_dir_segment_graph_attaining_chiBindingDir hd ω
    have hle := hg V G hdir
    rw [hω, hchi] at hle
    exact_mod_cast hle
  · intro hg V _ G hdir
    exact (chromaticNumber_le_chiBindingDir_of_isDirectionalSegmentGraph hdir).trans
      (by exact_mod_cast hg G.cliqueNum)

lemma chiBindingDir_mono {d : ℕ} (hd : 1 ≤ d) : Monotone (chiBindingDir d) := by
  intro a b hab
  rcases Nat.even_or_odd a with ⟨ta, rfl⟩ | ⟨ta, rfl⟩ <;>
    rcases Nat.even_or_odd b with ⟨tb, rfl⟩ | ⟨tb, rfl⟩
  · rw [chiBindingDir_even ⟨ta, rfl⟩, chiBindingDir_even ⟨tb, rfl⟩]
    exact Nat.mul_le_mul_left d hab
  · rw [chiBindingDir_even ⟨ta, rfl⟩, chiBindingDir_odd ⟨tb, rfl⟩]
    have hle : ta + ta ≤ 2 * tb := by omega
    have hsub : 2 * tb + 1 - 1 = 2 * tb := by omega
    rw [hsub]
    calc d * (ta + ta) ≤ d * (2 * tb) := Nat.mul_le_mul_left d hle
      _ ≤ d * (2 * tb) + 1 := Nat.le_succ _
  · rw [chiBindingDir_odd ⟨ta, rfl⟩, chiBindingDir_even ⟨tb, rfl⟩]
    have hsub : 2 * ta + 1 - 1 = 2 * ta := by omega
    rw [hsub]
    have hle1 : 2 * ta + 1 ≤ tb + tb := hab
    calc d * (2 * ta) + 1 ≤ d * (2 * ta) + d := Nat.add_le_add_left hd _
      _ = d * (2 * ta + 1) := by ring
      _ ≤ d * (tb + tb) := Nat.mul_le_mul_left d hle1
  · rw [chiBindingDir_odd ⟨ta, rfl⟩, chiBindingDir_odd ⟨tb, rfl⟩]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left d (Nat.sub_le_sub_right hab 1)) 1

/-- For every positive integer `d` and every `ω : ℕ`, the supremum of `G.chromaticNumber` over all
finite $d$-directional segment graphs `G` with `G.cliqueNum = ω` equals `chiBindingDir d ω`. -/
theorem sSup_chromaticNumber_dir_eq_chiBindingDir {d : ℕ} (hd : 1 ≤ d) (ω : ℕ) :
    sSup {c : ℕ∞ | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      IsDirectionalSegmentGraph d G ∧ G.cliqueNum = ω ∧ G.chromaticNumber = c} =
    (chiBindingDir d ω : ℕ∞) := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro c ⟨V, _, G, hdir, rfl, rfl⟩
    exact chromaticNumber_le_chiBindingDir_of_isDirectionalSegmentGraph hdir
  · obtain ⟨V, hfin, G, hdir, hω, hchi⟩ := exists_dir_segment_graph_attaining_chiBindingDir hd ω
    exact le_sSup ⟨V, hfin, G, hdir, hω, hchi⟩

/-- For every positive integer `d` and every `ω : ℕ`, the supremum of `G.chromaticNumber` over all
finite $d$-directional segment graphs `G` with `G.cliqueNum ≤ ω` equals `chiBindingDir d ω`. -/
theorem sSup_chromaticNumber_dir_le_eq_chiBindingDir {d : ℕ} (hd : 1 ≤ d) (ω : ℕ) :
    sSup {c : ℕ∞ | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      IsDirectionalSegmentGraph d G ∧ G.cliqueNum ≤ ω ∧ G.chromaticNumber = c} =
    (chiBindingDir d ω : ℕ∞) := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro c ⟨V, _, G, hdir, hle, rfl⟩
    exact (chromaticNumber_le_chiBindingDir_of_isDirectionalSegmentGraph hdir).trans
      (by exact_mod_cast chiBindingDir_mono hd hle)
  · obtain ⟨V, hfin, G, hdir, hω, hchi⟩ := exists_dir_segment_graph_attaining_chiBindingDir hd ω
    exact le_sSup ⟨V, hfin, G, hdir, hω.le, hchi⟩

end MainTheorem

end Papers.arxiv_2309_06072

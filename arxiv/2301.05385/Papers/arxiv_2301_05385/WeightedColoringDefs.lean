module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Weighted Domination and Colouring in Random Graphs", arXiv:2301.05385 (v1),
https://arxiv.org/abs/2301.05385. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree

/-!
# Proper Weighted Colourings and the Weighted Colouring Number

This module defines proper `w`-weighted colourings, the weighted colouring span, and the weighted
colouring number `χ_w(G)` from Section 3 (Definition 1, Eqs. (3.20)–(3.21), lines 501–512) of
Ghurumuruhan Ganesan, *Weighted Domination and Colouring in Random Graphs* (`arXiv:2301.05385v1`),
and establishes their core properties and comparison with the ordinary chromatic number `χ(G)`:

- `SimpleGraph.IsProperWeightedColoring`, `SimpleGraph.isProperWeightedColoring_def`,
  `SimpleGraph.isProperWeightedColoring_iff`, `SimpleGraph.IsProperWeightedColoring.one_le`,
  `SimpleGraph.IsProperWeightedColoring.weight_le_abs_sub`,
  `SimpleGraph.IsProperWeightedColoring.mono_weight`,
  `SimpleGraph.IsProperWeightedColoring.anti_graph`,
  `SimpleGraph.isProperWeightedColoring_bot_iff`
- `SimpleGraph.weightedColoringSpan`, `SimpleGraph.weightedColoringSpan_def`,
  `SimpleGraph.weightedColoringSpan_le_iff`, `SimpleGraph.natAbs_sub_le_weightedColoringSpan`,
  `SimpleGraph.weightedColoringSpan_le_of_range`, `SimpleGraph.weightedColoringSpan_bot`,
  `SimpleGraph.weightedColoringSpan_eq_zero_of_edgeFinset_empty`
- `SimpleGraph.weightedColoringNumber`, `SimpleGraph.weightedColoringNumber_def`,
  `SimpleGraph.exists_isProperWeightedColoring`, `SimpleGraph.weightedColoringNumber_le_iff`,
  `SimpleGraph.weightedColoringNumber_le_of_isProperWeightedColoring`,
  `SimpleGraph.exists_isProperWeightedColoring_eq_weightedColoringNumber`,
  `SimpleGraph.weightedColoringNumber_mono_weight`,
  `SimpleGraph.weightedColoringNumber_eq_zero_of_edgeFinset_empty`,
  `SimpleGraph.weightedColoringNumber_bot`
- `SimpleGraph.chromaticNumber_toNat_le_weightedColoringNumber_add_one`,
  `SimpleGraph.chromaticNumber_sub_one_le_weightedColoringNumber`,
  `SimpleGraph.weightedColoringNumber_le_mul_chromaticNumber_sub_one`,
  `SimpleGraph.weightedColoringNumber_const_one`,
  `SimpleGraph.weightedColoringNumber_const_one_add_one`,
  `SimpleGraph.weightedColoringNumber_top_fin_two_const_one`

## Source correspondence

Corresponds to Section 3, Definition 1 (Eqs. (3.20)–(3.21), lines 501–512) of `main.tex`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2301_05385

namespace SimpleGraph

open _root_.SimpleGraph

section WeightedColoringDefs

variable {V : Type*}

/-- A positive-integer vertex labelling `f : V → ℕ` (`∀ v, 1 ≤ f v`) is a *proper `w`-weighted
colouring* of `G` if `w s(u, v) ≤ |f u - f v|` holds along every edge `G.Adj u v`. -/
@[expose, nolint defsWithUnderscore]
def IsProperWeightedColoring (G : SimpleGraph V) (w : Sym2 V → ℝ) (f : V → ℕ) : Prop :=
  (∀ v, 1 ≤ f v) ∧ ∀ ⦃u v : V⦄, G.Adj u v → w s(u, v) ≤ |(f u : ℝ) - (f v : ℝ)|

/-- Definitional expansion of `SimpleGraph.IsProperWeightedColoring`. -/
theorem isProperWeightedColoring_def (G : SimpleGraph V) (w : Sym2 V → ℝ) (f : V → ℕ) :
    IsProperWeightedColoring G w f =
      ((∀ v, 1 ≤ f v) ∧ ∀ ⦃u v : V⦄, G.Adj u v → w s(u, v) ≤ |(f u : ℝ) - (f v : ℝ)|) := rfl

@[simp, grind =]
theorem isProperWeightedColoring_iff {G : SimpleGraph V} {w : Sym2 V → ℝ} {f : V → ℕ} :
    IsProperWeightedColoring G w f ↔
      (∀ v, 1 ≤ f v) ∧ ∀ ⦃u v : V⦄, G.Adj u v → w s(u, v) ≤ |(f u : ℝ) - (f v : ℝ)| :=
  Iff.rfl

/-- Every vertex label in a proper weighted colouring is at least `1`. -/
theorem IsProperWeightedColoring.one_le {G : SimpleGraph V} {w : Sym2 V → ℝ} {f : V → ℕ}
    (hf : IsProperWeightedColoring G w f) (v : V) : 1 ≤ f v :=
  hf.1 v

/-- Along any edge `G.Adj u v`, a proper `w`-weighted colouring separates labels by at least
`w s(u, v)`. -/
theorem IsProperWeightedColoring.weight_le_abs_sub {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {f : V → ℕ} (hf : IsProperWeightedColoring G w f) {u v : V} (hadj : G.Adj u v) :
    w s(u, v) ≤ |(f u : ℝ) - (f v : ℝ)| :=
  hf.2 hadj

/-- Decreasing edge weights preserves `SimpleGraph.IsProperWeightedColoring`. -/
theorem IsProperWeightedColoring.mono_weight {G : SimpleGraph V} {w₁ w₂ : Sym2 V → ℝ}
    {f : V → ℕ} (hf : IsProperWeightedColoring G w₂ f)
    (hw : ∀ e ∈ G.edgeSet, w₁ e ≤ w₂ e) : IsProperWeightedColoring G w₁ f :=
  ⟨hf.1, fun _ _ hadj ↦ (hw _ hadj).trans (hf.2 hadj)⟩

/-- Passing to a spanning subgraph preserves `SimpleGraph.IsProperWeightedColoring`. -/
theorem IsProperWeightedColoring.anti_graph {H G : SimpleGraph V} {w : Sym2 V → ℝ} {f : V → ℕ}
    (hf : IsProperWeightedColoring G w f) (hHG : H ≤ G) : IsProperWeightedColoring H w f :=
  ⟨hf.1, fun _ _ hadj ↦ hf.2 (hHG hadj)⟩

/-- On the edgeless graph `⊥`, a vertex labelling `f` is a proper `w`-weighted colouring if and
only if every vertex label is at least `1`. -/
theorem isProperWeightedColoring_bot_iff {w : Sym2 V → ℝ} {f : V → ℕ} :
    IsProperWeightedColoring (⊥ : SimpleGraph V) w f ↔ ∀ v, 1 ≤ f v := by
  simp

/-- The maximum absolute endpoint label difference `max_{e ∈ E(G)} |f u - f v|` of a vertex
labelling `f : V → ℕ` across all edges of a finite simple graph `G` (`0` if `G` has no edges). -/
@[expose, nolint defsWithUnderscore]
noncomputable def weightedColoringSpan [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℕ) : ℕ :=
  G.edgeFinset.sup (Sym2.lift
    ⟨fun u v ↦ Int.natAbs ((f u : ℤ) - (f v : ℤ)),
      fun _ _ ↦ by dsimp only; rw [← Int.natAbs_neg, neg_sub]⟩)

/-- Definitional expansion of `SimpleGraph.weightedColoringSpan`. -/
theorem weightedColoringSpan_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℕ) :
    weightedColoringSpan G f =
      G.edgeFinset.sup (Sym2.lift
        ⟨fun u v ↦ Int.natAbs ((f u : ℤ) - (f v : ℤ)),
          fun _ _ ↦ by dsimp only; rw [← Int.natAbs_neg, neg_sub]⟩) := rfl

/-- Upper-bound characterization of `SimpleGraph.weightedColoringSpan`: it is at most `k` iff every
adjacent pair has label difference at most `k`. -/
@[simp]
theorem weightedColoringSpan_le_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V → ℕ} {k : ℕ} :
    weightedColoringSpan G f ≤ k ↔
      ∀ ⦃u v : V⦄, G.Adj u v → Int.natAbs ((f u : ℤ) - (f v : ℤ)) ≤ k := by
  rw [weightedColoringSpan_def, Finset.sup_le_iff]
  constructor
  · intro h u v hadj
    exact h s(u, v) (G.mem_edgeFinset.mpr hadj)
  · intro h e he
    induction e using Sym2.ind with
    | _ u v => exact h (G.mem_edgeFinset.mp he)

/-- Every edge's endpoint difference is bounded above by `G.weightedColoringSpan f`. -/
theorem natAbs_sub_le_weightedColoringSpan [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (f : V → ℕ) {u v : V} (hadj : G.Adj u v) :
    Int.natAbs ((f u : ℤ) - (f v : ℤ)) ≤ weightedColoringSpan G f :=
  weightedColoringSpan_le_iff.mp le_rfl hadj

/-- If every vertex label of `f` lies in `[a, b]`, then `G.weightedColoringSpan f ≤ b - a`. -/
theorem weightedColoringSpan_le_of_range [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {f : V → ℕ} {a b : ℕ} (hf : ∀ v, a ≤ f v ∧ f v ≤ b) :
    weightedColoringSpan G f ≤ b - a := by
  rw [weightedColoringSpan_le_iff]
  intro u v _
  have hu := hf u
  have hv := hf v
  omega

/-- On the edgeless graph `⊥`, `weightedColoringSpan` is `0`. -/
@[simp]
theorem weightedColoringSpan_bot [Fintype V] (f : V → ℕ) :
    weightedColoringSpan (⊥ : SimpleGraph V) f = 0 := by
  simp [weightedColoringSpan_def]

/-- Whenever `G.edgeFinset = ∅`, `G.weightedColoringSpan f = 0`. -/
theorem weightedColoringSpan_eq_zero_of_edgeFinset_empty [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.edgeFinset = ∅) (f : V → ℕ) :
    weightedColoringSpan G f = 0 := by
  simp [weightedColoringSpan_def, h]

/-- The *weighted colouring number* `χ_w(G)` of a finite simple graph `G` with edge weights
`w : Sym2 V → ℝ`, defined as the minimum of `G.weightedColoringSpan f` over all proper `w`-weighted
colourings `f : V → ℕ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def weightedColoringNumber [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) : ℕ :=
  sInf {k : ℕ | ∃ f : V → ℕ, IsProperWeightedColoring G w f ∧ weightedColoringSpan G f ≤ k}

/-- Definitional expansion of `SimpleGraph.weightedColoringNumber`. -/
theorem weightedColoringNumber_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) :
    weightedColoringNumber G w =
      sInf {k : ℕ | ∃ f : V → ℕ,
        IsProperWeightedColoring G w f ∧ weightedColoringSpan G f ≤ k} :=
  rfl

private lemma abs_sub_natCast_eq_natAbs (a b : ℕ) :
    |(a : ℝ) - (b : ℝ)| = (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℝ) := by
  have hcast : (a : ℝ) - (b : ℝ) = (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- Every simple graph `G` on a finite vertex type admits a proper `w`-weighted colouring for any
edge-weight function `w : Sym2 V → ℝ`. -/
theorem exists_isProperWeightedColoring [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    ∃ f : V → ℕ, IsProperWeightedColoring G w f := by
  cases nonempty_fintype V
  let M : ℕ := (Finset.univ : Finset (V × V)).sup (fun p ↦ Nat.ceil (w s(p.1, p.2))) + 1
  let e := Fintype.equivFin V
  refine ⟨fun v ↦ M * ((e v).val + 1), fun v ↦ ?_, fun u v hadj ↦ ?_⟩
  · exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  · have hne : (e u).val ≠ (e v).val := fun h ↦ hadj.ne (e.injective (Fin.ext h))
    have hdiff_ge : 1 ≤ Int.natAbs (((e u).val : ℤ) - ((e v).val : ℤ)) := by omega
    have hM_ge : Nat.ceil (w s(u, v)) ≤ M :=
      (Finset.le_sup (f := fun p : V × V ↦ Nat.ceil (w s(p.1, p.2)))
        (Finset.mem_univ (u, v))).trans (Nat.le_succ _)
    have hmul : Nat.ceil (w s(u, v)) ≤
        Int.natAbs ((M * ((e u).val + 1) : ℤ) - (M * ((e v).val + 1) : ℤ)) := by
      have heq : (M * ((e u).val + 1) : ℤ) - (M * ((e v).val + 1) : ℤ) =
          (M : ℤ) * (((e u).val : ℤ) - ((e v).val : ℤ)) := by ring
      rw [heq, Int.natAbs_mul, Int.natAbs_natCast]
      exact hM_ge.trans (Nat.le_mul_of_pos_right M hdiff_ge)
    calc w s(u, v) ≤ (Nat.ceil (w s(u, v)) : ℝ) := Nat.le_ceil _
      _ ≤ (Int.natAbs ((M * ((e u).val + 1) : ℤ) - (M * ((e v).val + 1) : ℤ)) : ℝ) :=
          Nat.cast_le.mpr hmul
      _ = |(↑(M * ((e u).val + 1)) : ℝ) - (↑(M * ((e v).val + 1)) : ℝ)| :=
          (abs_sub_natCast_eq_natAbs _ _).symm

/-- Upper-bound characterization of `SimpleGraph.weightedColoringNumber`: `χ_w(G) ≤ k` holds if and
only if `G` admits a proper `w`-weighted colouring of span at most `k`. -/
theorem weightedColoringNumber_le_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (k : ℕ) :
    weightedColoringNumber G w ≤ k ↔
      ∃ f : V → ℕ, IsProperWeightedColoring G w f ∧ weightedColoringSpan G f ≤ k := by
  rw [weightedColoringNumber_def]
  refine ⟨fun hle ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  obtain ⟨f₀, hf₀⟩ := exists_isProperWeightedColoring G w
  obtain ⟨f, hf, hspan⟩ := Nat.sInf_mem
    (s := {m : ℕ | ∃ f : V → ℕ, IsProperWeightedColoring G w f ∧ weightedColoringSpan G f ≤ m})
    ⟨weightedColoringSpan G f₀, f₀, hf₀, le_rfl⟩
  exact ⟨f, hf, hspan.trans hle⟩

/-- Any proper `w`-weighted colouring `f` bounds `G.weightedColoringNumber w` by its span. -/
theorem weightedColoringNumber_le_of_isProperWeightedColoring [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} {f : V → ℕ} (hf : IsProperWeightedColoring G w f) :
    weightedColoringNumber G w ≤ weightedColoringSpan G f :=
  (weightedColoringNumber_le_iff G w _).mpr ⟨f, hf, le_rfl⟩

/-- Attainment of `SimpleGraph.weightedColoringNumber`: every finite simple graph `G` admits an
optimal proper `w`-weighted colouring whose span equals `G.weightedColoringNumber w`. -/
theorem exists_isProperWeightedColoring_eq_weightedColoringNumber [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    ∃ f : V → ℕ, IsProperWeightedColoring G w f ∧
      weightedColoringSpan G f = weightedColoringNumber G w := by
  obtain ⟨f, hf, hle⟩ := (weightedColoringNumber_le_iff G w (weightedColoringNumber G w)).mp le_rfl
  exact ⟨f, hf, le_antisymm hle (weightedColoringNumber_le_of_isProperWeightedColoring hf)⟩

/-- Monotonicity of `SimpleGraph.weightedColoringNumber` in the edge-weight function `w`. -/
theorem weightedColoringNumber_mono_weight [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {w₁ w₂ : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, w₁ e ≤ w₂ e) :
    weightedColoringNumber G w₁ ≤ weightedColoringNumber G w₂ := by
  obtain ⟨f, hf, hspan⟩ := exists_isProperWeightedColoring_eq_weightedColoringNumber G w₂
  exact hspan ▸ weightedColoringNumber_le_of_isProperWeightedColoring (hf.mono_weight hw)

/-- Whenever `G` has no edges (`G.edgeFinset = ∅`), `G.weightedColoringNumber w = 0`. -/
theorem weightedColoringNumber_eq_zero_of_edgeFinset_empty [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.edgeFinset = ∅) (w : Sym2 V → ℝ) :
    weightedColoringNumber G w = 0 := by
  refine Nat.eq_zero_of_le_zero ((weightedColoringNumber_le_iff G w 0).mpr ⟨fun _ ↦ 1, ?_, ?_⟩)
  · refine ⟨fun _ ↦ le_rfl, fun u v hadj ↦ ?_⟩
    have hmem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
    simp [h] at hmem
  · simp [weightedColoringSpan_eq_zero_of_edgeFinset_empty h]

@[simp]
theorem weightedColoringNumber_bot [Fintype V] (w : Sym2 V → ℝ) :
    weightedColoringNumber (⊥ : SimpleGraph V) w = 0 :=
  weightedColoringNumber_eq_zero_of_edgeFinset_empty (by simp) w

private lemma mod_ne_of_pos_of_le {a b k : ℕ} (hlt : b < a) (hle : a - b ≤ k) :
    a % (k + 1) ≠ b % (k + 1) := by
  intro hmod
  have ha := Nat.div_add_mod a (k + 1)
  have hb := Nat.div_add_mod b (k + 1)
  rcases le_or_gt (a / (k + 1)) (b / (k + 1)) with hle_div | hlt_div
  · have hmul := Nat.mul_le_mul_left (k + 1) hle_div
    omega
  · have hmul := Nat.mul_le_mul_left (k + 1) hlt_div
    rw [Nat.mul_succ] at hmul
    omega

/-- Subtraction-free chromatic lower bound: if every edge of `G` has weight at least `1`, then
`G.chromaticNumber.toNat ≤ G.weightedColoringNumber w + 1`. -/
theorem chromaticNumber_toNat_le_weightedColoringNumber_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) :
    G.chromaticNumber.toNat ≤ weightedColoringNumber G w + 1 := by
  set k := weightedColoringNumber G w
  obtain ⟨f, hf, hspan⟩ := exists_isProperWeightedColoring_eq_weightedColoringNumber G w
  have hcol : G.Colorable (k + 1) := by
    refine ⟨Coloring.mk (fun v ↦ ⟨f v % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) ?_⟩
    intro u v hadj heq
    have hmod : f u % (k + 1) = f v % (k + 1) := congrArg Fin.val heq
    have hw_uv : (1 : ℝ) ≤ |(f u : ℝ) - (f v : ℝ)| := (hw s(u, v) hadj).trans (hf.2 hadj)
    rw [abs_sub_natCast_eq_natAbs] at hw_uv
    have h1 : 1 ≤ Int.natAbs ((f u : ℤ) - (f v : ℤ)) := Nat.one_le_cast.mp hw_uv
    have hle_k : Int.natAbs ((f u : ℤ) - (f v : ℤ)) ≤ k :=
      (natAbs_sub_le_weightedColoringSpan f hadj).trans hspan.le
    rcases lt_or_gt_of_ne (by omega : f u ≠ f v) with hlt | hgt
    · exact mod_ne_of_pos_of_le hlt (by omega) hmod.symm
    · exact mod_ne_of_pos_of_le hgt (by omega) hmod
  exact ENat.toNat_le_of_le_natCast hcol.chromaticNumber_le

/-- If every edge of `G` has weight at least `1`, then
`G.chromaticNumber.toNat - 1 ≤ G.weightedColoringNumber w`. -/
theorem chromaticNumber_sub_one_le_weightedColoringNumber [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) :
    G.chromaticNumber.toNat - 1 ≤ weightedColoringNumber G w := by
  have h := chromaticNumber_toNat_le_weightedColoringNumber_add_one G hw
  omega

/-- If every edge of `G` has weight at most a natural number `K`, then scaling an optimal proper
vertex colouring gives `G.weightedColoringNumber w ≤ K * (G.chromaticNumber.toNat - 1)`. -/
theorem weightedColoringNumber_le_mul_chromaticNumber_sub_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} (K : ℕ) (hw : ∀ e ∈ G.edgeSet, w e ≤ (K : ℝ)) :
    weightedColoringNumber G w ≤ K * (G.chromaticNumber.toNat - 1) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [zero_mul]
    refine (weightedColoringNumber_le_iff G w 0).mpr ⟨fun _ ↦ 1, ⟨fun _ ↦ le_rfl, ?_⟩, ?_⟩
    · intro u v hadj
      simpa using hw s(u, v) hadj
    · exact weightedColoringSpan_le_of_range G (a := 1) (b := 1) fun _ ↦ ⟨le_rfl, le_rfl⟩
  · set r := G.chromaticNumber.toNat
    obtain ⟨c⟩ := G.colorable_chromaticNumber_of_fintype
    let f : V → ℕ := fun v ↦ K * ((c v).val + 1)
    have hproper : IsProperWeightedColoring G w f := by
      refine ⟨fun v ↦ Nat.mul_pos hK (Nat.succ_pos _), fun u v hadj ↦ ?_⟩
      have hne : (c u).val ≠ (c v).val := fun h ↦ c.valid hadj (Fin.ext h)
      have hdiff : 1 ≤ Int.natAbs (((c u).val : ℤ) - ((c v).val : ℤ)) := by omega
      have hmul : K ≤ Int.natAbs ((f u : ℤ) - (f v : ℤ)) := by
        have heq : (f u : ℤ) - (f v : ℤ) = (K : ℤ) * (((c u).val : ℤ) - ((c v).val : ℤ)) := by
          dsimp [f]; ring
        rw [heq, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.le_mul_of_pos_right K hdiff
      calc w s(u, v) ≤ (K : ℝ) := hw s(u, v) hadj
        _ ≤ (Int.natAbs ((f u : ℤ) - (f v : ℤ)) : ℝ) := Nat.cast_le.mpr hmul
        _ = |(f u : ℝ) - (f v : ℝ)| := (abs_sub_natCast_eq_natAbs _ _).symm
    have hspan : weightedColoringSpan G f ≤ K * (r - 1) := by
      have hrange : weightedColoringSpan G f ≤ K * r - K :=
        weightedColoringSpan_le_of_range G (a := K) (b := K * r) fun v ↦
          ⟨Nat.le_mul_of_pos_right K (Nat.succ_pos _),
            Nat.mul_le_mul_left K (Nat.succ_le_of_lt (c v).isLt)⟩
      have hsub : K * r - K = K * (r - 1) := by
        cases r with
        | zero => simp
        | succ m => simp [Nat.mul_succ]
      exact hsub ▸ hrange
    exact (weightedColoringNumber_le_of_isProperWeightedColoring hproper).trans hspan

/-- For unit constant edge weights `w = 1`, `G.weightedColoringNumber (fun _ ↦ 1)` equals
`G.chromaticNumber.toNat - 1`. -/
@[simp]
theorem weightedColoringNumber_const_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    weightedColoringNumber G (fun _ ↦ 1) = G.chromaticNumber.toNat - 1 := by
  refine le_antisymm ?_ (chromaticNumber_sub_one_le_weightedColoringNumber G fun _ _ ↦ le_rfl)
  simpa using weightedColoringNumber_le_mul_chromaticNumber_sub_one G 1 (fun _ _ ↦ by norm_num)

/-- Subtraction-free unit-weight identity on a nonempty vertex type:
`G.weightedColoringNumber (fun _ ↦ 1) + 1 = G.chromaticNumber.toNat`. -/
theorem weightedColoringNumber_const_one_add_one [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    weightedColoringNumber G (fun _ ↦ 1) + 1 = G.chromaticNumber.toNat := by
  obtain ⟨c⟩ := G.colorable_chromaticNumber_of_fintype
  have hr_pos : 1 ≤ G.chromaticNumber.toNat :=
    Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (c (Classical.arbitrary V)).isLt)
  rw [weightedColoringNumber_const_one G, Nat.sub_add_cancel hr_pos]

/-- Concrete evaluation on `⊤ : SimpleGraph (Fin 2)` ($K_2$) with constant unit edge weight:
`(⊤ : SimpleGraph (Fin 2)).weightedColoringNumber (fun _ ↦ 1) = 1`, whereas
`(⊤ : SimpleGraph (Fin 2)).chromaticNumber.toNat = 2`, so the two quantities differ by `1`. -/
theorem weightedColoringNumber_top_fin_two_const_one :
    weightedColoringNumber (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) = 1 ∧
    (⊤ : SimpleGraph (Fin 2)).chromaticNumber.toNat = 2 ∧
    weightedColoringNumber (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) ≠
      (⊤ : SimpleGraph (Fin 2)).chromaticNumber.toNat := by
  let G : SimpleGraph (Fin 2) := ⊤
  have h1 : weightedColoringNumber G (fun _ ↦ 1) = 1 := by
    refine le_antisymm ?_ ?_
    · rw [weightedColoringNumber_le_iff G _ 1]
      let f : Fin 2 → ℕ := ![1, 2]
      refine ⟨f, ⟨fun v ↦ by fin_cases v <;> decide, fun u v hadj ↦ ?_⟩,
        weightedColoringSpan_le_of_range G (a := 1) (b := 2) fun v ↦ by fin_cases v <;> decide⟩
      fin_cases u <;> fin_cases v
      · exact (hadj rfl).elim
      · norm_num [f]
      · norm_num [f]
      · exact (hadj rfl).elim
    · obtain ⟨f, hf, hspan⟩ := exists_isProperWeightedColoring_eq_weightedColoringNumber G
        (fun _ ↦ 1)
      have hadj : G.Adj 0 1 := by decide
      have hle := hf.2 hadj
      rw [abs_sub_natCast_eq_natAbs] at hle
      have hge1 : 1 ≤ Int.natAbs ((f 0 : ℤ) - (f 1 : ℤ)) := Nat.one_le_cast.mp hle
      exact hge1.trans ((natAbs_sub_le_weightedColoringSpan f hadj).trans hspan.le)
  have h2 : G.chromaticNumber.toNat = 2 := by
    rw [← weightedColoringNumber_const_one_add_one G, h1]
  refine ⟨h1, h2, ?_⟩
  change weightedColoringNumber G (fun _ ↦ 1) ≠ G.chromaticNumber.toNat
  rw [h1, h2]
  decide

end WeightedColoringDefs

end SimpleGraph

end Papers.arxiv_2301_05385

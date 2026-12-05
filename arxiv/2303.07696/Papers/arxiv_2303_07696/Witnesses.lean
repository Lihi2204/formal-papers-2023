module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, "Convex Covering
   Using Collections of Convex Polygons and Set Cover", arXiv:2303.07696,
   https://arxiv.org/abs/2303.07696, DOI: https://doi.org/10.4230/LIPIcs.SoCG.2023.67. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07696.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arrangement Witnesses, Vertex Witnesses, and Quadratic Lower Bound (`arXiv:2303.07696`)

This module formalizes the witness theory from Section 3 (,
`main.tex` lines 217–245) and the quadratic witness lower
bound from Section 5 (`Open Problems`, `main.tex` line 328):

* **Planar line arrangements (`AffineLine2D`)**: open sign-cells `signCell`, nowhere-density
  of finite line unions, and the classic quadratic upper bound `≤ 1 + m(m + 1) / 2` on the
  number of open regions formed by `m` lines (`main.tex` line 217).
* **Arrangement witnesses (`main.tex` line 217)**: placing one witness in every nonempty
  region of the arrangement of boundaries of `𝒞` and `P` yields a finite exact witness set
  `W` (`W ⊆ ⋃ C ∈ 𝒮, C ↔ P ⊆ ⋃ C ∈ 𝒮, C`) of size at most `1 + m(m + 1) / 2`.
* **Vertex witnesses (`main.tex` line 233)**: placing one witness in every arrangement cell
  whose closure contains a vertex `v` of `P` guarantees local neighborhood coverage
  `∃ ε > 0, P ∩ Metric.ball v ε ⊆ ⋃ C ∈ 𝒮, C`.
* **Quick vertex witnesses (`main.tex` line 236)**: point-direction ray witnesses between
  consecutive incident edges around vertices of `P`, with linear cardinality bound
  `≤ 2|E(𝒞)| + |V|` and equivalence with vertex witnesses under general position (no three
  collinear vertices).
* **Quadratic witness lower bound for arbitrary collections (`main.tex` line 328)**: for
  every `n ≥ 1`, an explicit collection `quadGridCollection n` of at most `4n + 1` convex
  rectangles covering `[0, n]²` such that every exact witness set `W` has `|W| ≥ n²`.

## Main definitions

* `Papers.arxiv_2303_07696.AffineLine2D` and `Papers.arxiv_2303_07696.signCell`.
* `Papers.arxiv_2303_07696.CoversRayAt`: implicit point-and-direction ray coverage for
  quick vertex witnesses (`main.tex` line 236).
* `Papers.arxiv_2303_07696.quadGridPolygon` and
  `Papers.arxiv_2303_07696.quadGridCollection`.

## Main results

* `Papers.arxiv_2303_07696.card_nonempty_signCells_le`: at most `1 + m(m + 1)/2` open
  cells in any `m`-line arrangement.
* `Papers.arxiv_2303_07696.isExactWitnessSet_of_component_witnesses` and
  `Papers.arxiv_2303_07696.exists_exactWitnessSet_of_lineArrangement`: existence and
  exactness of finite arrangement witness sets (`main.tex` line 217).
* `Papers.arxiv_2303_07696.vertexWitnesses_cover_nhds`: vertex witnesses guarantee full
  coverage of a neighborhood of every vertex (`main.tex` line 233).
* `Papers.arxiv_2303_07696.sum_quickVertexWitnesses_le` and
  `Papers.arxiv_2303_07696.quickVertexWitnesses_cover_nhds`: linear bound and coverage
  equivalence for quick vertex witnesses (`main.tex` line 236).
* `Papers.arxiv_2303_07696.quadGrid_witness_card_ge`: `n² ≤ |W|` for every exact witness
  set of the `(4n + 1)`-polygon grid collection (`main.tex` line 328).
-/

public section

namespace Papers.arxiv_2303_07696

open Set Topology

/-! ### Planar Line Arrangements and Sign-Cells -/

/-- A line `a * x + b * y + c = 0` in `EuclideanSpace ℝ (Fin 2)` with `(a, b) ≠ (0, 0)`. -/
@[ext]
structure AffineLine2D where
  /-- Coefficient of the first coordinate. -/
  a : ℝ
  /-- Coefficient of the second coordinate. -/
  b : ℝ
  /-- Constant term. -/
  c : ℝ
  /-- Nondegeneracy: the normal vector `(a, b)` is nonzero. -/
  nondegenerate : a ≠ 0 ∨ b ≠ 0

namespace AffineLine2D

/-- Evaluate the affine linear functional `a * p₀ + b * p₁ + c` at `p`. -/
def eval (L : AffineLine2D) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  L.a * p 0 + L.b * p 1 + L.c

/-- Evaluation formula for an explicit `AffineLine2D.mk`. -/
@[simp]
theorem eval_mk (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    (AffineLine2D.mk a b c h).eval p = a * p 0 + b * p 1 + c := by
  rfl

/-- The zero locus `{p | L.eval p = 0}` of the line `L`. -/
def locus (L : AffineLine2D) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | L.eval p = 0}

/-- Membership characterization for `AffineLine2D.locus`. -/
@[simp]
theorem mem_locus_iff (L : AffineLine2D) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ L.locus ↔ L.eval p = 0 :=
  Iff.rfl

/-- Continuity of `L.eval`. -/
@[fun_prop]
theorem continuous_eval (L : AffineLine2D) : Continuous L.eval := by
  unfold eval
  have h0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1
  exact ((continuous_const.mul h0).add (continuous_const.mul h1)).add continuous_const

/-- Every line locus is closed in `ℝ²`. -/
theorem isClosed_locus (L : AffineLine2D) : IsClosed L.locus :=
  isClosed_eq L.continuous_eval continuous_const

/-- The normal vector `(a, b)` of `L` has positive squared norm. -/
theorem normal_sq_pos (L : AffineLine2D) : 0 < L.a ^ 2 + L.b ^ 2 := by
  rcases L.nondegenerate with ha | hb
  · have : 0 < L.a ^ 2 := sq_pos_of_ne_zero ha
    linarith [sq_nonneg L.b]
  · have : 0 < L.b ^ 2 := sq_pos_of_ne_zero hb
    linarith [sq_nonneg L.a]

/-- Every line in `ℝ²` has empty interior. -/
theorem interior_locus_eq_empty (L : AffineLine2D) : interior L.locus = ∅ := by
  ext p
  simp only [mem_empty_iff_false, iff_false]
  intro hp
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hnorm_pos : 0 < ‖pt L.a L.b‖ := by
    rw [norm_pos_iff]
    intro h0
    have h0' := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h0
    have h1' := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) h0
    simp only [pt_zero, pt_one, PiLp.zero_apply] at h0' h1'
    rcases L.nondegenerate with ha | hb
    · exact ha h0'
    · exact hb h1'
  let t : ℝ := r / (2 * ‖pt L.a L.b‖)
  have ht_pos : 0 < t := by positivity
  have hmem : p + t • pt L.a L.b ∈ L.locus := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht_pos]
    have hcalc : t * ‖pt L.a L.b‖ = r / 2 := by
      unfold t; field_simp [hnorm_pos.ne']
    linarith
  have hp0 : L.eval p = 0 := interior_subset hp
  have hval : L.eval (p + t • pt L.a L.b) = L.eval p + t * (L.a ^ 2 + L.b ^ 2) := by
    unfold eval
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
    ring
  have hzero : L.eval (p + t • pt L.a L.b) = 0 := hmem
  have hpos : 0 < t * (L.a ^ 2 + L.b ^ 2) := mul_pos ht_pos L.normal_sq_pos
  linarith

/-- Evaluate `L.eval` along an affine combination. -/
theorem eval_affine_comb (L : AffineLine2D) (p q : EuclideanSpace ℝ (Fin 2)) {s t : ℝ}
    (hst : s + t = 1) :
    L.eval (s • p + t • q) = s * L.eval p + t * L.eval q := by
  unfold eval
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have : s * L.c + t * L.c = L.c := by rw [← add_mul, hst, one_mul]
  linarith

/-- Evaluate `L.eval` along a ray `p + t • d`. -/
theorem eval_add_smul (L : AffineLine2D) (p d : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    L.eval (p + t • d) = L.eval p + t * (L.a * d 0 + L.b * d 1) := by
  unfold eval
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A base point lying on `L.locus`. -/
noncomputable def basePoint (L : AffineLine2D) : EuclideanSpace ℝ (Fin 2) :=
  let s := L.a ^ 2 + L.b ^ 2
  pt (-(L.c * L.a) / s) (-(L.c * L.b) / s)

/-- A nonzero direction vector parallel to `L.locus`. -/
def dirVec (L : AffineLine2D) : EuclideanSpace ℝ (Fin 2) :=
  pt (-L.b) L.a

/-- Parameterization `t ↦ basePoint L + t • dirVec L` of `L.locus`. -/
noncomputable def param (L : AffineLine2D) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  L.basePoint + t • L.dirVec

/-- Every point `L.param t` lies on `L.locus`. -/
theorem eval_param (L : AffineLine2D) (t : ℝ) : L.eval (L.param t) = 0 := by
  unfold param basePoint dirVec eval
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
  have hs : L.a ^ 2 + L.b ^ 2 ≠ 0 := L.normal_sq_pos.ne'
  field_simp [hs]
  ring

/-- Every point `p ∈ L.locus` equals `L.param t` for an explicit `t : ℝ`. -/
theorem exists_param_eq (L : AffineLine2D) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ L.locus) :
    ∃ t : ℝ, L.param t = p := by
  have hs : L.a ^ 2 + L.b ^ 2 ≠ 0 := L.normal_sq_pos.ne'
  refine ⟨(-L.b * p 0 + L.a * p 1) / (L.a ^ 2 + L.b ^ 2), ?_⟩
  have hpe : L.a * p 0 + L.b * p 1 + L.c = 0 := hp
  have hpa : L.a * (L.a * p 0 + L.b * p 1 + L.c) = 0 := by rw [hpe, mul_zero]
  have hpb : L.b * (L.a * p 0 + L.b * p 1 + L.c) = 0 := by rw [hpe, mul_zero]
  apply plane_ext <;>
    · simp only [param, basePoint, dirVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        pt_zero, pt_one]
      field_simp [hs]
      nlinarith [hpa, hpb]

end AffineLine2D

/-- A finite union of lines in `ℝ²` is closed and has empty interior. -/
theorem interior_iUnion_lines_eq_empty {m : ℕ} (L : Fin m → AffineLine2D) :
    interior (⋃ i : Fin m, (L i).locus) = ∅ := by
  induction m with
  | zero => simp
  | succ k ih =>
      have hsplit : (⋃ i : Fin (k + 1), (L i).locus) =
          (⋃ i : Fin k, (L i.castSucc).locus) ∪ (L (Fin.last k)).locus := by
        ext x
        simp only [mem_iUnion, mem_union]
        constructor
        · rintro ⟨i, hi⟩
          cases i using Fin.lastCases with
          | last => exact Or.inr hi
          | cast j => exact Or.inl ⟨j, hi⟩
        · rintro (⟨j, hj⟩ | hlast)
          · exact ⟨j.castSucc, hj⟩
          · exact ⟨Fin.last k, hlast⟩
      rw [hsplit]
      ext p
      simp only [mem_empty_iff_false, iff_false]
      intro hp
      let A := ⋃ i : Fin k, (L i.castSucc).locus
      let B := (L (Fin.last k)).locus
      have hA_closed : IsClosed A := isClosed_iUnion_of_finite fun i ↦ (L i.castSucc).isClosed_locus
      have hB_closed : IsClosed B := (L (Fin.last k)).isClosed_locus
      obtain ⟨U, hUsub, hUopen, hpU⟩ := mem_interior.mp hp
      have hU_not_A : ∃ q ∈ U, q ∉ A := by
        by_contra h
        push Not at h
        have hpA : p ∈ interior A := mem_interior.mpr ⟨U, h, hUopen, hpU⟩
        rw [ih (fun i ↦ L i.castSucc)] at hpA
        exact hpA
      obtain ⟨q, hqU, hqA⟩ := hU_not_A
      have hV_open : IsOpen (U ∩ Aᶜ) := hUopen.inter hA_closed.isOpen_compl
      have hV_sub_B : U ∩ Aᶜ ⊆ B := fun x ⟨hxU, hxA⟩ ↦ (hUsub hxU).resolve_left hxA
      have hqB : q ∈ interior B := mem_interior.mpr ⟨U ∩ Aᶜ, hV_sub_B, hV_open, ⟨hqU, hqA⟩⟩
      rw [(L (Fin.last k)).interior_locus_eq_empty] at hqB
      exact hqB

/-- Removing finitely many lines from a regular closed set (`closure (interior P) = P`)
preserves its closure. -/
theorem closure_diff_lines_eq {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hclosed : IsClosed P) (hreg : closure (interior P) = P)
    {m : ℕ} (L : Fin m → AffineLine2D) :
    closure (P \ ⋃ i : Fin m, (L i).locus) = P := by
  refine Subset.antisymm (closure_minimal sdiff_subset hclosed) ?_
  have hint_sub : interior P ⊆ closure (P \ ⋃ i : Fin m, (L i).locus) := by
    intro x hx
    rw [mem_closure_iff]
    intro U hU hxU
    have hUI_open : IsOpen (U ∩ interior P) := hU.inter isOpen_interior
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : U ∩ interior P ⊆ ⋃ i : Fin m, (L i).locus := by
      intro y ⟨hyU, hyI⟩
      by_contra hyL
      have hy_in : y ∈ U ∩ (P \ ⋃ i : Fin m, (L i).locus) :=
        ⟨hyU, interior_subset hyI, hyL⟩
      rw [hempty] at hy_in
      exact hy_in
    have hx_int : x ∈ interior (⋃ i : Fin m, (L i).locus) :=
      mem_interior.mpr ⟨U ∩ interior P, hsub, hUI_open, ⟨hxU, hx⟩⟩
    rw [interior_iUnion_lines_eq_empty] at hx_int
    exact hx_int
  calc P = closure (interior P) := hreg.symm
    _ ⊆ closure (P \ ⋃ i : Fin m, (L i).locus) := closure_minimal hint_sub isClosed_closure

/-- The open sign-cell of a line arrangement `L : Fin m → AffineLine2D` associated to a
boolean sign vector `σ : Fin m → Bool`. -/
def signCell {m : ℕ} (L : Fin m → AffineLine2D) (σ : Fin m → Bool) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∀ i : Fin m, if σ i then 0 < (L i).eval p else (L i).eval p < 0}

/-- Every sign-cell of a line arrangement is open. -/
theorem isOpen_signCell {m : ℕ} (L : Fin m → AffineLine2D) (σ : Fin m → Bool) :
    IsOpen (signCell L σ) := by
  have heq : signCell L σ =
      ⋂ i : Fin m, {p | if σ i then 0 < (L i).eval p else (L i).eval p < 0} := by
    ext p; simp [signCell]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  cases h : σ i
  · simpa using isOpen_lt (L i).continuous_eval continuous_const
  · simpa using isOpen_lt continuous_const (L i).continuous_eval

/-- Every sign-cell of a line arrangement is convex. -/
theorem convex_signCell {m : ℕ} (L : Fin m → AffineLine2D) (σ : Fin m → Bool) :
    Convex ℝ (signCell L σ) := by
  intro p hp q hq s t hs ht hst i
  have hcomb := (L i).eval_affine_comb p q hst
  have hpi := hp i
  have hqi := hq i
  cases h : σ i <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hpi hqi ⊢
  · rw [hcomb]
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have ht1 : t = 1 := by linarith
      rw [ht1]; linarith
    · have h1 : s * (L i).eval p < 0 := mul_neg_of_pos_of_neg hs_pos hpi
      have h2 : t * (L i).eval q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hqi.le
      linarith
  · rw [hcomb]
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have ht1 : t = 1 := by linarith
      rw [ht1]; linarith
    · have h1 : 0 < s * (L i).eval p := mul_pos hs_pos hpi
      have h2 : 0 ≤ t * (L i).eval q := mul_nonneg ht hqi.le
      linarith

/-- Every point outside the union of lines belongs to a unique `signCell`. -/
theorem mem_signCell_of_notMem_iUnion {m : ℕ} (L : Fin m → AffineLine2D)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ ⋃ i : Fin m, (L i).locus) :
    ∃ σ : Fin m → Bool, p ∈ signCell L σ := by
  classical
  refine ⟨fun i ↦ decide (0 < (L i).eval p), fun i ↦ ?_⟩
  have hne : (L i).eval p ≠ 0 := fun h0 ↦ hp (mem_iUnion.mpr ⟨i, h0⟩)
  by_cases hpos : 0 < (L i).eval p
  · simp [hpos]
  · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact lt_of_le_of_ne (not_lt.mp hpos) hne

/-- Any open sign-cell is disjoint from the union of the arrangement lines. -/
theorem signCell_disjoint_iUnion {m : ℕ} (L : Fin m → AffineLine2D) (σ : Fin m → Bool) :
    Disjoint (signCell L σ) (⋃ i : Fin m, (L i).locus) := by
  rw [disjoint_left]
  intro p hp hpU
  rcases mem_iUnion.mp hpU with ⟨i, hi⟩
  have hpi := hp i
  have h0 : (L i).eval p = 0 := hi
  cases h : σ i <;> simp [h, h0] at hpi

/-- **Quadratic upper bound on open regions of a planar line arrangement (`main.tex`,
Section 3, line 217)**: `m` lines in `ℝ²` determine at most `1 + m(m + 1) / 2` nonempty
open sign-cells. -/
theorem card_nonempty_signCells_le :
    ∀ (m : ℕ) (L : Fin m → AffineLine2D),
      (by classical
        exact (Finset.univ.filter fun σ : Fin m → Bool ↦ (signCell L σ).Nonempty).card) ≤
        1 + m * (m + 1) / 2 := by
  intro m
  induction m with
  | zero =>
      intro L
      classical
      calc (Finset.univ.filter fun σ : Fin 0 → Bool ↦ (signCell L σ).Nonempty).card
          ≤ (Finset.univ : Finset (Fin 0 → Bool)).card := Finset.card_filter_le _ _
        _ = 1 := by simp
        _ ≤ 1 + 0 * (0 + 1) / 2 := le_rfl
  | succ k ih =>
      intro L
      classical
      let L' : Fin k → AffineLine2D := fun i ↦ L i.castSucc
      let Lm : AffineLine2D := L (Fin.last k)
      let A_all : Finset (Fin (k + 1) → Bool) :=
        Finset.univ.filter fun σ ↦ (signCell L σ).Nonempty
      let A_prev : Finset (Fin k → Bool) :=
        Finset.univ.filter fun τ ↦ (signCell L' τ).Nonempty
      let A_split : Finset (Fin k → Bool) :=
        A_prev.filter fun τ ↦
          (signCell L' τ ∩ {p | 0 < Lm.eval p}).Nonempty ∧
            (signCell L' τ ∩ {p | Lm.eval p < 0}).Nonempty
      -- Step 1: A_all.card ≤ A_prev.card + A_split.card via projection onto the first k signs.
      have hcard_step : A_all.card ≤ A_prev.card + A_split.card := by
        let proj : (Fin (k + 1) → Bool) → (Fin k → Bool) := fun σ i ↦ σ i.castSucc
        have himg : ∀ σ ∈ A_all, proj σ ∈ A_prev := by
          intro σ hσ
          obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hσ).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, fun i ↦ hp i.castSucc⟩⟩
        rw [Finset.card_eq_sum_card_fiberwise himg]
        have hfib : ∀ τ ∈ A_prev,
            (A_all.filter fun σ ↦ proj σ = τ).card ≤ 1 + (if τ ∈ A_split then 1 else 0) := by
          intro τ hτ
          let extB : Bool → (Fin (k + 1) → Bool) := fun b ↦ Fin.snoc τ b
          have hsub_pair : (A_all.filter fun σ ↦ proj σ = τ) ⊆ {extB true, extB false} := by
            intro σ hσ
            have hproj : proj σ = τ := (Finset.mem_filter.mp hσ).2
            have heq : σ = extB (σ (Fin.last k)) := by
              funext j
              refine Fin.lastCases ?_ (fun i ↦ ?_) j
              · simp [extB]
              · simp [extB, ← hproj, proj]
            cases hb : σ (Fin.last k)
            · rw [heq, hb]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            · rw [heq, hb]
              exact Finset.mem_insert_self _ _
          by_cases hts : τ ∈ A_split
          · simp only [hts, ↓reduceIte]
            exact (Finset.card_le_card hsub_pair).trans Finset.card_le_two
          · simp only [hts, ↓reduceIte, add_zero]
            have hnot_both : ¬ (extB true ∈ A_all ∧ extB false ∈ A_all) := by
              rintro ⟨ht, hf⟩
              apply hts
              refine Finset.mem_filter.mpr ⟨hτ, ?_, ?_⟩
              · obtain ⟨p, hp⟩ := (Finset.mem_filter.mp ht).2
                refine ⟨p, fun i ↦ by simpa [extB, L'] using hp i.castSucc, ?_⟩
                simpa [extB, Lm] using hp (Fin.last k)
              · obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hf).2
                refine ⟨p, fun i ↦ by simpa [extB, L'] using hp i.castSucc, ?_⟩
                simpa [extB, Lm] using hp (Fin.last k)
            by_cases ht : extB true ∈ A_all
            · have hf : extB false ∉ A_all := fun h ↦ hnot_both ⟨ht, h⟩
              have hsub1 : (A_all.filter fun σ ↦ proj σ = τ) ⊆ {extB true} := by
                intro σ hσ
                rcases Finset.mem_insert.mp (hsub_pair hσ) with rfl | hmem
                · exact Finset.mem_singleton_self _
                · rw [Finset.mem_singleton.mp hmem] at hσ
                  exact (hf (Finset.mem_filter.mp hσ).1).elim
              exact (Finset.card_le_card hsub1).trans (by simp)
            · have hsub1 : (A_all.filter fun σ ↦ proj σ = τ) ⊆ {extB false} := by
                intro σ hσ
                rcases Finset.mem_insert.mp (hsub_pair hσ) with hmem | hmem
                · rw [hmem] at hσ
                  exact (ht (Finset.mem_filter.mp hσ).1).elim
                · exact hmem
              exact (Finset.card_le_card hsub1).trans (by simp)
        calc ∑ τ ∈ A_prev, (A_all.filter fun σ ↦ proj σ = τ).card
            ≤ ∑ τ ∈ A_prev, (1 + if τ ∈ A_split then 1 else 0) :=
              Finset.sum_le_sum hfib
          _ = A_prev.card + (A_prev.filter (· ∈ A_split)).card := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
                Finset.sum_boole, Nat.cast_id]
          _ = A_prev.card + A_split.card := by
              congr 1
              have hEq : A_prev.filter (· ∈ A_split) = A_split := by
                ext τ
                simp only [Finset.mem_filter, and_iff_right_iff_imp]
                exact fun h ↦ (Finset.mem_filter.mp h).1
              rw [hEq]
      -- Step 2: A_split.card ≤ k + 1 by counting roots of L' i along Lm.param.
      have hsplit_le : A_split.card ≤ k + 1 := by
        -- For each τ ∈ A_split, pick a point Lm.param (t_τ) inside signCell L' τ.
        have hex_t : ∀ τ ∈ A_split, ∃ t : ℝ, Lm.param t ∈ signCell L' τ := by
          intro τ hτ
          obtain ⟨⟨p, hpCell, hpPos⟩, ⟨q, hqCell, hqNeg⟩⟩ := (Finset.mem_filter.mp hτ).2
          change 0 < Lm.eval p at hpPos
          change Lm.eval q < 0 at hqNeg
          have hden_pos : 0 < Lm.eval p - Lm.eval q := by linarith
          let s : ℝ := (-Lm.eval q) / (Lm.eval p - Lm.eval q)
          let r : ℝ := Lm.eval p / (Lm.eval p - Lm.eval q)
          have hs0 : 0 ≤ s := div_nonneg (by linarith) hden_pos.le
          have hr0 : 0 ≤ r := div_nonneg hpPos.le hden_pos.le
          have hsr : s + r = 1 := by
            unfold s r; field_simp [hden_pos.ne']; ring
          have hmemCell : s • p + r • q ∈ signCell L' τ :=
            convex_signCell L' τ hpCell hqCell hs0 hr0 hsr
          have hmemLm : s • p + r • q ∈ Lm.locus := by
            change Lm.eval (s • p + r • q) = 0
            rw [Lm.eval_affine_comb p q hsr]
            unfold s r
            field_simp [hden_pos.ne']
            ring
          obtain ⟨t, ht⟩ := Lm.exists_param_eq hmemLm
          exact ⟨t, ht ▸ hmemCell⟩
        -- Linear slope and intercept of L' i along Lm.param.
        let slope : Fin k → ℝ := fun i ↦ (L' i).a * Lm.dirVec 0 + (L' i).b * Lm.dirVec 1
        let roots : Finset ℝ :=
          (Finset.univ.filter fun i : Fin k ↦ slope i ≠ 0).image
            fun i ↦ -((L' i).eval Lm.basePoint) / slope i
        have hroots_card : roots.card ≤ k :=
          (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans (by simp))
        let tOf : (Fin k → Bool) → ℝ := fun τ ↦
          if h : τ ∈ A_split then (hex_t τ h).choose else 0
        let slot : (Fin k → Bool) → Fin (roots.card + 1) := fun τ ↦
          ⟨(roots.filter fun r ↦ r < tOf τ).card,
            Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩
        have hinj : Set.InjOn slot (A_split : Set (Fin k → Bool)) := by
          intro τ₁ hτ₁ τ₂ hτ₂ heq
          by_contra hne
          have hdiff : ∃ i : Fin k, τ₁ i ≠ τ₂ i := by
            by_contra hall
            push Not at hall
            exact hne (funext hall)
          rcases hdiff with ⟨i, hi⟩
          have hτ₁' : τ₁ ∈ A_split := hτ₁
          have hτ₂' : τ₂ ∈ A_split := hτ₂
          have ht₁ : Lm.param (tOf τ₁) ∈ signCell L' τ₁ := by
            simp only [tOf, hτ₁', ↓reduceDIte]
            exact (hex_t τ₁ hτ₁').choose_spec
          have ht₂ : Lm.param (tOf τ₂) ∈ signCell L' τ₂ := by
            simp only [tOf, hτ₂', ↓reduceDIte]
            exact (hex_t τ₂ hτ₂').choose_spec
          have hval₁ := ht₁ i
          have hval₂ := ht₂ i
          have heval_eq : ∀ t : ℝ, (L' i).eval (Lm.param t) =
              (L' i).eval Lm.basePoint + t * slope i := fun t ↦
            (L' i).eval_add_smul Lm.basePoint Lm.dirVec t
          have hprod_neg : (L' i).eval (Lm.param (tOf τ₁)) *
              (L' i).eval (Lm.param (tOf τ₂)) < 0 := by
            cases h1 : τ₁ i <;> cases h2 : τ₂ i
            · exact (hi (h1.trans h2.symm)).elim
            · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hval₁
              simp only [h2, ↓reduceIte] at hval₂
              exact mul_neg_of_neg_of_pos hval₁ hval₂
            · simp only [h1, ↓reduceIte] at hval₁
              simp only [h2, Bool.false_eq_true, ↓reduceIte] at hval₂
              exact mul_neg_of_pos_of_neg hval₁ hval₂
            · exact (hi (h1.trans h2.symm)).elim
          have hslope_ne : slope i ≠ 0 := by
            intro hs0
            rw [heval_eq, heval_eq, hs0, mul_zero, add_zero] at hprod_neg
            linarith [sq_nonneg ((L' i).eval Lm.basePoint)]
          let r₀ : ℝ := -((L' i).eval Lm.basePoint) / slope i
          have hr₀_mem : r₀ ∈ roots :=
            Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hslope_ne⟩, rfl⟩
          have hfac : ∀ t : ℝ, (L' i).eval (Lm.param t) = slope i * (t - r₀) := by
            intro t
            rw [heval_eq]
            unfold r₀
            field_simp [hslope_ne]
            ring
          rw [hfac, hfac] at hprod_neg
          have hsq : 0 < slope i ^ 2 := sq_pos_of_ne_zero hslope_ne
          have hdiff_neg : (tOf τ₁ - r₀) * (tOf τ₂ - r₀) < 0 := by
            have : slope i ^ 2 * ((tOf τ₁ - r₀) * (tOf τ₂ - r₀)) < 0 := by nlinarith
            nlinarith
          have hcard_eq : (roots.filter fun r ↦ r < tOf τ₁).card =
              (roots.filter fun r ↦ r < tOf τ₂).card := congrArg Fin.val heq
          rcases lt_or_gt_of_ne (show tOf τ₁ ≠ tOf τ₂ from fun heqt ↦ by
            rw [heqt] at hdiff_neg; nlinarith [sq_nonneg (tOf τ₂ - r₀)]) with hlt | hgt
          · have hr_between : tOf τ₁ < r₀ ∧ r₀ < tOf τ₂ := by
              constructor <;> by_contra h <;> push Not at h
              · have : 0 ≤ (tOf τ₁ - r₀) * (tOf τ₂ - r₀) := mul_nonneg (by linarith) (by linarith)
                linarith
              · have : 0 ≤ (tOf τ₁ - r₀) * (tOf τ₂ - r₀) :=
                  mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
                linarith
            have hssub : (roots.filter fun r ↦ r < tOf τ₁) ⊂ (roots.filter fun r ↦ r < tOf τ₂) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun r hr ↦ Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.trans hlt⟩, ?_⟩
              intro hEqF
              have hr_in2 : r₀ ∈ roots.filter fun r ↦ r < tOf τ₂ :=
                Finset.mem_filter.mpr ⟨hr₀_mem, hr_between.2⟩
              rw [← hEqF] at hr_in2
              linarith [(Finset.mem_filter.mp hr_in2).2]
            exact (Finset.card_lt_card hssub).ne hcard_eq
          · have hr_between : tOf τ₂ < r₀ ∧ r₀ < tOf τ₁ := by
              constructor <;> by_contra h <;> push Not at h
              · have : 0 ≤ (tOf τ₁ - r₀) * (tOf τ₂ - r₀) := mul_nonneg (by linarith) (by linarith)
                linarith
              · have : 0 ≤ (tOf τ₁ - r₀) * (tOf τ₂ - r₀) :=
                  mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
                linarith
            have hssub : (roots.filter fun r ↦ r < tOf τ₂) ⊂ (roots.filter fun r ↦ r < tOf τ₁) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun r hr ↦ Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.trans hgt⟩, ?_⟩
              intro hEqF
              have hr_in1 : r₀ ∈ roots.filter fun r ↦ r < tOf τ₁ :=
                Finset.mem_filter.mpr ⟨hr₀_mem, hr_between.2⟩
              rw [← hEqF] at hr_in1
              linarith [(Finset.mem_filter.mp hr_in1).2]
            exact (Finset.card_lt_card hssub).ne hcard_eq.symm
        calc A_split.card
            = (A_split.image slot).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ : Finset (Fin (roots.card + 1))).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = roots.card + 1 := by simp
          _ ≤ k + 1 := Nat.add_le_add_right hroots_card 1
      have hprev_le : A_prev.card ≤ 1 + k * (k + 1) / 2 := ih L'
      have harith : 1 + k * (k + 1) / 2 + (k + 1) = 1 + (k + 1) * (k + 2) / 2 := by
        have heven : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
        rcases heven with ⟨q, hq⟩
        have hq2 : (k + 1) * (k + 2) = 2 * (q + (k + 1)) := by
          have : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
          omega
        omega
      calc A_all.card
          ≤ A_prev.card + A_split.card := hcard_step
        _ ≤ (1 + k * (k + 1) / 2) + (k + 1) := Nat.add_le_add hprev_le hsplit_le
        _ = 1 + (k + 1) * (k + 2) / 2 := harith

/-! ### Arrangement Witnesses (`main.tex`, Section 3, line 217) -/

private lemma connected_subset_or_disjoint_of_closed {U C : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsPreconnected U) (hC : IsClosed C) (hdisj : Disjoint U (frontier C)) :
    U ⊆ C ∨ Disjoint U C := by
  by_cases hne : (U ∩ C).Nonempty
  · left
    have hUC_sub_int : U ∩ C ⊆ interior C := by
      intro x ⟨hxU, hxC⟩
      by_contra hxInt
      exact disjoint_left.mp hdisj hxU ⟨subset_closure hxC, hxInt⟩
    have hcover : U ⊆ interior C ∪ Cᶜ := by
      intro x hx
      by_cases hxC : x ∈ C
      · exact Or.inl (hUC_sub_int ⟨hx, hxC⟩)
      · exact Or.inr hxC
    intro x hxU
    by_contra hxC
    obtain ⟨y, hyU, hyC⟩ := hne
    obtain ⟨z, _, hzInt, hzNotC⟩ :=
      hU (interior C) Cᶜ isOpen_interior hC.isOpen_compl hcover
        ⟨y, hyU, hUC_sub_int ⟨hyU, hyC⟩⟩ ⟨x, hxU, hxC⟩
    exact hzNotC (interior_subset hzInt)
  · right
    rwa [Set.not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hne

/-- **Topological arrangement-witness equivalence (`main.tex`, Section 3, line 217)**:
if `𝒞` is a finite collection of closed subsets of `P`, `ℬ = frontier P ∪ ⋃ C ∈ 𝒞, frontier C`
satisfies `closure (P \ ℬ) = P`, and `W ⊆ P` contains at least one point in every connected
component of `P \ ℬ`, then `W` is an exact witness set for `(P, 𝒞)`. -/
theorem isExactWitnessSet_of_component_witnesses
    {P : Set (EuclideanSpace ℝ (Fin 2))}
    {𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hclosed : ∀ C ∈ 𝒞, IsClosed C)
    (hreg : closure (P \ (frontier P ∪ ⋃ C ∈ 𝒞, frontier C)) = P)
    {W : Finset (EuclideanSpace ℝ (Fin 2))}
    (hWP : (W : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P)
    (hWcomp : ∀ x ∈ P \ (frontier P ∪ ⋃ C ∈ 𝒞, frontier C),
      ∃ w ∈ W, w ∈ connectedComponentIn (P \ (frontier P ∪ ⋃ C ∈ 𝒞, frontier C)) x) :
    IsExactWitnessSet P 𝒞 W := by
  let ℬ : Set (EuclideanSpace ℝ (Fin 2)) := frontier P ∪ ⋃ C ∈ 𝒞, frontier C
  rw [isExactWitnessSet_iff]
  refine ⟨hWP, fun 𝒮 h𝒮 hWcov ↦ ?_⟩
  have hS_closed : IsClosed (⋃ C ∈ 𝒮, C) :=
    𝒮.finite_toSet.isClosed_biUnion fun C hC ↦ hclosed C (h𝒮 hC)
  have hdiff_sub : P \ ℬ ⊆ ⋃ C ∈ 𝒮, C := by
    intro x hx
    obtain ⟨w, hwW, hwComp⟩ := hWcomp x hx
    obtain ⟨C, hCS, hwC⟩ := mem_iUnion₂.mp (hWcov hwW)
    have hC_cl : IsClosed C := hclosed C (h𝒮 hCS)
    have hdisjC : Disjoint (connectedComponentIn (P \ ℬ) x) (frontier C) := by
      rw [disjoint_left]
      intro y hy hyFr
      have hy_notB : y ∉ ℬ := (connectedComponentIn_subset (P \ ℬ) x hy).2
      exact hy_notB (Or.inr (mem_iUnion₂.mpr ⟨C, h𝒮 hCS, hyFr⟩))
    have hsub_or_disj := connected_subset_or_disjoint_of_closed
      isPreconnected_connectedComponentIn hC_cl hdisjC
    have hsubC : connectedComponentIn (P \ ℬ) x ⊆ C :=
      hsub_or_disj.resolve_right fun hd ↦ disjoint_left.mp hd hwComp hwC
    exact mem_iUnion₂.mpr ⟨C, hCS, hsubC (mem_connectedComponentIn hx)⟩
  rw [← hreg]
  exact closure_minimal hdiff_sub hS_closed

/-- **Existence and quadratic size bound for arrangement witnesses (`main.tex`, Section 3,
line 217)**: if `P` is regular closed (`closure (interior P) = P`), `𝒞` is a finite family
of closed subsets of `P`, and `L : Fin m → AffineLine2D` covers `frontier P ∪ ⋃ C ∈ 𝒞, frontier C`,
then there exists a finite exact witness set `W` for `(P, 𝒞)` with `|W| ≤ 1 + m(m + 1) / 2`. -/
theorem exists_exactWitnessSet_of_lineArrangement
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hPclosed : IsClosed P)
    (hPreg : closure (interior P) = P)
    {𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hclosed : ∀ C ∈ 𝒞, IsClosed C)
    {m : ℕ} (L : Fin m → AffineLine2D)
    (hLcov : frontier P ∪ ⋃ C ∈ 𝒞, frontier C ⊆ ⋃ i : Fin m, (L i).locus) :
    ∃ W : Finset (EuclideanSpace ℝ (Fin 2)),
      IsExactWitnessSet P 𝒞 W ∧ W.card ≤ 1 + m * (m + 1) / 2 := by
  classical
  let cellsP : Finset (Fin m → Bool) :=
    Finset.univ.filter fun σ ↦ (signCell L σ ∩ P).Nonempty
  let pick : {σ : Fin m → Bool // σ ∈ cellsP} → EuclideanSpace ℝ (Fin 2) :=
    fun σ ↦ ((Finset.mem_filter.mp σ.2).2).choose
  let W : Finset (EuclideanSpace ℝ (Fin 2)) := cellsP.attach.image pick
  have hWP : (W : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P := by
    intro w hw
    rcases Finset.mem_image.mp (by exact_mod_cast hw) with ⟨σ, _, rfl⟩
    exact ((Finset.mem_filter.mp σ.2).2).choose_spec.2
  have hWcard : W.card ≤ 1 + m * (m + 1) / 2 := by
    have hsub : cellsP ⊆ Finset.univ.filter fun σ : Fin m → Bool ↦ (signCell L σ).Nonempty := by
      intro σ hσ
      obtain ⟨p, hpCell, _⟩ := (Finset.mem_filter.mp hσ).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, hpCell⟩⟩
    calc W.card
        ≤ cellsP.attach.card := Finset.card_image_le
      _ = cellsP.card := Finset.card_attach
      _ ≤ (Finset.univ.filter fun σ : Fin m → Bool ↦ (signCell L σ).Nonempty).card :=
          Finset.card_le_card hsub
      _ ≤ 1 + m * (m + 1) / 2 := card_nonempty_signCells_le m L
  refine ⟨W, isExactWitnessSet_iff.mpr ⟨hWP, fun 𝒮 h𝒮 hWcov ↦ ?_⟩, hWcard⟩
  have hS_closed : IsClosed (⋃ C ∈ 𝒮, C) :=
    𝒮.finite_toSet.isClosed_biUnion fun C hC ↦ hclosed C (h𝒮 hC)
  have hdiff_sub : P \ ⋃ i : Fin m, (L i).locus ⊆ ⋃ C ∈ 𝒮, C := by
    intro x ⟨hxP, hxL⟩
    obtain ⟨σ, hxCell⟩ := mem_signCell_of_notMem_iUnion L hxL
    have hσP : σ ∈ cellsP := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxCell, hxP⟩⟩
    let w := pick ⟨σ, hσP⟩
    have hwW : w ∈ W := Finset.mem_image.mpr ⟨⟨σ, hσP⟩, Finset.mem_attach _ _, rfl⟩
    have hwCell : w ∈ signCell L σ := ((Finset.mem_filter.mp hσP).2).choose_spec.1
    obtain ⟨C, hCS, hwC⟩ := mem_iUnion₂.mp (hWcov hwW)
    have hdisjC : Disjoint (signCell L σ) (frontier C) :=
      (signCell_disjoint_iUnion L σ).mono_right
        ((subset_biUnion_of_mem (h𝒮 hCS)).trans (subset_union_right.trans hLcov))
    have hsubC : signCell L σ ⊆ C :=
      (connected_subset_or_disjoint_of_closed (convex_signCell L σ).isPreconnected
        (hclosed C (h𝒮 hCS)) hdisjC).resolve_right fun hd ↦ disjoint_left.mp hd hwCell hwC
    exact mem_iUnion₂.mpr ⟨C, hCS, hsubC hxCell⟩
  rw [← closure_diff_lines_eq hPclosed hPreg L]
  exact closure_minimal hdiff_sub hS_closed

/-! ### Vertex Witnesses (`main.tex`, Section 3, line 233) -/

/-- **Vertex-witness local coverage theorem (`main.tex`, Section 3, line 233)**:
if `W` contains a point in every arrangement cell `signCell L σ ⊆ P` whose closure contains
vertex `v`, then any subcollection `𝒮 ⊆ 𝒞` covering `W` covers `P ∩ Metric.ball v ε` for
some `ε > 0` ("all points that are arbitrarily close to the vertices of `P` are covered"). -/
theorem vertexWitnesses_cover_nhds
    {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hPreg : closure (interior P) = P)
    {𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hclosed : ∀ C ∈ 𝒞, IsClosed C)
    {m : ℕ} (L : Fin m → AffineLine2D)
    (hLcov : frontier P ∪ ⋃ C ∈ 𝒞, frontier C ⊆ ⋃ i : Fin m, (L i).locus)
    (v : EuclideanSpace ℝ (Fin 2))
    {W : Finset (EuclideanSpace ℝ (Fin 2))}
    (hWvert : ∀ σ : Fin m → Bool, (signCell L σ ∩ P).Nonempty → v ∈ closure (signCell L σ) →
      ∃ w ∈ W, w ∈ signCell L σ)
    {𝒮 : Finset (Set (EuclideanSpace ℝ (Fin 2)))} (h𝒮 : 𝒮 ⊆ 𝒞)
    (hWcov : (W : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ C ∈ 𝒮, C) :
    ∃ ε : ℝ, 0 < ε ∧ P ∩ Metric.ball v ε ⊆ ⋃ C ∈ 𝒮, C := by
  classical
  -- Step 1: Pick ε > 0 so that no arrangement line missing `v` enters `Metric.ball v ε`.
  have hline_ball : ∀ i : Fin m, ∃ r : ℝ, 0 < r ∧
      ((L i).eval v ≠ 0 → ∀ x ∈ Metric.ball v r,
        (0 < (L i).eval v → 0 < (L i).eval x) ∧ ((L i).eval v < 0 → (L i).eval x < 0)) := by
    intro i
    by_cases hv0 : (L i).eval v = 0
    · exact ⟨1, zero_lt_one, fun hne ↦ (hne hv0).elim⟩
    · rcases lt_or_gt_of_ne hv0 with hneg | hpos
      · have hopen : IsOpen {x | (L i).eval x < 0} :=
          isOpen_lt (L i).continuous_eval continuous_const
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen v hneg
        exact ⟨r, hr, fun _ x hx ↦ ⟨fun hp ↦ (not_lt.mpr hp.le hneg).elim, fun _ ↦ hball hx⟩⟩
      · have hopen : IsOpen {x | 0 < (L i).eval x} :=
          isOpen_lt continuous_const (L i).continuous_eval
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen v hpos
        exact ⟨r, hr, fun _ x hx ↦ ⟨fun _ ↦ hball hx, fun hn ↦ (not_lt.mpr hn.le hpos).elim⟩⟩
  let rOf : Fin m → ℝ := fun i ↦ (hline_ball i).choose
  let radSet : Finset ℝ := insert 1 (Finset.univ.image rOf)
  let ε : ℝ := radSet.inf' (Finset.insert_nonempty _ _) id
  have hε_pos : 0 < ε := by
    rw [Finset.lt_inf'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrimg
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hrimg with ⟨i, _, rfl⟩
      exact (hline_ball i).choose_spec.1
  have hε_le : ∀ i : Fin m, ε ≤ rOf i := fun i ↦
    Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rOf (Finset.mem_univ i)))
  refine ⟨ε, hε_pos, ?_⟩
  -- Step 2: Every point x ∈ (P ∩ ball v ε) \ ⋃ L i lies in a signCell whose closure contains v.
  have hS_closed : IsClosed (⋃ C ∈ 𝒮, C) :=
    𝒮.finite_toSet.isClosed_biUnion fun C hC ↦ hclosed C (h𝒮 hC)
  have hopen_cov : (P ∩ Metric.ball v ε) \ ⋃ i : Fin m, (L i).locus ⊆ ⋃ C ∈ 𝒮, C := by
    intro x ⟨⟨hxP, hxBall⟩, hxL⟩
    obtain ⟨σ, hxCell⟩ := mem_signCell_of_notMem_iUnion L hxL
    have hv_cl : v ∈ closure (signCell L σ) := by
      have hlim : Filter.Tendsto (fun n : ℕ ↦ v + (1 / ((n : ℝ) + 1)) • (x - v))
          Filter.atTop (𝓝 v) := by
        have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h1 := (tendsto_const_nhds (x := v)).add (h0.smul (tendsto_const_nhds (x := x - v)))
        simpa only [zero_smul, add_zero] using h1
      refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n i ↦ ?_)
      let t : ℝ := 1 / ((n : ℝ) + 1)
      have ht_pos : 0 < t := by positivity
      have ht_le1 : t ≤ 1 := by
        unfold t; rw [div_le_one (by positivity)]; linarith
      have hpt_eq : v + t • (x - v) = (1 - t) • v + t • x := by
        apply plane_ext <;>
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
      have heval_pt : (L i).eval (v + t • (x - v)) = (1 - t) * (L i).eval v + t * (L i).eval x := by
        rw [hpt_eq]
        exact (L i).eval_affine_comb v x (by ring)
      have hx_sign := hxCell i
      by_cases hv0 : (L i).eval v = 0
      · rw [heval_pt, hv0, mul_zero, zero_add]
        cases hσ : σ i <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hx_sign ⊢
        · exact mul_neg_of_pos_of_neg ht_pos hx_sign
        · exact mul_pos ht_pos hx_sign
      · have hxBall_i : x ∈ Metric.ball v (rOf i) :=
          Metric.ball_subset_ball (hε_le i) hxBall
        have hspec := (hline_ball i).choose_spec.2 hv0 x hxBall_i
        rw [heval_pt]
        cases hσ : σ i <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hx_sign ⊢
        · have hv_neg : (L i).eval v < 0 := by
            by_contra h
            have hv_pos : 0 < (L i).eval v := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hv0)
            linarith [hspec.1 hv_pos]
          have h1 : (1 - t) * (L i).eval v ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht_le1) hv_neg.le
          have h2 : t * (L i).eval x < 0 := mul_neg_of_pos_of_neg ht_pos hx_sign
          linarith
        · have hv_pos : 0 < (L i).eval v := by
            by_contra h
            have hv_neg : (L i).eval v < 0 := lt_of_le_of_ne (not_lt.mp h) hv0
            linarith [hspec.2 hv_neg]
          have h1 : 0 ≤ (1 - t) * (L i).eval v :=
            mul_nonneg (sub_nonneg.mpr ht_le1) hv_pos.le
          have h2 : 0 < t * (L i).eval x := mul_pos ht_pos hx_sign
          linarith
    obtain ⟨w, hwW, hwCell⟩ := hWvert σ ⟨x, hxCell, hxP⟩ hv_cl
    obtain ⟨C, hCS, hwC⟩ := mem_iUnion₂.mp (hWcov hwW)
    have hdisjC : Disjoint (signCell L σ) (frontier C) :=
      (signCell_disjoint_iUnion L σ).mono_right
        ((subset_biUnion_of_mem (h𝒮 hCS)).trans (subset_union_right.trans hLcov))
    have hsubC : signCell L σ ⊆ C :=
      (connected_subset_or_disjoint_of_closed (convex_signCell L σ).isPreconnected
        (hclosed C (h𝒮 hCS)) hdisjC).resolve_right fun hd ↦ disjoint_left.mp hd hwCell hwC
    exact mem_iUnion₂.mpr ⟨C, hCS, hsubC hxCell⟩
  -- Step 3: Density of `(P ∩ ball v ε) \ ⋃ L i` inside `P ∩ ball v ε`.
  have hdense : P ∩ Metric.ball v ε ⊆ closure ((P ∩ Metric.ball v ε) \ ⋃ i : Fin m,
    (L i).locus) := by
    intro x ⟨hxP, hxBall⟩
    rw [mem_closure_iff]
    intro U hU hxU
    have hUB_open : IsOpen (U ∩ Metric.ball v ε) := hU.inter Metric.isOpen_ball
    have hx_clInt : x ∈ closure (interior P) := hPreg.symm ▸ hxP
    obtain ⟨y, ⟨hyU, hyBall⟩, hyInt⟩ := mem_closure_iff.mp hx_clInt _ hUB_open ⟨hxU, hxBall⟩
    have hV_open : IsOpen (U ∩ Metric.ball v ε ∩ interior P) := hUB_open.inter isOpen_interior
    have hV_not_L : ∃ z ∈ U ∩ Metric.ball v ε ∩ interior P, z ∉ ⋃ i : Fin m, (L i).locus := by
      by_contra h
      push Not at h
      have hy_intL : y ∈ interior (⋃ i : Fin m, (L i).locus) :=
        mem_interior.mpr ⟨_, h, hV_open, ⟨⟨hyU, hyBall⟩, hyInt⟩⟩
      rw [interior_iUnion_lines_eq_empty] at hy_intL
      exact hy_intL
    obtain ⟨z, ⟨⟨hzU, hzBall⟩, hzInt⟩, hzL⟩ := hV_not_L
    exact ⟨z, hzU, ⟨interior_subset hzInt, hzBall⟩, hzL⟩
  exact hdense.trans (closure_minimal hopen_cov hS_closed)

/-! ### Quick Vertex Witnesses (`main.tex`, Section 3, line 236) -/

/-- Double-counting linear size bound for quick vertex witnesses (`main.tex`, Section 3,
line 236): if `E_𝒞` is a finite set of undirected edges (non-diagonal pairs of endpoints)
and `V` is the vertex set of `P`, summing the `(deg_{E_𝒞}(v) + 1)` consecutive sectors
around each vertex `v ∈ V` gives at most `2 |E_𝒞| + |V|`. -/
theorem sum_quickVertexWitnesses_le
    (V : Finset (EuclideanSpace ℝ (Fin 2)))
    (E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))) :
    ∑ v ∈ V, ((E.filter fun e ↦ v ∈ e).card + 1) ≤ 2 * E.card + V.card := by
  classical
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  refine Nat.add_le_add_right ?_ V.card
  have hswap : ∑ v ∈ V, (E.filter fun e ↦ v ∈ e).card =
      ∑ e ∈ E, (V.filter fun v ↦ v ∈ e).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  calc ∑ e ∈ E, (V.filter fun v ↦ v ∈ e).card
      ≤ ∑ _e ∈ E, 2 := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ a b =>
          have hsub : (V.filter fun v ↦ v ∈ s(a, b)) ⊆ {a, b} := by
            intro v hv
            have hmem : v ∈ s(a, b) := (Finset.mem_filter.mp hv).2
            rcases Sym2.mem_iff.mp hmem with rfl | rfl <;> simp
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
    _ = 2 * E.card := by simp [mul_comm]

/-- Implicit representation of a quick vertex witness as a point `v` and direction `d`
(`main.tex`, Section 3, line 236): a set `C` covers the infinitesimal ray `(v, d)` if
`v + t • d ∈ C` for all sufficiently small `t > 0`. -/
def CoversRayAt (C : Set (EuclideanSpace ℝ (Fin 2)))
    (v d : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (0 : ℝ) δ, v + t • d ∈ C

/-- **Quick vertex witnesses coverage theorem (`main.tex`, Section 3, line 236)**:
if `L : Fin m → AffineLine2D` covers `frontier P ∪ ⋃ C ∈ 𝒞, frontier C` and `𝒮 ⊆ 𝒞` covers
one infinitesimal ray `(v, d)` in every angular sector around `v` formed by the lines through
`v` inside `P` (under general position, these are precisely the lines of edges incident to
`v`), then `𝒮` achieves the exact same local vertex coverage `∃ ε > 0, P ∩ ball v ε ⊆ ⋃ 𝒮`. -/
theorem quickVertexWitnesses_cover_nhds
    {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hPreg : closure (interior P) = P)
    {𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hclosed : ∀ C ∈ 𝒞, IsClosed C)
    {m : ℕ} (L : Fin m → AffineLine2D)
    (hLcov : frontier P ∪ ⋃ C ∈ 𝒞, frontier C ⊆ ⋃ i : Fin m, (L i).locus)
    (v : EuclideanSpace ℝ (Fin 2))
    {𝒮 : Finset (Set (EuclideanSpace ℝ (Fin 2)))} (h𝒮 : 𝒮 ⊆ 𝒞)
    (hQuick : ∀ σ : Fin m → Bool, (signCell L σ ∩ P).Nonempty → v ∈ closure (signCell L σ) →
      ∃ d : EuclideanSpace ℝ (Fin 2),
        (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ t ∈ Ioo (0 : ℝ) δ₀, v + t • d ∈ signCell L σ) ∧
        ∃ C ∈ 𝒮, CoversRayAt C v d) :
    ∃ ε : ℝ, 0 < ε ∧ P ∩ Metric.ball v ε ⊆ ⋃ C ∈ 𝒮, C := by
  classical
  -- Extract a concrete point witness inside every relevant vertex-adjacent cell from each
  -- covered ray `(v, d)` and invoke `vertexWitnesses_cover_nhds`!
  let vertCells : Finset (Fin m → Bool) :=
    Finset.univ.filter fun σ ↦ (signCell L σ ∩ P).Nonempty ∧ v ∈ closure (signCell L σ)
  have hex_w : ∀ σ ∈ vertCells, ∃ w : EuclideanSpace ℝ (Fin 2),
      w ∈ signCell L σ ∧ w ∈ ⋃ C ∈ 𝒮, C := by
    intro σ hσ
    obtain ⟨hne, hvcl⟩ := (Finset.mem_filter.mp hσ).2
    obtain ⟨d, ⟨δ₀, hδ₀, hd_cell⟩, C, hCS, ⟨δ₁, hδ₁, hd_C⟩⟩ := hQuick σ hne hvcl
    let t : ℝ := min δ₀ δ₁ / 2
    have ht_pos : 0 < t := half_pos (lt_min hδ₀ hδ₁)
    have ht_lt0 : t < δ₀ := by dsimp only [t]; linarith [min_le_left δ₀ δ₁]
    have ht_lt1 : t < δ₁ := by dsimp only [t]; linarith [min_le_right δ₀ δ₁]
    exact ⟨v + t • d, hd_cell t ⟨ht_pos, ht_lt0⟩, mem_iUnion₂.mpr ⟨C, hCS, hd_C t ⟨ht_pos, ht_lt1⟩⟩⟩
  let W : Finset (EuclideanSpace ℝ (Fin 2)) :=
    vertCells.attach.image fun σ ↦ (hex_w σ.1 σ.2).choose
  refine vertexWitnesses_cover_nhds hPreg hclosed L hLcov v (W := W) ?_ h𝒮 ?_
  · intro σ hne hvcl
    have hσ : σ ∈ vertCells := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hvcl⟩
    refine ⟨(hex_w σ hσ).choose, Finset.mem_image.mpr ⟨⟨σ, hσ⟩, Finset.mem_attach _ _, rfl⟩,
      (hex_w σ hσ).choose_spec.1⟩
  · intro w hw
    rcases Finset.mem_image.mp (by exact_mod_cast hw) with ⟨σ, _, rfl⟩
    exact (hex_w σ.1 σ.2).choose_spec.2

/-- **No-collinearity criterion (`main.tex`, Section 3, line 236)**: if every edge in a
collection has endpoints in a vertex set `S_verts` with no three distinct collinear points,
then no edge can pass through a vertex `v ∈ S_verts` without being incident to `v`. -/
theorem mem_edge_endpoints_of_not_collinear
    {S_verts : Set (EuclideanSpace ℝ (Fin 2))}
    (hgen : ∀ a ∈ S_verts, ∀ b ∈ S_verts, ∀ c ∈ S_verts,
      a ≠ b → a ≠ c → b ≠ c → planarDet (b - a) (c - a) ≠ 0)
    {u w v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ S_verts) (hw : w ∈ S_verts) (hv : v ∈ S_verts) (huw : u ≠ w)
    (hmem : v ∈ segment ℝ u w) :
    v = u ∨ v = w := by
  by_contra hne
  push Not at hne
  rcases hmem with ⟨a, b, _, _, hab, hveq⟩
  apply hgen u hu w hw v hv huw hne.1.symm hne.2.symm
  have hv0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hveq
  have hv1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hveq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hv0 hv1
  have ha' : a = 1 - b := by linarith
  rw [planarDet_eq]
  simp only [PiLp.sub_apply]
  rw [← hv0, ← hv1, ha']
  ring

/-! ### Quadratic Witness Lower Bound for Arbitrary Collections (`main.tex`, Section 5, line 328) -/

/-- The `n × n` square `[0, n] × [0, n]` used for the quadratic witness lower bound
(`main.tex`, Section 5, line 328). -/
def quadGridPolygon (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  axisRect 0 (n : ℝ) 0 (n : ℝ)

/-- Explicit collection of at most `4n + 1` convex rectangles covering `[0, n]²` such that
for every grid cell `(i, j) ∈ Fin n × Fin n`, four rectangles in the collection cover
everything except the open unit square `(i, i + 1) × (j, j + 1)`. -/
noncomputable def quadGridCollection (n : ℕ) :
    Finset (Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  let lefts : Finset (Set (EuclideanSpace ℝ (Fin 2))) :=
    Finset.univ.image fun i : Fin n ↦ axisRect 0 (i.1 : ℝ) 0 (n : ℝ)
  let rights : Finset (Set (EuclideanSpace ℝ (Fin 2))) :=
    Finset.univ.image fun i : Fin n ↦ axisRect ((i.1 : ℝ) + 1) (n : ℝ) 0 (n : ℝ)
  let bots : Finset (Set (EuclideanSpace ℝ (Fin 2))) :=
    Finset.univ.image fun j : Fin n ↦ axisRect 0 (n : ℝ) 0 (j.1 : ℝ)
  let tops : Finset (Set (EuclideanSpace ℝ (Fin 2))) :=
    Finset.univ.image fun j : Fin n ↦ axisRect 0 (n : ℝ) ((j.1 : ℝ) + 1) (n : ℝ)
  exact insert (quadGridPolygon n) (lefts ∪ rights ∪ bots ∪ tops)

/-- `quadGridCollection n` is a valid convex cover of `quadGridPolygon n`. -/
theorem isConvexCover_quadGridCollection (n : ℕ) :
    IsConvexCover (quadGridPolygon n) (quadGridCollection n) := by
  classical
  rw [isConvexCover_iff]
  constructor
  · intro C hC
    simp only [quadGridCollection, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hC
    rcases hC with rfl | (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · exact ⟨isConvexPolygon_axisRect (Nat.cast_nonneg n) (Nat.cast_nonneg n), Subset.rfl⟩
    · refine ⟨isConvexPolygon_axisRect (Nat.cast_nonneg i.1) (Nat.cast_nonneg n), fun p hp ↦ ?_⟩
      rw [quadGridPolygon]
      rw [mem_axisRect_iff] at hp ⊢
      have hi : (i.1 : ℝ) ≤ n := by exact_mod_cast i.2.le
      exact ⟨hp.1, hp.2.1.trans hi, hp.2.2.1, hp.2.2.2⟩
    · have hi : (i.1 : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt i.2
      refine ⟨isConvexPolygon_axisRect hi (Nat.cast_nonneg n), fun p hp ↦ ?_⟩
      rw [quadGridPolygon]
      rw [mem_axisRect_iff] at hp ⊢
      exact ⟨le_trans (by positivity) hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
    · refine ⟨isConvexPolygon_axisRect (Nat.cast_nonneg n) (Nat.cast_nonneg j.1), fun p hp ↦ ?_⟩
      rw [quadGridPolygon]
      rw [mem_axisRect_iff] at hp ⊢
      have hj : (j.1 : ℝ) ≤ n := by exact_mod_cast j.2.le
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans hj⟩
    · have hj : (j.1 : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt j.2
      refine ⟨isConvexPolygon_axisRect (Nat.cast_nonneg n) hj, fun p hp ↦ ?_⟩
      rw [quadGridPolygon]
      rw [mem_axisRect_iff] at hp ⊢
      exact ⟨hp.1, hp.2.1, le_trans (by positivity) hp.2.2.1, hp.2.2.2⟩
  · intro x hx
    exact mem_iUnion₂.mpr ⟨quadGridPolygon n, by simp [quadGridCollection], hx⟩

/-- Linear cardinality bound `|quadGridCollection n| ≤ 4n + 1`. -/
theorem card_quadGridCollection_le (n : ℕ) :
    (quadGridCollection n).card ≤ 4 * n + 1 := by
  classical
  let lefts : Finset (Set (EuclideanSpace ℝ (Fin 2))) :=
    Finset.univ.image fun i : Fin n ↦ axisRect 0 (i.1 : ℝ) 0 (n : ℝ)
  let rights : Finset (Set (EuclideanSpace ℝ (Fin 2))) :=
    Finset.univ.image fun i : Fin n ↦ axisRect ((i.1 : ℝ) + 1) (n : ℝ) 0 (n : ℝ)
  let bots : Finset (Set (EuclideanSpace ℝ (Fin 2))) :=
    Finset.univ.image fun j : Fin n ↦ axisRect 0 (n : ℝ) 0 (j.1 : ℝ)
  let tops : Finset (Set (EuclideanSpace ℝ (Fin 2))) :=
    Finset.univ.image fun j : Fin n ↦ axisRect 0 (n : ℝ) ((j.1 : ℝ) + 1) (n : ℝ)
  have hEq : quadGridCollection n = insert (quadGridPolygon n) (lefts ∪ rights ∪ bots ∪ tops) :=
    rfl
  rw [hEq]
  have h1 : lefts.card ≤ n := Finset.card_image_le.trans (by simp)
  have h2 : rights.card ≤ n := Finset.card_image_le.trans (by simp)
  have h3 : bots.card ≤ n := Finset.card_image_le.trans (by simp)
  have h4 : tops.card ≤ n := Finset.card_image_le.trans (by simp)
  have hins := Finset.card_insert_le (quadGridPolygon n) (lefts ∪ rights ∪ bots ∪ tops)
  have hu1 := Finset.card_union_le lefts rights
  have hu2 := Finset.card_union_le (lefts ∪ rights) bots
  have hu3 := Finset.card_union_le (lefts ∪ rights ∪ bots) tops
  omega

/-- **Quadratic witness lower bound (`main.tex`, Section 5, line 328)**:
for every `n : ℕ` and every exact witness set `W` of `(quadGridPolygon n, quadGridCollection n)`,
we have `n² ≤ |W|` (while `|quadGridCollection n| ≤ 4n + 1`). -/
theorem quadGrid_witness_card_ge (n : ℕ) {W : Finset (EuclideanSpace ℝ (Fin 2))}
    (hW : IsExactWitnessSet (quadGridPolygon n) (quadGridCollection n) W) :
    n ^ 2 ≤ W.card := by
  classical
  have hcell_witness : ∀ c : Fin n × Fin n, ∃ w ∈ W,
      (c.1.1 : ℝ) < w 0 ∧ w 0 < (c.1.1 : ℝ) + 1 ∧
      (c.2.1 : ℝ) < w 1 ∧ w 1 < (c.2.1 : ℝ) + 1 := by
    intro ⟨i, j⟩
    let Lᵢ := axisRect 0 (i.1 : ℝ) 0 (n : ℝ)
    let Rᵢ := axisRect ((i.1 : ℝ) + 1) (n : ℝ) 0 (n : ℝ)
    let Bⱼ := axisRect 0 (n : ℝ) 0 (j.1 : ℝ)
    let Tⱼ := axisRect 0 (n : ℝ) ((j.1 : ℝ) + 1) (n : ℝ)
    let 𝒮 : Finset (Set (EuclideanSpace ℝ (Fin 2))) := {Lᵢ, Rᵢ, Bⱼ, Tⱼ}
    have h𝒮_sub : 𝒮 ⊆ quadGridCollection n := by
      intro C hC
      simp only [𝒮, Finset.mem_insert, Finset.mem_singleton] at hC
      simp only [quadGridCollection, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      rcases hC with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
      · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
      · exact Or.inr (Or.inl (Or.inr ⟨j, rfl⟩))
      · exact Or.inr (Or.inr ⟨j, rfl⟩)
    have hmid_in_P : pt ((i.1 : ℝ) + 1 / 2) ((j.1 : ℝ) + 1 / 2) ∈ quadGridPolygon n := by
      rw [quadGridPolygon, mem_axisRect_iff]
      have hi : (i.1 : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt i.2
      have hj : (j.1 : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt j.2
      simp only [pt_zero, pt_one]
      exact ⟨by positivity, by linarith, by positivity, by linarith⟩
    have hnot_cov_P : ¬ quadGridPolygon n ⊆ ⋃ C ∈ 𝒮, C := by
      intro hcov
      rcases mem_iUnion₂.mp (hcov hmid_in_P) with ⟨C, hCS, hmidC⟩
      simp only [𝒮, Finset.mem_insert, Finset.mem_singleton] at hCS
      rcases hCS with rfl | rfl | rfl | rfl <;>
        · rw [mem_axisRect_iff] at hmidC
          simp only [pt_zero, pt_one] at hmidC
          linarith
    have hnot_cov_W : ¬ (W : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ C ∈ 𝒮, C := fun h ↦
      hnot_cov_P ((isExactWitnessSet_iff.mp hW).2 𝒮 h𝒮_sub h)
    rw [not_subset] at hnot_cov_W
    obtain ⟨w, hwW, hwNotS⟩ := hnot_cov_W
    have hwP : w ∈ quadGridPolygon n := (isExactWitnessSet_iff.mp hW).1 hwW
    rw [quadGridPolygon, mem_axisRect_iff] at hwP
    refine ⟨w, by exact_mod_cast hwW, ?_, ?_, ?_, ?_⟩
    · by_contra hle
      push Not at hle
      exact hwNotS (mem_iUnion₂.mpr ⟨Lᵢ, by simp [𝒮],
        mem_axisRect_iff.mpr ⟨hwP.1, hle, hwP.2.2.1, hwP.2.2.2⟩⟩)
    · by_contra hge
      push Not at hge
      exact hwNotS (mem_iUnion₂.mpr ⟨Rᵢ, by simp [𝒮],
        mem_axisRect_iff.mpr ⟨hge, hwP.2.1, hwP.2.2.1, hwP.2.2.2⟩⟩)
    · by_contra hle
      push Not at hle
      exact hwNotS (mem_iUnion₂.mpr ⟨Bⱼ, by simp [𝒮],
        mem_axisRect_iff.mpr ⟨hwP.1, hwP.2.1, hwP.2.2.1, hle⟩⟩)
    · by_contra hge
      push Not at hge
      exact hwNotS (mem_iUnion₂.mpr ⟨Tⱼ, by simp [𝒮],
        mem_axisRect_iff.mpr ⟨hwP.1, hwP.2.1, hge, hwP.2.2.2⟩⟩)
  let f : Fin n × Fin n → EuclideanSpace ℝ (Fin 2) := fun c ↦ (hcell_witness c).choose
  have hf_mem : ∀ c : Fin n × Fin n, f c ∈ W := fun c ↦ (hcell_witness c).choose_spec.1
  have hf_inj : Function.Injective f := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    have h₁ := (hcell_witness (i₁, j₁)).choose_spec.2
    have h₂ := (hcell_witness (i₂, j₂)).choose_spec.2
    change (i₁.1 : ℝ) < f (i₁, j₁) 0 ∧ f (i₁, j₁) 0 < (i₁.1 : ℝ) + 1 ∧
      (j₁.1 : ℝ) < f (i₁, j₁) 1 ∧ f (i₁, j₁) 1 < (j₁.1 : ℝ) + 1 at h₁
    change (i₂.1 : ℝ) < f (i₂, j₂) 0 ∧ f (i₂, j₂) 0 < (i₂.1 : ℝ) + 1 ∧
      (j₂.1 : ℝ) < f (i₂, j₂) 1 ∧ f (i₂, j₂) 1 < (j₂.1 : ℝ) + 1 at h₂
    rw [heq] at h₁
    have hi_eq : i₁.1 = i₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (i₁.1 : ℝ) + 1 ≤ (i₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith [h₁.2.1, h₂.1]
      · have hle : (i₂.1 : ℝ) + 1 ≤ (i₁.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith [h₂.2.1, h₁.1]
    have hj_eq : j₁.1 = j₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith [h₁.2.2.2, h₂.2.2.1]
      · have hle : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith [h₂.2.2.2, h₁.2.2.1]
    exact Prod.ext (Fin.ext hi_eq) (Fin.ext hj_eq)
  have hsub : (Finset.univ : Finset (Fin n × Fin n)).image f ⊆ W := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨c, _, rfl⟩
    exact hf_mem c
  calc n ^ 2
      = Fintype.card (Fin n × Fin n) := by simp [pow_two]
    _ = ((Finset.univ : Finset (Fin n × Fin n)).image f).card := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
    _ ≤ W.card := Finset.card_le_card hsub

end Papers.arxiv_2303_07696

end

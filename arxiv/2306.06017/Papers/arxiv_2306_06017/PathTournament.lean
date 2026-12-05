module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Elise Dettling, Darren B. Parker, "The
   Lights Out Game on Directed Graphs", arXiv:2306.06017, https://arxiv.org/abs/2306.06017v1, DOI:
   https://doi.org/10.2140/involve.2026.19.33. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06017.PathMatrix
public import Papers.arxiv_2306_06017.PrefixToggling

/-!
# Winnability in Strongly Connected Tournaments with Directed-Path Feedback Arc Sets

This module formalizes Theorem 5.2 from Section 5 of
T. Elise Dettling and Darren B. Parker, *The Lights Out Game on Directed Graphs*
(`arXiv:2306.06017v1`), together with a non-degenerate $7$-vertex intended-domain witness,
verified under standard Lean axioms inside `namespace Papers.arxiv_2306_06017`:

1. **Winnability criterion for directed-path feedback tournaments**:
   `isAlwaysWinnable_iff_gcd_fib_eq_one` (and its inline-cardinality specialization
   `isAlwaysWinnable_iff_gcd_fib_ncard_eq_one`), proving that if `D` is a strongly connected
   finite tournament and `S` is a minimum feedback arc set of `D` of cardinality `m` whose
   arc-induced subdigraph `arcInduced D S` is a directed path, then `D` is `k`-Always Winnable if
   and only if `Nat.gcd k (Nat.fib (m + 2)) = 1`.
2. **Non-degenerate intended-domain witness on `Fin 7`**:
   `pathFeedbackTournamentFinSeven`, a strongly connected $7$-vertex tournament whose minimum
   feedback arc set `pathFeedbackArcSetFinSeven = {(6, 4), (4, 2), (2, 0)}` of cardinality `3`
   arc-induces a directed path on `4` vertices and is certified minimal via three arc-disjoint
   directed $3$-cycles, satisfying `IsAlwaysWinnable ... 2`, `IsAlwaysWinnable ... 3`, and
   `¬ IsAlwaysWinnable ... 5` (`F_{3+2} = 5`).

## Main declarations

- `Papers.arxiv_2306_06017.isAlwaysWinnable_iff_gcd_fib_eq_one`,
  `Papers.arxiv_2306_06017.isAlwaysWinnable_iff_gcd_fib_ncard_eq_one`
- `Papers.arxiv_2306_06017.pathFeedbackArcSetFinSeven`,
  `Papers.arxiv_2306_06017.pathFeedbackTournamentFinSeven`,
  `Papers.arxiv_2306_06017.isTournament_pathFeedbackTournamentFinSeven`,
  `Papers.arxiv_2306_06017.isStronglyConnected_pathFeedbackTournamentFinSeven`,
  `Papers.arxiv_2306_06017.feedbackArcSetOf_refl_pathFeedbackTournamentFinSeven`,
  `Papers.arxiv_2306_06017.isMinFeedbackArcSet_pathFeedbackTournamentFinSeven`,
  `Papers.arxiv_2306_06017.isDirectedPathDigraph_arcInduced_pathFeedbackTournamentFinSeven`,
  `Papers.arxiv_2306_06017.pathFeedbackTournamentFinSeven_witness`

## Source correspondence

- `Dettling-Parker_arXiv.tex` (`arXiv:2306.06017v1`):
  - Section 5, Theorem 5.2 (`\label{paththm}`, `lines 295–324`):
    `isAlwaysWinnable_iff_gcd_fib_eq_one`, `isAlwaysWinnable_iff_gcd_fib_ncard_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_06017

open Digraph Finset Function Relation
open scoped Matrix

/-! ### 1. Winnability Criterion for Directed-Path Feedback Tournaments -/

section PathTournamentHelpers

private lemma isUnit_matrix_iff_forall_exists_mulVec {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (A : Matrix n n R) :
    IsUnit A ↔ ∀ b : n → R, ∃ x : n → R, A *ᵥ x = b := by
  refine ⟨fun hUnit b ↦ ?_, fun hsurj ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hUnit
    refine ⟨(↑u⁻¹ : Matrix n n R) *ᵥ b, ?_⟩
    rw [← hu, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  · have hex : ∀ j : n, ∃ x : n → R, A *ᵥ x = Pi.single j 1 := fun j ↦ hsurj (Pi.single j 1)
    let B : Matrix n n R := Matrix.of fun i j ↦ Classical.choose (hex j) i
    have hAB : A * B = 1 := by
      ext i j
      have hcol : (A * B) i j = (A *ᵥ Classical.choose (hex j)) i := rfl
      rw [hcol, Classical.choose_spec (hex j), Pi.single_apply, Matrix.one_apply, eq_comm]
    have hdet : A.det * B.det = 1 := by
      rw [← Matrix.det_mul, hAB, Matrix.det_one]
    exact (isUnit_matrix_iff_isUnit_det A).mpr (.of_mul_eq_one B.det hdet)

private lemma applyToggles_add_zero {V : Type*} [Fintype V] (D : Digraph V) {k : ℕ}
    (x y : V → ZMod k) :
    applyToggles D (x + y) 0 = applyToggles D x 0 + applyToggles D y 0 := by
  simp only [applyToggles_eq_add_vecMul, zero_add, Matrix.add_vecMul]

private lemma applyToggles_sum_zero {V ι : Type*} [Fintype V] (D : Digraph V) {k : ℕ}
    (s : Finset ι) (f : ι → V → ZMod k) :
    applyToggles D (∑ i ∈ s, f i) 0 = ∑ i ∈ s, applyToggles D (f i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, applyToggles_add_zero, ih, Finset.sum_insert has]

private lemma applyToggles_eq_add_applyToggles_zero {V : Type*} [Fintype V] (D : Digraph V)
    {k : ℕ} (x lam : V → ZMod k) :
    applyToggles D x lam = lam + applyToggles D x 0 := by
  simp only [applyToggles_eq_add_vecMul, zero_add]

/-- Extract the index sequence `p : Fin (m + 1) → Fin (Fintype.card V)` along `σ` parameterizing a
nonempty directed-path feedback arc set `S`. -/
private lemma exists_path_indices_of_isDirectedPathDigraph {V : Type*} [Fintype V] {D : Digraph V}
    {σ : Fin (Fintype.card V) ≃ V} {S : Set (V × V)} (hS : feedbackArcSetOf D σ = S)
    (hpath : IsDirectedPathDigraph (arcInduced D S)) {m : ℕ} (hm : S.ncard = m)
    (hm_pos : 1 ≤ m) :
    ∃ p : Fin (m + 1) → Fin (Fintype.card V),
      Injective p ∧
      arcIncidentVerts S = Set.range (fun a : Fin (m + 1) ↦ σ (p a)) ∧
      S = Set.range (fun t : Fin m ↦ (σ (p t.succ), σ (p t.castSucc))) := by
  have hsub : S ⊆ D.arcSet := hS ▸ feedbackArcSetOf_subset_arcSet D σ
  obtain ⟨r, u, hu⟩ := isDirectedPathDigraph_iff.mp hpath
  have huS : ∀ a b : Fin r, ((u a).1, (u b).1) ∈ S ↔ (a : ℕ) + 1 = (b : ℕ) :=
    fun a b ↦ (arcInduced_adj_of_subset hsub (u a) (u b)).symm.trans (hu a b)
  obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := (Set.ncard_pos (Set.toFinite S)).mp (hm ▸ hm_pos)
  have hr2 : 2 ≤ r := by
    let a₀ := u.symm ⟨x₀, mem_arcIncidentVerts_left hxy₀⟩
    let b₀ := u.symm ⟨y₀, mem_arcIncidentVerts_right hxy₀⟩
    have hab : (a₀ : ℕ) + 1 = (b₀ : ℕ) := (huS a₀ b₀).mp (by simp [a₀, b₀, hxy₀])
    have hb_lt := b₀.isLt
    omega
  let m₀ := r - 1
  have hr_eq : m₀ + 1 = r := by omega
  let u' : Fin (m₀ + 1) ≃ arcIncidentVerts S := (finCongr hr_eq).trans u
  have hu'S : ∀ a b : Fin (m₀ + 1), ((u' a).1, (u' b).1) ∈ S ↔ (a : ℕ) + 1 = (b : ℕ) :=
    fun a b ↦ huS (finCongr hr_eq a) (finCongr hr_eq b)
  let f : Fin m₀ → V × V := fun a ↦ ((u' a.castSucc).1, (u' a.succ).1)
  have hf_range : Set.range f = S := by
    ext ⟨x, y⟩
    simp only [Set.mem_range, f]
    refine ⟨fun ⟨a, ha⟩ ↦ ha ▸ (hu'S a.castSucc a.succ).mpr rfl, fun hxy ↦ ?_⟩
    let a := u'.symm ⟨x, mem_arcIncidentVerts_left hxy⟩
    let b := u'.symm ⟨y, mem_arcIncidentVerts_right hxy⟩
    have hab : (a : ℕ) + 1 = (b : ℕ) := (hu'S a b).mp (by simp [a, b, hxy])
    have hb_lt := b.isLt
    let t : Fin m₀ := ⟨a.1, by omega⟩
    exact ⟨t, Prod.ext (by simp [show t.castSucc = a from Fin.ext rfl, a])
      (by simp [show t.succ = b from Fin.ext hab, b])⟩
  have hf_inj : Injective f := fun a₁ a₂ heq ↦
    Fin.castSucc_injective m₀ (u'.injective (Subtype.ext (congrArg Prod.fst heq)))
  have hrm_eq : m + 1 = r := by
    have hcard : (Set.range f).ncard = m₀ := by
      rw [Set.ncard_range_of_injective hf_inj, Nat.card_fin]
    rw [hf_range, hm] at hcard
    omega
  let uM : Fin (m + 1) ≃ arcIncidentVerts S := (finCongr hrm_eq).trans u
  have huMS : ∀ a b : Fin (m + 1), ((uM a).1, (uM b).1) ∈ S ↔ (a : ℕ) + 1 = (b : ℕ) :=
    fun a b ↦ huS (finCongr hrm_eq a) (finCongr hrm_eq b)
  let p : Fin (m + 1) → Fin (Fintype.card V) := fun a ↦ σ.symm (uM a.rev).1
  have hσp : ∀ a : Fin (m + 1), σ (p a) = (uM a.rev).1 := fun a ↦ σ.apply_symm_apply _
  have hp_inj : Injective p := fun a₁ a₂ heq ↦ Fin.rev_injective (uM.injective (Subtype.ext (by
    simp only [p] at heq; simpa using congrArg σ heq)))
  refine ⟨p, hp_inj, ?_, ?_⟩
  · ext x
    simp only [Set.mem_range]
    exact ⟨fun hx ↦ ⟨(uM.symm ⟨x, hx⟩).rev, by rw [hσp]; simp⟩,
      fun ⟨a, ha⟩ ↦ ha ▸ hσp a ▸ (uM a.rev).2⟩
  · ext ⟨x, y⟩
    simp only [Set.mem_range, Prod.mk.injEq]
    refine ⟨fun hxy ↦ ?_, ?_⟩
    · let a := uM.symm ⟨x, mem_arcIncidentVerts_left hxy⟩
      let b := uM.symm ⟨y, mem_arcIncidentVerts_right hxy⟩
      have hab : (a : ℕ) + 1 = (b : ℕ) := (huMS a b).mp (by simp [a, b, hxy])
      have hb_lt := b.isLt
      let t : Fin m := ⟨m - b.1, by omega⟩
      have ht_succ : t.succ.rev = a := Fin.ext (by simp only [t, Fin.val_rev, Fin.val_succ]; omega)
      have ht_cast : t.castSucc.rev = b :=
        Fin.ext (by simp only [t, Fin.val_rev, Fin.val_castSucc]; omega)
      exact ⟨t, by rw [hσp, ht_succ]; simp [a], by rw [hσp, ht_cast]; simp [b]⟩
    · rintro ⟨t, rfl, rfl⟩
      rw [hσp, hσp, huMS]
      simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
      have := t.isLt
      omega

private lemma strictMono_and_gap_of_step_gap {m n : ℕ} {p : Fin (m + 1) → Fin n}
    (hstep : ∀ t : Fin m, (p t.castSucc : ℕ) + 2 ≤ (p t.succ : ℕ)) :
    StrictMono p ∧ ∀ ⦃a b : Fin (m + 1)⦄, a < b → (p a : ℕ) + 2 ≤ (p b : ℕ) := by
  have hgap : ∀ (d : ℕ) (a b : Fin (m + 1)),
      (b : ℕ) - (a : ℕ) = d → a < b → (p a : ℕ) + 2 ≤ (p b : ℕ) := by
    intro d
    induction d with
    | zero =>
      intro a b hd hab
      have hlt : (a : ℕ) < (b : ℕ) := hab
      omega
    | succ d ih =>
      intro a b hd hab
      have hlt : (a : ℕ) < (b : ℕ) := hab
      rcases eq_or_ne d 0 with rfl | hd_ne
      · let t : Fin m := ⟨a.1, by have := b.isLt; omega⟩
        have hta : t.castSucc = a := Fin.ext rfl
        have htb : t.succ = b := Fin.ext (by simp [t]; omega)
        simpa [hta, htb] using hstep t
      · let c : Fin (m + 1) := ⟨b.1 - 1, by have := b.isLt; omega⟩
        let t : Fin m := ⟨b.1 - 1, by have := b.isLt; omega⟩
        have htc : t.castSucc = c := Fin.ext rfl
        have htb : t.succ = b := Fin.ext (by simp [t]; omega)
        have hac : a < c := by rw [Fin.lt_def]; simp [c]; omega
        have h1 := ih a c (by simp [c]; omega) hac
        have h2 : (p c : ℕ) + 2 ≤ (p b : ℕ) := by simpa [htc, htb] using hstep t
        omega
  exact ⟨fun a b hab ↦ by have := hgap _ a b rfl hab; rw [Fin.lt_def]; omega,
    fun a b hab ↦ hgap _ a b rfl hab⟩

/-- In a tournament `D` with feedback arc set `S = feedbackArcSetOf D σ`, adjacency
`D.Adj (σ i) (σ j)` is determined by index order and membership in `S`. -/
private lemma adj_apply_iff_of_feedbackArcSetOf {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {σ : Fin (Fintype.card V) ≃ V} {S : Set (V × V)}
    (hS : feedbackArcSetOf D σ = S) (i j : Fin (Fintype.card V)) :
    D.Adj (σ i) (σ j) ↔ (i < j ∧ (σ j, σ i) ∉ S) ∨ (j < i ∧ (σ i, σ j) ∈ S) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hne : σ i ≠ σ j := σ.injective.ne hij.ne
    have hnot : ¬ j < i := not_lt_of_gt hij
    rw [hD.adj_iff_not_adj hne]
    have hmem : (σ j, σ i) ∈ S ↔ D.Adj (σ j) (σ i) := by
      rw [← hS, apply_mem_feedbackArcSetOf_iff]
      exact and_iff_left hij
    simp [hij, hnot, hmem]
  · simp [hD.isLoopless.not_adj_self]
  · have hnot : ¬ i < j := not_lt_of_gt hji
    have hmem : (σ i, σ j) ∈ S ↔ D.Adj (σ i) (σ j) := by
      rw [← hS, apply_mem_feedbackArcSetOf_iff]
      exact and_iff_left hji
    simp [hji, hnot, hmem]

/-- Pointwise effect of toggling `Pi.single (σ (p t.castSucc)) c + Pi.single (σ (q t)) (-c)` at any
vertex `σ j` in a tournament with directed-path feedback arc set `S`. -/
private lemma applyToggles_pairToggle_zero {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsTournament) {σ : Fin (Fintype.card V) ≃ V} {S : Set (V × V)}
    (hS : feedbackArcSetOf D σ = S) {m : ℕ} {p : Fin (m + 1) → Fin (Fintype.card V)}
    (hp_mono : StrictMono p)
    (hinc : arcIncidentVerts S = Set.range (fun a : Fin (m + 1) ↦ σ (p a)))
    (hS_range : S = Set.range (fun s : Fin m ↦ (σ (p s.succ), σ (p s.castSucc))))
    {q : Fin m → Fin (Fintype.card V)}
    (hq_val : ∀ t : Fin m, (q t : ℕ) = (p t.castSucc : ℕ) + 1)
    (hgap : ∀ t : Fin m, (p t.castSucc : ℕ) + 2 ≤ (p t.succ : ℕ))
    {k : ℕ} (t : Fin m) (c : ZMod k) (j : Fin (Fintype.card V)) :
    applyToggles D (Pi.single (σ (p t.castSucc)) c + Pi.single (σ (q t)) (-c)) 0 (σ j) =
      (if ∃ s : Fin m, (s : ℕ) + 1 = (t : ℕ) ∧ j = p s.castSucc then c else 0) +
        (if j = p t.castSucc then c else 0) +
        (if j = p t.succ then -c else 0) := by
  classical
  have hp_inj : Injective p := hp_mono.injective
  have hpt_lt_qt : p t.castSucc < q t := by
    rw [Fin.lt_def, hq_val t]
    omega
  have hqt_lt_ps : q t < p t.succ := by
    rw [Fin.lt_def, hq_val t]
    have := hgap t
    omega
  have hqt_not_inc : σ (q t) ∉ arcIncidentVerts S := by
    rw [hinc, Set.mem_range]
    rintro ⟨a, ha⟩
    have heq : p a = q t := σ.injective ha
    rcases le_or_gt a t.castSucc with hle | hgt
    · have := hp_mono.monotone hle
      exact not_lt_of_ge this (heq ▸ hpt_lt_qt)
    · have hsucc : t.succ ≤ a := hgt
      have := hp_mono.monotone hsucc
      exact not_lt_of_ge this (heq ▸ hqt_lt_ps)
  have hqt_not_left : ∀ w : V, (σ (q t), w) ∉ S :=
    fun w hw ↦ hqt_not_inc (mem_arcIncidentVerts_left hw)
  have hqt_not_right : ∀ u : V, (u, σ (q t)) ∉ S :=
    fun u hu ↦ hqt_not_inc (mem_arcIncidentVerts_right hu)
  rw [applyToggles_add_zero, Pi.add_apply, applyToggles_single, applyToggles_single, Pi.zero_apply,
    zero_add, zero_add]
  simp only [σ.injective.eq_iff, adj_apply_iff_of_feedbackArcSetOf hD hS (p t.castSucc) j,
    adj_apply_iff_of_feedbackArcSetOf hD hS (q t) j]
  rcases lt_trichotomy j (p t.castSucc) with hj_lt | rfl | hj_gt
  · have hj_lt_q : j < q t := hj_lt.trans hpt_lt_qt
    have hne_pt : j ≠ p t.castSucc := hj_lt.ne
    have hne_ps : j ≠ p t.succ := (hj_lt.trans (hp_mono Fin.castSucc_lt_succ)).ne
    have hmem_pt : (σ (p t.castSucc), σ j) ∈ S ↔
        ∃ s : Fin m, (s : ℕ) + 1 = (t : ℕ) ∧ j = p s.castSucc := by
      rw [hS_range, Set.mem_range]
      refine ⟨?_, ?_⟩
      · rintro ⟨s, hs⟩
        have h1 : p s.succ = p t.castSucc := σ.injective (congrArg Prod.fst hs)
        have h2 : p s.castSucc = j := σ.injective (congrArg Prod.snd hs)
        have hst : s.succ = t.castSucc := hp_inj h1
        exact ⟨s, congrArg Fin.val hst, h2.symm⟩
      · rintro ⟨s, hst, rfl⟩
        have hst' : s.succ = t.castSucc := Fin.ext hst
        exact ⟨s, by rw [hst']⟩
    simp [hj_lt, not_lt_of_gt hj_lt, hj_lt.ne', hj_lt_q, not_lt_of_gt hj_lt_q, hj_lt_q.ne',
      hqt_not_left, hne_pt, hne_ps, hmem_pt]
  · have hnot_ex : ¬ ∃ s : Fin m, (s : ℕ) + 1 = (t : ℕ) ∧ p t.castSucc = p s.castSucc := by
      rintro ⟨s, hst, heq⟩
      have hst' : s = t := Fin.castSucc_injective m (hp_inj heq.symm)
      have : (s : ℕ) = (t : ℕ) := congrArg Fin.val hst'
      omega
    have hne_ps : p t.castSucc ≠ p t.succ := (hp_mono Fin.castSucc_lt_succ).ne
    simp [hpt_lt_qt, not_lt_of_gt hpt_lt_qt, hpt_lt_qt.ne', hqt_not_left, hnot_ex, hne_ps]
  · rcases lt_trichotomy j (q t) with hjq_lt | rfl | hjq_gt
    · exfalso
      rw [Fin.lt_def] at hj_gt hjq_lt
      rw [hq_val t] at hjq_lt
      omega
    · have hnot_ex : ¬ ∃ s : Fin m, (s : ℕ) + 1 = (t : ℕ) ∧ q t = p s.castSucc := by
        rintro ⟨s, -, heq⟩
        exact hqt_not_inc (by rw [hinc]; exact ⟨s.castSucc, congrArg σ heq.symm⟩)
      simp [hpt_lt_qt, hqt_not_left, hnot_ex, hpt_lt_qt.ne', hqt_lt_ps.ne]
    · have hmem_right : (σ j, σ (p t.castSucc)) ∈ S ↔ j = p t.succ := by
        rw [hS_range, Set.mem_range]
        refine ⟨?_, fun h ↦ ⟨t, by rw [h]⟩⟩
        rintro ⟨s, hs⟩
        have h1 : p s.succ = j := σ.injective (congrArg Prod.fst hs)
        have h2 : p s.castSucc = p t.castSucc := σ.injective (congrArg Prod.snd hs)
        have hst : s = t := Fin.castSucc_injective m (hp_inj h2)
        rw [← h1, hst]
      have hnot_ex : ¬ ∃ s : Fin m, (s : ℕ) + 1 = (t : ℕ) ∧ j = p s.castSucc := by
        rintro ⟨s, hst, rfl⟩
        have hlt_st : s.castSucc < t.castSucc := by rw [Fin.lt_def]; simp; omega
        exact not_lt_of_gt hj_gt (hp_mono hlt_st)
      by_cases hjs : j = p t.succ
      · subst hjs
        simp [hj_gt, not_lt_of_gt hj_gt, hj_gt.ne, hj_gt.ne', hjq_gt, not_lt_of_gt hjq_gt,
          hjq_gt.ne, hqt_not_right, hmem_right, hnot_ex]
      · simp [hj_gt, not_lt_of_gt hj_gt, hj_gt.ne, hj_gt.ne', hjq_gt, not_lt_of_gt hjq_gt,
          hjq_gt.ne, hqt_not_right, hmem_right, hnot_ex, hjs]

/-- Pointwise effect of toggling the final vertex `σ (p lastIdx.succ)` at any vertex `σ j`. -/
private lemma applyToggles_last_single_zero {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsTournament) {σ : Fin (Fintype.card V) ≃ V} {S : Set (V × V)}
    (hS : feedbackArcSetOf D σ = S) {m : ℕ} {p : Fin (m + 1) → Fin (Fintype.card V)}
    (hp_mono : StrictMono p)
    (hS_range : S = Set.range (fun s : Fin m ↦ (σ (p s.succ), σ (p s.castSucc))))
    (lastIdx : Fin m) (hp_last : (p lastIdx.succ : ℕ) + 1 = Fintype.card V)
    {k : ℕ} (c : ZMod k) (j : Fin (Fintype.card V)) :
    applyToggles D (Pi.single (σ (p lastIdx.succ)) c) 0 (σ j) =
      (if j = p lastIdx.castSucc then c else 0) + (if j = p lastIdx.succ then c else 0) := by
  classical
  have hp_inj : Injective p := hp_mono.injective
  rw [applyToggles_single, Pi.zero_apply, zero_add]
  simp only [σ.injective.eq_iff, adj_apply_iff_of_feedbackArcSetOf hD hS (p lastIdx.succ) j]
  rcases eq_or_ne j (p lastIdx.succ) with rfl | hne
  · have hne' : p lastIdx.succ ≠ p lastIdx.castSucc :=
      (hp_mono Fin.castSucc_lt_succ).ne'
    simp [hne']
  · have hj_lt : j < p lastIdx.succ := by
      rw [Fin.lt_def]
      have hj_bound := j.isLt
      have hne_val : (j : ℕ) ≠ (p lastIdx.succ : ℕ) := Fin.val_ne_iff.mpr hne
      omega
    have hmem : (σ (p lastIdx.succ), σ j) ∈ S ↔ j = p lastIdx.castSucc := by
      rw [hS_range, Set.mem_range]
      refine ⟨?_, fun h ↦ ⟨lastIdx, by rw [h]⟩⟩
      rintro ⟨s, hs⟩
      have h1 : p s.succ = p lastIdx.succ := σ.injective (congrArg Prod.fst hs)
      have h2 : p s.castSucc = j := σ.injective (congrArg Prod.snd hs)
      have hs_eq : s = lastIdx := Fin.succ_injective m (hp_inj h1)
      rw [← h2, hs_eq]
    by_cases hjc : j = p lastIdx.castSucc
    · subst hjc
      simp [hj_lt, not_lt_of_gt hj_lt, hne, hmem]
    · simp [hj_lt, not_lt_of_gt hj_lt, hne, hne.symm, hmem, hjc]

/-- Construct the lifting operator sending head-feedback toggle vectors `X : Fin m → ZMod k` to
global toggle vectors `V → ZMod k` that preserve `0` on non-head feedback vertices and act via
`pathSystemMatrix m (ZMod k)` on head feedback vertices. -/
private lemma exists_liftToggle_of_path_indices {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) {σ : Fin (Fintype.card V) ≃ V} {S : Set (V × V)}
    (hS : feedbackArcSetOf D σ = S) {m : ℕ} {p : Fin (m + 1) → Fin (Fintype.card V)}
    (hp_mono : StrictMono p)
    (hinc : arcIncidentVerts S = Set.range (fun a : Fin (m + 1) ↦ σ (p a)))
    (hS_range : S = Set.range (fun s : Fin m ↦ (σ (p s.succ), σ (p s.castSucc))))
    (hhead_iff : ∀ v : V, IsHeadFeedbackVertex S v ↔ ∃ r : Fin m, v = σ (p r.castSucc))
    (hstep : ∀ t : Fin m, (p t.castSucc : ℕ) + 2 ≤ (p t.succ : ℕ))
    (lastIdx : Fin m) (hlast_idx : (lastIdx : ℕ) + 1 = m)
    (hp_last : (p lastIdx.succ : ℕ) + 1 = Fintype.card V) (k : ℕ) :
    ∃ liftToggle : (Fin m → ZMod k) → (V → ZMod k),
      (∀ (X : Fin m → ZMod k) (r : Fin m), liftToggle X (σ (p r.castSucc)) = X r) ∧
      (∀ (X : Fin m → ZMod k) (v : V),
        ¬ IsHeadFeedbackVertex S v → applyToggles D (liftToggle X) 0 v = 0) ∧
      (∀ (X : Fin m → ZMod k) (r : Fin m),
        applyToggles D (liftToggle X) 0 (σ (p r.castSucc)) =
          (pathSystemMatrix m (ZMod k) *ᵥ X) r) := by
  classical
  have hp_inj : Injective p := hp_mono.injective
  let q : Fin m → Fin (Fintype.card V) := fun t ↦
    ⟨(p t.castSucc : ℕ) + 1, by have := (p t.succ).isLt; have := hstep t; omega⟩
  have hq_val : ∀ t : Fin m, (q t : ℕ) = (p t.castSucc : ℕ) + 1 := fun _ ↦ rfl
  have hqt_not_inc : ∀ t : Fin m, σ (q t) ∉ arcIncidentVerts S := fun t ht_mem ↦ by
    obtain ⟨a, ha⟩ := Set.mem_range.mp (hinc ▸ ht_mem)
    have heq : p a = q t := σ.injective ha
    rcases le_or_gt a t.castSucc with hle | hgt
    · have hle' : (p a : ℕ) ≤ (p t.castSucc : ℕ) := hp_mono.monotone hle
      rw [heq, hq_val t] at hle'; omega
    · have hle' : (p t.succ : ℕ) ≤ (p a : ℕ) := hp_mono.monotone hgt
      have hg := hstep t; rw [heq, hq_val t] at hle'; omega
  let liftToggle : (Fin m → ZMod k) → (V → ZMod k) := fun X ↦
    (∑ t : Fin m, (Pi.single (σ (p t.castSucc)) (X t) + Pi.single (σ (q t)) (-X t))) +
      Pi.single (σ (p lastIdx.succ)) (X lastIdx)
  refine ⟨liftToggle, ?_, ?_, ?_⟩
  · intro X r
    simp only [liftToggle, Pi.add_apply, Finset.sum_apply]
    have hlast_ne : σ (p lastIdx.succ) ≠ σ (p r.castSucc) :=
      σ.injective.ne (hp_inj.ne fun heq ↦ by
        have hv := congrArg Fin.val heq
        simp only [Fin.val_succ, Fin.val_castSucc] at hv; have := r.isLt; omega)
    rw [Pi.single_eq_of_ne hlast_ne.symm, add_zero, Finset.sum_eq_single r]
    · have hqr_ne : σ (q r) ≠ σ (p r.castSucc) := fun heq ↦
        hqt_not_inc r (by rw [heq, hinc]; exact ⟨r.castSucc, rfl⟩)
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hqr_ne.symm, add_zero]
    · intro t _ htr
      have hpt_ne : σ (p t.castSucc) ≠ σ (p r.castSucc) :=
        σ.injective.ne (hp_inj.ne fun heq ↦ htr (Fin.castSucc_injective m heq))
      have hqt_ne : σ (q t) ≠ σ (p r.castSucc) := fun heq ↦
        hqt_not_inc t (by rw [heq, hinc]; exact ⟨r.castSucc, rfl⟩)
      rw [Pi.single_eq_of_ne hpt_ne.symm, Pi.single_eq_of_ne hqt_ne.symm, add_zero]
    · exact fun hr ↦ (hr (Finset.mem_univ r)).elim
  · intro X v hv
    obtain ⟨j, rfl⟩ := σ.surjective v
    have hj_ne : ∀ r : Fin m, j ≠ p r.castSucc := fun r heq ↦
      hv ((hhead_iff (σ j)).mpr ⟨r, congrArg σ heq⟩)
    simp only [liftToggle]
    rw [applyToggles_add_zero, applyToggles_sum_zero, Pi.add_apply, Finset.sum_apply,
      applyToggles_last_single_zero hD hS hp_mono hS_range lastIdx hp_last]
    have hsum_eq : (∑ t : Fin m,
        applyToggles D (Pi.single (σ (p t.castSucc)) (X t) + Pi.single (σ (q t)) (-X t)) 0
          (σ j)) = if j = p lastIdx.succ then -X lastIdx else 0 := by
      rw [Finset.sum_eq_single lastIdx]
      · rw [applyToggles_pairToggle_zero hD hS hp_mono hinc hS_range hq_val hstep]
        have hnot_ex : ¬ ∃ s : Fin m, (s : ℕ) + 1 = (lastIdx : ℕ) ∧ j = p s.castSucc :=
          fun ⟨s, _, heq⟩ ↦ hj_ne s heq
        simp [hnot_ex, hj_ne lastIdx]
      · intro t _ htl
        rw [applyToggles_pairToggle_zero hD hS hp_mono hinc hS_range hq_val hstep]
        have hnot_ex : ¬ ∃ s : Fin m, (s : ℕ) + 1 = (t : ℕ) ∧ j = p s.castSucc :=
          fun ⟨s, _, heq⟩ ↦ hj_ne s heq
        have ht_lt : (t : ℕ) + 1 < m := by
          have := t.isLt
          have hne_val : (t : ℕ) ≠ (lastIdx : ℕ) := Fin.val_ne_iff.mpr htl
          omega
        let r : Fin m := ⟨(t : ℕ) + 1, ht_lt⟩
        have hj_ne_succ : j ≠ p t.succ := congrArg p (Fin.ext rfl) ▸ hj_ne r
        simp [hnot_ex, hj_ne t, hj_ne_succ]
      · exact fun hl ↦ (hl (Finset.mem_univ lastIdx)).elim
    rw [hsum_eq]
    simp only [hj_ne lastIdx, ↓reduceIte, zero_add]
    split_ifs <;> simp
  · intro X r
    simp only [liftToggle]
    rw [applyToggles_add_zero, applyToggles_sum_zero, Pi.add_apply, Finset.sum_apply,
      applyToggles_last_single_zero hD hS hp_mono hS_range lastIdx hp_last]
    have hpr_ne_last : p r.castSucc ≠ p lastIdx.succ := hp_inj.ne fun heq ↦ by
      have hv := congrArg Fin.val heq
      simp only [Fin.val_castSucc, Fin.val_succ] at hv; have := r.isLt; omega
    have hpr_eq_last : (p r.castSucc = p lastIdx.castSucc) ↔ ((r : ℕ) + 1 = m) := by
      refine ⟨fun heq ↦ ?_, fun hrm ↦ ?_⟩
      · rw [Fin.castSucc_injective m (hp_inj heq), hlast_idx]
      · rw [show r = lastIdx from Fin.ext (by omega)]
    have hlast_term :
        (if p r.castSucc = p lastIdx.castSucc then X lastIdx else 0) +
          (if p r.castSucc = p lastIdx.succ then X lastIdx else 0) =
        ∑ t : Fin m, if (r : ℕ) = (t : ℕ) ∧ (r : ℕ) + 1 = m then X t else 0 := by
      simp only [hpr_ne_last, ↓reduceIte, add_zero, hpr_eq_last]
      rw [Finset.sum_eq_single r]
      · by_cases hrm : (r : ℕ) + 1 = m
        · simp [show r = lastIdx from Fin.ext (by omega), hlast_idx]
        · simp [hrm]
      · intro t _ htr; simp [Fin.val_ne_iff.mpr htr.symm]
      · exact fun hr ↦ (hr (Finset.mem_univ r)).elim
    rw [hlast_term, ← Finset.sum_add_distrib, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [applyToggles_pairToggle_zero hD hS hp_mono hinc hS_range hq_val hstep]
    have hex_iff : (∃ s : Fin m, (s : ℕ) + 1 = (t : ℕ) ∧ p r.castSucc = p s.castSucc) ↔
        (r : ℕ) + 1 = (t : ℕ) :=
      ⟨fun ⟨s, hst, heq⟩ ↦ Fin.castSucc_injective m (hp_inj heq) ▸ hst,
        fun hrt ↦ ⟨r, hrt, rfl⟩⟩
    have heq_rt : (p r.castSucc = p t.castSucc) ↔ ((r : ℕ) = (t : ℕ)) :=
      ⟨fun h ↦ congrArg Fin.val (Fin.castSucc_injective m (hp_inj h)),
        fun h ↦ congrArg (fun x : Fin m ↦ p x.castSucc) (Fin.ext h)⟩
    have heq_succ : (p r.castSucc = p t.succ) ↔ ((t : ℕ) + 1 = (r : ℕ)) :=
      ⟨fun h ↦ (congrArg Fin.val (hp_inj h)).symm, fun h ↦ congrArg p (Fin.ext h.symm)⟩
    simp only [hex_iff, heq_rt, heq_succ, pathSystemMatrix_apply]
    rcases eq_or_ne r t with rfl | hrt_ne
    · have h1 : ¬ ((r : ℕ) + 1 = (r : ℕ)) := by omega
      by_cases hrm : (r : ℕ) + 1 = m
      · have hmr : m ≠ (r : ℕ) := by omega
        simp only [↓reduceIte, hrm, hmr, and_self, add_zero, zero_add]; ring
      · simp only [↓reduceIte, h1, hrm, and_false, add_zero, zero_add, one_mul]
    · have hrt : (r : ℕ) ≠ (t : ℕ) := Fin.val_ne_iff.mpr hrt_ne
      by_cases h1 : (r : ℕ) + 1 = (t : ℕ)
      · have h2 : ¬ ((t : ℕ) + 1 = (r : ℕ)) := by omega
        simp [hrt, h1, h2]
      · by_cases h2 : (t : ℕ) + 1 = (r : ℕ) <;> simp [hrt, h1, h2]

end PathTournamentHelpers

section PathTournamentTheorem
variable {V : Type*}

/-- **Winnability criterion for strongly connected tournaments with directed-path feedback arc
sets**: let `D` be a strongly connected finite tournament and `S` be a minimum feedback arc set of
`D` such that `arcInduced D S` is a directed path. If `S.ncard = m`, then for every modulus
`k : ℕ`, `D` is `k`-Always Winnable if and only if `Nat.gcd k (Nat.fib (m + 2)) = 1`. -/
theorem isAlwaysWinnable_iff_gcd_fib_eq_one [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hsc : D.IsStronglyConnected) {S : Set (V × V)}
    (hmin : IsMinFeedbackArcSet D S) (hpath : IsDirectedPathDigraph (arcInduced D S))
    {m : ℕ} (hm : S.ncard = m) (k : ℕ) :
    IsAlwaysWinnable D k ↔ Nat.gcd k (Nat.fib (m + 2)) = 1 := by
  classical
  obtain ⟨σ, hS⟩ := isFeedbackArcSet_iff.mp hmin.isFeedbackArcSet
  rcases eq_or_ne m 0 with rfl | hm_ne
  · have hS_emp : S = ∅ := (Set.ncard_eq_zero (s := S) (Set.toFinite S)).mp hm
    rw [show Nat.fib (0 + 2) = 1 from rfl, Nat.gcd_one_right]
    refine iff_of_true (isAlwaysWinnable_iff.mpr fun lam ↦ ?_) rfl
    obtain ⟨x, hx⟩ := exists_applyToggles_eq_zero_of_not_isHeadFeedbackVertex D lam σ
    exact isWinnable_iff.mpr ⟨x, funext fun v ↦ hx v (by simp [hS, hS_emp])⟩
  · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm_ne
    obtain ⟨p, -, hinc, hS_range⟩ :=
      exists_path_indices_of_isDirectedPathDigraph hS hpath hm hm_pos
    have hstep : ∀ t : Fin m, (p t.castSucc : ℕ) + 2 ≤ (p t.succ : ℕ) := fun t ↦
      index_add_two_le_of_mem_minFeedbackArcSet hD hmin hS (hS_range.symm ▸ ⟨t, rfl⟩)
    obtain ⟨hp_mono, hgap_all⟩ := strictMono_and_gap_of_step_gap hstep
    have hp_inj : Injective p := hp_mono.injective
    let lastIdx : Fin m := ⟨m - 1, by omega⟩
    have hlast_idx : (lastIdx : ℕ) + 1 = m := by simp [lastIdx]; omega
    have h0_lt_last : (0 : Fin (m + 1)) < lastIdx.succ := by rw [Fin.lt_def]; simp [lastIdx]
    have hcard_ge : 2 ≤ Fintype.card V := by
      have h0l := hgap_all h0_lt_last; have hlt := (p lastIdx.succ).isLt; omega
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hhead_iff : ∀ v : V,
        IsHeadFeedbackVertex S v ↔ ∃ r : Fin m, v = σ (p r.castSucc) := fun v ↦ by
      rw [isHeadFeedbackVertex_iff, hS_range]
      exact ⟨fun ⟨_, t, ht⟩ ↦ ⟨t, (congrArg Prod.snd ht).symm⟩,
        fun ⟨r, hr⟩ ↦ hr ▸ ⟨σ (p r.succ), r, rfl⟩⟩
    have hp_last : (p lastIdx.succ : ℕ) + 1 = Fintype.card V := by
      let jMax : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
      have htail : IsTailFeedbackVertex S (σ jMax) :=
        hS ▸ isTailFeedbackVertex_of_succ_eq_card hsc σ (j := jMax) (by simp [jMax]; omega)
      rw [isTailFeedbackVertex_iff, hS_range] at htail
      obtain ⟨_, t, ht⟩ := htail
      have hpt : p t.succ = jMax := σ.injective (congrArg Prod.fst ht)
      have htle : t.succ ≤ lastIdx.succ := by
        rw [Fin.le_def, Fin.val_succ, Fin.val_succ]; simp [lastIdx]; have := t.isLt; omega
      have hle := hp_mono.monotone htle
      have hlt := (p lastIdx.succ).isLt
      rw [Fin.le_def, hpt] at hle; simp only [jMax] at hle; omega
    obtain ⟨liftToggle, hlift_head_val, hlift_nonhead, hlift_head_apply⟩ :=
      exists_liftToggle_of_path_indices hD hS hp_mono hinc hS_range hhead_iff hstep
        lastIdx hlast_idx hp_last k
    have hwinnable_iff : ∀ lam : V → ZMod k,
        (∀ v : V, ¬ IsHeadFeedbackVertex S v → lam v = 0) →
          (IsWinnable D k lam ↔
            ∃ X : Fin m → ZMod k,
              pathSystemMatrix m (ZMod k) *ᵥ X = -fun r ↦ lam (σ (p r.castSucc))) := by
      intro lam hlam
      rw [isWinnable_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx⟩
        let X : Fin m → ZMod k := fun r ↦ x (σ (p r.castSucc))
        have hx_eq : x = liftToggle X := by
          refine eq_of_applyToggles_eq_on_not_isHeadFeedbackVertex (D := D) σ (lam := lam) ?_ ?_
          · intro v hv
            rw [hS] at hv
            obtain ⟨r, rfl⟩ := (hhead_iff v).mp hv
            exact (hlift_head_val X r).symm
          · intro v hv
            rw [hS] at hv
            rw [hx, Pi.zero_apply, applyToggles_eq_add_applyToggles_zero, Pi.add_apply,
              hlam v hv, hlift_nonhead X v hv, add_zero]
        refine ⟨X, ?_⟩
        ext r
        have hr0 : applyToggles D (liftToggle X) lam (σ (p r.castSucc)) = 0 := by
          rw [← hx_eq, hx, Pi.zero_apply]
        rw [applyToggles_eq_add_applyToggles_zero, Pi.add_apply, hlift_head_apply] at hr0
        rw [Pi.neg_apply]
        exact add_eq_zero_iff_eq_neg.mp (by rwa [add_comm] at hr0)
      · rintro ⟨X, hX⟩
        refine ⟨liftToggle X, ?_⟩
        ext v
        rw [applyToggles_eq_add_applyToggles_zero, Pi.add_apply, Pi.zero_apply]
        by_cases hv : IsHeadFeedbackVertex S v
        · obtain ⟨r, rfl⟩ := (hhead_iff v).mp hv
          rw [hlift_head_apply, congrFun hX r, Pi.neg_apply, add_neg_cancel]
        · rw [hlam v hv, hlift_nonhead X v hv, add_zero]
    rw [isAlwaysWinnable_iff_forall_eq_zero_of_not_isHeadFeedbackVertex D σ, hS,
      ← isUnit_pathSystemMatrix_zmod_iff m k, isUnit_matrix_iff_forall_exists_mulVec]
    refine ⟨fun hAW b ↦ ?_, fun hsurj lam hlam ↦ (hwinnable_iff lam hlam).mpr (hsurj _)⟩
    let lam : V → ZMod k := ∑ r : Fin m, Pi.single (σ (p r.castSucc)) (-b r)
    have hlam_nonhead : ∀ v : V, ¬ IsHeadFeedbackVertex S v → lam v = 0 := by
      intro v hv
      simp only [lam, Finset.sum_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : v ≠ σ (p r.castSucc) := fun heq ↦ hv ((hhead_iff v).mpr ⟨r, heq⟩)
      simp [hne]
    have hlam_head : (-fun r : Fin m ↦ lam (σ (p r.castSucc))) = b := by
      ext r
      simp only [Pi.neg_apply, lam, Finset.sum_apply]
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hsr
        have hne : σ (p r.castSucc) ≠ σ (p s.castSucc) :=
          σ.injective.ne (hp_inj.ne fun heq ↦ hsr (Fin.castSucc_injective m heq).symm)
        simp [hne]
      · exact fun hr ↦ (hr (Finset.mem_univ r)).elim
    rw [← hlam_head]
    exact (hwinnable_iff lam hlam_nonhead).mp (hAW lam hlam_nonhead)

/-- Cardinality-inline specialization of `isAlwaysWinnable_iff_gcd_fib_eq_one`. -/
theorem isAlwaysWinnable_iff_gcd_fib_ncard_eq_one [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hsc : D.IsStronglyConnected) {S : Set (V × V)}
    (hmin : IsMinFeedbackArcSet D S) (hpath : IsDirectedPathDigraph (arcInduced D S)) (k : ℕ) :
    IsAlwaysWinnable D k ↔ Nat.gcd k (Nat.fib (S.ncard + 2)) = 1 :=
  isAlwaysWinnable_iff_gcd_fib_eq_one hD hsc hmin hpath rfl k

end PathTournamentTheorem

/-! ### 2. Non-Degenerate Intended-Domain Witness on `Fin 7` -/

section FinSevenWitness

/-- The $3$-element backward feedback arc set `{(6, 4), (4, 2), (2, 0)}` on `Fin 7`, forming the
directed path `6 → 4 → 2 → 0`. -/
def pathFeedbackArcSetFinSeven : Set (Fin 7 × Fin 7) :=
  {(6, 4), (4, 2), (2, 0)}

/-- Definitional unfolding of `pathFeedbackArcSetFinSeven`. -/
lemma pathFeedbackArcSetFinSeven_def :
    pathFeedbackArcSetFinSeven = {(6, 4), (4, 2), (2, 0)} := by rfl

@[simp, grind =] theorem mem_pathFeedbackArcSetFinSeven_iff {p : Fin 7 × Fin 7} :
    p ∈ pathFeedbackArcSetFinSeven ↔
      (p.1 = 6 ∧ p.2 = 4) ∨ (p.1 = 4 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 0) := by
  rcases p with ⟨u, v⟩
  simp [pathFeedbackArcSetFinSeven_def]

/-- The $7$-vertex strongly connected tournament on `Fin 7` obtained from the transitive tournament
`u < v` by reversing the three path arcs `(6, 4)`, `(4, 2)`, and `(2, 0)`. -/
def pathFeedbackTournamentFinSeven : Digraph (Fin 7) where
  Adj u v :=
    ((u = 6 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 0)) ∨
      (u < v ∧ ¬ ((v = 6 ∧ u = 4) ∨ (v = 4 ∧ u = 2) ∨ (v = 2 ∧ u = 0)))

/-- Definitional unfolding of `pathFeedbackTournamentFinSeven`. -/
lemma pathFeedbackTournamentFinSeven_def :
    pathFeedbackTournamentFinSeven =
      ⟨fun u v ↦
        ((u = 6 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 0)) ∨
          (u < v ∧ ¬ ((v = 6 ∧ u = 4) ∨ (v = 4 ∧ u = 2) ∨ (v = 2 ∧ u = 0)))⟩ := by rfl

@[simp, grind =] theorem pathFeedbackTournamentFinSeven_adj (u v : Fin 7) :
    pathFeedbackTournamentFinSeven.Adj u v ↔
      ((u = 6 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 0)) ∨
        (u < v ∧ ¬ ((v = 6 ∧ u = 4) ∨ (v = 4 ∧ u = 2) ∨ (v = 2 ∧ u = 0))) := by rfl

/-- Decidable adjacency instance for `pathFeedbackTournamentFinSeven`. -/
instance instDecidableRelPathFeedbackTournamentFinSevenAdj :
    DecidableRel pathFeedbackTournamentFinSeven.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    (((u = 6 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 0)) ∨
      (u < v ∧ ¬ ((v = 6 ∧ u = 4) ∨ (v = 4 ∧ u = 2) ∨ (v = 2 ∧ u = 0)))))

/-- `pathFeedbackTournamentFinSeven` is a tournament on `Fin 7`. -/
theorem isTournament_pathFeedbackTournamentFinSeven :
    pathFeedbackTournamentFinSeven.IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  refine ⟨by decide, fun u v hne ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all

/-- `pathFeedbackTournamentFinSeven` is strongly connected via the closed walk
`0 → 1 → 2 → 3 → 4 → 5 → 6 → 4 → 2 → 0`. -/
theorem isStronglyConnected_pathFeedbackTournamentFinSeven :
    pathFeedbackTournamentFinSeven.IsStronglyConnected := by
  rw [isStronglyConnected_iff_forall_reflTransGen]
  have h01 : ReflTransGen pathFeedbackTournamentFinSeven.Adj 0 1 := .single (by decide)
  have h12 : ReflTransGen pathFeedbackTournamentFinSeven.Adj 1 2 := .single (by decide)
  have h23 : ReflTransGen pathFeedbackTournamentFinSeven.Adj 2 3 := .single (by decide)
  have h34 : ReflTransGen pathFeedbackTournamentFinSeven.Adj 3 4 := .single (by decide)
  have h45 : ReflTransGen pathFeedbackTournamentFinSeven.Adj 4 5 := .single (by decide)
  have h56 : ReflTransGen pathFeedbackTournamentFinSeven.Adj 5 6 := .single (by decide)
  have h64 : ReflTransGen pathFeedbackTournamentFinSeven.Adj 6 4 := .single (by decide)
  have h42 : ReflTransGen pathFeedbackTournamentFinSeven.Adj 4 2 := .single (by decide)
  have h20 : ReflTransGen pathFeedbackTournamentFinSeven.Adj 2 0 := .single (by decide)
  have h0v : ∀ v : Fin 7, ReflTransGen pathFeedbackTournamentFinSeven.Adj 0 v := fun v ↦ by
    fin_cases v
    exacts [.refl, h01, h01.trans h12, (h01.trans h12).trans h23,
      ((h01.trans h12).trans h23).trans h34, (((h01.trans h12).trans h23).trans h34).trans h45,
      ((((h01.trans h12).trans h23).trans h34).trans h45).trans h56]
  have hu0 : ∀ u : Fin 7, ReflTransGen pathFeedbackTournamentFinSeven.Adj u 0 := fun u ↦ by
    fin_cases u
    exacts [.refl, h12.trans h20, h20, (h34.trans h42).trans h20, h42.trans h20,
      ((h56.trans h64).trans h42).trans h20, (h64.trans h42).trans h20]
  exact fun u v ↦ (hu0 u).trans (h0v v)

/-- Under the identity ordering `finCongr (Fintype.card_fin 7)`, the feedback arc set of
`pathFeedbackTournamentFinSeven` is `pathFeedbackArcSetFinSeven`. -/
theorem feedbackArcSetOf_refl_pathFeedbackTournamentFinSeven :
    feedbackArcSetOf pathFeedbackTournamentFinSeven (finCongr (Fintype.card_fin 7)) =
      pathFeedbackArcSetFinSeven := by
  ext ⟨u, v⟩
  rw [mem_feedbackArcSetOf_iff, mem_pathFeedbackArcSetFinSeven_iff]
  fin_cases u <;> fin_cases v <;> decide

/-- `pathFeedbackArcSetFinSeven` has cardinality `3` and is a minimum feedback arc set of
`pathFeedbackTournamentFinSeven`, certified by the three arc-disjoint directed $3$-cycles
`(0, 1, 2)`, `(2, 3, 4)`, and `(4, 5, 6)`. -/
theorem isMinFeedbackArcSet_pathFeedbackTournamentFinSeven :
    IsMinFeedbackArcSet pathFeedbackTournamentFinSeven pathFeedbackArcSetFinSeven ∧
      pathFeedbackArcSetFinSeven.ncard = 3 := by
  have hncard : pathFeedbackArcSetFinSeven.ncard = 3 := by
    rw [pathFeedbackArcSetFinSeven_def, Set.ncard_insert_of_notMem (by simp),
      Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]
  let σ : Fin (Fintype.card (Fin 7)) ≃ Fin 7 := finCongr (Fintype.card_fin 7)
  have hfas : feedbackArcSetOf pathFeedbackTournamentFinSeven σ = pathFeedbackArcSetFinSeven :=
    feedbackArcSetOf_refl_pathFeedbackTournamentFinSeven
  let cyc : Fin 3 → Fin 7 × Fin 7 × Fin 7 := ![((0 : Fin 7), 1, 2), (2, 3, 4), (4, 5, 6)]
  have hmin := isMinFeedbackArcSet_of_disjoint_threeCycles
    isTournament_pathFeedbackTournamentFinSeven.isLoopless (σ := σ) (m := 3)
    (by rw [hfas, hncard]) cyc (fun r ↦ by fin_cases r <;> decide)
    (fun r₁ r₂ hne ↦ by
      rw [Set.disjoint_left]; intro p hp₁ hp₂; fin_cases r₁ <;> fin_cases r₂
      all_goals try exact (hne rfl).elim
      all_goals
        simp only [cyc, Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff] at hp₁ hp₂
        rcases hp₁ with rfl | rfl | rfl <;> simp at hp₂)
  rwa [hfas] at hmin

/-- The subdigraph of `pathFeedbackTournamentFinSeven` arc-induced by `pathFeedbackArcSetFinSeven`
is a directed path (`6 → 4 → 2 → 0`). -/
theorem isDirectedPathDigraph_arcInduced_pathFeedbackTournamentFinSeven :
    IsDirectedPathDigraph
      (arcInduced pathFeedbackTournamentFinSeven pathFeedbackArcSetFinSeven) := by
  have hmem : ∀ u : Fin 7,
      u ∈ arcIncidentVerts pathFeedbackArcSetFinSeven ↔
        u = 6 ∨ u = 4 ∨ u = 2 ∨ u = 0 := fun u ↦ by
    simp only [mem_arcIncidentVerts_iff, mem_pathFeedbackArcSetFinSeven_iff]
    fin_cases u <;> decide
  let v : Fin 4 ≃ arcIncidentVerts pathFeedbackArcSetFinSeven :=
    { toFun := fun i ↦ match i with
        | 0 => ⟨6, (hmem 6).mpr (.inl rfl)⟩
        | 1 => ⟨4, (hmem 4).mpr (.inr (.inl rfl))⟩
        | 2 => ⟨2, (hmem 2).mpr (.inr (.inr (.inl rfl)))⟩
        | 3 => ⟨0, (hmem 0).mpr (.inr (.inr (.inr rfl)))⟩
      invFun := fun x ↦ if x.1 = 6 then 0 else if x.1 = 4 then 1 else if x.1 = 2 then 2 else 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨x, hx⟩ ↦ by rcases (hmem x).mp hx with rfl | rfl | rfl | rfl <;> rfl }
  rw [isDirectedPathDigraph_iff]
  refine ⟨4, v, fun i j ↦ ?_⟩
  rw [arcInduced_adj]; fin_cases i <;> fin_cases j <;> simp [v]

/-- **Joint intended-domain witness on `Fin 7`**: `pathFeedbackTournamentFinSeven` simultaneously
satisfies all hypotheses of `isAlwaysWinnable_iff_gcd_fib_eq_one` with `m = 3`
(`F_{3+2} = F_5 = 5`), and is `2`-Always Winnable and `3`-Always Winnable while failing to be
`5`-Always Winnable. -/
theorem pathFeedbackTournamentFinSeven_witness :
    pathFeedbackTournamentFinSeven.IsTournament ∧
      pathFeedbackTournamentFinSeven.IsStronglyConnected ∧
      IsMinFeedbackArcSet pathFeedbackTournamentFinSeven pathFeedbackArcSetFinSeven ∧
      pathFeedbackArcSetFinSeven.ncard = 3 ∧
      IsDirectedPathDigraph
        (arcInduced pathFeedbackTournamentFinSeven pathFeedbackArcSetFinSeven) ∧
      IsAlwaysWinnable pathFeedbackTournamentFinSeven 2 ∧
      IsAlwaysWinnable pathFeedbackTournamentFinSeven 3 ∧
      ¬ IsAlwaysWinnable pathFeedbackTournamentFinSeven 5 := by
  obtain ⟨hmin, hncard⟩ := isMinFeedbackArcSet_pathFeedbackTournamentFinSeven
  have hAW := fun k : ℕ ↦
    isAlwaysWinnable_iff_gcd_fib_eq_one isTournament_pathFeedbackTournamentFinSeven
      isStronglyConnected_pathFeedbackTournamentFinSeven hmin
      isDirectedPathDigraph_arcInduced_pathFeedbackTournamentFinSeven hncard k
  refine ⟨isTournament_pathFeedbackTournamentFinSeven,
    isStronglyConnected_pathFeedbackTournamentFinSeven, hmin, hncard,
    isDirectedPathDigraph_arcInduced_pathFeedbackTournamentFinSeven,
    (hAW 2).mpr rfl, (hAW 3).mpr rfl, ?_⟩
  rw [hAW 5]; decide

end FinSevenWitness

end Papers.arxiv_2306_06017

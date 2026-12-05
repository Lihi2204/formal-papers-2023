module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Stromberg, "A Class of Algorithms for
   Quadratic Minimization", arXiv:2302.09139, https://arxiv.org/abs/2302.09139v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09139.EscapeProcedure

import TauCeti.Analysis.Convex.Intrinsic

/-!
# Algorithm 1.1 (`al:qm1p1`), Termination Optimality, Step Trichotomy, and Non-Revisitation

Formalization of Section 1 of Marc Stromberg, *A Class of Algorithms for Quadratic Minimization*
(`arXiv:2302.09139v1`, lines 321–371): Algorithm 1.1, optimality at
termination (lines 353 and 356, ambient-escape repair `repairedAlgStep`), step trichotomy
(line 364), and non-revisitation (line 370). Visit-count bounds, finite
termination, and 2D/3D witnesses live in `EscapeVisitBounds`,
`EscapeTermination`, and `EscapeWitnesses`.

## Main declarations

- `algStep`, `algStep_eq_some_of_esc_ne`, `algStep_eq_none_of_card_le_one`,
  `algStep_eq_none_of_minimalFace_eq`, `algStep_eq_find?_of_esc_eq`, `algStep_mem_polyhedron`,
  `algStep_norm_sub_lt`, `isNearestPoint_of_algStep_eq_none`.
- `IsAlgTrace`, `isAlgTrace_pair`, `IsAlgTrace.mem_polyhedron`, `IsAlgTrace.strictAnti_norm_sub`.
- `IsDescentStep`, `IsProjectionStep`, `IsAscentStep`, `algStep_cases`,
  `IsProjectionStep.eq_affineHullProj_and_no_self_escape`, `not_mem_minimalFace_of_isAscentStep`.
- `coe_affineSpan_eq_univ_of_affineDim_eq_n`, `isFace_of_subset`, `affineDim_lt_of_subset_ne`,
  `algStep_ascent_witness`, `lineMap_affineHullProj_mem_affineRowLocus`,
  `eq_affineHullProj_of_step_to_intrinsicInterior`.
- `repairedAlgStep`, `isNearestPoint_of_repairedAlgStep_eq_none`.

## Implementation notes

- Line 353 claims that if Algorithm 1.1 finds no escape in (\ref{eq:qm1p2}) or (\ref{eq:qm1p4}),
  then $e_0$ minimizes the distance to $p$, implicitly assuming $e_0$ remains $p$-visible.
  `isNearestPoint_of_algStep_eq_none` records the $p$-visibility hypothesis, `repairedAlgStep` /
  `isNearestPoint_of_repairedAlgStep_eq_none` supply the Theorem `\label{th:qm1p11}` check, and
  `EscapeWitnesses` gives 2D counterexamples without $p$-visibility.

## Source correspondence

Anchored to `main.tex` (`arXiv:2302.09139v1`, Section 1):
- `\label{al:qm1p1}` and lines 353–356: `algStep`, `IsAlgTrace`,
  `isNearestPoint_of_algStep_eq_none`, `repairedAlgStep`,
  `isNearestPoint_of_repairedAlgStep_eq_none`.
- Line 364: `IsDescentStep`, `IsProjectionStep`, `IsAscentStep`, `algStep_cases`,
  `IsProjectionStep.eq_affineHullProj_and_no_self_escape`.
- Line 370: `not_mem_minimalFace_of_isAscentStep`.
-/

public section

open Convex Matrix Set Filter Topology
open scoped Matrix InnerProductSpace ComplexOrder

namespace Papers.arxiv_2302_09139

/-! ### Algorithm 1.1 (`al:qm1p1`), optimality, step trichotomy, and non-revisitation -/

section AlgorithmOneOne

variable {m n : ℕ}

/-- **Algorithm 1.1 (`\label{al:qm1p1}`, lines 321–348)**: single outer-loop transition from
$e_0 \in \mathcal{P}$ using active system $(\hat{A} \mid \hat{b}) = \mathcal{S}(K_{e_0})$ and
C1E scheme $\mathcal{E}$; returns `some e'₀` when an escape is found, or `none` upon
termination. -/
noncomputable def algStep (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m)))
    (p e₀ : EuclideanSpace ℝ (Fin n)) : Option (EuclideanSpace ℝ (Fin n)) :=
  let I₀ := pointActiveRows A b e₀
  let e₁ := escStep A b I₀ e₀ p
  if e₁ ≠ e₀ then some e₁
  else if minimalFace (polyhedronOfMatrix A b) e₀ ≠ polyhedronOfMatrix A b ∧
      1 < (subMatrix A I₀).rank then
    match (ℰ (minimalFace (polyhedronOfMatrix A b) e₀)).find?
        (fun I ↦ escStep A b I e₀ p ≠ e₀) with
    | some I => some (escStep A b I e₀ p)
    | none => none
  else none

theorem algStep_eq_some_of_esc_ne {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m)))
    {p e₀ e₁ : EuclideanSpace ℝ (Fin n)}
    (hesc : escStep A b (pointActiveRows A b e₀) e₀ p = e₁) (hne : e₁ ≠ e₀) :
    algStep A b ℰ p e₀ = some e₁ := by
  dsimp only [algStep]; rw [hesc]; exact ite_eq_left_iff.mpr fun h ↦ absurd hne h

theorem algStep_eq_none_of_card_le_one {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m)))
    {p e₀ : EuclideanSpace ℝ (Fin n)}
    (hesc : escStep A b (pointActiveRows A b e₀) e₀ p = e₀)
    (hcard : (pointActiveRows A b e₀).card ≤ 1) : algStep A b ℰ p e₀ = none := by
  have hrk : ¬ 1 < (subMatrix A (pointActiveRows A b e₀)).rank := by
    have hle := (subMatrix A (pointActiveRows A b e₀)).rank_le_card_height
    simp only [Fintype.card_coe] at hle; omega
  dsimp only [algStep]; rw [hesc]; simp [hrk]

theorem algStep_eq_none_of_minimalFace_eq {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m)))
    {p e₀ : EuclideanSpace ℝ (Fin n)}
    (hesc : escStep A b (pointActiveRows A b e₀) e₀ p = e₀)
    (hKP : minimalFace (polyhedronOfMatrix A b) e₀ = polyhedronOfMatrix A b) :
    algStep A b ℰ p e₀ = none := by
  dsimp only [algStep]; rw [hesc]; simp [hKP]

theorem algStep_eq_find?_of_esc_eq {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))}
    {p e₀ : EuclideanSpace ℝ (Fin n)}
    (hesc : escStep A b (pointActiveRows A b e₀) e₀ p = e₀)
    (hneP : minimalFace (polyhedronOfMatrix A b) e₀ ≠ polyhedronOfMatrix A b)
    (hrk : 1 < (subMatrix A (pointActiveRows A b e₀)).rank) :
    algStep A b ℰ p e₀ =
      match (ℰ (minimalFace (polyhedronOfMatrix A b) e₀)).find?
          (fun I ↦ escStep A b I e₀ p ≠ e₀) with
      | some I => some (escStep A b I e₀ p)
      | none => none := by
  dsimp only [algStep]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd hesc h,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hneP, hrk⟩ h]
  exact congrArg (fun x ↦ match x with | some I => some (escStep A b I e₀ p) | none => none)
    (congrArg (List.find? · _) (funext fun _ ↦ decide_eq_decide.mpr Iff.rfl))

theorem coe_affineSpan_eq_univ_of_affineDim_eq_n {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hfull : affineDim (polyhedronOfMatrix A b) = n)
    {e₀ : EuclideanSpace ℝ (Fin n)} (he₀ : e₀ ∈ polyhedronOfMatrix A b) :
    (affineSpan ℝ (polyhedronOfMatrix A b) : Set (EuclideanSpace ℝ (Fin n))) = Set.univ := by
  have hdir : (affineSpan ℝ (polyhedronOfMatrix A b)).direction = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [← affineDim_eq_finrank_direction_affineSpan, hfull, finrank_euclideanSpace_fin])
  ext x; simp only [Set.mem_univ, iff_true, SetLike.mem_coe]
  exact (AffineSubspace.vsub_right_mem_direction_iff_mem (subset_affineSpan ℝ _ he₀) _).mp
    (hdir ▸ Submodule.mem_top)

private lemma minimalFace_ne_polyhedron_of_rank_pos {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hfull : affineDim (polyhedronOfMatrix A b) = n)
    {e₀ : EuclideanSpace ℝ (Fin n)} (he₀ : e₀ ∈ polyhedronOfMatrix A b)
    (hrk : 0 < (subMatrix A (pointActiveRows A b e₀)).rank) :
    minimalFace (polyhedronOfMatrix A b) e₀ ≠ polyhedronOfMatrix A b := fun hEq ↦ by
  have hdim := affineDim_add_rank_eq_of_representsFace (minimalFace_nonempty _ e₀)
    (claim_minimalFace_activeSystem A b he₀).2.1
  rw [hEq, hfull] at hdim; omega

theorem isFace_of_subset {P F G : Set (EuclideanSpace ℝ (Fin n))}
    (hF : IsFace P F) (hG : IsFace P G) (hsub : F ⊆ G) : IsFace G F :=
  isFace_iff.mpr ((isFace_iff.mp hF).mono (isFace_iff.mp hG).subset hsub)

theorem affineDim_lt_of_subset_ne {P F G : Set (EuclideanSpace ℝ (Fin n))}
    (hP : TauCeti.IsConvexPolyhedron P) (hF : IsFace P F) (hG : IsFace P G)
    (hFne : F.Nonempty) (hsub : F ⊆ G) (hne : F ≠ G) : affineDim F < affineDim G :=
  (hP.of_isFace hG).affineDim_lt_of_isFace_ne (isFace_of_subset hF hG hsub) hFne hne

theorem algStep_ascent_witness {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))}
    {p e₀ e₁ : EuclideanSpace ℝ (Fin n)}
    (hesc : escStep A b (pointActiveRows A b e₀) e₀ p = e₀)
    (hstep : algStep A b ℰ p e₀ = some e₁) :
    minimalFace (polyhedronOfMatrix A b) e₀ ≠ polyhedronOfMatrix A b ∧
      1 < (subMatrix A (pointActiveRows A b e₀)).rank ∧
      ∃ I ∈ ℰ (minimalFace (polyhedronOfMatrix A b) e₀),
        escStep A b I e₀ p = e₁ ∧ escStep A b I e₀ p ≠ e₀ := by
  dsimp only [algStep] at hstep
  rw [ite_eq_right_iff.mpr fun h ↦ absurd hesc h] at hstep; split_ifs at hstep with h2
  cases hfind : (ℰ (minimalFace (polyhedronOfMatrix A b) e₀)).find?
      (fun I ↦ decide (escStep A b I e₀ p ≠ e₀)) with
  | none => simp only [hfind] at hstep; cases hstep
  | some I =>
      change (match (ℰ (minimalFace (polyhedronOfMatrix A b) e₀)).find?
          (fun I ↦ decide (escStep A b I e₀ p ≠ e₀)) with
        | some I => some (escStep A b I e₀ p) | none => none) = some e₁ at hstep
      rw [hfind] at hstep
      exact ⟨h2.1, h2.2, I, List.mem_of_find?_eq_some hfind, Option.some.inj hstep,
        of_decide_eq_true (List.find?_some (p := fun I ↦ decide (escStep A b I e₀ p ≠ e₀)) hfind)⟩

private lemma algStep_exists_rowSet {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))} (hℰ : IsC1EScheme A b ℰ)
    {p e₀ e₁ : EuclideanSpace ℝ (Fin n)} (he₀ : e₀ ∈ polyhedronOfMatrix A b)
    (hstep : algStep A b ℰ p e₀ = some e₁) :
    ∃ I : Finset (Fin m), I ⊆ pointActiveRows A b e₀ ∧
      escStep A b I e₀ p = e₁ ∧ escStep A b I e₀ p ≠ e₀ := by
  by_cases h1 : escStep A b (pointActiveRows A b e₀) e₀ p = e₀
  · obtain ⟨hKneP, _, I, hmem, heq, hne⟩ := algStep_ascent_witness h1 hstep
    exact ⟨I, (hℰ.spec_minimalFace he₀ hKneP).1 I hmem, heq, hne⟩
  · exact ⟨pointActiveRows A b e₀, Subset.rfl, by simpa [algStep, h1] using hstep, h1⟩

/-- Every step of Algorithm 1.1 keeps the iterate inside $\mathcal{P}$. -/
theorem algStep_mem_polyhedron {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))} (hℰ : IsC1EScheme A b ℰ)
    {p e₀ e₁ : EuclideanSpace ℝ (Fin n)} (he₀ : e₀ ∈ polyhedronOfMatrix A b)
    (hstep : algStep A b ℰ p e₀ = some e₁) : e₁ ∈ polyhedronOfMatrix A b := by
  obtain ⟨I, hI_sub, rfl, _⟩ := algStep_exists_rowSet hℰ he₀ hstep
  exact escStep_mem_polyhedron he₀
    (mem_affineRowLocus_iff.mpr fun _ hi ↦ mem_pointActiveRows_iff.mp (hI_sub hi)) p

/-- Every step of Algorithm 1.1 strictly decreases the Euclidean distance $\|e - p\|$. -/
theorem algStep_norm_sub_lt {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))} (hℰ : IsC1EScheme A b ℰ)
    {p e₀ e₁ : EuclideanSpace ℝ (Fin n)} (he₀ : e₀ ∈ polyhedronOfMatrix A b)
    (hstep : algStep A b ℰ p e₀ = some e₁) : ‖e₁ - p‖ < ‖e₀ - p‖ := by
  obtain ⟨I, hI_sub, rfl, hne⟩ := algStep_exists_rowSet hℰ he₀ hstep
  have he₀I : e₀ ∈ affineRowLocus A b I :=
    mem_affineRowLocus_iff.mpr fun _ hi ↦ mem_pointActiveRows_iff.mp (hI_sub hi)
  exact (isEscapeAlong_escStep_of_ne ⟨e₀, he₀I⟩
    (coe_affineSpan_affineRowLocus A b I) he₀ he₀I hne).norm_sub_lt he₀I

/-- **Optimality at termination (lines 353 and 356)**: in the full-dimensional case
$\mathcal{A}(\mathcal{P}) = \mathbb{R}^n$, if Algorithm 1.1 terminates at $e_0 \in \mathcal{P}$
(`algStep A b ℰ p e₀ = none`) with $e_0$ $p$-visible and any C1E scheme $\mathcal{E}$, then
$e_0$ is the nearest point of $\mathcal{P}$ to $p$. -/
theorem isNearestPoint_of_algStep_eq_none {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))}
    (hfull : affineDim (polyhedronOfMatrix A b) = n)
    {p e₀ : EuclideanSpace ℝ (Fin n)} (hp : p ∉ polyhedronOfMatrix A b)
    (he₀ : e₀ ∈ polyhedronOfMatrix A b) (hvis : IsVisibleFrom (polyhedronOfMatrix A b) p e₀)
    (hℰ : IsC1EScheme A b ℰ) (hterm : algStep A b ℰ p e₀ = none) :
    IsNearestPoint (polyhedronOfMatrix A b) p e₀ := by
  have hP := isConvexPolyhedron_polyhedronOfMatrix A b
  have hp_aff : p ∈ (affineSpan ℝ (polyhedronOfMatrix A b) :
      Set (EuclideanSpace ℝ (Fin n))) \ polyhedronOfMatrix A b :=
    ⟨coe_affineSpan_eq_univ_of_affineDim_eq_n hfull he₀ ▸ Set.mem_univ p, hp⟩
  rw [isNearestPoint_iff_isVisibleFrom_and_no_escape hP hp_aff he₀]; refine ⟨hvis, ?_⟩
  let K := minimalFace (polyhedronOfMatrix A b) e₀
  have hKface := hP.isFace_minimalFace he₀
  have hKne := minimalFace_nonempty (polyhedronOfMatrix A b) e₀
  obtain ⟨_, hKrep, he₀_int⟩ := claim_minimalFace_activeSystem A b he₀
  have he₀_esc : escStep A b (pointActiveRows A b e₀) e₀ p = e₀ := by
    by_contra hne; simp [algStep, hne] at hterm
  have hno_K : ¬ HasEscapeAlong (polyhedronOfMatrix A b) K e₀ p := by
    rw [← escStep_ne_self_iff_hasEscapeAlong hKne hKrep he₀
      (mem_affineRowLocus_iff.mpr fun _ hi ↦ mem_pointActiveRows_iff.mp hi), not_ne_iff]
    exact he₀_esc
  have hno_codim1 : ∀ F ∈ codimSuperfaces (polyhedronOfMatrix A b) K 1,
      ¬ HasEscapeAlong (polyhedronOfMatrix A b) F e₀ p := fun F hF ↦ by
    obtain ⟨hFface, hKF, hcodim⟩ := mem_codimSuperfaces_iff.mp hF
    by_cases hFP : F = polyhedronOfMatrix A b
    · exact hFP ▸ (isVisibleFrom_iff_not_hasEscapeAlong hP.isClosed hp_aff he₀).mp hvis
    · have hdim_lt := affineDim_lt_of_subset_ne hP hKface hFface.isFace hKne hKF
        (fun hEq ↦ by rw [faceCodim_def, ← hEq, Nat.sub_self] at hcodim; omega)
      have hdim_F_lt := hP.affineDim_lt_of_isFace_ne hFface.isFace hFface.nonempty hFP
      have hdimK := affineDim_add_rank_eq_of_representsFace hKne hKrep; rw [faceCodim_def] at hcodim
      have hr_gt1 : 1 < (subMatrix A (pointActiveRows A b e₀)).rank := by omega
      have hK_ne_P := minimalFace_ne_polyhedron_of_rank_pos hfull he₀ (by omega)
      obtain ⟨I, hI_mem, hIrep⟩ := (hℰ.spec_minimalFace he₀ hK_ne_P).2 F hF hFP
      have hesc_I : escStep A b I e₀ p = e₀ := by
        dsimp only [algStep] at hterm
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd he₀_esc h),
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hK_ne_P, hr_gt1⟩ h)] at hterm
        cases hfind : (ℰ K).find? (fun J ↦ decide (escStep A b J e₀ p ≠ e₀)) with
        | some J =>
            change (match (ℰ K).find? (fun J ↦ decide (escStep A b J e₀ p ≠ e₀)) with
              | some J => some (escStep A b J e₀ p) | none => none) = none at hterm
            rw [hfind] at hterm; cases hterm
        | none =>
            by_contra hne_I
            exact absurd (decide_eq_true hne_I) (List.find?_eq_none.mp hfind I hI_mem)
      rw [← escStep_ne_self_iff_hasEscapeAlong hFface.nonempty hIrep he₀
        (hIrep ▸ subset_affineSpan ℝ F (hKF (mem_minimalFace _ e₀))), not_ne_iff]
      exact hesc_I
  intro G hG he₀G hescG; have hKG := minimalFace_subset hG.isFace he₀G
  by_cases hKG_eq : K = G
  · exact hno_K (hKG_eq ▸ hescG)
  · rcases exists_escape_self_or_codimOne_of_escape hP hG.isNonemptyFace ⟨hKface, hKne⟩
        (hKG.ssubset_of_ne hKG_eq) he₀_int hescG with hK | ⟨F, hF1, hFesc⟩
    · exact hno_K hK
    · exact hno_codim1 F hF1 hFesc

/-- Execution trace `[e⁽⁰⁾, e⁽¹⁾, ..., e⁽ᴸ⁾]` of Algorithm 1.1 from $p$-visible $e^{(0)}$. -/
@[expose] def IsAlgTrace (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m)))
    (p : EuclideanSpace ℝ (Fin n)) (seq : List (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (hne : seq ≠ []),
    seq[0]'(List.length_pos_of_ne_nil hne) ∈ polyhedronOfMatrix A b ∧
    IsVisibleFrom (polyhedronOfMatrix A b) p (seq[0]'(List.length_pos_of_ne_nil hne)) ∧
    ∀ (t : ℕ) (ht : t + 1 < seq.length), algStep A b ℰ p seq[t] = some seq[t + 1]

theorem isAlgTrace_pair {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))}
    {p e₀ e₁ : EuclideanSpace ℝ (Fin n)} (he₀ : e₀ ∈ polyhedronOfMatrix A b)
    (hvis : IsVisibleFrom (polyhedronOfMatrix A b) p e₀)
    (hstep : algStep A b ℰ p e₀ = some e₁) : IsAlgTrace A b ℰ p [e₀, e₁] :=
  ⟨List.cons_ne_nil _ _, he₀, hvis, fun t ht ↦ match t with
    | 0 => hstep | _ + 1 => by simp only [List.length_cons, List.length_nil] at ht; omega⟩

theorem IsAlgTrace.mem_polyhedron {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))} (hℰ : IsC1EScheme A b ℰ)
    {p : EuclideanSpace ℝ (Fin n)} {seq : List (EuclideanSpace ℝ (Fin n))}
    (hseq : IsAlgTrace A b ℰ p seq) {t : ℕ} (ht : t < seq.length) :
    seq[t] ∈ polyhedronOfMatrix A b := by
  induction t with
  | zero => exact hseq.2.1
  | succ k ih => exact algStep_mem_polyhedron hℰ (ih (Nat.lt_of_succ_lt ht)) (hseq.2.2.2 k ht)

theorem IsAlgTrace.strictAnti_norm_sub {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))} (hℰ : IsC1EScheme A b ℰ)
    {p : EuclideanSpace ℝ (Fin n)} {seq : List (EuclideanSpace ℝ (Fin n))}
    (hseq : IsAlgTrace A b ℰ p seq) {t₁ t₂ : ℕ} (hlt : t₁ < t₂) (ht₂ : t₂ < seq.length) :
    ‖seq[t₂] - p‖ < ‖seq[t₁] - p‖ := by
  induction t₂ with
  | zero => omega
  | succ k ih =>
      have hstep := algStep_norm_sub_lt hℰ
        (IsAlgTrace.mem_polyhedron hℰ hseq (Nat.lt_of_succ_lt ht₂)) (hseq.2.2.2 k ht₂)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
      · exact hstep.trans (ih hlt' (Nat.lt_of_succ_lt ht₂))
      · exact hstep

/-- **Descent step (line 364)**: `ESC` along $K_{e_0}$ enters a proper face
$K_{e_1} \subset K_{e_0}$. -/
@[expose] def IsDescentStep (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (p e₀ e₁ : EuclideanSpace ℝ (Fin n)) : Prop :=
  let P := polyhedronOfMatrix A b
  escStep A b (pointActiveRows A b e₀) e₀ p = e₁ ∧ e₁ ≠ e₀ ∧ minimalFace P e₁ ⊂ minimalFace P e₀

/-- **Projection step (line 364)**: `ESC` along $K_{e_0}$ lands in $K_{e_0}^\circ$. -/
@[expose] def IsProjectionStep (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (p e₀ e₁ : EuclideanSpace ℝ (Fin n)) : Prop :=
  let P := polyhedronOfMatrix A b
  escStep A b (pointActiveRows A b e₀) e₀ p = e₁ ∧ e₁ ≠ e₀ ∧ minimalFace P e₁ = minimalFace P e₀

/-- **Ascent step (line 364)**: no escape within $K_{e_0}$, and `algStep` escapes along
$\mathcal{E}_{K_{e_0}}$. -/
@[expose] def IsAscentStep (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m)))
    (p e₀ e₁ : EuclideanSpace ℝ (Fin n)) : Prop :=
  escStep A b (pointActiveRows A b e₀) e₀ p = e₀ ∧ algStep A b ℰ p e₀ = some e₁

/-- Trichotomy of steps in Algorithm 1.1 (line 364). -/
theorem algStep_cases {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))}
    {p e₀ e₁ : EuclideanSpace ℝ (Fin n)} (he₀ : e₀ ∈ polyhedronOfMatrix A b)
    (hstep : algStep A b ℰ p e₀ = some e₁) :
    IsDescentStep A b p e₀ e₁ ∨ IsProjectionStep A b p e₀ e₁ ∨ IsAscentStep A b ℰ p e₀ e₁ := by
  by_cases h1 : escStep A b (pointActiveRows A b e₀) e₀ p = e₀
  · exact Or.inr (Or.inr ⟨h1, hstep⟩)
  · have he₁_eq : escStep A b (pointActiveRows A b e₀) e₀ p = e₁ := by
      simpa [algStep, h1] using hstep
    have hP := isConvexPolyhedron_polyhedronOfMatrix A b
    obtain ⟨_, _, t₀, _, _, he'⟩ := isEscapeAlong_escStep_of_ne (minimalFace_nonempty _ e₀)
      (claim_minimalFace_activeSystem A b he₀).2.1 he₀
      (mem_affineRowLocus_iff.mpr fun _ hi ↦ mem_pointActiveRows_iff.mp hi) h1
    have he₁_mem_K : e₁ ∈ minimalFace (polyhedronOfMatrix A b) e₀ := by
      rw [← he₁_eq, he']
      exact (add_smul_affineHullProj_mem_iff_of_isFace hP (hP.isFace_minimalFace he₀)
        (mem_minimalFace _ e₀) p t₀).mp (he' ▸ he₁_eq ▸
          escStep_mem_polyhedron he₀
            (mem_affineRowLocus_iff.mpr fun _ hi ↦ mem_pointActiveRows_iff.mp hi) p)
    have hsub := minimalFace_subset (hP.isFace_minimalFace he₀) he₁_mem_K
    by_cases heq : minimalFace (polyhedronOfMatrix A b) e₁ = minimalFace (polyhedronOfMatrix A b) e₀
    · exact Or.inr (Or.inl ⟨he₁_eq, he₁_eq ▸ h1, heq⟩)
    · exact Or.inl ⟨he₁_eq, he₁_eq ▸ h1, hsub.ssubset_of_ne heq⟩

/-- After a projection step onto $K_{e_0}^\circ$, $e_1 = \pi_{K_{e_0}}$ and there is no further
escape within $K_{e_1}$ (line 364). -/
theorem IsProjectionStep.eq_affineHullProj_and_no_self_escape {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {p e₀ e₁ : EuclideanSpace ℝ (Fin n)} (he₀ : e₀ ∈ polyhedronOfMatrix A b)
    (hproj : IsProjectionStep A b p e₀ e₁) :
    e₁ = affineHullProj (minimalFace (polyhedronOfMatrix A b) e₀) p ∧
      escStep A b (pointActiveRows A b e₁) e₁ p = e₁ := by
  have hP := isConvexPolyhedron_polyhedronOfMatrix A b
  obtain ⟨hesc, _, hKeq⟩ := hproj
  have he₁P : e₁ ∈ polyhedronOfMatrix A b :=
    hesc ▸ escStep_mem_polyhedron he₀
      (mem_affineRowLocus_iff.mpr fun _ hi ↦ mem_pointActiveRows_iff.mp hi) p
  have he₁_proj : e₁ = affineHullProj (minimalFace (polyhedronOfMatrix A b) e₀) p :=
    hesc ▸ escStep_eq_affineHullProj_of_mem_intrinsicInterior (hP.isFace_minimalFace he₀)
      (mem_minimalFace _ e₀) (claim_minimalFace_activeSystem A b he₀).2.1
      (hesc ▸ hKeq ▸ hP.mem_intrinsicInterior_minimalFace he₁P)
  obtain ⟨_, hK1rep, he₁_int1⟩ := claim_minimalFace_activeSystem A b he₁P
  refine ⟨he₁_proj, not_ne_iff.mp fun hne ↦ ?_⟩
  have hesc1 := (escStep_ne_self_iff_hasEscapeAlong (minimalFace_nonempty _ e₁) hK1rep he₁P
    (mem_affineRowLocus_iff.mpr fun _ hi ↦ mem_pointActiveRows_iff.mp hi) p).mp hne
  rw [hasEscapeAlong_iff_ne_of_mem_intrinsicInterior hP.isClosed
    (minimalFace_subset (isFace_self _) he₁P) he₁_int1, hKeq, ← he₁_proj] at hesc1
  exact hesc1 rfl

/-- **Non-revisitation of ascended faces (line 370)**: if step $t$ ascends through $K_{e^{(t)}}$,
then $e^{(j)} \notin K_{e^{(t)}}$ for all $j > t$. -/
theorem not_mem_minimalFace_of_isAscentStep {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))} (hℰ : IsC1EScheme A b ℰ)
    {p : EuclideanSpace ℝ (Fin n)} {seq : List (EuclideanSpace ℝ (Fin n))}
    (hseq : IsAlgTrace A b ℰ p seq) {t j : ℕ} (ht : t + 1 < seq.length)
    (hasc : IsAscentStep A b ℰ p seq[t] seq[t + 1]) (hlt : t < j) (hj : j < seq.length) :
    seq[j] ∉ minimalFace (polyhedronOfMatrix A b) seq[t] := by
  have hP := isConvexPolyhedron_polyhedronOfMatrix A b
  have hetP := IsAlgTrace.mem_polyhedron hℰ hseq (Nat.lt_of_succ_lt ht)
  obtain ⟨_, hKrep, het_int⟩ := claim_minimalFace_activeSystem A b hetP
  have het_proj : affineHullProj (minimalFace (polyhedronOfMatrix A b) seq[t]) p = seq[t] :=
    (not_hasEscapeAlong_iff_eq_of_mem_intrinsicInterior hP.isClosed
      (minimalFace_subset (isFace_self _) hetP) het_int).mp
      (by rw [← escStep_ne_self_iff_hasEscapeAlong (minimalFace_nonempty _ seq[t]) hKrep hetP
        (mem_affineRowLocus_iff.mpr fun _ hi ↦ mem_pointActiveRows_iff.mp hi) p, not_ne_iff]
          exact hasc.1)
  intro hmem
  have hpyth := norm_sub_sq_eq_norm_sub_affineHullProj_sq_add
    (minimalFace_nonempty _ seq[t]) p (subset_affineSpan ℝ _ hmem)
  have hsq_lt := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (IsAlgTrace.strictAnti_norm_sub hℰ hseq hlt hj)
  rw [het_proj] at hpyth; nlinarith [sq_nonneg ‖seq[j] - seq[t]‖]

theorem lineMap_affineHullProj_mem_affineRowLocus {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {I : Finset (Fin m)} {e₀ p : EuclideanSpace ℝ (Fin n)} (t : ℝ)
    (he₀I : e₀ ∈ affineRowLocus A b I) :
    e₀ + t • (affineHullProj (affineRowLocus A b I) p - e₀) ∈ affineRowLocus A b I := by
  have hm := AffineMap.lineMap_mem t (subset_affineSpan ℝ _ he₀I)
    (affineHullProj_mem_affineSpan ⟨e₀, he₀I⟩ p)
  rwa [← SetLike.mem_coe, coe_affineSpan_affineRowLocus, AffineMap.lineMap_apply, vsub_eq_sub,
    vadd_eq_add, add_comm] at hm

theorem eq_affineHullProj_of_step_to_intrinsicInterior {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))}
    (hℰ : IsC1EScheme A b ℰ) {p e₀ e₁ : EuclideanSpace ℝ (Fin n)}
    (he₀P : e₀ ∈ polyhedronOfMatrix A b) (hstep : algStep A b ℰ p e₀ = some e₁)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : IsFace (polyhedronOfMatrix A b) F)
    (he₀F : e₀ ∈ F) (he₁_int : e₁ ∈ intrinsicInterior ℝ F) : e₁ = affineHullProj F p := by
  obtain ⟨I, hI_sub, hesc_eq, hne_I⟩ := algStep_exists_rowSet hℰ he₀P hstep
  let L := affineRowLocus A b I
  have he₀L : e₀ ∈ L :=
    mem_affineRowLocus_iff.mpr fun _ hi ↦ mem_pointActiveRows_iff.mp (hI_sub hi)
  have hspanL := coe_affineSpan_affineRowLocus A b I
  obtain ⟨_, _, t₀, ht₀, hmax, he_step⟩ :=
    hesc_eq ▸ isEscapeAlong_escStep_of_ne ⟨e₀, he₀L⟩ hspanL he₀P he₀L hne_I
  have he₁L : e₁ ∈ L := he_step ▸ lineMap_affineHullProj_mem_affineRowLocus t₀ he₀L
  have hF_sub_L : (affineSpan ℝ F : Set (EuclideanSpace ℝ (Fin n))) ⊆ L := by
    intro x hx; rw [mem_affineRowLocus_iff]; intro i hi
    let g : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ := -(rowAffine A b i).toAffineMap
    have hx0 : g x = (0 : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ) x :=
      AffineMap.eqOn_affineSpan (s := F) (f := g) (g := 0) (fun z hz ↦
        TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior
          (fun w hw ↦ by
            change 0 ≤ -(rowAffine A b i w); rw [neg_nonneg, rowAffine_apply, sub_nonpos]
            exact (mem_polyhedronOfMatrix_iff.mp ((isFace_iff.mp hF).subset hw)) i)
          he₁_int (by
            change -(rowAffine A b i e₁) = 0
            rw [neg_eq_zero, rowAffine_apply, (mem_affineRowLocus_iff.mp he₁L) i hi, sub_self])
          hz) hx
    change -(rowAffine A b i x) = 0 at hx0; rwa [neg_eq_zero, rowAffine_apply, sub_eq_zero] at hx0
  have hπL_mem_F : affineHullProj L p ∈ affineSpan ℝ F := by
    have hline : AffineMap.lineMap e₀ e₁ t₀⁻¹ = affineHullProj L p := by
      rw [he_step, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left,
        smul_smul, inv_mul_cancel₀ ht₀.1.ne', one_smul, sub_add_cancel]
    exact hline ▸ AffineMap.lineMap_mem t₀⁻¹ (subset_affineSpan ℝ F he₀F)
      (subset_affineSpan ℝ F (intrinsicInterior_subset he₁_int))
  have hproj_eq : affineHullProj L p = affineHullProj F p := by
    symm; rw [eq_affineHullProj_iff ⟨e₀, he₀F⟩]
    exact ⟨hπL_mem_F, fun y hy ↦ inner_sub_affineHullProj_eq_zero ⟨e₀, he₀L⟩ p
      (by change y ∈ (affineSpan ℝ L : Set _); rw [hspanL]; exact hF_sub_L hy)⟩
  rw [hproj_eq] at he_step
  rcases eq_or_lt_of_le ht₀.2 with ht₀1 | ht₀_lt1
  · simp [he_step, ht₀1]
  · exfalso
    have hdir : affineHullProj F p - e₁ ∈ (affineSpan ℝ F).direction := by
      rw [show affineHullProj F p - e₁ = (1 - t₀) • (affineHullProj F p - e₀) by
        rw [he_step]; module]
      exact Submodule.smul_mem _ (1 - t₀) (AffineSubspace.vsub_mem_direction
        (affineHullProj_mem_affineSpan ⟨e₀, he₀F⟩ p) (subset_affineSpan ℝ F he₀F))
    obtain ⟨δ, hmemF, hδ⟩ := (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior he₁_int
      hdir).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists
    have hstep_eq : e₁ + δ • (affineHullProj F p - e₁) =
        e₀ + (t₀ + δ * (1 - t₀)) • (affineHullProj L p - e₀) := by rw [hproj_eq, he_step]; module
    have hle := hmax.2 ⟨⟨by nlinarith [ht₀.1, hδ.1, ht₀_lt1], by nlinarith [ht₀_lt1, hδ.2]⟩,
      hstep_eq ▸ (isFace_iff.mp hF).subset hmemF⟩
    nlinarith [hδ.1, sub_pos.mpr ht₀_lt1]

/-- Repaired Algorithm 1.1 step (Theorem `th:qm1p11`): if `algStep` finds no boundary escape,
checks `escStep A b ∅ e₀ p` along $\mathcal{P}$ itself so non-$p$-visible facet iterates escape
across $\mathcal{P}$ to a $p$-visible point. -/
noncomputable def repairedAlgStep (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m)))
    (p e₀ : EuclideanSpace ℝ (Fin n)) : Option (EuclideanSpace ℝ (Fin n)) :=
  match algStep A b ℰ p e₀ with
  | some e₁ => some e₁
  | none => let e₁ := escStep A b ∅ e₀ p; if e₁ ≠ e₀ then some e₁ else none

/-- At termination (`repairedAlgStep A b ℰ p e₀ = none`), $e_0$ is unconditionally the unique
nearest point of $\mathcal{P}$ to $p$ (repairing line 353 via Theorem `th:qm1p11`). -/
theorem isNearestPoint_of_repairedAlgStep_eq_none {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))}
    (hfull : affineDim (polyhedronOfMatrix A b) = n)
    {p e₀ : EuclideanSpace ℝ (Fin n)} (hp : p ∉ polyhedronOfMatrix A b)
    (he₀ : e₀ ∈ polyhedronOfMatrix A b) (hℰ : IsC1EScheme A b ℰ)
    (hterm : repairedAlgStep A b ℰ p e₀ = none) :
    IsNearestPoint (polyhedronOfMatrix A b) p e₀ := by
  dsimp only [repairedAlgStep] at hterm
  cases h1 : algStep A b ℰ p e₀ with
  | some _ => simp [h1] at hterm
  | none =>
      simp only [h1] at hterm; split_ifs at hterm with h2
      have hP := isConvexPolyhedron_polyhedronOfMatrix A b
      have hspanP := coe_affineSpan_eq_univ_of_affineDim_eq_n hfull he₀
      have hrep_empty : RepresentsFace A b (polyhedronOfMatrix A b) (∅ : Finset (Fin m)) := by
        rw [representsFace_iff, hspanP]; ext x; simp
      have hvis : IsVisibleFrom (polyhedronOfMatrix A b) p e₀ := by
        rw [isVisibleFrom_iff_not_hasEscapeAlong hP.isClosed ⟨hspanP ▸ Set.mem_univ p, hp⟩ he₀,
          ← escStep_ne_self_iff_hasEscapeAlong ⟨e₀, he₀⟩ hrep_empty he₀ (by simp) p, not_ne_iff]
        exact not_ne_iff.mp h2
      exact isNearestPoint_of_algStep_eq_none hfull hp he₀ hvis hℰ h1

end AlgorithmOneOne

end Papers.arxiv_2302_09139

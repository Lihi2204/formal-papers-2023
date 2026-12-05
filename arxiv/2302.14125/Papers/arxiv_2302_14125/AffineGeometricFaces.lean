module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Gärtner, Manuel Wettstein, "A Note on
   the Faces of the Dual Koch Arrangement", arXiv:2302.14125 (v1),
   https://arxiv.org/abs/2302.14125v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14125.AffineFaces

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Geometric 1D-Face Incidence, Exhaustive Face Partition, and Affine Face Categorization

This module bridges the combinatorial sign-vector analysis of the dual Koch arrangement $K^*_s$ in
`AffineFaces.lean` to purely geometric 1-dimensional face incidence (`affineFaceEdgeCount`) on
`HyperplaneArrangement.FaceOfDim` in `EuclideanSpace ℝ (Fin 2)`:

1. **Geometric edge count of a 2-dimensional face**:
   `affineFaceEdgeCount A F`, defined as `{E : FaceOfDim A 1 | E.1.1 ⊆ closure F.1.1}.ncard`.
2. **Characterization of 1D faces and closure incidence in $K^*_s$**:
   - Every 1D face `E : FaceOfDim (dualKochArrangement ε s) 1` has a unique vanishing dual line $i$.
   - Conversely, for every strict sign vector $\sigma$ and $i \in \mathrm{edgeFinset}\;\sigma$,
     the stratum `faceOfSign (dualKochArrangement ε s) (wallSign σ i)` is a 1D face in the closure
     of `faceOfSign (dualKochArrangement ε s) σ`.
   - `affineFaceEdgeCount_dualKochArrangement_eq_edgeCount`: exact equality between geometric
     1D-face incidence count and combinatorial `edgeCount`.
3. **Mutually exclusive and exhaustive 5-way face partition**:
   `face_categories_disjoint_and_exhaustive`, proving that every 2D face of $K^*_s$ belongs to
   at least one and at most one of the five geometric categories.
4. **Geometric affine face categorization**:
   `lemma_1_faces` (for any sufficiently flat schedule $\varepsilon$) and `lemma_1_canonical_faces`
   (for `canonicalDualKochArrangement s`, requiring only $1 \le s$).

## Main declarations

- `Papers.arxiv_2302_14125.affineFaceEdgeCount`
- `Papers.arxiv_2302_14125.affineFaceEdgeCount_dualKochArrangement_eq_edgeCount`
- `Papers.arxiv_2302_14125.face_categories_disjoint_and_exhaustive`
- `Papers.arxiv_2302_14125.lemma_1_faces`
- `Papers.arxiv_2302_14125.lemma_1_canonical_faces`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.14125v1`, Section "The dual
Koch arrangement", , ,
).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_14125

open Bornology EuclideanSpace Finset HyperplaneArrangement Set

/-! ### 1. Geometric 1D-face incidence count of a 2D face -/

/-- Number of 1-dimensional faces (edges) of an affine arrangement `A` contained in the
topological closure of a 2-dimensional face `F`. -/
noncomputable def affineFaceEdgeCount {ι : Type*}
    (A : ι → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) × ℝ)
    (F : FaceOfDim A 2) : ℕ :=
  {E : FaceOfDim A 1 | E.1.1 ⊆ closure F.1.1}.ncard

theorem affineFaceEdgeCount_def {ι : Type*}
    (A : ι → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) × ℝ)
    (F : FaceOfDim A 2) :
    affineFaceEdgeCount A F = {E : FaceOfDim A 1 | E.1.1 ⊆ closure F.1.1}.ncard := by rfl

/-- On any finitely indexed arrangement `A`, the set of 1-dimensional faces contained in the
closure of `F` is finite. -/
theorem finite_faceOfDim_one_subset_closure {ι : Type*} [Finite ι]
    (A : ι → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) × ℝ)
    (F : FaceOfDim A 2) :
    {E : FaceOfDim A 1 | E.1.1 ⊆ closure F.1.1}.Finite :=
  Set.toFinite _

/-! ### 2. Exact bridge between geometric 1D-face incidence and `edgeCount` -/

private lemma wallSign_self {s : ℕ} (σ : KochIndex s → SignType) (i : KochIndex s) :
    wallSign σ i i = 0 :=
  Function.update_self i 0 σ

private lemma wallSign_of_ne {s : ℕ} (σ : KochIndex s → SignType) {i m : KochIndex s}
    (hmi : m ≠ i) : wallSign σ i m = σ m :=
  Function.update_of_ne hmi 0 σ

private lemma wallSign_injective_of_isStrictSignVector {s : ℕ} {σ : KochIndex s → SignType}
    (hσ : IsStrictSignVector σ) : Function.Injective (wallSign σ) := by
  intro i₁ i₂ h
  by_contra hne
  have h1 : wallSign σ i₁ i₁ = wallSign σ i₂ i₁ := congrFun h i₁
  rw [wallSign_self, wallSign_of_ne σ hne] at h1
  exact hσ i₁ h1.symm

private lemma sign_add_eq_of_abs_lt' {a b : ℝ} {c : SignType} (hc : c = 1 ∨ c = -1)
    (ha : SignType.sign a = c) (hb : |b| < |a|) : SignType.sign (a + b) = c := by
  rcases hc with rfl | rfl
  · rw [sign_eq_one_iff] at ha ⊢; rw [abs_of_pos ha] at hb; linarith [(abs_lt.mp hb).1]
  · rw [sign_eq_neg_one_iff] at ha ⊢; rw [abs_of_neg ha] at hb; linarith [(abs_lt.mp hb).2]

private lemma exists_unique_zero_of_faceOfDim_one {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s)
    (E : FaceOfDim (dualKochArrangement ε s) 1) :
    ∃! i : KochIndex s, signOfFace (dualKochArrangement ε s) E.1 i = 0 := by
  let A := dualKochArrangement ε s
  let τ := signOfFace A E.1
  have hex : ∃ i : KochIndex s, τ i = 0 := by
    by_contra! hstrict
    have hdim2 : faceDim E.1.1 = 2 := (faceDim_eq_two_iff_isStrictSignVector E.1).mpr hstrict
    have hdim1 : faceDim E.1.1 = 1 := E.2
    omega
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hji
  have hE_eq : E.1.1 = faceOfSign A τ := (faceOfSign_signOfFace A E.1).symm
  have hsubsingle : ∀ y ∈ E.1.1, ∀ x ∈ E.1.1, y = x := by
    intro y hy x hx
    rw [hE_eq, mem_faceOfSign_iff] at hx hy
    have hxi : eval (A i) x = 0 := sign_eq_zero_iff.mp ((congrFun hx i).trans hi)
    have hyi : eval (A i) y = 0 := sign_eq_zero_iff.mp ((congrFun hy i).trans hi)
    have hxj : eval (A j) x = 0 := sign_eq_zero_iff.mp ((congrFun hx j).trans hj)
    have hyj : eval (A j) y = 0 := sign_eq_zero_iff.mp ((congrFun hy j).trans hj)
    simp only [A, eval_dualKochArrangement] at hxi hyi hxj hyj
    have hmul : (kochPoint ε s i 0 - kochPoint ε s j 0) * (y 0 - x 0) =
        (y 1 - kochPoint ε s j 0 * y 0 + kochPoint ε s j 1) -
          (x 1 - kochPoint ε s j 0 * x 0 + kochPoint ε s j 1) -
          ((y 1 - kochPoint ε s i 0 * y 0 + kochPoint ε s i 1) -
            (x 1 - kochPoint ε s i 0 * x 0 + kochPoint ε s i 1)) := by ring
    rw [hyj, hxj, hyi, hxi] at hmul
    norm_num at hmul
    have hslope_ne : kochPoint ε s i 0 - kochPoint ε s j 0 ≠ 0 :=
      sub_ne_zero.mpr fun h0 ↦ hji ((strictMono_kochPoint_x hs hflat).injective h0.symm)
    have hyx0 : y 0 = x 0 := sub_eq_zero.mp (hmul.resolve_left hslope_ne)
    have hyx1 : y 1 = x 1 := by rw [hyx0] at hyi; linarith
    exact point2_ext hyx0 hyx1
  have hspan_bot : vectorSpan ℝ E.1.1 = ⊥ := by
    rw [eq_bot_iff, vectorSpan_def, Submodule.span_le]
    rintro v ⟨y, hy, x, hx, rfl⟩
    simp [hsubsingle y hy x hx]
  have hdim0 : faceDim E.1.1 = 0 := by
    rw [faceDim_def, hspan_bot, finrank_bot]
  have hdim1 : faceDim E.1.1 = 1 := E.2
  omega

private lemma isFace_and_faceDim_wallSign_eq_one {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {σ : KochIndex s → SignType}
    (hσ : IsStrictSignVector σ) {i : KochIndex s} (hedge : HasEdgeAlong σ i) :
    IsFace (dualKochArrangement ε s) (faceOfSign (dualKochArrangement ε s) (wallSign σ i)) ∧
      faceDim (faceOfSign (dualKochArrangement ε s) (wallSign σ i)) = 1 := by
  let A := dualKochArrangement ε s
  let W := faceOfSign A (wallSign σ i)
  obtain ⟨x₀, hx₀⟩ := (nonempty_wallSign_iff_hasEdgeAlong hs hflat hσ i).mpr hedge
  have hface : IsFace A W := (isFace_def A W).mpr ⟨⟨x₀, hx₀⟩, wallSign σ i, rfl⟩
  refine ⟨hface, ?_⟩
  have hle : vectorSpan ℝ W ≤ LinearMap.ker (A i).1 := fun v hv ↦
    map_eq_zero_of_mem_vectorSpan_faceOfSign A (wallSign σ i) (wallSign_self σ i) hv
  have hnot_top : LinearMap.ker (A i).1 ≠ ⊤ := fun htop ↦ by
    have hmem : mkPoint2 0 1 - 0 ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) := trivial
    rw [← htop, LinearMap.mem_ker, ← eval_sub_eq] at hmem
    simp only [A, eval_dualKochArrangement, mkPoint2_zero, mkPoint2_one, PiLp.zero_apply] at hmem
    linarith
  have hdim_lt : faceDim W < 2 := by
    have hlt := (Submodule.finrank_mono hle).trans_lt (Submodule.finrank_lt hnot_top)
    rwa [finrank_euclideanSpace_fin, ← faceDim_def] at hlt
  have hx₀_i : eval (A i) x₀ = 0 :=
    sign_eq_zero_iff.mp ((congrFun hx₀ i).trans (wallSign_self σ i))
  have hx₀_eq : x₀ = pointOnDualLine ε s i (x₀ 0) :=
    (eval_eq_zero_iff_eq_pointOnDualLine ε s i x₀).mp hx₀_i
  have hx₀_bounds := (pointOnDualLine_mem_wallSign_iff hs hflat hσ i (x₀ 0)).mp (hx₀_eq ▸ hx₀)
  let Rset : Finset ℝ := insert 1
    ((Finset.univ.filter fun m' : KochIndex s ↦ IsRightBoundIndex σ i m').image
      fun m' ↦ interX ε s i m' - x₀ 0)
  have hmin_pos : 0 < Rset.min' (Finset.insert_nonempty 1 _) := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact zero_lt_one
    · obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hr'
      exact sub_pos.mpr (hx₀_bounds.2 m' (Finset.mem_filter.mp hm').2)
  let δ : ℝ := Rset.min' (Finset.insert_nonempty 1 _) / 2
  have hδ_pos : 0 < δ := half_pos hmin_pos
  let x₁ : EuclideanSpace ℝ (Fin 2) := pointOnDualLine ε s i (x₀ 0 + δ)
  have hx₁ : x₁ ∈ W := by
    refine (pointOnDualLine_mem_wallSign_iff hs hflat hσ i (x₀ 0 + δ)).mpr ⟨fun m hm ↦ ?_,
      fun m' hm' ↦ ?_⟩
    · linarith [hx₀_bounds.1 m hm]
    · have hmem : interX ε s i m' - x₀ 0 ∈ Rset :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨m', Finset.mem_filter.mpr ⟨Finset.mem_univ m', hm'⟩, rfl⟩)
      have hle_min := Rset.min'_le _ hmem
      dsimp only [δ]
      linarith
  have hv_mem : x₁ -ᵥ x₀ ∈ vectorSpan ℝ W := vsub_mem_vectorSpan ℝ hx₁ hx₀
  have hv_ne : x₁ -ᵥ x₀ ≠ 0 := fun h0 ↦ by
    have hcoord := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h0
    simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.zero_apply, x₁, pointOnDualLine_zero] at hcoord
    linarith
  have hdim_ne0 : faceDim W ≠ 0 := fun h0 ↦ by
    rw [faceDim_def, Submodule.finrank_eq_zero] at h0
    rw [h0] at hv_mem
    exact hv_ne (by simpa using hv_mem)
  exact le_antisymm (Nat.lt_succ_iff.mp hdim_lt) (Nat.pos_of_ne_zero hdim_ne0)

private lemma wallSign_subset_closure {ε : ℕ → ℝ} {s : ℕ}
    {σ : KochIndex s → SignType} (hσ : IsStrictSignVector σ) (i : KochIndex s) :
    faceOfSign (dualKochArrangement ε s) (wallSign σ i) ⊆
      closure (faceOfSign (dualKochArrangement ε s) σ) := by
  let A := dualKochArrangement ε s
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε₀ hε₀
  let S : Finset ℝ := insert (ε₀ / (‖mkPoint2 0 1‖ + 1))
    ((Finset.univ.erase i).image fun m ↦ |eval (A m) x|)
  have hmin_pos : 0 < S.min' (Finset.insert_nonempty _ _) := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact div_pos hε₀ (by positivity)
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr'
      have hmi : m ≠ i := Finset.ne_of_mem_erase hm
      have hxm : SignType.sign (eval (A m) x) = σ m := by
        simpa only [signVector_apply, wallSign_of_ne σ hmi] using congrFun hx m
      exact abs_pos.mpr fun h0 ↦ hσ m (by rw [h0, sign_zero] at hxm; exact hxm.symm)
  let δ : ℝ := S.min' (Finset.insert_nonempty _ _) / 2
  have hδ_pos : 0 < δ := half_pos hmin_pos
  let dir : ℝ := if σ i = 1 then δ else -δ
  have hdir_abs : |dir| = δ := by
    dsimp only [dir]; split_ifs <;> simp [abs_of_pos hδ_pos]
  let y : EuclideanSpace ℝ (Fin 2) := x + dir • mkPoint2 0 1
  refine ⟨y, ?_, ?_⟩
  · rw [mem_faceOfSign_iff]
    funext m
    have heval : eval (A m) y = eval (A m) x + dir := by
      simp only [A, y, eval_dualKochArrangement, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        mkPoint2_zero, mkPoint2_one]
      ring
    rw [signVector_apply, heval]
    by_cases hmi : m = i
    · subst hmi
      have hxi : eval (A m) x = 0 :=
        sign_eq_zero_iff.mp ((congrFun hx m).trans (wallSign_self σ m))
      rw [hxi, zero_add]
      rcases hσ.eq_one_or_neg_one m with hpos | hneg
      · simp [dir, hpos, sign_pos hδ_pos]
      · simp [dir, hneg, sign_neg (neg_lt_zero.mpr hδ_pos)]
    · have hxm : SignType.sign (eval (A m) x) = σ m := by
        simpa only [signVector_apply, wallSign_of_ne σ hmi] using congrFun hx m
      have hmem : |eval (A m) x| ∈ S :=
        Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hmi, mem_univ m⟩))
      have hle_min := S.min'_le _ hmem
      refine sign_add_eq_of_abs_lt' (hσ.eq_one_or_neg_one m) hxm ?_
      rw [hdir_abs]
      dsimp only [δ]
      linarith
  · rw [dist_eq_norm]
    have hdiff : x - y = (-dir) • mkPoint2 0 1 := by simp [y]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, hdir_abs]
    have hmem : ε₀ / (‖mkPoint2 0 1‖ + 1) ∈ S := Finset.mem_insert_self _ _
    have hle_min := S.min'_le _ hmem
    have hδ_lt : δ < ε₀ / (‖mkPoint2 0 1‖ + 1) := by dsimp only [δ]; linarith
    have hmul := (lt_div_iff₀ (by positivity : 0 < ‖mkPoint2 0 1‖ + 1)).mp hδ_lt
    nlinarith [norm_nonneg (mkPoint2 0 1)]

private lemma subset_closure_iff_eq_wallSign {ε : ℕ → ℝ} {s : ℕ}
    (F : FaceOfDim (dualKochArrangement ε s) 2)
    (E : FaceOfDim (dualKochArrangement ε s) 1)
    {i : KochIndex s} (hi : signOfFace (dualKochArrangement ε s) E.1 i = 0)
    (hne_zero : ∀ m : KochIndex s, m ≠ i → signOfFace (dualKochArrangement ε s) E.1 m ≠ 0) :
    E.1.1 ⊆ closure F.1.1 ↔
      signOfFace (dualKochArrangement ε s) E.1 =
        wallSign (signOfFace (dualKochArrangement ε s) F.1) i := by
  have hσ : IsStrictSignVector (signOfFace (dualKochArrangement ε s) F.1) :=
    (faceDim_eq_two_iff_isStrictSignVector F.1).mp F.2
  have hF_eq : F.1.1 = faceOfSign (dualKochArrangement ε s)
      (signOfFace (dualKochArrangement ε s) F.1) :=
    (faceOfSign_signOfFace (dualKochArrangement ε s) F.1).symm
  have hE_eq : E.1.1 = faceOfSign (dualKochArrangement ε s)
      (signOfFace (dualKochArrangement ε s) E.1) :=
    (faceOfSign_signOfFace (dualKochArrangement ε s) E.1).symm
  refine ⟨fun hsub ↦ ?_, fun hτ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := E.1.2.1
    have hx_cl : x ∈ closure F.1.1 := hsub hx
    have hx_τ : signVector (dualKochArrangement ε s) x =
        signOfFace (dualKochArrangement ε s) E.1 := by
      rwa [hE_eq, mem_faceOfSign_iff] at hx
    funext m
    by_cases hmi : m = i
    · subst hmi; rw [hi, wallSign_self]
    · rw [wallSign_of_ne _ hmi]
      have heval_cont : Continuous (eval (dualKochArrangement ε s m)) := by
        have hdef : eval (dualKochArrangement ε s m) =
            fun y ↦ (dualKochArrangement ε s m).1 y - (dualKochArrangement ε s m).2 :=
          funext (eval_def (dualKochArrangement ε s m))
        rw [hdef]
        exact (dualKochArrangement ε s m).1.continuous_of_finiteDimensional.sub continuous_const
      have hxm_sign : SignType.sign (eval (dualKochArrangement ε s m) x) =
          signOfFace (dualKochArrangement ε s) E.1 m := congrFun hx_τ m
      have hxm_ne0 : eval (dualKochArrangement ε s m) x ≠ 0 := fun h0 ↦ hne_zero m hmi (by
        rw [h0, sign_zero] at hxm_sign; exact hxm_sign.symm)
      rcases hσ.eq_one_or_neg_one m with hpos | hneg
      · have hF_nonneg : F.1.1 ⊆ {y | 0 ≤ eval (dualKochArrangement ε s m) y} := fun y hy ↦ by
          have hym : SignType.sign (eval (dualKochArrangement ε s m) y) =
              signOfFace (dualKochArrangement ε s) F.1 m := congrFun (hF_eq ▸ hy) m
          rw [hpos, sign_eq_one_iff] at hym
          exact hym.le
        have hx_nn : 0 ≤ eval (dualKochArrangement ε s m) x :=
          closure_minimal hF_nonneg (isClosed_le continuous_const heval_cont) hx_cl
        rw [← hxm_sign, hpos, sign_pos (lt_of_le_of_ne hx_nn hxm_ne0.symm)]
      · have hF_nonpos : F.1.1 ⊆ {y | eval (dualKochArrangement ε s m) y ≤ 0} := fun y hy ↦ by
          have hym : SignType.sign (eval (dualKochArrangement ε s m) y) =
              signOfFace (dualKochArrangement ε s) F.1 m := congrFun (hF_eq ▸ hy) m
          rw [hneg, sign_eq_neg_one_iff] at hym
          exact hym.le
        have hx_np : eval (dualKochArrangement ε s m) x ≤ 0 :=
          closure_minimal hF_nonpos (isClosed_le heval_cont continuous_const) hx_cl
        rw [← hxm_sign, hneg, sign_neg (lt_of_le_of_ne hx_np hxm_ne0)]
  · rw [hE_eq, hF_eq, hτ]
    exact wallSign_subset_closure hσ i

/-- For every 2-dimensional face `F` of the dual Koch arrangement $K^*_s$ ($s \ge 1$) under any
sufficiently flat schedule $\varepsilon$, the geometric 1D-face incidence count
`affineFaceEdgeCount (dualKochArrangement ε s) F` equals the combinatorial `edgeCount` of its sign
vector. -/
theorem affineFaceEdgeCount_dualKochArrangement_eq_edgeCount {ε : ℕ → ℝ} {s : ℕ}
    (hs : 1 ≤ s) (hflat : IsSufficientlyFlat ε s)
    (F : FaceOfDim (dualKochArrangement ε s) 2) :
    affineFaceEdgeCount (dualKochArrangement ε s) F =
      edgeCount (signOfFace (dualKochArrangement ε s) F.1) := by
  classical
  let A := dualKochArrangement ε s
  let σ := signOfFace A F.1
  have hσ : IsStrictSignVector σ := (faceDim_eq_two_iff_isStrictSignVector F.1).mp F.2
  have hcoe : (↑(Finset.univ.filter fun E : FaceOfDim A 1 ↦ E.1.1 ⊆ closure F.1.1) :
      Set (FaceOfDim A 1)) = {E : FaceOfDim A 1 | E.1.1 ⊆ closure F.1.1} := by
    ext E; simp
  have hinj_sign : Function.Injective (fun E : FaceOfDim A 1 ↦ signOfFace A E.1) :=
    fun _ _ h ↦ FaceOfDim.ext (signOfFace_injective A h)
  rw [affineFaceEdgeCount_def, ← hcoe, Set.ncard_coe_finset,
    ← Finset.card_image_of_injective _ hinj_sign, edgeCount_def,
    ← Finset.card_image_of_injective (edgeFinset σ) (wallSign_injective_of_isStrictSignVector hσ)]
  congr 1
  ext τ
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_edgeFinset_iff]
  constructor
  · rintro ⟨E, hsub, rfl⟩
    obtain ⟨i, hi, hi_uniq⟩ := exists_unique_zero_of_faceOfDim_one hs hflat E
    have hne_zero : ∀ m : KochIndex s, m ≠ i → signOfFace A E.1 m ≠ 0 :=
      fun m hm h0 ↦ hm (hi_uniq m h0)
    have hτ_eq := (subset_closure_iff_eq_wallSign F E hi hne_zero).mp hsub
    have hne_wall : (faceOfSign A (wallSign σ i)).Nonempty := by
      rw [← hτ_eq, faceOfSign_signOfFace]
      exact E.1.2.1
    exact ⟨i, (nonempty_wallSign_iff_hasEdgeAlong hs hflat hσ i).mp hne_wall, hτ_eq.symm⟩
  · rintro ⟨i, hedge, rfl⟩
    obtain ⟨hface, hdim1⟩ := isFace_and_faceDim_wallSign_eq_one hs hflat hσ hedge
    let E : FaceOfDim A 1 := ⟨⟨faceOfSign A (wallSign σ i), hface⟩, hdim1⟩
    have hsignE : signOfFace A E.1 = wallSign σ i := by
      obtain ⟨x, hx⟩ := hface.1
      rw [signOfFace_eq_signVector hx]
      exact (mem_faceOfSign_iff A (wallSign σ i) x).mp hx
    have hsub : E.1.1 ⊆ closure F.1.1 := by
      rw [← faceOfSign_signOfFace A F.1]
      exact wallSign_subset_closure hσ i
    exact ⟨E, hsub, hsignE⟩

/-! ### 3. Mutually exclusive and exhaustive 5-way categorization of 2D faces -/

private lemma five_way_partition_of {P₁ P₂ L R P₅ : Prop}
    (h12 : ¬ (P₁ ∧ P₂))
    (h34 : ¬ ((¬ P₁ ∧ ¬ P₂ ∧ L) ∧ (¬ P₁ ∧ ¬ P₂ ∧ R)))
    (h5 : P₅ ↔ ¬ P₁ ∧ ¬ P₂ ∧ ¬ (¬ P₁ ∧ ¬ P₂ ∧ L) ∧ ¬ (¬ P₁ ∧ ¬ P₂ ∧ R)) :
    (P₁ ∨ P₂ ∨ (¬ P₁ ∧ ¬ P₂ ∧ L) ∨ (¬ P₁ ∧ ¬ P₂ ∧ R) ∨ P₅) ∧
      ¬ (P₁ ∧ P₂) ∧
      ¬ (P₁ ∧ (¬ P₁ ∧ ¬ P₂ ∧ L)) ∧
      ¬ (P₁ ∧ (¬ P₁ ∧ ¬ P₂ ∧ R)) ∧
      ¬ (P₁ ∧ P₅) ∧
      ¬ (P₂ ∧ (¬ P₁ ∧ ¬ P₂ ∧ L)) ∧
      ¬ (P₂ ∧ (¬ P₁ ∧ ¬ P₂ ∧ R)) ∧
      ¬ (P₂ ∧ P₅) ∧
      ¬ ((¬ P₁ ∧ ¬ P₂ ∧ L) ∧ (¬ P₁ ∧ ¬ P₂ ∧ R)) ∧
      ¬ ((¬ P₁ ∧ ¬ P₂ ∧ L) ∧ P₅) ∧
      ¬ ((¬ P₁ ∧ ¬ P₂ ∧ R) ∧ P₅) := by
  tauto

/-- Every 2-dimensional face `F` of the dual Koch arrangement $K^*_s$ ($s \ge 1$) under any
sufficiently flat schedule $\varepsilon$ satisfies at least one and at most one of the five
geometric face predicates:
1. `HasNoUpperBoundary F.1.1`
2. `HasNoLowerBoundary F.1.1`
3. `¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedLeft F.1.1`
4. `¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedRight F.1.1`
5. `Bornology.IsBounded F.1.1`. -/
theorem face_categories_disjoint_and_exhaustive {ε : ℕ → ℝ} {s : ℕ}
    (hs : 1 ≤ s) (hflat : IsSufficientlyFlat ε s)
    (F : FaceOfDim (dualKochArrangement ε s) 2) :
    (HasNoUpperBoundary F.1.1 ∨
      HasNoLowerBoundary F.1.1 ∨
      (¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedLeft F.1.1) ∨
      (¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedRight F.1.1) ∨
      Bornology.IsBounded F.1.1) ∧
    ¬ (HasNoUpperBoundary F.1.1 ∧ HasNoLowerBoundary F.1.1) ∧
    ¬ (HasNoUpperBoundary F.1.1 ∧
      (¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedLeft F.1.1)) ∧
    ¬ (HasNoUpperBoundary F.1.1 ∧
      (¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedRight F.1.1)) ∧
    ¬ (HasNoUpperBoundary F.1.1 ∧ Bornology.IsBounded F.1.1) ∧
    ¬ (HasNoLowerBoundary F.1.1 ∧
      (¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedLeft F.1.1)) ∧
    ¬ (HasNoLowerBoundary F.1.1 ∧
      (¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedRight F.1.1)) ∧
    ¬ (HasNoLowerBoundary F.1.1 ∧ Bornology.IsBounded F.1.1) ∧
    ¬ ((¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedLeft F.1.1) ∧
      (¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedRight F.1.1)) ∧
    ¬ ((¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedLeft F.1.1) ∧
      Bornology.IsBounded F.1.1) ∧
    ¬ ((¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedRight F.1.1) ∧
      Bornology.IsBounded F.1.1) := by
  let σ := signOfFace (dualKochArrangement ε s) F.1
  have hF_eq : F.1.1 = faceOfSign (dualKochArrangement ε s) σ :=
    (faceOfSign_signOfFace (dualKochArrangement ε s) F.1).symm
  have hσ : IsStrictSignVector σ := (faceDim_eq_two_iff_isStrictSignVector F.1).mp F.2
  have hne : (faceOfSign (dualKochArrangement ε s) σ).Nonempty := hF_eq ▸ F.1.2.1
  have h1 : HasNoUpperBoundary F.1.1 ↔ σ = topSign s := by
    rw [hF_eq]; exact hasNoUpperBoundary_faceOfSign_iff hσ hne
  have h2 : HasNoLowerBoundary F.1.1 ↔ σ = botSign s := by
    rw [hF_eq]; exact hasNoLowerBoundary_faceOfSign_iff hσ hne
  have h3 : (¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedLeft F.1.1) ↔
      ∃ k : KochCut s, σ = leftUnboundedSign s k := by
    rw [hF_eq]; exact unboundedLeft_faceOfSign_iff hs hflat hσ hne
  have h4 : (¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedRight F.1.1) ↔
      ∃ k : KochCut s, σ = rightUnboundedSign s k := by
    rw [hF_eq]; exact unboundedRight_faceOfSign_iff hs hflat hσ hne
  have h5 : Bornology.IsBounded F.1.1 ↔
      σ ≠ topSign s ∧ σ ≠ botSign s ∧
        (∀ k : KochCut s, σ ≠ leftUnboundedSign s k) ∧
        (∀ k : KochCut s, σ ≠ rightUnboundedSign s k) := by
    rw [hF_eq]; exact isBounded_faceOfSign_iff hs hflat hσ hne
  have h12 : ¬ (HasNoUpperBoundary F.1.1 ∧ HasNoLowerBoundary F.1.1) := by
    rw [h1, h2]
    rintro ⟨htop, hbot⟩
    exact topSign_ne_botSign s (htop.symm.trans hbot)
  have h34 : ¬ ((¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedLeft F.1.1) ∧
      (¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedRight F.1.1)) := by
    rw [h3, h4]
    rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
    exact leftUnboundedSign_ne_rightUnboundedSign s k₁ k₂ (hk₁.symm.trans hk₂)
  have h5_iff : Bornology.IsBounded F.1.1 ↔
      ¬ HasNoUpperBoundary F.1.1 ∧
      ¬ HasNoLowerBoundary F.1.1 ∧
      ¬ (¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedLeft F.1.1) ∧
      ¬ (¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedRight F.1.1) := by
    rw [h5, h3, h4, h1, h2]
    simp only [not_exists, ne_eq]
  exact five_way_partition_of h12 h34 h5_iff

/-! ### 4. Geometric categorization and edge counts of all 2D faces of $K^*_s$ -/

/-- Complete geometric categorization and 1D-face incidence counts of all 2-dimensional faces of
the dual Koch arrangement $K^*_s$ ($s \ge 1$) under any sufficiently flat schedule $\varepsilon$:
- The unique infinite face without upper boundary has $3$ edges.
- The unique infinite face without lower boundary has $2$ edges.
- Among the remaining infinite faces unbounded towards the left, $s - 1$ have $4$ edges and all
  others have $2$ or $3$ edges.
- Among the remaining infinite faces unbounded towards the right, $s - 1$ have $4$ edges and all
  others have $2$ or $3$ edges.
- Among the bounded faces, $3 \cdot 2^{s-1} - 2s - 1$ have $5$ edges and all others have $3$ or $4$
  edges. -/
theorem lemma_1_faces {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s) (hflat : IsSufficientlyFlat ε s) :
    (∃! F : FaceOfDim (dualKochArrangement ε s) 2, HasNoUpperBoundary F.1.1) ∧
    (∀ F : FaceOfDim (dualKochArrangement ε s) 2, HasNoUpperBoundary F.1.1 →
      affineFaceEdgeCount (dualKochArrangement ε s) F = 3) ∧
    (∃! F : FaceOfDim (dualKochArrangement ε s) 2, HasNoLowerBoundary F.1.1) ∧
    (∀ F : FaceOfDim (dualKochArrangement ε s) 2, HasNoLowerBoundary F.1.1 →
      affineFaceEdgeCount (dualKochArrangement ε s) F = 2) ∧
    ({F : FaceOfDim (dualKochArrangement ε s) 2 |
      ¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedLeft F.1.1 ∧
      affineFaceEdgeCount (dualKochArrangement ε s) F = 4}.ncard = s - 1) ∧
    (∀ F : FaceOfDim (dualKochArrangement ε s) 2,
      ¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedLeft F.1.1 →
      affineFaceEdgeCount (dualKochArrangement ε s) F = 2 ∨
      affineFaceEdgeCount (dualKochArrangement ε s) F = 3 ∨
      affineFaceEdgeCount (dualKochArrangement ε s) F = 4) ∧
    ({F : FaceOfDim (dualKochArrangement ε s) 2 |
      ¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedRight F.1.1 ∧
      affineFaceEdgeCount (dualKochArrangement ε s) F = 4}.ncard = s - 1) ∧
    (∀ F : FaceOfDim (dualKochArrangement ε s) 2,
      ¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedRight F.1.1 →
      affineFaceEdgeCount (dualKochArrangement ε s) F = 2 ∨
      affineFaceEdgeCount (dualKochArrangement ε s) F = 3 ∨
      affineFaceEdgeCount (dualKochArrangement ε s) F = 4) ∧
    ({F : FaceOfDim (dualKochArrangement ε s) 2 |
      Bornology.IsBounded F.1.1 ∧
      affineFaceEdgeCount (dualKochArrangement ε s) F = 5}.ncard =
      3 * 2 ^ (s - 1) - 2 * s - 1) ∧
    (∀ F : FaceOfDim (dualKochArrangement ε s) 2, Bornology.IsBounded F.1.1 →
      affineFaceEdgeCount (dualKochArrangement ε s) F = 3 ∨
      affineFaceEdgeCount (dualKochArrangement ε s) F = 4 ∨
      affineFaceEdgeCount (dualKochArrangement ε s) F = 5) := by
  simp only [affineFaceEdgeCount_dualKochArrangement_eq_edgeCount hs hflat]
  exact lemma_1_faces_sign hs hflat

/-- Parameter-free geometric categorization and 1D-face incidence counts of all 2-dimensional faces
of the canonical dual Koch arrangement `canonicalDualKochArrangement s` for all $s \ge 1$. -/
theorem lemma_1_canonical_faces {s : ℕ} (hs : 1 ≤ s) :
    (∃! F : FaceOfDim (canonicalDualKochArrangement s) 2, HasNoUpperBoundary F.1.1) ∧
    (∀ F : FaceOfDim (canonicalDualKochArrangement s) 2, HasNoUpperBoundary F.1.1 →
      affineFaceEdgeCount (canonicalDualKochArrangement s) F = 3) ∧
    (∃! F : FaceOfDim (canonicalDualKochArrangement s) 2, HasNoLowerBoundary F.1.1) ∧
    (∀ F : FaceOfDim (canonicalDualKochArrangement s) 2, HasNoLowerBoundary F.1.1 →
      affineFaceEdgeCount (canonicalDualKochArrangement s) F = 2) ∧
    ({F : FaceOfDim (canonicalDualKochArrangement s) 2 |
      ¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedLeft F.1.1 ∧
      affineFaceEdgeCount (canonicalDualKochArrangement s) F = 4}.ncard = s - 1) ∧
    (∀ F : FaceOfDim (canonicalDualKochArrangement s) 2,
      ¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedLeft F.1.1 →
      affineFaceEdgeCount (canonicalDualKochArrangement s) F = 2 ∨
      affineFaceEdgeCount (canonicalDualKochArrangement s) F = 3 ∨
      affineFaceEdgeCount (canonicalDualKochArrangement s) F = 4) ∧
    ({F : FaceOfDim (canonicalDualKochArrangement s) 2 |
      ¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedRight F.1.1 ∧
      affineFaceEdgeCount (canonicalDualKochArrangement s) F = 4}.ncard = s - 1) ∧
    (∀ F : FaceOfDim (canonicalDualKochArrangement s) 2,
      ¬ HasNoUpperBoundary F.1.1 ∧ ¬ HasNoLowerBoundary F.1.1 ∧ UnboundedRight F.1.1 →
      affineFaceEdgeCount (canonicalDualKochArrangement s) F = 2 ∨
      affineFaceEdgeCount (canonicalDualKochArrangement s) F = 3 ∨
      affineFaceEdgeCount (canonicalDualKochArrangement s) F = 4) ∧
    ({F : FaceOfDim (canonicalDualKochArrangement s) 2 |
      Bornology.IsBounded F.1.1 ∧
      affineFaceEdgeCount (canonicalDualKochArrangement s) F = 5}.ncard =
      3 * 2 ^ (s - 1) - 2 * s - 1) ∧
    (∀ F : FaceOfDim (canonicalDualKochArrangement s) 2, Bornology.IsBounded F.1.1 →
      affineFaceEdgeCount (canonicalDualKochArrangement s) F = 3 ∨
      affineFaceEdgeCount (canonicalDualKochArrangement s) F = 4 ∨
      affineFaceEdgeCount (canonicalDualKochArrangement s) F = 5) :=
  lemma_1_faces hs (isSufficientlyFlat_defaultKochSchedule s)

end Papers.arxiv_2302_14125

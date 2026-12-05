module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshito Ishiki, "Uniqueness and homogeneity
   of non-separable Urysohn universal ultrametric spaces", arXiv:2302.00306,
   https://arxiv.org/abs/2302.00306. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00306.BackAndForth

/-!
# Uniqueness and homogeneity of petaloid ultrametric spaces (Section 3)

This module formalizes Section 3 of Yoshito Ishiki, *Uniqueness and homogeneity of non-separable
Urysohn universal ultrametric spaces* (`arXiv:2302.00306`), establishing the isometric extension
theorem for $R$-petaloid ultrametric spaces and deducing both uniqueness up to isometry and
compact ultrahomogeneity.

## Main declarations

* `exists_point_extension_union_petal` (`lem:extpt`): single-point isometric extension in an
  $S$-piece over a finite union of smaller pieces together with a finite subset of the $S$-piece.
* `exists_isometryEquiv_piece_of_compatible` (`lem:isopetapeta`): gluing and extension of a
  compatible finite family of isometric bijections on smaller pieces to an isometric bijection on
  an enclosing $S$-piece.
* `exists_isometryEquiv_extension` (`thm:petoidext`): global isometric extension `X ≃ᵢ Y` of any
  isometric bijection `Π(X, S) ≃ᵢ Π(Y, S)` between $R$-petaloid spaces.
* `exists_isometryEquiv_of_isPetaloid` (`thm:main1`): any two $R$-petaloid spaces for an
  uncountable range set `R` are isometric.
* `isCompactlyUltrahomogeneous_of_isPetaloid`, `isUltrahomogeneous_of_isPetaloid` (`thm:222`):
  every $R$-petaloid space for an uncountable range set `R` is compactly ultrahomogeneous (and
  in particular ultrahomogeneous).

## Source correspondence

* Lemma `lem:extpt` (`Unique.tex`, lines 1146–1252): `exists_point_extension_union_petal`.
* Lemma `lem:isopetapeta` (`Unique.tex`, lines 1255–1404):
  `exists_isometryEquiv_piece_of_compatible`.
* Theorem `thm:petoidext` (`Unique.tex`, lines 1410–1524): `exists_isometryEquiv_extension`.
* Theorem `thm:main1` (`Unique.tex`, lines 371–377, 1532–1549):
  `exists_isometryEquiv_of_isPetaloid`.
* Theorem `thm:222` (`Unique.tex`, lines 488–496, 1555–1580):
  `isCompactlyUltrahomogeneous_of_isPetaloid`, `isUltrahomogeneous_of_isPetaloid`.

## Formalization Notes

See `README.md#formalization-notes` for a note on the transfinite induction step in
`thm:petoidext` (`Unique.tex`, lines 1481–1496), repaired here by strong induction on
`|(T \ S)| ∈ ℕ`.
-/

public section

namespace Papers.arxiv_2302_00306

open Filter Metric Set Topology

private lemma ten_mem_R' {R : Set ℝ} (S : tenuousRangeSubsets R) : S.1 ⊆ R :=
  (mem_tenuousRangeSubsets_iff.mp S.2).1

private lemma ten_isRange' {R : Set ℝ} (S : tenuousRangeSubsets R) : IsRangeSet S.1 :=
  (mem_tenuousRangeSubsets_iff.mp S.2).2.1

private lemma ten_isTenuous' {R : Set ℝ} (S : tenuousRangeSubsets R) : IsTenuous S.1 :=
  (mem_tenuousRangeSubsets_iff.mp S.2).2.2

/-- **Lemma `lem:extpt` (`Unique.tex`, lines 1146–1252)**:
Let `PX` and `PY` be $R$-petals on `X` and `Y`, `F` a finite family of tenuous range subsets of `R`
contained in `S ∈ TEN(R)`, and `A ⊆ Π(X, S)`, `B ⊆ Π(Y, S)` finite sets. Put
`G = ⋃ T ∈ F, Π(X, T)` and `H = ⋃ T ∈ F, Π(Y, T)`. Given an isometric bijection
`f : G ∪ A ≃ᵢ H ∪ B` mapping `G` onto `H` and any `ω ∈ Π(X, S)` with `ω ∉ A`, there exists
`θ ∈ Π(Y, S)` such that `dist (f x) θ = dist x ω` for all `x ∈ G ∪ A`. -/
theorem exists_point_extension_union_petal
    {R : Set ℝ} {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [IsUltrametricDist X] [IsUltrametricDist Y]
    (PX : Petal R X) (PY : Petal R Y)
    (F : Finset (tenuousRangeSubsets R)) (S : tenuousRangeSubsets R)
    (hFS : ∀ T ∈ F, T.1 ⊆ S.1)
    {A : Set X} {B : Set Y} (hA : A.Finite) (hAS : A ⊆ PX.piece S) (hBS : B ⊆ PY.piece S)
    (f : ↑((⋃ T ∈ F, PX.piece T) ∪ A) ≃ᵢ ↑((⋃ T ∈ F, PY.piece T) ∪ B))
    (hfGH : ∀ x : ↑((⋃ T ∈ F, PX.piece T) ∪ A),
      x.1 ∈ (⋃ T ∈ F, PX.piece T) ↔ (f x : Y) ∈ (⋃ T ∈ F, PY.piece T))
    {ω : X} (hωS : ω ∈ PX.piece S) (hωA : ω ∉ A) :
    ∃ θ ∈ PY.piece S, ∀ x : ↑((⋃ T ∈ F, PX.piece T) ∪ A), dist (f x : Y) θ = dist x.1 ω := by
  classical
  let G : Set X := ⋃ T ∈ F, PX.piece T
  let H : Set Y := ⋃ T ∈ F, PY.piece T
  have hHS : H ⊆ PY.piece S := by
    rintro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨T, hTF, hyT⟩
    exact PY.mono (hFS T hTF) hyT
  by_cases hωG : ω ∈ G
  · let yω : ↑(H ∪ B) := f ⟨ω, Or.inl hωG⟩
    have hyωH : yω.1 ∈ H := (hfGH ⟨ω, Or.inl hωG⟩).mp hωG
    refine ⟨yω.1, hHS hyωH, fun x ↦ ?_⟩
    exact f.dist_eq x ⟨ω, Or.inl hωG⟩
  · have hp_ex : ∀ T ∈ F, ∃ p ∈ PX.piece T, Metric.infDist ω (PX.piece T) = dist ω p :=
      fun T _ ↦ PX.exists_dist_eq_infDist T ω
    let p : tenuousRangeSubsets R → X := fun T ↦
      if h : T ∈ F then (hp_ex T h).choose else (PX.piece_nonempty T).some
    have hp_mem : ∀ T (hT : T ∈ F), p T ∈ PX.piece T := by
      intro T hT
      dsimp [p]
      rw [dite_eq_left hT]
      exact (hp_ex T hT).choose_spec.1
    have hp_dist : ∀ T (hT : T ∈ F), dist ω (p T) = Metric.infDist ω (PX.piece T) := by
      intro T hT
      dsimp [p]
      rw [dite_eq_left hT]
      exact (hp_ex T hT).choose_spec.2.symm
    let P : Set X := A ∪ (F.image p : Set X)
    have hP_fin : P.Finite := hA.union (F.image p).finite_toSet
    have hP_sub_GA : P ⊆ G ∪ A := by
      rintro x (hxA | hxF)
      · exact Or.inr hxA
      · rcases Finset.mem_image.mp (Finset.mem_coe.mp hxF) with ⟨T, hTF, rfl⟩
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨T, hTF, hp_mem T hTF⟩)
    have hP_sub_S : P ⊆ PX.piece S := by
      rintro x (hxA | hxF)
      · exact hAS hxA
      · rcases Finset.mem_image.mp (Finset.mem_coe.mp hxF) with ⟨T, hTF, rfl⟩
        exact PX.mono (hFS T hTF) (hp_mem T hTF)
    have hωP : ω ∉ P := fun h ↦ (hP_sub_GA h).elim hωG hωA
    let P' : Set X := insert ω P
    have hP'_fin : P'.Finite := hP_fin.insert ω
    have hP'_sub_S : P' ⊆ PX.piece S := Set.insert_subset hωS hP_sub_S
    let φ : ↑P → ↑(PY.piece S) := fun x ↦
      ⟨(f ⟨x.1, hP_sub_GA x.2⟩ : Y),
        (f ⟨x.1, hP_sub_GA x.2⟩).2.elim (fun hyH ↦ hHS hyH) (fun hyB ↦ hBS hyB)⟩
    have hφ_iso : Isometry φ :=
      Isometry.of_dist_eq fun x y ↦ f.dist_eq ⟨x.1, hP_sub_GA x.2⟩ ⟨y.1, hP_sub_GA y.2⟩
    let ι : ↑P → ↑P' := fun x ↦ ⟨x.1, Or.inr x.2⟩
    have hι_iso : Isometry ι := Isometry.of_dist_eq fun _ _ ↦ rfl
    have : Finite ↑P := hP_fin.to_subtype
    have : Finite ↑P' := hP'_fin.to_subtype
    obtain ⟨_, hS_rvalX, _, _, _⟩ := isUrysohnUniversalUltrametric_iff.mp (PX.urysohn S)
    obtain ⟨_, _, _, _, hS_injY⟩ := isUrysohnUniversalUltrametric_iff.mp (PY.urysohn S)
    have hrP : IsRValuedDist S.1 ↑P :=
      isRValuedDist_iff.mpr fun x y ↦
        isRValuedDist_iff.mp hS_rvalX ⟨x.1, hP_sub_S x.2⟩ ⟨y.1, hP_sub_S y.2⟩
    have hrP' : IsRValuedDist S.1 ↑P' :=
      isRValuedDist_iff.mpr fun x y ↦
        isRValuedDist_iff.mp hS_rvalX ⟨x.1, hP'_sub_S x.2⟩ ⟨y.1, hP'_sub_S y.2⟩
    obtain ⟨ψ, hψ_iso, hψ_ext⟩ :=
      hS_injY.extend hrP hrP' hι_iso hφ_iso
    let θ : Y := (ψ ⟨ω, Or.inl rfl⟩ : Y)
    refine ⟨θ, (ψ ⟨ω, Or.inl rfl⟩).2, fun x ↦ ?_⟩
    have hP_eval : ∀ (z : X) (hzP : z ∈ P), dist (f ⟨z, hP_sub_GA hzP⟩ : Y) θ = dist z ω := by
      intro z hzP
      have h1 : ψ (ι ⟨z, hzP⟩) = φ ⟨z, hzP⟩ := hψ_ext ⟨z, hzP⟩
      have h2 := hψ_iso.dist_eq (ι ⟨z, hzP⟩) ⟨ω, Or.inl rfl⟩
      rw [h1] at h2
      exact h2
    by_cases hxP : x.1 ∈ P
    · have hx_sub : (⟨x.1, hP_sub_GA hxP⟩ : ↑(G ∪ A)) = x := Subtype.ext rfl
      simpa [hx_sub] using hP_eval x.1 hxP
    · have hxA : x.1 ∉ A := fun h ↦ hxP (Or.inl h)
      have hxG : x.1 ∈ G := x.2.elim id (fun h ↦ (hxA h).elim)
      rcases Set.mem_iUnion₂.mp hxG with ⟨T, hTF, hxT⟩
      let c : ℝ := Metric.infDist ω (PX.piece T)
      have hpT_mem_P : p T ∈ P := Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem p hTF))
      have hpT_dist : dist ω (p T) = c := hp_dist T hTF
      have hfp_θ : dist (f ⟨p T, hP_sub_GA hpT_mem_P⟩ : Y) θ = c := by
        rw [hP_eval (p T) hpT_mem_P, dist_comm, hpT_dist]
      have hω_not_T : ω ∉ PX.piece T := fun h ↦ hωG (Set.mem_iUnion₂.mpr ⟨T, hTF, h⟩)
      have hc_pos : 0 < c :=
        ((PX.piece_isClosed T).notMem_iff_infDist_pos (PX.piece_nonempty T)).mp hω_not_T
      have hc_mem := PX.infDist_mem T S ω hωS
      have hc_not_T : c ∉ T.1 := by
        rcases hc_mem with hc0 | hcTS
        · linarith [show c = 0 from hc0]
        · exact hcTS.2
      have hf_xp : dist (f x : Y) (f ⟨p T, hP_sub_GA hpT_mem_P⟩ : Y) = dist x.1 (p T) :=
        f.dist_eq x ⟨p T, hP_sub_GA hpT_mem_P⟩
      have hxp_mem_T : dist x.1 (p T) ∈ T.1 := by
        obtain ⟨_, hT_rval, _, _, _⟩ := isUrysohnUniversalUltrametric_iff.mp (PX.urysohn T)
        exact isRValuedDist_iff.mp hT_rval ⟨x.1, hxT⟩ ⟨p T, hp_mem T hTF⟩
      have hne_c : dist (f x : Y) (f ⟨p T, hP_sub_GA hpT_mem_P⟩ : Y) ≠ c := by
        rw [hf_xp]
        intro heq
        exact hc_not_T (heq ▸ hxp_mem_T)
      rcases lt_or_gt_of_ne hne_c with hlt | hgt
      · have h1 : dist (f x : Y) θ = c := by
          have hlt' : dist (f x : Y) (f ⟨p T, hP_sub_GA hpT_mem_P⟩ : Y) <
              dist (f ⟨p T, hP_sub_GA hpT_mem_P⟩ : Y) θ := hfp_θ.symm ▸ hlt
          have := IsUltrametricDist.dist_eq_max_of_dist_ne_dist
            (f x : Y) (f ⟨p T, hP_sub_GA hpT_mem_P⟩ : Y) θ hlt'.ne
          rwa [max_eq_right hlt'.le, hfp_θ] at this
        have h2 : dist x.1 ω = c := by
          have hlt' : dist x.1 (p T) < dist (p T) ω := by
            rw [dist_comm (p T) ω, hpT_dist, ← hf_xp]
            exact hlt
          have := IsUltrametricDist.dist_eq_max_of_dist_ne_dist x.1 (p T) ω hlt'.ne
          rwa [max_eq_right hlt'.le, dist_comm (p T) ω, hpT_dist] at this
        exact h1.trans h2.symm
      · have h1 : dist (f x : Y) θ = dist (f x : Y) (f ⟨p T, hP_sub_GA hpT_mem_P⟩ : Y) := by
          have hgt' : dist (f ⟨p T, hP_sub_GA hpT_mem_P⟩ : Y) θ <
              dist (f x : Y) (f ⟨p T, hP_sub_GA hpT_mem_P⟩ : Y) := hfp_θ.symm ▸ hgt
          have := IsUltrametricDist.dist_eq_max_of_dist_ne_dist
            (f x : Y) (f ⟨p T, hP_sub_GA hpT_mem_P⟩ : Y) θ hgt'.ne'
          rwa [max_eq_left hgt'.le] at this
        have h2 : dist x.1 ω = dist x.1 (p T) := by
          have hgt' : dist (p T) ω < dist x.1 (p T) := by
            rw [dist_comm (p T) ω, hpT_dist, ← hf_xp]
            exact hgt
          have := IsUltrametricDist.dist_eq_max_of_dist_ne_dist x.1 (p T) ω hgt'.ne'
          rwa [max_eq_left hgt'.le] at this
        rw [h1, hf_xp, h2]

/-- **Lemma `lem:isopetapeta` (`Unique.tex`, lines 1255–1404)**:
Given a finite family `F` of tenuous range subsets of `R` contained in `S ∈ TEN(R)` and
isometric bijections `g T : Π(X, T) ≃ᵢ Π(Y, T)` (`T ∈ F`) that agree on intersections
`Π(X, T₁) ∩ Π(X, T₂)`, there exists an isometric bijection `f : Π(X, S) ≃ᵢ Π(Y, S)` extending
every `g T`. -/
theorem exists_isometryEquiv_piece_of_compatible
    {R : Set ℝ} {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [IsUltrametricDist X] [IsUltrametricDist Y]
    (PX : Petal R X) (PY : Petal R Y)
    (F : Finset (tenuousRangeSubsets R)) (S : tenuousRangeSubsets R)
    (hFS : ∀ T ∈ F, T.1 ⊆ S.1)
    (g : ∀ T ∈ F, ↑(PX.piece T) ≃ᵢ ↑(PY.piece T))
    (hg_compat : ∀ (T₁ : tenuousRangeSubsets R) (h₁ : T₁ ∈ F)
      (T₂ : tenuousRangeSubsets R) (h₂ : T₂ ∈ F)
      (x : X) (hx₁ : x ∈ PX.piece T₁) (hx₂ : x ∈ PX.piece T₂),
      (g T₁ h₁ ⟨x, hx₁⟩ : Y) = (g T₂ h₂ ⟨x, hx₂⟩ : Y)) :
    ∃ f : ↑(PX.piece S) ≃ᵢ ↑(PY.piece S),
      ∀ (T : tenuousRangeSubsets R) (hT : T ∈ F) (x : ↑(PX.piece T)),
        (f ⟨x.1, PX.mono (hFS T hT) x.2⟩ : Y) = g T hT x := by
  classical
  let G : Set X := ⋃ T ∈ F, PX.piece T
  let H : Set Y := ⋃ T ∈ F, PY.piece T
  have hGS : G ⊆ PX.piece S := by
    rintro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨T, hTF, hxT⟩
    exact PX.mono (hFS T hTF) hxT
  have hHS : H ⊆ PY.piece S := by
    rintro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨T, hTF, hyT⟩
    exact PY.mono (hFS T hTF) hyT
  let idxG : ↑G → tenuousRangeSubsets R := fun x ↦ (Set.mem_iUnion₂.mp x.2).choose
  have hidxG_F : ∀ x : ↑G, idxG x ∈ F := fun x ↦ (Set.mem_iUnion₂.mp x.2).choose_spec.1
  have hidxG_mem : ∀ x : ↑G, x.1 ∈ PX.piece (idxG x) :=
    fun x ↦ (Set.mem_iUnion₂.mp x.2).choose_spec.2
  let toH : ↑G → ↑H := fun x ↦
    ⟨(g (idxG x) (hidxG_F x) ⟨x.1, hidxG_mem x⟩ : Y),
      Set.mem_iUnion₂.mpr ⟨idxG x, hidxG_F x, (g (idxG x) (hidxG_F x) ⟨x.1, hidxG_mem x⟩).2⟩⟩
  have htoH_eq : ∀ (T : tenuousRangeSubsets R) (hT : T ∈ F) (x : X) (hxT : x ∈ PX.piece T),
      (toH ⟨x, Set.mem_iUnion₂.mpr ⟨T, hT, hxT⟩⟩ : Y) = g T hT ⟨x, hxT⟩ := by
    intro T hT x hxT
    let gx : ↑G := ⟨x, Set.mem_iUnion₂.mpr ⟨T, hT, hxT⟩⟩
    exact hg_compat (idxG gx) (hidxG_F gx) T hT x (hidxG_mem gx) hxT
  have htoH_iso : Isometry toH := by
    refine Isometry.of_dist_eq fun x₁ x₂ ↦ ?_
    change dist (toH x₁ : Y) (toH x₂ : Y) = dist x₁.1 x₂.1
    let T₁ := idxG x₁
    let h₁ := hidxG_F x₁
    let hx₁ := hidxG_mem x₁
    let T₂ := idxG x₂
    let h₂ := hidxG_F x₂
    let hx₂ := hidxG_mem x₂
    let T₁₂ : tenuousRangeSubsets R :=
      ⟨T₁.1 ∩ T₂.1, tenuousRangeSubsets.inter T₁.2 T₂.2⟩
    obtain ⟨p, hp₁₂, hp_dist⟩ := PX.exists_dist_eq_infDist T₁₂ x₁.1
    have hp_inter : p ∈ PX.piece T₁ ∩ PX.piece T₂ := by
      rwa [PX.inter_eq T₁ T₂]
    rcases hp_inter with ⟨hp₁, hp₂⟩
    have hq_eq : (g T₁ h₁ ⟨p, hp₁⟩ : Y) = (g T₂ h₂ ⟨p, hp₂⟩ : Y) :=
      hg_compat T₁ h₁ T₂ h₂ p hp₁ hp₂
    by_cases h0 : dist x₁.1 p = 0
    · rw [dist_eq_zero] at h0
      have hx₁_T₂ : x₁.1 ∈ PX.piece T₂ := h0 ▸ hp₂
      have h_g12 : (toH x₁ : Y) = g T₂ h₂ ⟨x₁.1, hx₁_T₂⟩ :=
        hg_compat T₁ h₁ T₂ h₂ x₁.1 hx₁ hx₁_T₂
      rw [h_g12]
      exact (g T₂ h₂).dist_eq ⟨x₁.1, hx₁_T₂⟩ ⟨x₂.1, hx₂⟩
    · have hinf_mem := PX.infDist_mem T₁₂ T₁ x₁.1 hx₁
      have hnot_T₂ : dist x₁.1 p ∉ T₂.1 := by
        rcases hinf_mem with hinf0 | hinf_diff
        · exact (h0 (hp_dist.symm.trans hinf0)).elim
        · intro hmem2
          rw [← hp_dist] at hmem2
          exact hinf_diff.2 ⟨hinf_diff.1, hmem2⟩
      have hx₂p_T₂ : dist x₂.1 p ∈ T₂.1 := by
        obtain ⟨_, hT₂_rval, _, _, _⟩ := isUrysohnUniversalUltrametric_iff.mp (PX.urysohn T₂)
        exact isRValuedDist_iff.mp hT₂_rval ⟨x₂.1, hx₂⟩ ⟨p, hp₂⟩
      have hne_x : dist x₁.1 p ≠ dist x₂.1 p := fun heq ↦ hnot_T₂ (heq ▸ hx₂p_T₂)
      have hd1 : dist (toH x₁ : Y) (g T₁ h₁ ⟨p, hp₁⟩ : Y) = dist x₁.1 p :=
        (g T₁ h₁).dist_eq ⟨x₁.1, hx₁⟩ ⟨p, hp₁⟩
      have hd2 : dist (toH x₂ : Y) (g T₁ h₁ ⟨p, hp₁⟩ : Y) = dist x₂.1 p := by
        rw [hq_eq]
        exact (g T₂ h₂).dist_eq ⟨x₂.1, hx₂⟩ ⟨p, hp₂⟩
      have hne_y : dist (toH x₁ : Y) (g T₁ h₁ ⟨p, hp₁⟩ : Y) ≠
          dist (toH x₂ : Y) (g T₁ h₁ ⟨p, hp₁⟩ : Y) := by
        rw [hd1, hd2]
        exact hne_x
      have hne_y' : dist (toH x₁ : Y) (g T₁ h₁ ⟨p, hp₁⟩ : Y) ≠
          dist (g T₁ h₁ ⟨p, hp₁⟩ : Y) (toH x₂ : Y) := by
        rwa [dist_comm (g T₁ h₁ ⟨p, hp₁⟩ : Y) (toH x₂ : Y)]
      have hne_x' : dist x₁.1 p ≠ dist p x₂.1 := by
        rwa [dist_comm p x₂.1]
      have hy_ultra := IsUltrametricDist.dist_eq_max_of_dist_ne_dist
        (toH x₁ : Y) (g T₁ h₁ ⟨p, hp₁⟩ : Y) (toH x₂ : Y) hne_y'
      have hx_ultra := IsUltrametricDist.dist_eq_max_of_dist_ne_dist x₁.1 p x₂.1 hne_x'
      rw [dist_comm (g T₁ h₁ ⟨p, hp₁⟩ : Y) (toH x₂ : Y)] at hy_ultra
      rw [dist_comm p x₂.1] at hx_ultra
      rw [hy_ultra, hd1, hd2, ← hx_ultra]
  have htoH_surj : Function.Surjective toH := by
    intro y
    rcases Set.mem_iUnion₂.mp y.2 with ⟨T, hTF, hyT⟩
    let xT : ↑(PX.piece T) := (g T hTF).symm ⟨y.1, hyT⟩
    refine ⟨⟨xT.1, Set.mem_iUnion₂.mpr ⟨T, hTF, xT.2⟩⟩, ?_⟩
    ext
    rw [htoH_eq T hTF xT.1 xT.2]
    change ((g T hTF) xT : Y) = y.1
    simp [xT]
  let u : ↑G ≃ᵢ ↑H :=
    { toEquiv := Equiv.ofBijective toH ⟨htoH_iso.injective, htoH_surj⟩
      isometry_toFun := htoH_iso }
  obtain ⟨_, _, hS_sepX, hS_compX, _⟩ := isUrysohnUniversalUltrametric_iff.mp (PX.urysohn S)
  obtain ⟨_, _, hS_sepY, hS_compY, _⟩ := isUrysohnUniversalUltrametric_iff.mp (PY.urysohn S)
  have : TopologicalSpace.SeparableSpace ↑(PX.piece S) := hS_sepX
  have : TopologicalSpace.SeparableSpace ↑(PY.piece S) := hS_sepY
  have : CompleteSpace ↑(PX.piece S) := hS_compX
  have : CompleteSpace ↑(PY.piece S) := hS_compY
  have : Nonempty ↑(PX.piece S) := (PX.urysohn S).nonempty (ten_isRange' S)
  have : Nonempty ↑(PY.piece S) := (PY.urysohn S).nonempty (ten_isRange' S)
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq ↑(PX.piece S)
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_dense_seq ↑(PY.piece S)
  let castSetIso : ∀ {A₁ A₂ : Set X} {B₁ B₂ : Set Y}, A₁ = A₂ → B₁ = B₂ →
      (↑A₁ ≃ᵢ ↑B₁) → (↑A₂ ≃ᵢ ↑B₂) := fun hA hB e ↦
    { toFun := fun x ↦ ⟨(e ⟨x.1, hA.symm ▸ x.2⟩ : Y), hB ▸ (e ⟨x.1, hA.symm ▸ x.2⟩).2⟩
      invFun := fun y ↦ ⟨(e.symm ⟨y.1, hB.symm ▸ y.2⟩ : X), hA ▸ (e.symm ⟨y.1, hB.symm ▸ y.2⟩).2⟩
      left_inv := fun x ↦ by
        ext
        exact (congrArg (fun z ↦ (e.symm z : X)) (Subtype.ext rfl)).trans
          (congrArg Subtype.val (e.symm_apply_apply ⟨x.1, hA.symm ▸ x.2⟩))
      right_inv := fun y ↦ by
        ext
        exact (congrArg (fun z ↦ (e z : Y)) (Subtype.ext rfl)).trans
          (congrArg Subtype.val (e.apply_symm_apply ⟨y.1, hB.symm ▸ y.2⟩))
      isometry_toFun := Isometry.of_dist_eq fun x₁ x₂ ↦
        e.dist_eq ⟨x₁.1, hA.symm ▸ x₁.2⟩ ⟨x₂.1, hA.symm ▸ x₂.2⟩ }
  let State := Σ (A : Set X) (B : Set Y),
    { e : ↑(G ∪ A) ≃ᵢ ↑(H ∪ B) //
      A.Finite ∧ B.Finite ∧ A ⊆ PX.piece S ∧ B ⊆ PY.piece S ∧
      ∀ x : ↑(G ∪ A), x.1 ∈ G ↔ (e x : Y) ∈ H }
  let step : ∀ (k : ℕ) (st : State),
      { st' : State // st.1 ⊆ st'.1 ∧ st.2.1 ⊆ st'.2.1 ∧
        (∃ hsub : G ∪ st.1 ⊆ G ∪ st'.1, ∀ x : ↑(G ∪ st.1), (st'.2.2.1 ⟨x.1, hsub x.2⟩ : Y) =
          st.2.2.1 x) ∧
        (if Even k then (a (k / 2) : X) ∈ st'.1 else (b (k / 2) : Y) ∈ st'.2.1) } := by
    intro k ⟨A, B, ⟨e, hA_fin, hB_fin, hAS, hBS, heGH⟩⟩
    by_cases hk : Even k
    · let ω : X := (a (k / 2) : X)
      have hωS : ω ∈ PX.piece S := (a (k / 2)).2
      by_cases hωA : ω ∈ A
      · refine ⟨⟨A, B, ⟨e, hA_fin, hB_fin, hAS, hBS, heGH⟩⟩,
          Set.Subset.rfl, Set.Subset.rfl, ⟨Set.Subset.rfl, fun _ ↦ rfl⟩, ?_⟩
        simp [hk, ω, hωA]
      · have hex := exists_point_extension_union_petal PX PY F S hFS hA_fin hAS hBS e heGH hωS hωA
        let θ : Y := hex.choose
        have hθS : θ ∈ PY.piece S := hex.choose_spec.1
        have hθ_dist : ∀ x : ↑(G ∪ A), dist (e x : Y) θ = dist x.1 ω := hex.choose_spec.2
        let eIns := IsometryEquiv.insertPoint e ω θ hθ_dist
        have hInsA : insert ω (G ∪ A) = G ∪ insert ω A := Set.union_insert.symm
        have hInsB : insert θ (H ∪ B) = H ∪ insert θ B := Set.union_insert.symm
        let e' : ↑(G ∪ insert ω A) ≃ᵢ ↑(H ∪ insert θ B) := castSetIso hInsA hInsB eIns
        have hωG_iff_θH : ω ∈ G ↔ θ ∈ H := by
          constructor
          · intro hωG
            have hd0 : dist (e ⟨ω, Or.inl hωG⟩ : Y) θ = 0 := by
              rw [hθ_dist ⟨ω, Or.inl hωG⟩, dist_self]
            rw [dist_eq_zero] at hd0
            rw [← hd0]
            exact (heGH ⟨ω, Or.inl hωG⟩).mp hωG
          · intro hθH
            let x₀ : ↑(G ∪ A) := e.symm ⟨θ, Or.inl hθH⟩
            have hd0 : dist x₀.1 ω = 0 := by
              rw [← hθ_dist x₀]
              simp [x₀]
            rw [dist_eq_zero] at hd0
            rw [← hd0]
            exact (heGH x₀).mpr (by simpa [x₀] using hθH)
        have he'GH : ∀ x : ↑(G ∪ insert ω A), x.1 ∈ G ↔ (e' x : Y) ∈ H := by
          intro x
          by_cases hxω : x.1 = ω
          · have he'_val : (e' x : Y) = θ := by
              have harg : (⟨x.1, hInsA.symm ▸ x.2⟩ : ↑(insert ω (G ∪ A))) =
                  ⟨ω, Set.mem_insert ω (G ∪ A)⟩ := Subtype.ext hxω
              change (eIns ⟨x.1, hInsA.symm ▸ x.2⟩ : Y) = θ
              rw [harg]
              exact insertPoint_apply_self e ω θ hθ_dist
            rw [hxω, he'_val]
            exact hωG_iff_θH
          · have hxGA : x.1 ∈ G ∪ A := by
              rcases x.2 with hxG | (hx_eq | hxA)
              · exact Or.inl hxG
              · exact (hxω hx_eq).elim
              · exact Or.inr hxA
            have he'_val : (e' x : Y) = e ⟨x.1, hxGA⟩ := by
              have hmem := insertPoint_apply_mem e ω θ hθ_dist ⟨x.1, hxGA⟩
              have harg : (⟨x.1, hInsA.symm ▸ x.2⟩ : ↑(insert ω (G ∪ A))) =
                  ⟨x.1, Or.inr hxGA⟩ := Subtype.ext rfl
              change (eIns ⟨x.1, hInsA.symm ▸ x.2⟩ : Y) = _
              rw [harg]
              exact hmem
            rw [he'_val]
            exact heGH ⟨x.1, hxGA⟩
        refine ⟨⟨insert ω A, insert θ B,
          ⟨e', hA_fin.insert ω, hB_fin.insert θ, Set.insert_subset hωS hAS,
            Set.insert_subset hθS hBS, he'GH⟩⟩,
          Set.subset_insert _ _, Set.subset_insert _ _,
          ⟨Set.union_subset_union_right G (Set.subset_insert ω A), fun x ↦ ?_⟩, ?_⟩
        · have he'_val : (e' ⟨x.1, Or.imp_right (fun h ↦ Or.inr h) x.2⟩ : Y) = e x := by
            have hmem := insertPoint_apply_mem e ω θ hθ_dist x
            have harg : (⟨x.1, hInsA.symm ▸ (Or.imp_right (fun h ↦ Or.inr h) x.2)⟩ :
                ↑(insert ω (G ∪ A))) = ⟨x.1, Or.inr x.2⟩ := Subtype.ext rfl
            change (eIns ⟨x.1, _⟩ : Y) = _
            rw [harg]
            exact hmem
          exact he'_val
        · simp [hk, ω]
    · let η : Y := (b (k / 2) : Y)
      have hηS : η ∈ PY.piece S := (b (k / 2)).2
      by_cases hηB : η ∈ B
      · refine ⟨⟨A, B, ⟨e, hA_fin, hB_fin, hAS, hBS, heGH⟩⟩,
          Set.Subset.rfl, Set.Subset.rfl, ⟨Set.Subset.rfl, fun _ ↦ rfl⟩, ?_⟩
        simp [hk, η, hηB]
      · have heHG : ∀ y : ↑(H ∪ B), y.1 ∈ H ↔ (e.symm y : X) ∈ G := by
          intro y
          have h := heGH (e.symm y)
          simp only [e.apply_symm_apply] at h
          exact h.symm
        have hex := exists_point_extension_union_petal PY PX F S hFS hB_fin hBS hAS
          e.symm heHG hηS hηB
        let ξ : X := hex.choose
        have hξS : ξ ∈ PX.piece S := hex.choose_spec.1
        have hξ_dist : ∀ y : ↑(H ∪ B), dist (e.symm y : X) ξ = dist y.1 η := hex.choose_spec.2
        let eIns := IsometryEquiv.insertPoint e.symm η ξ hξ_dist
        have hInsB : insert η (H ∪ B) = H ∪ insert η B := Set.union_insert.symm
        have hInsA : insert ξ (G ∪ A) = G ∪ insert ξ A := Set.union_insert.symm
        let e' : ↑(G ∪ insert ξ A) ≃ᵢ ↑(H ∪ insert η B) := castSetIso hInsA hInsB eIns.symm
        have hηH_iff_ξG : η ∈ H ↔ ξ ∈ G := by
          constructor
          · intro hηH
            have hd0 : dist (e.symm ⟨η, Or.inl hηH⟩ : X) ξ = 0 := by
              rw [hξ_dist ⟨η, Or.inl hηH⟩, dist_self]
            rw [dist_eq_zero] at hd0
            rw [← hd0]
            exact (heHG ⟨η, Or.inl hηH⟩).mp hηH
          · intro hξG
            let y₀ : ↑(H ∪ B) := e ⟨ξ, Or.inl hξG⟩
            have hd0 : dist y₀.1 η = 0 := by
              rw [← hξ_dist y₀]
              simp [y₀]
            rw [dist_eq_zero] at hd0
            rw [← hd0]
            exact (heHG y₀).mpr (by simpa [y₀] using hξG)
        have he'GH : ∀ x : ↑(G ∪ insert ξ A), x.1 ∈ G ↔ (e' x : Y) ∈ H := by
          intro x
          by_cases hxξ : x.1 = ξ
          · have he'_val : (e' x : Y) = η := by
              have hinv : eIns ⟨η, Set.mem_insert η (H ∪ B)⟩ = ⟨x.1, hInsA.symm ▸ x.2⟩ := by
                ext
                exact (insertPoint_apply_self e.symm η ξ hξ_dist).trans hxξ.symm
              have happ := congrArg (fun z : ↑(insert η (H ∪ B)) ↦ (z : Y))
                (eIns.symm_apply_apply ⟨η, Set.mem_insert η (H ∪ B)⟩)
              rw [hinv] at happ
              exact happ
            rw [hxξ, he'_val]
            exact hηH_iff_ξG.symm
          · have hxGA : x.1 ∈ G ∪ A := by
              rcases x.2 with hxG | (hx_eq | hxA)
              · exact Or.inl hxG
              · exact (hxξ hx_eq).elim
              · exact Or.inr hxA
            have he'_val : (e' x : Y) = e ⟨x.1, hxGA⟩ := by
              have hmem := insertPoint_apply_mem e.symm η ξ hξ_dist (e ⟨x.1, hxGA⟩)
              have hinv : eIns ⟨(e ⟨x.1, hxGA⟩ : Y), Or.inr (e ⟨x.1, hxGA⟩).2⟩ =
                  ⟨x.1, hInsA.symm ▸ x.2⟩ := by
                ext
                rw [hmem]
                simp
              have happ := congrArg (fun z : ↑(insert η (H ∪ B)) ↦ (z : Y))
                (eIns.symm_apply_apply ⟨(e ⟨x.1, hxGA⟩ : Y), Or.inr (e ⟨x.1, hxGA⟩).2⟩)
              rw [hinv] at happ
              exact happ
            rw [he'_val]
            exact heGH ⟨x.1, hxGA⟩
        refine ⟨⟨insert ξ A, insert η B,
          ⟨e', hA_fin.insert ξ, hB_fin.insert η, Set.insert_subset hξS hAS,
            Set.insert_subset hηS hBS, he'GH⟩⟩,
          Set.subset_insert _ _, Set.subset_insert _ _,
          ⟨Set.union_subset_union_right G (Set.subset_insert ξ A), fun x ↦ ?_⟩, ?_⟩
        · have he'_val : (e' ⟨x.1, Or.imp_right (fun h ↦ Or.inr h) x.2⟩ : Y) = e x := by
            have hmem := insertPoint_apply_mem e.symm η ξ hξ_dist (e x)
            have hinv : eIns ⟨(e x : Y), Or.inr (e x).2⟩ =
                ⟨x.1, hInsA.symm ▸ (Or.imp_right (fun h ↦ Or.inr h) x.2)⟩ := by
              ext
              rw [hmem]
              simp
            have happ := congrArg (fun z : ↑(insert η (H ∪ B)) ↦ (z : Y))
              (eIns.symm_apply_apply ⟨(e x : Y), Or.inr (e x).2⟩)
            rw [hinv] at happ
            exact happ
          exact he'_val
        · simp [hk, η]
  let seq : ℕ → State :=
    Nat.rec ⟨∅, ∅,
      ⟨{ toFun := fun x ↦ ⟨(u ⟨x.1, by simpa [Set.union_empty] using x.2⟩ : Y),
             Or.inl (u ⟨x.1, by simpa [Set.union_empty] using x.2⟩).2⟩
         invFun := fun y ↦ ⟨(u.symm ⟨y.1, by simpa [Set.union_empty] using y.2⟩ : X),
             Or.inl (u.symm ⟨y.1, by simpa [Set.union_empty] using y.2⟩).2⟩
         left_inv := fun x ↦ by
           ext
           exact (congrArg (fun z ↦ (u.symm z : X)) (Subtype.ext rfl)).trans
             (congrArg Subtype.val (u.symm_apply_apply ⟨x.1, by simpa [Set.union_empty] using x.2⟩))
         right_inv := fun y ↦ by
           ext
           exact (congrArg (fun z ↦ (u z : Y)) (Subtype.ext rfl)).trans
             (congrArg Subtype.val (u.apply_symm_apply ⟨y.1, by simpa [Set.union_empty] using y.2⟩))
         isometry_toFun := Isometry.of_dist_eq fun x₁ x₂ ↦
           u.dist_eq ⟨x₁.1, by simpa [Set.union_empty] using x₁.2⟩
             ⟨x₂.1, by simpa [Set.union_empty] using x₂.2⟩ },
       Set.finite_empty, Set.finite_empty, Set.empty_subset _, Set.empty_subset _,
       fun x ↦ ⟨fun _ ↦ (u ⟨x.1, by simpa [Set.union_empty] using x.2⟩).2,
         fun _ ↦ by simpa [Set.union_empty] using x.2⟩⟩⟩
      (fun k prev ↦ (step k prev).1)
  have hA_mono : ∀ m n, m ≤ n → (seq m).1 ⊆ (seq n).1 := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ k _ ih => exact ih.trans (step k (seq k)).2.1
  have hB_mono : ∀ m n, m ≤ n → (seq m).2.1 ⊆ (seq n).2.1 := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ k _ ih => exact ih.trans (step k (seq k)).2.2.1
  have he_compat : ∀ m n (hmn : m ≤ n) (x : ↑(G ∪ (seq m).1)),
      ((seq n).2.2.1 ⟨x.1, Or.imp_right (fun h ↦ hA_mono m n hmn h) x.2⟩ : Y) =
        (seq m).2.2.1 x := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => intro x; rfl
    | succ k hmk ih =>
      intro x
      exact ((step k (seq k)).2.2.2.1.2 ⟨x.1, Or.imp_right (fun h ↦ hA_mono m k hmk h) x.2⟩).trans
        (ih x)
  let D : Set ↑(PX.piece S) := { x | x.1 ∈ G ∪ ⋃ k : ℕ, (seq k).1 }
  let E : Set ↑(PY.piece S) := { y | y.1 ∈ H ∪ ⋃ k : ℕ, (seq k).2.1 }
  have hD_dense : Dense D := by
    refine ha.mono ?_
    rintro _ ⟨n, rfl⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨2 * n + 1, ?_⟩)
    have hsp := (step (2 * n) (seq (2 * n))).2.2.2.2
    have heven : Even (2 * n) := Even.mul_right even_two n
    simp only [heven, ite_true, Nat.mul_div_cancel_left n (by norm_num : 0 < 2)] at hsp
    exact hsp
  have hE_dense : Dense E := by
    refine hb.mono ?_
    rintro _ ⟨n, rfl⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨2 * n + 2, ?_⟩)
    have hsp := (step (2 * n + 1) (seq (2 * n + 1))).2.2.2.2
    have hodd : ¬ Even (2 * n + 1) := by simp
    simp only [hodd, ite_false, show (2 * n + 1) / 2 = n by omega] at hsp
    exact hsp
  have hD_idx : ∀ x : ↑D, ∃ k : ℕ, (x.1 : X) ∈ G ∪ (seq k).1 := by
    rintro ⟨x, hxG | hxU⟩
    · exact ⟨0, Or.inl hxG⟩
    · rcases Set.mem_iUnion.mp hxU with ⟨k, hxk⟩
      exact ⟨k, Or.inr hxk⟩
  have hE_idx : ∀ y : ↑E, ∃ k : ℕ, (y.1 : Y) ∈ H ∪ (seq k).2.1 := by
    rintro ⟨y, hyH | hyU⟩
    · exact ⟨0, Or.inl hyH⟩
    · rcases Set.mem_iUnion.mp hyU with ⟨k, hyk⟩
      exact ⟨k, Or.inr hyk⟩
  have hseq_subY : ∀ (k : ℕ) (z : ↑(H ∪ (seq k).2.1)), z.1 ∈ PY.piece S := by
    intro k z
    rcases z.2 with hzH | hzB
    · exact hHS hzH
    · exact (seq k).2.2.2.2.2.2.1 hzB
  have hseq_subX : ∀ (k : ℕ) (z : ↑(G ∪ (seq k).1)), z.1 ∈ PX.piece S := by
    intro k z
    rcases z.2 with hzG | hzA
    · exact hGS hzG
    · exact (seq k).2.2.2.2.2.1 hzA
  let toE : ↑D → ↑E := fun x ↦
    let k := (hD_idx x).choose
    let hk := (hD_idx x).choose_spec
    let y := (seq k).2.2.1 ⟨(x.1 : X), hk⟩
    ⟨⟨y.1, hseq_subY k y⟩, y.2.elim Or.inl (fun hyB ↦ Or.inr (Set.mem_iUnion.mpr ⟨k, hyB⟩))⟩
  have htoE_val : ∀ (k : ℕ) (x : ↑(G ∪ (seq k).1)),
      (toE ⟨⟨x.1, hseq_subX k x⟩,
        x.2.elim Or.inl (fun hxA ↦ Or.inr (Set.mem_iUnion.mpr ⟨k, hxA⟩))⟩ : Y) =
        (seq k).2.2.1 x := by
    intro k x
    let d : ↑D := ⟨⟨x.1, hseq_subX k x⟩,
      x.2.elim Or.inl (fun hxA ↦ Or.inr (Set.mem_iUnion.mpr ⟨k, hxA⟩))⟩
    let k' := (hD_idx d).choose
    let K := max k k'
    have h1 := he_compat k K (le_max_left _ _) x
    have h2 := he_compat k' K (le_max_right _ _) ⟨(d.1 : X), (hD_idx d).choose_spec⟩
    exact h2.symm.trans h1
  let invE : ↑E → ↑D := fun y ↦
    let k := (hE_idx y).choose
    let hk := (hE_idx y).choose_spec
    let x := (seq k).2.2.1.symm ⟨(y.1 : Y), hk⟩
    ⟨⟨x.1, hseq_subX k x⟩, x.2.elim Or.inl (fun hxA ↦ Or.inr (Set.mem_iUnion.mpr ⟨k, hxA⟩))⟩
  have hleftE : Function.LeftInverse invE toE := by
    intro d
    let k := (hD_idx d).choose
    let x : ↑(G ∪ (seq k).1) := ⟨(d.1 : X), (hD_idx d).choose_spec⟩
    let y : ↑(H ∪ (seq k).2.1) := (seq k).2.2.1 x
    let e : ↑E := ⟨⟨y.1, hseq_subY k y⟩,
      y.2.elim Or.inl (fun hyB ↦ Or.inr (Set.mem_iUnion.mpr ⟨k, hyB⟩))⟩
    have he_eq : e = toE d := Subtype.ext (Subtype.ext rfl)
    rw [← he_eq]
    let k' := (hE_idx e).choose
    let K := max k k'
    have h1 : ((seq K).2.2.1.symm
          ⟨y.1, Or.imp_right (fun h ↦ hB_mono k K (le_max_left _ _) h) y.2⟩ : X) = x.1 := by
      have : (⟨y.1, Or.imp_right (fun h ↦ hB_mono k K (le_max_left _ _) h) y.2⟩ :
            ↑(H ∪ (seq K).2.1)) =
          (seq K).2.2.1 ⟨x.1, Or.imp_right (fun h ↦ hA_mono k K (le_max_left _ _) h) x.2⟩ :=
        Subtype.ext (he_compat k K (le_max_left _ _) x).symm
      rw [this, (seq K).2.2.1.symm_apply_apply]
    have h2 : ((seq K).2.2.1.symm
          ⟨y.1, Or.imp_right (fun h ↦ hB_mono k' K (le_max_right _ _) h)
            (hE_idx e).choose_spec⟩ : X) =
        ((seq k').2.2.1.symm ⟨(e.1 : Y), (hE_idx e).choose_spec⟩ : X) := by
      have hsym := he_compat k' K (le_max_right _ _)
        ((seq k').2.2.1.symm ⟨(e.1 : Y), (hE_idx e).choose_spec⟩)
      have harg : (⟨y.1, Or.imp_right (fun h ↦ hB_mono k' K (le_max_right _ _) h)
            (hE_idx e).choose_spec⟩ : ↑(H ∪ (seq K).2.1)) =
          (seq K).2.2.1
            ⟨((seq k').2.2.1.symm ⟨(e.1 : Y), (hE_idx e).choose_spec⟩ : X),
              Or.imp_right (fun h ↦ hA_mono k' K (le_max_right _ _) h)
                ((seq k').2.2.1.symm ⟨(e.1 : Y), (hE_idx e).choose_spec⟩).2⟩ := by
        ext
        rw [hsym]
        simp [e]
      rw [harg, (seq K).2.2.1.symm_apply_apply]
    ext
    exact h2.symm.trans h1
  have hrightE : Function.RightInverse invE toE := by
    intro e
    let k := (hE_idx e).choose
    let y : ↑(H ∪ (seq k).2.1) := ⟨(e.1 : Y), (hE_idx e).choose_spec⟩
    let x : ↑(G ∪ (seq k).1) := (seq k).2.2.1.symm y
    have hval := htoE_val k x
    ext
    have hinv : invE e = ⟨⟨x.1, hseq_subX k x⟩,
        x.2.elim Or.inl (fun hxA ↦ Or.inr (Set.mem_iUnion.mpr ⟨k, hxA⟩))⟩ :=
      Subtype.ext (Subtype.ext rfl)
    rw [hinv, hval]
    simp [x, y]
  have hisoE : Isometry toE := by
    refine Isometry.of_dist_eq fun d₁ d₂ ↦ ?_
    let k₁ := (hD_idx d₁).choose
    let k₂ := (hD_idx d₂).choose
    let K := max k₁ k₂
    have h1 := htoE_val K ⟨(d₁.1 : X),
      Or.imp_right (fun h ↦ hA_mono k₁ K (le_max_left _ _) h) (hD_idx d₁).choose_spec⟩
    have h2 := htoE_val K ⟨(d₂.1 : X),
      Or.imp_right (fun h ↦ hA_mono k₂ K (le_max_right _ _) h) (hD_idx d₂).choose_spec⟩
    change dist (toE d₁ : Y) (toE d₂ : Y) = dist (d₁.1 : X) (d₂.1 : X)
    have hd₁_eq : (⟨⟨(d₁.1 : X), _⟩, _⟩ : ↑D) = d₁ := Subtype.ext (Subtype.ext rfl)
    have hd₂_eq : (⟨⟨(d₂.1 : X), _⟩, _⟩ : ↑D) = d₂ := Subtype.ext (Subtype.ext rfl)
    rw [hd₁_eq] at h1
    rw [hd₂_eq] at h2
    rw [h1, h2]
    exact (seq K).2.2.1.dist_eq
      ⟨(d₁.1 : X), Or.imp_right (fun h ↦ hA_mono k₁ K (le_max_left _ _) h) (hD_idx d₁).choose_spec⟩
      ⟨(d₂.1 : X), Or.imp_right (fun h ↦ hA_mono k₂ K (le_max_right _ _) h) (hD_idx d₂).choose_spec⟩
  let e_inf : ↑D ≃ᵢ ↑E :=
    { toFun := toE, invFun := invE, left_inv := hleftE, right_inv := hrightE,
      isometry_toFun := hisoE }
  obtain ⟨f, hf_ext⟩ := IsometryEquiv.extendOfDense hD_dense hE_dense e_inf
  refine ⟨f, fun T hTF x ↦ ?_⟩
  have hxG : x.1 ∈ G := Set.mem_iUnion₂.mpr ⟨T, hTF, x.2⟩
  have h1 := hf_ext ⟨⟨x.1, PX.mono (hFS T hTF) x.2⟩, Or.inl hxG⟩
  have h2 := htoE_val 0 ⟨x.1, Or.inl hxG⟩
  have h3 : (⟨⟨x.1, hseq_subX 0 ⟨x.1, Or.inl hxG⟩⟩, Or.inl hxG⟩ : ↑D) =
      ⟨⟨x.1, PX.mono (hFS T hTF) x.2⟩, Or.inl hxG⟩ := Subtype.ext (Subtype.ext rfl)
  rw [h3] at h2
  have h4 := (congrArg (fun z : ↑(PY.piece S) ↦ (z : Y)) h1).trans h2
  refine h4.trans ?_
  change (u ⟨x.1, hxG⟩ : Y) = g T hTF x
  exact htoH_eq T hTF x.1 x.2

private lemma ten_isRValuedDist {R : Set ℝ} {Z : Type*} [MetricSpace Z]
    (PZ : Petal R Z) : IsRValuedDist R Z := by
  rw [isRValuedDist_iff]
  intro x y
  have hxU : x ∈ ⋃ S : tenuousRangeSubsets R, PZ.piece S := PZ.iUnion_eq ▸ Set.mem_univ x
  have hyU : y ∈ ⋃ S : tenuousRangeSubsets R, PZ.piece S := PZ.iUnion_eq ▸ Set.mem_univ y
  rcases Set.mem_iUnion.mp hxU with ⟨Sx, hxS⟩
  rcases Set.mem_iUnion.mp hyU with ⟨Sy, hyS⟩
  let Sxy : tenuousRangeSubsets R :=
    ⟨Sx.1 ∪ Sy.1, tenuousRangeSubsets.union Sx.2 Sy.2⟩
  have hxSxy : x ∈ PZ.piece Sxy := PZ.mono Set.subset_union_left hxS
  have hySxy : y ∈ PZ.piece Sxy := PZ.mono Set.subset_union_right hyS
  obtain ⟨_, hSxy_rval, _, _, _⟩ := isUrysohnUniversalUltrametric_iff.mp (PZ.urysohn Sxy)
  have hd := isRValuedDist_iff.mp hSxy_rval ⟨x, hxSxy⟩ ⟨y, hySxy⟩
  exact (mem_tenuousRangeSubsets_iff.mp Sxy.2).1 hd

/-- **Theorem `thm:petoidext` (`Unique.tex`, lines 1410–1524)**:
Let `PX` and `PY` be $R$-petals on `X` and `Y`, `S ∈ TEN(R)`, and `f : Π(X, S) ≃ᵢ Π(Y, S)` an
isometric bijection. Then `f` extends to a global isometric bijection `F : X ≃ᵢ Y`. -/
theorem exists_isometryEquiv_extension
    {R : Set ℝ} (hR : IsRangeSet R) {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [IsUltrametricDist X] [IsUltrametricDist Y]
    (PX : Petal R X) (PY : Petal R Y)
    (S : tenuousRangeSubsets R) (f : ↑(PX.piece S) ≃ᵢ ↑(PY.piece S)) :
    ∃ F : X ≃ᵢ Y, ∀ x : ↑(PX.piece S), F x = f x := by
  classical
  let IsLevel (n : ℕ) (T : tenuousRangeSubsets R) : Prop :=
    S.1 ⊆ T.1 ∧ ∃ (F : Finset ℝ), (F : Set ℝ) = T.1 \ S.1 ∧ F.card = n
  let LevelType (n : ℕ) := { T : tenuousRangeSubsets R // IsLevel n T }
  let LevelFamily (n : ℕ) := ∀ T : LevelType n, ↑(PX.piece T.1) ≃ᵢ ↑(PY.piece T.1)
  let CoherentUpTo (n : ℕ) (g : ∀ m ≤ n, LevelFamily m) : Prop :=
    ∀ (m₁ : ℕ) (hm₁ : m₁ ≤ n) (T₁ : LevelType m₁)
      (m₂ : ℕ) (hm₂ : m₂ ≤ n) (T₂ : LevelType m₂)
      (x : X) (hx₁ : x ∈ PX.piece T₁.1) (hx₂ : x ∈ PX.piece T₂.1),
      (g m₁ hm₁ T₁ ⟨x, hx₁⟩ : Y) = (g m₂ hm₂ T₂ ⟨x, hx₂⟩ : Y)
  let LevelState (n : ℕ) := { g : ∀ m ≤ n, LevelFamily m // CoherentUpTo n g }
  have hS_lvl : IsLevel 0 S := ⟨Set.Subset.rfl, ∅, by simp, rfl⟩
  have huniq0 : ∀ T : LevelType 0, T.1 = S := by
    rintro ⟨T, hST, F, hF_eq, hF_card⟩
    rw [Finset.card_eq_zero] at hF_card
    subst hF_card
    simp only [Finset.coe_empty] at hF_eq
    have hTS_sub : T.1 ⊆ S.1 := by
      intro r hrT
      by_contra hrS
      have hmem : r ∈ T.1 \ S.1 := ⟨hrT, hrS⟩
      rw [← hF_eq] at hmem
      exact hmem
    exact Subtype.ext (Set.Subset.antisymm hTS_sub hST)
  let castIso : ∀ {T₁ T₂ : tenuousRangeSubsets R}, T₁ = T₂ →
      (↑(PX.piece T₁) ≃ᵢ ↑(PY.piece T₁)) → (↑(PX.piece T₂) ≃ᵢ ↑(PY.piece T₂)) := by
    rintro T₁ _ rfl e
    exact e
  let g0 : ∀ m ≤ 0, LevelFamily m := fun m hm T ↦ by
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    exact castIso (huniq0 T).symm f
  have hcoh0 : CoherentUpTo 0 g0 := by
    intro m₁ hm₁ T₁ m₂ hm₂ T₂ x hx₁ hx₂
    have hm₁0 : m₁ = 0 := Nat.eq_zero_of_le_zero hm₁
    have hm₂0 : m₂ = 0 := Nat.eq_zero_of_le_zero hm₂
    subst hm₁0 hm₂0
    rcases T₁ with ⟨T₁, hLvl₁⟩
    rcases T₂ with ⟨T₂, hLvl₂⟩
    have h1 : T₁ = S := huniq0 ⟨T₁, hLvl₁⟩
    have h2 : T₂ = S := huniq0 ⟨T₂, hLvl₂⟩
    subst h1 h2
    dsimp [g0, castIso]
  let stepLvl : ∀ (k : ℕ) (st : LevelState k),
      { st' : LevelState (k + 1) //
        ∀ m (hm : m ≤ k), st'.1 m (Nat.le_succ_of_le hm) = st.1 m hm } := by
    intro k ⟨g_prev, hcoh_prev⟩
    have hbuild : ∀ T : LevelType (k + 1),
        ∃ gT : ↑(PX.piece T.1) ≃ᵢ ↑(PY.piece T.1),
          ∀ (m : ℕ) (hm : m ≤ k) (T' : LevelType m) (hT'T : T'.1.1 ⊆ T.1.1)
            (x : ↑(PX.piece T'.1)),
            (gT ⟨x.1, PX.mono hT'T x.2⟩ : Y) = g_prev m hm T' x := by
      rintro ⟨T, hST, F_T, hFT_eq, hFT_card⟩
      let liftSub : Finset ℝ → tenuousRangeSubsets R := fun E ↦
        if h : S.1 ∪ (E : Set ℝ) ∈ tenuousRangeSubsets R then ⟨S.1 ∪ (E : Set ℝ), h⟩ else S
      let F_sub : Finset (tenuousRangeSubsets R) :=
        (F_T.powerset.erase F_T).image liftSub
      have hF_sub_mem : ∀ T' ∈ F_sub, ∃ (m : ℕ) (hm : m ≤ k) (hLvl : IsLevel m T'),
          T'.1 ⊆ T.1 := by
        intro T' hT'
        rcases Finset.mem_image.mp hT' with ⟨E, hE_mem, rfl⟩
        rcases Finset.mem_erase.mp hE_mem with ⟨hE_ne, hE_pow⟩
        have hE_sub : E ⊆ F_T := Finset.mem_powerset.mp hE_pow
        have hE_ssub : E ⊂ F_T := ⟨hE_sub, fun hFE ↦ hE_ne (Finset.Subset.antisymm hE_sub hFE)⟩
        have hE_lt : E.card < k + 1 := by
          have := Finset.card_lt_card hE_ssub
          omega
        have hE_card : E.card ≤ k := Nat.lt_succ_iff.mp hE_lt
        let E' : Finset ℝ := E.filter (fun r ↦ r ∉ S.1)
        have hE'_card : E'.card ≤ k := (Finset.card_filter_le _ _).trans hE_card
        have hSE_sub_T : S.1 ∪ (E : Set ℝ) ⊆ T.1 := by
          refine Set.union_subset hST ?_
          calc (E : Set ℝ) ⊆ (F_T : Set ℝ) := Finset.coe_subset.mpr hE_sub
            _ = T.1 \ S.1 := hFT_eq
            _ ⊆ T.1 := Set.sdiff_subset
        have hSE_ten : S.1 ∪ (E : Set ℝ) ∈ tenuousRangeSubsets R := by
          rw [mem_tenuousRangeSubsets_iff]
          have hR_sub : S.1 ∪ (E : Set ℝ) ⊆ R := hSE_sub_T.trans (ten_mem_R' T)
          refine ⟨hR_sub, isRangeSet_iff.mpr ⟨hR_sub.trans (isRangeSet_iff.mp hR).1,
            Or.inl (ten_isRange' S).zero_mem⟩, ?_⟩
          exact isTenuous_union (ten_isTenuous' S) (isRangeSet_iff.mp (ten_isRange' S)).1
            (isTenuous_iff.mpr (Or.inl E.finite_toSet))
            ((Finset.coe_subset.mpr hE_sub).trans (hFT_eq ▸ Set.sdiff_subset.trans
              (isRangeSet_iff.mp (ten_isRange' T)).1))
        have hlift_eq : liftSub E = ⟨S.1 ∪ (E : Set ℝ), hSE_ten⟩ := by
          dsimp [liftSub]
          rw [dite_eq_left hSE_ten]
        rw [hlift_eq]
        refine ⟨E'.card, hE'_card, ⟨Set.subset_union_left, E', ?_, rfl⟩, hSE_sub_T⟩
        ext r
        simp only [E', Finset.mem_coe, Finset.mem_filter, Set.mem_sdiff, Set.mem_union]
        exact ⟨fun ⟨hrE, hrS⟩ ↦ ⟨Or.inr hrE, hrS⟩, fun ⟨hrSE, hrS⟩ ↦ ⟨hrSE.resolve_left hrS, hrS⟩⟩
      let m_of : ∀ T' ∈ F_sub, { m : ℕ // m ≤ k ∧ IsLevel m T' } := fun T' hT' ↦
        ⟨(hF_sub_mem T' hT').choose,
          (hF_sub_mem T' hT').choose_spec.choose,
          (hF_sub_mem T' hT').choose_spec.choose_spec.choose⟩
      have hF_sub_le : ∀ T' ∈ F_sub, T'.1 ⊆ T.1 :=
        fun T' hT' ↦ (hF_sub_mem T' hT').choose_spec.choose_spec.choose_spec
      let g_fam : ∀ T' ∈ F_sub, ↑(PX.piece T') ≃ᵢ ↑(PY.piece T') := fun T' hT' ↦
        g_prev (m_of T' hT').1 (m_of T' hT').2.1 ⟨T', (m_of T' hT').2.2⟩
      have hg_fam_coh : ∀ (T₁ : tenuousRangeSubsets R) (h₁ : T₁ ∈ F_sub)
          (T₂ : tenuousRangeSubsets R) (h₂ : T₂ ∈ F_sub)
          (x : X) (hx₁ : x ∈ PX.piece T₁) (hx₂ : x ∈ PX.piece T₂),
          (g_fam T₁ h₁ ⟨x, hx₁⟩ : Y) = (g_fam T₂ h₂ ⟨x, hx₂⟩ : Y) :=
        fun T₁ h₁ T₂ h₂ x hx₁ hx₂ ↦
          hcoh_prev (m_of T₁ h₁).1 (m_of T₁ h₁).2.1 ⟨T₁, (m_of T₁ h₁).2.2⟩
            (m_of T₂ h₂).1 (m_of T₂ h₂).2.1 ⟨T₂, (m_of T₂ h₂).2.2⟩ x hx₁ hx₂
      obtain ⟨gT, hgT_ext⟩ :=
        exists_isometryEquiv_piece_of_compatible PX PY F_sub T hF_sub_le g_fam hg_fam_coh
      refine ⟨gT, fun m hm T' hT'T x ↦ ?_⟩
      rcases T' with ⟨T', hST', F', hF'_eq, hF'_card⟩
      have hF'_sub : F' ⊆ F_T := by
        rw [← Finset.coe_subset, hF'_eq, hFT_eq]
        exact Set.sdiff_subset_sdiff_left hT'T
      have hF'_ne : F' ≠ F_T := by
        intro heq
        subst heq
        omega
      have hT'_in_Fsub : T' ∈ F_sub := by
        refine Finset.mem_image.mpr
          ⟨F', Finset.mem_erase.mpr ⟨hF'_ne, Finset.mem_powerset.mpr hF'_sub⟩, ?_⟩
        have hSE_eq : S.1 ∪ (F' : Set ℝ) = T'.1 := by
          rw [hF'_eq, Set.union_sdiff_cancel hST']
        have hlift : liftSub F' = T' := by
          dsimp [liftSub]
          rw [dite_eq_left (hSE_eq.symm ▸ T'.2)]
          exact Subtype.ext hSE_eq
        exact hlift
      have h1 := hgT_ext T' hT'_in_Fsub x
      have h2 := hcoh_prev (m_of T' hT'_in_Fsub).1 (m_of T' hT'_in_Fsub).2.1
        ⟨T', (m_of T' hT'_in_Fsub).2.2⟩ m hm ⟨T', hST', F', hF'_eq, hF'_card⟩ x.1 x.2 x.2
      exact h1.trans h2
    let g_curr : LevelFamily (k + 1) := fun T ↦ (hbuild T).choose
    have hg_curr_ext : ∀ (T : LevelType (k + 1)) (m : ℕ) (hm : m ≤ k) (T' : LevelType m)
        (hT'T : T'.1.1 ⊆ T.1.1) (x : ↑(PX.piece T'.1)),
        (g_curr T ⟨x.1, PX.mono hT'T x.2⟩ : Y) = g_prev m hm T' x :=
      fun T ↦ (hbuild T).choose_spec
    let g_next : ∀ m ≤ k + 1, LevelFamily m := fun m hm ↦
      if h : m ≤ k then g_prev m h
      else (Nat.le_antisymm hm (Nat.not_le.mp h)) ▸ g_curr
    have hg_next_le : ∀ (m : ℕ) (hm : m ≤ k), g_next m (Nat.le_succ_of_le hm) = g_prev m hm := by
      intro m hm
      dsimp [g_next]
      rw [dite_eq_left hm]
    have hg_next_top : g_next (k + 1) le_rfl = g_curr := by
      dsimp [g_next]
      rw [dite_eq_right (Nat.not_succ_le_self k)]
    have h_inter_lvl : ∀ (m₁ : ℕ) (hm₁ : m₁ ≤ k + 1) (T₁ : LevelType m₁)
        (m₂ : ℕ) (hm₂ : m₂ ≤ k + 1) (T₂ : LevelType m₂) (hneq : T₁.1 ≠ T₂.1),
        ∃ (m₀ : ℕ) (hm₀ : m₀ ≤ k) (T₀ : LevelType m₀),
          T₀.1 = ⟨T₁.1.1 ∩ T₂.1.1, tenuousRangeSubsets.inter T₁.1.2 T₂.1.2⟩ := by
      intro m₁ hm₁ T₁ m₂ hm₂ T₂ hneq
      rcases T₁ with ⟨T₁, hST₁, F₁, hF₁_eq, hF₁_card⟩
      rcases T₂ with ⟨T₂, hST₂, F₂, hF₂_eq, hF₂_card⟩
      let F₀ : Finset ℝ := F₁ ∩ F₂
      have hF₀_eq : (F₀ : Set ℝ) = (T₁.1 ∩ T₂.1) \ S.1 := by
        rw [Finset.coe_inter, hF₁_eq, hF₂_eq]
        ext r
        simp only [Set.mem_inter_iff, Set.mem_sdiff]
        tauto
      have hF₀_card : F₀.card ≤ k := by
        by_cases h1 : F₀.card < F₁.card
        · exact Nat.lt_succ_iff.mp (h1.trans_le (hF₁_card ▸ hm₁))
        · have hF₀_F₁ : F₀ = F₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (Nat.not_lt.mp h1)
          by_cases h2 : F₀.card < F₂.card
          · exact Nat.lt_succ_iff.mp (h2.trans_le (hF₂_card ▸ hm₂))
          · have hF₀_F₂ : F₀ = F₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
              (Nat.not_lt.mp h2)
            exfalso
            apply hneq
            apply Subtype.ext
            calc T₁.1 = S.1 ∪ (T₁.1 \ S.1) := (Set.union_sdiff_cancel hST₁).symm
              _ = S.1 ∪ (F₁ : Set ℝ) := by rw [hF₁_eq]
              _ = S.1 ∪ (F₀ : Set ℝ) := by rw [← hF₀_F₁]
              _ = S.1 ∪ (F₂ : Set ℝ) := by rw [hF₀_F₂]
              _ = S.1 ∪ (T₂.1 \ S.1) := by rw [hF₂_eq]
              _ = T₂.1 := Set.union_sdiff_cancel hST₂
      let T₀_set : tenuousRangeSubsets R := ⟨T₁.1 ∩ T₂.1, tenuousRangeSubsets.inter T₁.2 T₂.2⟩
      refine ⟨F₀.card, hF₀_card, ⟨T₀_set, Set.subset_inter hST₁ hST₂, F₀, hF₀_eq, rfl⟩, rfl⟩
    refine ⟨⟨g_next, fun m₁ hm₁ T₁ m₂ hm₂ T₂ x hx₁ hx₂ ↦ ?_⟩, hg_next_le⟩
    by_cases hT_eq : T₁.1 = T₂.1
    · have hm_eq : m₁ = m₂ := by
        rcases T₁ with ⟨T₁, _, F₁, hF₁_eq, hF₁_card⟩
        rcases T₂ with ⟨T₂, _, F₂, hF₂_eq, hF₂_card⟩
        dsimp at hT_eq
        subst hT_eq
        have hF₁₂ : F₁ = F₂ := Finset.coe_injective (hF₁_eq.trans hF₂_eq.symm)
        rw [← hF₁_card, ← hF₂_card, hF₁₂]
      subst hm_eq
      have hT_sub : T₁ = T₂ := Subtype.ext hT_eq
      subst hT_sub
      have hx_sub : (⟨x, hx₁⟩ : ↑(PX.piece T₁.1)) = ⟨x, hx₂⟩ := Subtype.ext rfl
      rw [hx_sub]
    · obtain ⟨m₀, hm₀, T₀, hT₀_eq⟩ := h_inter_lvl m₁ hm₁ T₁ m₂ hm₂ T₂ hT_eq
      have hx₀ : x ∈ PX.piece T₀.1 := by
        rw [hT₀_eq, ← PX.inter_eq T₁.1 T₂.1]
        exact ⟨hx₁, hx₂⟩
      have hsub₁ : T₀.1.1 ⊆ T₁.1.1 := hT₀_eq ▸ Set.inter_subset_left
      have hsub₂ : T₀.1.1 ⊆ T₂.1.1 := hT₀_eq ▸ Set.inter_subset_right
      have h_eval₁ : (g_next m₁ hm₁ T₁ ⟨x, hx₁⟩ : Y) = g_prev m₀ hm₀ T₀ ⟨x, hx₀⟩ := by
        by_cases hm₁k : m₁ ≤ k
        · rw [hg_next_le m₁ hm₁k]
          exact hcoh_prev m₁ hm₁k T₁ m₀ hm₀ T₀ x hx₁ hx₀
        · have hm₁_top : m₁ = k + 1 := Nat.le_antisymm hm₁ (Nat.not_le.mp hm₁k)
          subst hm₁_top
          rw [hg_next_top]
          have hx_arg : (⟨x, hx₁⟩ : ↑(PX.piece T₁.1)) = ⟨x, PX.mono hsub₁ hx₀⟩ := Subtype.ext rfl
          rw [hx_arg]
          exact hg_curr_ext T₁ m₀ hm₀ T₀ hsub₁ ⟨x, hx₀⟩
      have h_eval₂ : (g_next m₂ hm₂ T₂ ⟨x, hx₂⟩ : Y) = g_prev m₀ hm₀ T₀ ⟨x, hx₀⟩ := by
        by_cases hm₂k : m₂ ≤ k
        · rw [hg_next_le m₂ hm₂k]
          exact hcoh_prev m₂ hm₂k T₂ m₀ hm₀ T₀ x hx₂ hx₀
        · have hm₂_top : m₂ = k + 1 := Nat.le_antisymm hm₂ (Nat.not_le.mp hm₂k)
          subst hm₂_top
          rw [hg_next_top]
          have hx_arg : (⟨x, hx₂⟩ : ↑(PX.piece T₂.1)) = ⟨x, PX.mono hsub₂ hx₀⟩ := Subtype.ext rfl
          rw [hx_arg]
          exact hg_curr_ext T₂ m₀ hm₀ T₀ hsub₂ ⟨x, hx₀⟩
      exact h_eval₁.trans h_eval₂.symm
  let seq_lvl : ∀ n : ℕ, LevelState n := Nat.rec ⟨g0, hcoh0⟩ (fun k prev ↦ (stepLvl k prev).1)
  have hseq_compat : ∀ (m n : ℕ) (hmn : m ≤ n), (seq_lvl n).1 m hmn = (seq_lvl m).1 m le_rfl := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ k hmk ih => exact ((stepLvl k (seq_lvl k)).2 m hmk).trans ih
  let F_ext := finiteExtensionRangeSubsets R S.1
  have hT_lvl : ∀ (T : tenuousRangeSubsets R) (hT : T.1 ∈ F_ext),
      ∃ (n : ℕ) (hLvl : IsLevel n T), True := by
    intro T hT
    rcases mem_finiteExtensionRangeSubsets_iff.mp hT with ⟨_, hST, hfin⟩
    exact ⟨hfin.toFinset.card, ⟨hST, hfin.toFinset, hfin.coe_toFinset, rfl⟩, trivial⟩
  let g_all : ∀ (T : tenuousRangeSubsets R) (hT : T.1 ∈ F_ext),
      ↑(PX.piece T) ≃ᵢ ↑(PY.piece T) := fun T hT ↦
    let n := (hT_lvl T hT).choose
    let hLvl := (hT_lvl T hT).choose_spec.choose
    (seq_lvl n).1 n le_rfl ⟨T, hLvl⟩
  have hg_all_coh : ∀ (T₁ : tenuousRangeSubsets R) (h₁ : T₁.1 ∈ F_ext)
      (T₂ : tenuousRangeSubsets R) (h₂ : T₂.1 ∈ F_ext)
      (x : X) (hx₁ : x ∈ PX.piece T₁) (hx₂ : x ∈ PX.piece T₂),
      (g_all T₁ h₁ ⟨x, hx₁⟩ : Y) = (g_all T₂ h₂ ⟨x, hx₂⟩ : Y) := by
    intro T₁ h₁ T₂ h₂ x hx₁ hx₂
    let n₁ := (hT_lvl T₁ h₁).choose
    let hLvl₁ := (hT_lvl T₁ h₁).choose_spec.choose
    let n₂ := (hT_lvl T₂ h₂).choose
    let hLvl₂ := (hT_lvl T₂ h₂).choose_spec.choose
    let N := max n₁ n₂
    have h1 : (g_all T₁ h₁ ⟨x, hx₁⟩ : Y) =
        ((seq_lvl N).1 n₁ (le_max_left _ _) ⟨T₁, hLvl₁⟩ ⟨x, hx₁⟩ : Y) := by
      dsimp [g_all]
      rw [hseq_compat n₁ N (le_max_left _ _)]
    have h2 : (g_all T₂ h₂ ⟨x, hx₂⟩ : Y) =
        ((seq_lvl N).1 n₂ (le_max_right _ _) ⟨T₂, hLvl₂⟩ ⟨x, hx₂⟩ : Y) := by
      dsimp [g_all]
      rw [hseq_compat n₂ N (le_max_right _ _)]
    rw [h1, h2]
    exact (seq_lvl N).2 n₁ (le_max_left _ _) ⟨T₁, hLvl₁⟩ n₂ (le_max_right _ _) ⟨T₂, hLvl₂⟩
      x hx₁ hx₂
  let D : Set X := ⋃ (T : Set ℝ) (hT : T ∈ F_ext),
    PX.piece ⟨T, (mem_finiteExtensionRangeSubsets_iff.mp hT).1⟩
  let E : Set Y := ⋃ (T : Set ℝ) (hT : T ∈ F_ext),
    PY.piece ⟨T, (mem_finiteExtensionRangeSubsets_iff.mp hT).1⟩
  have hD_idx : ∀ x : ↑D, ∃ (T : tenuousRangeSubsets R) (hT : T.1 ∈ F_ext), x.1 ∈ PX.piece T := by
    rintro ⟨x, hx⟩
    rcases Set.mem_iUnion₂.mp hx with ⟨T_set, hT_mem, hxT⟩
    exact ⟨⟨T_set, (mem_finiteExtensionRangeSubsets_iff.mp hT_mem).1⟩, hT_mem, hxT⟩
  have hE_idx : ∀ y : ↑E, ∃ (T : tenuousRangeSubsets R) (hT : T.1 ∈ F_ext), y.1 ∈ PY.piece T := by
    rintro ⟨y, hy⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨T_set, hT_mem, hyT⟩
    exact ⟨⟨T_set, (mem_finiteExtensionRangeSubsets_iff.mp hT_mem).1⟩, hT_mem, hyT⟩
  let toE : ↑D → ↑E := fun x ↦
    let T := (hD_idx x).choose
    let hT := (hD_idx x).choose_spec.choose
    let hxT := (hD_idx x).choose_spec.choose_spec
    ⟨(g_all T hT ⟨x.1, hxT⟩ : Y), Set.mem_iUnion₂.mpr ⟨T.1, hT, (g_all T hT ⟨x.1, hxT⟩).2⟩⟩
  have htoE_eq : ∀ (T : tenuousRangeSubsets R) (hT : T.1 ∈ F_ext) (x : X) (hxT : x ∈ PX.piece T),
      (toE ⟨x, Set.mem_iUnion₂.mpr ⟨T.1, hT, hxT⟩⟩ : Y) = g_all T hT ⟨x, hxT⟩ := by
    intro T hT x hxT
    let dx : ↑D := ⟨x, Set.mem_iUnion₂.mpr ⟨T.1, hT, hxT⟩⟩
    exact hg_all_coh (hD_idx dx).choose (hD_idx dx).choose_spec.choose T hT
      x (hD_idx dx).choose_spec.choose_spec hxT
  have htoE_iso : Isometry toE := by
    refine Isometry.of_dist_eq fun x₁ x₂ ↦ ?_
    change dist (toE x₁ : Y) (toE x₂ : Y) = dist x₁.1 x₂.1
    let T₁ := (hD_idx x₁).choose
    let h₁ := (hD_idx x₁).choose_spec.choose
    let hx₁ := (hD_idx x₁).choose_spec.choose_spec
    let T₂ := (hD_idx x₂).choose
    let h₂ := (hD_idx x₂).choose_spec.choose
    let hx₂ := (hD_idx x₂).choose_spec.choose_spec
    let T₁₂ : tenuousRangeSubsets R :=
      ⟨T₁.1 ∩ T₂.1, tenuousRangeSubsets.inter T₁.2 T₂.2⟩
    have h₁₂ : T₁₂.1 ∈ F_ext := by
      rcases mem_finiteExtensionRangeSubsets_iff.mp h₁ with ⟨_, hST₁, hfin₁⟩
      rw [mem_finiteExtensionRangeSubsets_iff]
      refine ⟨T₁₂.2, Set.subset_inter hST₁ (mem_finiteExtensionRangeSubsets_iff.mp h₂).2.1, ?_⟩
      exact hfin₁.subset (Set.sdiff_subset_sdiff_left Set.inter_subset_left)
    obtain ⟨p, hp₁₂, hp_dist⟩ := PX.exists_dist_eq_infDist T₁₂ x₁.1
    have hp_inter : p ∈ PX.piece T₁ ∩ PX.piece T₂ := by
      rwa [PX.inter_eq T₁ T₂]
    rcases hp_inter with ⟨hp₁, hp₂⟩
    have hq_eq : (g_all T₁ h₁ ⟨p, hp₁⟩ : Y) = (g_all T₂ h₂ ⟨p, hp₂⟩ : Y) :=
      hg_all_coh T₁ h₁ T₂ h₂ p hp₁ hp₂
    by_cases h0 : dist x₁.1 p = 0
    · rw [dist_eq_zero] at h0
      have hx₁_T₂ : x₁.1 ∈ PX.piece T₂ := h0 ▸ hp₂
      have h_g12 : (toE x₁ : Y) = g_all T₂ h₂ ⟨x₁.1, hx₁_T₂⟩ :=
        hg_all_coh T₁ h₁ T₂ h₂ x₁.1 hx₁ hx₁_T₂
      rw [h_g12]
      exact (g_all T₂ h₂).dist_eq ⟨x₁.1, hx₁_T₂⟩ ⟨x₂.1, hx₂⟩
    · have hinf_mem := PX.infDist_mem T₁₂ T₁ x₁.1 hx₁
      have hnot_T₂ : dist x₁.1 p ∉ T₂.1 := by
        rcases hinf_mem with hinf0 | hinf_diff
        · exact (h0 (hp_dist.symm.trans hinf0)).elim
        · intro hmem2
          rw [← hp_dist] at hmem2
          exact hinf_diff.2 ⟨hinf_diff.1, hmem2⟩
      have hx₂p_T₂ : dist x₂.1 p ∈ T₂.1 := by
        obtain ⟨_, hT₂_rval, _, _, _⟩ := isUrysohnUniversalUltrametric_iff.mp (PX.urysohn T₂)
        exact isRValuedDist_iff.mp hT₂_rval ⟨x₂.1, hx₂⟩ ⟨p, hp₂⟩
      have hne_x : dist x₁.1 p ≠ dist x₂.1 p := fun heq ↦ hnot_T₂ (heq ▸ hx₂p_T₂)
      have hd1 : dist (toE x₁ : Y) (g_all T₁ h₁ ⟨p, hp₁⟩ : Y) = dist x₁.1 p :=
        (g_all T₁ h₁).dist_eq ⟨x₁.1, hx₁⟩ ⟨p, hp₁⟩
      have hd2 : dist (toE x₂ : Y) (g_all T₁ h₁ ⟨p, hp₁⟩ : Y) = dist x₂.1 p := by
        rw [hq_eq]
        exact (g_all T₂ h₂).dist_eq ⟨x₂.1, hx₂⟩ ⟨p, hp₂⟩
      have hne_y : dist (toE x₁ : Y) (g_all T₁ h₁ ⟨p, hp₁⟩ : Y) ≠
          dist (toE x₂ : Y) (g_all T₁ h₁ ⟨p, hp₁⟩ : Y) := by
        rw [hd1, hd2]
        exact hne_x
      have hne_y' : dist (toE x₁ : Y) (g_all T₁ h₁ ⟨p, hp₁⟩ : Y) ≠
          dist (g_all T₁ h₁ ⟨p, hp₁⟩ : Y) (toE x₂ : Y) := by
        rwa [dist_comm (g_all T₁ h₁ ⟨p, hp₁⟩ : Y) (toE x₂ : Y)]
      have hne_x' : dist x₁.1 p ≠ dist p x₂.1 := by
        rwa [dist_comm p x₂.1]
      have hy_ultra := IsUltrametricDist.dist_eq_max_of_dist_ne_dist
        (toE x₁ : Y) (g_all T₁ h₁ ⟨p, hp₁⟩ : Y) (toE x₂ : Y) hne_y'
      have hx_ultra := IsUltrametricDist.dist_eq_max_of_dist_ne_dist x₁.1 p x₂.1 hne_x'
      rw [dist_comm (g_all T₁ h₁ ⟨p, hp₁⟩ : Y) (toE x₂ : Y)] at hy_ultra
      rw [dist_comm p x₂.1] at hx_ultra
      rw [hy_ultra, hd1, hd2, ← hx_ultra]
  have htoE_surj : Function.Surjective toE := by
    intro y
    rcases Set.mem_iUnion₂.mp y.2 with ⟨T_set, hT_mem, hyT⟩
    let T : tenuousRangeSubsets R := ⟨T_set, (mem_finiteExtensionRangeSubsets_iff.mp hT_mem).1⟩
    let xT : ↑(PX.piece T) := (g_all T hT_mem).symm ⟨y.1, hyT⟩
    refine ⟨⟨xT.1, Set.mem_iUnion₂.mpr ⟨T_set, hT_mem, xT.2⟩⟩, ?_⟩
    ext
    rw [htoE_eq T hT_mem xT.1 xT.2]
    change ((g_all T hT_mem) xT : Y) = y.1
    simp [xT]
  let G_ext : ↑D ≃ᵢ ↑E :=
    { toEquiv := Equiv.ofBijective toE ⟨htoE_iso.injective, htoE_surj⟩
      isometry_toFun := htoE_iso }
  have hD_dense : Dense D := PX.dense_iUnion_finiteExtension hR S
  have hE_dense : Dense E := PY.dense_iUnion_finiteExtension hR S
  have : CompleteSpace X :=
    completeSpace_of_isPetaloid hR (isPetaloid_iff.mpr ⟨‹_›, ten_isRValuedDist PX, ⟨PX⟩⟩)
  have : CompleteSpace Y :=
    completeSpace_of_isPetaloid hR (isPetaloid_iff.mpr ⟨‹_›, ten_isRValuedDist PY, ⟨PY⟩⟩)
  obtain ⟨F, hF_ext⟩ := IsometryEquiv.extendOfDense hD_dense hE_dense G_ext
  have hS_in_Fext : S.1 ∈ F_ext :=
    mem_finiteExtensionRangeSubsets_iff.mpr ⟨S.2, Set.Subset.rfl, by simp⟩
  refine ⟨F, fun x ↦ ?_⟩
  have hxD : x.1 ∈ D := Set.mem_iUnion₂.mpr ⟨S.1, hS_in_Fext, x.2⟩
  have h1 := hF_ext ⟨x.1, hxD⟩
  have h2 := htoE_eq S hS_in_Fext x.1 x.2
  have hnS : (hT_lvl S hS_in_Fext).choose = 0 := by
    obtain ⟨_, F_S, hFS_eq, hFS_card⟩ := (hT_lvl S hS_in_Fext).choose_spec.choose
    rw [Set.sdiff_self] at hFS_eq
    have hFS_emp : F_S = ∅ := Finset.coe_eq_empty.mp hFS_eq
    rw [← hFS_card, hFS_emp, Finset.card_empty]
  have h3 : (g_all S hS_in_Fext x : Y) = f x := by
    dsimp [g_all]
    generalize_proofs hn_pf hLvl_pf pf_lvl
    have hn0 : hn_pf.choose = 0 := hnS
    generalize hn_eq : hn_pf.choose = n at hLvl_pf pf_lvl hn0
    subst hn0
    dsimp [seq_lvl, g0]
  exact h1.trans (h2.trans h3)

/-- **Theorem `thm:main1` (`Unique.tex`, lines 371–377, 1532–1549)**:
For any range set `R` (in particular, any uncountable range set), any two $R$-petaloid ultrametric
spaces are isometric. -/
theorem exists_isometryEquiv_of_isPetaloid
    {R : Set ℝ} (hR : IsRangeSet R)
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (hX : IsPetaloid R X) (hY : IsPetaloid R Y) :
    Nonempty (X ≃ᵢ Y) := by
  obtain ⟨hX_ultra, _, ⟨PX⟩⟩ := isPetaloid_iff.mp hX
  obtain ⟨hY_ultra, _, ⟨PY⟩⟩ := isPetaloid_iff.mp hY
  have : IsUltrametricDist X := hX_ultra
  have : IsUltrametricDist Y := hY_ultra
  let S₀ : tenuousRangeSubsets R := ⟨{(0 : ℝ)}, singleton_zero_mem_tenuousRangeSubsets hR⟩
  have hSubX : Subsingleton ↑(PX.piece S₀) :=
    (PX.urysohn S₀).subsingleton_of_eq_singleton_zero
  have hSubY : Subsingleton ↑(PY.piece S₀) :=
    (PY.urysohn S₀).subsingleton_of_eq_singleton_zero
  have hNeX : Nonempty ↑(PX.piece S₀) := (PX.urysohn S₀).nonempty isRangeSet_singleton_zero
  have hNeY : Nonempty ↑(PY.piece S₀) := (PY.urysohn S₀).nonempty isRangeSet_singleton_zero
  let f₀ : ↑(PX.piece S₀) ≃ᵢ ↑(PY.piece S₀) :=
    { toFun := fun _ ↦ hNeY.some
      invFun := fun _ ↦ hNeX.some
      left_inv := fun x ↦ hSubX.elim _ x
      right_inv := fun y ↦ hSubY.elim _ y
      isometry_toFun := Isometry.of_dist_eq fun x₁ x₂ ↦ by
        rw [hSubX.elim x₁ x₂, dist_self, dist_self] }
  obtain ⟨F, -⟩ := exists_isometryEquiv_extension hR PX PY S₀ f₀
  exact ⟨F⟩

/-- **Theorem `thm:222` (`Unique.tex`, lines 488–496, 1555–1580)**:
For any range set `R` (in particular, any uncountable range set), every $R$-petaloid ultrametric
space is compactly ultrahomogeneous. -/
theorem isCompactlyUltrahomogeneous_of_isPetaloid
    {R : Set ℝ} (hR : IsRangeSet R)
    {X : Type*} [MetricSpace X] (hX : IsPetaloid R X) :
    IsCompactlyUltrahomogeneous X := by
  obtain ⟨hX_ultra, hX_rval, ⟨PX⟩⟩ := isPetaloid_iff.mp hX
  have : IsUltrametricDist X := hX_ultra
  rw [isCompactlyUltrahomogeneous_iff]
  intro A hA φ hφ
  have _ : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let K : Set X := A ∪ Set.range φ
  have hK_comp : IsCompact K := hA.union (isCompact_range hφ.continuous)
  obtain ⟨S, hKS⟩ := PX.exists_superset_of_totallyBounded hR hX_rval hK_comp.totallyBounded
  have hAS : A ⊆ PX.piece S := Set.subset_union_left.trans hKS
  have hφS : ∀ a : A, φ a ∈ PX.piece S := fun a ↦ hKS (Or.inr ⟨a, rfl⟩)
  let B_sub : Set ↑(PX.piece S) := { x : ↑(PX.piece S) | x.1 ∈ A }
  have hB_img : (Subtype.val : ↑(PX.piece S) → X) '' B_sub = A := by
    ext x
    simp only [Set.mem_image, B_sub, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hxA⟩ ↦ hxA, fun hxA ↦ ⟨hAS hxA, hxA⟩⟩
  have hB_comp : IsCompact B_sub :=
    Topology.IsInducing.subtypeVal.isCompact_iff.mpr (hB_img ▸ hA)
  let φS : B_sub → ↑(PX.piece S) := fun x ↦ ⟨φ ⟨x.1.1, x.2⟩, hφS ⟨x.1.1, x.2⟩⟩
  have hφS_iso : Isometry φS :=
    Isometry.of_dist_eq fun x y ↦ hφ.dist_eq ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
  have hS_hom : IsCompactlyUltrahomogeneous ↑(PX.piece S) :=
    (PX.urysohn S).isCompactlyUltrahomogeneous (ten_isRange' S)
  obtain ⟨fS, hfS_ext⟩ := isCompactlyUltrahomogeneous_iff.mp hS_hom B_sub hB_comp φS hφS_iso
  obtain ⟨F, hF_ext⟩ := exists_isometryEquiv_extension hR PX PX S fS
  refine ⟨F, fun a ↦ ?_⟩
  have haS : (⟨a.1, hAS a.2⟩ : ↑(PX.piece S)) ∈ B_sub := a.2
  have h1 := hF_ext ⟨a.1, hAS a.2⟩
  have h2 := congrArg Subtype.val (hfS_ext ⟨⟨a.1, hAS a.2⟩, haS⟩)
  exact h1.trans h2

/-- **Corollary of Theorem `thm:222`**: every $R$-petaloid ultrametric space is ultrahomogeneous. -/
theorem isUltrahomogeneous_of_isPetaloid
    {R : Set ℝ} (hR : IsRangeSet R)
    {X : Type*} [MetricSpace X] (hX : IsPetaloid R X) :
    IsUltrahomogeneous X :=
  (isCompactlyUltrahomogeneous_of_isPetaloid hR hX).isUltrahomogeneous

end Papers.arxiv_2302_00306

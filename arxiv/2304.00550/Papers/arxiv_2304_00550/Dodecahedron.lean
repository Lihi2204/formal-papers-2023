module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil A. Ilyukhin,
   "The Fermat-Torricelli problem in normed spaces", arXiv:2304.00550 (v1),
   https://arxiv.org/abs/2304.00550. Original paper copyright (c) 2023 Daniil A. Ilyukhin,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2304_00550.DodecahedronFaces
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Segment Rigidity for Three Points in the Regular Dodecahedron Norm

Formalization of the second part of the regular dodecahedron proposition in Section 4 of
Daniil A. Ilyukhin, "The Fermat--Torricelli problem in normed spaces" (`arXiv:2304.00550v1`),
under standard Lean axioms:

* **Active signed normals (`activeNormals`, `eqSubspace`)**: classification of unit-sphere faces
  of `DodecahedronSpace` by the set of facet normals achieving `1` on the face, proving that
  any face with at least three active normals has linear span of dimension at most `1`, and any
  face with a single active normal has a unique supporting unit functional.
* **Segment rigidity for three points
  (`isNondegenerateSegment_of_not_subsingleton_fermatTorricelli_dodecahedron_three`,
  `isNondegenerateSegment_fermatTorricelliFinset_of_not_subsingleton_dodecahedron_three`)**:
  showing that every consistent three-face family in `DodecahedronSpace` has face-span
  intersection of dimension at most `1`, and therefore every non-unique three-point
  Fermat--Torricelli locus is a non-degenerate segment.
-/

public section

namespace Papers.arxiv_2304_00550

open NormedSpace

section SegmentRigidityThree

/-! #### Active signed normals and classification of unit-sphere faces -/

private noncomputable def activeNormals (G : Set DodecahedronSpace) : Finset SignedNormal := by
  classical
  exact Finset.univ.filter fun e ↦ ∀ x ∈ G, signedNormal e x = 1

private lemma mem_activeNormals_iff {G : Set DodecahedronSpace} {e : SignedNormal} :
    e ∈ activeNormals G ↔ ∀ x ∈ G, signedNormal e x = 1 := by
  classical
  simp [activeNormals]

private lemma activeNormals_nonempty {G : Set DodecahedronSpace}
    (hG : IsUnitSphereFace DodecahedronSpace G) : (activeNormals G).Nonempty := by
  obtain ⟨u, hu_int⟩ := hG.nonempty.intrinsicInterior hG.convex
  have huG : u ∈ G := intrinsicInterior_subset hu_int
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (hG.subset_sphere huG)
  obtain ⟨e, heu⟩ := exists_signedNormal_eq_one_of_norm_eq_one hu_norm
  refine ⟨e, mem_activeNormals_iff.mpr fun y hyG ↦ ?_⟩
  rcases eq_or_ne y u with rfl | hyu
  · exact heu
  · have hdir : (-1 : ℝ) • (y - u) ∈ (affineSpan ℝ G).direction := by
      rw [direction_affineSpan]
      exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hyG huG)
    have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hu_int hdir
    obtain ⟨t, htG, ht_pos⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
    set z : DodecahedronSpace := u + t • ((-1 : ℝ) • (y - u))
    have hz_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp (hG.subset_sphere htG)
    have hy_norm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp (hG.subset_sphere hyG)
    have hze : signedNormal e z ≤ 1 := (signedNormal_le_norm e z).trans_eq hz_norm
    have hye : signedNormal e y ≤ 1 := (signedNormal_le_norm e y).trans_eq hy_norm
    have hcomb : z + t • y = (1 + t) • u := by dsimp [z]; module
    have hval := congrArg (signedNormalDual e) hcomb
    simp only [map_add, map_smul, smul_eq_mul, signedNormalDual_apply, heu, mul_one] at hval
    nlinarith

private lemma antipode_notMem_activeNormals {G : Set DodecahedronSpace}
    (hG : IsUnitSphereFace DodecahedronSpace G) {e : SignedNormal}
    (he : e ∈ activeNormals G) : antipode e ∉ activeNormals G := by
  intro hant
  obtain ⟨u, hu⟩ := hG.nonempty
  have h1 := mem_activeNormals_iff.mp he u hu
  have h2 := mem_activeNormals_iff.mp hant u hu
  rw [signedNormal_antipode, h1] at h2
  linarith

private lemma ne_fst_of_activeNormals_eq_pair {G : Set DodecahedronSpace}
    (hG : IsUnitSphereFace DodecahedronSpace G) {e₁ e₂ : SignedNormal}
    (hne : e₁ ≠ e₂) (hS : activeNormals G = {e₁, e₂}) : e₁.1 ≠ e₂.1 := by
  intro hk
  apply antipode_notMem_activeNormals hG (hS ▸ Finset.mem_insert_self e₁ {e₂})
  have : antipode e₁ = e₂ := by
    rcases e₁ with ⟨k₁, s₁⟩; rcases e₂ with ⟨k₂, s₂⟩; dsimp at hk; subst hk
    rw [antipode_def]; cases s₁ <;> cases s₂ <;> simp at hne ⊢
  rw [this, hS]; simp

private lemma evalPhi_signedNormalCoeff_eq (e : SignedNormal) (c : Fin 3) :
    evalPhi (signedNormalCoeff e c) = signVal e.2 * evalPhi (normalCoeff e.1 c) := by
  rw [signedNormalCoeff_def, signVal_def]
  cases e.2 <;> simp [evalPhi_neg]

private lemma signedNormal_true_eq (k : Fin 6) (x : DodecahedronSpace) :
    signedNormal (k, true) x = dodecahedronNormal k x := by
  rw [signedNormal_eq_sum_evalPhi]
  simp only [evalPhi_signedNormalCoeff_eq]
  rw [signVal_def]
  simp only [↓reduceIte, one_mul]
  fin_cases k <;>
    simp [dodecahedronNormal_zero, dodecahedronNormal_one, dodecahedronNormal_two,
      dodecahedronNormal_three, dodecahedronNormal_four, dodecahedronNormal_five,
      normalCoeff_def, evalPhi_def]
  ring

private lemma signedNormal_false_eq (k : Fin 6) (x : DodecahedronSpace) :
    signedNormal (k, false) x = -dodecahedronNormal k x := by
  rw [← signedNormal_true_eq, ← signedNormal_antipode (k, true) x, antipode_def]
  rfl

private lemma notOppositeSameBlock_false_cases :
    ∀ e₁ e₂ : SignedNormal, e₁.1 ≠ e₂.1 → notOppositeSameBlock e₁ e₂ = false →
      (e₁ = (0, true) ∧ e₂ = (1, false)) ∨ (e₁ = (0, false) ∧ e₂ = (1, true)) ∨
      (e₁ = (1, true) ∧ e₂ = (0, false)) ∨ (e₁ = (1, false) ∧ e₂ = (0, true)) ∨
      (e₁ = (2, true) ∧ e₂ = (3, false)) ∨ (e₁ = (2, false) ∧ e₂ = (3, true)) ∨
      (e₁ = (3, true) ∧ e₂ = (2, false)) ∨ (e₁ = (3, false) ∧ e₂ = (2, true)) ∨
      (e₁ = (4, true) ∧ e₂ = (5, false)) ∨ (e₁ = (4, false) ∧ e₂ = (5, true)) ∨
      (e₁ = (5, true) ∧ e₂ = (4, false)) ∨ (e₁ = (5, false) ∧ e₂ = (4, true)) := by
  intro e₁ e₂ h12 hnb
  rcases e₁ with ⟨k₁, s₁⟩; rcases e₂ with ⟨k₂, s₂⟩
  fin_cases k₁ <;> fin_cases k₂ <;> cases s₁ <;> cases s₂ <;>
    simp_all [notOppositeSameBlock_def]

private lemma notOppositeSameBlock_of_mem_activeNormals {G : Set DodecahedronSpace}
    (hG : IsUnitSphereFace DodecahedronSpace G) {e₁ e₂ : SignedNormal}
    (he₁ : e₁ ∈ activeNormals G) (he₂ : e₂ ∈ activeNormals G) :
    notOppositeSameBlock e₁ e₂ = true := by
  rcases hnb : notOppositeSameBlock e₁ e₂ with _ | _
  · exfalso
    have h12 : e₁.1 ≠ e₂.1 := by
      intro hk
      rcases e₁ with ⟨k₁, s₁⟩; rcases e₂ with ⟨k₂, s₂⟩; dsimp at hk; subst hk
      cases s₁ <;> cases s₂ <;> simp [notOppositeSameBlock_def] at hnb
      · exact antipode_notMem_activeNormals hG he₁ (by simpa [antipode_def] using he₂)
      · exact antipode_notMem_activeNormals hG he₁ (by simpa [antipode_def] using he₂)
    obtain ⟨u, huG⟩ := hG.nonempty
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (hG.subset_sphere huG)
    have h1 := mem_activeNormals_iff.mp he₁ u huG
    have h2 := mem_activeNormals_iff.mp he₂ u huG
    have hbnd : ∀ k : Fin 6, |dodecahedronNormal k u| ≤ 1 :=
      norm_dodecahedronSpace_le_one_iff.mp hu_norm.le
    have hphi : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
    have h0' := abs_le.mp (hbnd 0); have h1' := abs_le.mp (hbnd 1)
    have h2' := abs_le.mp (hbnd 2); have h3' := abs_le.mp (hbnd 3)
    have h4' := abs_le.mp (hbnd 4); have h5' := abs_le.mp (hbnd 5)
    simp only [dodecahedronNormal_zero, dodecahedronNormal_one, dodecahedronNormal_two,
      dodecahedronNormal_three, dodecahedronNormal_four, dodecahedronNormal_five]
      at h0' h1' h2' h3' h4' h5'
    rcases notOppositeSameBlock_false_cases e₁ e₂ h12 hnb with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [signedNormal_true_eq, signedNormal_false_eq,
        dodecahedronNormal_zero, dodecahedronNormal_one,
        dodecahedronNormal_two, dodecahedronNormal_three,
        dodecahedronNormal_four, dodecahedronNormal_five] at h1 h2 <;>
      nlinarith
  · rfl

private lemma dotZPhi_eq_zero_one_of_activeNormals_eq_pair {G : Set DodecahedronSpace}
    (hG : IsUnitSphereFace DodecahedronSpace G) {e₁ e₂ : SignedNormal}
    (hne : e₁ ≠ e₂) (hS : activeNormals G = {e₁, e₂}) :
    dotZPhi e₁ e₂ = (0, 1) := by
  have hk := ne_fst_of_activeNormals_eq_pair hG hne hS
  have he₁ : e₁ ∈ activeNormals G := hS ▸ Finset.mem_insert_self _ _
  have he₂ : e₂ ∈ activeNormals G := hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hnb := notOppositeSameBlock_of_mem_activeNormals hG he₁ he₂
  rcases dotZPhi_eq_zero_one_or_witness e₁ e₂ hk hnb with hdot | hw
  · exact hdot
  · exfalso
    obtain ⟨e₃, e₄, h41, h42, hid⟩ := exists_witness_of_hasWitnessPair hw
    have hphi : 0 < Real.goldenRatio := Real.goldenRatio_pos
    have he₄_act : e₄ ∈ activeNormals G := by
      refine mem_activeNormals_iff.mpr fun u huG ↦ ?_
      have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (hG.subset_sphere huG)
      have h1 := mem_activeNormals_iff.mp he₁ u huG
      have h2 := mem_activeNormals_iff.mp he₂ u huG
      have h3_ge : -1 ≤ signedNormal e₃ u := by
        have := (signedNormal_le_norm (antipode e₃) u).trans_eq hu_norm
        rw [signedNormal_antipode] at this; linarith
      have h4_le : signedNormal e₄ u ≤ 1 := (signedNormal_le_norm e₄ u).trans_eq hu_norm
      have heq := hid u
      rw [h1, h2] at heq
      nlinarith
    rw [hS, Finset.mem_insert, Finset.mem_singleton] at he₄_act
    rcases he₄_act with rfl | rfl
    · exact h41 rfl
    · exact h42 rfl

private noncomputable def eqSubspace (S : Finset SignedNormal) : Submodule ℝ DodecahedronSpace where
  carrier := {x | ∀ e₁ ∈ S, ∀ e₂ ∈ S, signedNormal e₁ x = signedNormal e₂ x}
  add_mem' {x y} hx hy e₁ he₁ e₂ he₂ := by
    have h1 : signedNormal e₁ (x + y) = signedNormal e₁ x + signedNormal e₁ y := by
      rw [← signedNormalDual_apply, map_add, signedNormalDual_apply, signedNormalDual_apply]
    have h2 : signedNormal e₂ (x + y) = signedNormal e₂ x + signedNormal e₂ y := by
      rw [← signedNormalDual_apply, map_add, signedNormalDual_apply, signedNormalDual_apply]
    rw [h1, h2, hx e₁ he₁ e₂ he₂, hy e₁ he₁ e₂ he₂]
  zero_mem' e₁ _ e₂ _ := by simp [← signedNormalDual_apply]
  smul_mem' r {x} hx e₁ he₁ e₂ he₂ := by
    have h1 : signedNormal e₁ (r • x) = r * signedNormal e₁ x := by
      rw [← signedNormalDual_apply, map_smul, smul_eq_mul, signedNormalDual_apply]
    have h2 : signedNormal e₂ (r • x) = r * signedNormal e₂ x := by
      rw [← signedNormalDual_apply, map_smul, smul_eq_mul, signedNormalDual_apply]
    rw [h1, h2, hx e₁ he₁ e₂ he₂]

private lemma span_le_eqSubspace_activeNormals (G : Set DodecahedronSpace) :
    Submodule.span ℝ G ≤ eqSubspace (activeNormals G) := by
  refine Submodule.span_le.mpr fun x hx e₁ he₁ e₂ he₂ ↦ ?_
  rw [mem_activeNormals_iff.mp he₁ x hx, mem_activeNormals_iff.mp he₂ x hx]

private lemma finrank_eqSubspace_le_one_of_three_le_card {S : Finset SignedNormal}
    (hcard : 3 ≤ S.card) (hant : ∀ e ∈ S, antipode e ∉ S) :
    Module.finrank ℝ (eqSubspace S) ≤ 1 := by
  obtain ⟨e₁, he₁, e₂, he₂, e₃, he₃, h12, h13, h23⟩ :=
    Finset.two_lt_card.mp (by omega : 2 < S.card)
  have hk12 : e₁.1 ≠ e₂.1 := fun hk ↦ by
    apply hant e₁ he₁
    have : antipode e₁ = e₂ := by
      rcases e₁ with ⟨k₁, b₁⟩; rcases e₂ with ⟨k₂, b₂⟩; dsimp at hk; subst hk
      rw [antipode_def]; cases b₁ <;> cases b₂ <;> simp at h12 ⊢
    rwa [this]
  have hk13 : e₁.1 ≠ e₃.1 := fun hk ↦ by
    apply hant e₁ he₁
    have : antipode e₁ = e₃ := by
      rcases e₁ with ⟨k₁, b₁⟩; rcases e₃ with ⟨k₃, b₃⟩; dsimp at hk; subst hk
      rw [antipode_def]; cases b₁ <;> cases b₃ <;> simp at h13 ⊢
    rwa [this]
  have hk23 : e₂.1 ≠ e₃.1 := fun hk ↦ by
    apply hant e₂ he₂
    have : antipode e₂ = e₃ := by
      rcases e₂ with ⟨k₂, b₂⟩; rcases e₃ with ⟨k₃, b₃⟩; dsimp at hk; subst hk
      rw [antipode_def]; cases b₂ <;> cases b₃ <;> simp at h23 ⊢
    rwa [this]
  let a₁ := evalPhi (signedNormalCoeff e₁ 0) - evalPhi (signedNormalCoeff e₂ 0)
  let b₁ := evalPhi (signedNormalCoeff e₁ 1) - evalPhi (signedNormalCoeff e₂ 1)
  let c₁ := evalPhi (signedNormalCoeff e₁ 2) - evalPhi (signedNormalCoeff e₂ 2)
  let a₂ := evalPhi (signedNormalCoeff e₁ 0) - evalPhi (signedNormalCoeff e₃ 0)
  let b₂ := evalPhi (signedNormalCoeff e₁ 1) - evalPhi (signedNormalCoeff e₃ 1)
  let c₂ := evalPhi (signedNormalCoeff e₁ 2) - evalPhi (signedNormalCoeff e₃ 2)
  let v₀ := b₁ * c₂ - c₁ * b₂
  let v₁ := c₁ * a₂ - a₁ * c₂
  let v₂ := a₁ * b₂ - b₁ * a₂
  let v : DodecahedronSpace := ⟨![v₀, v₁, v₂]⟩
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hv0_0 : v₀ = 0 := by
      simpa [v] using congrArg (fun x : DodecahedronSpace ↦ x.toVec 0) hv0
    have hv0_1 : v₁ = 0 := by
      simpa [v] using congrArg (fun x : DodecahedronSpace ↦ x.toVec 1) hv0
    have hv0_2 : v₂ = 0 := by
      simpa [v] using congrArg (fun x : DodecahedronSpace ↦ x.toVec 2) hv0
    have hdet := det3Real_ne_zero hk12 hk13 hk23
    have hdot : v₀ * evalPhi (signedNormalCoeff e₁ 0) +
        v₁ * evalPhi (signedNormalCoeff e₁ 1) +
        v₂ * evalPhi (signedNormalCoeff e₁ 2) = 0 := by
      rw [hv0_0, hv0_1, hv0_2]; ring
    have hdot_eq : v₀ * evalPhi (signedNormalCoeff e₁ 0) +
        v₁ * evalPhi (signedNormalCoeff e₁ 1) +
        v₂ * evalPhi (signedNormalCoeff e₁ 2) =
        signVal e₁.2 * signVal e₂.2 * signVal e₃.2 * det3Real e₁.1 e₂.1 e₃.1 := by
      rw [det3Real_def]
      simp only [v₀, v₁, v₂, a₁, b₁, c₁, a₂, b₂, c₂, evalPhi_signedNormalCoeff_eq]
      ring
    rw [hdot_eq] at hdot
    have hs123 : signVal e₁.2 * signVal e₂.2 * signVal e₃.2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (signVal_ne_zero _) (signVal_ne_zero _)) (signVal_ne_zero _)
    exact hdet ((mul_eq_zero.mp hdot).resolve_left hs123)
  have hle_span : eqSubspace S ≤ ℝ ∙ v := by
    intro x hx
    have h12x : a₁ * x.toVec 0 + b₁ * x.toVec 1 + c₁ * x.toVec 2 = 0 := by
      have h := hx e₁ he₁ e₂ he₂
      simp only [signedNormal_eq_sum_evalPhi] at h
      dsimp [a₁, b₁, c₁]; linarith
    have h13x : a₂ * x.toVec 0 + b₂ * x.toVec 1 + c₂ * x.toVec 2 = 0 := by
      have h := hx e₁ he₁ e₃ he₃
      simp only [signedNormal_eq_sum_evalPhi] at h
      dsimp [a₂, b₂, c₂]; linarith
    have hcross01 : v₀ * x.toVec 1 = v₁ * x.toVec 0 := by
      dsimp [v₀, v₁]; linear_combination c₂ * h12x - c₁ * h13x
    have hcross02 : v₀ * x.toVec 2 = v₂ * x.toVec 0 := by
      dsimp [v₀, v₂]; linear_combination (-b₂) * h12x + b₁ * h13x
    have hcross12 : v₁ * x.toVec 2 = v₂ * x.toVec 1 := by
      dsimp [v₁, v₂]; linear_combination a₂ * h12x - a₁ * h13x
    have hmk : ∀ r : ℝ, r * v₀ = x.toVec 0 → r * v₁ = x.toVec 1 → r * v₂ = x.toVec 2 →
        r • v = x := by
      intro r h0 h1 h2; ext j
      fin_cases j
      · simpa [v] using h0
      · simpa [v] using h1
      · simpa [v] using h2
    rw [Submodule.mem_span_singleton]
    by_cases hv0 : v₀ ≠ 0
    · exact ⟨x.toVec 0 / v₀, hmk _ (div_mul_cancel₀ _ hv0)
        (by rw [div_mul_eq_mul_div, mul_comm (x.toVec 0) v₁, ← hcross01,
          mul_div_cancel_left₀ _ hv0])
        (by rw [div_mul_eq_mul_div, mul_comm (x.toVec 0) v₂, ← hcross02,
          mul_div_cancel_left₀ _ hv0])⟩
    · by_cases hv1 : v₁ ≠ 0
      · exact ⟨x.toVec 1 / v₁, hmk _
          (by rw [div_mul_eq_mul_div, mul_comm (x.toVec 1) v₀, hcross01,
            mul_div_cancel_left₀ _ hv1])
          (div_mul_cancel₀ _ hv1)
          (by rw [div_mul_eq_mul_div, mul_comm (x.toVec 1) v₂, ← hcross12,
            mul_div_cancel_left₀ _ hv1])⟩
      · have hv2 : v₂ ≠ 0 := by
          intro h2; apply hv_ne; ext j
          fin_cases j
          · simpa [v] using not_not.mp hv0
          · simpa [v] using not_not.mp hv1
          · simpa [v] using h2
        exact ⟨x.toVec 2 / v₂, hmk _
          (by rw [div_mul_eq_mul_div, mul_comm (x.toVec 2) v₀, hcross02,
            mul_div_cancel_left₀ _ hv2])
          (by rw [div_mul_eq_mul_div, mul_comm (x.toVec 2) v₁, hcross12,
            mul_div_cancel_left₀ _ hv2])
          (div_mul_cancel₀ _ hv2)⟩
  exact (Submodule.finrank_mono hle_span).trans (finrank_span_singleton hv_ne).le

private lemma eq_signedNormalDual_of_activeNormals_eq_singleton
    {G : Set DodecahedronSpace} (hG : IsUnitSphereFace DodecahedronSpace G)
    {ψ : StrongDual ℝ DodecahedronSpace} (hψ : ‖ψ‖ = 1)
    (hG_eq : G = Metric.sphere 0 1 ∩ {x | ψ x = 1})
    {e : SignedNormal} (hS : activeNormals G = {e}) :
    ψ = signedNormalDual e := by
  let rest : Finset SignedNormal := Finset.univ.erase e
  have hrest_card : rest.card = 11 := by simp [rest]
  have hnot_mem : ∀ e' ∈ rest, ∃ x ∈ G, signedNormal e' x < 1 := by
    intro e' he'
    have hne : e' ≠ e := (Finset.mem_erase.mp he').1
    have hnot_act : e' ∉ activeNormals G := by rw [hS, Finset.mem_singleton]; exact hne
    rw [mem_activeNormals_iff] at hnot_act; push Not at hnot_act
    obtain ⟨x, hxG, hxne⟩ := hnot_act
    have hxle : signedNormal e' x ≤ 1 :=
      (signedNormal_le_norm e' x).trans_eq (mem_sphere_zero_iff_norm.mp (hG.subset_sphere hxG))
    exact ⟨x, hxG, lt_of_le_of_ne hxle hxne⟩
  choose xw hxwG hxwlt using hnot_mem
  obtain ⟨u₀, hu₀G, hu₀_strict⟩ :
      ∃ u₀ ∈ G, ∀ e' : SignedNormal, e' ≠ e → signedNormal e' u₀ < 1 := by
    refine ⟨(1 / 11 : ℝ) • ∑ e' ∈ rest.attach, xw e'.1 e'.2, ?_, ?_⟩
    · have hsum : ∑ e' ∈ rest.attach, (1 / 11 : ℝ) = 1 := by simp [Finset.card_attach, hrest_card]
      simpa [Finset.smul_sum, one_div] using
        hG.convex.sum_mem (t := rest.attach) (w := fun _ ↦ (1 / 11 : ℝ))
          (z := fun e' ↦ xw e'.1 e'.2) (fun _ _ ↦ by norm_num) hsum (fun e' _ ↦ hxwG e'.1 e'.2)
    · intro e' he'
      have he'_mem : e' ∈ rest := Finset.mem_erase.mpr ⟨he', Finset.mem_univ e'⟩
      have hsum_lt : ∑ f ∈ rest.attach, signedNormal e' (xw f.1 f.2) <
          ∑ _f ∈ rest.attach, (1 : ℝ) :=
        Finset.sum_lt_sum (fun f _ ↦ (signedNormal_le_norm e' _).trans_eq
            (mem_sphere_zero_iff_norm.mp (hG.subset_sphere (hxwG f.1 f.2))))
          ⟨⟨e', he'_mem⟩, Finset.mem_attach _ _, hxwlt e' he'_mem⟩
      have hsum1 : ∑ _f ∈ rest.attach, (1 : ℝ) = 11 := by simp [Finset.card_attach, hrest_card]
      have hval : signedNormal e' ((1 / 11 : ℝ) • ∑ f ∈ rest.attach, xw f.1 f.2) =
          (1 / 11 : ℝ) * ∑ f ∈ rest.attach, signedNormal e' (xw f.1 f.2) := by
        simp only [← signedNormalDual_apply, map_smul, map_sum, smul_eq_mul]
      rw [hval]; linarith
  have hu₀_e : signedNormal e u₀ = 1 :=
    mem_activeNormals_iff.mp (hS ▸ Finset.mem_singleton_self e) u₀ hu₀G
  have hu₀_ψ : ψ u₀ = 1 := by rw [hG_eq] at hu₀G; exact hu₀G.2
  have hψ_ker : ∀ w : DodecahedronSpace, signedNormal e w = 0 → ψ w = 0 := by
    intro w hw
    let M : ℝ := ∑ e' ∈ rest, |signedNormal e' w| / (1 - signedNormal e' u₀)
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun e' he' ↦
      div_nonneg (abs_nonneg _) (sub_nonneg.mpr (hu₀_strict e' (Finset.mem_erase.mp he').1).le)
    let δ : ℝ := 1 / (1 + M)
    have hδ_pos : 0 < δ := by positivity
    have hbound : ∀ e' : SignedNormal, e' ≠ e →
        δ * |signedNormal e' w| ≤ 1 - signedNormal e' u₀ := by
      intro e' he'
      have he'_mem : e' ∈ rest := Finset.mem_erase.mpr ⟨he', Finset.mem_univ e'⟩
      have hgap : 0 < 1 - signedNormal e' u₀ := sub_pos.mpr (hu₀_strict e' he')
      have hleM : |signedNormal e' w| / (1 - signedNormal e' u₀) ≤ M :=
        Finset.single_le_sum (f := fun f ↦ |signedNormal f w| / (1 - signedNormal f u₀))
          (fun f hf ↦ div_nonneg (abs_nonneg _)
            (sub_nonneg.mpr (hu₀_strict f (Finset.mem_erase.mp hf).1).le)) he'_mem
      have h1 : |signedNormal e' w| ≤ (1 + M) * (1 - signedNormal e' u₀) := by
        have := (div_le_iff₀ hgap).mp hleM; nlinarith
      dsimp [δ]; rw [one_div, inv_mul_le_iff₀ (by linarith)]; linarith
    have hnorm_pm : ∀ s : ℝ, |s| = 1 → ‖u₀ + (s * δ) • w‖ ≤ 1 := by
      intro s hs
      rw [norm_dodecahedronSpace_le_one_iff]; intro k
      have hstep : ∀ b : Bool, signedNormal (k, b) (u₀ + (s * δ) • w) ≤ 1 := by
        intro b
        rw [← signedNormalDual_apply, map_add, map_smul, smul_eq_mul,
          signedNormalDual_apply, signedNormalDual_apply]
        by_cases hkb : (k, b) = e
        · rw [hkb, hu₀_e, hw, mul_zero, add_zero]
        · have habs : (s * δ) * signedNormal (k, b) w ≤ δ * |signedNormal (k, b) w| := by
            calc (s * δ) * signedNormal (k, b) w
                ≤ |(s * δ) * signedNormal (k, b) w| := le_abs_self _
              _ = |s| * |δ| * |signedNormal (k, b) w| := by rw [abs_mul, abs_mul]
              _ = δ * |signedNormal (k, b) w| := by rw [hs, one_mul, abs_of_pos hδ_pos]
          linarith [hbound (k, b) hkb]
      have hpos : dodecahedronNormal k (u₀ + (s * δ) • w) ≤ 1 := by
        rw [← signedNormal_true_eq]; exact hstep true
      have hneg : -dodecahedronNormal k (u₀ + (s * δ) • w) ≤ 1 := by
        rw [← signedNormal_false_eq]; exact hstep false
      exact abs_le.mpr ⟨by linarith, hpos⟩
    have h1 : ψ (u₀ + δ • w) ≤ 1 :=
      (le_abs_self _).trans ((ψ.le_opNorm (u₀ + δ • w)).trans
        (by rw [hψ, one_mul]; simpa using hnorm_pm 1 (by norm_num)))
    have h2 : ψ (u₀ - δ • w) ≤ 1 :=
      (le_abs_self _).trans ((ψ.le_opNorm (u₀ - δ • w)).trans
        (by rw [hψ, one_mul]; simpa [sub_eq_add_neg, neg_smul] using hnorm_pm (-1) (by norm_num)))
    rw [map_add, map_smul, smul_eq_mul, hu₀_ψ] at h1
    rw [map_sub, map_smul, smul_eq_mul, hu₀_ψ] at h2
    exact (mul_eq_zero.mp (by linarith : δ * ψ w = 0)).resolve_left hδ_pos.ne'
  ext x
  have hw : signedNormal e (x - (signedNormal e x) • u₀) = 0 := by
    rw [← signedNormalDual_apply, map_sub, map_smul, smul_eq_mul,
      signedNormalDual_apply, signedNormalDual_apply, hu₀_e, mul_one, sub_self]
  have h0 := hψ_ker _ hw
  rw [map_sub, map_smul, smul_eq_mul, hu₀_ψ, mul_one, sub_eq_zero] at h0
  rw [h0, signedNormalDual_apply]

/-! #### Main segment rigidity proof for three-face consistent families -/

private lemma sum_three_eq_zero_of_ne {M : Type*} [AddCommGroup M] {φ : Fin 3 → M}
    (hsum : ∑ i, φ i = 0) {i₀ i₁ : Fin 3} (hij : i₀ ≠ i₁) :
    ∃ i₂ : Fin 3, i₂ ≠ i₀ ∧ i₂ ≠ i₁ ∧ φ i₀ + φ i₁ + φ i₂ = 0 := by
  have h : φ 0 + φ 1 + φ 2 = 0 := by simpa [Fin.sum_univ_three] using hsum
  fin_cases i₀ <;> fin_cases i₁
  · exact absurd rfl hij
  · exact ⟨2, by simp, by simp, h⟩
  · exact ⟨1, by simp, by simp, by simp only [Fin.zero_eta, Fin.reduceFinMk]; rw [← h]; abel⟩
  · exact ⟨2, by simp, by simp, by simp only [Fin.zero_eta, Fin.mk_one]; rw [← h]; abel⟩
  · exact absurd rfl hij
  · exact ⟨0, by simp, by simp, by simp only [Fin.mk_one, Fin.reduceFinMk]; rw [← h]; abel⟩
  · exact ⟨1, by simp, by simp, by simp only [Fin.zero_eta, Fin.reduceFinMk]; rw [← h]; abel⟩
  · exact ⟨0, by simp, by simp, by simp only [Fin.mk_one, Fin.reduceFinMk]; rw [← h]; abel⟩
  · exact absurd rfl hij

private lemma finrank_iInf_span_le_one_of_isConsistentFaceFamily_dodecahedron_three
    (F : Fin 3 → Set DodecahedronSpace) (hF : IsConsistentFaceFamily F) :
    Module.finrank ℝ ↥(⨅ i, Submodule.span ℝ (F i)) ≤ 1 := by
  by_contra hnot; push Not at hnot
  have hP_ge2 : 2 ≤ Module.finrank ℝ ↥(⨅ i, Submodule.span ℝ (F i)) := hnot
  obtain ⟨hfaces, φ, hφ, hsum⟩ := isConsistentFaceFamily_iff.mp hF
  set P : Submodule ℝ DodecahedronSpace := ⨅ i, Submodule.span ℝ (F i)
  have hspan_ge2 : ∀ i : Fin 3, 2 ≤ Module.finrank ℝ (Submodule.span ℝ (F i)) := fun i ↦
    hP_ge2.trans (Submodule.finrank_mono (iInf_le _ i))
  have hcard_cases : ∀ i : Fin 3,
      (activeNormals (F i)).card = 1 ∨ (activeNormals (F i)).card = 2 := by
    intro i
    have hpos : 1 ≤ (activeNormals (F i)).card :=
      Finset.one_le_card.mpr (activeNormals_nonempty (hfaces i))
    have hle : (activeNormals (F i)).card ≤ 2 := by
      by_contra hgt; push Not at hgt
      have hle1 := finrank_eqSubspace_le_one_of_three_le_card hgt
        (fun _ he ↦ antipode_notMem_activeNormals (hfaces i) he)
      linarith [(Submodule.finrank_mono (span_le_eqSubspace_activeNormals (F i))).trans hle1,
        hspan_ge2 i]
    omega
  have hfacet_unique : ∀ i₀ i₁ : Fin 3, i₀ ≠ i₁ →
      (activeNormals (F i₀)).card = 1 → (activeNormals (F i₁)).card ≠ 1 := by
    intro i₀ i₁ hij hc0 hc1
    obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hc0
    obtain ⟨e₁, he₁⟩ := Finset.card_eq_one.mp hc1
    have hφ₀ := eq_signedNormalDual_of_activeNormals_eq_singleton
      (hfaces i₀) (hφ i₀).1 (hφ i₀).2 he₀
    have hφ₁ := eq_signedNormalDual_of_activeNormals_eq_singleton
      (hfaces i₁) (hφ i₁).1 (hφ i₁).2 he₁
    obtain ⟨i₂, -, -, hsum_idx⟩ := sum_three_eq_zero_of_ne hsum hij
    have hφ₂ : φ i₂ = -(signedNormalDual e₀ + signedNormalDual e₁) := by
      rw [← hφ₀, ← hφ₁]
      exact eq_neg_of_add_eq_zero_right (by simpa [add_assoc] using hsum_idx)
    have hnorm₂ : ‖φ i₂‖ = 1 := (hφ i₂).1
    by_cases hk : e₀.1 = e₁.1
    · rcases e₀ with ⟨k₀, b₀⟩; rcases e₁ with ⟨k₁, b₁⟩; dsimp at hk; subst hk
      by_cases hb : b₀ = b₁
      · subst hb
        obtain ⟨u, hu0⟩ := (hfaces i₀).nonempty
        have hu1 : u ∈ F i₁ := by
          rw [(hφ i₁).2]; refine ⟨(hfaces i₀).subset_sphere hu0, ?_⟩
          rw [(hφ i₀).2] at hu0; rw [hφ₁, ← hφ₀]; exact hu0.2
        exact Set.disjoint_left.mp
          (pairwise_disjoint_of_isConsistentFaceFamily_fin_three hF hij) hu0 hu1
      · have h0 : signedNormalDual (k₀, b₀) + signedNormalDual (k₀, b₁) = 0 := by
          cases b₀ <;> cases b₁ <;> first | exact absurd rfl hb |
            (ext x; simp only [add_apply, zero_apply,
              signedNormalDual_apply, signedNormal_false_eq, signedNormal_true_eq]; ring)
        rw [hφ₂, h0, neg_zero, norm_zero] at hnorm₂
        exact zero_ne_one hnorm₂
    · have hgt1 := one_lt_opNorm_signedNormalDual_add hk
      rw [hφ₂, norm_neg] at hnorm₂; linarith
  have hspan_le_ker_pair : ∀ (r : Fin 3) (c₁ c₂ : SignedNormal),
      activeNormals (F r) = {c₁, c₂} →
      Submodule.span ℝ (F r) ≤
        LinearMap.ker (signedNormalDual c₁ - signedNormalDual c₂).toLinearMap := by
    intro r c₁ c₂ hSr
    refine (span_le_eqSubspace_activeNormals (F r)).trans fun x hx ↦ ?_
    rw [LinearMap.mem_ker]
    have hsub : (signedNormalDual c₁ - signedNormalDual c₂).toLinearMap x =
        signedNormal c₁ x - signedNormal c₂ x := by
      simp [signedNormalDual_apply]
    rw [hsub, sub_eq_zero]
    exact hx c₁ (hSr ▸ Finset.mem_insert_self _ _) c₂
      (hSr ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hP_eq_span_of_card_two : ∀ r : Fin 3, (activeNormals (F r)).card = 2 →
      P = Submodule.span ℝ (F r) := by
    intro r hcr
    obtain ⟨c₁, c₂, hc12, hSr⟩ := Finset.card_eq_two.mp hcr
    have hkc := ne_fst_of_activeNormals_eq_pair (hfaces r) hc12 hSr
    exact Submodule.eq_of_le_of_finrank_eq (iInf_le _ r)
      (le_antisymm (Submodule.finrank_mono (iInf_le _ r))
        (((Submodule.finrank_mono (hspan_le_ker_pair r c₁ c₂ hSr)).trans_eq
          (finrank_ker_signedNormal_diff hkc)).trans hP_ge2))
  obtain ⟨i₀, i₁, i₂, hi01, _, _, hc0, hc1, hsum_all⟩ :
      ∃ i₀ i₁ i₂ : Fin 3, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧
        (activeNormals (F i₀)).card = 2 ∧ (activeNormals (F i₁)).card = 2 ∧
        φ i₀ + φ i₁ + φ i₂ = 0 := by
    have h : φ 0 + φ 1 + φ 2 = 0 := by simpa [Fin.sum_univ_three] using hsum
    rcases hcard_cases 0 with h0 | h0 <;> rcases hcard_cases 1 with h1 | h1 <;>
      rcases hcard_cases 2 with h2 | h2
    · exact absurd h1 (hfacet_unique 0 1 (by decide) h0)
    · exact absurd h1 (hfacet_unique 0 1 (by decide) h0)
    · exact absurd h2 (hfacet_unique 0 2 (by decide) h0)
    · exact ⟨1, 2, 0, by decide, by decide, by decide, h1, h2, by rw [← h]; abel⟩
    · exact absurd h2 (hfacet_unique 1 2 (by decide) h1)
    · exact ⟨0, 2, 1, by decide, by decide, by decide, h0, h2, by rw [← h]; abel⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h0, h1, h⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h0, h1, h⟩
  obtain ⟨a₁, a₂, ha12, hS0⟩ := Finset.card_eq_two.mp hc0
  obtain ⟨b₁, b₂, hb12, hS1⟩ := Finset.card_eq_two.mp hc1
  have hka := ne_fst_of_activeNormals_eq_pair (hfaces i₀) ha12 hS0
  have hkb := ne_fst_of_activeNormals_eq_pair (hfaces i₁) hb12 hS1
  let La := (signedNormalDual a₁ - signedNormalDual a₂).toLinearMap
  let Lb := (signedNormalDual b₁ - signedNormalDual b₂).toLinearMap
  have hP_eq_span0 : P = Submodule.span ℝ (F i₀) := hP_eq_span_of_card_two i₀ hc0
  have hP_eq_span1 : P = Submodule.span ℝ (F i₁) := hP_eq_span_of_card_two i₁ hc1
  have hP_eq_kera : P = LinearMap.ker La :=
    Submodule.eq_of_le_of_finrank_eq (hP_eq_span0 ▸ hspan_le_ker_pair i₀ a₁ a₂ hS0)
      (le_antisymm (Submodule.finrank_mono (hP_eq_span0 ▸ hspan_le_ker_pair i₀ a₁ a₂ hS0))
        ((finrank_ker_signedNormal_diff hka).symm ▸ hP_ge2))
  have hP_eq_kerb : P = LinearMap.ker Lb :=
    Submodule.eq_of_le_of_finrank_eq (hP_eq_span1 ▸ hspan_le_ker_pair i₁ b₁ b₂ hS1)
      (le_antisymm (Submodule.finrank_mono (hP_eq_span1 ▸ hspan_le_ker_pair i₁ b₁ b₂ hS1))
        ((finrank_ker_signedNormal_diff hkb).symm ▸ hP_ge2))
  have hφ_on_P : ∀ (r : Fin 3) (e : SignedNormal),
      P = Submodule.span ℝ (F r) → e ∈ activeNormals (F r) →
      ∀ x ∈ P, φ r x = signedNormal e x := by
    intro r e hPr he x hx
    rw [hPr] at hx
    have hle : Submodule.span ℝ (F r) ≤
        LinearMap.ker ((φ r - signedNormalDual e).toLinearMap) := by
      refine Submodule.span_le.mpr fun y hy ↦ ?_
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hsub : (φ r - signedNormalDual e).toLinearMap y = φ r y - signedNormal e y := by
        simp [signedNormalDual_apply]
      rw [hsub, sub_eq_zero]
      have h1 : φ r y = 1 := by rw [(hφ r).2] at hy; exact hy.2
      rw [h1, mem_activeNormals_iff.mp he y hy]
    have hmem := hle hx
    rw [LinearMap.mem_ker] at hmem
    have hsub : (φ r - signedNormalDual e).toLinearMap x = φ r x - signedNormal e x := by
      simp [signedNormalDual_apply]
    rw [hsub, sub_eq_zero] at hmem
    exact hmem
  have hφ0_on_P := hφ_on_P i₀ a₁ hP_eq_span0 (hS0 ▸ Finset.mem_insert_self _ _)
  have hφ1_on_P := hφ_on_P i₁ b₁ hP_eq_span1 (hS1 ▸ Finset.mem_insert_self _ _)
  have hda : dotZPhi a₁ a₂ = (0, 1) :=
    dotZPhi_eq_zero_one_of_activeNormals_eq_pair (hfaces i₀) ha12 hS0
  have hdb : dotZPhi b₁ b₂ = (0, 1) :=
    dotZPhi_eq_zero_one_of_activeNormals_eq_pair (hfaces i₁) hb12 hS1
  have hφ1_neg_φ0 : ∀ x ∈ P, φ i₁ x = -φ i₀ x := by
    rcases signedNormal_eq_or_neg_on_ker_of_ker_eq hka hda hdb
        (hP_eq_kera.symm.trans hP_eq_kerb) with
      hsame | hopp
    · exfalso
      obtain ⟨u, hu0⟩ := (hfaces i₀).nonempty
      have huP : u ∈ P := hP_eq_span0 ▸ Submodule.subset_span hu0
      have hu_φ0 : φ i₀ u = 1 := by rw [(hφ i₀).2] at hu0; exact hu0.2
      have hu_φ1 : φ i₁ u = 1 := by
        rw [hφ1_on_P u huP, hsame u (hP_eq_kera ▸ huP), ← hφ0_on_P u huP, hu_φ0]
      have hu1 : u ∈ F i₁ := by rw [(hφ i₁).2]; exact ⟨(hfaces i₀).subset_sphere hu0, hu_φ1⟩
      exact Set.disjoint_left.mp
        (pairwise_disjoint_of_isConsistentFaceFamily_fin_three hF hi01) hu0 hu1
    · intro x hx
      rw [hφ1_on_P x hx, hopp x (hP_eq_kera ▸ hx), hφ0_on_P x hx]
  have hP_le_ker2 : P ≤ LinearMap.ker (φ i₂).toLinearMap := by
    intro x hx; rw [LinearMap.mem_ker]
    have h := DFunLike.congr_fun hsum_all x
    simp only [add_apply, zero_apply] at h
    have h1 := hφ1_neg_φ0 x hx
    change φ i₂ x = 0; linarith
  rcases hcard_cases i₂ with hc2_1 | hc2_2
  · obtain ⟨e₂, he₂⟩ := Finset.card_eq_one.mp hc2_1
    have hφ₂ := eq_signedNormalDual_of_activeNormals_eq_singleton
      (hfaces i₂) (hφ i₂).1 (hφ i₂).2 he₂
    have hle : LinearMap.ker La ≤ LinearMap.ker (signedNormalDual e₂).toLinearMap := by
      rw [← hP_eq_kera, ← hφ₂]; exact hP_le_ker2
    exact signedNormal_not_ker_le_ker_diff hka hle
  · obtain ⟨u, hu2⟩ := (hfaces i₂).nonempty
    have huP : u ∈ P := (hP_eq_span_of_card_two i₂ hc2_2) ▸ Submodule.subset_span hu2
    have h0 : φ i₂ u = 0 := hP_le_ker2 huP
    have h1 : φ i₂ u = 1 := by rw [(hφ i₂).2] at hu2; exact hu2.2
    linarith

/-- In `DodecahedronSpace`, if the Fermat--Torricelli locus of a three-point family `p : Fin 3 → _`
is not a subsingleton, then it is a non-degenerate segment. -/
theorem isNondegenerateSegment_of_not_subsingleton_fermatTorricelli_dodecahedron_three
    (p : Fin 3 → DodecahedronSpace)
    (hp : ¬ (fermatTorricelliSet p).Subsingleton) :
    IsNondegenerateSegment (fermatTorricelliSet p) :=
  isNondegenerateSegment_of_not_subsingleton_of_finrank_iInf_le_one
    (by decide : 1 ≤ 3) finrank_iInf_span_le_one_of_isConsistentFaceFamily_dodecahedron_three hp

/-- In `DodecahedronSpace`, if a three-element `Finset` `A` has non-subsingleton
Fermat--Torricelli locus, then `fermatTorricelliFinset A` is a non-degenerate segment. -/
theorem isNondegenerateSegment_fermatTorricelliFinset_of_not_subsingleton_dodecahedron_three
    {A : Finset DodecahedronSpace} (hcard : A.card = 3)
    (hA : ¬ (fermatTorricelliFinset A).Subsingleton) :
    IsNondegenerateSegment (fermatTorricelliFinset A) :=
  isNondegenerateSegment_fermatTorricelliFinset_of_not_subsingleton_of_finrank_iInf_le_one
    (by decide : 1 ≤ 3) finrank_iInf_span_le_one_of_isConsistentFaceFamily_dodecahedron_three
    hcard hA

end SegmentRigidityThree

end Papers.arxiv_2304_00550

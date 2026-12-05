module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Panja, "Acceptability of classical
   groups in non-zero characteristic", arXiv:2303.01133, https://arxiv.org/abs/2303.01133, DOI:
   https://doi.org/10.1016/j.laa.2023.03.025. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01133.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.HNNExtension
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Papers.arxiv_2303_01133.General
import PaperLib.GroupTheory.GraphOfGroups.BassSerreTree
import TauCeti.GroupTheory.GraphOfGroups.OneEdge
import TauCeti.GroupTheory.HNNExtension
import TauCeti.RepresentationTheory.CharacterTable.Determined
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace

/-!
# Counterexample to Unbounded Centralizer Preservation of Acceptability

This module disproves the literal statements of Lemma 2.2 (`lem:centralizer`, `gen.tex:10-12`)
and Lemma 2.3 (`lem:abelian-centralizer`, `gen.tex:24-26`) of `arXiv:2303.01133` when the element
`a` has infinite order or the abelian subgroup `A` is infinite.

We construct a counterexample under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) using an HNN extension of a general linear group over `ℚ`:

1. `GL ι K` is acceptable for every finite index type `ι` and field `K` of characteristic zero
   (`isAcceptable_gl_charZero`), proved from character determination of finite-group
   representations in characteristic zero.
2. `K₀ := GL (Fin 2) (GaloisField 2 2)` is a finite group that is not acceptable
   (`not_isAcceptable_gl2_galoisField_two_two`).
3. Embedding `K₀` into `M := GL K₀ ℚ` via the left regular permutation representation gives a
   subgroup `K ≤ M` with `K ≃* K₀`, hence `¬ IsAcceptable K`, while `IsAcceptable M`.
4. The HNN extension `G := HNNExtension M K K (MulEquiv.refl K)` is acceptable
   (`isAcceptable_hnn_self`), because by Bass–Serre theory every finite subgroup of `G` conjugates
   into `M` and `G` retracts onto `M`.
5. The retraction `hnnRetract K : G →* M` maps the centralizer of the stable letter
   `HNNExtension.t` onto `K` (`retract_mem_of_commute_t`), splitting the inclusion
   `K →* Subgroup.centralizer {HNNExtension.t}`. Hence `Subgroup.centralizer {HNNExtension.t}` and
   `Subgroup.centralizer (Subgroup.zpowers HNNExtension.t)` are not acceptable
   (`not_isAcceptable_centralizer_t`, `exists_isAcceptable_not_isAcceptable_centralizer`,
   `exists_isAcceptable_not_isAcceptable_abelian_centralizer`).

## Source correspondence

- `gen.tex:10-12` (`lem:centralizer`): disproved in literal form by
  `exists_isAcceptable_not_isAcceptable_centralizer` (repaired under `IsOfFinOrder a` in
  `Papers.arxiv_2303_01133.General.isAcceptable_centralizer_of_isOfFinOrder`).
- `gen.tex:24-26` (`lem:abelian-centralizer`): disproved in literal form by
  `exists_isAcceptable_not_isAcceptable_abelian_centralizer` (repaired under `Finite A` in
  `Papers.arxiv_2303.01133.General.isAcceptable_centralizer_of_finite`).
-/

public section

namespace Papers.arxiv_2303_01133

universe u

section CharZeroGL

/-- In characteristic zero, `GL ι K` is acceptable for every finite index type `ι`: two
element-conjugate homomorphisms from a finite group `H` define representations with identical
characters, hence isomorphic representations and globally conjugate homomorphisms. -/
theorem isAcceptable_gl_charZero
    (ι : Type*) [Fintype ι] [DecidableEq ι]
    (K : Type*) [Field K] [CharZero K] :
    IsAcceptable (GL ι K) := by
  rw [isAcceptable_def]
  intro H _ _ φ₁ φ₂ hec
  let toRep : (H →* GL ι K) → Representation K H (ι → K) := fun φ ↦
    { toFun := fun h ↦ Matrix.toLin' ((φ h : GL ι K) : Matrix ι ι K)
      map_one' := by simp; rfl
      map_mul' := fun x y ↦ by simp [Matrix.toLin'_mul]; rfl }
  have hchar : (toRep φ₁).character = (toRep φ₂).character := by
    funext h
    change LinearMap.trace K (ι → K) (Matrix.toLin' ((φ₁ h : GL ι K) : Matrix ι ι K)) =
      LinearMap.trace K (ι → K) (Matrix.toLin' ((φ₂ h : GL ι K) : Matrix ι ι K))
    rw [Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq]
    obtain ⟨g, hg⟩ := (isElementConjugate_iff φ₁ φ₂).mp hec h
    have hmat : ((g : GL ι K) : Matrix ι ι K) * ((φ₁ h : GL ι K) : Matrix ι ι K) *
        ((g⁻¹ : GL ι K) : Matrix ι ι K) = ((φ₂ h : GL ι K) : Matrix ι ι K) := by
      have := congrArg (fun x : GL ι K ↦ (x : Matrix ι ι K)) hg
      simpa [Units.val_mul] using this
    rw [← hmat, Matrix.trace_mul_cycle]
    have hinv : ((g⁻¹ : GL ι K) : Matrix ι ι K) * ((g : GL ι K) : Matrix ι ι K) = 1 := by
      change ((g⁻¹ * g : GL ι K) : Matrix ι ι K) = 1
      simp
    rw [hinv, Matrix.one_mul]
  obtain ⟨e⟩ := Representation.nonempty_equiv_of_character_eq (toRep φ₁) (toRep φ₂) hchar
  let A : Matrix ι ι K := LinearMap.toMatrix' e.toLinearEquiv.toLinearMap
  let B : Matrix ι ι K := LinearMap.toMatrix' e.toLinearEquiv.symm.toLinearMap
  have hAB : A * B = 1 := by
    change LinearMap.toMatrix' e.toLinearEquiv.toLinearMap *
      LinearMap.toMatrix' e.toLinearEquiv.symm.toLinearMap = 1
    rw [← LinearMap.toMatrix'_comp]
    have hc : e.toLinearEquiv.toLinearMap.comp e.toLinearEquiv.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ e.toLinearEquiv.apply_symm_apply v
    rw [hc, LinearMap.toMatrix'_id]
  have hBA : B * A = 1 := by
    change LinearMap.toMatrix' e.toLinearEquiv.symm.toLinearMap *
      LinearMap.toMatrix' e.toLinearEquiv.toLinearMap = 1
    rw [← LinearMap.toMatrix'_comp]
    have hc : e.toLinearEquiv.symm.toLinearMap.comp e.toLinearEquiv.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ e.toLinearEquiv.symm_apply_apply v
    rw [hc, LinearMap.toMatrix'_id]
  let P : GL ι K := ⟨A, B, hAB, hBA⟩
  rw [isGloballyConjugate_iff]
  refine ⟨P, fun h ↦ ?_⟩
  apply Units.ext
  change A * ((φ₁ h : GL ι K) : Matrix ι ι K) * B = ((φ₂ h : GL ι K) : Matrix ι ι K)
  have hcomp : e.toLinearEquiv.toLinearMap.comp (toRep φ₁ h) =
      (toRep φ₂ h).comp e.toLinearEquiv.toLinearMap :=
    e.toIntertwiningMap.isIntertwining' h
  have hmat : A * ((φ₁ h : GL ι K) : Matrix ι ι K) = ((φ₂ h : GL ι K) : Matrix ι ι K) * A := by
    have h1 := congrArg LinearMap.toMatrix' hcomp
    simp only [LinearMap.toMatrix'_comp, toRep, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearMap.toMatrix'_toLin'] at h1
    exact h1
  rw [hmat, Matrix.mul_assoc, hAB, Matrix.mul_one]

end CharZeroGL

section FiniteNonAcceptable

/-- The finite group `GL (Fin 2) (GaloisField 2 2)` is not acceptable. -/
theorem not_isAcceptable_gl2_galoisField_two_two :
    ¬ IsAcceptable (GL (Fin 2) (GaloisField 2 2)) := by
  classical
  let K := GaloisField 2 2
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have _ : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 4 := by
    have h := GaloisField.card 2 2 (by norm_num : 2 ≠ 0)
    simpa [Nat.card_eq_fintype_card] using h
  let f : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  have hnot_surj : ¬ Function.Surjective f := by
    intro hsurj
    have hle := Fintype.card_le_of_surjective f hsurj
    have h2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
    omega
  have hex : ∃ b : K, ∀ z : ZMod 2, f z ≠ b := by
    by_contra hall
    push Not at hall
    exact hnot_surj hall
  obtain ⟨b, hb⟩ := hex
  have hlin : ∀ x y : ZMod 2, f x * 1 + f y * b = 0 → x = 0 ∧ y = 0 := by
    intro x y hxy
    by_cases hy : y = 0
    · subst hy
      simp only [map_zero, zero_mul, add_zero, mul_one] at hxy
      exact ⟨f.injective (by simpa [f] using hxy), rfl⟩
    · exfalso
      have hyK : f y ≠ 0 := fun hz ↦ hy (f.injective (by simpa using hz))
      have hbf : f (-x * y⁻¹) = b := by
        simp only [map_mul, map_neg, map_inv₀]
        have hxy' : f x + f y * b = 0 := by simpa [f] using hxy
        have h1 : f y * b = -f x := eq_neg_of_add_eq_zero_right hxy'
        rw [← h1]
        field_simp [hyK]
      exact hb (-x * y⁻¹) hbf
  have hsq : (1 : K) ^ 2 ≠ b ^ 2 := by
    intro heq
    have h1 : b = 1 ∨ b = -1 := sq_eq_one_iff.mp (by simpa using heq.symm)
    rcases h1 with rfl | rfl
    · exact hb 1 (map_one f)
    · exact hb (-1) (by rw [map_neg, map_one])
  let N : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hN0 : N ≠ 0 := by
    intro h0
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 1) h0
    simp [N] at h01
  have hN2 : N * N = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply]
  have htop : ¬ IsAcceptable (⊤ : Subgroup (GL (Fin 2) K)) := by
    refine not_isAcceptable_subgroup_gl_of_sq_zero (⊤ : Subgroup (GL (Fin 2) K))
      N hN0 hN2 1 b hlin hsq ?_ ?_
    · intro c _
      have h1 : (1 + c • N) * (1 + (-c) • N) = 1 := by
        simp [mul_add, add_mul, hN2]
      have h2 : (1 + (-c) • N) * (1 + c • N) = 1 := by
        simp [mul_add, add_mul, hN2]
      exact ⟨⟨⟨1 + c • N, 1 + (-c) • N, h1, h2⟩, trivial⟩, rfl⟩
    · intro c₁ c₂ _ _ hc₁ hc₂ g₁ g₂ hg₁ hg₂
      let D : Matrix (Fin 2) (Fin 2) K := Matrix.diagonal ![c₂ * c₁⁻¹, 1]
      let Dinv : Matrix (Fin 2) (Fin 2) K := Matrix.diagonal ![c₁ * c₂⁻¹, 1]
      have hDD : D * Dinv = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two]
        field_simp [hc₁, hc₂]
      have hDD' : Dinv * D = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two]
        field_simp [hc₁, hc₂]
      let P : GL (Fin 2) K := ⟨D, Dinv, hDD, hDD'⟩
      rw [isConj_iff]
      refine ⟨⟨P, trivial⟩, ?_⟩
      apply Subtype.ext
      apply Units.ext
      change D * ((g₁ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * Dinv =
        ((g₂ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)
      rw [hg₁, hg₂]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [D, Dinv, N, Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp [hc₁, hc₂]
  intro hacc
  exact htop ((isAcceptable_iff_of_mulEquiv Subgroup.topEquiv).mpr hacc)

end FiniteNonAcceptable

section HNNRetractionAndAcceptability

/-- The canonical retraction `HNNExtension M K K (MulEquiv.refl K) →* M` sending the base group
identically to `M` and the stable letter `t` to `1`. -/
def hnnRetract {M : Type u} [Group M] (K : Subgroup M) :
    HNNExtension M K K (MulEquiv.refl K) →* M :=
  HNNExtension.lift (MonoidHom.id M) 1 (fun _ ↦ by simp)

theorem hnnRetract_def {M : Type u} [Group M] (K : Subgroup M) :
    hnnRetract K = HNNExtension.lift (MonoidHom.id M) 1 (fun _ ↦ by simp) := by
  rfl

@[simp]
theorem hnnRetract_of {M : Type u} [Group M] (K : Subgroup M) (m : M) :
    hnnRetract K (HNNExtension.of m) = m :=
  HNNExtension.lift_of _ _ _ m

@[simp]
theorem hnnRetract_t {M : Type u} [Group M] (K : Subgroup M) :
    hnnRetract K HNNExtension.t = 1 :=
  HNNExtension.lift_t _ _ _

private theorem isAcceptable_of_retract {C K : Type*} [Group C] [Group K]
    (ι : K →* C) (r : C →* K) (hri : ∀ k : K, r (ι k) = k)
    (hC : IsAcceptable C) : IsAcceptable K := by
  rw [isAcceptable_def]
  intro H _ _ φ₁ φ₂ hec
  have hec' : IsElementConjugate (ι.comp φ₁) (ι.comp φ₂) := hec.map_comp ι
  obtain ⟨c, hc⟩ := (isGloballyConjugate_iff _ _).mp (hC.isGloballyConjugate_of_finite hec')
  rw [isGloballyConjugate_iff]
  refine ⟨r c, fun h ↦ ?_⟩
  have h1 := congrArg r (hc h)
  simpa only [map_mul, map_inv, MonoidHom.comp_apply, hri] using h1

private theorem exists_conj_le_of_range_of_finite {M : Type u} [Group M] (K : Subgroup M)
    (H : Subgroup (HNNExtension M K K (MulEquiv.refl K))) [Finite H] :
    ∃ x : HNNExtension M K K (MulEquiv.refl K),
      ∀ h ∈ H,
        x * h * x⁻¹ ∈ (HNNExtension.of : M →* HNNExtension M K K (MulEquiv.refl K)).range := by
  classical
  let f : K →* M := K.subtype
  have hf : Function.Injective f := Subtype.val_injective
  let φLoop := TauCeti.GraphOfGroups.loopEquiv f f hf hf
  let G := HNNExtension M K K (MulEquiv.refl K)
  let G' := HNNExtension M f.range f.range φLoop
  have hφLoop_val : ∀ a : f.range, (φLoop a : M) = a.1 := by
    intro a
    obtain ⟨c, rfl⟩ := (MonoidHom.ofInjective hf).surjective a
    simp [φLoop, TauCeti.GraphOfGroups.loopEquiv_ofInjective]
  let toG' : G →* G' :=
    HNNExtension.lift HNNExtension.of HNNExtension.t fun a ↦ by
      have ha : (a : M) ∈ f.range := ⟨a, rfl⟩
      have h := HNNExtension.t_mul_of (φ := φLoop) ⟨a.1, ha⟩
      simpa [hφLoop_val] using h
  let ofG' : G' →* G :=
    HNNExtension.lift HNNExtension.of HNNExtension.t fun a ↦ by
      rcases a.2 with ⟨c, hc⟩
      have h := HNNExtension.t_mul_of (φ := MulEquiv.refl K) c
      have ha1 : (a : M) = (c : M) := hc.symm
      simpa [hφLoop_val, ha1] using h
  have hto_of : ∀ x : G, ofG' (toG' x) = x := by
    have hcomp : ofG'.comp toG' = MonoidHom.id G := by
      apply HNNExtension.hom_ext
      · ext m
        change ofG' (toG' (HNNExtension.of m)) = HNNExtension.of m
        have h1 : toG' (HNNExtension.of m) = HNNExtension.of m := HNNExtension.lift_of _ _ _ m
        rw [h1]
        exact HNNExtension.lift_of _ _ _ m
      · change ofG' (toG' HNNExtension.t) = HNNExtension.t
        have h1 : toG' HNNExtension.t = HNNExtension.t := HNNExtension.lift_t _ _ _
        rw [h1]
        exact HNNExtension.lift_t _ _ _
    exact fun x ↦ DFunLike.congr_fun hcomp x
  have hof_to : ∀ y : G', toG' (ofG' y) = y := by
    have hcomp : toG'.comp ofG' = MonoidHom.id G' := by
      apply HNNExtension.hom_ext
      · ext m
        change toG' (ofG' (HNNExtension.of m)) = HNNExtension.of m
        have h1 : ofG' (HNNExtension.of m) = HNNExtension.of m := HNNExtension.lift_of _ _ _ m
        rw [h1]
        exact HNNExtension.lift_of _ _ _ m
      · change toG' (ofG' HNNExtension.t) = HNNExtension.t
        have h1 : ofG' HNNExtension.t = HNNExtension.t := HNNExtension.lift_t _ _ _
        rw [h1]
        exact HNNExtension.lift_t _ _ _
    exact fun y ↦ DFunLike.congr_fun hcomp y
  let eGG' : G ≃* G' := MonoidHom.toMulEquiv toG' ofG'
    (MonoidHom.ext hto_of) (MonoidHom.ext hof_to)
  let eLoop : TauCeti.GraphOfGroups.π₁Tree (TauCeti.GraphOfGroups.loop f f hf hf) ∅ ≃* G' :=
    TauCeti.GraphOfGroups.π₁Tree.equivHNNExtension f f hf hf
  let T : (TauCeti.SerreGraph.rose Unit).SpanningTree := TauCeti.SerreGraph.roseTree Unit
  have hT : T.darts = ∅ := TauCeti.SerreGraph.roseTree_darts Unit
  let eAll : TauCeti.GraphOfGroups.π₁Tree (TauCeti.GraphOfGroups.loop f f hf hf) T.darts ≃* G :=
    (MulEquiv.cast (by rw [hT])).trans (eLoop.trans eGG'.symm)
  let H' : Subgroup (TauCeti.GraphOfGroups.π₁Tree (TauCeti.GraphOfGroups.loop f f hf hf) T.darts) :=
    H.comap eAll.toMonoidHom
  have _ : Finite H' := by
    refine Finite.of_injective (fun x : H' ↦ (⟨eAll x.1, x.2⟩ : H)) ?_
    intro x y hxy
    apply Subtype.ext
    exact eAll.injective (congrArg Subtype.val hxy)
  obtain ⟨v, x₀, hx₀⟩ :=
    TauCeti.GraphOfGroups.π₁Tree.exists_conj_le_range_of_of_finite
      (𝔸 := TauCeti.GraphOfGroups.loop f f hf hf) T H'
  refine ⟨eAll x₀, fun h hh ↦ ?_⟩
  have hmem : eAll.symm h ∈ H' := by
    change eAll (eAll.symm h) ∈ H
    simpa using hh
  obtain ⟨m, hm⟩ := hx₀ (eAll.symm h) hmem
  have hv : v = (() : (TauCeti.SerreGraph.rose Unit).V) := Subsingleton.elim v ()
  subst hv
  let m' : M := m
  refine ⟨m', ?_⟩
  have hof_eAll :
      eAll (TauCeti.GraphOfGroups.π₁Tree.of
        (𝔸 := TauCeti.GraphOfGroups.loop f f hf hf) T.darts () m') = HNNExtension.of m' := by
    have hcast : ∀ (S : Set (TauCeti.SerreGraph.rose Unit).E) (hS : S = ∅),
        eLoop (MulEquiv.cast (by rw [hS])
          (TauCeti.GraphOfGroups.π₁Tree.of
            (𝔸 := TauCeti.GraphOfGroups.loop f f hf hf) S () m')) =
        HNNExtension.of m' := by
      intro S hS
      subst hS
      exact TauCeti.GraphOfGroups.π₁Tree.equivHNNExtension_of f f hf hf m'
    have h1 := hcast T.darts hT
    change eGG'.symm (eLoop (MulEquiv.cast (by rw [hT])
      (TauCeti.GraphOfGroups.π₁Tree.of
        (𝔸 := TauCeti.GraphOfGroups.loop f f hf hf) T.darts () m'))) = HNNExtension.of m'
    rw [h1]
    change ofG' (HNNExtension.of m') = HNNExtension.of m'
    exact HNNExtension.lift_of _ _ _ m'
  have h2 := congrArg eAll hm
  rw [hof_eAll] at h2
  simpa [map_mul, map_inv] using h2

/-- If `M` is acceptable and `K ≤ M` is any subgroup, then the HNN extension
`HNNExtension M K K (MulEquiv.refl K)` is acceptable. -/
theorem isAcceptable_hnn_self {M : Type u} [Group M] (K : Subgroup M)
    (hM : IsAcceptable M) :
    IsAcceptable (HNNExtension M K K (MulEquiv.refl K)) := by
  let G := HNNExtension M K K (MulEquiv.refl K)
  rw [isAcceptable_def]
  intro H _ _ φ₁ φ₂ hec
  have _ : Finite φ₁.range := Set.finite_coe_iff.mpr (Set.finite_range φ₁)
  have _ : Finite φ₂.range := Set.finite_coe_iff.mpr (Set.finite_range φ₂)
  obtain ⟨x₁, hx₁⟩ := exists_conj_le_of_range_of_finite K φ₁.range
  obtain ⟨x₂, hx₂⟩ := exists_conj_le_of_range_of_finite K φ₂.range
  let r : G →* M := hnnRetract K
  let ψ₁ : H →* M := r.comp ((MulAut.conj x₁).toMonoidHom.comp φ₁)
  let ψ₂ : H →* M := r.comp ((MulAut.conj x₂).toMonoidHom.comp φ₂)
  have hof₁ : ∀ h : H, (HNNExtension.of (ψ₁ h) : G) = x₁ * φ₁ h * x₁⁻¹ := by
    intro h
    obtain ⟨m, hm⟩ := hx₁ (φ₁ h) ⟨h, rfl⟩
    change HNNExtension.of (r (x₁ * φ₁ h * x₁⁻¹)) = x₁ * φ₁ h * x₁⁻¹
    rw [← hm, hnnRetract_of]
  have hof₂ : ∀ h : H, (HNNExtension.of (ψ₂ h) : G) = x₂ * φ₂ h * x₂⁻¹ := by
    intro h
    obtain ⟨m, hm⟩ := hx₂ (φ₂ h) ⟨h, rfl⟩
    change HNNExtension.of (r (x₂ * φ₂ h * x₂⁻¹)) = x₂ * φ₂ h * x₂⁻¹
    rw [← hm, hnnRetract_of]
  have hecM : IsElementConjugate ψ₁ ψ₂ := by
    rw [isElementConjugate_iff] at hec ⊢
    intro h
    obtain ⟨g, hg⟩ := hec h
    refine ⟨r (x₂ * g * x₁⁻¹), ?_⟩
    have hconj : (x₂ * g * x₁⁻¹) * (x₁ * φ₁ h * x₁⁻¹) * (x₂ * g * x₁⁻¹)⁻¹ =
        x₂ * φ₂ h * x₂⁻¹ := by
      rw [← hg]
      group
    have hr := congrArg r hconj
    simpa only [map_mul, map_inv, ψ₁, ψ₂, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply] using hr
  obtain ⟨m, hm⟩ := (isGloballyConjugate_iff _ _).mp (hM.isGloballyConjugate_of_finite hecM)
  rw [isGloballyConjugate_iff]
  refine ⟨x₂⁻¹ * HNNExtension.of m * x₁, fun h ↦ ?_⟩
  have h1 := congrArg (HNNExtension.of : M →* G) (hm h)
  simp only [map_mul, map_inv, hof₁, hof₂] at h1
  calc
    (x₂⁻¹ * HNNExtension.of m * x₁) * φ₁ h * (x₂⁻¹ * HNNExtension.of m * x₁)⁻¹ =
        x₂⁻¹ * (HNNExtension.of m * (x₁ * φ₁ h * x₁⁻¹) * (HNNExtension.of m)⁻¹) * x₂ := by
      group
    _ = x₂⁻¹ * (x₂ * φ₂ h * x₂⁻¹) * x₂ := by rw [h1]
    _ = φ₂ h := by group

end HNNRetractionAndAcceptability

section CentralizerRetraction

private theorem toSubgroup_self {M : Type u} [Group M] (K : Subgroup M) (u : ℤˣ) :
    HNNExtension.toSubgroup K K u = K := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact HNNExtension.toSubgroup_one K K
  · exact HNNExtension.toSubgroup_neg_one K K

private theorem commute_of_t_of_mem {M : Type u} [Group M] {K : Subgroup M} {k : M} (hk : k ∈ K) :
    Commute (HNNExtension.of k : HNNExtension M K K (MulEquiv.refl K)) HNNExtension.t :=
  HNNExtension.commute_of_t_iff_mem.mpr hk

private theorem t_zpow_mul_of_mul_t_neg_zpow {M : Type u} [Group M] {K : Subgroup M}
    (u : ℤˣ) {k : M} (hk : k ∈ K) :
    (HNNExtension.t : HNNExtension M K K (MulEquiv.refl K)) ^ (u : ℤ) * HNNExtension.of k *
      (HNNExtension.t : HNNExtension M K K (MulEquiv.refl K)) ^ ((-u : ℤˣ) : ℤ) =
    HNNExtension.of k := by
  have hcomm : Commute (HNNExtension.of k : HNNExtension M K K (MulEquiv.refl K))
      (HNNExtension.t ^ (u : ℤ)) := (commute_of_t_of_mem hk).zpow_right (u : ℤ)
  rw [← hcomm.eq, mul_assoc]
  have hneg : ((-u : ℤˣ) : ℤ) = -(u : ℤ) := Units.val_neg u
  rw [hneg, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]

private theorem isChain_append_singleton {α : Type*} {R : α → α → Prop}
    {l : List α} {a b : α} (hl : (l ++ [a]).IsChain R) (hab : R a b) :
    (l ++ [a, b]).IsChain R := by
  induction l with
  | nil =>
    exact List.isChain_cons_cons.mpr ⟨hab, List.isChain_singleton b⟩
  | cons x xs ih =>
    cases xs with
    | nil =>
      have hxa : R x a := (List.isChain_cons_cons.mp hl).1
      exact List.isChain_cons_cons.mpr
        ⟨hxa, List.isChain_cons_cons.mpr ⟨hab, List.isChain_singleton b⟩⟩
    | cons y ys =>
      have hxy : R x y := (List.isChain_cons_cons.mp hl).1
      have htail : (y :: ys ++ [a]).IsChain R := (List.isChain_cons_cons.mp hl).2
      exact List.isChain_cons_cons.mpr ⟨hxy, ih htail⟩

private theorem isChain_replace_last {α : Type*} {R : α → α → Prop}
    {l : List α} {a b : α} (hl : (l ++ [a]).IsChain R)
    (hR : ∀ x : α, R x a → R x b) :
    (l ++ [b]).IsChain R := by
  induction l with
  | nil =>
    exact List.isChain_singleton b
  | cons x xs ih =>
    cases xs with
    | nil =>
      have hxa : R x a := (List.isChain_cons_cons.mp hl).1
      exact List.isChain_cons_cons.mpr ⟨hR x hxa, List.isChain_singleton b⟩
    | cons y ys =>
      have hxy : R x y := (List.isChain_cons_cons.mp hl).1
      have htail : (y :: ys ++ [a]).IsChain R := (List.isChain_cons_cons.mp hl).2
      exact List.isChain_cons_cons.mpr ⟨hxy, ih htail⟩

private theorem isChain_prefix_of_append {α : Type*} {R : α → α → Prop}
    {l₁ l₂ : List α} (hl : (l₁ ++ l₂).IsChain R) :
    l₁.IsChain R := by
  induction l₁ with
  | nil =>
    exact List.isChain_nil
  | cons x xs ih =>
    cases xs with
    | nil =>
      exact List.isChain_singleton x
    | cons y ys =>
      have h1 := List.isChain_cons_cons.mp hl
      exact List.isChain_cons_cons.mpr ⟨h1.1, ih h1.2⟩

private theorem head_mem_of_reducedWord_commute_t {M : Type u} [Group M] (K : Subgroup M)
    (w : HNNExtension.NormalWord.ReducedWord M K K) {u : ℤˣ} {g : M}
    {rest : List (ℤˣ × M)} (hlist : w.toList = (u, g) :: rest)
    (hcomm : Commute (w.prod (MulEquiv.refl K)) HNNExtension.t) :
    w.head ∈ K := by
  let φ := MulEquiv.refl K
  by_contra hhead
  have hstep : ∀ v : ℤˣ, v = u := by
    intro v
    let wL : HNNExtension.NormalWord.ReducedWord M K K :=
      { head := 1
        toList := (v, w.head) :: w.toList
        chain := by
          rw [hlist]
          refine List.isChain_cons_cons.mpr ⟨?_, ?_⟩
          · intro hmem
            rw [toSubgroup_self] at hmem
            exact absurd hmem hhead
          · simpa [hlist] using w.chain }
    have hwL_prod : wL.prod φ =
        (HNNExtension.t : HNNExtension M K K φ) ^ (v : ℤ) * w.prod φ := by
      simp [HNNExtension.NormalWord.ReducedWord.prod, wL, mul_assoc]
    have hcomm_v : w.prod φ * (HNNExtension.t : HNNExtension M K K φ) ^ (v : ℤ) =
        (HNNExtension.t : HNNExtension M K K φ) ^ (v : ℤ) * w.prod φ :=
      hcomm.zpow_right (v : ℤ)
    have hne : w.toList ≠ [] := by simp [hlist]
    have hsplit : w.toList.dropLast ++ [w.toList.getLast hne] = w.toList :=
      List.dropLast_append_getLast hne
    set init := w.toList.dropLast
    set last := w.toList.getLast hne
    rcases last with ⟨uLast, gLast⟩
    by_cases hcancel : gLast ∈ K ∧ uLast = -v
    · rcases hcancel with ⟨hgLast, huLast⟩
      cases hinit : init with
      | nil =>
        have hwl : w.toList = [(uLast, gLast)] := by
          rw [← hsplit, hinit]
          rfl
        let wS : HNNExtension.NormalWord.ReducedWord M K K :=
          { head := w.head * gLast
            toList := []
            chain := List.isChain_nil }
        have hwS_prod : wL.prod φ = wS.prod φ := by
          rw [hwL_prod, ← hcomm_v]
          simp only [HNNExtension.NormalWord.ReducedWord.prod, hwl, wS, List.map_cons,
            List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul]
          have hcanc : (HNNExtension.t : HNNExtension M K K φ) ^ (uLast : ℤ) *
              HNNExtension.of gLast * (HNNExtension.t : HNNExtension M K K φ) ^ (v : ℤ) =
              HNNExtension.of gLast := by
            rw [huLast]
            simpa using t_zpow_mul_of_mul_t_neg_zpow (-v) hgLast
          rw [mul_assoc, hcanc]
        have hfst := (HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq φ hwS_prod).1
        simp [wL, wS] at hfst
      | cons _ _ =>
        have hinit_ne : init ≠ [] := by simp [hinit]
        have hinit_split : init.dropLast ++ [init.getLast hinit_ne] = init :=
          List.dropLast_append_getLast hinit_ne
        set init₂ := init.dropLast
        set prev := init.getLast hinit_ne
        rcases prev with ⟨uPrev, gPrev⟩
        have hwl : w.toList = init₂ ++ [(uPrev, gPrev), (uLast, gLast)] := by
          rw [← hsplit, ← hinit_split, List.append_assoc]
          rfl
        have hchain_pref : (init₂ ++ [(uPrev, gPrev)]).IsChain
            (fun a b : ℤˣ × M ↦ a.2 ∈ HNNExtension.toSubgroup K K a.1 → a.1 = b.1) := by
          have h1 : ((init₂ ++ [(uPrev, gPrev)]) ++ [(uLast, gLast)]).IsChain
              (fun a b : ℤˣ × M ↦ a.2 ∈ HNNExtension.toSubgroup K K a.1 → a.1 = b.1) := by
            simpa [hwl, List.append_assoc] using w.chain
          exact isChain_prefix_of_append h1
        let wS : HNNExtension.NormalWord.ReducedWord M K K :=
          { head := w.head
            toList := init₂ ++ [(uPrev, gPrev * gLast)]
            chain := isChain_replace_last hchain_pref (fun _ h ↦ h) }
        have hwS_prod : wL.prod φ = wS.prod φ := by
          rw [hwL_prod, ← hcomm_v]
          simp only [HNNExtension.NormalWord.ReducedWord.prod, hwl, wS, List.map_append,
            List.map_cons, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil,
            mul_one, map_mul]
          have hcanc : (HNNExtension.t : HNNExtension M K K φ) ^ (uLast : ℤ) *
              HNNExtension.of gLast * (HNNExtension.t : HNNExtension M K K φ) ^ (v : ℤ) =
              HNNExtension.of gLast := by
            rw [huLast]
            simpa using t_zpow_mul_of_mul_t_neg_zpow (-v) hgLast
          calc
            HNNExtension.of w.head *
                ((init₂.map fun x ↦ (HNNExtension.t : HNNExtension M K K φ) ^ (x.1 : ℤ) *
                  HNNExtension.of x.2).prod *
                  ((HNNExtension.t : HNNExtension M K K φ) ^ (uPrev : ℤ) * HNNExtension.of gPrev *
                    ((HNNExtension.t : HNNExtension M K K φ) ^ (uLast : ℤ) *
                      HNNExtension.of gLast))) *
                (HNNExtension.t : HNNExtension M K K φ) ^ (v : ℤ) =
              HNNExtension.of w.head *
                ((init₂.map fun x ↦ (HNNExtension.t : HNNExtension M K K φ) ^ (x.1 : ℤ) *
                  HNNExtension.of x.2).prod *
                  ((HNNExtension.t : HNNExtension M K K φ) ^ (uPrev : ℤ) * HNNExtension.of gPrev *
                    ((HNNExtension.t : HNNExtension M K K φ) ^ (uLast : ℤ) *
                      HNNExtension.of gLast *
                      (HNNExtension.t : HNNExtension M K K φ) ^ (v : ℤ)))) := by
              group
            _ = HNNExtension.of w.head *
                ((init₂.map fun x ↦ (HNNExtension.t : HNNExtension M K K φ) ^ (x.1 : ℤ) *
                  HNNExtension.of x.2).prod *
                  ((HNNExtension.t : HNNExtension M K K φ) ^ (uPrev : ℤ) *
                    (HNNExtension.of gPrev * HNNExtension.of gLast))) := by
              rw [hcanc]
              group
        have hfst := (HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq φ hwS_prod).1
        have hlen := congrArg List.length hfst
        simp only [wL, wS, hwl, List.map_cons, List.map_append, List.length_cons,
          List.length_append, List.length_map, List.length_nil] at hlen
        omega
    · let wR : HNNExtension.NormalWord.ReducedWord M K K :=
        { head := w.head
          toList := w.toList ++ [(v, 1)]
          chain := by
            have h1 : (init ++ [(uLast, gLast)]).IsChain
                (fun a b : ℤˣ × M ↦ a.2 ∈ HNNExtension.toSubgroup K K a.1 → a.1 = b.1) := by
              simpa [hsplit] using w.chain
            have hstep' : gLast ∈ HNNExtension.toSubgroup K K uLast → uLast = v := by
              intro hg
              rw [toSubgroup_self] at hg
              have hne_neg : uLast ≠ -v := fun heq ↦ hcancel ⟨hg, heq⟩
              rcases Int.units_eq_one_or uLast with rfl | rfl <;>
                rcases Int.units_eq_one_or v with rfl | rfl <;>
                simp_all
            rw [← hsplit, List.append_assoc]
            exact isChain_append_singleton (b := (v, (1 : M))) h1 hstep' }
      have hwR_prod : wL.prod φ = wR.prod φ := by
        rw [hwL_prod, ← hcomm_v]
        simp [HNNExtension.NormalWord.ReducedWord.prod, wR, mul_assoc]
      have hfst := (HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq φ hwR_prod).1
      simp only [wL, wR, hlist, List.map_cons, List.map_append, List.cons_append] at hfst
      exact (List.cons.inj hfst).1
  have h1 : (1 : ℤˣ) = u := hstep 1
  have h2 : (-1 : ℤˣ) = u := hstep (-1)
  have h3 : (1 : ℤˣ) = -1 := h1.trans h2.symm
  exact absurd (congrArg (fun x : ℤˣ ↦ (x : ℤ)) h3) (by decide)

private theorem retract_mem_of_reducedWord_commute_t {M : Type u} [Group M] (K : Subgroup M) :
    ∀ n : ℕ, ∀ w : HNNExtension.NormalWord.ReducedWord M K K,
      w.toList.length = n →
      Commute (w.prod (MulEquiv.refl K)) HNNExtension.t →
      hnnRetract K (w.prod (MulEquiv.refl K)) ∈ K := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hlen hcomm
    cases hlist : w.toList with
    | nil =>
      have hprod : w.prod (MulEquiv.refl K) = HNNExtension.of w.head := by
        simp [HNNExtension.NormalWord.ReducedWord.prod, hlist]
      rw [hprod] at hcomm ⊢
      rw [hnnRetract_of]
      exact HNNExtension.commute_of_t_iff_mem.mp hcomm
    | cons p rest =>
      rcases p with ⟨u, g⟩
      have hhead : w.head ∈ K := head_mem_of_reducedWord_commute_t K w hlist hcomm
      have hchain_tail : rest.IsChain
          (fun a b : ℤˣ × M ↦ a.2 ∈ HNNExtension.toSubgroup K K a.1 → a.1 = b.1) := by
        have h1 : ((u, g) :: rest).IsChain
            (fun a b : ℤˣ × M ↦ a.2 ∈ HNNExtension.toSubgroup K K a.1 → a.1 = b.1) := by
          simpa [hlist] using w.chain
        exact List.IsChain.tail h1
      let w' : HNNExtension.NormalWord.ReducedWord M K K :=
        { head := g
          toList := rest
          chain := hchain_tail }
      have hw_eq : w.prod (MulEquiv.refl K) =
          HNNExtension.of w.head *
            ((HNNExtension.t : HNNExtension M K K (MulEquiv.refl K)) ^ (u : ℤ) *
              w'.prod (MulEquiv.refl K)) := by
        simp [HNNExtension.NormalWord.ReducedWord.prod, hlist, w', mul_assoc]
      have hcomm_head :
          Commute (HNNExtension.of w.head : HNNExtension M K K (MulEquiv.refl K))
            HNNExtension.t :=
        commute_of_t_of_mem hhead
      have hcomm_t :
          Commute ((HNNExtension.t : HNNExtension M K K (MulEquiv.refl K)) ^ (u : ℤ))
            HNNExtension.t :=
        (Commute.refl HNNExtension.t).zpow_left (u : ℤ)
      have hcomm' : Commute (w'.prod (MulEquiv.refl K)) HNNExtension.t := by
        have hw'_eq : w'.prod (MulEquiv.refl K) =
            ((HNNExtension.of w.head : HNNExtension M K K (MulEquiv.refl K)) *
              HNNExtension.t ^ (u : ℤ))⁻¹ * w.prod (MulEquiv.refl K) := by
          rw [hw_eq]
          group
        rw [hw'_eq]
        exact ((hcomm_head.mul_left hcomm_t).inv_left).mul_left hcomm
      have hlt : w'.toList.length < n := by
        simp only [w', ← hlen, hlist, List.length_cons]
        omega
      have ih' : hnnRetract K (w'.prod (MulEquiv.refl K)) ∈ K :=
        ih w'.toList.length hlt w' rfl hcomm'
      rw [hw_eq, map_mul, map_mul, hnnRetract_of, map_zpow, hnnRetract_t, one_zpow, one_mul]
      exact K.mul_mem hhead ih'

/-- Every element of `HNNExtension M K K (MulEquiv.refl K)` that commutes with the stable letter
`HNNExtension.t` retracts into the associated subgroup `K`. -/
theorem retract_mem_of_commute_t {M : Type u} [Group M] (K : Subgroup M)
    {z : HNNExtension M K K (MulEquiv.refl K)} (hz : Commute z HNNExtension.t) :
    hnnRetract K z ∈ K := by
  let d : HNNExtension.NormalWord.TransversalPair M K K := Nonempty.some inferInstance
  let e : HNNExtension M K K (MulEquiv.refl K) ≃ HNNExtension.NormalWord d :=
    HNNExtension.NormalWord.equiv (MulEquiv.refl K) d
  let nw : HNNExtension.NormalWord d := e z
  have hprod : nw.toReducedWord.prod (MulEquiv.refl K) = z := by
    have h2 : e (nw.prod (MulEquiv.refl K)) = nw := by
      simp [e, HNNExtension.NormalWord.equiv]
    exact e.injective h2
  rw [← hprod] at hz ⊢
  exact retract_mem_of_reducedWord_commute_t K nw.toReducedWord.toList.length
    nw.toReducedWord rfl hz

/-- If `K ≤ M` is not acceptable, then the centralizer of the stable letter `HNNExtension.t` in
`HNNExtension M K K (MulEquiv.refl K)` is not acceptable. -/
theorem not_isAcceptable_centralizer_t {M : Type u} [Group M] (K : Subgroup M)
    (hK : ¬ IsAcceptable K) :
    ¬ IsAcceptable
      (Subgroup.centralizer ({HNNExtension.t} : Set (HNNExtension M K K (MulEquiv.refl K)))) := by
  let G := HNNExtension M K K (MulEquiv.refl K)
  let C := Subgroup.centralizer ({HNNExtension.t} : Set G)
  let ι : K →* C :=
    { toFun := fun k ↦
        ⟨HNNExtension.of k.1, by
          intro x hx
          rcases Set.mem_singleton_iff.mp hx with rfl
          exact (commute_of_t_of_mem k.2).symm.eq⟩
      map_one' := by
        apply Subtype.ext
        simp
      map_mul' := fun x y ↦ by
        apply Subtype.ext
        simp }
  let r : C →* K :=
    { toFun := fun z ↦
        ⟨hnnRetract K z.1, retract_mem_of_commute_t K (by
          have h := z.2 HNNExtension.t (Set.mem_singleton HNNExtension.t)
          exact h.symm)⟩
      map_one' := by
        apply Subtype.ext
        simp
      map_mul' := fun x y ↦ by
        apply Subtype.ext
        simp }
  intro hC
  exact hK (isAcceptable_of_retract ι r (fun k ↦ by apply Subtype.ext; simp [ι, r]) hC)

end CentralizerRetraction

section MainDisproofs

private def leftRegMatrix {H : Type*} [Group H] [DecidableEq H] (g : H) : Matrix H H ℚ :=
  Matrix.of fun i j ↦ if i = g * j then 1 else 0

private theorem leftRegMatrix_one {H : Type*} [Group H] [DecidableEq H] :
    leftRegMatrix (1 : H) = 1 := by
  ext i j
  simp [leftRegMatrix, Matrix.one_apply]

private theorem leftRegMatrix_mul {H : Type*} [Group H] [Fintype H] [DecidableEq H] (g h : H) :
    leftRegMatrix g * leftRegMatrix h = leftRegMatrix (g * h) := by
  ext i j
  simp only [Matrix.mul_apply, leftRegMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (h * j)]
  · simp [mul_assoc]
  · intro k _ hk
    simp [hk]
  · intro hmem
    exact absurd (Finset.mem_univ (h * j)) hmem

private def leftRegEmbed (H : Type*) [Group H] [Fintype H] [DecidableEq H] : H →* GL H ℚ where
  toFun g :=
    ⟨leftRegMatrix g, leftRegMatrix g⁻¹,
      by rw [leftRegMatrix_mul, mul_inv_cancel, leftRegMatrix_one],
      by rw [leftRegMatrix_mul, inv_mul_cancel, leftRegMatrix_one]⟩
  map_one' := by
    apply Units.ext
    exact leftRegMatrix_one
  map_mul' g h := by
    apply Units.ext
    exact (leftRegMatrix_mul g h).symm

private theorem leftRegEmbed_injective (H : Type*) [Group H] [Fintype H] [DecidableEq H] :
    Function.Injective (leftRegEmbed H) := by
  intro g h heq
  have hval := congrArg (fun u : GL H ℚ ↦ (u : Matrix H H ℚ) g 1) heq
  simp only [leftRegEmbed, MonoidHom.coe_mk, OneHom.coe_mk, leftRegMatrix, Matrix.of_apply,
    mul_one, ↓reduceIte] at hval
  by_contra hne
  simp [hne] at hval

/-- **Disproof of literal Lemma 2.2** (`lem:centralizer`, `gen.tex:10-12`): there exists an
acceptable group `G` and an element `a : G` (of infinite order) whose centralizer
`Subgroup.centralizer {a}` is not acceptable. -/
theorem exists_isAcceptable_not_isAcceptable_centralizer :
    ∃ (G : Type) (_ : Group G) (a : G),
      IsAcceptable G ∧ ¬ IsAcceptable (Subgroup.centralizer ({a} : Set G)) := by
  classical
  let K₀ := GL (Fin 2) (GaloisField 2 2)
  let _ : DecidableEq K₀ := Classical.decEq K₀
  let _ : Fintype K₀ := Fintype.ofFinite K₀
  let emb : K₀ →* GL K₀ ℚ := leftRegEmbed K₀
  have hemb : Function.Injective emb := leftRegEmbed_injective K₀
  let K : Subgroup (GL K₀ ℚ) := emb.range
  have hM : IsAcceptable (GL K₀ ℚ) := isAcceptable_gl_charZero K₀ ℚ
  have hK : ¬ IsAcceptable K := by
    intro hacc
    have heq : K₀ ≃* K := MulEquiv.ofBijective emb.rangeRestrict
      ⟨fun x y hxy ↦ hemb (congrArg Subtype.val hxy), emb.rangeRestrict_surjective⟩
    exact not_isAcceptable_gl2_galoisField_two_two
      ((isAcceptable_iff_of_mulEquiv heq).mpr hacc)
  refine ⟨HNNExtension (GL K₀ ℚ) K K (MulEquiv.refl K), inferInstance, HNNExtension.t,
    isAcceptable_hnn_self K hM, not_isAcceptable_centralizer_t K hK⟩

/-- **Disproof of literal Lemma 2.3** (`lem:abelian-centralizer`, `gen.tex:24-26`): there exists
an acceptable group `G` and an abelian subgroup `A ≤ G` (infinite cyclic) whose centralizer
`Subgroup.centralizer (A : Set G)` is not acceptable. -/
theorem exists_isAcceptable_not_isAcceptable_abelian_centralizer :
    ∃ (G : Type) (_ : Group G) (A : Subgroup G),
      IsAcceptable G ∧ (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧
      ¬ IsAcceptable (Subgroup.centralizer (A : Set G)) := by
  obtain ⟨G, _, a, hG, hnot⟩ := exists_isAcceptable_not_isAcceptable_centralizer
  refine ⟨G, inferInstance, Subgroup.zpowers a, hG, ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    rw [← zpow_add, add_comm, zpow_add]
  · have hcent_eq : Subgroup.centralizer (Subgroup.zpowers a : Set G) =
        Subgroup.centralizer ({a} : Set G) := by
      ext g
      simp only [Subgroup.mem_centralizer_iff, SetLike.mem_coe, Subgroup.mem_zpowers_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro h x rfl
        exact h x ⟨1, zpow_one x⟩
      · rintro h _ ⟨k, rfl⟩
        have hcomm : Commute a g := h a rfl
        exact hcomm.zpow_left k
    rw [hcent_eq]
    exact hnot

end MainDisproofs

end Papers.arxiv_2303_01133

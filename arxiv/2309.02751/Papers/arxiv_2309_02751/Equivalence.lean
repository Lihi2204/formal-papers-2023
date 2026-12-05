module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nada Damljanović, Miroslav Ćirić, Jelena
   Ignjatović, "Weighted Automata over Vector Spaces", arXiv:2309.02751,
   https://arxiv.org/abs/2309.02751, DOI: https://doi.org/10.4204/EPTCS.386.7. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_2309_02751.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Equivalences Between Weighted Automaton Models (Theorems 4.1 and 4.2)

This module formalizes Section 4 (`main.tex:268-376`) of *Weighted Automata over Vector Spaces*
(`arXiv:2309.02751`):

* **Theorem 4.1** (`main.tex:273-307`): Every crisp-deterministic weighted automaton `𝒟` over `ℝ`
  can be turned into a language-equivalent weighted automaton over any vector space `V` having any
  prescribed state set `S ⊆ V` with `#S = #D`, constructed via `TauCeti.DFAO.reindex`.
* **Linearity characterization on `V ⊆ ℝ^n`** (`main.tex:312-317`): A weighted automaton over a
  subspace `V ≤ ℝ^n` is linear if and only if transitions act by right matrix multiplication
  `α ↦ α · M_x` and terminal weights act by dot product `α ↦ α · τ`.
* **Nonlinear extension remark** (`main.tex:319-324`): A linear weighted automaton on `S ⊂ ℝ^n`
  with `span(S) ≠ ℝ^n` extends to a nonlinear weighted automaton on all of `ℝ^n`.
* **Theorem 4.2** (`\label{th:lwavs.wfa}`, `main.tex:329-376`): Every finite-dimensional linear
  weighted automaton over a vector space (equipped with the maximum norm `‖·‖_∞`) can be turned
  into a completely language-equivalent weighted finite automaton, and conversely every weighted
  finite automaton can be turned into a completely language-equivalent finite-dimensional linear
  weighted automaton over a vector space via its Nerode automaton `𝒜_N`.

## Main definitions

* `Papers.arxiv_2309_02751.VectorSpaceAutomaton.ofCrispDet`: relabelling a CDWA onto a vector
  state set `S ⊆ V` via a bijection `S ≃ D`.
* `Papers.arxiv_2309_02751.VectorSpaceAutomaton.mapLinearEquiv`: transport of a WAVS along a
  linear equivalence `V ≃ₗ[ℝ] W`.
* `Papers.arxiv_2309_02751.WeightedFiniteAutomaton.nerodeAutomaton`: the Nerode automaton
  `𝒜_N` of a weighted finite automaton (`main.tex:354-362`).

## Main results

* `Papers.arxiv_2309_02751.exists_vectorSpaceAutomaton_of_crispDet`: Theorem 4.1.
* `Papers.arxiv_2309_02751.VectorSpaceAutomaton.isLinear_iff_exists_matrix_vec` and
  `Papers.arxiv_2309_02751.VectorSpaceAutomaton.isLinear_submodule_iff_exists_matrix_vec`:
  matrix/vector characterization of linearity (`main.tex:317`).
* `Papers.arxiv_2309_02751.exists_wfa_of_linear_finiteDimensional` and
  `Papers.arxiv_2309_02751.exists_linear_vectorSpaceAutomaton_of_wfa`: both directions of
  Theorem 4.2.
-/

public section

namespace Papers.arxiv_2309_02751

open scoped Matrix

/-! ### Theorem 4.1: Crisp-deterministic weighted automata as vector space automata -/

namespace VectorSpaceAutomaton

variable {X D V W : Type*}

/-- Turn a crisp-deterministic weighted automaton `𝒟 = (D, d_0, Δ, θ)` into a weighted automaton
over `V` with state set `S ⊆ V` along a bijection `φ : S ≃ D` (`main.tex:280-292`), reusing
`TauCeti.DFAO.reindex`. -/
def ofCrispDet (𝒟 : CrispDetWeightedAutomaton X D) {S : Set V} (φ : S ≃ D) :
    VectorSpaceAutomaton X V where
  states := S
  toDFAO := TauCeti.DFAO.reindex φ.symm 𝒟

@[simp]
theorem ofCrispDet_states (𝒟 : CrispDetWeightedAutomaton X D) {S : Set V} (φ : S ≃ D) :
    (ofCrispDet 𝒟 φ).states = S := by
  rfl

/-- State reached by `ofCrispDet 𝒟 φ` after reading `u` (`main.tex:296`). -/
theorem ofCrispDet_eval (𝒟 : CrispDetWeightedAutomaton X D) {S : Set V} (φ : S ≃ D)
    (u : List X) :
    ((ofCrispDet 𝒟 φ).eval u : V) = (φ.symm (𝒟.eval u) : V) := by
  rw [eval_eq]
  change ((TauCeti.DFAO.reindex φ.symm 𝒟).eval u : V) = (φ.symm (𝒟.eval u) : V)
  rw [TauCeti.DFAO.eval_reindex]

/-- `ofCrispDet 𝒟 φ` computes the same word function as `𝒟` (`main.tex:299-306`). -/
theorem ofCrispDet_behavior (𝒟 : CrispDetWeightedAutomaton X D) {S : Set V} (φ : S ≃ D) :
    (ofCrispDet 𝒟 φ).behavior = 𝒟.behavior := by
  funext u
  rw [behavior_apply, output_eq, eval_eq, CrispDetWeightedAutomaton.behavior_apply]
  exact 𝒟.output_eval_reindex φ.symm u

end VectorSpaceAutomaton

/-- **Theorem 4.1** (`main.tex:273-277`): Given a crisp-deterministic weighted automaton `𝒟` over
`ℝ` and a set `S ⊆ V` of the same cardinality as `D`, there exists a language-equivalent weighted
automaton over `V` with state set `S`. -/
theorem exists_vectorSpaceAutomaton_of_crispDet.{u, v} {X : Type u} {D V : Type v}
    (𝒟 : CrispDetWeightedAutomaton X D) (S : Set V)
    (hcard : Cardinal.mk S = Cardinal.mk D) :
    ∃ 𝒜 : VectorSpaceAutomaton X V,
      𝒜.states = S ∧ IsLanguageEquivalent 𝒜.behavior 𝒟.behavior := by
  obtain ⟨φ⟩ := Cardinal.eq.mp hcard
  refine ⟨VectorSpaceAutomaton.ofCrispDet 𝒟 φ, rfl, ?_⟩
  rw [isLanguageEquivalent_iff]
  exact VectorSpaceAutomaton.ofCrispDet_behavior 𝒟 φ

/-- Universe-polymorphic form of **Theorem 4.1** (`main.tex:273-277`) allowing `D` and `V` to live
in distinct universes via `Cardinal.lift`. -/
theorem exists_vectorSpaceAutomaton_of_crispDet_lift.{u, v, w} {X : Type u} {D : Type v}
    {V : Type w} (𝒟 : CrispDetWeightedAutomaton X D) (S : Set V)
    (hcard : Cardinal.lift.{v} (Cardinal.mk S) = Cardinal.lift.{w} (Cardinal.mk D)) :
    ∃ 𝒜 : VectorSpaceAutomaton X V,
      𝒜.states = S ∧ IsLanguageEquivalent 𝒜.behavior 𝒟.behavior := by
  obtain ⟨φ⟩ := Cardinal.lift_mk_eq'.mp hcard
  refine ⟨VectorSpaceAutomaton.ofCrispDet 𝒟 φ, rfl, ?_⟩
  rw [isLanguageEquivalent_iff]
  exact VectorSpaceAutomaton.ofCrispDet_behavior 𝒟 φ

/-! ### Transport along linear maps and linearity characterization on `V ⊆ ℝ^n` -/

namespace VectorSpaceAutomaton

variable {X V W : Type*}

/-- Transport a weighted automaton over `V` along an injective linear map `f : V →ₗ[ℝ] W` by
mapping states to `f '' 𝒜.states`. -/
noncomputable def mapLinearInj [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) (hf : Function.Injective f) (𝒜 : VectorSpaceAutomaton X V) :
    VectorSpaceAutomaton X W where
  states := f '' 𝒜.states
  toDFAO := TauCeti.DFAO.reindex (Equiv.Set.imageOfInjOn f 𝒜.states hf.injOn) 𝒜.toDFAO

@[simp]
theorem mapLinearInj_states [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) (hf : Function.Injective f) (𝒜 : VectorSpaceAutomaton X V) :
    (𝒜.mapLinearInj f hf).states = f '' 𝒜.states := by
  rfl

/-- State-set equivalence `𝒜.states ≃ (𝒜.mapLinearInj f hf).states` induced by an injective linear
map `f`. -/
noncomputable def mapLinearInjStateEquiv [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (f : V →ₗ[ℝ] W) (hf : Function.Injective f) (𝒜 : VectorSpaceAutomaton X V) :
    𝒜.states ≃ (𝒜.mapLinearInj f hf).states :=
  Equiv.Set.imageOfInjOn f 𝒜.states hf.injOn

@[simp]
theorem mapLinearInjStateEquiv_coe [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) (hf : Function.Injective f) (𝒜 : VectorSpaceAutomaton X V) (α : 𝒜.states) :
    (𝒜.mapLinearInjStateEquiv f hf α : W) = f (α : V) := by
  rfl

theorem mapLinearInj_step [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) (hf : Function.Injective f) (𝒜 : VectorSpaceAutomaton X V)
    (α : 𝒜.states) (x : X) :
    ((𝒜.mapLinearInj f hf).step (𝒜.mapLinearInjStateEquiv f hf α) x : W) = f (𝒜.step α x : V) := by
  rw [step_eq, step_eq]
  change ((TauCeti.DFAO.reindex (Equiv.Set.imageOfInjOn f 𝒜.states hf.injOn) 𝒜.toDFAO).step
    (Equiv.Set.imageOfInjOn f 𝒜.states hf.injOn α) x : W) = f (𝒜.toDFAO.step α x : V)
  rw [TauCeti.DFAO.reindex_apply_step, Equiv.symm_apply_apply]
  rfl

theorem mapLinearInj_output [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) (hf : Function.Injective f) (𝒜 : VectorSpaceAutomaton X V) (α : 𝒜.states) :
    (𝒜.mapLinearInj f hf).output (𝒜.mapLinearInjStateEquiv f hf α) = 𝒜.output α := by
  rw [output_eq, output_eq]
  change (TauCeti.DFAO.reindex (Equiv.Set.imageOfInjOn f 𝒜.states hf.injOn) 𝒜.toDFAO).output
    (Equiv.Set.imageOfInjOn f 𝒜.states hf.injOn α) = 𝒜.toDFAO.output α
  rw [TauCeti.DFAO.reindex_apply_output, Equiv.symm_apply_apply]

theorem mapLinearInj_eval [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) (hf : Function.Injective f) (𝒜 : VectorSpaceAutomaton X V) (u : List X) :
    ((𝒜.mapLinearInj f hf).eval u : W) = f (𝒜.eval u : V) := by
  rw [eval_eq, eval_eq]
  change ((TauCeti.DFAO.reindex (Equiv.Set.imageOfInjOn f 𝒜.states hf.injOn) 𝒜.toDFAO).eval u : W)
    = f (𝒜.toDFAO.eval u : V)
  rw [TauCeti.DFAO.eval_reindex]
  rfl

theorem mapLinearInj_behavior [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) (hf : Function.Injective f) (𝒜 : VectorSpaceAutomaton X V) :
    (𝒜.mapLinearInj f hf).behavior = 𝒜.behavior := by
  funext u
  rw [behavior_apply, behavior_apply, output_eq, output_eq, eval_eq, eval_eq]
  exact 𝒜.toDFAO.output_eval_reindex (Equiv.Set.imageOfInjOn f 𝒜.states hf.injOn) u

/-- Transporting along an injective linear map preserves and reflects linearity. -/
theorem mapLinearInj_isLinear_iff [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) (hf : Function.Injective f) (𝒜 : VectorSpaceAutomaton X V) :
    (𝒜.mapLinearInj f hf).IsLinear ↔ 𝒜.IsLinear := by
  let eSet : 𝒜.states ≃ (𝒜.mapLinearInj f hf).states :=
    Equiv.Set.imageOfInjOn f 𝒜.states hf.injOn
  have hspan_mem : ∀ v : Submodule.span ℝ 𝒜.states,
      f v.1 ∈ Submodule.span ℝ (𝒜.mapLinearInj f hf).states := by
    intro ⟨v, hv⟩
    rw [mapLinearInj_states, ← Submodule.map_span]
    exact ⟨v, hv, rfl⟩
  let fSpan : Submodule.span ℝ 𝒜.states →ₗ[ℝ] Submodule.span ℝ (𝒜.mapLinearInj f hf).states :=
    { toFun := fun v ↦ ⟨f v.1, hspan_mem v⟩
      map_add' := fun u v ↦ Subtype.ext (map_add f u.1 v.1)
      map_smul' := fun r v ↦ Subtype.ext (map_smul f r v.1) }
  have hfSpan_bij : Function.Bijective fSpan := by
    refine ⟨fun u v huv ↦ Subtype.ext (hf (congrArg Subtype.val huv)), fun ⟨w, hw⟩ ↦ ?_⟩
    rw [mapLinearInj_states, ← Submodule.map_span] at hw
    rcases hw with ⟨v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, rfl⟩
  let eSpan : Submodule.span ℝ 𝒜.states ≃ₗ[ℝ] Submodule.span ℝ (𝒜.mapLinearInj f hf).states :=
    LinearEquiv.ofBijective fSpan hfSpan_bij
  have heSpan_coe : ∀ v : Submodule.span ℝ 𝒜.states, (eSpan v : W) = f (v : V) := fun _ ↦ rfl
  have heSet_coe : ∀ α : 𝒜.states, (eSet α : W) = f (α : V) := fun _ ↦ rfl
  have hstep : ∀ x (α : 𝒜.states),
      ((𝒜.mapLinearInj f hf).step (eSet α) x : W) = f (𝒜.step α x : V) := by
    intro x α
    rw [step_eq, step_eq]
    change ((TauCeti.DFAO.reindex eSet 𝒜.toDFAO).step (eSet α) x : W) = f (𝒜.toDFAO.step α x : V)
    rw [TauCeti.DFAO.reindex_apply_step, Equiv.symm_apply_apply]
    rfl
  have hout : ∀ α : 𝒜.states, (𝒜.mapLinearInj f hf).output (eSet α) = 𝒜.output α := by
    intro α
    rw [output_eq, output_eq]
    change (TauCeti.DFAO.reindex eSet 𝒜.toDFAO).output (eSet α) = 𝒜.toDFAO.output α
    rw [TauCeti.DFAO.reindex_apply_output, Equiv.symm_apply_apply]
  rw [isLinear_iff, isLinear_iff]
  constructor
  · rintro ⟨hL, Θ', hΘ⟩
    refine ⟨fun x ↦ ?_, Θ'.comp eSpan.toLinearMap, fun α ↦ ?_⟩
    · obtain ⟨L, hLx⟩ := hL x
      refine ⟨eSpan.symm.toLinearMap.comp (L.comp eSpan.toLinearMap), fun α ↦ ?_⟩
      apply hf
      rw [← heSpan_coe]
      change (eSpan (eSpan.symm (L (eSpan ⟨α.1, Submodule.subset_span α.2⟩))) : W) = _
      rw [LinearEquiv.apply_symm_apply]
      have harg : eSpan ⟨α.1, Submodule.subset_span α.2⟩ =
          ⟨(eSet α).1, Submodule.subset_span (eSet α).2⟩ := Subtype.ext (heSet_coe α)
      rw [harg, hLx (eSet α), hstep]
    · have harg : eSpan ⟨α.1, Submodule.subset_span α.2⟩ =
          ⟨(eSet α).1, Submodule.subset_span (eSet α).2⟩ := Subtype.ext (heSet_coe α)
      change Θ' (eSpan ⟨α.1, Submodule.subset_span α.2⟩) = 𝒜.output α
      rw [harg, hΘ (eSet α), hout]
  · rintro ⟨hL, Θ', hΘ⟩
    refine ⟨fun x ↦ ?_, Θ'.comp eSpan.symm.toLinearMap, fun β ↦ ?_⟩
    · obtain ⟨L, hLx⟩ := hL x
      refine ⟨eSpan.toLinearMap.comp (L.comp eSpan.symm.toLinearMap), fun β ↦ ?_⟩
      obtain ⟨α, rfl⟩ := eSet.surjective β
      have harg : eSpan.symm ⟨(eSet α).1, Submodule.subset_span (eSet α).2⟩ =
          ⟨α.1, Submodule.subset_span α.2⟩ := by
        apply eSpan.injective
        rw [LinearEquiv.apply_symm_apply]
        exact Subtype.ext (heSet_coe α).symm
      change (eSpan (L (eSpan.symm ⟨(eSet α).1, Submodule.subset_span (eSet α).2⟩)) : W) = _
      rw [harg, heSpan_coe, hLx α, ← hstep]
    · obtain ⟨α, rfl⟩ := eSet.surjective β
      have harg : eSpan.symm ⟨(eSet α).1, Submodule.subset_span (eSet α).2⟩ =
          ⟨α.1, Submodule.subset_span α.2⟩ := by
        apply eSpan.injective
        rw [LinearEquiv.apply_symm_apply]
        exact Subtype.ext (heSet_coe α).symm
      change Θ' (eSpan.symm ⟨(eSet α).1, Submodule.subset_span (eSet α).2⟩) = _
      rw [harg, hΘ α, ← hout]

/-- Transport a weighted automaton along a linear equivalence `e : V ≃ₗ[ℝ] W`. -/
noncomputable def mapLinearEquiv [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W) (𝒜 : VectorSpaceAutomaton X V) : VectorSpaceAutomaton X W :=
  𝒜.mapLinearInj e.toLinearMap e.injective

theorem mapLinearEquiv_eval [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W) (𝒜 : VectorSpaceAutomaton X V) (u : List X) :
    ((𝒜.mapLinearEquiv e).eval u : W) = e (𝒜.eval u : V) :=
  𝒜.mapLinearInj_eval e.toLinearMap e.injective u

theorem mapLinearEquiv_behavior [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W) (𝒜 : VectorSpaceAutomaton X V) :
    (𝒜.mapLinearEquiv e).behavior = 𝒜.behavior :=
  𝒜.mapLinearInj_behavior e.toLinearMap e.injective

theorem mapLinearEquiv_isLinear_iff [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W) (𝒜 : VectorSpaceAutomaton X V) :
    (𝒜.mapLinearEquiv e).IsLinear ↔ 𝒜.IsLinear :=
  𝒜.mapLinearInj_isLinear_iff e.toLinearMap e.injective

/-- Matrix and vector characterization of linearity for a weighted automaton over `ι → ℝ`
(in particular `ℝ^n = Fin n → ℝ`, `main.tex:317`). -/
theorem isLinear_iff_exists_matrix_vec {ι : Type*} [Fintype ι]
    (𝒜 : VectorSpaceAutomaton X (ι → ℝ)) :
    𝒜.IsLinear ↔
      (∀ x : X, ∃ M : Matrix ι ι ℝ, ∀ α : 𝒜.states, α.1 ᵥ* M = (𝒜.step α x).1) ∧
      (∃ τ : ι → ℝ, ∀ α : 𝒜.states, α.1 ⬝ᵥ τ = 𝒜.output α) := by
  classical
  rw [isLinear_iff]
  constructor
  · rintro ⟨hL, Θ', hΘ⟩
    obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective
      (Submodule.span ℝ 𝒜.states).subtype (Submodule.ker_subtype _)
    have hP_apply : ∀ v : Submodule.span ℝ 𝒜.states, P v.1 = v := fun v ↦
      LinearMap.congr_fun hP v
    refine ⟨fun x ↦ ?_, ?_⟩
    · obtain ⟨L, hLx⟩ := hL x
      let F : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := (Submodule.span ℝ 𝒜.states).subtype.comp (L.comp P)
      refine ⟨Matrix.of fun i j ↦ F (Pi.single i 1) j, fun α ↦ ?_⟩
      ext j
      have hlin : (α.1 ᵥ* Matrix.of fun i k ↦ F (Pi.single i 1) k) j = F α.1 j := by
        have hdecomp : α.1 = ∑ i : ι, α.1 i • Pi.single i (1 : ℝ) := by
          ext k
          simp [Finset.sum_apply, Pi.single_apply]
        calc
          (α.1 ᵥ* Matrix.of fun i k ↦ F (Pi.single i 1) k) j
              = ∑ i : ι, α.1 i * F (Pi.single i 1) j := by
                  simp [Matrix.vecMul, dotProduct]
          _ = (∑ i : ι, α.1 i • F (Pi.single i 1)) j := by
                  simp [Finset.sum_apply, smul_eq_mul]
          _ = F (∑ i : ι, α.1 i • Pi.single i (1 : ℝ)) j := by
                  rw [map_sum]
                  simp [map_smul]
          _ = F α.1 j := by rw [← hdecomp]
      rw [hlin]
      change (L (P (⟨α.1, Submodule.subset_span α.2⟩ : Submodule.span ℝ 𝒜.states).1) : ι → ℝ) j = _
      rw [hP_apply, hLx α]
    · let G : (ι → ℝ) →ₗ[ℝ] ℝ := Θ'.comp P
      refine ⟨fun i ↦ G (Pi.single i 1), fun α ↦ ?_⟩
      have hdecomp : α.1 = ∑ i : ι, α.1 i • Pi.single i (1 : ℝ) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      calc
        α.1 ⬝ᵥ (fun i ↦ G (Pi.single i 1))
            = ∑ i : ι, α.1 i * G (Pi.single i 1) := rfl
        _ = G (∑ i : ι, α.1 i • Pi.single i (1 : ℝ)) := by
              rw [map_sum]
              simp [map_smul, smul_eq_mul]
        _ = G α.1 := by rw [← hdecomp]
        _ = Θ' (P (⟨α.1, Submodule.subset_span α.2⟩ : Submodule.span ℝ 𝒜.states).1) := rfl
        _ = 𝒜.output α := by rw [hP_apply, hΘ α]
  · rintro ⟨hM, τ, hτ⟩
    refine ⟨fun x ↦ ?_, ?_⟩
    · obtain ⟨M, hMx⟩ := hM x
      let F : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
        { toFun := fun v ↦ v ᵥ* M
          map_add' := fun u v ↦ by
            funext j
            simp [Matrix.vecMul, add_dotProduct]
          map_smul' := fun r v ↦ Matrix.smul_vecMul r v M }
      have hinv : ∀ v ∈ Submodule.span ℝ 𝒜.states, F v ∈ Submodule.span ℝ 𝒜.states := by
        intro v hv
        refine Submodule.span_induction (p := fun w _ ↦ F w ∈ Submodule.span ℝ 𝒜.states)
          ?_ ?_ ?_ ?_ hv
        · intro α hα
          change α ᵥ* M ∈ Submodule.span ℝ 𝒜.states
          rw [hMx ⟨α, hα⟩]
          exact Submodule.subset_span (𝒜.step ⟨α, hα⟩ x).2
        · simp [map_zero]
        · intro u v _ _ hu hv
          rw [map_add]
          exact Submodule.add_mem _ hu hv
        · intro r u _ hu
          rw [map_smul]
          exact Submodule.smul_mem _ r hu
      refine ⟨F.restrict hinv, fun α ↦ ?_⟩
      exact hMx α
    · let G : (ι → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun v ↦ v ⬝ᵥ τ
          map_add' := fun u v ↦ add_dotProduct u v τ
          map_smul' := fun r v ↦ smul_dotProduct r v τ }
      refine ⟨G.comp (Submodule.span ℝ 𝒜.states).subtype, fun α ↦ ?_⟩
      exact hτ α

/-- Matrix and vector characterization of linearity for a weighted automaton over any subspace
`V ≤ (ι → ℝ)` (`main.tex:317`). -/
theorem isLinear_submodule_iff_exists_matrix_vec {ι : Type*} [Fintype ι]
    {V : Submodule ℝ (ι → ℝ)} (𝒜 : VectorSpaceAutomaton X V) :
    𝒜.IsLinear ↔
      (∀ x : X, ∃ M : Matrix ι ι ℝ, ∀ α : 𝒜.states, (α.1 : ι → ℝ) ᵥ* M = ((𝒜.step α x).1 : ι → ℝ))
      ∧ (∃ τ : ι → ℝ, ∀ α : 𝒜.states, (α.1 : ι → ℝ) ⬝ᵥ τ = 𝒜.output α) := by
  let ℬ := 𝒜.mapLinearInj V.subtype Subtype.val_injective
  rw [← 𝒜.mapLinearInj_isLinear_iff V.subtype Subtype.val_injective,
    isLinear_iff_exists_matrix_vec]
  let eSet : 𝒜.states ≃ ℬ.states :=
    Equiv.Set.imageOfInjOn V.subtype 𝒜.states Subtype.val_injective.injOn
  have hstep : ∀ x (α : 𝒜.states), (ℬ.step (eSet α) x : ι → ℝ) = ((𝒜.step α x).1 : ι → ℝ) := by
    intro x α
    rw [step_eq, step_eq]
    change ((TauCeti.DFAO.reindex eSet 𝒜.toDFAO).step (eSet α) x : ι → ℝ) = _
    rw [TauCeti.DFAO.reindex_apply_step, Equiv.symm_apply_apply]
    rfl
  have hout : ∀ α : 𝒜.states, ℬ.output (eSet α) = 𝒜.output α := by
    intro α
    rw [output_eq, output_eq]
    change (TauCeti.DFAO.reindex eSet 𝒜.toDFAO).output (eSet α) = _
    rw [TauCeti.DFAO.reindex_apply_output, Equiv.symm_apply_apply]
  have hval : ∀ α : 𝒜.states, (eSet α : ι → ℝ) = (α.1 : ι → ℝ) := fun _ ↦ rfl
  constructor
  · rintro ⟨hM, τ, hτ⟩
    refine ⟨fun x ↦ ?_, τ, fun α ↦ ?_⟩
    · obtain ⟨M, hMx⟩ := hM x
      refine ⟨M, fun α ↦ ?_⟩
      rw [← hval α, ← hstep x α]
      exact hMx (eSet α)
    · rw [← hval α, ← hout α]
      exact hτ (eSet α)
  · rintro ⟨hM, τ, hτ⟩
    refine ⟨fun x ↦ ?_, τ, fun β ↦ ?_⟩
    · obtain ⟨M, hMx⟩ := hM x
      refine ⟨M, fun β ↦ ?_⟩
      obtain ⟨α, rfl⟩ := eSet.surjective β
      rw [hval α, hstep x α]
      exact hMx α
    · obtain ⟨α, rfl⟩ := eSet.surjective β
      rw [hval α, hout α]
      exact hτ α

/-- Remark (`main.tex:319-324`): Any linear weighted automaton `𝒜` over `ℝ^n` whose state set `S`
does not span `ℝ^n` can be extended to a nonlinear weighted automaton `𝒜''` with state set all of
`ℝ^n` that agrees with `𝒜` on `S` (and hence is completely language-equivalent to `𝒜`), provided
the alphabet `X` is nonempty. -/
theorem exists_nonlinear_extension_of_span_ne_top [Nonempty X] {n : ℕ}
    (𝒜 : VectorSpaceAutomaton X (Fin n → ℝ)) (hlin : 𝒜.IsLinear)
    (hspan : Submodule.span ℝ 𝒜.states ≠ ⊤) :
    ∃ 𝒜' : VectorSpaceAutomaton X (Fin n → ℝ),
      𝒜'.states = Set.univ ∧
      ¬ 𝒜'.IsLinear ∧
      IsCompletelyLanguageEquivalent 𝒜'.behavior 𝒜'.generated 𝒜.behavior 𝒜.generated := by
  classical
  obtain ⟨hL, Θ', hΘ⟩ := (isLinear_iff 𝒜).mp hlin
  choose L hLx using hL
  let 𝒜' : VectorSpaceAutomaton X (Fin n → ℝ) :=
    { states := Set.univ
      toDFAO :=
        { start := ⟨𝒜.init.1, trivial⟩
          step := fun α x ↦
            if h : α.1 ∈ Submodule.span ℝ 𝒜.states then
              ⟨(L x ⟨α.1, h⟩ : Fin n → ℝ), trivial⟩
            else
              ⟨fun i ↦ (α.1 i) ^ 2, trivial⟩
          output := fun α ↦
            if h : α.1 ∈ Submodule.span ℝ 𝒜.states then
              Θ' ⟨α.1, h⟩
            else 0 } }
  have heval : ∀ u : List X, (𝒜'.eval u : Fin n → ℝ) = (𝒜.eval u : Fin n → ℝ) := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      rw [eval_nil, eval_nil, init_eq]
    | append_singleton u x ih =>
      rw [eval_append_singleton, eval_append_singleton, step_eq]
      have hmem : (𝒜'.eval u).1 ∈ Submodule.span ℝ 𝒜.states := by
        rw [ih]
        exact Submodule.subset_span (𝒜.eval u).2
      dsimp only [𝒜']
      split_ifs with h
      · have harg : (⟨(𝒜'.eval u).1, h⟩ : Submodule.span ℝ 𝒜.states) =
            ⟨(𝒜.eval u).1, Submodule.subset_span (𝒜.eval u).2⟩ := Subtype.ext ih
        exact (congrArg (fun z ↦ (L x z : Fin n → ℝ)) harg).trans (hLx x (𝒜.eval u))
      · exact (h hmem).elim
  have hbeh : 𝒜'.behavior = 𝒜.behavior := by
    funext u
    rw [behavior_apply, behavior_apply, output_eq]
    have hmem : (𝒜'.eval u).1 ∈ Submodule.span ℝ 𝒜.states := by
      rw [heval u]
      exact Submodule.subset_span (𝒜.eval u).2
    dsimp only [𝒜']
    split_ifs with h
    · have harg : (⟨(𝒜'.eval u).1, h⟩ : Submodule.span ℝ 𝒜.states) =
          ⟨(𝒜.eval u).1, Submodule.subset_span (𝒜.eval u).2⟩ := Subtype.ext (heval u)
      exact (congrArg Θ' harg).trans (hΘ (𝒜.eval u))
    · exact (h hmem).elim
  have hgen : 𝒜'.generated = 𝒜.generated := by
    funext u
    rw [generated_apply, generated_apply, heval u]
  have hnotlin : ¬ 𝒜'.IsLinear := by
    intro hlin'
    obtain ⟨hM, _⟩ := (isLinear_iff_exists_matrix_vec 𝒜').mp hlin'
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨M, hMx⟩ := hM x₀
    have hv : ∃ v : Fin n → ℝ, v ∉ Submodule.span ℝ 𝒜.states := by
      by_contra hall
      push Not at hall
      exact hspan (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨v, hv⟩ := hv
    have hv_ne : v ≠ 0 := fun h0 ↦ hv (h0 ▸ Submodule.zero_mem _)
    have h2v : (2 : ℝ) • v ∉ Submodule.span ℝ 𝒜.states := by
      intro hmem
      have h1 : ((2 : ℝ)⁻¹ • ((2 : ℝ) • v)) ∈ Submodule.span ℝ 𝒜.states :=
        Submodule.smul_mem _ _ hmem
      rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h1
      exact hv h1
    have eq1 : v ᵥ* M = fun i ↦ (v i) ^ 2 := by
      have h := hMx ⟨v, trivial⟩
      rw [step_eq] at h
      dsimp only [𝒜'] at h
      split_ifs at h
      exact h
    have eq2 : ((2 : ℝ) • v) ᵥ* M = fun i ↦ (((2 : ℝ) • v) i) ^ 2 := by
      have h := hMx ⟨(2 : ℝ) • v, trivial⟩
      rw [step_eq] at h
      dsimp only [𝒜'] at h
      split_ifs at h
      exact h
    rw [Matrix.smul_vecMul, eq1] at eq2
    obtain ⟨i, hi⟩ : ∃ i : Fin n, v i ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hv_ne (funext h0)
    have hcoord := congrFun eq2 i
    simp only [Pi.smul_apply, smul_eq_mul] at hcoord
    have hpos : 0 < (v i) ^ 2 := sq_pos_of_ne_zero hi
    nlinarith
  refine ⟨𝒜', rfl, hnotlin, ?_⟩
  rw [isCompletelyLanguageEquivalent_iff]
  exact ⟨hbeh, hgen⟩

end VectorSpaceAutomaton

/-! ### Theorem 4.2 (Forward direction): Finite-dimensional linear WAVS → WFA -/

/-- **Theorem 4.2, forward direction on `ι → ℝ`** (`\label{th:lwavs.wfa}`, `main.tex:329-352`):
Every linear weighted automaton over `ι → ℝ` (for finite `ι`, with its canonical maximum norm
`‖·‖_∞`) can be turned into a completely language-equivalent weighted finite automaton with state
type `ι`. -/
theorem exists_wfa_of_linear_pi {X ι : Type*} [Fintype ι]
    (𝒜 : VectorSpaceAutomaton X (ι → ℝ)) (hlin : 𝒜.IsLinear) :
    ∃ ℬ : WeightedFiniteAutomaton X ι,
      IsCompletelyLanguageEquivalent ℬ.behavior ℬ.generated 𝒜.behavior 𝒜.generated := by
  obtain ⟨hM, τ, hτ⟩ := (VectorSpaceAutomaton.isLinear_iff_exists_matrix_vec 𝒜).mp hlin
  choose M hMx using hM
  let ℬ : WeightedFiniteAutomaton X ι :=
    { lam := 𝒜.init.1
      mu := M
      gam := τ }
  have hstate : ∀ u : List X, ℬ.stateVec u = (𝒜.eval u).1 := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      rw [WeightedFiniteAutomaton.stateVec_nil, VectorSpaceAutomaton.eval_nil]
    | append_singleton u x ih =>
      rw [WeightedFiniteAutomaton.stateVec_append_singleton, ih,
        VectorSpaceAutomaton.eval_append_singleton]
      exact hMx x (𝒜.eval u)
  refine ⟨ℬ, ?_⟩
  rw [isCompletelyLanguageEquivalent_iff]
  refine ⟨?_, ?_⟩
  · funext u
    rw [WeightedFiniteAutomaton.behavior_eq_stateVec_dotProduct, hstate u,
      VectorSpaceAutomaton.behavior_apply]
    exact hτ (𝒜.eval u)
  · funext u
    rw [WeightedFiniteAutomaton.generated_apply, VectorSpaceAutomaton.generated_apply, hstate u]

/-- **Theorem 4.2, forward direction on `ℝ^n`** (`\label{th:lwavs.wfa}`, `main.tex:329-352`)
producing a weighted finite automaton on `Fin n`. -/
theorem exists_wfa_of_linear_fin {X : Type*} {n : ℕ}
    (𝒜 : VectorSpaceAutomaton X (Fin n → ℝ)) (hlin : 𝒜.IsLinear) :
    ∃ ℬ : WeightedFiniteAutomaton X (Fin n),
      IsCompletelyLanguageEquivalent ℬ.behavior ℬ.generated 𝒜.behavior 𝒜.generated :=
  exists_wfa_of_linear_pi 𝒜 hlin

/-- **Theorem 4.2, forward direction with guaranteed nonempty WFA state space** (`main.tex:182`,
`329-352`): even when `n = 0`, the resulting weighted finite automaton has nonempty finite state
space `Fin (max n 1)`. -/
theorem exists_nonempty_wfa_of_linear_fin {X : Type*} {n : ℕ}
    (𝒜 : VectorSpaceAutomaton X (Fin n → ℝ)) (hlin : 𝒜.IsLinear) :
    ∃ ℬ : WeightedFiniteAutomaton X (Fin (max n 1)),
      IsCompletelyLanguageEquivalent ℬ.behavior ℬ.generated 𝒜.behavior 𝒜.generated := by
  cases n with
  | zero =>
    obtain ⟨ℬ₀, hcomp⟩ := exists_wfa_of_linear_fin 𝒜 hlin
    obtain ⟨hbeh, hgen⟩ := (isCompletelyLanguageEquivalent_iff _ _ _ _).mp hcomp
    let ℬ : WeightedFiniteAutomaton X (Fin 1) :=
      { lam := 0
        mu := fun _ ↦ 0
        gam := 0 }
    have hstate0 : ∀ u : List X, ℬ.stateVec u = 0 := by
      intro u
      induction u using List.reverseRecOn with
      | nil =>
        rw [WeightedFiniteAutomaton.stateVec_nil]
      | append_singleton u x ih =>
        rw [WeightedFiniteAutomaton.stateVec_append_singleton, ih]
        simp [ℬ]
    have hbeh0 : ∀ u : List X, ℬ₀.behavior u = 0 := by
      intro u
      rw [WeightedFiniteAutomaton.behavior_eq_stateVec_dotProduct]
      simp [dotProduct]
    have hgen0 : ∀ u : List X, ℬ₀.generated u = 0 := by
      intro u
      rw [WeightedFiniteAutomaton.generated_apply]
      simp [Subsingleton.elim (ℬ₀.stateVec u) 0]
    refine ⟨ℬ, ?_⟩
    rw [isCompletelyLanguageEquivalent_iff]
    refine ⟨?_, ?_⟩
    · funext u
      rw [WeightedFiniteAutomaton.behavior_eq_stateVec_dotProduct, hstate0 u, ← hbeh, hbeh0 u]
      simp [dotProduct]
    · funext u
      rw [WeightedFiniteAutomaton.generated_apply, hstate0 u, ← hgen, hgen0 u, norm_zero]
  | succ k =>
    have hmax : max (k + 1) 1 = k + 1 := Nat.max_eq_left (Nat.succ_le_succ (Nat.zero_le k))
    rw [hmax]
    exact exists_wfa_of_linear_fin 𝒜 hlin

/-- **Theorem 4.2, forward direction for an arbitrary finite-dimensional real vector space `V`**
(`main.tex:120, 261, 329-352`): given a coordinate isomorphism `e : V ≃ₗ[ℝ] (Fin n → ℝ)` defining
the maximum norm `v ↦ ‖e v‖` on `V`, every linear weighted automaton over `V` has a completely
language-equivalent weighted finite automaton on `Fin n`. -/
theorem exists_wfa_of_linear_finiteDimensional {X V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (e : V ≃ₗ[ℝ] (Fin n → ℝ))
    (𝒜 : VectorSpaceAutomaton X V) (hlin : 𝒜.IsLinear) :
    ∃ ℬ : WeightedFiniteAutomaton X (Fin n),
      IsCompletelyLanguageEquivalent ℬ.behavior ℬ.generated
        𝒜.behavior (fun u ↦ ‖e (𝒜.eval u).1‖) := by
  have hlin' : (𝒜.mapLinearEquiv e).IsLinear := (𝒜.mapLinearEquiv_isLinear_iff e).mpr hlin
  obtain ⟨ℬ, hcomp⟩ := exists_wfa_of_linear_fin (𝒜.mapLinearEquiv e) hlin'
  obtain ⟨hbeh, hgen⟩ := (isCompletelyLanguageEquivalent_iff _ _ _ _).mp hcomp
  refine ⟨ℬ, ?_⟩
  rw [isCompletelyLanguageEquivalent_iff]
  refine ⟨?_, ?_⟩
  · rw [hbeh, 𝒜.mapLinearEquiv_behavior e]
  · funext u
    have hu := congrFun hgen u
    rw [VectorSpaceAutomaton.generated_apply, VectorSpaceAutomaton.mapLinearEquiv_eval] at hu
    exact hu

/-- Basis-indexed variant of **Theorem 4.2 (forward direction)** for any finite-dimensional real
vector space `V` with basis `b : Module.Basis (Fin n) ℝ V` (`main.tex:329-352`). -/
theorem exists_wfa_of_linear_basis {X V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (b : Module.Basis (Fin n) ℝ V)
    (𝒜 : VectorSpaceAutomaton X V) (hlin : 𝒜.IsLinear) :
    ∃ ℬ : WeightedFiniteAutomaton X (Fin n),
      IsCompletelyLanguageEquivalent ℬ.behavior ℬ.generated
        𝒜.behavior (fun u ↦ ‖b.equivFun (𝒜.eval u).1‖) :=
  exists_wfa_of_linear_finiteDimensional b.equivFun 𝒜 hlin

/-! ### Theorem 4.2 (Converse direction): WFA → Nerode automaton (finite-dimensional linear WAVS) -/

namespace WeightedFiniteAutomaton

variable {X A : Type*}

/-- The **Nerode automaton** `𝒜_N = (S_N, σ^N, δ^N, Θ^N)` of a weighted finite automaton `𝒜` over
the finite-dimensional vector space `A → ℝ` (`main.tex:354-362`):
* `S_N = {σ_u | u ∈ X*}`,
* `σ^N = σ = σ_ε`,
* `δ^N(α, x) = α · M_x`,
* `Θ^N(α) = α · τ`. -/
def nerodeAutomaton [Fintype A] (𝒜 : WeightedFiniteAutomaton X A) :
    VectorSpaceAutomaton X (A → ℝ) where
  states := Set.range 𝒜.stateVec
  toDFAO :=
    { start := ⟨𝒜.lam, [], 𝒜.stateVec_nil⟩
      step := fun α x ↦ ⟨α.1 ᵥ* 𝒜.mu x, by
        rcases α.2 with ⟨u, hu⟩
        exact ⟨u ++ [x], by rw [stateVec_append_singleton, hu]⟩⟩
      output := fun α ↦ α.1 ⬝ᵥ 𝒜.gam }

@[simp]
theorem nerodeAutomaton_states [Fintype A] (𝒜 : WeightedFiniteAutomaton X A) :
    𝒜.nerodeAutomaton.states = Set.range 𝒜.stateVec := by
  rfl

/-- Running the Nerode automaton on a word `u` reaches the state vector `σ_u` (`main.tex:367`). -/
theorem nerodeAutomaton_eval [Fintype A] (𝒜 : WeightedFiniteAutomaton X A) (u : List X) :
    (𝒜.nerodeAutomaton.eval u : A → ℝ) = 𝒜.stateVec u := by
  induction u using List.reverseRecOn with
  | nil =>
    rw [VectorSpaceAutomaton.eval_nil, VectorSpaceAutomaton.init_eq, stateVec_nil]
    rfl
  | append_singleton u x ih =>
    rw [VectorSpaceAutomaton.eval_append_singleton, VectorSpaceAutomaton.step_eq,
      stateVec_append_singleton]
    change (𝒜.nerodeAutomaton.eval u : A → ℝ) ᵥ* 𝒜.mu x = 𝒜.stateVec u ᵥ* 𝒜.mu x
    rw [ih]

/-- The Nerode automaton of a weighted finite automaton is linear (`main.tex:354-363`). -/
theorem nerodeAutomaton_isLinear [Fintype A] (𝒜 : WeightedFiniteAutomaton X A) :
    𝒜.nerodeAutomaton.IsLinear := by
  rw [VectorSpaceAutomaton.isLinear_iff_exists_matrix_vec]
  refine ⟨fun x ↦ ⟨𝒜.mu x, fun α ↦ ?_⟩, 𝒜.gam, fun α ↦ ?_⟩
  · rw [VectorSpaceAutomaton.step_eq]
    rfl
  · rw [VectorSpaceAutomaton.output_eq]
    rfl

/-- The Nerode automaton computes the same word function as `𝒜` (`main.tex:365-368`). -/
theorem nerodeAutomaton_behavior [Fintype A] (𝒜 : WeightedFiniteAutomaton X A) :
    𝒜.nerodeAutomaton.behavior = 𝒜.behavior := by
  funext u
  rw [VectorSpaceAutomaton.behavior_apply, VectorSpaceAutomaton.output_eq]
  change (𝒜.nerodeAutomaton.eval u : A → ℝ) ⬝ᵥ 𝒜.gam = 𝒜.behavior u
  rw [nerodeAutomaton_eval, behavior_eq_stateVec_dotProduct]

/-- The Nerode automaton generates the same function `⟦𝒜⟧_g` as `𝒜` (`main.tex:369-374`). -/
theorem nerodeAutomaton_generated [Fintype A] (𝒜 : WeightedFiniteAutomaton X A) :
    𝒜.nerodeAutomaton.generated = 𝒜.generated := by
  funext u
  rw [VectorSpaceAutomaton.generated_apply, generated_apply, nerodeAutomaton_eval]

end WeightedFiniteAutomaton

/-- **Theorem 4.2, converse direction** (`\label{th:lwavs.wfa}`, `main.tex:332, 354-376`):
Every weighted finite automaton `𝒜` can be turned into a completely language-equivalent
finite-dimensional linear weighted automaton over `A → ℝ` (namely its Nerode automaton `𝒜_N`). -/
theorem exists_linear_vectorSpaceAutomaton_of_wfa {X A : Type*} [Fintype A]
    (𝒜 : WeightedFiniteAutomaton X A) :
    ∃ ℬ : VectorSpaceAutomaton X (A → ℝ),
      ℬ.IsLinear ∧
      IsCompletelyLanguageEquivalent ℬ.behavior ℬ.generated 𝒜.behavior 𝒜.generated := by
  refine ⟨𝒜.nerodeAutomaton, 𝒜.nerodeAutomaton_isLinear, ?_⟩
  rw [isCompletelyLanguageEquivalent_iff]
  exact ⟨𝒜.nerodeAutomaton_behavior, 𝒜.nerodeAutomaton_generated⟩

/-- **Theorem 4.2, converse direction over `ℝ^n`** (`main.tex:354-376`): for a weighted finite
automaton on `n` states (`Fintype.card A = n`), there is a completely language-equivalent linear
weighted automaton over `Fin n → ℝ`. -/
theorem exists_linear_fin_vectorSpaceAutomaton_of_wfa {X A : Type*} [Fintype A] {n : ℕ}
    (hcard : Fintype.card A = n) (𝒜 : WeightedFiniteAutomaton X A) :
    ∃ ℬ : VectorSpaceAutomaton X (Fin n → ℝ),
      ℬ.IsLinear ∧
      IsCompletelyLanguageEquivalent ℬ.behavior ℬ.generated 𝒜.behavior 𝒜.generated := by
  let e : A ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let linE : (A → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e.symm
  let ℬ : VectorSpaceAutomaton X (Fin n → ℝ) := 𝒜.nerodeAutomaton.mapLinearEquiv linE
  refine ⟨ℬ, (𝒜.nerodeAutomaton.mapLinearEquiv_isLinear_iff linE).mpr 𝒜.nerodeAutomaton_isLinear,
    ?_⟩
  rw [isCompletelyLanguageEquivalent_iff]
  refine ⟨?_, ?_⟩
  · rw [𝒜.nerodeAutomaton.mapLinearEquiv_behavior linE, 𝒜.nerodeAutomaton_behavior]
  · funext u
    rw [VectorSpaceAutomaton.generated_apply, WeightedFiniteAutomaton.generated_apply,
      VectorSpaceAutomaton.mapLinearEquiv_eval, 𝒜.nerodeAutomaton_eval]
    simp only [Pi.norm_def, linE, LinearEquiv.funCongrLeft_apply]
    congr 1
    apply le_antisymm
    · refine Finset.sup_le fun j _ ↦ ?_
      exact Finset.le_sup (f := fun a ↦ ‖𝒜.stateVec u a‖₊) (Finset.mem_univ (e.symm j))
    · refine Finset.sup_le fun a _ ↦ ?_
      simpa using Finset.le_sup (f := fun j ↦ ‖𝒜.stateVec u (e.symm j)‖₊) (Finset.mem_univ (e a))

end Papers.arxiv_2309_02751

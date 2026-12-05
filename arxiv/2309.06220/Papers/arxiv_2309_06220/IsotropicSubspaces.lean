module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Fisher, Mengzhen Liu, "Minimisation of
   2-coverings of genus 2 Jacobians", arXiv:2309.06220, https://arxiv.org/abs/2309.06220, DOI:
   https://doi.org/10.1007/s00229-024-01602-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2309_06220.IsotropicNormalForms
public import Papers.arxiv_2309_06220.Models

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Isotropic Subspaces for the Klein Quadric, Segre Rulings, and Codimension-One Bounds

Characteristic-free structure of totally isotropic subspaces for the Klein quadratic form `kleinG`
over arbitrary fields `k`, including the dimension bound `dim W ≤ 3`, self-orthogonality of
`3`-dimensional `G`-isotropic subspaces, classification of `3`-dimensional `G`-isotropic subspaces
containing coordinate planes, the Segre quadric bijection and ruling classification for common
`3`-dimensional isotropic subspaces inside `⟨e_{12}, e_{13}, e_{23}, e_{14}, e_{24}⟩`, and the
characteristic-free bound of at most two codimension-`1` isotropic subspaces of any non-isotropic
subspace, proved under standard Lean axioms from Tom Fisher and Mengzhen Liu, *Minimisation of
2-coverings of genus 2 Jacobians* (`arXiv:2309.06220`, Sections 3 and 5).

## Main declarations

* `finrank_le_three_of_isTotallyIsotropic_kleinG`, `orthoG_eq_self_of_finrank_eq_three`
* `two_three_dim_isotropic_containing_e01`, `two_three_dim_isotropic_containing_e02`,
  `two_three_dim_isotropic_containing_e03`, `three_dim_isotropic_containing_e02_or_e03`
* `e0_mem_of_isTotallyIsotropic_three_le_span04`, `apply_e0_eq_zero_of_common_isotropic`,
  `step2LinPart`, `step2QuadPart`, `apply_eq_z0_mul_step2LinPart_add_step2QuadPart`
* `segreQuad`, `step2ToLine`, `step2FromLine`, `step2CommonIsotropicSet`, `step2SegreLineSet`,
  `step2CommonIsotropicEquiv`, `segreLineLeft`, `segreLineRight`, `isSegreLine_iff_ruling`
* `codimOneIsotropicSetOf`, `codimOneIsotropicSet`, `exists_linear_factor_of_codimOneIsotropic`,
  `le_ker_or_le_ker_of_forall_eq_mul`, `finite_codimOneIsotropicSet`,
  `ncard_codimOneIsotropicSet_le_two`
* `codimOneIsotropicSet_span_e0_e1_add_e2_e3`, `codimOneIsotropicSet_span_e0_add_e1_e2_e3`,
  `codimOneIsotropicSet_span_e0_e2_e3`

## Source correspondence

`main.tex` (`arXiv:2309.06220`): Section 3 (Remarks 3.3 and 3.4,
lines 493–529) and Section 5 (Cases 4–7, lines 822–916). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2309_06220

open scoped Matrix

/-! ### 1. Dimension Bound, Self-Orthogonality, and Coordinate Planes -/

section GIsotropicSubspaces

/-- Orthogonal complement `orthoG` reverses inclusion of subspaces. -/
theorem orthoG_anti {k : Type*} [Field k] {U V : Submodule k (Fin 6 → k)} (h : U ≤ V) :
    orthoG V ≤ orthoG U := by
  intro z hz
  rw [mem_orthoG_iff] at hz ⊢
  exact fun w hw ↦ hz w (h hw)

/-- Every totally `G`-isotropic subspace is contained in its `G`-orthogonal complement. -/
theorem le_orthoG_of_isTotallyIsotropic_kleinG {k : Type*} [Field k]
    {W : Submodule k (Fin 6 → k)} (hiso : QuadraticMap.IsTotallyIsotropic (kleinG k) W) :
    W ≤ orthoG W := by
  intro z hz
  rw [mem_orthoG_iff]
  exact fun _ hw ↦ hiso.polar_eq_zero hz hw

/-- Every totally `G`-isotropic subspace of `Fin 6 → k` has dimension at most `3`. -/
theorem finrank_le_three_of_isTotallyIsotropic_kleinG {k : Type*} [Field k]
    (W : Submodule k (Fin 6 → k)) (hiso : QuadraticMap.IsTotallyIsotropic (kleinG k) W) :
    Module.finrank k W ≤ 3 := by
  have hle := Submodule.finrank_mono (le_orthoG_of_isTotallyIsotropic_kleinG hiso)
  have hsum := finrank_orthoG_add W
  omega

/-- Every `3`-dimensional totally `G`-isotropic subspace equals its `G`-orthogonal complement. -/
theorem orthoG_eq_self_of_finrank_eq_three {k : Type*} [Field k]
    (W : Submodule k (Fin 6 → k)) (hiso : QuadraticMap.IsTotallyIsotropic (kleinG k) W)
    (hW : Module.finrank k W = 3) : orthoG W = W :=
  (Submodule.eq_of_le_of_finrank_eq (le_orthoG_of_isTotallyIsotropic_kleinG hiso)
    (by have := finrank_orthoG_add W; omega)).symm

private theorem span2_eq_spanFin6 {k : Type*} [Field k] (i j : Fin 6) :
    Submodule.span k {(Pi.single i (1 : k) : Fin 6 → k), Pi.single j 1} = spanFin6 {i, j} := by
  rw [spanFin6_def]; congr 1; ext; simp

private theorem span3_eq_spanFin6 {k : Type*} [Field k] (i j l : Fin 6) :
    Submodule.span k {(Pi.single i (1 : k) : Fin 6 → k), Pi.single j 1, Pi.single l 1} =
      spanFin6 {i, j, l} := by
  rw [spanFin6_def]; congr 1; ext; simp

private theorem finrank_span2_single {k : Type*} [Field k] {i j : Fin 6} (hij : i ≠ j) :
    Module.finrank k
      (Submodule.span k {(Pi.single i (1 : k) : Fin 6 → k), Pi.single j 1}) = 2 := by
  rw [span2_eq_spanFin6, finrank_spanFin6, Finset.card_pair hij]

private theorem finrank_span3_single {k : Type*} [Field k] {i j l : Fin 6}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    Module.finrank k
      (Submodule.span k
        {(Pi.single i (1 : k) : Fin 6 → k), Pi.single j 1, Pi.single l 1}) = 3 := by
  rw [span3_eq_spanFin6, finrank_spanFin6, Finset.card_insert_of_notMem,
    Finset.card_pair hjl]
  simp [hij, hil]

private theorem isTotallyIsotropic_spanFin6_of_vanish {k : Type*} [Field k]
    (s : Finset (Fin 6)) (h : ∀ z : Fin 6 → k, (∀ i, i ∉ s → z i = 0) → kleinG k z = 0) :
    QuadraticMap.IsTotallyIsotropic (kleinG k) (spanFin6 s) := by
  rw [QuadraticMap.isTotallyIsotropic_iff]
  exact fun z hz ↦ h z ((mem_spanFin6_iff s z).mp hz)

private theorem three_dim_isotropic_containing_pair {k : Type*} [Field k]
    {i₀ i₁ p q : Fin 6} (hi : i₀ ≠ i₁) (hp0 : i₀ ≠ p) (hp1 : i₁ ≠ p)
    (hq0 : i₀ ≠ q) (hq1 : i₁ ≠ q)
    (hisop : QuadraticMap.IsTotallyIsotropic (kleinG k) (spanFin6 {i₀, i₁, p}))
    (hisoq : QuadraticMap.IsTotallyIsotropic (kleinG k) (spanFin6 {i₀, i₁, q}))
    (hred : ∀ (W : Submodule k (Fin 6 → k)), QuadraticMap.IsTotallyIsotropic (kleinG k) W →
      Pi.single i₀ (1 : k) ∈ W → Pi.single i₁ (1 : k) ∈ W →
      ∀ w ∈ W, w i₀ = 0 → w i₁ = 0 →
        (∀ m : Fin 6, m ≠ p → m ≠ q → w m = 0) ∧ w p * w q = 0)
    (W : Submodule k (Fin 6 → k)) :
    (Module.finrank k W = 3 ∧ QuadraticMap.IsTotallyIsotropic (kleinG k) W ∧
      Submodule.span k {Pi.single i₀ 1, Pi.single i₁ 1} ≤ W) ↔
      W = Submodule.span k {Pi.single i₀ 1, Pi.single i₁ 1, Pi.single p 1} ∨
        W = Submodule.span k {Pi.single i₀ 1, Pi.single i₁ 1, Pi.single q 1} := by
  let S₂ := Submodule.span k {(Pi.single i₀ (1 : k) : Fin 6 → k), Pi.single i₁ 1}
  constructor
  · rintro ⟨hW, hiso, hle⟩
    have he0 : Pi.single i₀ (1 : k) ∈ W := hle (Submodule.subset_span (by simp))
    have he1 : Pi.single i₁ (1 : k) ∈ W := hle (Submodule.subset_span (by simp))
    obtain ⟨w, hw_mem, hw_nmem⟩ := IsConcreteLE.not_le_iff_exists.mp (fun hle' : W ≤ S₂ ↦ by
      have := (Submodule.finrank_mono hle').trans_eq (finrank_span2_single hi); omega)
    let w' : Fin 6 → k := w - w i₀ • Pi.single i₀ 1 - w i₁ • Pi.single i₁ 1
    have hw'_mem : w' ∈ W :=
      W.sub_mem (W.sub_mem hw_mem (W.smul_mem _ he0)) (W.smul_mem _ he1)
    have hw'_ne : w' ≠ 0 := fun h0 ↦ hw_nmem <| by
      rw [show w = w' + w i₀ • Pi.single i₀ 1 + w i₁ • Pi.single i₁ 1 by dsimp [w']; abel,
        h0, zero_add]
      exact S₂.add_mem (S₂.smul_mem _ (Submodule.subset_span (by simp)))
        (S₂.smul_mem _ (Submodule.subset_span (by simp)))
    have hw'0 : w' i₀ = 0 := by simp [w', hi]
    have hw'1 : w' i₁ = 0 := by simp [w', hi.symm]
    obtain ⟨hother, hmul⟩ := hred W hiso he0 he1 w' hw'_mem hw'0 hw'1
    have hfin (r : Fin 6) (hr0 : i₀ ≠ r) (hr1 : i₁ ≠ r) (hr : Pi.single r (1 : k) ∈ W) :
        W = Submodule.span k {Pi.single i₀ 1, Pi.single i₁ 1, Pi.single r 1} :=
      (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (by rintro _ (rfl | rfl | rfl) <;> assumption))
        (by rw [finrank_span3_single hi hr0 hr1, hW])).symm
    rcases mul_eq_zero.mp hmul with hp_eq | hq_eq
    · have hq_ne : w' q ≠ 0 := fun hq0' ↦ hw'_ne <| funext fun m ↦ by
        by_cases hmp : m = p
        · exact hmp ▸ hp_eq
        · by_cases hmq : m = q
          · exact hmq ▸ hq0'
          · exact hother m hmp hmq
      have hsingle : (w' q)⁻¹ • w' = Pi.single q 1 := funext fun m ↦ by
        by_cases hmq : m = q
        · subst hmq; simp [hq_ne]
        · rw [Pi.smul_apply, Pi.single_eq_of_ne hmq, smul_eq_mul]
          by_cases hmp : m = p
          · subst hmp; simp [hp_eq]
          · simp [hother m hmp hmq]
      exact Or.inr (hfin q hq0 hq1 (hsingle ▸ W.smul_mem _ hw'_mem))
    · have hp_ne : w' p ≠ 0 := fun hp0' ↦ hw'_ne <| funext fun m ↦ by
        by_cases hmp : m = p
        · exact hmp ▸ hp0'
        · by_cases hmq : m = q
          · exact hmq ▸ hq_eq
          · exact hother m hmp hmq
      have hsingle : (w' p)⁻¹ • w' = Pi.single p 1 := funext fun m ↦ by
        by_cases hmp : m = p
        · subst hmp; simp [hp_ne]
        · rw [Pi.smul_apply, Pi.single_eq_of_ne hmp, smul_eq_mul]
          by_cases hmq : m = q
          · subst hmq; simp [hq_eq]
          · simp [hother m hmp hmq]
      exact Or.inl (hfin p hp0 hp1 (hsingle ▸ W.smul_mem _ hw'_mem))
  · rintro (rfl | rfl)
    · exact ⟨finrank_span3_single hi hp0 hp1, span3_eq_spanFin6 (k := k) i₀ i₁ p ▸ hisop,
        Submodule.span_mono (by intro x hx; simp at hx ⊢; tauto)⟩
    · exact ⟨finrank_span3_single hi hq0 hq1, span3_eq_spanFin6 (k := k) i₀ i₁ q ▸ hisoq,
        Submodule.span_mono (by intro x hx; simp at hx ⊢; tauto)⟩

/-- The `3`-dimensional `G`-isotropic subspaces containing `span {e₀, e₁}` are `alphaPlane k`
and `betaPlane k`. -/
theorem two_three_dim_isotropic_containing_e01 {k : Type*} [Field k]
    (W : Submodule k (Fin 6 → k)) :
    (Module.finrank k W = 3 ∧ QuadraticMap.IsTotallyIsotropic (kleinG k) W ∧
      Submodule.span k {Pi.single 0 1, Pi.single 1 1} ≤ W) ↔
      W = alphaPlane k ∨ W = betaPlane k := by
  rw [alphaPlane_def, betaPlane_def]
  refine three_dim_isotropic_containing_pair (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ ?_ ?_ W
  · exact isTotallyIsotropic_spanFin6_of_vanish _ fun z hz ↦ by
      simp [kleinG_apply, hz 3 (by decide), hz 4 (by decide), hz 5 (by decide)]
  · exact isTotallyIsotropic_spanFin6_of_vanish _ fun z hz ↦ by
      simp [kleinG_apply, hz 2 (by decide), hz 4 (by decide), hz 5 (by decide)]
  · intro U hiso he0 he1 w hw hw0 hw1
    have hw5 : w 5 = 0 := by simpa [polar_kleinG] using hiso.polar_eq_zero he0 hw
    have hw4 : w 4 = 0 := by simpa [polar_kleinG] using hiso.polar_eq_zero he1 hw
    refine ⟨fun m hm2 hm3 ↦ by fin_cases m <;> simp_all, ?_⟩
    simpa [kleinG_apply, hw0, hw1, hw4, hw5] using hiso.apply_eq_zero hw

/-- The `3`-dimensional `G`-isotropic subspaces containing `span {e₀, e₃}` are `betaPlane k`
and `span {e₀, e₃, e₄}`. -/
theorem two_three_dim_isotropic_containing_e03 {k : Type*} [Field k]
    (W : Submodule k (Fin 6 → k)) :
    (Module.finrank k W = 3 ∧ QuadraticMap.IsTotallyIsotropic (kleinG k) W ∧
      Submodule.span k {Pi.single 0 1, Pi.single 3 1} ≤ W) ↔
      W = betaPlane k ∨
        W = Submodule.span k {Pi.single 0 1, Pi.single 3 1, Pi.single 4 1} := by
  have hswap : Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k), Pi.single 3 1, Pi.single 1 1} =
      betaPlane k := by
    rw [betaPlane_def]; congr 1; ext; simp [or_comm]
  rw [← hswap]
  refine three_dim_isotropic_containing_pair (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ ?_ ?_ W
  · exact isTotallyIsotropic_spanFin6_of_vanish _ fun z hz ↦ by
      simp [kleinG_apply, hz 2 (by decide), hz 4 (by decide), hz 5 (by decide)]
  · exact isTotallyIsotropic_spanFin6_of_vanish _ fun z hz ↦ by
      simp [kleinG_apply, hz 1 (by decide), hz 2 (by decide), hz 5 (by decide)]
  · intro U hiso he0 he3 w hw hw0 hw3
    have hw5 : w 5 = 0 := by simpa [polar_kleinG] using hiso.polar_eq_zero he0 hw
    have hw2 : w 2 = 0 := by simpa [polar_kleinG] using hiso.polar_eq_zero he3 hw
    refine ⟨fun m hm1 hm4 ↦ by fin_cases m <;> simp_all, ?_⟩
    have hg := hiso.apply_eq_zero hw
    simp only [kleinG_apply, hw0, hw2, hw3, hw5, mul_zero, zero_sub, add_zero,
      neg_eq_zero] at hg
    exact hg

/-- The `3`-dimensional `G`-isotropic subspaces containing `span {e₀, e₂}` are `alphaPlane k`
and `span {e₀, e₂, e₄}`. -/
theorem two_three_dim_isotropic_containing_e02 {k : Type*} [Field k]
    (W : Submodule k (Fin 6 → k)) :
    (Module.finrank k W = 3 ∧ QuadraticMap.IsTotallyIsotropic (kleinG k) W ∧
      Submodule.span k {Pi.single 0 1, Pi.single 2 1} ≤ W) ↔
      W = alphaPlane k ∨
        W = Submodule.span k {Pi.single 0 1, Pi.single 2 1, Pi.single 4 1} := by
  have hswap : Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k), Pi.single 2 1, Pi.single 1 1} =
      alphaPlane k := by
    rw [alphaPlane_def]; congr 1; ext; simp [or_comm]
  rw [← hswap]
  refine three_dim_isotropic_containing_pair (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ ?_ ?_ W
  · exact isTotallyIsotropic_spanFin6_of_vanish _ fun z hz ↦ by
      simp [kleinG_apply, hz 3 (by decide), hz 4 (by decide), hz 5 (by decide)]
  · exact isTotallyIsotropic_spanFin6_of_vanish _ fun z hz ↦ by
      simp [kleinG_apply, hz 1 (by decide), hz 3 (by decide), hz 5 (by decide)]
  · intro U hiso he0 he2 w hw hw0 hw2
    have hw5 : w 5 = 0 := by simpa [polar_kleinG] using hiso.polar_eq_zero he0 hw
    have hw3 : w 3 = 0 := by simpa [polar_kleinG] using hiso.polar_eq_zero he2 hw
    refine ⟨fun m hm1 hm4 ↦ by fin_cases m <;> simp_all, ?_⟩
    have hg := hiso.apply_eq_zero hw
    simp only [kleinG_apply, hw0, hw2, hw3, hw5, mul_zero, zero_sub, add_zero,
      neg_eq_zero] at hg
    exact hg

/-- The `3`-dimensional `G`-isotropic subspaces containing either `span {e₀, e₂}` or
`span {e₀, e₃}` are `alphaPlane k`, `betaPlane k`, `span {e₀, e₂, e₄}`, and
`span {e₀, e₃, e₄}`. -/
theorem three_dim_isotropic_containing_e02_or_e03 {k : Type*} [Field k]
    (W : Submodule k (Fin 6 → k)) :
    (Module.finrank k W = 3 ∧ QuadraticMap.IsTotallyIsotropic (kleinG k) W ∧
      (Submodule.span k {Pi.single 0 1, Pi.single 2 1} ≤ W ∨
        Submodule.span k {Pi.single 0 1, Pi.single 3 1} ≤ W)) ↔
      W = alphaPlane k ∨ W = betaPlane k ∨
        W = Submodule.span k {Pi.single 0 1, Pi.single 2 1, Pi.single 4 1} ∨
        W = Submodule.span k {Pi.single 0 1, Pi.single 3 1, Pi.single 4 1} := by
  have h02 := two_three_dim_isotropic_containing_e02 W
  have h03 := two_three_dim_isotropic_containing_e03 W
  tauto

end GIsotropicSubspaces

/-! ### 2. Common Isotropic `3`-Spaces in `spanFin6 {0, 1, 2, 3, 4}` and the Segre Ruling -/

section SegreRuling

private theorem vec4_eta {α : Type*} (u : Fin 4 → α) : ![u 0, u 1, u 2, u 3] = u := by
  ext i; fin_cases i <;> rfl

/-- Every `3`-dimensional `G`-isotropic subspace inside `spanFin6 {0, 1, 2, 3, 4}` contains
`Pi.single 0 1`. -/
theorem e0_mem_of_isTotallyIsotropic_three_le_span04 {k : Type*} [Field k]
    (W : Submodule k (Fin 6 → k)) (hle : W ≤ spanFin6 {0, 1, 2, 3, 4})
    (hW : Module.finrank k W = 3) (hiso : QuadraticMap.IsTotallyIsotropic (kleinG k) W) :
    Pi.single 0 (1 : k) ∈ W := by
  have hsub : Submodule.span k {Pi.single 0 (1 : k)} ≤ W := by
    rw [← orthoG_span04, ← orthoG_eq_self_of_finrank_eq_three W hiso hW]
    exact orthoG_anti hle
  exact hsub (Submodule.mem_span_singleton_self _)

/-- If `W ≤ spanFin6 {0, 1, 2, 3, 4}` is `3`-dimensional and totally isotropic for both `kleinG k`
and `H₁`, then `H₁ (Pi.single 0 1) = 0`. -/
theorem apply_e0_eq_zero_of_common_isotropic {k : Type*} [Field k]
    (H₁ : QuadraticForm k (Fin 6 → k)) (W : Submodule k (Fin 6 → k))
    (hle : W ≤ spanFin6 {0, 1, 2, 3, 4}) (hW : Module.finrank k W = 3)
    (hG : QuadraticMap.IsTotallyIsotropic (kleinG k) W)
    (hH : QuadraticMap.IsTotallyIsotropic H₁ W) : H₁ (Pi.single 0 1) = 0 :=
  hH.apply_eq_zero (e0_mem_of_isTotallyIsotropic_three_le_span04 W hle hW hG)

/-- Linear embedding `(u 0, u 1, u 2, u 3) ↦ ![0, u 0, u 1, u 2, u 3, 0]` into `Fin 6 → k`. -/
def step2Embed {k : Type*} [Field k] : (Fin 4 → k) →ₗ[k] (Fin 6 → k) where
  toFun u := ![0, u 0, u 1, u 2, u 3, 0]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

/-- Definitional unfolding of `step2Embed`. -/
theorem step2Embed_def (k : Type*) [Field k] :
    (step2Embed : (Fin 4 → k) → Fin 6 → k) = fun u ↦ ![0, u 0, u 1, u 2, u 3, 0] := by rfl

/-- Pointwise evaluation of `step2Embed`. -/
@[simp] theorem step2Embed_apply {k : Type*} [Field k] (u : Fin 4 → k) :
    step2Embed u = ![0, u 0, u 1, u 2, u 3, 0] := by rfl

/-- Linear projection `z ↦ ![z 1, z 2, z 3, z 4]` onto middle four coordinates. -/
def step2Proj {k : Type*} [Field k] : (Fin 6 → k) →ₗ[k] (Fin 4 → k) where
  toFun z := ![z 1, z 2, z 3, z 4]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

/-- Definitional unfolding of `step2Proj`. -/
theorem step2Proj_def (k : Type*) [Field k] :
    (step2Proj : (Fin 6 → k) → Fin 4 → k) = fun z ↦ ![z 1, z 2, z 3, z 4] := by rfl

/-- Pointwise evaluation of `step2Proj`. -/
@[simp] theorem step2Proj_apply {k : Type*} [Field k] (z : Fin 6 → k) :
    step2Proj z = ![z 1, z 2, z 3, z 4] := by rfl

/-- `step2Proj` is a left inverse to `step2Embed`. -/
theorem step2Proj_step2Embed {k : Type*} [Field k] (u : Fin 4 → k) :
    step2Proj (step2Embed u) = u := by
  ext i; fin_cases i <;> rfl

/-- The linear coefficient of `z 0` in the restriction of `H₁` to `spanFin6 {0, 1, 2, 3, 4}`. -/
def step2LinPart {k : Type*} [Field k] (H₁ : QuadraticForm k (Fin 6 → k)) :
    (Fin 4 → k) →ₗ[k] k :=
  (QuadraticMap.polarBilin H₁ (Pi.single 0 1)).comp step2Embed

/-- Definitional unfolding of `step2LinPart`. -/
theorem step2LinPart_def {k : Type*} [Field k] (H₁ : QuadraticForm k (Fin 6 → k)) :
    step2LinPart H₁ = (QuadraticMap.polarBilin H₁ (Pi.single 0 1)).comp step2Embed := by rfl

/-- Pointwise evaluation of `step2LinPart`. -/
@[simp] theorem step2LinPart_apply {k : Type*} [Field k] (H₁ : QuadraticForm k (Fin 6 → k))
    (u : Fin 4 → k) :
    step2LinPart H₁ u =
      QuadraticMap.polar H₁ (Pi.single 0 1) ![0, u 0, u 1, u 2, u 3, 0] := by rfl

/-- The quadratic part of `H₁` on the middle four coordinates `(z 1, z 2, z 3, z 4)`. -/
def step2QuadPart {k : Type*} [Field k] (H₁ : QuadraticForm k (Fin 6 → k)) :
    QuadraticForm k (Fin 4 → k) :=
  H₁.comp step2Embed

/-- Definitional unfolding of `step2QuadPart`. -/
theorem step2QuadPart_def {k : Type*} [Field k] (H₁ : QuadraticForm k (Fin 6 → k)) :
    step2QuadPart H₁ = H₁.comp step2Embed := by rfl

/-- Pointwise evaluation of `step2QuadPart`. -/
@[simp] theorem step2QuadPart_apply {k : Type*} [Field k] (H₁ : QuadraticForm k (Fin 6 → k))
    (u : Fin 4 → k) :
    step2QuadPart H₁ u = H₁ ![0, u 0, u 1, u 2, u 3, 0] := by rfl

/-- Decomposition `H₁ z = z 0 * step2LinPart H₁ (step2Proj z) + step2QuadPart H₁ (step2Proj z)`
on `spanFin6 {0, 1, 2, 3, 4}` when `H₁ (Pi.single 0 1) = 0`. -/
theorem apply_eq_z0_mul_step2LinPart_add_step2QuadPart {k : Type*} [Field k]
    (H₁ : QuadraticForm k (Fin 6 → k)) (hH0 : H₁ (Pi.single 0 1) = 0) {z : Fin 6 → k}
    (hz : z ∈ spanFin6 {0, 1, 2, 3, 4}) :
    H₁ z = z 0 * step2LinPart H₁ ![z 1, z 2, z 3, z 4] +
      step2QuadPart H₁ ![z 1, z 2, z 3, z 4] := by
  have hz5 : z 5 = 0 := (mem_spanFin6_iff _ _).mp hz 5 (by decide)
  let u : Fin 6 → k := ![0, z 1, z 2, z 3, z 4, 0]
  have hsplit : z = z 0 • Pi.single 0 1 + u := by
    ext i; fin_cases i <;> simp [u, hz5]
  have hadd : H₁ (z 0 • Pi.single 0 1 + u) =
      H₁ (z 0 • Pi.single 0 1) + QuadraticMap.polar H₁ (z 0 • Pi.single 0 1) u + H₁ u := by
    simp only [QuadraticMap.polar]; ring
  (conv_lhs => rw [hsplit])
  rw [hadd, QuadraticMap.map_smul, hH0, smul_zero, zero_add,
    QuadraticMap.polar_smul_left, smul_eq_mul, step2LinPart_apply, step2QuadPart_apply]
  rfl

/-- The Segre quadratic form `u 0 * u 3 - u 1 * u 2` on `Fin 4 → k`. -/
def segreQuad (k : Type*) [Field k] : QuadraticForm k (Fin 4 → k) :=
  QuadraticMap.ofPolar
    (fun u ↦ u 0 * u 3 - u 1 * u 2)
    (fun a u ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x x' y ↦ by simp only [QuadraticMap.polar, Pi.add_apply]; ring)
    (fun a x y ↦ by
      simp only [QuadraticMap.polar, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring)

/-- Expansion of `segreQuad k` in terms of coordinate product projections. -/
theorem segreQuad_def (k : Type*) [Field k] :
    segreQuad k =
      QuadraticMap.proj (R := k) (n := Fin 4) 0 3 - QuadraticMap.proj 1 2 := by
  ext u; simp [segreQuad]

/-- Pointwise evaluation of `segreQuad k`. -/
@[simp] theorem segreQuad_apply {k : Type*} [Field k] (u : Fin 4 → k) :
    segreQuad k u = u 0 * u 3 - u 1 * u 2 := by rfl

/-- Explicit polarization of `segreQuad k`. -/
theorem polar_segreQuad {k : Type*} [Field k] (u v : Fin 4 → k) :
    QuadraticMap.polar (segreQuad k) u v =
      u 0 * v 3 + u 3 * v 0 - u 1 * v 2 - u 2 * v 1 := by
  simp only [QuadraticMap.polar, segreQuad_apply, Pi.add_apply]; ring

/-- Projection of a subspace `W ≤ Fin 6 → k` to `(z 1, z 2, z 3, z 4) : Fin 4 → k`. -/
def step2ToLine {k : Type*} [Field k] (W : Submodule k (Fin 6 → k)) :
    Submodule k (Fin 4 → k) :=
  W.map step2Proj

/-- Definitional unfolding of `step2ToLine`. -/
theorem step2ToLine_def {k : Type*} [Field k] (W : Submodule k (Fin 6 → k)) :
    step2ToLine W = W.map step2Proj := by rfl

/-- Membership characterization for `step2ToLine`. -/
@[simp] theorem mem_step2ToLine_iff {k : Type*} [Field k] (W : Submodule k (Fin 6 → k))
    (u : Fin 4 → k) : u ∈ step2ToLine W ↔ ∃ z ∈ W, ![z 1, z 2, z 3, z 4] = u := by rfl

/-- Lift of a subspace `L ≤ Fin 4 → k` to `span {e₀} ⊔ L.map step2Embed` in `Fin 6 → k`. -/
def step2FromLine {k : Type*} [Field k] (L : Submodule k (Fin 4 → k)) :
    Submodule k (Fin 6 → k) :=
  Submodule.span k {Pi.single 0 1} ⊔ L.map step2Embed

/-- Definitional unfolding of `step2FromLine`. -/
theorem step2FromLine_def {k : Type*} [Field k] (L : Submodule k (Fin 4 → k)) :
    step2FromLine L = Submodule.span k {Pi.single 0 1} ⊔ L.map step2Embed := by rfl

/-- Coordinate membership characterization for `step2FromLine`. -/
@[simp] theorem mem_step2FromLine_iff {k : Type*} [Field k] (L : Submodule k (Fin 4 → k))
    (z : Fin 6 → k) : z ∈ step2FromLine L ↔ z 5 = 0 ∧ ![z 1, z 2, z 3, z 4] ∈ L := by
  rw [step2FromLine_def, Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, b, ⟨u, hu, rfl⟩, rfl⟩
    rcases Submodule.mem_span_singleton.mp ha with ⟨c, rfl⟩
    have hproj : ![(c • (Pi.single 0 1 : Fin 6 → k) + step2Embed u) 1,
        (c • (Pi.single 0 1 : Fin 6 → k) + step2Embed u) 2,
        (c • (Pi.single 0 1 : Fin 6 → k) + step2Embed u) 3,
        (c • (Pi.single 0 1 : Fin 6 → k) + step2Embed u) 4] = u := by
      ext i; fin_cases i <;> simp
    exact ⟨by simp, by rwa [hproj]⟩
  · rintro ⟨hz5, hu⟩
    refine ⟨z 0 • Pi.single 0 1, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      step2Embed ![z 1, z 2, z 3, z 4], ⟨_, hu, rfl⟩, ?_⟩
    ext i; fin_cases i <;> simp [hz5]

/-- `step2ToLine` is a left inverse to `step2FromLine`. -/
@[simp] theorem step2ToLine_step2FromLine {k : Type*} [Field k]
    (L : Submodule k (Fin 4 → k)) : step2ToLine (step2FromLine L) = L := by
  ext u; simp only [mem_step2ToLine_iff, mem_step2FromLine_iff]
  refine ⟨fun ⟨z, ⟨_, hz⟩, hzu⟩ ↦ hzu ▸ hz, fun hu ↦ ⟨step2Embed u, ?_, ?_⟩⟩
  · simp [vec4_eta, hu]
  · simp [vec4_eta]

/-- `step2FromLine` is a left inverse to `step2ToLine` on subspaces of
`spanFin6 {0, 1, 2, 3, 4}` containing `Pi.single 0 1`. -/
theorem step2FromLine_step2ToLine {k : Type*} [Field k] (W : Submodule k (Fin 6 → k))
    (hle : W ≤ spanFin6 {0, 1, 2, 3, 4}) (he0 : Pi.single 0 (1 : k) ∈ W) :
    step2FromLine (step2ToLine W) = W := by
  ext z; simp only [mem_step2FromLine_iff, mem_step2ToLine_iff]
  constructor
  · rintro ⟨hz5, w, hw, hwz⟩
    have hw5 : w 5 = 0 := (mem_spanFin6_iff _ _).mp (hle hw) 5 (by decide)
    have hzeq : z = w + (z 0 - w 0) • Pi.single 0 1 := by
      have h1 : w 1 = z 1 := congrFun hwz 0
      have h2 : w 2 = z 2 := congrFun hwz 1
      have h3 : w 3 = z 3 := congrFun hwz 2
      have h4 : w 4 = z 4 := congrFun hwz 3
      ext i; fin_cases i <;> simp [h1, h2, h3, h4, hz5, hw5]
    rw [hzeq]
    exact W.add_mem hw (W.smul_mem _ he0)
  · intro hz
    exact ⟨(mem_spanFin6_iff _ _).mp (hle hz) 5 (by decide), z, hz, rfl⟩

/-- Dimension of `step2FromLine L` equals `finrank L + 1`. -/
theorem finrank_step2FromLine {k : Type*} [Field k] (L : Submodule k (Fin 4 → k)) :
    Module.finrank k (step2FromLine L) = Module.finrank k L + 1 := by
  rw [step2FromLine_def]
  have hinj : Function.Injective (step2Embed (k := k)) :=
    Function.LeftInverse.injective step2Proj_step2Embed
  have hinf : Submodule.span k {Pi.single 0 (1 : k)} ⊓ L.map step2Embed = ⊥ := by
    rw [eq_bot_iff]; intro z ⟨ha, hb⟩
    rcases Submodule.mem_span_singleton.mp ha with ⟨c, rfl⟩
    rcases hb with ⟨u, _, hu⟩
    have hc : c = 0 := by simpa using (congrFun hu 0).symm
    simp [hc]
  have hmap_rng : L.map step2Embed = LinearMap.range (step2Embed.comp L.subtype) := by
    ext z; simp
  have hmap_dim : Module.finrank k (L.map step2Embed) = Module.finrank k L := by
    rw [hmap_rng]
    exact LinearMap.finrank_range_of_inj (hinj.comp L.injective_subtype)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span k {Pi.single 0 (1 : k)}) (L.map step2Embed)
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton (by simp), hmap_dim] at hsup
  omega

/-- Set of `3`-dimensional subspaces `W ≤ spanFin6 {0, 1, 2, 3, 4}` totally isotropic for both
`kleinG k` and `H₁`. -/
def step2CommonIsotropicSet {k : Type*} [Field k] (H₁ : QuadraticForm k (Fin 6 → k)) :
    Set (Submodule k (Fin 6 → k)) :=
  {W : Submodule k (Fin 6 → k) | W ≤ spanFin6 {0, 1, 2, 3, 4} ∧ Module.finrank k W = 3 ∧
    QuadraticMap.IsTotallyIsotropic (kleinG k) W ∧ QuadraticMap.IsTotallyIsotropic H₁ W}

/-- Definitional unfolding of `step2CommonIsotropicSet`. -/
theorem step2CommonIsotropicSet_def {k : Type*} [Field k]
    (H₁ : QuadraticForm k (Fin 6 → k)) :
    step2CommonIsotropicSet H₁ =
      {W : Submodule k (Fin 6 → k) | W ≤ spanFin6 {0, 1, 2, 3, 4} ∧
        Module.finrank k W = 3 ∧ QuadraticMap.IsTotallyIsotropic (kleinG k) W ∧
        QuadraticMap.IsTotallyIsotropic H₁ W} := by rfl

/-- Membership characterization for `step2CommonIsotropicSet`. -/
@[simp] theorem mem_step2CommonIsotropicSet_iff {k : Type*} [Field k]
    (H₁ : QuadraticForm k (Fin 6 → k)) (W : Submodule k (Fin 6 → k)) :
    W ∈ step2CommonIsotropicSet H₁ ↔
      W ≤ spanFin6 {0, 1, 2, 3, 4} ∧ Module.finrank k W = 3 ∧
        QuadraticMap.IsTotallyIsotropic (kleinG k) W ∧
        QuadraticMap.IsTotallyIsotropic H₁ W := by rfl

/-- Set of `2`-dimensional subspaces `L ≤ Fin 4 → k` totally isotropic for `segreQuad k`,
annihilated by `step2LinPart H₁`, and totally isotropic for `step2QuadPart H₁`. -/
def step2SegreLineSet {k : Type*} [Field k] (H₁ : QuadraticForm k (Fin 6 → k)) :
    Set (Submodule k (Fin 4 → k)) :=
  {L : Submodule k (Fin 4 → k) | Module.finrank k L = 2 ∧
    QuadraticMap.IsTotallyIsotropic (segreQuad k) L ∧
    L ≤ LinearMap.ker (step2LinPart H₁) ∧
    QuadraticMap.IsTotallyIsotropic (step2QuadPart H₁) L}

/-- Definitional unfolding of `step2SegreLineSet`. -/
theorem step2SegreLineSet_def {k : Type*} [Field k] (H₁ : QuadraticForm k (Fin 6 → k)) :
    step2SegreLineSet H₁ =
      {L : Submodule k (Fin 4 → k) | Module.finrank k L = 2 ∧
        QuadraticMap.IsTotallyIsotropic (segreQuad k) L ∧
        L ≤ LinearMap.ker (step2LinPart H₁) ∧
        QuadraticMap.IsTotallyIsotropic (step2QuadPart H₁) L} := by rfl

/-- Membership characterization for `step2SegreLineSet`. -/
@[simp] theorem mem_step2SegreLineSet_iff {k : Type*} [Field k]
    (H₁ : QuadraticForm k (Fin 6 → k)) (L : Submodule k (Fin 4 → k)) :
    L ∈ step2SegreLineSet H₁ ↔
      Module.finrank k L = 2 ∧ QuadraticMap.IsTotallyIsotropic (segreQuad k) L ∧
        L ≤ LinearMap.ker (step2LinPart H₁) ∧
        QuadraticMap.IsTotallyIsotropic (step2QuadPart H₁) L := by rfl

/-- Assuming `H₁ (Pi.single 0 1) = 0`, `step2FromLine L` lies in `step2CommonIsotropicSet H₁`
iff `L` lies in `step2SegreLineSet H₁`. -/
theorem step2FromLine_mem_step2CommonIsotropicSet_iff {k : Type*} [Field k]
    (H₁ : QuadraticForm k (Fin 6 → k)) (hH0 : H₁ (Pi.single 0 1) = 0)
    (L : Submodule k (Fin 4 → k)) :
    step2FromLine L ∈ step2CommonIsotropicSet H₁ ↔ L ∈ step2SegreLineSet H₁ := by
  have hle : step2FromLine L ≤ spanFin6 {0, 1, 2, 3, 4} := fun z hz ↦ by
    rw [mem_spanFin6_iff]; intro i hi
    fin_cases i <;> simp at hi; exact ((mem_step2FromLine_iff L z).mp hz).1
  simp only [mem_step2CommonIsotropicSet_iff, mem_step2SegreLineSet_iff, hle, true_and,
    finrank_step2FromLine, QuadraticMap.isTotallyIsotropic_iff]
  constructor
  · rintro ⟨hdim, hG, hH⟩
    have hembed (u : Fin 4 → k) (hu : u ∈ L) : step2Embed u ∈ step2FromLine L :=
      (mem_step2FromLine_iff L _).mpr ⟨by simp, by simpa [vec4_eta] using hu⟩
    refine ⟨by omega, fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ hH (step2Embed u) (hembed u hu)⟩
    · have hg := hG (step2Embed u) (hembed u hu)
      simp only [step2Embed_apply, kleinG_apply, segreQuad_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at hg ⊢
      linear_combination -hg
    · have hq : step2QuadPart H₁ u = 0 := hH (step2Embed u) (hembed u hu)
      let z₁ : Fin 6 → k := ![1, u 0, u 1, u 2, u 3, 0]
      have hproj : ![z₁ 1, z₁ 2, z₁ 3, z₁ 4] = u := by ext i; fin_cases i <;> rfl
      have hz₁ : z₁ ∈ step2FromLine L :=
        (mem_step2FromLine_iff L z₁).mpr ⟨rfl, by rwa [hproj]⟩
      have h1 := hH z₁ hz₁
      rw [apply_eq_z0_mul_step2LinPart_add_step2QuadPart H₁ hH0 (hle hz₁),
        hproj, hq, add_zero] at h1
      simpa [LinearMap.mem_ker, z₁] using h1
  · rintro ⟨hdim, hS, hlin, hquad⟩
    refine ⟨by omega, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rcases (mem_step2FromLine_iff L z).mp hz with ⟨hz5, hu⟩
      have hs := hS _ hu
      simp only [segreQuad_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hs
      simp only [kleinG_apply, hz5, mul_zero, zero_sub]
      linear_combination -hs
    · rcases (mem_step2FromLine_iff L z).mp hz with ⟨_, hu⟩
      rw [apply_eq_z0_mul_step2LinPart_add_step2QuadPart H₁ hH0 (hle hz),
        LinearMap.mem_ker.mp (hlin hu), hquad _ hu, mul_zero, add_zero]

/-- If `W ∈ step2CommonIsotropicSet H₁`, then `step2ToLine W ∈ step2SegreLineSet H₁`. -/
theorem step2ToLine_mem_step2SegreLineSet_of_mem {k : Type*} [Field k]
    (H₁ : QuadraticForm k (Fin 6 → k)) {W : Submodule k (Fin 6 → k)}
    (hW : W ∈ step2CommonIsotropicSet H₁) : step2ToLine W ∈ step2SegreLineSet H₁ := by
  rcases hW with ⟨hle, hdim, hG, hH⟩
  have hH0 := apply_e0_eq_zero_of_common_isotropic H₁ W hle hdim hG hH
  have he0 := e0_mem_of_isTotallyIsotropic_three_le_span04 W hle hdim hG
  rw [← step2FromLine_mem_step2CommonIsotropicSet_iff H₁ hH0,
    step2FromLine_step2ToLine W hle he0]
  exact ⟨hle, hdim, hG, hH⟩

/-- Bijection between `step2CommonIsotropicSet H₁` and `step2SegreLineSet H₁` when
`H₁ (Pi.single 0 1) = 0`. -/
def step2CommonIsotropicEquiv {k : Type*} [Field k] (H₁ : QuadraticForm k (Fin 6 → k))
    (hH0 : H₁ (Pi.single 0 1) = 0) :
    step2CommonIsotropicSet H₁ ≃ step2SegreLineSet H₁ where
  toFun W := ⟨step2ToLine W.1, step2ToLine_mem_step2SegreLineSet_of_mem H₁ W.2⟩
  invFun L := ⟨step2FromLine L.1,
    (step2FromLine_mem_step2CommonIsotropicSet_iff H₁ hH0 L.1).mpr L.2⟩
  left_inv W := Subtype.ext <| step2FromLine_step2ToLine W.1 W.2.1
    (e0_mem_of_isTotallyIsotropic_three_le_span04 W.1 W.2.1 W.2.2.1 W.2.2.2.1)
  right_inv L := Subtype.ext (step2ToLine_step2FromLine L.1)

/-- Definitional characterization of `step2CommonIsotropicEquiv`. -/
theorem step2CommonIsotropicEquiv_def {k : Type*} [Field k]
    (H₁ : QuadraticForm k (Fin 6 → k)) (hH0 : H₁ (Pi.single 0 1) = 0)
    (W : step2CommonIsotropicSet H₁) :
    (step2CommonIsotropicEquiv H₁ hH0 W).1 = step2ToLine W.1 := by rfl

/-- Forward coercion of `step2CommonIsotropicEquiv`. -/
@[simp] theorem step2CommonIsotropicEquiv_apply {k : Type*} [Field k]
    (H₁ : QuadraticForm k (Fin 6 → k)) (hH0 : H₁ (Pi.single 0 1) = 0)
    (W : step2CommonIsotropicSet H₁) :
    (step2CommonIsotropicEquiv H₁ hH0 W : Submodule k (Fin 4 → k)) = step2ToLine W.1 := by rfl

/-- Inverse coercion of `step2CommonIsotropicEquiv`. -/
@[simp] theorem step2CommonIsotropicEquiv_symm_apply {k : Type*} [Field k]
    (H₁ : QuadraticForm k (Fin 6 → k)) (hH0 : H₁ (Pi.single 0 1) = 0)
    (L : step2SegreLineSet H₁) :
    ((step2CommonIsotropicEquiv H₁ hH0).symm L : Submodule k (Fin 6 → k)) =
      step2FromLine L.1 := by rfl

private def segreLeftMap {k : Type*} [Field k] (α β : k) :
    (Fin 2 → k) →ₗ[k] (Fin 4 → k) where
  toFun y := ![-β * y 0, -β * y 1, α * y 0, α * y 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring

private def segreRightMap {k : Type*} [Field k] (γ δ : k) :
    (Fin 2 → k) →ₗ[k] (Fin 4 → k) where
  toFun x := ![-δ * x 0, γ * x 0, -δ * x 1, γ * x 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring

/-- First ruling family of subspaces on the Segre quadric, parameterized by
`y ↦ ![-β * y 0, -β * y 1, α * y 0, α * y 1]`. -/
def segreLineLeft {k : Type*} [Field k] (α β : k) : Submodule k (Fin 4 → k) :=
  LinearMap.range (segreLeftMap α β)

/-- Definitional unfolding of `segreLineLeft`. -/
theorem segreLineLeft_def {k : Type*} [Field k] (α β : k) :
    (segreLineLeft α β : Set (Fin 4 → k)) =
      {u | ∃ y₁ y₂ : k, ![-β * y₁, -β * y₂, α * y₁, α * y₂] = u} := by
  ext u; simp only [segreLineLeft, SetLike.mem_coe, LinearMap.mem_range, segreLeftMap,
    LinearMap.coe_mk, AddHom.coe_mk, Set.mem_ofPred]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y 0, y 1, hy⟩, fun ⟨y₁, y₂, hy⟩ ↦ ⟨![y₁, y₂], hy⟩⟩

/-- Parametric membership criterion for `segreLineLeft`. -/
@[simp] theorem mem_segreLineLeft_iff {k : Type*} [Field k] (α β : k) (u : Fin 4 → k) :
    u ∈ segreLineLeft α β ↔ ∃ y₁ y₂ : k, ![-β * y₁, -β * y₂, α * y₁, α * y₂] = u := by
  rw [← SetLike.mem_coe, segreLineLeft_def]; rfl

/-- Linear-equation characterization of `segreLineLeft α β` for `(α, β) ≠ (0, 0)`. -/
theorem mem_segreLineLeft_iff_eq {k : Type*} [Field k] {α β : k} (hne : α ≠ 0 ∨ β ≠ 0)
    (u : Fin 4 → k) :
    u ∈ segreLineLeft α β ↔ α * u 0 + β * u 2 = 0 ∧ α * u 1 + β * u 3 = 0 := by
  rw [mem_segreLineLeft_iff]
  constructor
  · rintro ⟨y₁, y₂, rfl⟩; simp; constructor <;> ring
  · rintro ⟨h02, h13⟩
    rcases hne with hα | hβ
    · refine ⟨u 2 / α, u 3 / α, ?_⟩
      ext i; fin_cases i <;> dsimp
      · field_simp; linear_combination -h02
      · field_simp; linear_combination -h13
      · field_simp
      · field_simp
    · refine ⟨-u 0 / β, -u 1 / β, ?_⟩
      ext i; fin_cases i <;> dsimp
      · field_simp
      · field_simp
      · field_simp; linear_combination -h02
      · field_simp; linear_combination -h13

/-- `segreLineLeft α β` has dimension `2` when `(α, β) ≠ (0, 0)`. -/
theorem finrank_segreLineLeft {k : Type*} [Field k] {α β : k} (hne : α ≠ 0 ∨ β ≠ 0) :
    Module.finrank k (segreLineLeft α β) = 2 := by
  have hinj : Function.Injective (segreLeftMap α β) := fun y z h ↦ by
    ext i; fin_cases i
    · rcases hne with hα | hβ
      · exact mul_left_cancel₀ hα (congrFun h 2)
      · exact mul_left_cancel₀ (neg_ne_zero.mpr hβ) (congrFun h 0)
    · rcases hne with hα | hβ
      · exact mul_left_cancel₀ hα (congrFun h 3)
      · exact mul_left_cancel₀ (neg_ne_zero.mpr hβ) (congrFun h 1)
  rw [segreLineLeft, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-- `segreLineLeft α β` is totally isotropic for `segreQuad k`. -/
theorem isTotallyIsotropic_segreLineLeft {k : Type*} [Field k] (α β : k) :
    QuadraticMap.IsTotallyIsotropic (segreQuad k) (segreLineLeft α β) := by
  rw [QuadraticMap.isTotallyIsotropic_iff]; intro u hu
  rcases (mem_segreLineLeft_iff α β u).mp hu with ⟨y₁, y₂, rfl⟩
  simp [segreQuad_apply]; ring

/-- Second ruling family of subspaces on the Segre quadric, parameterized by
`x ↦ ![-δ * x 0, γ * x 0, -δ * x 1, γ * x 1]`. -/
def segreLineRight {k : Type*} [Field k] (γ δ : k) : Submodule k (Fin 4 → k) :=
  LinearMap.range (segreRightMap γ δ)

/-- Definitional unfolding of `segreLineRight`. -/
theorem segreLineRight_def {k : Type*} [Field k] (γ δ : k) :
    (segreLineRight γ δ : Set (Fin 4 → k)) =
      {u | ∃ x₁ x₂ : k, ![-δ * x₁, γ * x₁, -δ * x₂, γ * x₂] = u} := by
  ext u; simp only [segreLineRight, SetLike.mem_coe, LinearMap.mem_range, segreRightMap,
    LinearMap.coe_mk, AddHom.coe_mk, Set.mem_ofPred]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x 0, x 1, hx⟩, fun ⟨x₁, x₂, hx⟩ ↦ ⟨![x₁, x₂], hx⟩⟩

/-- Parametric membership criterion for `segreLineRight`. -/
@[simp] theorem mem_segreLineRight_iff {k : Type*} [Field k] (γ δ : k) (u : Fin 4 → k) :
    u ∈ segreLineRight γ δ ↔ ∃ x₁ x₂ : k, ![-δ * x₁, γ * x₁, -δ * x₂, γ * x₂] = u := by
  rw [← SetLike.mem_coe, segreLineRight_def]; rfl

/-- Linear-equation characterization of `segreLineRight γ δ` for `(γ, δ) ≠ (0, 0)`. -/
theorem mem_segreLineRight_iff_eq {k : Type*} [Field k] {γ δ : k} (hne : γ ≠ 0 ∨ δ ≠ 0)
    (u : Fin 4 → k) :
    u ∈ segreLineRight γ δ ↔ γ * u 0 + δ * u 1 = 0 ∧ γ * u 2 + δ * u 3 = 0 := by
  rw [mem_segreLineRight_iff]
  constructor
  · rintro ⟨x₁, x₂, rfl⟩; simp; constructor <;> ring
  · rintro ⟨h01, h23⟩
    rcases hne with hγ | hδ
    · refine ⟨u 1 / γ, u 3 / γ, ?_⟩
      ext i; fin_cases i <;> dsimp
      · field_simp; linear_combination -h01
      · field_simp
      · field_simp; linear_combination -h23
      · field_simp
    · refine ⟨-u 0 / δ, -u 2 / δ, ?_⟩
      ext i; fin_cases i <;> dsimp
      · field_simp
      · field_simp; linear_combination -h01
      · field_simp
      · field_simp; linear_combination -h23

/-- `segreLineRight γ δ` has dimension `2` when `(γ, δ) ≠ (0, 0)`. -/
theorem finrank_segreLineRight {k : Type*} [Field k] {γ δ : k} (hne : γ ≠ 0 ∨ δ ≠ 0) :
    Module.finrank k (segreLineRight γ δ) = 2 := by
  have hinj : Function.Injective (segreRightMap γ δ) := fun x z h ↦ by
    ext i; fin_cases i
    · rcases hne with hγ | hδ
      · exact mul_left_cancel₀ hγ (congrFun h 1)
      · exact mul_left_cancel₀ (neg_ne_zero.mpr hδ) (congrFun h 0)
    · rcases hne with hγ | hδ
      · exact mul_left_cancel₀ hγ (congrFun h 3)
      · exact mul_left_cancel₀ (neg_ne_zero.mpr hδ) (congrFun h 2)
  rw [segreLineRight, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-- `segreLineRight γ δ` is totally isotropic for `segreQuad k`. -/
theorem isTotallyIsotropic_segreLineRight {k : Type*} [Field k] (γ δ : k) :
    QuadraticMap.IsTotallyIsotropic (segreQuad k) (segreLineRight γ δ) := by
  rw [QuadraticMap.isTotallyIsotropic_iff]; intro u hu
  rcases (mem_segreLineRight_iff γ δ u).mp hu with ⟨x₁, x₂, rfl⟩
  simp [segreQuad_apply]; ring

/-- A `2`-dimensional subspace `L ≤ Fin 4 → k` is totally isotropic for `segreQuad k` iff it
belongs to one of the two ruling families `segreLineLeft` or `segreLineRight`. -/
theorem isSegreLine_iff_ruling {k : Type*} [Field k] (L : Submodule k (Fin 4 → k))
    (hL : Module.finrank k L = 2) :
    QuadraticMap.IsTotallyIsotropic (segreQuad k) L ↔
      (∃ α β : k, (α ≠ 0 ∨ β ≠ 0) ∧ L = segreLineLeft α β) ∨
        (∃ γ δ : k, (γ ≠ 0 ∨ δ ≠ 0) ∧ L = segreLineRight γ δ) := by
  constructor
  · intro hiso
    let π₀₁ : L →ₗ[k] (Fin 2 → k) :=
      { toFun := fun u ↦ ![u.1 0, u.1 1]
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
    have hker_le : Module.finrank k (LinearMap.ker π₀₁) ≤ 2 :=
      (Submodule.finrank_le (LinearMap.ker π₀₁)).trans_eq hL
    rcases (by omega : Module.finrank k (LinearMap.ker π₀₁) = 2 ∨
        Module.finrank k (LinearMap.ker π₀₁) = 1 ∨
        Module.finrank k (LinearMap.ker π₀₁) = 0) with hk2 | hk1 | hk0
    · have htop : LinearMap.ker π₀₁ = ⊤ :=
        Submodule.eq_top_of_finrank_eq (hk2.trans hL.symm)
      refine Or.inl ⟨1, 0, Or.inl one_ne_zero, Submodule.eq_of_le_of_finrank_eq
        (fun u hu ↦ ?_) (hL.trans (finrank_segreLineLeft (Or.inl one_ne_zero)).symm)⟩
      have hu01 : π₀₁ ⟨u, hu⟩ = 0 := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
      have hu0 : u 0 = 0 := congrFun hu01 0
      have hu1 : u 1 = 0 := congrFun hu01 1
      exact (mem_segreLineLeft_iff 1 0 u).mpr
        ⟨u 2, u 3, by ext i; fin_cases i <;> simp [hu0, hu1]⟩
    · obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (show LinearMap.ker π₀₁ ≠ ⊥ from fun h ↦ by rw [h, finrank_bot] at hk1; omega)
      have hw_span : LinearMap.ker π₀₁ = Submodule.span k {w} :=
        (Submodule.eq_of_le_of_finrank_eq
          ((Submodule.span_singleton_le_iff_mem _ _).mpr hw_mem)
          (by rw [finrank_span_singleton hw_ne, hk1])).symm
      have hw0 : w.1 0 = 0 := congrFun (LinearMap.mem_ker.mp hw_mem) 0
      have hw1 : w.1 1 = 0 := congrFun (LinearMap.mem_ker.mp hw_mem) 1
      have hw23 : w.1 3 ≠ 0 ∨ -w.1 2 ≠ 0 := by
        by_contra! h0
        exact hw_ne (Subtype.ext <| by
          ext i; fin_cases i <;> simp [hw0, hw1, h0.1, neg_eq_zero.mp h0.2])
      refine Or.inr ⟨w.1 3, -w.1 2, hw23, Submodule.eq_of_le_of_finrank_eq
        (fun u hu ↦ (mem_segreLineRight_iff_eq hw23 u).mpr ?_)
        (hL.trans (finrank_segreLineRight hw23).symm)⟩
      have hpol := hiso.polar_eq_zero w.2 hu
      simp only [polar_segreQuad, hw0, hw1, zero_mul, zero_add, sub_zero] at hpol
      have h01 : w.1 3 * u 0 + -w.1 2 * u 1 = 0 := by linear_combination hpol
      refine ⟨h01, ?_⟩
      by_cases hu_ker : (⟨u, hu⟩ : L) ∈ LinearMap.ker π₀₁
      · rcases Submodule.mem_span_singleton.mp (hw_span ▸ hu_ker) with ⟨c, hc⟩
        have hu2 : u 2 = c * w.1 2 := by simpa using (congrFun (congrArg Subtype.val hc) 2).symm
        have hu3 : u 3 = c * w.1 3 := by simpa using (congrFun (congrArg Subtype.val hc) 3).symm
        rw [hu2, hu3]; ring
      · have hu01_ne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
          by_contra! h0
          exact hu_ker (LinearMap.mem_ker.mpr <| by
            ext i; fin_cases i <;> simp [π₀₁, h0.1, h0.2])
        have hsu := hiso.apply_eq_zero hu
        simp only [segreQuad_apply] at hsu
        rcases hu01_ne with hu0_ne | hu1_ne
        · exact mul_left_cancel₀ hu0_ne <| by
            linear_combination u 2 * h01 - w.1 2 * hsu
        · exact mul_left_cancel₀ hu1_ne <| by
            linear_combination u 3 * h01 - w.1 3 * hsu
    · have hbot : LinearMap.ker π₀₁ = ⊥ :=
        (Submodule.eq_of_le_of_finrank_eq bot_le (by rw [finrank_bot, hk0])).symm
      have hinj : Function.Injective π₀₁ := LinearMap.ker_eq_bot.mp hbot
      have hsurj : Function.Surjective π₀₁ := by
        rw [← LinearMap.range_eq_top]
        exact Submodule.eq_top_of_finrank_eq
          ((LinearMap.finrank_range_of_inj hinj).trans (hL.trans (Module.finrank_fin_fun k).symm))
      obtain ⟨u, hu⟩ := hsurj ![1, 0]
      obtain ⟨v, hv⟩ := hsurj ![0, 1]
      have hu0 : u.1 0 = 1 := congrFun hu 0
      have hu1 : u.1 1 = 0 := congrFun hu 1
      have hv0 : v.1 0 = 0 := congrFun hv 0
      have hv1 : v.1 1 = 1 := congrFun hv 1
      have hu3 : u.1 3 = 0 := by simpa [segreQuad_apply, hu0, hu1] using hiso.apply_eq_zero u.2
      have hv2 : v.1 2 = 0 := by simpa [segreQuad_apply, hv0, hv1] using hiso.apply_eq_zero v.2
      have huv : v.1 3 = u.1 2 := by
        have hp := hiso.polar_eq_zero u.2 v.2
        simp only [polar_segreQuad, hu0, hu1, hu3, hv0, hv1, hv2, one_mul, mul_one,
          mul_zero, add_zero, sub_zero] at hp
        exact sub_eq_zero.mp hp
      have hne : u.1 2 ≠ 0 ∨ (-1 : k) ≠ 0 := Or.inr (neg_ne_zero.mpr one_ne_zero)
      refine Or.inl ⟨u.1 2, -1, hne, Submodule.eq_of_le_of_finrank_eq (fun z hz ↦ ?_)
        (hL.trans (finrank_segreLineLeft hne).symm)⟩
      have hz_eq : (⟨z, hz⟩ : L) = z 0 • u + z 1 • v := hinj <| by
        ext i; fin_cases i <;> simp [π₀₁, hu0, hu1, hv0, hv1]
      have hz_val : z = z 0 • u.1 + z 1 • v.1 := by simpa using congrArg Subtype.val hz_eq
      refine (mem_segreLineLeft_iff (u.1 2) (-1) z).mpr ⟨z 0, z 1, ?_⟩
      (conv_rhs => rw [hz_val])
      ext i; fin_cases i <;> simp [hu0, hu1, hu3, hv0, hv1, hv2, huv, mul_comm]
  · rintro (⟨α, β, _, rfl⟩ | ⟨γ, δ, _, rfl⟩)
    · exact isTotallyIsotropic_segreLineLeft α β
    · exact isTotallyIsotropic_segreLineRight γ δ

/-- Substitution criterion for `segreLineLeft α β` to annihilate `step2LinPart H₁` and
`step2QuadPart H₁`. -/
theorem segreLineLeft_le_ker_and_isotropic_iff {k : Type*} [Field k]
    (H₁ : QuadraticForm k (Fin 6 → k)) (α β : k) :
    (segreLineLeft α β ≤ LinearMap.ker (step2LinPart H₁) ∧
      QuadraticMap.IsTotallyIsotropic (step2QuadPart H₁) (segreLineLeft α β)) ↔
      ∀ y₁ y₂ : k, step2LinPart H₁ ![-β * y₁, -β * y₂, α * y₁, α * y₂] = 0 ∧
        step2QuadPart H₁ ![-β * y₁, -β * y₂, α * y₁, α * y₂] = 0 := by
  rw [QuadraticMap.isTotallyIsotropic_iff]
  constructor
  · rintro ⟨hlin, hquad⟩ y₁ y₂
    have hm : ![-β * y₁, -β * y₂, α * y₁, α * y₂] ∈ segreLineLeft α β :=
      (mem_segreLineLeft_iff α β _).mpr ⟨y₁, y₂, rfl⟩
    exact ⟨LinearMap.mem_ker.mp (hlin hm), hquad _ hm⟩
  · intro h
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩ <;>
      rcases (mem_segreLineLeft_iff α β u).mp hu with ⟨y₁, y₂, rfl⟩
    · exact LinearMap.mem_ker.mpr (h y₁ y₂).1
    · exact (h y₁ y₂).2

/-- Substitution criterion for `segreLineRight γ δ` to annihilate `step2LinPart H₁` and
`step2QuadPart H₁`. -/
theorem segreLineRight_le_ker_and_isotropic_iff {k : Type*} [Field k]
    (H₁ : QuadraticForm k (Fin 6 → k)) (γ δ : k) :
    (segreLineRight γ δ ≤ LinearMap.ker (step2LinPart H₁) ∧
      QuadraticMap.IsTotallyIsotropic (step2QuadPart H₁) (segreLineRight γ δ)) ↔
      ∀ x₁ x₂ : k, step2LinPart H₁ ![-δ * x₁, γ * x₁, -δ * x₂, γ * x₂] = 0 ∧
        step2QuadPart H₁ ![-δ * x₁, γ * x₁, -δ * x₂, γ * x₂] = 0 := by
  rw [QuadraticMap.isTotallyIsotropic_iff]
  constructor
  · rintro ⟨hlin, hquad⟩ x₁ x₂
    have hm : ![-δ * x₁, γ * x₁, -δ * x₂, γ * x₂] ∈ segreLineRight γ δ :=
      (mem_segreLineRight_iff γ δ _).mpr ⟨x₁, x₂, rfl⟩
    exact ⟨LinearMap.mem_ker.mp (hlin hm), hquad _ hm⟩
  · intro h
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩ <;>
      rcases (mem_segreLineRight_iff γ δ u).mp hu with ⟨x₁, x₂, rfl⟩
    · exact LinearMap.mem_ker.mpr (h x₁ x₂).1
    · exact (h x₁ x₂).2

/-- Membership of `segreLineLeft α β` in `step2SegreLineSet H₁` for `(α, β) ≠ (0, 0)`. -/
theorem segreLineLeft_mem_step2SegreLineSet_iff {k : Type*} [Field k]
    (H₁ : QuadraticForm k (Fin 6 → k)) {α β : k} (hne : α ≠ 0 ∨ β ≠ 0) :
    segreLineLeft α β ∈ step2SegreLineSet H₁ ↔
      ∀ y₁ y₂ : k, step2LinPart H₁ ![-β * y₁, -β * y₂, α * y₁, α * y₂] = 0 ∧
        step2QuadPart H₁ ![-β * y₁, -β * y₂, α * y₁, α * y₂] = 0 := by
  rw [mem_step2SegreLineSet_iff, finrank_segreLineLeft hne,
    and_iff_right rfl, and_iff_right (isTotallyIsotropic_segreLineLeft α β),
    segreLineLeft_le_ker_and_isotropic_iff]

/-- Membership of `segreLineRight γ δ` in `step2SegreLineSet H₁` for `(γ, δ) ≠ (0, 0)`. -/
theorem segreLineRight_mem_step2SegreLineSet_iff {k : Type*} [Field k]
    (H₁ : QuadraticForm k (Fin 6 → k)) {γ δ : k} (hne : γ ≠ 0 ∨ δ ≠ 0) :
    segreLineRight γ δ ∈ step2SegreLineSet H₁ ↔
      ∀ x₁ x₂ : k, step2LinPart H₁ ![-δ * x₁, γ * x₁, -δ * x₂, γ * x₂] = 0 ∧
        step2QuadPart H₁ ![-δ * x₁, γ * x₁, -δ * x₂, γ * x₂] = 0 := by
  rw [mem_step2SegreLineSet_iff, finrank_segreLineRight hne,
    and_iff_right rfl, and_iff_right (isTotallyIsotropic_segreLineRight γ δ),
    segreLineRight_le_ker_and_isotropic_iff]

end SegreRuling

/-! ### 3. At Most Two Codimension-One Isotropic Subspaces and Explicit Enumerations -/

section CodimOneIsotropic

/-- Set of codimension-`1` totally `Q`-isotropic subspaces of a module `V`. -/
def codimOneIsotropicSetOf {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (Q : QuadraticForm k V) : Set (Submodule k V) :=
  {W : Submodule k V | Module.finrank k W + 1 = Module.finrank k V ∧
    QuadraticMap.IsTotallyIsotropic Q W}

/-- Definitional unfolding of `codimOneIsotropicSetOf`. -/
theorem codimOneIsotropicSetOf_def {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (Q : QuadraticForm k V) :
    codimOneIsotropicSetOf Q =
      {W : Submodule k V | Module.finrank k W + 1 = Module.finrank k V ∧
        QuadraticMap.IsTotallyIsotropic Q W} := by rfl

/-- Membership characterization for `codimOneIsotropicSetOf`. -/
@[simp] theorem mem_codimOneIsotropicSetOf_iff {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] (Q : QuadraticForm k V) (W : Submodule k V) :
    W ∈ codimOneIsotropicSetOf Q ↔
      Module.finrank k W + 1 = Module.finrank k V ∧
        QuadraticMap.IsTotallyIsotropic Q W := by rfl

/-- If a nonzero quadratic form `Q` on a finite-dimensional vector space `V` vanishes on a
codimension-`1` subspace `W = ker ℓ`, then `Q` factors as `Q v = ℓ v * m v` for a nonzero
linear form `m`. -/
theorem exists_linear_factor_of_codimOneIsotropicOf {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V] (Q : QuadraticForm k V)
    (hQ : ¬ QuadraticMap.IsTotallyIsotropic Q ⊤) {W : Submodule k V}
    (hW : W ∈ codimOneIsotropicSetOf Q) (ℓ : V →ₗ[k] k) (hℓ : LinearMap.ker ℓ = W) :
    ∃ m : V →ₗ[k] k, m ≠ 0 ∧ ∀ v : V, Q v = ℓ v * m v := by
  rcases hW with ⟨hdim, hiso⟩
  have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ by
    rw [h0, LinearMap.ker_zero] at hℓ
    rw [← hℓ, finrank_top] at hdim; omega
  obtain ⟨u, hu⟩ : ∃ u : V, ℓ u ≠ 0 := by
    by_contra! h; exact hℓ_ne (LinearMap.ext h)
  let v₀ : V := (ℓ u)⁻¹ • u
  have hv₀ : ℓ v₀ = 1 := by simp [v₀, hu]
  let m : V →ₗ[k] k := (QuadraticMap.polarBilin Q).flip v₀ - Q v₀ • ℓ
  have hfac (v : V) : Q v = ℓ v * m v := by
    let w : V := v - ℓ v • v₀
    have hw : w ∈ W := by
      rw [← hℓ, LinearMap.mem_ker]; simp [w, hv₀]
    have hsplit : v = w + ℓ v • v₀ := by simp [w]
    have hadd : Q (w + ℓ v • v₀) =
        Q w + QuadraticMap.polar Q w (ℓ v • v₀) + Q (ℓ v • v₀) := by
      simp only [QuadraticMap.polar]; ring
    have hpol0 : QuadraticMap.polar Q v₀ v₀ = 2 * Q v₀ := by
      have h2 : v₀ + v₀ = (2 : k) • v₀ := (two_smul k v₀).symm
      rw [QuadraticMap.polar, h2, QuadraticMap.map_smul, smul_eq_mul]; ring
    (conv_lhs => rw [hsplit])
    rw [hadd, hiso.apply_eq_zero hw, zero_add, QuadraticMap.polar_smul_right,
      QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul]
    have hpolw : QuadraticMap.polar Q w v₀ =
        QuadraticMap.polar Q v v₀ - ℓ v * QuadraticMap.polar Q v₀ v₀ := by
      dsimp [w]
      rw [QuadraticMap.polar_sub_left, QuadraticMap.polar_smul_left, smul_eq_mul]
    rw [hpolw, hpol0]
    simp only [m, LinearMap.sub_apply, LinearMap.flip_apply,
      QuadraticMap.polarBilin_apply_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  refine ⟨m, fun hm0 ↦ hQ ?_, hfac⟩
  rw [QuadraticMap.isTotallyIsotropic_iff]
  intro v _; rw [hfac v, hm0]; simp

/-- If `Q v = ℓ v * m v` for all `v : V`, then every totally `Q`-isotropic subspace `U` is
contained in `ker ℓ` or in `ker m`. -/
theorem le_ker_or_le_ker_of_forall_eq_mul {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] (Q : QuadraticForm k V) (ℓ m : V →ₗ[k] k)
    (hQ : ∀ v : V, Q v = ℓ v * m v) (U : Submodule k V)
    (hU : QuadraticMap.IsTotallyIsotropic Q U) :
    U ≤ LinearMap.ker ℓ ∨ U ≤ LinearMap.ker m := by
  by_contra! h
  obtain ⟨a, haU, haℓ⟩ := IsConcreteLE.not_le_iff_exists.mp h.1
  obtain ⟨b, hbU, hbm⟩ := IsConcreteLE.not_le_iff_exists.mp h.2
  rw [LinearMap.mem_ker] at haℓ hbm
  have ham : m a = 0 :=
    (mul_eq_zero.mp ((hQ a).symm.trans (hU.apply_eq_zero haU))).resolve_left haℓ
  have hbℓ : ℓ b = 0 :=
    (mul_eq_zero.mp ((hQ b).symm.trans (hU.apply_eq_zero hbU))).resolve_right hbm
  have hab := (hQ (a + b)).symm.trans (hU.apply_eq_zero (U.add_mem haU hbU))
  rw [map_add, map_add, hbℓ, ham, add_zero, zero_add] at hab
  exact mul_ne_zero haℓ hbm hab

private theorem subset_pair_codimOneIsotropicSetOf {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] (Q : QuadraticForm k V)
    (hQ : ¬ QuadraticMap.IsTotallyIsotropic Q ⊤) {W₁ : Submodule k V}
    (hW₁ : W₁ ∈ codimOneIsotropicSetOf Q) :
    ∃ W₂ : Submodule k V, codimOneIsotropicSetOf Q ⊆ {W₁, W₂} := by
  have hquot : Module.finrank k (V ⧸ W₁) = Module.finrank k k := by
    have := Submodule.finrank_quotient_add_finrank W₁
    have := hW₁.1
    rw [Module.finrank_self]; omega
  let φ := LinearEquiv.ofFinrankEq (V ⧸ W₁) k hquot
  let ℓ : V →ₗ[k] k := φ.toLinearMap.comp W₁.mkQ
  have hkerℓ : LinearMap.ker ℓ = W₁ := by ext v; simp [ℓ]
  obtain ⟨m, hm_ne, hfac⟩ :=
    exists_linear_factor_of_codimOneIsotropicOf Q hQ hW₁ ℓ hkerℓ
  have hkerm_dim : Module.finrank k (LinearMap.ker m) + 1 = Module.finrank k V := by
    obtain ⟨u, hu⟩ : ∃ u : V, m u ≠ 0 := by by_contra! h; exact hm_ne (LinearMap.ext h)
    have hrng : LinearMap.range m = ⊤ := eq_top_iff.mpr fun c _ ↦
      ⟨(c * (m u)⁻¹) • u, by simp [mul_assoc, inv_mul_cancel₀ hu]⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker m
    rw [hrng, finrank_top, Module.finrank_self] at hrk; omega
  refine ⟨LinearMap.ker m, fun W ⟨hWdim, hWiso⟩ ↦ ?_⟩
  rcases le_ker_or_le_ker_of_forall_eq_mul Q ℓ m hfac W hWiso with hleℓ | hlem
  · rw [hkerℓ] at hleℓ
    exact Set.mem_insert_iff.mpr (Or.inl
      (Submodule.eq_of_le_of_finrank_eq hleℓ (by have := hW₁.1; omega)))
  · exact Set.mem_insert_iff.mpr (Or.inr <| Set.mem_singleton_iff.mpr
      (Submodule.eq_of_le_of_finrank_eq hlem (by omega)))

/-- If `Q` is not identically zero on `V`, `codimOneIsotropicSetOf Q` is finite. -/
theorem finite_codimOneIsotropicSetOf {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [Module.Finite k V] (Q : QuadraticForm k V)
    (hQ : ¬ QuadraticMap.IsTotallyIsotropic Q ⊤) :
    (codimOneIsotropicSetOf Q).Finite := by
  by_cases hne : (codimOneIsotropicSetOf Q).Nonempty
  · obtain ⟨W₁, hW₁⟩ := hne
    obtain ⟨W₂, hsub⟩ := subset_pair_codimOneIsotropicSetOf Q hQ hW₁
    exact ((Set.finite_singleton W₂).insert W₁).subset hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

/-- If `Q` is not identically zero on `V`, `codimOneIsotropicSetOf Q` has at most `2` elements. -/
theorem ncard_codimOneIsotropicSetOf_le_two {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [Module.Finite k V] (Q : QuadraticForm k V)
    (hQ : ¬ QuadraticMap.IsTotallyIsotropic Q ⊤) :
    (codimOneIsotropicSetOf Q).ncard ≤ 2 := by
  by_cases hne : (codimOneIsotropicSetOf Q).Nonempty
  · obtain ⟨W₁, hW₁⟩ := hne
    obtain ⟨W₂, hsub⟩ := subset_pair_codimOneIsotropicSetOf Q hQ hW₁
    refine (Set.ncard_le_ncard hsub ((Set.finite_singleton W₂).insert W₁)).trans ?_
    exact (Set.ncard_insert_le W₁ {W₂}).trans (by simp)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
    omega

/-- Set of codimension-`1` totally `G`-isotropic subspaces of `V ≤ (Fin 6 → k)`. -/
def codimOneIsotropicSet (k : Type*) [Field k] (V : Submodule k (Fin 6 → k)) :
    Set (Submodule k (Fin 6 → k)) :=
  {W : Submodule k (Fin 6 → k) | W ≤ V ∧ Module.finrank k W + 1 = Module.finrank k V ∧
    QuadraticMap.IsTotallyIsotropic (kleinG k) W}

/-- Definitional unfolding of `codimOneIsotropicSet`. -/
theorem codimOneIsotropicSet_def (k : Type*) [Field k] (V : Submodule k (Fin 6 → k)) :
    codimOneIsotropicSet k V =
      {W : Submodule k (Fin 6 → k) | W ≤ V ∧
        Module.finrank k W + 1 = Module.finrank k V ∧
        QuadraticMap.IsTotallyIsotropic (kleinG k) W} := by rfl

/-- Membership characterization for `codimOneIsotropicSet`. -/
@[simp] theorem mem_codimOneIsotropicSet_iff {k : Type*} [Field k]
    (V W : Submodule k (Fin 6 → k)) :
    W ∈ codimOneIsotropicSet k V ↔
      W ≤ V ∧ Module.finrank k W + 1 = Module.finrank k V ∧
        QuadraticMap.IsTotallyIsotropic (kleinG k) W := by rfl

private theorem not_isTotallyIsotropic_restrict_top {k : Type*} [Field k]
    {V : Submodule k (Fin 6 → k)} (hV : ¬ QuadraticMap.IsTotallyIsotropic (kleinG k) V) :
    ¬ QuadraticMap.IsTotallyIsotropic ((kleinG k).restrict V) ⊤ := by
  intro htop; apply hV
  rw [QuadraticMap.isTotallyIsotropic_iff]
  intro z hz
  exact (QuadraticMap.isTotallyIsotropic_iff.mp htop) ⟨z, hz⟩ Submodule.mem_top

private theorem map_comap_subtype_of_le {k : Type*} [Field k]
    {V W : Submodule k (Fin 6 → k)} (hle : W ≤ V) :
    (W.comap V.subtype).map V.subtype = W := by
  apply Submodule.map_comap_eq_self
  rwa [Submodule.range_subtype]

private theorem comap_mem_codimOneIsotropicSetOf_restrict {k : Type*} [Field k]
    {V W : Submodule k (Fin 6 → k)} (hW : W ∈ codimOneIsotropicSet k V) :
    W.comap V.subtype ∈ codimOneIsotropicSetOf ((kleinG k).restrict V) := by
  rcases hW with ⟨hle, hdim, hiso⟩
  let T := W.comap V.subtype
  have hmap : LinearMap.range (V.subtype.comp T.subtype) = W := by
    have hr : LinearMap.range (V.subtype.comp T.subtype) = T.map V.subtype := by ext; simp
    exact hr.trans (map_comap_subtype_of_le hle)
  have hfin : Module.finrank k T = Module.finrank k W := by
    rw [← hmap]
    exact (LinearMap.finrank_range_of_inj
      (fun _ _ h ↦ T.injective_subtype (V.injective_subtype h))).symm
  exact ⟨by rw [hfin, hdim], hiso.restrict V⟩

/-- Linear-factor decomposition of `kleinG k` on a non-isotropic subspace `V` along a
codimension-`1` `G`-isotropic subspace `W = ker ℓ`. -/
theorem exists_linear_factor_of_codimOneIsotropic {k : Type*} [Field k]
    {V W : Submodule k (Fin 6 → k)} (hV : ¬ QuadraticMap.IsTotallyIsotropic (kleinG k) V)
    (hW : W ∈ codimOneIsotropicSet k V) (ℓ : V →ₗ[k] k)
    (hℓ : LinearMap.ker ℓ = W.comap V.subtype) :
    ∃ m : V →ₗ[k] k, m ≠ 0 ∧ ∀ v : V, kleinG k v.1 = ℓ v * m v :=
  exists_linear_factor_of_codimOneIsotropicOf ((kleinG k).restrict V)
    (not_isTotallyIsotropic_restrict_top hV)
    (comap_mem_codimOneIsotropicSetOf_restrict hW) ℓ hℓ

private theorem codimOneIsotropicSet_subset_image {k : Type*} [Field k]
    (V : Submodule k (Fin 6 → k)) :
    codimOneIsotropicSet k V ⊆
      (fun T : Submodule k V ↦ T.map V.subtype) ''
        codimOneIsotropicSetOf ((kleinG k).restrict V) :=
  fun W hW ↦ ⟨W.comap V.subtype, comap_mem_codimOneIsotropicSetOf_restrict hW,
    map_comap_subtype_of_le hW.1⟩

/-- If `V ≤ Fin 6 → k` is not totally `G`-isotropic, `codimOneIsotropicSet k V` is finite. -/
theorem finite_codimOneIsotropicSet {k : Type*} [Field k] (V : Submodule k (Fin 6 → k))
    (hV : ¬ QuadraticMap.IsTotallyIsotropic (kleinG k) V) :
    (codimOneIsotropicSet k V).Finite :=
  ((finite_codimOneIsotropicSetOf ((kleinG k).restrict V)
    (not_isTotallyIsotropic_restrict_top hV)).image _).subset
    (codimOneIsotropicSet_subset_image V)

/-- If `V ≤ Fin 6 → k` is not totally `G`-isotropic, `codimOneIsotropicSet k V` has at most `2`
elements. -/
theorem ncard_codimOneIsotropicSet_le_two {k : Type*} [Field k]
    (V : Submodule k (Fin 6 → k)) (hV : ¬ QuadraticMap.IsTotallyIsotropic (kleinG k) V) :
    (codimOneIsotropicSet k V).ncard ≤ 2 := by
  have hfin := finite_codimOneIsotropicSetOf ((kleinG k).restrict V)
    (not_isTotallyIsotropic_restrict_top hV)
  exact (Set.ncard_le_ncard (codimOneIsotropicSet_subset_image V) (hfin.image _)).trans
    ((Set.ncard_image_le hfin).trans
      (ncard_codimOneIsotropicSetOf_le_two _ (not_isTotallyIsotropic_restrict_top hV)))

private theorem mem_span_pair {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {u₁ u₂ z : V} (hz : z ∈ Submodule.span k {u₁, u₂}) :
    ∃ c₁ c₂ : k, z = c₁ • u₁ + c₂ • u₂ := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add _ _ _ _ hx hy =>
      rcases hx with ⟨p₁, p₂, rfl⟩; rcases hy with ⟨q₁, q₂, rfl⟩
      exact ⟨p₁ + q₁, p₂ + q₂, by module⟩
  | smul r _ _ hx =>
      rcases hx with ⟨p₁, p₂, rfl⟩
      exact ⟨r * p₁, r * p₂, by module⟩

private theorem mem_span_triple {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {u₁ u₂ u₃ z : V} (hz : z ∈ Submodule.span k {u₁, u₂, u₃}) :
    ∃ c₁ c₂ c₃ : k, z = c₁ • u₁ + c₂ • u₂ + c₃ • u₃ := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, by simp⟩
      · exact ⟨0, 0, 1, by simp⟩
  | zero => exact ⟨0, 0, 0, by simp⟩
  | add _ _ _ _ hx hy =>
      rcases hx with ⟨p₁, p₂, p₃, rfl⟩; rcases hy with ⟨q₁, q₂, q₃, rfl⟩
      exact ⟨p₁ + q₁, p₂ + q₂, p₃ + q₃, by module⟩
  | smul r _ _ hx =>
      rcases hx with ⟨p₁, p₂, p₃, rfl⟩
      exact ⟨r * p₁, r * p₂, r * p₃, by module⟩

private theorem finrank_span_of_li_pair {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {u₁ u₂ : V} (hli : LinearIndependent k ![u₁, u₂]) :
    Module.finrank k (Submodule.span k {u₁, u₂}) = 2 := by
  have hr : ({u₁, u₂} : Set V) = Set.range ![u₁, u₂] := by
    ext x; constructor
    · rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  rw [hr, Module.finrank_eq_card_basis (Module.Basis.span hli), Fintype.card_fin]

private theorem finrank_span_of_li_triple {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {u₁ u₂ u₃ : V} (hli : LinearIndependent k ![u₁, u₂, u₃]) :
    Module.finrank k (Submodule.span k {u₁, u₂, u₃}) = 3 := by
  have hr : ({u₁, u₂, u₃} : Set V) = Set.range ![u₁, u₂, u₃] := by
    ext x; constructor
    · rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  rw [hr, Module.finrank_eq_card_basis (Module.Basis.span hli), Fintype.card_fin]

/-- `span {e₀, e₁, a • e₂ + b • e₃}` is totally `G`-isotropic iff `a = 0 ∨ b = 0`. -/
theorem isTotallyIsotropic_span_e0_e1_add_e2_e3_iff {k : Type*} [Field k] (a b : k) :
    QuadraticMap.IsTotallyIsotropic (kleinG k)
      (Submodule.span k {Pi.single 0 1, Pi.single 1 1,
        a • Pi.single 2 1 + b • Pi.single 3 1}) ↔ a = 0 ∨ b = 0 := by
  let v₂ : Fin 6 → k := a • Pi.single 2 1 + b • Pi.single 3 1
  constructor
  · intro hiso
    have hmem : v₂ ∈ Submodule.span k
        {(Pi.single 0 (1 : k) : Fin 6 → k), Pi.single 1 1, v₂} :=
      Submodule.subset_span (by simp)
    simpa [kleinG_apply, v₂] using hiso.apply_eq_zero hmem
  · intro hab
    rw [QuadraticMap.isTotallyIsotropic_iff]; intro z hz
    rcases mem_span_triple hz with ⟨c₀, c₁, c₂, rfl⟩
    rcases hab with rfl | rfl <;> simp [kleinG_apply]

/-- On `span {e₀, e₁, a • e₂ + b • e₃}` with `a ≠ 0` and `b ≠ 0`, `span {e₀, e₁}` is the unique
codimension-`1` `G`-isotropic subspace. -/
theorem codimOneIsotropicSet_span_e0_e1_add_e2_e3 {k : Type*} [Field k] {a b : k}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    codimOneIsotropicSet k
      (Submodule.span k {Pi.single 0 1, Pi.single 1 1,
        a • Pi.single 2 1 + b • Pi.single 3 1}) =
      {Submodule.span k {Pi.single 0 1, Pi.single 1 1}} := by
  let v₂ : Fin 6 → k := a • Pi.single 2 1 + b • Pi.single 3 1
  have hli : LinearIndependent k ![Pi.single 0 (1 : k), Pi.single 1 1, v₂] :=
    Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      have hs : g 0 • Pi.single 0 (1 : k) + g 1 • Pi.single 1 1 + g 2 • v₂ = 0 := by
        simpa [Fin.sum_univ_three, add_assoc] using hg
      fin_cases i
      · simpa [v₂] using congrFun hs 0
      · simpa [v₂] using congrFun hs 1
      · simpa [v₂, ha] using congrFun hs 2
  have hVdim : Module.finrank k
      (Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k), Pi.single 1 1, v₂}) = 3 :=
    finrank_span_of_li_triple hli
  have hW₀_iso : QuadraticMap.IsTotallyIsotropic (kleinG k)
      (Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k), Pi.single 1 1}) := by
    rw [span2_eq_spanFin6]
    exact isTotallyIsotropic_spanFin6_of_vanish _ fun z hz ↦ by
      simp [kleinG_apply, hz 2 (by decide), hz 4 (by decide), hz 5 (by decide)]
  ext W; simp only [mem_codimOneIsotropicSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hle, hWdim, hiso⟩
    refine Submodule.eq_of_le_of_finrank_eq (fun z hz ↦ ?_)
      (by rw [finrank_span2_single (by decide)]; rw [hVdim] at hWdim; omega)
    rcases mem_span_triple (hle hz) with ⟨c₀, c₁, c₂, rfl⟩
    have hg := hiso.apply_eq_zero hz
    have hc2 : c₂ = 0 := by
      simp only [kleinG_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
        sub_zero, smul_eq_mul] at hg
      have hsq : a * b * (c₂ * c₂) = 0 := by linear_combination hg
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left (mul_ne_zero ha hb))
    rw [hc2, zero_smul, add_zero]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rintro rfl
    exact ⟨Submodule.span_mono (by intro x hx; simp at hx ⊢; tauto),
      by rw [finrank_span2_single (by decide), hVdim], hW₀_iso⟩

/-- `span {e₀, a • e₁ + b • e₂ + c • e₃}` is totally `G`-isotropic iff `b = 0 ∨ c = 0`. -/
theorem isTotallyIsotropic_span_e0_add_e1_e2_e3_iff {k : Type*} [Field k] (a b c : k) :
    QuadraticMap.IsTotallyIsotropic (kleinG k)
      (Submodule.span k {Pi.single 0 1,
        a • Pi.single 1 1 + b • Pi.single 2 1 + c • Pi.single 3 1}) ↔ b = 0 ∨ c = 0 := by
  let v₁ : Fin 6 → k := a • Pi.single 1 1 + b • Pi.single 2 1 + c • Pi.single 3 1
  constructor
  · intro hiso
    have hmem : v₁ ∈ Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k), v₁} :=
      Submodule.subset_span (by simp)
    simpa [kleinG_apply, v₁] using hiso.apply_eq_zero hmem
  · intro hbc
    rw [QuadraticMap.isTotallyIsotropic_iff]; intro z hz
    rcases mem_span_pair hz with ⟨d₀, d₁, rfl⟩
    rcases hbc with rfl | rfl <;> simp [kleinG_apply]

/-- On `span {e₀, a • e₁ + b • e₂ + c • e₃}` with `b ≠ 0` and `c ≠ 0`, `span {e₀}` is the unique
codimension-`1` `G`-isotropic subspace. -/
theorem codimOneIsotropicSet_span_e0_add_e1_e2_e3 {k : Type*} [Field k] (a : k) {b c : k}
    (hb : b ≠ 0) (hc : c ≠ 0) :
    codimOneIsotropicSet k
      (Submodule.span k {Pi.single 0 1,
        a • Pi.single 1 1 + b • Pi.single 2 1 + c • Pi.single 3 1}) =
      {Submodule.span k {Pi.single 0 1}} := by
  let v₁ : Fin 6 → k := a • Pi.single 1 1 + b • Pi.single 2 1 + c • Pi.single 3 1
  have hli : LinearIndependent k ![Pi.single 0 (1 : k), v₁] :=
    Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      have hs : g 0 • Pi.single 0 (1 : k) + g 1 • v₁ = 0 := by
        simpa [Fin.sum_univ_two] using hg
      fin_cases i
      · simpa [v₁] using congrFun hs 0
      · simpa [v₁, hb] using congrFun hs 2
  have hVdim : Module.finrank k
      (Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k), v₁}) = 2 :=
    finrank_span_of_li_pair hli
  have hW₀_dim : Module.finrank k (Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k)}) = 1 :=
    finrank_span_singleton (by simp)
  have hW₀_iso : QuadraticMap.IsTotallyIsotropic (kleinG k)
      (Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k)}) :=
    QuadraticMap.isTotallyIsotropic_span_singleton_iff.mpr (by simp [kleinG_apply])
  ext W; simp only [mem_codimOneIsotropicSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hle, hWdim, hiso⟩
    refine Submodule.eq_of_le_of_finrank_eq (fun z hz ↦ ?_)
      (by rw [hW₀_dim]; rw [hVdim] at hWdim; omega)
    rcases mem_span_pair (hle hz) with ⟨d₀, d₁, rfl⟩
    have hg := hiso.apply_eq_zero hz
    have hd1 : d₁ = 0 := by
      simp only [kleinG_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
        sub_zero, smul_eq_mul] at hg
      have hsq : b * c * (d₁ * d₁) = 0 := by linear_combination hg
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left (mul_ne_zero hb hc))
    rw [hd1, zero_smul, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rintro rfl
    exact ⟨Submodule.span_mono (by intro x hx; simp at hx ⊢; tauto),
      by rw [hW₀_dim, hVdim], hW₀_iso⟩

/-- On `span {e₀, e₂, e₃}`, the codimension-`1` `G`-isotropic subspaces are precisely
`span {e₀, e₂}` and `span {e₀, e₃}`. -/
theorem codimOneIsotropicSet_span_e0_e2_e3 {k : Type*} [Field k] :
    codimOneIsotropicSet k
      (Submodule.span k {Pi.single 0 1, Pi.single 2 1, Pi.single 3 1}) =
      {Submodule.span k {Pi.single 0 1, Pi.single 2 1},
        Submodule.span k {Pi.single 0 1, Pi.single 3 1}} := by
  let V := Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k), Pi.single 2 1, Pi.single 3 1}
  have hVeq : V = spanFin6 {0, 2, 3} := span3_eq_spanFin6 0 2 3
  have hVdim : Module.finrank k V = 3 := finrank_span3_single (by decide) (by decide) (by decide)
  ext W; simp only [mem_codimOneIsotropicSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hle, hWdim, hiso⟩
    let ℓ₂ : (Fin 6 → k) →ₗ[k] k := LinearMap.proj 2
    let ℓ₃ : (Fin 6 → k) →ₗ[k] k := LinearMap.proj 3
    have hprod : ∀ v : V, ((kleinG k).restrict V) v =
        (ℓ₂.comp V.subtype) v * (ℓ₃.comp V.subtype) v := by
      rintro ⟨z, hz⟩
      have hz' := (mem_spanFin6_iff {0, 2, 3} z).mp (hVeq ▸ hz)
      simp [kleinG_apply, ℓ₂, ℓ₃, hz' 1 (by decide), hz' 4 (by decide), hz' 5 (by decide)]
    rcases le_ker_or_le_ker_of_forall_eq_mul ((kleinG k).restrict V)
        (ℓ₂.comp V.subtype) (ℓ₃.comp V.subtype) hprod (W.comap V.subtype)
        (hiso.restrict V) with h2 | h3
    · refine Or.inr (Submodule.eq_of_le_of_finrank_eq (fun z hz ↦ ?_)
        (by rw [finrank_span2_single (by decide)]; rw [hVdim] at hWdim; omega))
      rw [span2_eq_spanFin6, mem_spanFin6_iff]
      have hzV := (mem_spanFin6_iff {0, 2, 3} z).mp (hVeq ▸ hle hz)
      have hz2 : z 2 = 0 := LinearMap.mem_ker.mp (h2 (x := ⟨z, hle hz⟩) hz)
      intro i hi; fin_cases i <;> simp_all
    · refine Or.inl (Submodule.eq_of_le_of_finrank_eq (fun z hz ↦ ?_)
        (by rw [finrank_span2_single (by decide)]; rw [hVdim] at hWdim; omega))
      rw [span2_eq_spanFin6, mem_spanFin6_iff]
      have hzV := (mem_spanFin6_iff {0, 2, 3} z).mp (hVeq ▸ hle hz)
      have hz3 : z 3 = 0 := LinearMap.mem_ker.mp (h3 (x := ⟨z, hle hz⟩) hz)
      intro i hi; fin_cases i <;> simp_all
  · rintro (rfl | rfl)
    · refine ⟨Submodule.span_mono (by intro x hx; simp at hx ⊢; tauto),
        by rw [finrank_span2_single (by decide), hVdim], ?_⟩
      rw [span2_eq_spanFin6]
      exact isTotallyIsotropic_spanFin6_of_vanish _ fun z hz ↦ by
        simp [kleinG_apply, hz 1 (by decide), hz 3 (by decide), hz 5 (by decide)]
    · refine ⟨Submodule.span_mono (by intro x hx; simp at hx ⊢; tauto),
        by rw [finrank_span2_single (by decide), hVdim], ?_⟩
      rw [span2_eq_spanFin6]
      exact isTotallyIsotropic_spanFin6_of_vanish _ fun z hz ↦ by
        simp [kleinG_apply, hz 1 (by decide), hz 2 (by decide), hz 5 (by decide)]

end CodimOneIsotropic

end Papers.arxiv_2309_06220

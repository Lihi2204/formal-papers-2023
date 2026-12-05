module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Néstor Jara, "Groupoid morphisms as an
   algebraic structure for nonautonomous dynamics", arXiv:2306.17655,
   https://arxiv.org/abs/2306.17655. Original paper copyright (c) 2023 the author, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2306_17655.PartialCotranslation

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Orthogonal Normal Forms and the Continuous Orthonormal Frame Conjecture

Canonical block-diagonal orthogonal projectors, pointwise and uniformly bounded orthogonal
diagonalization of partial cotranslations and constant-rank projector families, and analysis of
the continuous orthonormal frame conjecture, formalizing Section 5.17–5.20 (`lines 1042–1133`) of
Néstor Jara, *Groupoid morphisms as an algebraic structure for nonautonomous dynamics*
(`arXiv:2306.17655`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2306_17655`:
* **Canonical block projectors**: `stdBlockProj`, `stdBlockComplProj`,
  `constBlockComplPartialCotranslation`,
  `isPartialCotranslation_constBlockComplPartialCotranslation`,
  `continuous_constBlockComplPartialCotranslation`,
  `isOrthogonalPartialCotranslations_of_unitProjector_stdBlockProj`.
* **Pointwise and bounded orthogonal diagonalization**:
  `exists_bounded_conj_stdBlockProj`, `exists_conj_stdBlockProj_of_const_rank`,
  `exists_conj_stdBlockProj_unitProjector`, `exists_bounded_conj_stdBlockProj_unitProjector`.
* **Continuous orthonormal frame conjecture & counterexamples**:
  `HasContinuousOrthogonalFrame`, `ContinuousOrthogonalFrameConjecture`,
  `UnrankedContinuousOrthogonalFrameConjecture`, `hasContinuousOrthogonalFrame_of_discreteTopology`,
  `rankJumpModTwoProjector`, `not_unrankedContinuousOrthogonalFrameConjecture`,
  `mobiusProjector`, `isProjectorFamily_mobiusProjector`, `continuous_mobiusProjector`,
  `finrank_range_mobiusProjector`, `not_hasContinuousOrthogonalFrame_mobiusProjector`,
  `not_continuousOrthogonalFrameConjecture`.

## Source correspondence & errata

Corresponds to `main.tex` (Section 5.17–5.20, `lines 1042–1133`):
* Prop. 5.17 (, `1044–1066`): `exists_conj_stdBlockProj_unitProjector`.
* Prop. 5.18 (, , `1071–1114`): `exists_bounded_conj_stdBlockProj`.
* Cor. 5.19 (, , `1118–1124`):
  `exists_bounded_conj_stdBlockProj_unitProjector`.
* Conj. 5.20 (, `1128–1132`): `HasContinuousOrthogonalFrame`,
  `ContinuousOrthogonalFrameConjecture`, `UnrankedContinuousOrthogonalFrameConjecture`,
  `not_unrankedContinuousOrthogonalFrameConjecture`, `not_continuousOrthogonalFrameConjecture`.
* Errata: Conj. 5.20 omits the constant-rank hypothesis (disproved on disconnected
  `Multiplicative (ZMod 2)` via `not_unrankedContinuousOrthogonalFrameConjecture`), and even with
  constant rank `1` fails over `ℝ` on `Circle` because the Möbius line bundle has no global
  continuous unit section (`not_continuousOrthogonalFrameConjecture`); it holds unconditionally
  for discrete groups (`hasContinuousOrthogonalFrame_of_discreteTopology`, Remark `1149`).
-/

@[expose] public section

namespace Papers.arxiv_2306_17655

open Function Set Topology
open scoped InnerProductSpace Real

/-! ### 1. Canonical Block-Diagonal Projectors and Complementary Partial Cotranslations -/

section CanonicalBlockProjectors

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Canonical orthogonal projector `diag(Id_n, 0)` onto the first `n` coordinates of
`EuclideanSpace 𝕜 (Fin d)`. -/
noncomputable def stdBlockProj (d n : ℕ) :
    EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d) :=
  ∑ i : Fin d with i.val < n,
    (EuclideanSpace.proj i).smulRight (EuclideanSpace.single i (1 : 𝕜))

lemma stdBlockProj_def (d n : ℕ) :
    stdBlockProj (𝕜 := 𝕜) d n =
      ∑ i : Fin d with i.val < n,
        (EuclideanSpace.proj i).smulRight (EuclideanSpace.single i (1 : 𝕜)) := rfl

@[simp, grind =] lemma stdBlockProj_apply (d n : ℕ) (x : EuclideanSpace 𝕜 (Fin d)) (j : Fin d) :
    stdBlockProj d n x j = if j.val < n then x j else 0 := by
  rw [stdBlockProj_def, sum_apply]
  simp [Pi.single_apply]

/-- Canonical complementary orthogonal projector `diag(0, Id_{d - n})` onto the coordinates
`j ≥ n` of `EuclideanSpace 𝕜 (Fin d)`. -/
noncomputable def stdBlockComplProj (d n : ℕ) :
    EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d) :=
  ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin d)) - stdBlockProj d n

lemma stdBlockComplProj_def (d n : ℕ) :
    stdBlockComplProj (𝕜 := 𝕜) d n =
      ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin d)) - stdBlockProj d n := rfl

@[simp, grind =] lemma stdBlockComplProj_apply (d n : ℕ) (x : EuclideanSpace 𝕜 (Fin d))
    (j : Fin d) : stdBlockComplProj d n x j = if j.val < n then 0 else x j := by
  rw [stdBlockComplProj_def, sub_apply, ContinuousLinearMap.id_apply,
    PiLp.sub_apply, stdBlockProj_apply]
  split_ifs <;> simp

@[simp] lemma stdBlockProj_single (d n : ℕ) (i : Fin d) :
    stdBlockProj (𝕜 := 𝕜) d n (EuclideanSpace.single i (1 : 𝕜)) =
      if i.val < n then EuclideanSpace.single i (1 : 𝕜) else 0 := by
  ext j
  by_cases hi : i.val < n
  · simp only [stdBlockProj_apply, hi, ↓reduceIte]
    split_ifs with hj
    · rfl
    · have hne : j ≠ i := fun hji ↦ hj (hji ▸ hi)
      simp [hne]
  · simp only [stdBlockProj_apply, hi, ↓reduceIte, PiLp.zero_apply]
    split_ifs with hj
    · have hne : j ≠ i := fun hji ↦ hi (hji ▸ hj)
      simp [hne]
    · rfl

@[simp] lemma stdBlockComplProj_single (d n : ℕ) (i : Fin d) :
    stdBlockComplProj (𝕜 := 𝕜) d n (EuclideanSpace.single i (1 : 𝕜)) =
      if i.val < n then 0 else EuclideanSpace.single i (1 : 𝕜) := by
  ext j
  by_cases hi : i.val < n
  · simp only [stdBlockComplProj_apply, hi, ↓reduceIte, PiLp.zero_apply]
    split_ifs with hj
    · rfl
    · have hne : j ≠ i := fun hji ↦ hj (hji ▸ hi)
      simp [hne]
  · simp only [stdBlockComplProj_apply, hi, ↓reduceIte]
    split_ifs with hj
    · have hne : j ≠ i := fun hji ↦ hi (hji ▸ hj)
      simp [hne]
    · rfl

@[simp] lemma stdBlockProj_mul_self (d n : ℕ) :
    stdBlockProj (𝕜 := 𝕜) d n * stdBlockProj d n = stdBlockProj d n := by
  ext x j
  simp only [mul_apply_eq_comp, stdBlockProj_apply, ite_eq_left_iff, not_lt, right_eq_ite_iff]
  intro h1 h2; omega

@[simp] lemma stdBlockComplProj_mul_self (d n : ℕ) :
    stdBlockComplProj (𝕜 := 𝕜) d n * stdBlockComplProj d n = stdBlockComplProj d n := by
  ext x j
  simp only [mul_apply_eq_comp, stdBlockComplProj_apply, ite_eq_right_iff, left_eq_ite_iff, not_lt]
  intro h1 h2; omega

@[simp] lemma stdBlockProj_mul_compl (d n : ℕ) :
    stdBlockProj (𝕜 := 𝕜) d n * stdBlockComplProj d n = 0 := by
  ext x j
  simp only [mul_apply_eq_comp, stdBlockProj_apply, stdBlockComplProj_apply, zero_apply,
    PiLp.zero_apply, ite_eq_right_iff, ite_eq_left_iff, not_lt]
  intro h1 h2; omega

@[simp] lemma stdBlockComplProj_mul_proj (d n : ℕ) :
    stdBlockComplProj (𝕜 := 𝕜) d n * stdBlockProj d n = 0 := by
  ext x j
  simp only [mul_apply_eq_comp, stdBlockComplProj_apply, stdBlockProj_apply, zero_apply,
    PiLp.zero_apply, ite_eq_left_iff, not_lt, ite_eq_right_iff]
  intro h1 h2; omega

@[simp] lemma stdBlockProj_add_compl (d n : ℕ) :
    stdBlockProj (𝕜 := 𝕜) d n + stdBlockComplProj d n = 1 := by
  ext x j; simp; by_cases hj : j.val < n <;> simp [hj]

/-- When `n ≤ d`, `stdBlockProj d n` has rank `n`. -/
theorem finrank_range_stdBlockProj {d n : ℕ} (hn : n ≤ d) :
    Module.finrank 𝕜 (LinearMap.range (stdBlockProj (𝕜 := 𝕜) d n).toLinearMap) = n := by
  let b := EuclideanSpace.basisFun (Fin d) 𝕜
  let f : Fin n → Fin d := fun k ↦ ⟨k.val, lt_of_lt_of_le k.isLt hn⟩
  have hrange : LinearMap.range (stdBlockProj (𝕜 := 𝕜) d n).toLinearMap =
      Submodule.span 𝕜 (Set.range (b ∘ f)) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hexp : stdBlockProj (𝕜 := 𝕜) d n x = ∑ k : Fin n, x (f k) • b (f k) := by
        ext j; rw [stdBlockProj_apply]
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hj : j.val < n
        · simp only [hj, ↓reduceIte]
          rw [Finset.sum_eq_single ⟨j.val, hj⟩]
          · simp [b, f, EuclideanSpace.basisFun_apply]
          · intro k _ hkne
            have hne : j ≠ ⟨k.val, lt_of_lt_of_le k.isLt hn⟩ := by
              intro h; apply hkne
              exact Fin.ext (congrArg (Fin.val : Fin d → ℕ) h).symm
            simp [b, f, EuclideanSpace.basisFun_apply, hne]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        · simp only [hj, ↓reduceIte]
          rw [Finset.sum_eq_zero]
          intro k _
          have hne : j ≠ ⟨k.val, lt_of_lt_of_le k.isLt hn⟩ := by
            intro h; exact hj (h ▸ k.isLt)
          simp [b, f, EuclideanSpace.basisFun_apply, hne]
      change stdBlockProj (𝕜 := 𝕜) d n x ∈ _
      rw [hexp]
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      refine ⟨b (f k), ?_⟩
      simp [b, f, EuclideanSpace.basisFun_apply, k.isLt]
  have hinj : Function.Injective f := fun a b hab ↦
    Fin.ext (congrArg (Fin.val : Fin d → ℕ) hab)
  have hli : LinearIndependent 𝕜 (b ∘ f) := b.toBasis.linearIndependent.comp f hinj
  rw [hrange, Module.finrank_eq_card_basis (Module.Basis.span hli), Fintype.card_fin]

/-- Constant complementary partial cotranslation `V_hat(g, h) = diag(0, Id_{d - n})` used to
complete normalized partial cotranslations in Theorem 5.23. -/
noncomputable def constBlockComplPartialCotranslation (G : Type*) (d n : ℕ) :
    G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) :=
  fun _ _ ↦ stdBlockComplProj d n

lemma constBlockComplPartialCotranslation_def (G : Type*) (d n : ℕ) (g h : G) :
    constBlockComplPartialCotranslation (𝕜 := 𝕜) G d n g h = stdBlockComplProj d n := rfl

@[simp, grind =] lemma constBlockComplPartialCotranslation_apply (G : Type*) (d n : ℕ) (g h : G) :
    constBlockComplPartialCotranslation (𝕜 := 𝕜) G d n g h = stdBlockComplProj d n := rfl

/-- `constBlockComplPartialCotranslation` is a partial cotranslation on any group `G`. -/
theorem isPartialCotranslation_constBlockComplPartialCotranslation {G : Type*} [Group G]
    (d n : ℕ) :
    IsPartialCotranslation (constBlockComplPartialCotranslation (𝕜 := 𝕜) G d n) :=
  fun _ _ _ ↦ (stdBlockComplProj_mul_self (𝕜 := 𝕜) d n).symm

/-- `constBlockComplPartialCotranslation` is jointly continuous on any topological space `G`. -/
theorem continuous_constBlockComplPartialCotranslation {G : Type*} [TopologicalSpace G]
    (d n : ℕ) :
    Continuous (Function.uncurry (constBlockComplPartialCotranslation (𝕜 := 𝕜) G d n)) :=
  continuous_const

/-- Any partial cotranslation `W` with `unitProjector W = fun _ ↦ stdBlockProj d n` is mutually
orthogonal to `constBlockComplPartialCotranslation G d n`. -/
theorem isOrthogonalPartialCotranslations_of_unitProjector_stdBlockProj {G : Type*} [Group G]
    {d n : ℕ} {W : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hW : IsPartialCotranslation W) (hunit : unitProjector W = fun _ ↦ stdBlockProj d n) :
    IsOrthogonalPartialCotranslations W (constBlockComplPartialCotranslation G d n) := by
  intro g h k
  have h1 : W (h * g) k * W (h * g) 1 = W (h * g) k := hW.mul_one_right (h * g) k
  have h2 : W (h * g) 1 * W g h = W g h := hW.one_mul_left g h
  have hu : ∀ x : G, W x 1 = stdBlockProj d n := fun x ↦ congrFun hunit x
  refine ⟨?_, ?_⟩
  · calc W (h * g) k * stdBlockComplProj d n
        = (W (h * g) k * W (h * g) 1) * stdBlockComplProj d n := by rw [h1]
      _ = W (h * g) k * (stdBlockProj d n * stdBlockComplProj d n) := by rw [hu, mul_assoc]
      _ = 0 := by rw [stdBlockProj_mul_compl, mul_zero]
  · calc stdBlockComplProj d n * W g h
        = stdBlockComplProj d n * (W (h * g) 1 * W g h) := by rw [h2]
      _ = (stdBlockComplProj d n * stdBlockProj d n) * W g h := by rw [hu, ← mul_assoc]
      _ = 0 := by rw [stdBlockComplProj_mul_proj, zero_mul]

end CanonicalBlockProjectors

/-! ### 2. Orthogonal Frames and Uniformly Bounded Diagonalization (Props. 5.17–5.18, Cor. 5.19) -/

section OrthogonalDiagonalization

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma isCompl_range_ker_of_idempotent {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] {P : E →L[𝕜] E} (hP : IsIdempotentElem P) :
    IsCompl (LinearMap.range P.toLinearMap) (LinearMap.ker P.toLinearMap) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]; rintro _ ⟨⟨x, rfl⟩, hx⟩; rw [Submodule.mem_bot]
    have hx' : P (P x) = 0 := LinearMap.mem_ker.mp hx
    have hmul : P (P x) = P x := DFunLike.congr_fun hP.eq x
    exact hmul.symm.trans hx'
  · rw [eq_top_iff]; intro x _
    have hker : x - P x ∈ LinearMap.ker P.toLinearMap := by
      rw [LinearMap.mem_ker]; change P (x - P x) = 0
      rw [map_sub]; change P x - (P * P) x = 0; rw [hP.eq, sub_self]
    simpa [add_sub_cancel] using
      Submodule.add_mem_sup (LinearMap.mem_range_self P.toLinearMap x) hker

private lemma finrank_ker_eq_sub_of_finrank_range {d n : ℕ}
    {P : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)}
    (hrk : Module.finrank 𝕜 (LinearMap.range P.toLinearMap) = n) :
    n ≤ d ∧ Module.finrank 𝕜 (LinearMap.ker P.toLinearMap) = d - n := by
  have hrn := LinearMap.finrank_range_add_finrank_ker P.toLinearMap
  rw [hrk, finrank_euclideanSpace_fin] at hrn
  exact ⟨by omega, by omega⟩

private noncomputable def frameVec {d n : ℕ}
    {P : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)}
    (b₁ : OrthonormalBasis (Fin n) 𝕜 (LinearMap.range P.toLinearMap))
    (b₂ : OrthonormalBasis (Fin (d - n)) 𝕜 (LinearMap.ker P.toLinearMap))
    (i : Fin d) : EuclideanSpace 𝕜 (Fin d) :=
  if hi : i.val < n then (b₁ ⟨i.val, hi⟩ : EuclideanSpace 𝕜 (Fin d))
  else (b₂ ⟨i.val - n, by omega⟩ : EuclideanSpace 𝕜 (Fin d))

private lemma linearIndependent_frameVec {d n : ℕ} (hn : n ≤ d)
    {P : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)}
    (hP : IsIdempotentElem P)
    (b₁ : OrthonormalBasis (Fin n) 𝕜 (LinearMap.range P.toLinearMap))
    (b₂ : OrthonormalBasis (Fin (d - n)) 𝕜 (LinearMap.ker P.toLinearMap)) :
    LinearIndependent 𝕜 (frameVec b₁ b₂) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  let s₁ : EuclideanSpace 𝕜 (Fin d) :=
    ∑ j : Fin d with j.val < n, c j • frameVec b₁ b₂ j
  let s₂ : EuclideanSpace 𝕜 (Fin d) :=
    ∑ j : Fin d with ¬ j.val < n, c j • frameVec b₁ b₂ j
  have hsum : s₁ + s₂ = 0 := by
    dsimp only [s₁, s₂]; rw [Finset.sum_filter_add_sum_filter_not]; exact hc
  have hs₁_mem : s₁ ∈ LinearMap.range P.toLinearMap :=
    Submodule.sum_mem _ fun j hj ↦ by
      have hj' : j.val < n := (Finset.mem_filter.mp hj).2
      simp only [frameVec, hj', ↓reduceDIte]
      exact Submodule.smul_mem _ (c j) (b₁ ⟨j.val, hj'⟩).2
  have hs₂_mem : s₂ ∈ LinearMap.ker P.toLinearMap :=
    Submodule.sum_mem _ fun j hj ↦ by
      have hj' : ¬ j.val < n := (Finset.mem_filter.mp hj).2
      simp only [frameVec, hj', ↓reduceDIte]
      exact Submodule.smul_mem _ (c j) (b₂ ⟨j.val - n, by omega⟩).2
  have hdisj : Disjoint (LinearMap.range P.toLinearMap) (LinearMap.ker P.toLinearMap) :=
    (isCompl_range_ker_of_idempotent hP).disjoint
  have hs₁_zero : s₁ = 0 := by
    have hmem : s₁ ∈ LinearMap.range P.toLinearMap ⊓ LinearMap.ker P.toLinearMap :=
      ⟨hs₁_mem, by have hneg : s₁ = -s₂ := eq_neg_of_add_eq_zero_left hsum
                   rw [hneg]; exact Submodule.neg_mem _ hs₂_mem⟩
    rw [hdisj.eq_bot, Submodule.mem_bot] at hmem; exact hmem
  have hs₂_zero : s₂ = 0 := by
    have hneg : s₂ = -s₁ := eq_neg_of_add_eq_zero_right hsum
    rw [hneg, hs₁_zero, neg_zero]
  by_cases hi : i.val < n
  · have hbij : s₁ = ∑ k : Fin n,
        c ⟨k.val, lt_of_lt_of_le k.isLt hn⟩ • (b₁ k : EuclideanSpace 𝕜 (Fin d)) := by
      refine Finset.sum_bij (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin n))
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro j₁ hj₁ j₂ hj₂ heq
        exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq)
      · intro k _; refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hn⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩
      · intro j hj; have hj' : j.val < n := (Finset.mem_filter.mp hj).2
        simp only [frameVec, hj', ↓reduceDIte]
    have hsub : (∑ k : Fin n, c ⟨k.val, lt_of_lt_of_le k.isLt hn⟩ • b₁ k) = 0 := by
      apply Subtype.ext; rw [Submodule.coe_sum]; simpa [hbij] using hs₁_zero
    have hk0 := Fintype.linearIndependent_iff.mp b₁.toBasis.linearIndependent
      (fun k : Fin n ↦ c ⟨k.val, lt_of_lt_of_le k.isLt hn⟩) hsub ⟨i.val, hi⟩
    simpa using hk0
  · have hbij : s₂ = ∑ k : Fin (d - n),
        c ⟨n + k.val, by omega⟩ • (b₂ k : EuclideanSpace 𝕜 (Fin d)) := by
      refine Finset.sum_bij
        (fun j hj ↦ (⟨j.val - n, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (d - n)))
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro j₁ hj₁ j₂ hj₂ heq
        have hj₁' := (Finset.mem_filter.mp hj₁).2
        have hj₂' := (Finset.mem_filter.mp hj₂).2
        have hval := congrArg Fin.val heq; dsimp only at hval
        exact Fin.ext (by omega)
      · intro k _
        have hklt : ¬ (n + k.val) < n := by omega
        refine ⟨⟨n + k.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hklt⟩,
          Fin.ext (by dsimp only; omega)⟩
      · intro j hj; have hj' : ¬ j.val < n := (Finset.mem_filter.mp hj).2
        simp only [frameVec, hj', ↓reduceDIte]
        have heq : (⟨n + (j.val - n), by omega⟩ : Fin d) = j := Fin.ext (by dsimp only; omega)
        rw [heq]
    have hsub : (∑ k : Fin (d - n), c ⟨n + k.val, by omega⟩ • b₂ k) = 0 := by
      apply Subtype.ext; rw [Submodule.coe_sum]; simpa [hbij] using hs₂_zero
    have hk0 := Fintype.linearIndependent_iff.mp b₂.toBasis.linearIndependent
      (fun k : Fin (d - n) ↦ c ⟨n + k.val, by omega⟩) hsub ⟨i.val - n, by omega⟩
    have heq : (⟨n + (i.val - n), by omega⟩ : Fin d) = i := Fin.ext (by dsimp only; omega)
    simpa [heq] using hk0

private noncomputable def frameEquiv {d n : ℕ} (hn : n ≤ d)
    {P : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)}
    (hP : IsIdempotentElem P)
    (b₁ : OrthonormalBasis (Fin n) 𝕜 (LinearMap.range P.toLinearMap))
    (b₂ : OrthonormalBasis (Fin (d - n)) 𝕜 (LinearMap.ker P.toLinearMap)) :
    (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ :=
  let bη : Module.Basis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d)) :=
    basisOfLinearIndependentOfCardEqFinrank' (frameVec b₁ b₂)
      (linearIndependent_frameVec hn hP b₁ b₂)
      (by simp)
  let e : EuclideanSpace 𝕜 (Fin d) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin d) :=
    (EuclideanSpace.basisFun (Fin d) 𝕜).toBasis.equiv bη (Equiv.refl (Fin d))
  e.toContinuousLinearEquiv.toUnit

private lemma frameEquiv_apply_single {d n : ℕ} (hn : n ≤ d)
    {P : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)}
    (hP : IsIdempotentElem P)
    (b₁ : OrthonormalBasis (Fin n) 𝕜 (LinearMap.range P.toLinearMap))
    (b₂ : OrthonormalBasis (Fin (d - n)) 𝕜 (LinearMap.ker P.toLinearMap))
    (i : Fin d) :
    (frameEquiv hn hP b₁ b₂ : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
      (EuclideanSpace.single i (1 : 𝕜)) = frameVec b₁ b₂ i := by
  change ((EuclideanSpace.basisFun (Fin d) 𝕜).toBasis.equiv
    (basisOfLinearIndependentOfCardEqFinrank' (frameVec b₁ b₂)
      (linearIndependent_frameVec hn hP b₁ b₂) (by simp))
    (Equiv.refl (Fin d))) (EuclideanSpace.single i (1 : 𝕜)) = frameVec b₁ b₂ i
  have h0 : (EuclideanSpace.single i (1 : 𝕜) : EuclideanSpace 𝕜 (Fin d)) =
      (EuclideanSpace.basisFun (Fin d) 𝕜).toBasis i := by
    simp [EuclideanSpace.basisFun_apply]
  rw [h0, Module.Basis.equiv_apply, Equiv.refl_apply,
    coe_basisOfLinearIndependentOfCardEqFinrank']

private lemma frameEquiv_symm_apply_frameVec {d n : ℕ} (hn : n ≤ d)
    {P : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)}
    (hP : IsIdempotentElem P)
    (b₁ : OrthonormalBasis (Fin n) 𝕜 (LinearMap.range P.toLinearMap))
    (b₂ : OrthonormalBasis (Fin (d - n)) 𝕜 (LinearMap.ker P.toLinearMap))
    (i : Fin d) :
    (((frameEquiv hn hP b₁ b₂)⁻¹ :
        (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ) :
      EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) (frameVec b₁ b₂ i) =
      EuclideanSpace.single i (1 : 𝕜) := by
  have h := congrArg
    (fun L : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d) ↦
      L (EuclideanSpace.single i (1 : 𝕜)))
    (frameEquiv hn hP b₁ b₂).inv_val
  change (((frameEquiv hn hP b₁ b₂)⁻¹ :
      (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ) :
    EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
    ((frameEquiv hn hP b₁ b₂ :
      EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
      (EuclideanSpace.single i (1 : 𝕜))) =
    (1 : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
      (EuclideanSpace.single i (1 : 𝕜)) at h
  rw [frameEquiv_apply_single, one_apply_eq_self] at h
  exact h

private lemma frameEquiv_conj_eq_stdBlockProj {d n : ℕ} (hn : n ≤ d)
    {P : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)}
    (hP : IsIdempotentElem P)
    (b₁ : OrthonormalBasis (Fin n) 𝕜 (LinearMap.range P.toLinearMap))
    (b₂ : OrthonormalBasis (Fin (d - n)) 𝕜 (LinearMap.ker P.toLinearMap)) :
    (((frameEquiv hn hP b₁ b₂)⁻¹ :
        (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ) :
      EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) *
      P * (frameEquiv hn hP b₁ b₂ :
        EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) =
      stdBlockProj d n := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin d) 𝕜).toBasis.ext; intro i
  simp only [ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, mul_apply_eq_comp,
    frameEquiv_apply_single, stdBlockProj_single]
  by_cases hi : i.val < n
  · simp only [hi, ↓reduceIte]
    have hmem : frameVec b₁ b₂ i ∈ LinearMap.range P.toLinearMap := by
      simp only [frameVec, hi, ↓reduceDIte]; exact (b₁ ⟨i.val, hi⟩).2
    rcases hmem with ⟨v, hv⟩
    have hfix : P (frameVec b₁ b₂ i) = frameVec b₁ b₂ i := by
      rw [← hv]; exact DFunLike.congr_fun hP.eq v
    rw [hfix, frameEquiv_symm_apply_frameVec]
  · simp only [hi, ↓reduceIte]
    have hker : frameVec b₁ b₂ i ∈ LinearMap.ker P.toLinearMap := by
      simp only [frameVec, hi, ↓reduceDIte]; exact (b₂ ⟨i.val - n, by omega⟩).2
    have hzero : P (frameVec b₁ b₂ i) = 0 := LinearMap.mem_ker.mp hker
    rw [hzero, map_zero]

private lemma norm_frameVec_eq_one {d n : ℕ}
    {P : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)}
    (b₁ : OrthonormalBasis (Fin n) 𝕜 (LinearMap.range P.toLinearMap))
    (b₂ : OrthonormalBasis (Fin (d - n)) 𝕜 (LinearMap.ker P.toLinearMap))
    (i : Fin d) : ‖frameVec b₁ b₂ i‖ = 1 := by
  by_cases hi : i.val < n
  · simp only [frameVec, hi, ↓reduceDIte]; exact b₁.orthonormal.1 _
  · simp only [frameVec, hi, ↓reduceDIte]; exact b₂.orthonormal.1 _

private lemma norm_frameEquiv_le {d n : ℕ} (hn : n ≤ d)
    {P : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)}
    (hP : IsIdempotentElem P)
    (b₁ : OrthonormalBasis (Fin n) 𝕜 (LinearMap.range P.toLinearMap))
    (b₂ : OrthonormalBasis (Fin (d - n)) 𝕜 (LinearMap.ker P.toLinearMap)) :
    ‖(frameEquiv hn hP b₁ b₂ :
      EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))‖ ≤ (d : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg d) fun ζ ↦ ?_
  have hexp : ζ = ∑ i : Fin d, ζ i • EuclideanSpace.single i (1 : 𝕜) := by
    ext j; simp [Pi.single_apply]
  calc ‖(frameEquiv hn hP b₁ b₂ :
          EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) ζ‖
      = ‖∑ i : Fin d, ζ i • frameVec b₁ b₂ i‖ := by
        conv_lhs => rw [hexp]
        simp [map_sum, map_smul, frameEquiv_apply_single]
    _ ≤ ∑ i : Fin d, ‖ζ i • frameVec b₁ b₂ i‖ := norm_sum_le _ _
    _ = ∑ i : Fin d, ‖ζ i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, norm_frameVec_eq_one b₁ b₂ i, mul_one]
    _ ≤ ∑ _ : Fin d, ‖ζ‖ :=
        Finset.sum_le_sum fun i _ ↦ PiLp.norm_apply_le ζ i
    _ = (d : ℝ) * ‖ζ‖ := by simp

private lemma norm_frameEquiv_inv_le {d n : ℕ} (hn : n ≤ d)
    {P : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)}
    (hP : IsIdempotentElem P)
    (b₁ : OrthonormalBasis (Fin n) 𝕜 (LinearMap.range P.toLinearMap))
    (b₂ : OrthonormalBasis (Fin (d - n)) 𝕜 (LinearMap.ker P.toLinearMap))
    {M : ℝ} (hM : 0 ≤ M) (hPM : ‖P‖ ≤ M) (hQM : ‖1 - P‖ ≤ M) :
    ‖(((frameEquiv hn hP b₁ b₂)⁻¹ :
        (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ) :
      EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))‖ ≤ (d : ℝ) * M := by
  let bη : Module.Basis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d)) :=
    basisOfLinearIndependentOfCardEqFinrank' (frameVec b₁ b₂)
      (linearIndependent_frameVec hn hP b₁ b₂)
      (by simp)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg d) hM) fun ζ ↦ ?_
  let β : Fin d → 𝕜 := fun i ↦ bη.repr ζ i
  have hζ : ζ = ∑ i : Fin d, β i • frameVec b₁ b₂ i := by
    have hsum := bη.sum_repr ζ
    simpa [bη, β, coe_basisOfLinearIndependentOfCardEqFinrank'] using hsum.symm
  have hPζ : P ζ = ∑ i : Fin d with i.val < n, β i • frameVec b₁ b₂ i := by
    conv_lhs => rw [hζ]
    rw [map_sum,
      ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin d ↦ i.val < n)]
    have h1 : (∑ i : Fin d with i.val < n, P (β i • frameVec b₁ b₂ i)) =
        ∑ i : Fin d with i.val < n, β i • frameVec b₁ b₂ i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i.val < n := (Finset.mem_filter.mp hi).2
      have hmem : frameVec b₁ b₂ i ∈ LinearMap.range P.toLinearMap := by
        simp only [frameVec, hi', ↓reduceDIte]; exact (b₁ ⟨i.val, hi'⟩).2
      rcases hmem with ⟨v, hv⟩
      rw [map_smul, ← hv]
      change β i • (P * P) v = β i • P v
      rw [hP.eq]
    have h2 : (∑ i : Fin d with ¬ i.val < n, P (β i • frameVec b₁ b₂ i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' : ¬ i.val < n := (Finset.mem_filter.mp hi).2
      have hker : frameVec b₁ b₂ i ∈ LinearMap.ker P.toLinearMap := by
        simp only [frameVec, hi', ↓reduceDIte]; exact (b₂ ⟨i.val - n, by omega⟩).2
      rw [map_smul]
      change β i • P.toLinearMap (frameVec b₁ b₂ i) = 0
      rw [LinearMap.mem_ker.mp hker, smul_zero]
    rw [h1, h2, add_zero]
  have hQζ : (1 - P) ζ = ∑ i : Fin d with ¬ i.val < n, β i • frameVec b₁ b₂ i := by
    rw [sub_apply, one_apply_eq_self, hPζ]
    conv_lhs => rw [hζ]
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin d ↦ i.val < n)]
    abel
  have hβ_le : ∀ i : Fin d, ‖β i‖ ≤ M * ‖ζ‖ := fun i ↦ by
    by_cases hi : i.val < n
    · have hinner : inner 𝕜 (frameVec b₁ b₂ i) (P ζ) = β i := by
        rw [hPζ, inner_sum, Finset.sum_eq_single i]
        · rw [inner_smul_right]
          have horth : inner 𝕜 (frameVec b₁ b₂ i) (frameVec b₁ b₂ i) = (1 : 𝕜) := by
            rw [inner_self_eq_norm_sq_to_K, norm_frameVec_eq_one b₁ b₂ i]; norm_num
          rw [horth, mul_one]
        · intro j hj hne
          have hj' : j.val < n := (Finset.mem_filter.mp hj).2
          have hne' : (⟨i.val, hi⟩ : Fin n) ≠ ⟨j.val, hj'⟩ := fun h ↦
            hne (Fin.ext (congrArg Fin.val h).symm)
          rw [inner_smul_right]
          have horth : inner 𝕜 (frameVec b₁ b₂ i) (frameVec b₁ b₂ j) = 0 := by
            simpa [frameVec, hi, hj'] using b₁.orthonormal.2 hne'
          rw [horth, mul_zero]
        · intro hmem; exact False.elim (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
      calc ‖β i‖ = ‖inner 𝕜 (frameVec b₁ b₂ i) (P ζ)‖ := by rw [hinner]
        _ ≤ ‖frameVec b₁ b₂ i‖ * ‖P ζ‖ := norm_inner_le_norm _ _
        _ = ‖P ζ‖ := by rw [norm_frameVec_eq_one b₁ b₂ i, one_mul]
        _ ≤ ‖P‖ * ‖ζ‖ := P.le_opNorm ζ
        _ ≤ M * ‖ζ‖ := mul_le_mul_of_nonneg_right hPM (norm_nonneg ζ)
    · have hinner : inner 𝕜 (frameVec b₁ b₂ i) ((1 - P) ζ) = β i := by
        rw [hQζ, inner_sum, Finset.sum_eq_single i]
        · rw [inner_smul_right]
          have horth : inner 𝕜 (frameVec b₁ b₂ i) (frameVec b₁ b₂ i) = (1 : 𝕜) := by
            rw [inner_self_eq_norm_sq_to_K, norm_frameVec_eq_one b₁ b₂ i]; norm_num
          rw [horth, mul_one]
        · intro j hj hne
          have hj' : ¬ j.val < n := (Finset.mem_filter.mp hj).2
          have hne' : (⟨i.val - n, by omega⟩ : Fin (d - n)) ≠ ⟨j.val - n, by omega⟩ := fun h ↦
            hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
          rw [inner_smul_right]
          have horth : inner 𝕜 (frameVec b₁ b₂ i) (frameVec b₁ b₂ j) = 0 := by
            simpa [frameVec, hi, hj'] using b₂.orthonormal.2 hne'
          rw [horth, mul_zero]
        · intro hmem; exact False.elim (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
      calc ‖β i‖ = ‖inner 𝕜 (frameVec b₁ b₂ i) ((1 - P) ζ)‖ := by rw [hinner]
        _ ≤ ‖frameVec b₁ b₂ i‖ * ‖(1 - P) ζ‖ := norm_inner_le_norm _ _
        _ = ‖(1 - P) ζ‖ := by rw [norm_frameVec_eq_one b₁ b₂ i, one_mul]
        _ ≤ ‖1 - P‖ * ‖ζ‖ := (1 - P).le_opNorm ζ
        _ ≤ M * ‖ζ‖ := mul_le_mul_of_nonneg_right hQM (norm_nonneg ζ)
  calc ‖(((frameEquiv hn hP b₁ b₂)⁻¹ :
          (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ) :
        EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) ζ‖
      = ‖∑ i : Fin d, β i • EuclideanSpace.single i (1 : 𝕜)‖ := by
        conv_lhs => rw [hζ]
        simp [map_sum, map_smul, frameEquiv_symm_apply_frameVec]
    _ ≤ ∑ i : Fin d, ‖β i • EuclideanSpace.single i (1 : 𝕜)‖ := norm_sum_le _ _
    _ = ∑ i : Fin d, ‖β i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hs1 : ‖(EuclideanSpace.single i (1 : 𝕜) : EuclideanSpace 𝕜 (Fin d))‖ = 1 := by simp
        rw [norm_smul, hs1, mul_one]
    _ ≤ ∑ _ : Fin d, M * ‖ζ‖ := Finset.sum_le_sum fun i _ ↦ hβ_le i
    _ = (d : ℝ) * M * ‖ζ‖ := by simp [mul_assoc]

private noncomputable def rangeOrthonormalBasis {d n : ℕ}
    {P : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)}
    (hrk : Module.finrank 𝕜 (LinearMap.range P.toLinearMap) = n) :
    OrthonormalBasis (Fin n) 𝕜 (LinearMap.range P.toLinearMap) :=
  (stdOrthonormalBasis 𝕜 (LinearMap.range P.toLinearMap)).reindex (finCongr hrk)

private noncomputable def kerOrthonormalBasis {d n : ℕ}
    {P : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)}
    (hrk : Module.finrank 𝕜 (LinearMap.range P.toLinearMap) = n) :
    OrthonormalBasis (Fin (d - n)) 𝕜 (LinearMap.ker P.toLinearMap) :=
  (stdOrthonormalBasis 𝕜 (LinearMap.ker P.toLinearMap)).reindex
    (finCongr (finrank_ker_eq_sub_of_finrank_range hrk).2)

/-- Proposition 5.18: if `P : G → End(𝕜^d)` is a projector family
of constant rank `n` with `‖P(g)‖ ≤ M` and `‖Id - P(g)‖ ≤ M` (`M ≥ 1`), then there exists a
bounded invertible frame `T : G → GL_d(𝕜)` with `‖T(g)‖ ≤ d` and `‖T(g)⁻¹‖ ≤ d M` such that
`T(g)⁻¹ P(g) T(g) = diag(Id_n, 0)` for all `g : G`. -/
theorem exists_bounded_conj_stdBlockProj {G : Type*} {d n : ℕ}
    {P : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hP : IsProjectorFamily P)
    (hrk : ∀ g : G, Module.finrank 𝕜 (LinearMap.range (P g).toLinearMap) = n)
    {M : ℝ} (hM : 1 ≤ M) (hbdd : ∀ g : G, ‖P g‖ ≤ M ∧ ‖1 - P g‖ ≤ M) :
    ∃ T : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ,
      (∀ g : G,
        (((T g)⁻¹ :
          (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ) :
        EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) *
        P g * (T g : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) =
        stdBlockProj d n) ∧
      (∀ g : G,
        ‖(T g : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))‖ ≤ (d : ℝ) ∧
        ‖(((T g)⁻¹ :
            (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ) :
          EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))‖ ≤ (d : ℝ) * M) ∧
      IsBoundedConjugation T := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  refine ⟨fun g ↦
      frameEquiv (finrank_ker_eq_sub_of_finrank_range (hrk g)).1 (hP g)
        (rangeOrthonormalBasis (hrk g)) (kerOrthonormalBasis (hrk g)),
    fun g ↦ frameEquiv_conj_eq_stdBlockProj
      (finrank_ker_eq_sub_of_finrank_range (hrk g)).1 (hP g)
      (rangeOrthonormalBasis (hrk g)) (kerOrthonormalBasis (hrk g)),
    fun g ↦ ⟨norm_frameEquiv_le
      (finrank_ker_eq_sub_of_finrank_range (hrk g)).1 (hP g)
      (rangeOrthonormalBasis (hrk g)) (kerOrthonormalBasis (hrk g)),
      norm_frameEquiv_inv_le
        (finrank_ker_eq_sub_of_finrank_range (hrk g)).1 (hP g)
        (rangeOrthonormalBasis (hrk g)) (kerOrthonormalBasis (hrk g))
        hM0 (hbdd g).1 (hbdd g).2⟩,
    ⟨max (d : ℝ) ((d : ℝ) * M), fun g ↦ ⟨
      (norm_frameEquiv_le
        (finrank_ker_eq_sub_of_finrank_range (hrk g)).1 (hP g)
        (rangeOrthonormalBasis (hrk g)) (kerOrthonormalBasis (hrk g))).trans
        (le_max_left _ _),
      (norm_frameEquiv_inv_le
        (finrank_ker_eq_sub_of_finrank_range (hrk g)).1 (hP g)
        (rangeOrthonormalBasis (hrk g)) (kerOrthonormalBasis (hrk g))
        hM0 (hbdd g).1 (hbdd g).2).trans (le_max_right _ _)⟩⟩⟩

/-- Pointwise existence of a diagonalizing frame `T : G → GL_d(𝕜)` for any constant-rank
projector family `P` (without requiring uniform norm bounds). -/
theorem exists_conj_stdBlockProj_of_const_rank {G : Type*} {d n : ℕ}
    {P : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hP : IsProjectorFamily P)
    (hrk : ∀ g : G, Module.finrank 𝕜 (LinearMap.range (P g).toLinearMap) = n) :
    ∃ T : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ,
      ∀ g : G, (((T g)⁻¹ :
          (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ) :
        EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) *
        P g * (T g : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) =
        stdBlockProj d n :=
  ⟨fun g ↦
      frameEquiv (finrank_ker_eq_sub_of_finrank_range (hrk g)).1 (hP g)
        (rangeOrthonormalBasis (hrk g)) (kerOrthonormalBasis (hrk g)),
    fun g ↦ frameEquiv_conj_eq_stdBlockProj
      (finrank_ker_eq_sub_of_finrank_range (hrk g)).1 (hP g)
      (rangeOrthonormalBasis (hrk g)) (kerOrthonormalBasis (hrk g))⟩

/-- Proposition 5.17: every partial cotranslation `W` on `EuclideanSpace 𝕜 (Fin d)`
is conjugated to a partial cotranslation `W_hat` whose unit-space projector is `stdBlockProj d r`
with `r = partialCotranslationRank W`. -/
theorem exists_conj_stdBlockProj_unitProjector {G : Type*} [Group G] {d : ℕ}
    {W : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hW : IsPartialCotranslation W) :
    ∃ W_hat : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
      AreConjugatedPartialCotranslations W W_hat ∧
        IsPartialCotranslation W_hat ∧
        unitProjector W_hat = fun _ ↦ stdBlockProj d (partialCotranslationRank W) := by
  obtain ⟨T, hT⟩ := exists_conj_stdBlockProj_of_const_rank
    hW.isInvariantProjector_unitProjector.1 hW.finrank_range_unitProjector_eq
  refine ⟨conjPartialCotranslation W T,
    areConjugatedPartialCotranslations_conjPartialCotranslation W T,
    hW.conjPartialCotranslation T, funext fun g ↦ ?_⟩
  rw [unitProjector_conjPartialCotranslation]; exact hT g

/-- Corollary 5.19: if `W` is a partial cotranslation on
`EuclideanSpace 𝕜 (Fin d)` whose unit-space projector and its complement are uniformly bounded,
then `W` is boundedly conjugated to a partial cotranslation `W_hat` whose unit-space projector is
`stdBlockProj d (partialCotranslationRank W)`. -/
theorem exists_bounded_conj_stdBlockProj_unitProjector {G : Type*} [Group G] {d : ℕ}
    {W : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hW : IsPartialCotranslation W)
    (hbdd : ∃ M : ℝ, 1 ≤ M ∧ ∀ g : G,
      ‖unitProjector W g‖ ≤ M ∧ ‖1 - unitProjector W g‖ ≤ M) :
    ∃ W_hat : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
      AreBoundedlyConjugated W W_hat ∧
        IsPartialCotranslation W_hat ∧
        unitProjector W_hat = fun _ ↦ stdBlockProj d (partialCotranslationRank W) := by
  obtain ⟨M, hM, hMbdd⟩ := hbdd
  obtain ⟨T, hTconj, _, hTbdd⟩ := exists_bounded_conj_stdBlockProj
    hW.isInvariantProjector_unitProjector.1 hW.finrank_range_unitProjector_eq hM hMbdd
  refine ⟨conjPartialCotranslation W T,
    ⟨T, hTbdd, isConjugatedPartialCotranslation_conjPartialCotranslation W T⟩,
    hW.conjPartialCotranslation T, funext fun g ↦ ?_⟩
  rw [unitProjector_conjPartialCotranslation]; exact hTconj g

end OrthogonalDiagonalization

/-! ### 3. Continuous Orthonormal Frame Conjecture, Discrete Case,
and Counterexamples -/

section ContinuousFrameConjecture

/-- Predicate formalizing the conclusion of Conjecture 5.20 for a projector
family `P : G → End(𝕜^d)` of rank `n`: there exists a continuous invertible frame `T : G → GL_d(𝕜)`
whose first `n` columns form an orthonormal basis of `range (P g)` and whose remaining `d - n`
columns form an orthonormal basis of `ker (P g)` for every `g : G`. -/
def HasContinuousOrthogonalFrame {G 𝕜 : Type*} [TopologicalSpace G] [RCLike 𝕜] {d : ℕ}
    (P : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))) (n : ℕ) : Prop :=
  ∃ (hn : n ≤ d) (T : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ),
    Continuous (fun g ↦
      (T g : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))) ∧
    (∀ g : G, (((T g)⁻¹ :
        (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ) :
      EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) *
      P g * (T g : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) =
      stdBlockProj d n) ∧
    (∀ g : G, Orthonormal 𝕜 (fun k : Fin n ↦
      (T g : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
        (EuclideanSpace.single ⟨k.val, lt_of_lt_of_le k.isLt hn⟩ (1 : 𝕜)))) ∧
    (∀ g : G, Orthonormal 𝕜 (fun k : Fin (d - n) ↦
      (T g : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
        (EuclideanSpace.single ⟨n + k.val, by omega⟩ (1 : 𝕜))))

lemma hasContinuousOrthogonalFrame_def {G 𝕜 : Type*} [TopologicalSpace G] [RCLike 𝕜] {d : ℕ}
    (P : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))) (n : ℕ) :
    HasContinuousOrthogonalFrame P n =
      (∃ (hn : n ≤ d) (T : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ),
        Continuous (fun g ↦
          (T g : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))) ∧
        (∀ g : G, (((T g)⁻¹ :
            (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ) :
          EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) *
          P g * (T g : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) =
          stdBlockProj d n) ∧
        (∀ g : G, Orthonormal 𝕜 (fun k : Fin n ↦
          (T g : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
            (EuclideanSpace.single ⟨k.val, lt_of_lt_of_le k.isLt hn⟩ (1 : 𝕜)))) ∧
        (∀ g : G, Orthonormal 𝕜 (fun k : Fin (d - n) ↦
          (T g : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
            (EuclideanSpace.single ⟨n + k.val, by omega⟩ (1 : 𝕜))))) := rfl

/-- Constant-rank formulation of Conjecture 5.20: every continuous projector
family `P` of constant rank `n` on a topological group `G` admits a continuous orthogonal
diagonalizing frame. -/
def ContinuousOrthogonalFrameConjecture : Prop :=
  ∀ (G 𝕜 : Type) [Group G] [TopologicalSpace G] [RCLike 𝕜] (d n : ℕ)
    (P : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))),
    IsProjectorFamily P → Continuous P →
      (∀ g : G, Module.finrank 𝕜 (LinearMap.range (P g).toLinearMap) = n) →
      HasContinuousOrthogonalFrame P n

/-- Literal formulation of Conjecture 5.20 omitting the constant-rank hypothesis
on `P`. -/
def UnrankedContinuousOrthogonalFrameConjecture : Prop :=
  ∀ (G 𝕜 : Type) [Group G] [TopologicalSpace G] [RCLike 𝕜] (d : ℕ)
    (P : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))),
    IsProjectorFamily P → Continuous P →
      ∃ n : ℕ, HasContinuousOrthogonalFrame P n

/-- Remark 5.22 (`line 1149`): on any nonempty discrete topological space `G`, every projector
family `P` of constant rank `n` unconditionally admits a continuous orthogonal diagonalizing
frame. -/
theorem hasContinuousOrthogonalFrame_of_discreteTopology {G 𝕜 : Type*} [Nonempty G]
    [TopologicalSpace G] [DiscreteTopology G] [RCLike 𝕜] {d n : ℕ}
    {P : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hP : IsProjectorFamily P)
    (hrk : ∀ g : G, Module.finrank 𝕜 (LinearMap.range (P g).toLinearMap) = n) :
    HasContinuousOrthogonalFrame P n := by
  have hn : n ≤ d := (finrank_ker_eq_sub_of_finrank_range (hrk (Classical.arbitrary G))).1
  refine ⟨hn, fun g ↦
      frameEquiv hn (hP g) (rangeOrthonormalBasis (hrk g)) (kerOrthonormalBasis (hrk g)),
    continuous_of_discreteTopology,
    fun g ↦ frameEquiv_conj_eq_stdBlockProj hn (hP g)
      (rangeOrthonormalBasis (hrk g)) (kerOrthonormalBasis (hrk g)), ?_, ?_⟩
  · intro g; rw [orthonormal_iff_ite]; intro i j
    simp only [frameEquiv_apply_single, frameVec, i.isLt, j.isLt, ↓reduceDIte]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, inner_self_eq_norm_sq_to_K]
      have hn1 : ‖((rangeOrthonormalBasis (hrk g) i :
          LinearMap.range (P g).toLinearMap) : EuclideanSpace 𝕜 (Fin d))‖ = 1 :=
        (rangeOrthonormalBasis (hrk g)).orthonormal.1 i
      rw [hn1]; norm_num
    · have hne : (⟨i.val, i.isLt⟩ : Fin n) ≠ ⟨j.val, j.isLt⟩ := fun h ↦
        hij (Fin.ext (congrArg Fin.val h))
      simp only [hij, ↓reduceIte]
      exact (rangeOrthonormalBasis (hrk g)).orthonormal.2 hne
  · intro g; rw [orthonormal_iff_ite]; intro i j
    have hi' : ¬ n + i.val < n := by omega
    have hj' : ¬ n + j.val < n := by omega
    simp only [frameEquiv_apply_single, frameVec, hi', hj', ↓reduceDIte, Nat.add_sub_cancel_left]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, inner_self_eq_norm_sq_to_K]
      have hn1 : ‖((kerOrthonormalBasis (hrk g) i :
          LinearMap.ker (P g).toLinearMap) : EuclideanSpace 𝕜 (Fin d))‖ = 1 :=
        (kerOrthonormalBasis (hrk g)).orthonormal.1 i
      rw [hn1]; norm_num
    · have hne : (⟨i.val, by omega⟩ : Fin (d - n)) ≠ ⟨j.val, by omega⟩ := fun h ↦
        hij (Fin.ext (congrArg Fin.val h))
      simp only [hij, ↓reduceIte]
      exact (kerOrthonormalBasis (hrk g)).orthonormal.2 hne

section RankJumpZMod2Counterexample

/-- Discontinuous-rank projector family on the discrete group `Multiplicative (ZMod 2)`:
`P(0) = 0` (rank `0`) and `P(1) = coord0Proj` (rank `1`). -/
noncomputable def rankJumpModTwoProjector (g : Multiplicative (ZMod 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  if g.toAdd = 0 then 0 else coord0Proj

lemma rankJumpModTwoProjector_def (g : Multiplicative (ZMod 2)) :
    rankJumpModTwoProjector g = if g.toAdd = 0 then 0 else coord0Proj := rfl

/-- `rankJumpModTwoProjector` is a projector family on `Multiplicative (ZMod 2)`. -/
theorem isProjectorFamily_rankJumpModTwoProjector :
    IsProjectorFamily rankJumpModTwoProjector := by
  intro g
  change rankJumpModTwoProjector g * rankJumpModTwoProjector g = rankJumpModTwoProjector g
  rw [rankJumpModTwoProjector_def]; split_ifs
  · simp
  · ext x i; fin_cases i <;> simp [ContinuousLinearMap.mul_def]

/-- Counterexample showing `UnrankedContinuousOrthogonalFrameConjecture` is false: without a
constant-rank hypothesis, a continuous projector on `Multiplicative (ZMod 2)` can jump between
rank `0` and rank `1`. -/
theorem not_unrankedContinuousOrthogonalFrameConjecture :
    ¬ UnrankedContinuousOrthogonalFrameConjecture := by
  intro hconj
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  obtain ⟨n, hn, T, _, hTconj, _, _⟩ := hconj (Multiplicative (ZMod 2)) ℝ 2
    rankJumpModTwoProjector isProjectorFamily_rankJumpModTwoProjector
    continuous_of_discreteTopology
  have h0 : stdBlockProj (𝕜 := ℝ) 2 n = 0 := by
    have h := hTconj 1
    have hp0 : rankJumpModTwoProjector 1 = 0 := by simp [rankJumpModTwoProjector_def]
    rw [hp0, mul_zero, zero_mul] at h; exact h.symm
  have h1 : (((T (.ofAdd 1))⁻¹ :
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) *
      coord0Proj * (T (.ofAdd 1) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) = 0 := by
    have h := hTconj (.ofAdd 1)
    have hp1 : rankJumpModTwoProjector (.ofAdd 1) = coord0Proj := by
      simp [rankJumpModTwoProjector_def]
    rw [hp1, h0] at h; exact h
  have hcoord : coord0Proj = 0 := by
    have hmul := congrArg
      (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
        (T (.ofAdd 1) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) * L *
          (((T (.ofAdd 1))⁻¹ :
            (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) h1
    simpa [mul_assoc, Units.val_inv] using hmul
  have heval := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
    L (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) hcoord
  simp [EuclideanSpace.single] at heval

end RankJumpZMod2Counterexample

section MobiusCircleCounterexample

/-- Möbius rank-`1` orthogonal projector over the circle `G = Circle`:
`P(z) = (1 / 2) * [[1 + Re(z), Im(z)], [Im(z), 1 - Re(z)]]`, projecting onto the half-angle
line `ℝ · (cos(θ/2), sin(θ/2))` for `z = exp(iθ)`. -/
noncomputable def mobiusProjector (z : Circle) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let row0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    ((1 + z.1.re) / 2) • EuclideanSpace.proj (0 : Fin 2) +
      (z.1.im / 2) • EuclideanSpace.proj (1 : Fin 2)
  let row1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (z.1.im / 2) • EuclideanSpace.proj (0 : Fin 2) +
      ((1 - z.1.re) / 2) • EuclideanSpace.proj (1 : Fin 2)
  row0.smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    row1.smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

lemma mobiusProjector_def (z : Circle) :
    mobiusProjector z =
      let row0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
        ((1 + z.1.re) / 2) • EuclideanSpace.proj (0 : Fin 2) +
          (z.1.im / 2) • EuclideanSpace.proj (1 : Fin 2)
      let row1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
        (z.1.im / 2) • EuclideanSpace.proj (0 : Fin 2) +
          ((1 - z.1.re) / 2) • EuclideanSpace.proj (1 : Fin 2)
      row0.smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        row1.smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := rfl

@[simp, grind =] lemma mobiusProjector_apply_zero (z : Circle) (x : EuclideanSpace ℝ (Fin 2)) :
    mobiusProjector z x 0 = (1 + z.1.re) / 2 * x 0 + z.1.im / 2 * x 1 := by
  simp [mobiusProjector_def]

@[simp, grind =] lemma mobiusProjector_apply_one (z : Circle) (x : EuclideanSpace ℝ (Fin 2)) :
    mobiusProjector z x 1 = z.1.im / 2 * x 0 + (1 - z.1.re) / 2 * x 1 := by
  simp [mobiusProjector_def]

private lemma circle_re_sq_add_im_sq (z : Circle) :
    z.1.re ^ 2 + z.1.im ^ 2 = 1 := by
  have h := Complex.normSq_eq_norm_sq z.1
  rw [Circle.norm_coe, Complex.normSq_apply] at h
  linarith

/-- `mobiusProjector` is a projector family on `Circle`. -/
theorem isProjectorFamily_mobiusProjector : IsProjectorFamily mobiusProjector := by
  intro z
  change mobiusProjector z * mobiusProjector z = mobiusProjector z
  have hunit := circle_re_sq_add_im_sq z
  ext x i
  have h00 := mobiusProjector_apply_zero z (mobiusProjector z x)
  have h01 := mobiusProjector_apply_one z (mobiusProjector z x)
  have hx0 := mobiusProjector_apply_zero z x
  have hx1 := mobiusProjector_apply_one z x
  fin_cases i
  · change (mobiusProjector z (mobiusProjector z x)) 0 = (mobiusProjector z x) 0
    rw [h00, hx0, hx1]
    linear_combination (x 0 / 4) * hunit
  · change (mobiusProjector z (mobiusProjector z x)) 1 = (mobiusProjector z x) 1
    rw [h01, hx0, hx1]
    linear_combination (x 1 / 4) * hunit

/-- `mobiusProjector` is continuous in `z : Circle`. -/
theorem continuous_mobiusProjector : Continuous mobiusProjector := by
  unfold mobiusProjector
  have hre : Continuous (fun z : Circle ↦ z.1.re) :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous (fun z : Circle ↦ z.1.im) :=
    Complex.continuous_im.comp continuous_subtype_val
  fun_prop

/-- `mobiusProjector z` has constant rank `1` for every `z : Circle`. -/
theorem finrank_range_mobiusProjector (z : Circle) :
    Module.finrank ℝ (LinearMap.range (mobiusProjector z).toLinearMap) = 1 := by
  have hunit := circle_re_sq_add_im_sq z
  by_cases hre : 0 ≤ z.1.re
  · let v : EuclideanSpace ℝ (Fin 2) :=
      mobiusProjector z (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have hv0 : v 0 = (1 + z.1.re) / 2 := by simp [v]
    have hv1 : v 1 = z.1.im / 2 := by simp [v]
    have hvne : v ≠ 0 := fun h0 ↦ by
      have h := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
      rw [hv0] at h; dsimp only [PiLp.zero_apply] at h; linarith
    have hrange : LinearMap.range (mobiusProjector z).toLinearMap = ℝ ∙ v := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨x 0 + (z.1.im / (1 + z.1.re)) * x 1, ?_⟩
        have hpos : 1 + z.1.re ≠ 0 := by linarith
        have h1 : (1 - z.1.re) * (1 + z.1.re) = z.1.im ^ 2 := by linear_combination -hunit
        have hx0 := mobiusProjector_apply_zero z x
        have hx1 := mobiusProjector_apply_one z x
        ext i; fin_cases i
        · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, hv0]
          change (x 0 + z.1.im / (1 + z.1.re) * x 1) * ((1 + z.1.re) / 2) =
            (mobiusProjector z x) 0
          rw [hx0]; field_simp [hpos]
        · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, hv1]
          change (x 0 + z.1.im / (1 + z.1.re) * x 1) * (z.1.im / 2) = (mobiusProjector z x) 1
          rw [hx1]
          calc (x 0 + z.1.im / (1 + z.1.re) * x 1) * (z.1.im / 2)
              = z.1.im / 2 * x 0 + (z.1.im ^ 2 / (2 * (1 + z.1.re))) * x 1 := by field_simp [hpos]
            _ = z.1.im / 2 * x 0 +
                  (((1 - z.1.re) * (1 + z.1.re)) / (2 * (1 + z.1.re))) * x 1 := by rw [← h1]
            _ = z.1.im / 2 * x 0 + (1 - z.1.re) / 2 * x 1 := by field_simp [hpos]
      · rw [Submodule.span_singleton_le_iff_mem]
        exact LinearMap.mem_range_self _ _
    rw [hrange, finrank_span_singleton hvne]
  · let v : EuclideanSpace ℝ (Fin 2) :=
      mobiusProjector z (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have hv0 : v 0 = z.1.im / 2 := by simp [v]
    have hv1 : v 1 = (1 - z.1.re) / 2 := by simp [v]
    have hvne : v ≠ 0 := fun h0 ↦ by
      have h := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0
      rw [hv1] at h; dsimp only [PiLp.zero_apply] at h; linarith
    have hrange : LinearMap.range (mobiusProjector z).toLinearMap = ℝ ∙ v := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨(z.1.im / (1 - z.1.re)) * x 0 + x 1, ?_⟩
        have hpos : 1 - z.1.re ≠ 0 := by linarith
        have h1 : (1 + z.1.re) * (1 - z.1.re) = z.1.im ^ 2 := by linear_combination -hunit
        have hx0 := mobiusProjector_apply_zero z x
        have hx1 := mobiusProjector_apply_one z x
        ext i; fin_cases i
        · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, hv0]
          change (z.1.im / (1 - z.1.re) * x 0 + x 1) * (z.1.im / 2) = (mobiusProjector z x) 0
          rw [hx0]
          calc (z.1.im / (1 - z.1.re) * x 0 + x 1) * (z.1.im / 2)
              = (z.1.im ^ 2 / (2 * (1 - z.1.re))) * x 0 + z.1.im / 2 * x 1 := by field_simp [hpos]
            _ = (((1 + z.1.re) * (1 - z.1.re)) / (2 * (1 - z.1.re))) * x 0 +
                  z.1.im / 2 * x 1 := by rw [← h1]
            _ = (1 + z.1.re) / 2 * x 0 + z.1.im / 2 * x 1 := by field_simp [hpos]
        · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, hv1]
          change (z.1.im / (1 - z.1.re) * x 0 + x 1) * ((1 - z.1.re) / 2) =
            (mobiusProjector z x) 1
          rw [hx1]; field_simp [hpos]
      · rw [Submodule.span_singleton_le_iff_mem]
        exact LinearMap.mem_range_self _ _
    rw [hrange, finrank_span_singleton hvne]

private lemma mobiusProjector_exp_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    let c : ℝ := Real.cos (θ / 2) * x 0 + Real.sin (θ / 2) * x 1
    mobiusProjector (Circle.exp θ) x 0 = c * Real.cos (θ / 2) ∧
      mobiusProjector (Circle.exp θ) x 1 = c * Real.sin (θ / 2) := by
  have hre : (Circle.exp θ).1.re = Real.cos θ := by
    rw [Circle.coe_exp, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re]
  have him : (Circle.exp θ).1.im = Real.sin θ := by
    rw [Circle.coe_exp, Complex.exp_mul_I]
    simp [Complex.sin_ofReal_re]
  have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    simpa [two_mul] using Real.cos_two_mul (θ / 2)
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [two_mul] using Real.sin_two_mul (θ / 2)
  have hsc : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (θ / 2)
  dsimp only
  refine ⟨?_, ?_⟩
  · simp only [mobiusProjector_apply_zero, hre, him, hcos, hsin]; ring
  · simp only [mobiusProjector_apply_one, hre, him, hcos, hsin]
    linear_combination (-x 1) * hsc

/-- Counterexample disproving Conjecture 5.20 even with constant rank `1`:
`mobiusProjector` on `Circle` is a continuous rank-`1` projector family over `ℝ` whose image is
the nontrivial Möbius line bundle, so it admits no continuous global unit frame. -/
theorem not_hasContinuousOrthogonalFrame_mobiusProjector :
    ¬ HasContinuousOrthogonalFrame mobiusProjector 1 := by
  rintro ⟨_, T, hTcont, hTconj, hTorth, _⟩
  let η : Circle → EuclideanSpace ℝ (Fin 2) := fun z ↦
    (T z : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hη_cont : Continuous η := hTcont.clm_apply continuous_const
  have hη_fix : ∀ z : Circle, mobiusProjector z (η z) = η z := fun z ↦ by
    have h := congrArg
      (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
        (T z : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
          (L (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))))
      (hTconj z)
    have h0lt1 : (0 : Fin 2).val < 1 := by decide
    simp only [mul_apply_eq_comp, stdBlockProj_single, h0lt1, ↓reduceIte] at h
    have hinv : (T z : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
        ((((T z)⁻¹ : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
          (mobiusProjector z (η z))) = mobiusProjector z (η z) := by
      have h1 := congrArg
        (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
          L (mobiusProjector z (η z)))
        (T z).val_inv
      simp only [mul_apply_eq_comp, one_apply_eq_self] at h1
      exact h1
    dsimp only [η] at hinv ⊢
    rw [hinv] at h
    exact h
  have hη_norm : ∀ z : Circle, ‖η z‖ = 1 := fun z ↦
    (hTorth z).1 ⟨0, Nat.zero_lt_one⟩
  let f : ℝ → ℝ := fun θ ↦
    Real.cos (θ / 2) * η (Circle.exp θ) 0 + Real.sin (θ / 2) * η (Circle.exp θ) 1
  have hf_cont : Continuous f := by
    have h0 : Continuous (fun θ : ℝ ↦ η (Circle.exp θ) 0) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp (hη_cont.comp Circle.exp.continuous)
    have h1 : Continuous (fun θ : ℝ ↦ η (Circle.exp θ) 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp (hη_cont.comp Circle.exp.continuous)
    fun_prop
  have hf_abs : ∀ θ : ℝ, |f θ| = 1 := fun θ ↦ by
    have hfix0' : (η (Circle.exp θ)) 0 = f θ * Real.cos (θ / 2) :=
      (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) (hη_fix (Circle.exp θ))).symm.trans
        (mobiusProjector_exp_apply θ (η (Circle.exp θ))).1
    have hfix1' : (η (Circle.exp θ)) 1 = f θ * Real.sin (θ / 2) :=
      (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) (hη_fix (Circle.exp θ))).symm.trans
        (mobiusProjector_exp_apply θ (η (Circle.exp θ))).2
    have hsq : f θ ^ 2 = 1 := by
      have hn : ‖η (Circle.exp θ)‖ ^ 2 = 1 := by rw [hη_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hn
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hn
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      calc (f θ) ^ 2
          = (f θ * Real.cos (θ / 2)) ^ 2 + (f θ * Real.sin (θ / 2)) ^ 2 := by
            linear_combination (f θ ^ 2) * hsc.symm
        _ = η (Circle.exp θ) 0 ^ 2 + η (Circle.exp θ) 1 ^ 2 := by
            rw [← hfix0', ← hfix1']
        _ = 1 := hn
    have habs_sq : |f θ| ^ 2 = 1 ^ 2 := by rw [sq_abs, hsq, one_pow]
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp habs_sq
  have hf0 : f 0 = η 1 0 := by simp [f, Circle.exp_zero]
  have hf2pi : f (2 * π) = -η 1 0 := by
    have hdiv : (2 * π) / 2 = π := by ring
    simp [f, Circle.exp_two_pi, hdiv]
  have h2pi_nonneg : (0 : ℝ) ≤ 2 * π := by positivity
  by_cases hsign : 0 ≤ η 1 0
  · have hpos : 0 < f 0 := by
      have habs := hf_abs 0; rw [hf0, abs_of_nonneg hsign] at habs; linarith
    have hneg : f (2 * π) < 0 := by rw [hf2pi]; linarith
    obtain ⟨θ₀, _, hzero⟩ := intermediate_value_Icc' h2pi_nonneg hf_cont.continuousOn
      (⟨le_of_lt hneg, le_of_lt hpos⟩ : (0 : ℝ) ∈ Set.Icc (f (2 * π)) (f 0))
    have habs0 := hf_abs θ₀; rw [hzero, abs_zero] at habs0; norm_num at habs0
  · push Not at hsign
    have hneg : f 0 < 0 := by rw [hf0]; exact hsign
    have hpos : 0 < f (2 * π) := by
      have habs := hf_abs (2 * π)
      rw [hf2pi, abs_of_pos (neg_pos.mpr hsign)] at habs; linarith
    obtain ⟨θ₀, _, hzero⟩ := intermediate_value_Icc h2pi_nonneg hf_cont.continuousOn
      (⟨le_of_lt hneg, le_of_lt hpos⟩ : (0 : ℝ) ∈ Set.Icc (f 0) (f (2 * π)))
    have habs0 := hf_abs θ₀; rw [hzero, abs_zero] at habs0; norm_num at habs0

/-- Conjecture 5.20 is false over `ℝ` even when restricted to constant-rank
projectors on a connected compact Lie group (`Circle`). -/
theorem not_continuousOrthogonalFrameConjecture : ¬ ContinuousOrthogonalFrameConjecture :=
  fun hconj ↦ not_hasContinuousOrthogonalFrame_mobiusProjector
    (hconj Circle ℝ 2 1 mobiusProjector isProjectorFamily_mobiusProjector
      continuous_mobiusProjector finrank_range_mobiusProjector)

end MobiusCircleCounterexample

end ContinuousFrameConjecture

end Papers.arxiv_2306_17655

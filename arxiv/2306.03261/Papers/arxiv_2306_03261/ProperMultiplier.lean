module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyu Tan, "On Lagrange multipliers of
   constrained optimization in Hilbert spaces", arXiv:2306.03261,
   https://arxiv.org/abs/2306.03261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2306_03261.Defs
public import «Papers».arxiv_2306_03261.EssentialMultiplier
public import Mathlib.Analysis.InnerProductSpace.l2Space
import «Papers».arxiv_2306_03261.StrongConvexity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Proper Lagrange Multipliers via Essential Lagrange Multipliers

Existence and uniqueness theory for proper Lagrange multipliers of the model constrained
optimization problem `min θ(u)` subject to `S u ∈ K` in real Hilbert spaces, expressed through
orthogonal projection onto `closure (range S)` and compatibility/consistency conditions with the
essential Lagrange multiplier.

## Main declarations

- `isEssentialLagrangeMultiplier_starProjection_of_isProperLagrangeMultiplier`:
  orthogonal projection of any proper Lagrange multiplier onto `closure (range S)` is an
  essential Lagrange multiplier.
- `isProperLagrangeMultiplier_zero_of_isEssentialLagrangeMultiplier_zero`:
  if `0` is an essential Lagrange multiplier, then `0` is also a proper Lagrange multiplier.
- `isCompatibleMultiplier_iff_span_sup_ker_adjoint`: equivalence between
  `Ker(lamTilde) ∩ closure(R(S)) = Ker(lamStar) ∩ closure(R(S))` and
  `Span{lamTilde} + Ker(S*) = Span{lamStar} + Ker(S*)`.
- `exists_isProperLagrangeMultiplier_iff`: existence of a proper Lagrange multiplier if and only
  if the normal cone contains a compatible and consistent vector.
- `existsUnique_isProperLagrangeMultiplier_iff`: unique existence of a proper Lagrange multiplier
  if and only if compatible consistent normal vectors exist and all share the same orthogonal
  kernel.
- `range_topologicalClosure_eq_top_iff_ker_adjoint_eq_bot`,
  `isEssentialLagrangeMultiplier_of_isProperLagrangeMultiplier_of_ker_adjoint_eq_bot`,
  `isProperLagrangeMultiplier_unique_of_ker_adjoint_eq_bot`, and
  `isProperLagrangeMultiplier_iff_isEssentialLagrangeMultiplier_of_ker_adjoint_eq_bot`:
  dense-range behavior when `Ker(S*) = {0}` (`closure (range S) = X`). Under `Ker(S*) = {0}` alone,
  every proper Lagrange multiplier coincides with the essential Lagrange multiplier (hence is unique
  if it exists), whereas
  `exists_isEssentialLagrangeMultiplier_not_isProperLagrangeMultiplier_of_ker_adjoint_eq_bot`
  witnesses on `ℓ²(ℕ)` that an essential Lagrange multiplier need not be proper when `range S` is
  dense but not closed.

## Source correspondence

- `KKT_Tan.tex` (`arXiv:2306.03261v2`), Section 3.2: equations `eq:plm-elm`, `eq:LM_iff1`,
  `eq:LM_iff2`, Assumption 3.5 (`assum:e_elm`), Theorems 3.5–3.6 (`thm:pLM_exist`,
  `thm:pLM_unique`),
  and Remark 3.7.
-/

namespace Papers.arxiv_2306_03261

open Filter Topology InnerProductSpace Set
open scoped ENNReal

public section

noncomputable section

section RestrictionAndZero

variable {U X : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace U] in
private lemma inner_starProjection_range_closure_eq {S : U →L[ℝ] X} (x : X)
    {z : X} (hz : z ∈ S.range.topologicalClosure) :
    ⟪S.range.topologicalClosure.starProjection x, z⟫_ℝ = ⟪x, z⟫_ℝ := by
  rw [Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hz]

omit [CompleteSpace U] [CompleteSpace X] in
private lemma range_mem_topologicalClosure (S : U →L[ℝ] X) (v : U) :
    S v ∈ S.range.topologicalClosure :=
  S.range.le_topologicalClosure (LinearMap.mem_range_self S.toLinearMap v)

/-- Orthogonal projection of a proper Lagrange multiplier `lamBar` onto `closure (range S)` yields
an essential Lagrange multiplier of the model problem at `uStar`. -/
theorem isEssentialLagrangeMultiplier_starProjection_of_isProperLagrangeMultiplier
    {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U} {lamBar : X}
    (hProper : IsProperLagrangeMultiplier θ S K uStar lamBar) :
    IsEssentialLagrangeMultiplier θ S K uStar
      (S.range.topologicalClosure.starProjection lamBar) := by
  rw [isProperLagrangeMultiplier_iff] at hProper
  rw [isEssentialLagrangeMultiplier_iff]
  refine ⟨Submodule.starProjection_apply_mem _ lamBar, fun v ↦ ?_, fun ζ hζ ↦ ?_⟩
  · rw [inner_starProjection_range_closure_eq lamBar (range_mem_topologicalClosure S v)]
    exact hProper.1 v
  · have hζ_mem : ζ ∈ S.range.topologicalClosure := by
      have hsub : K ∩ (S.range : Set X) ⊆ (S.range.topologicalClosure : Set X) := by
        rintro y ⟨_, hy₂⟩
        exact S.range.le_topologicalClosure hy₂
      exact closure_minimal hsub S.range.isClosed_topologicalClosure hζ
    have hdiff_mem : ζ - S uStar ∈ S.range.topologicalClosure :=
      Submodule.sub_mem _ hζ_mem (range_mem_topologicalClosure S uStar)
    rw [inner_starProjection_range_closure_eq lamBar hdiff_mem]
    have hclosed : IsClosed {z : X | 0 ≤ -⟪lamBar, z - S uStar⟫_ℝ} := by
      refine isClosed_le continuous_const ?_
      exact (((innerSL ℝ lamBar).continuous.comp
        (continuous_id.sub continuous_const))).neg
    have hbase : K ∩ (S.range : Set X) ⊆ {z : X | 0 ≤ -⟪lamBar, z - S uStar⟫_ℝ} := by
      rintro z ⟨hzK, _⟩
      exact hProper.2 z hzK
    exact closure_minimal hbase hclosed hζ

/-- Existence of a proper Lagrange multiplier implies existence of an essential Lagrange
multiplier. -/
theorem exists_isEssentialLagrangeMultiplier_of_exists_isProperLagrangeMultiplier
    {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U}
    (h : ∃ lamBar : X, IsProperLagrangeMultiplier θ S K uStar lamBar) :
    ∃ lamStar : X, IsEssentialLagrangeMultiplier θ S K uStar lamStar := by
  obtain ⟨lamBar, hProper⟩ := h
  exact ⟨_, isEssentialLagrangeMultiplier_starProjection_of_isProperLagrangeMultiplier hProper⟩

/-- Every proper Lagrange multiplier `lamBar` projects orthogonally onto the essential Lagrange
multiplier `lamStar` on `closure (range S)`. -/
theorem eq_starProjection_of_isEssentialLagrangeMultiplier_of_isProperLagrangeMultiplier
    {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U} {lamStar lamBar : X}
    (hELM : IsEssentialLagrangeMultiplier θ S K uStar lamStar)
    (hProper : IsProperLagrangeMultiplier θ S K uStar lamBar) :
    lamStar = S.range.topologicalClosure.starProjection lamBar :=
  isEssentialLagrangeMultiplier_unique hELM
    (isEssentialLagrangeMultiplier_starProjection_of_isProperLagrangeMultiplier hProper)

omit [CompleteSpace X] in
/-- If `0` is an essential Lagrange multiplier at `uStar`, then `0` is also a proper Lagrange
multiplier at `uStar`. -/
theorem isProperLagrangeMultiplier_zero_of_isEssentialLagrangeMultiplier_zero
    {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U}
    (hELM : IsEssentialLagrangeMultiplier θ S K uStar 0) :
    IsProperLagrangeMultiplier θ S K uStar 0 := by
  rw [isEssentialLagrangeMultiplier_iff] at hELM
  rw [isProperLagrangeMultiplier_iff]
  exact ⟨hELM.2.1, fun _ _ ↦ by simp⟩

end RestrictionAndZero

section CompatibilityAndExistence

variable {U X : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma eq_smul_of_orthKer_inf_eq {W : Submodule ℝ X} {u v : X}
    (hu : u ∈ W) (hv : v ∈ W) (hv_ne : v ≠ 0)
    (hker : orthKer u ⊓ W = orthKer v ⊓ W) :
    ∃ c : ℝ, c ≠ 0 ∧ u = c • v := by
  have hvv : ⟪v, v⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hv_ne
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have hv_in : v ∈ orthKer u ⊓ W := ⟨by simp [hu0], hv⟩
    rw [hker] at hv_in
    exact hvv (mem_orthKer_iff.mp hv_in.1)
  let c : ℝ := ⟪u, v⟫_ℝ / ⟪v, v⟫_ℝ
  have hdiff : u - c • v = 0 := by
    have hmemW : ∀ z ∈ W, ⟪u - c • v, z⟫_ℝ = 0 := fun z hz ↦ by
      let s : ℝ := ⟪v, z⟫_ℝ / ⟪v, v⟫_ℝ
      have hwW : z - s • v ∈ W := W.sub_mem hz (W.smul_mem s hv)
      have hwKerV : z - s • v ∈ orthKer v := by
        rw [mem_orthKer_iff, inner_sub_right, real_inner_smul_right]
        dsimp [s]; rw [div_mul_cancel₀ _ hvv, sub_self]
      have hwKerU : z - s • v ∈ orthKer u :=
        (Submodule.ext_iff.mp hker (z - s • v) |>.mpr ⟨hwKerV, hwW⟩).1
      have huz : ⟪u, z - s • v⟫_ℝ = 0 := mem_orthKer_iff.mp hwKerU
      rw [inner_sub_right, real_inner_smul_right] at huz
      rw [inner_sub_left, real_inner_smul_left]
      have h1 : ⟪u, z⟫_ℝ = s * ⟪u, v⟫_ℝ := sub_eq_zero.mp huz
      have h2 : s * ⟪u, v⟫_ℝ = c * ⟪v, z⟫_ℝ := by dsimp [s, c]; ring
      linarith
    exact inner_self_eq_zero.mp (hmemW (u - c • v) (W.sub_mem hu (W.smul_mem c hv)))
  have heq : u = c • v := sub_eq_zero.mp hdiff
  exact ⟨c, fun hc0 ↦ hu_ne (by rw [heq, hc0, zero_smul]), heq⟩

omit [CompleteSpace X] in
private lemma orthKer_smul_eq {c : ℝ} (hc : c ≠ 0) (v : X) :
    orthKer (c • v) = orthKer v := by
  ext z; simp [mem_orthKer_iff, real_inner_smul_left, mul_eq_zero, hc]

omit [CompleteSpace X] in
private lemma orthKer_starProjection_inf_eq (W : Submodule ℝ X) [W.HasOrthogonalProjection]
    (x : X) :
    orthKer (W.starProjection x) ⊓ W = orthKer x ⊓ W := by
  ext z
  simp only [Submodule.mem_inf, mem_orthKer_iff, and_congr_left_iff]
  intro hz
  rw [Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hz]

omit [CompleteSpace X] in
private lemma span_sup_orthogonal_eq_starProjection (W : Submodule ℝ X)
    [W.HasOrthogonalProjection] (x : X) :
    Submodule.span ℝ {x} ⊔ Wᗮ = Submodule.span ℝ {W.starProjection x} ⊔ Wᗮ := by
  have hx_decomp : x = W.starProjection x + (x - W.starProjection x) :=
    (add_sub_cancel _ _).symm
  have hsub_orth : x - W.starProjection x ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal x
  apply le_antisymm
  · rw [sup_le_iff, Submodule.span_singleton_le_iff_mem]
    refine ⟨?_, le_sup_right⟩
    have hmem : W.starProjection x + (x - W.starProjection x) ∈
        Submodule.span ℝ {W.starProjection x} ⊔ Wᗮ :=
      Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) hsub_orth
    rwa [← hx_decomp] at hmem
  · rw [sup_le_iff, Submodule.span_singleton_le_iff_mem]
    refine ⟨?_, le_sup_right⟩
    have hPx : W.starProjection x = x - (x - W.starProjection x) := by abel
    have hmem : x - (x - W.starProjection x) ∈ Submodule.span ℝ {x} ⊔ Wᗮ :=
      Submodule.sub_mem _
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x))
        (Submodule.mem_sup_right hsub_orth)
    rwa [← hPx] at hmem

omit [CompleteSpace U] in
private lemma isCompatibleMultiplier_iff_starProjection_cases (S : U →L[ℝ] X)
    (lamStar lamTilde : X) :
    IsCompatibleMultiplier S lamStar lamTilde ↔
      (S.range.topologicalClosure.starProjection lamStar = 0 ∧
          S.range.topologicalClosure.starProjection lamTilde = 0) ∨
        (S.range.topologicalClosure.starProjection lamStar ≠ 0 ∧
          ∃ c : ℝ, c ≠ 0 ∧
            S.range.topologicalClosure.starProjection lamTilde =
              c • S.range.topologicalClosure.starProjection lamStar) := by
  let W := S.range.topologicalClosure
  let u := W.starProjection lamTilde
  let v := W.starProjection lamStar
  have hu : u ∈ W := Submodule.starProjection_apply_mem W lamTilde
  have hv : v ∈ W := Submodule.starProjection_apply_mem W lamStar
  rw [isCompatibleMultiplier_iff, ← orthKer_starProjection_inf_eq W lamTilde,
    ← orthKer_starProjection_inf_eq W lamStar]
  change orthKer u ⊓ W = orthKer v ⊓ W ↔ (v = 0 ∧ u = 0) ∨ (v ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧ u = c • v)
  constructor
  · intro hker
    by_cases hv0 : v = 0
    · refine Or.inl ⟨hv0, ?_⟩
      have hu_in : u ∈ orthKer v ⊓ W := ⟨by simp [hv0], hu⟩
      rw [← hker] at hu_in
      exact inner_self_eq_zero.mp (mem_orthKer_iff.mp hu_in.1)
    · exact Or.inr ⟨hv0, eq_smul_of_orthKer_inf_eq hu hv hv0 hker⟩
  · rintro (⟨hv0, hu0⟩ | ⟨_, c, hc, hu_eq⟩)
    · rw [hu0, hv0]
    · rw [hu_eq, orthKer_smul_eq hc]

/-- Equivalence between the compatibility condition
`Ker(lamTilde) ∩ closure(R(S)) = Ker(lamStar) ∩ closure(R(S))` and the adjoint-kernel span
equality `Span{lamTilde} + Ker(S*) = Span{lamStar} + Ker(S*)`. -/
theorem isCompatibleMultiplier_iff_span_sup_ker_adjoint (S : U →L[ℝ] X)
    (lamStar lamTilde : X) :
    IsCompatibleMultiplier S lamStar lamTilde ↔
      Submodule.span ℝ {lamTilde} ⊔ LinearMap.ker S.adjoint.toLinearMap =
        Submodule.span ℝ {lamStar} ⊔ LinearMap.ker S.adjoint.toLinearMap := by
  let W := S.range.topologicalClosure
  have hW_orth : Wᗮ = LinearMap.ker S.adjoint.toLinearMap := by
    rw [Submodule.orthogonal_closure, ContinuousLinearMap.orthogonal_range]
  rw [isCompatibleMultiplier_iff_starProjection_cases, ← hW_orth,
    span_sup_orthogonal_eq_starProjection W lamTilde,
    span_sup_orthogonal_eq_starProjection W lamStar]
  let u := W.starProjection lamTilde
  let v := W.starProjection lamStar
  have hu : u ∈ W := Submodule.starProjection_apply_mem W lamTilde
  have hv : v ∈ W := Submodule.starProjection_apply_mem W lamStar
  change (v = 0 ∧ u = 0) ∨ (v ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧ u = c • v) ↔
    Submodule.span ℝ {u} ⊔ Wᗮ = Submodule.span ℝ {v} ⊔ Wᗮ
  constructor
  · rintro (⟨hv0, hu0⟩ | ⟨_, c, hc, hu_eq⟩)
    · rw [hu0, hv0]
    · have hspan : Submodule.span ℝ {c • v} = Submodule.span ℝ {v} := by
        refine le_antisymm (by
          rw [Submodule.span_singleton_le_iff_mem]
          exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v)) ?_
        rw [Submodule.span_singleton_le_iff_mem]
        have hv_eq : v = c⁻¹ • (c • v) := (inv_smul_smul₀ hc v).symm
        have hmem : c⁻¹ • (c • v) ∈ Submodule.span ℝ {c • v} :=
          Submodule.smul_mem _ c⁻¹ (Submodule.mem_span_singleton_self (c • v))
        rwa [← hv_eq] at hmem
      rw [hu_eq, hspan]
  · intro hsup
    have hu_mem : u ∈ Submodule.span ℝ {v} ⊔ Wᗮ :=
      hsup ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self u)
    have hv_mem : v ∈ Submodule.span ℝ {u} ⊔ Wᗮ :=
      hsup.symm ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self v)
    obtain ⟨w₁, hw₁, z₁, hz₁, hu_eq⟩ := Submodule.mem_sup.mp hu_mem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
    have hz₁_W : z₁ ∈ W := by
      have hz₁_eq : z₁ = u - c • v := by rw [← hu_eq]; abel
      exact hz₁_eq ▸ W.sub_mem hu (W.smul_mem c hv)
    have hz₁_zero : z₁ = 0 := (Submodule.mem_bot ℝ).mp
      (W.orthogonal_disjoint.eq_bot ▸ ⟨hz₁_W, hz₁⟩)
    have hu_smul : u = c • v := by rw [← hu_eq, hz₁_zero, add_zero]
    by_cases hv0 : v = 0
    · exact Or.inl ⟨hv0, by rw [hu_smul, hv0, smul_zero]⟩
    · refine Or.inr ⟨hv0, c, fun hc0 ↦ ?_, hu_smul⟩
      obtain ⟨w₂, hw₂, z₂, hz₂, hv_eq⟩ := Submodule.mem_sup.mp hv_mem
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hw₂
      rw [hu_smul, hc0, zero_smul, smul_zero, zero_add] at hv_eq
      exact hv0 ((Submodule.mem_bot ℝ).mp (W.orthogonal_disjoint.eq_bot ▸ ⟨hv, hv_eq ▸ hz₂⟩))

omit [CompleteSpace U] in
/-- Projection characterization of compatibility when `lamStar ∈ closure (range S)` is nonzero:
`lamTilde` is compatible with `lamStar` if and only if its orthogonal projection onto
`closure (range S)` is a nonzero scalar multiple of `lamStar`. -/
theorem isCompatibleMultiplier_iff_starProjection_eq_smul {S : U →L[ℝ] X}
    {lamStar lamTilde : X} (hlamStar : lamStar ∈ S.range.topologicalClosure)
    (hlamStar_ne : lamStar ≠ 0) :
    IsCompatibleMultiplier S lamStar lamTilde ↔
      ∃ c : ℝ, c ≠ 0 ∧ S.range.topologicalClosure.starProjection lamTilde = c • lamStar := by
  rw [isCompatibleMultiplier_iff_starProjection_cases,
    Submodule.starProjection_eq_self_iff.mpr hlamStar]
  simp [hlamStar_ne]

omit [CompleteSpace X] in
private lemma isProperLagrangeMultiplier_smul_of_compatible_consistent
    {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U} {lamStar lamTilde ζ₀ : X}
    (hELM : IsEssentialLagrangeMultiplier θ S K uStar lamStar)
    (hCone : lamTilde ∈ normalConeAt (S uStar) K)
    (hCompat : IsCompatibleMultiplier S lamStar lamTilde)
    (hConsist : IsConsistentMultiplier S lamStar lamTilde ζ₀) :
    IsProperLagrangeMultiplier θ S K uStar
      ((⟪lamStar, ζ₀⟫_ℝ / ⟪lamTilde, ζ₀⟫_ℝ) • lamTilde) := by
  rw [isEssentialLagrangeMultiplier_iff] at hELM
  rw [mem_normalConeAt_iff] at hCone
  rw [isCompatibleMultiplier_iff] at hCompat
  rw [isConsistentMultiplier_iff] at hConsist
  obtain ⟨hζ₀_mem, hTilde_pos, hStar_pos⟩ := hConsist
  let t₀ : ℝ := ⟪lamStar, ζ₀⟫_ℝ / ⟪lamTilde, ζ₀⟫_ℝ
  have ht₀_pos : 0 < t₀ := div_pos hStar_pos hTilde_pos
  have hTilde_ne : ⟪lamTilde, ζ₀⟫_ℝ ≠ 0 := ne_of_gt hTilde_pos
  have hinner_eq : ∀ ζ ∈ S.range.topologicalClosure, ⟪t₀ • lamTilde, ζ⟫_ℝ = ⟪lamStar, ζ⟫_ℝ := by
    intro ζ hζ
    let s : ℝ := ⟪lamTilde, ζ⟫_ℝ / ⟪lamTilde, ζ₀⟫_ℝ
    let z₀ : X := ζ - s • ζ₀
    have hz₀_range : z₀ ∈ S.range.topologicalClosure :=
      Submodule.sub_mem _ hζ (Submodule.smul_mem _ s hζ₀_mem)
    have hz₀_kerTilde : z₀ ∈ orthKer lamTilde := by
      rw [mem_orthKer_iff, inner_sub_right, real_inner_smul_right]
      dsimp [s]
      rw [div_mul_cancel₀ _ hTilde_ne, sub_self]
    have hz₀_kerStar : z₀ ∈ orthKer lamStar :=
      (Submodule.ext_iff.mp hCompat z₀ |>.mp ⟨hz₀_kerTilde, hz₀_range⟩).1
    have hStar_z₀ : ⟪lamStar, ζ - s • ζ₀⟫_ℝ = 0 := mem_orthKer_iff.mp hz₀_kerStar
    rw [inner_sub_right, real_inner_smul_right] at hStar_z₀
    have hStar_ζ : ⟪lamStar, ζ⟫_ℝ = s * ⟪lamStar, ζ₀⟫_ℝ := sub_eq_zero.mp hStar_z₀
    rw [real_inner_smul_left, hStar_ζ]
    dsimp [t₀, s]
    field_simp [hTilde_ne]
  rw [isProperLagrangeMultiplier_iff]
  refine ⟨fun v ↦ ?_, fun ζ hζ ↦ ?_⟩
  · rw [hinner_eq (S v) (range_mem_topologicalClosure S v)]
    exact hELM.2.1 v
  · rw [real_inner_smul_left, ← mul_neg]
    exact mul_nonneg (le_of_lt ht₀_pos) (hCone ζ hζ)

private lemma compatible_consistent_of_isProperLagrangeMultiplier
    {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U} {lamStar lamBar : X}
    (hELM : IsEssentialLagrangeMultiplier θ S K uStar lamStar) (hlamStar_ne : lamStar ≠ 0)
    (hProper : IsProperLagrangeMultiplier θ S K uStar lamBar) :
    lamBar ∈ normalConeAt (S uStar) K ∧
      IsCompatibleMultiplier S lamStar lamBar ∧
      IsConsistentMultiplier S lamStar lamBar lamStar := by
  have hProj : lamStar = S.range.topologicalClosure.starProjection lamBar :=
    eq_starProjection_of_isEssentialLagrangeMultiplier_of_isProperLagrangeMultiplier hELM hProper
  rw [isEssentialLagrangeMultiplier_iff] at hELM
  rw [isProperLagrangeMultiplier_iff] at hProper
  refine ⟨mem_normalConeAt_iff.mpr hProper.2, ?_, ?_⟩
  · rw [isCompatibleMultiplier_iff, hProj]
    exact (orthKer_starProjection_inf_eq S.range.topologicalClosure lamBar).symm
  · rw [isConsistentMultiplier_iff]
    have hpos : 0 < ⟪lamStar, lamStar⟫_ℝ := real_inner_self_pos.mpr hlamStar_ne
    refine ⟨hELM.1, ?_, hpos⟩
    rw [← inner_starProjection_range_closure_eq lamBar hELM.1, ← hProj]
    exact hpos

/-- Existence characterization for proper Lagrange multipliers under a nonzero essential Lagrange
multiplier `lamStar`: a proper Lagrange multiplier exists at `uStar` if and only if there exist
`lamTilde ∈ N(S uStar, K)` and `ζ₀ ∈ closure (range S)` satisfying the compatibility and
consistency conditions with `lamStar`. -/
theorem exists_isProperLagrangeMultiplier_iff
    {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U} {lamStar : X}
    (hELM : IsEssentialLagrangeMultiplier θ S K uStar lamStar) (hlamStar_ne : lamStar ≠ 0) :
    (∃ lamBar : X, IsProperLagrangeMultiplier θ S K uStar lamBar) ↔
      ∃ lamTilde ∈ normalConeAt (S uStar) K, ∃ ζ₀ : X,
        IsCompatibleMultiplier S lamStar lamTilde ∧
          IsConsistentMultiplier S lamStar lamTilde ζ₀ := by
  constructor
  · rintro ⟨lamBar, hProper⟩
    obtain ⟨hCone, hCompat, hConsist⟩ :=
      compatible_consistent_of_isProperLagrangeMultiplier hELM hlamStar_ne hProper
    exact ⟨lamBar, hCone, lamStar, hCompat, hConsist⟩
  · rintro ⟨lamTilde, hCone, ζ₀, hCompat, hConsist⟩
    exact ⟨_, isProperLagrangeMultiplier_smul_of_compatible_consistent
      hELM hCone hCompat hConsist⟩

/-- Uniqueness characterization for proper Lagrange multipliers under a nonzero essential Lagrange
multiplier `lamStar`: there exists a unique proper Lagrange multiplier at `uStar` if and only if
some `lamTilde ∈ N(S uStar, K)` satisfies the compatibility and consistency conditions and every
`lamHat ∈ N(S uStar, K)` satisfying them has `Ker(lamHat) = Ker(lamTilde)`. -/
theorem existsUnique_isProperLagrangeMultiplier_iff
    {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U} {lamStar : X}
    (hELM : IsEssentialLagrangeMultiplier θ S K uStar lamStar) (hlamStar_ne : lamStar ≠ 0) :
    (∃! lamBar : X, IsProperLagrangeMultiplier θ S K uStar lamBar) ↔
      ∃ lamTilde ∈ normalConeAt (S uStar) K,
        (∃ ζ₀ : X, IsCompatibleMultiplier S lamStar lamTilde ∧
          IsConsistentMultiplier S lamStar lamTilde ζ₀) ∧
        ∀ lamHat ∈ normalConeAt (S uStar) K,
          (∃ ζ₀ : X, IsCompatibleMultiplier S lamStar lamHat ∧
            IsConsistentMultiplier S lamStar lamHat ζ₀) →
          orthKer lamHat = orthKer lamTilde := by
  constructor
  · rintro ⟨lamBar, hProper, hUniq⟩
    obtain ⟨hCone, hCompat, hConsist⟩ :=
      compatible_consistent_of_isProperLagrangeMultiplier hELM hlamStar_ne hProper
    refine ⟨lamBar, hCone, ⟨lamStar, hCompat, hConsist⟩, ?_⟩
    rintro lamHat hHatCone ⟨ζ₀, hHatCompat, hHatConsist⟩
    have hProper₀ : IsProperLagrangeMultiplier θ S K uStar
        ((⟪lamStar, ζ₀⟫_ℝ / ⟪lamHat, ζ₀⟫_ℝ) • lamHat) :=
      isProperLagrangeMultiplier_smul_of_compatible_consistent
        hELM hHatCone hHatCompat hHatConsist
    have heq : (⟪lamStar, ζ₀⟫_ℝ / ⟪lamHat, ζ₀⟫_ℝ) • lamHat = lamBar := hUniq _ hProper₀
    rw [isConsistentMultiplier_iff] at hHatConsist
    have ht_ne : ⟪lamStar, ζ₀⟫_ℝ / ⟪lamHat, ζ₀⟫_ℝ ≠ 0 :=
      ne_of_gt (div_pos hHatConsist.2.2 hHatConsist.2.1)
    rw [← heq, orthKer_smul_eq ht_ne]
  · rintro ⟨lamTilde, hCone, ⟨ζ₀, hCompat, hConsist⟩, hKerUniq⟩
    let t₀ : ℝ := ⟪lamStar, ζ₀⟫_ℝ / ⟪lamTilde, ζ₀⟫_ℝ
    let lamBar : X := t₀ • lamTilde
    have hBarProper : IsProperLagrangeMultiplier θ S K uStar lamBar :=
      isProperLagrangeMultiplier_smul_of_compatible_consistent hELM hCone hCompat hConsist
    have ht₀_ne : t₀ ≠ 0 := by
      rw [isConsistentMultiplier_iff] at hConsist
      exact ne_of_gt (div_pos hConsist.2.2 hConsist.2.1)
    have hKerBar : orthKer lamBar = orthKer lamTilde := orthKer_smul_eq ht₀_ne lamTilde
    refine ⟨lamBar, hBarProper, fun y hyProper ↦ ?_⟩
    obtain ⟨hyCone, hyCompat, hyConsist⟩ :=
      compatible_consistent_of_isProperLagrangeMultiplier hELM hlamStar_ne hyProper
    obtain ⟨_, _, hBarConsist⟩ :=
      compatible_consistent_of_isProperLagrangeMultiplier hELM hlamStar_ne hBarProper
    have hKerY : orthKer y = orthKer lamBar :=
      (hKerUniq y hyCone ⟨lamStar, hyCompat, hyConsist⟩).trans hKerBar.symm
    have hBar_ne : lamBar ≠ 0 := by
      intro h0
      rw [isConsistentMultiplier_iff, h0, inner_zero_left] at hBarConsist
      exact lt_irrefl 0 hBarConsist.2.1
    have hKerTop : orthKer y ⊓ (⊤ : Submodule ℝ X) = orthKer lamBar ⊓ (⊤ : Submodule ℝ X) := by
      rw [inf_top_eq, inf_top_eq, hKerY]
    obtain ⟨c, _, rfl⟩ :=
      eq_smul_of_orthKer_inf_eq Submodule.mem_top Submodule.mem_top hBar_ne hKerTop
    have hProjY :=
      eq_starProjection_of_isEssentialLagrangeMultiplier_of_isProperLagrangeMultiplier hELM hyProper
    have hProjBar :=
      eq_starProjection_of_isEssentialLagrangeMultiplier_of_isProperLagrangeMultiplier
        hELM hBarProper
    rw [map_smul, ← hProjBar] at hProjY
    have hc1 : c = 1 := by
      have hsub : (c - 1) • lamStar = 0 := by
        rw [sub_smul, one_smul, ← hProjY, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hlamStar_ne)
    rw [hc1, one_smul]

end CompatibilityAndExistence

section DenseRangeAndLICQ

variable {U X : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Density of `range S` in `X` (`closure (range S) = ⊤`) is equivalent to triviality of the
adjoint kernel `Ker(S*) = ⊥`. -/
theorem range_topologicalClosure_eq_top_iff_ker_adjoint_eq_bot (S : U →L[ℝ] X) :
    S.range.topologicalClosure = ⊤ ↔ LinearMap.ker S.adjoint.toLinearMap = ⊥ := by
  rw [Submodule.topologicalClosure_eq_top_iff, ContinuousLinearMap.orthogonal_range]

/-- When `Ker(S*) = ⊥`, every proper Lagrange multiplier `lamBar` is an essential Lagrange
multiplier. -/
theorem isEssentialLagrangeMultiplier_of_isProperLagrangeMultiplier_of_ker_adjoint_eq_bot
    {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U} {lamBar : X}
    (hKer : LinearMap.ker S.adjoint.toLinearMap = ⊥)
    (hProper : IsProperLagrangeMultiplier θ S K uStar lamBar) :
    IsEssentialLagrangeMultiplier θ S K uStar lamBar := by
  have hTop : S.range.topologicalClosure = ⊤ :=
    (range_topologicalClosure_eq_top_iff_ker_adjoint_eq_bot S).mpr hKer
  have hELM := isEssentialLagrangeMultiplier_starProjection_of_isProperLagrangeMultiplier hProper
  have hProj : S.range.topologicalClosure.starProjection lamBar = lamBar := by
    apply Submodule.starProjection_eq_self_iff.mpr
    rw [hTop]
    exact Submodule.mem_top
  rwa [hProj] at hELM

/-- When `Ker(S*) = ⊥`, the proper Lagrange multiplier (if it exists) is unique. -/
theorem isProperLagrangeMultiplier_unique_of_ker_adjoint_eq_bot
    {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U} {lam₁ lam₂ : X}
    (hKer : LinearMap.ker S.adjoint.toLinearMap = ⊥)
    (h₁ : IsProperLagrangeMultiplier θ S K uStar lam₁)
    (h₂ : IsProperLagrangeMultiplier θ S K uStar lam₂) :
    lam₁ = lam₂ :=
  isEssentialLagrangeMultiplier_unique
    (isEssentialLagrangeMultiplier_of_isProperLagrangeMultiplier_of_ker_adjoint_eq_bot hKer h₁)
    (isEssentialLagrangeMultiplier_of_isProperLagrangeMultiplier_of_ker_adjoint_eq_bot hKer h₂)

/-- When `Ker(S*) = ⊥` and `K ⊆ closure (K ∩ range S)`, proper and essential Lagrange multipliers
coincide unconditionally. -/
theorem isProperLagrangeMultiplier_iff_isEssentialLagrangeMultiplier_of_ker_adjoint_eq_bot
    {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U} {lamBar : X}
    (hKer : LinearMap.ker S.adjoint.toLinearMap = ⊥)
    (hK : K ⊆ closure (K ∩ (S.range : Set X))) :
    IsProperLagrangeMultiplier θ S K uStar lamBar ↔
      IsEssentialLagrangeMultiplier θ S K uStar lamBar := by
  refine ⟨isEssentialLagrangeMultiplier_of_isProperLagrangeMultiplier_of_ker_adjoint_eq_bot hKer,
    fun hELM ↦ ?_⟩
  rw [isEssentialLagrangeMultiplier_iff] at hELM
  rw [isProperLagrangeMultiplier_iff]
  exact ⟨hELM.2.1, fun ζ hζ ↦ hELM.2.2 ζ (hK hζ)⟩

/-- When `Ker(S*) = ⊥` and `range S` is closed in `X` (in particular whenever `X` is
finite-dimensional under LICQ), `range S = ⊤` and proper and essential Lagrange multipliers
coincide for every constraint set `K`. -/
theorem isProperLagrangeMultiplier_iff_isEssentialLagrangeMultiplier_of_isClosed_range
    {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {uStar : U} {lamBar : X}
    (hKer : LinearMap.ker S.adjoint.toLinearMap = ⊥)
    (hClosed : IsClosed (S.range : Set X)) :
    IsProperLagrangeMultiplier θ S K uStar lamBar ↔
      IsEssentialLagrangeMultiplier θ S K uStar lamBar := by
  apply isProperLagrangeMultiplier_iff_isEssentialLagrangeMultiplier_of_ker_adjoint_eq_bot hKer
  have hRangeTop : S.range = ⊤ := by
    rw [← hClosed.submodule_topologicalClosure_eq]
    exact (range_topologicalClosure_eq_top_iff_ker_adjoint_eq_bot S).mpr hKer
  intro ζ hζ
  apply subset_closure
  refine ⟨hζ, ?_⟩
  change ζ ∈ S.range
  rw [hRangeTop]
  exact Submodule.mem_top

end DenseRangeAndLICQ

section DenseRangeCounterexample

private noncomputable def geomSeqL2 : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n ↦ (2⁻¹ : ℝ) ^ n, by
    change Memℓp (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) 2
    rw [memℓp_gen_iff (by norm_num)]
    have hpow : (fun n : ℕ ↦ ‖(2⁻¹ : ℝ) ^ n‖ ^ (2 : ℝ≥0∞).toReal) =
        fun n : ℕ ↦ (4⁻¹ : ℝ) ^ n := by
      ext n
      have hnn : 0 ≤ (2⁻¹ : ℝ) ^ n := by positivity
      rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg hnn, sq, ← mul_pow]
      norm_num
    rw [hpow]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)⟩

private lemma half_pow_le_one (n : ℕ) : (2⁻¹ : ℝ) ^ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private lemma memℓp_diagHalf (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n * u n) 2 := by
  refine (lp.memℓp u).mono' fun n ↦ ?_
  have hnn : 0 ≤ (2⁻¹ : ℝ) ^ n := by positivity
  rw [norm_mul, Real.norm_of_nonneg hnn]
  exact mul_le_of_le_one_left (norm_nonneg (u n)) (half_pow_le_one n)

private noncomputable def diagHalfLM : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun u := ⟨fun n ↦ (2⁻¹ : ℝ) ^ n * u n, memℓp_diagHalf u⟩
  map_add' u v := by
    ext n
    change (2⁻¹ : ℝ) ^ n * (u n + v n) = (2⁻¹ : ℝ) ^ n * u n + (2⁻¹ : ℝ) ^ n * v n
    ring
  map_smul' c u := by
    ext n
    change (2⁻¹ : ℝ) ^ n * (c * u n) = c * ((2⁻¹ : ℝ) ^ n * u n)
    ring

private noncomputable def diagHalfCLM : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  diagHalfLM.mkContinuous 1 fun u ↦ by
    rw [one_mul]
    have hsq : ‖diagHalfLM u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine (lp.summable_inner (diagHalfLM u) (diagHalfLM u)).tsum_le_tsum (fun n ↦ ?_)
        (lp.summable_inner u u)
      change ((2⁻¹ : ℝ) ^ n * u n) * ((2⁻¹ : ℝ) ^ n * u n) ≤ u n * u n
      have h2 : (2⁻¹ : ℝ) ^ (2 * n) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h3 : ((2⁻¹ : ℝ) ^ n * u n) * ((2⁻¹ : ℝ) ^ n * u n) =
          (2⁻¹ : ℝ) ^ (2 * n) * (u n * u n) := by ring
      rw [h3]
      exact mul_le_of_le_one_left (mul_self_nonneg (u n)) h2
    exact le_of_sq_le_sq hsq (norm_nonneg u)

private lemma ker_adjoint_diagHalfCLM :
    LinearMap.ker diagHalfCLM.adjoint.toLinearMap = ⊥ := by
  rw [← ContinuousLinearMap.orthogonal_range, Submodule.eq_bot_iff]
  intro x hx
  ext n
  let e_n : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 n (1 : ℝ)
  let s_n : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 n ((2⁻¹ : ℝ) ^ n)
  have horth : ⟪diagHalfCLM e_n, x⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hx _ (LinearMap.mem_range_self _ _)
  have hsingle : diagHalfCLM e_n = s_n := by
    ext k
    change (2⁻¹ : ℝ) ^ k * e_n k = s_n k
    dsimp [e_n, s_n]
    by_cases hk : k = n <;> simp [hk]
  rw [hsingle] at horth
  dsimp [s_n] at horth
  rw [lp.inner_single_left, RCLike.inner_apply, conj_trivial] at horth
  exact (mul_eq_zero.mp horth).resolve_right (pow_ne_zero n (by norm_num))

private lemma geomSeqL2_not_mem_range_diagHalfCLM :
    geomSeqL2 ∉ diagHalfCLM.range := by
  rintro ⟨u, hu⟩
  have hu1 : ∀ n : ℕ, u n = 1 := fun n ↦ by
    have hn : (diagHalfCLM u) n = geomSeqL2 n :=
      congr_arg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f n) hu
    change (2⁻¹ : ℝ) ^ n * u n = (2⁻¹ : ℝ) ^ n at hn
    exact mul_left_cancel₀ (pow_ne_zero n (by norm_num)) (hn.trans (mul_one _).symm)
  have hsum : Summable (fun n : ℕ ↦ ‖u n‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.memℓp u).summable (by norm_num)
  have hconst : (fun n : ℕ ↦ ‖u n‖ ^ (2 : ℝ≥0∞).toReal) = fun _ : ℕ ↦ (1 : ℝ) := by
    ext n; simp [hu1 n]
  rw [hconst] at hsum
  exact absurd hsum.tendsto_atTop_zero (by simp)

/-- Infinite-dimensional Hilbert-space counterexample on `ℓ²(ℕ)` showing that under `Ker(S*) = ⊥`
alone (when `range S` is dense in `X` but not closed), a model problem satisfying all standing
hypotheses (`K` nonempty, closed, and convex, feasible set nonempty, `θ` continuously
differentiable and `1`-strongly convex, `uStar` the global minimizer) can admit an essential
Lagrange multiplier `lamStar` that is not a proper Lagrange multiplier (and admit no proper
Lagrange multiplier at all). -/
theorem exists_isEssentialLagrangeMultiplier_not_isProperLagrangeMultiplier_of_ker_adjoint_eq_bot :
    ∃ (S : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (K : Set (lp (fun _ : ℕ ↦ ℝ) 2))
      (θ : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ)
      (uStar lamStar : lp (fun _ : ℕ ↦ ℝ) 2),
      IsClosed K ∧ Convex ℝ K ∧ (K ∩ (S.range : Set (lp (fun _ : ℕ ↦ ℝ) 2))).Nonempty ∧
      ContDiff ℝ 1 θ ∧ IsStronglyConvexGrad 1 θ ∧
      IsModelGlobalMinimizer θ S K uStar ∧
      LinearMap.ker S.adjoint.toLinearMap = ⊥ ∧
      IsEssentialLagrangeMultiplier θ S K uStar lamStar ∧
      ¬ ∃ lamBar, IsProperLagrangeMultiplier θ S K uStar lamBar := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let S : H →L[ℝ] H := diagHalfCLM
  let z : H := geomSeqL2
  let Ksub : Submodule ℝ H := Submodule.span ℝ {z}
  let K : Set H := (Ksub : Set H)
  let u₀ : H := S.adjoint z
  let θ : H → ℝ := surrogateObjective (fun _ : H ↦ (0 : ℝ)) u₀ 1
  have hz_ne : z ≠ 0 := fun hz0 ↦ by
    have h0 : z 0 = 0 := congr_arg (fun f : H ↦ f 0) hz0
    change (2⁻¹ : ℝ) ^ 0 = 0 at h0
    norm_num at h0
  have hinter_eq : K ∩ (S.range : Set H) = {(0 : H)} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨Ksub.zero_mem, S.range.zero_mem⟩⟩
    rintro ⟨hxK, hxR⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxK
    by_cases hc : c = 0
    · simp [hc]
    · refine absurd (?_ : z ∈ S.range) geomSeqL2_not_mem_range_diagHalfCLM
      have hz_eq : z = c⁻¹ • (c • z) := (inv_smul_smul₀ hc z).symm
      have hmem : c⁻¹ • (c • z) ∈ S.range := S.range.smul_mem c⁻¹ hxR
      rwa [← hz_eq] at hmem
  have hfeas : (K ∩ (S.range : Set H)).Nonempty :=
    hinter_eq ▸ Set.singleton_nonempty 0
  have hgrad_zero : gradient (fun _ : H ↦ (0 : ℝ)) u₀ = 0 :=
    (hasGradientAt_const (x := u₀) (0 : ℝ)).gradient
  have hθ_cd : ContDiff ℝ 1 θ := by
    have hθ_eq : θ = fun u : H ↦ (1 / 2 : ℝ) * ‖u - u₀‖ ^ 2 := by
      ext u; simp [θ, hgrad_zero]
    rw [hθ_eq]
    exact contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ))
  have hMin : IsModelGlobalMinimizer θ S K 0 := by
    rw [isModelGlobalMinimizer_iff]
    refine ⟨by rw [map_zero]; exact Ksub.zero_mem, fun u hu ↦ ?_⟩
    have hSu_zero : S u = 0 := by
      have hmem : S u ∈ K ∩ (S.range : Set H) := ⟨hu, LinearMap.mem_range_self _ u⟩
      rwa [hinter_eq, Set.mem_singleton_iff] at hmem
    have hu_zero : u = 0 := by
      ext n
      have hn : (S u) n = 0 := congr_arg (fun f : H ↦ f n) hSu_zero
      change (2⁻¹ : ℝ) ^ n * u n = 0 at hn
      exact (mul_eq_zero.mp hn).resolve_left (pow_ne_zero n (by norm_num))
    rw [hu_zero]
  have hgrad0 : gradient θ 0 = -u₀ := by
    rw [gradient_surrogateObjective, hgrad_zero]; simp
  have hELM : IsEssentialLagrangeMultiplier θ S K 0 z := by
    rw [isEssentialLagrangeMultiplier_iff]
    have hTop : S.range.topologicalClosure = ⊤ :=
      (range_topologicalClosure_eq_top_iff_ker_adjoint_eq_bot S).mpr ker_adjoint_diagHalfCLM
    refine ⟨hTop ▸ Submodule.mem_top, fun v ↦ ?_, fun ζ hζ ↦ ?_⟩
    · rw [hgrad0, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]; ring
    · rw [hinter_eq, closure_singleton, Set.mem_singleton_iff] at hζ
      subst hζ; simp
  refine ⟨S, K, θ, 0, z, Ksub.isClosed_of_finiteDimensional, Ksub.convex, hfeas, hθ_cd,
    isStronglyConvexGrad_surrogateObjective _ u₀ 1, hMin, ker_adjoint_diagHalfCLM, hELM, ?_⟩
  rintro ⟨lamBar, hProper⟩
  have hBarELM :=
    isEssentialLagrangeMultiplier_of_isProperLagrangeMultiplier_of_ker_adjoint_eq_bot
      ker_adjoint_diagHalfCLM hProper
  have hBarEq : lamBar = z := isEssentialLagrangeMultiplier_unique hBarELM hELM
  rw [hBarEq, isProperLagrangeMultiplier_iff] at hProper
  have hineq := hProper.2 z (Submodule.mem_span_singleton_self z)
  rw [map_zero, sub_zero] at hineq
  linarith [real_inner_self_pos.mpr hz_ne]

end DenseRangeCounterexample

end

end

end Papers.arxiv_2306_03261

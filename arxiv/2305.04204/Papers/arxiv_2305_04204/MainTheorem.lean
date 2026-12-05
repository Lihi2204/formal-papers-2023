module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song JuAe, "Congruences on tropical
   rational function semifields and tropical curves", arXiv:2305.04204,
   https://arxiv.org/abs/2305.04204. Original paper copyright (c) 2023 Song JuAe, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04204.TropicalCurves
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.Basic

/-!
# Main Theorem on Congruences and Induced Maps (`arXiv:2305.04204`, Section 3.15–3.20)

Formalization of the main theorem and its structural corollaries (`main.tex:551-708, 802-850`) of
Song JuAe, *Congruences on tropical rational function semifields and tropical curves*
(`arXiv:2305.04204`): the continuous map `θ : V(F) → V(E)` induced by a `Trop`-algebra
homomorphism `ψ : E.Quotient →ₐ[Trop] F.Quotient`, Theorem 3.15 (`thm1`), Corollary 3.16 on the
preservation of vanishing congruences, Corollary 3.17 (`cor1`) comparing suprema and infima of
evaluated rational functions, Lemma 3.19 (`lemma5`) on contravariant functoriality of `θ`, and
Corollary 3.20 (`cor2`) yielding homeomorphisms from `Trop`-algebra isomorphisms without assuming
`F = vanishingCon (congruenceVariety F)`.

## Main declarations

* `Papers.arxiv_2305_04204.inducedMapTrop`, `Papers.arxiv_2305_04204.inducedMap`,
  `Papers.arxiv_2305_04204.inducedMapToVariety`: the map `θ` induced by a `Trop`-algebra
  homomorphism `ψ : E.Quotient →ₐ[Trop] F.Quotient`.
* `Papers.arxiv_2305_04204.theorem_3_15_part1`–`Papers.arxiv_2305_04204.theorem_3_15_part6`,
  `Papers.arxiv_2305_04204.inducedHomeomorphOfBijective`,
  `Papers.arxiv_2305_04204.theorem_3_15`: Theorem 3.15 (`thm1`, `main.tex:551-648`).
* `Papers.arxiv_2305_04204.cor_3_16`, `Papers.arxiv_2305_04204.cor_3_16_equiv`: Corollary 3.16
  (`main.tex:652-662`).
* `Papers.arxiv_2305_04204.tropToEReal`, `Papers.arxiv_2305_04204.quotientEvalEReal`,
  `Papers.arxiv_2305_04204.cor_3_17_sup_le`, `Papers.arxiv_2305_04204.cor_3_17_inf_le`,
  `Papers.arxiv_2305_04204.cor_3_17_eq`, `Papers.arxiv_2305_04204.cor_3_17`: Corollary 3.17
  (`cor1`, `main.tex:664-708`).
* `Papers.arxiv_2305_04204.lemma_3_19_part1`, `Papers.arxiv_2305_04204.inducedMapToVariety_id`,
  `Papers.arxiv_2305_04204.lemma_3_19_part2`: Lemma 3.19 (`lemma5`, `main.tex:806-840`).
* `Papers.arxiv_2305_04204.inducedHomeomorphOfEquiv`, `Papers.arxiv_2305_04204.cor_3_20`:
  Corollary 3.20 (`cor2`, `main.tex:842-849`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_04204

open Filter Topology

section InducedMap

variable {n m : ℕ} {E : RingCon (TropRatFunc n)} {F : RingCon (TropRatFunc m)}

/-! ### Induced coordinate maps (`main.tex:551-556`) -/

/-- The `Trop`-valued coordinate map
`y ↦ (ψ(π_E(X₁))(y), ..., ψ(π_E(Xₙ))(y))` induced by a `Trop`-algebra homomorphism
`ψ : E.Quotient →ₐ[Trop] F.Quotient` (`main.tex:555`). -/
noncomputable def inducedMapTrop (ψ : E.Quotient →ₐ[Trop] F.Quotient)
    (y : congruenceVariety F) : Fin n → Trop :=
  fun i ↦ Tropical.RatFunc.quotientEvalReal y.2 (ψ (E.mkₐ Trop (Tropical.RatFunc.X i)))

/-- Definitional unfolding of `inducedMapTrop`. -/
theorem inducedMapTrop_def (ψ : E.Quotient →ₐ[Trop] F.Quotient)
    (y : congruenceVariety F) :
    inducedMapTrop ψ y =
      fun i ↦ Tropical.RatFunc.quotientEvalReal y.2 (ψ (E.mkₐ Trop (Tropical.RatFunc.X i))) := by
  rfl

/-- Evaluation of `inducedMapTrop` at coordinate `i`. -/
@[simp]
theorem inducedMapTrop_apply (ψ : E.Quotient →ₐ[Trop] F.Quotient)
    (y : congruenceVariety F) (i : Fin n) :
    inducedMapTrop ψ y i =
      Tropical.RatFunc.quotientEvalReal y.2 (ψ (E.mkₐ Trop (Tropical.RatFunc.X i))) := by
  rfl

/-- Every coordinate of `inducedMapTrop ψ y` is finite (nonzero in `Trop`). -/
theorem inducedMapTrop_ne_zero (ψ : E.Quotient →ₐ[Trop] F.Quotient)
    (y : congruenceVariety F) (i : Fin n) :
    inducedMapTrop ψ y i ≠ 0 := by
  have hX : (Tropical.RatFunc.X i : TropRatFunc n) ≠ 0 := by
    intro h0
    have hev := congrArg (Tropical.RatFunc.evalReal (fun _ : Fin n ↦ (0 : ℝ))) h0
    rw [Tropical.RatFunc.evalReal_X, map_zero] at hev
    exact MaxTropical.trop_coe_ne_zero (0 : ℝ) hev
  have hmul :
      inducedMapTrop ψ y i *
        Tropical.RatFunc.quotientEvalReal y.2
          (ψ (E.mkₐ Trop (Tropical.RatFunc.X i)⁻¹)) = 1 := by
    rw [inducedMapTrop_apply, ← map_mul, ← map_mul, ← map_mul,
      mul_inv_cancel₀ hX, map_one, map_one, map_one]
  intro h0
  rw [h0, zero_mul] at hmul
  exact zero_ne_one hmul

/-- The real-valued map `θ : V(F) → ℝⁿ` induced by `ψ : E.Quotient →ₐ[Trop] F.Quotient`
(`main.tex:555`). -/
noncomputable def inducedMap (ψ : E.Quotient →ₐ[Trop] F.Quotient)
    (y : congruenceVariety F) : Fin n → ℝ :=
  fun i ↦ (MaxTropical.untrop (inducedMapTrop ψ y i)).unbotD 0

/-- Definitional unfolding of `inducedMap`. -/
theorem inducedMap_def (ψ : E.Quotient →ₐ[Trop] F.Quotient)
    (y : congruenceVariety F) :
    inducedMap ψ y =
      fun i ↦ (MaxTropical.untrop (inducedMapTrop ψ y i)).unbotD 0 := by
  rfl

/-- Applying `MaxTropical.trop` to the `i`-th coordinate of `inducedMap ψ y` recovers
`inducedMapTrop ψ y i`. -/
@[simp]
theorem trop_inducedMap (ψ : E.Quotient →ₐ[Trop] F.Quotient)
    (y : congruenceVariety F) (i : Fin n) :
    MaxTropical.trop ((inducedMap ψ y i : ℝ) : WithBot ℝ) = inducedMapTrop ψ y i := by
  have hne : MaxTropical.untrop (inducedMapTrop ψ y i) ≠ ⊥ := by
    intro hbot
    apply inducedMapTrop_ne_zero ψ y i
    exact MaxTropical.untrop_injective hbot
  cases h : MaxTropical.untrop (inducedMapTrop ψ y i) with
  | bot => exact (hne h).elim
  | coe r =>
    have hr : inducedMap ψ y i = r := by
      rw [inducedMap_def]
      dsimp only
      rw [h]
      rfl
    rw [hr, ← h, MaxTropical.trop_untrop]

private lemma quotientEvalReal_mkₐ {k : ℕ} {C : RingCon (TropRatFunc k)}
    {x : Fin k → ℝ} (hx : x ∈ congruenceVariety C) (f : TropRatFunc k) :
    Tropical.RatFunc.quotientEvalReal hx (C.mkₐ Trop f) = Tropical.RatFunc.evalReal x f :=
  Tropical.RatFunc.quotientEvalReal_mk hx f

/-! ### Theorem 3.15 (`thm1`, `main.tex:551-648`) -/

/-- **Theorem 3.15, part (1)** (`thm1`, `main.tex:558`): for every `f ∈ TropRatFunc n` and
`y ∈ V(F)`, evaluating `ψ (π_E f)` at `y` equals evaluating `f` at `θ(y)`. -/
theorem theorem_3_15_part1 (ψ : E.Quotient →ₐ[Trop] F.Quotient)
    (f : TropRatFunc n) (y : congruenceVariety F) :
    Tropical.RatFunc.quotientEvalReal y.2 (ψ (E.mkₐ Trop f)) =
      Tropical.RatFunc.evalReal (inducedMap ψ y) f := by
  let φ₁ : TropRatFunc n →ₐ[Trop] Trop :=
    (Tropical.RatFunc.quotientEvalReal y.2).comp (ψ.comp (E.mkₐ Trop))
  let φ₂ : TropRatFunc n →ₐ[Trop] Trop := Tropical.RatFunc.evalReal (inducedMap ψ y)
  have heq : φ₁ = φ₂ := Tropical.RatFunc.algHom_ext fun i ↦ by
    change Tropical.RatFunc.quotientEvalReal y.2 (ψ (E.mkₐ Trop (Tropical.RatFunc.X i))) =
      Tropical.RatFunc.evalReal (inducedMap ψ y) (Tropical.RatFunc.X i)
    rw [Tropical.RatFunc.evalReal_X, trop_inducedMap, inducedMapTrop_apply]
  exact congrArg (fun g : TropRatFunc n →ₐ[Trop] Trop ↦ g f) heq

/-- **Theorem 3.15, part (2)** (`thm1`, `main.tex:560`): the image of `θ : V(F) → ℝⁿ` lies in
`V(E)`. -/
theorem theorem_3_15_part2 (ψ : E.Quotient →ₐ[Trop] F.Quotient)
    (y : congruenceVariety F) :
    inducedMap ψ y ∈ congruenceVariety E := by
  rw [Tropical.RatFunc.mem_congruenceVariety_iff]
  intro f g hfg
  have hmk : E.mkₐ Trop f = E.mkₐ Trop g := Quotient.sound' hfg
  rw [← theorem_3_15_part1 ψ f y, ← theorem_3_15_part1 ψ g y, hmk]

/-- Set-inclusion form of **Theorem 3.15, part (2)** (`thm1`, `main.tex:560`). -/
theorem range_inducedMap_subset (ψ : E.Quotient →ₐ[Trop] F.Quotient) :
    Set.range (inducedMap ψ) ⊆ congruenceVariety E := by
  rintro _ ⟨y, rfl⟩
  exact theorem_3_15_part2 ψ y

/-- The corestriction of `inducedMap ψ` to the target congruence variety `V(E)`. -/
noncomputable def inducedMapToVariety (ψ : E.Quotient →ₐ[Trop] F.Quotient) :
    congruenceVariety F → congruenceVariety E :=
  fun y ↦ ⟨inducedMap ψ y, theorem_3_15_part2 ψ y⟩

/-- Definitional unfolding of `inducedMapToVariety`. -/
theorem inducedMapToVariety_def (ψ : E.Quotient →ₐ[Trop] F.Quotient)
    (y : congruenceVariety F) :
    inducedMapToVariety ψ y = ⟨inducedMap ψ y, theorem_3_15_part2 ψ y⟩ := by
  rfl

/-- The underlying point in `ℝⁿ` of `inducedMapToVariety ψ y` is `inducedMap ψ y`. -/
@[simp]
theorem coe_inducedMapToVariety (ψ : E.Quotient →ₐ[Trop] F.Quotient)
    (y : congruenceVariety F) :
    (inducedMapToVariety ψ y : Fin n → ℝ) = inducedMap ψ y := by
  rfl

/-- Quotient-level version of Theorem 3.15(1): for any `q ∈ E.Quotient` and `y ∈ V(F)`,
evaluating `q` at `θ(y) ∈ V(E)` equals evaluating `ψ q` at `y ∈ V(F)`. -/
theorem quotientEvalReal_inducedMapToVariety (ψ : E.Quotient →ₐ[Trop] F.Quotient)
    (q : E.Quotient) (y : congruenceVariety F) :
    Tropical.RatFunc.quotientEvalReal (inducedMapToVariety ψ y).2 q =
      Tropical.RatFunc.quotientEvalReal y.2 (ψ q) := by
  have hsurjE : Function.Surjective (E.mkₐ Trop) := E.mkₐ_surjective
  obtain ⟨f, rfl⟩ := hsurjE q
  rw [theorem_3_15_part1 ψ f y]
  exact quotientEvalReal_mkₐ (theorem_3_15_part2 ψ y) f

/-- **Theorem 3.15, part (3)** (`thm1`, `main.tex:562`): the induced map `θ : V(F) → ℝⁿ` is
continuous. -/
theorem theorem_3_15_part3 (ψ : E.Quotient →ₐ[Trop] F.Quotient) :
    Continuous (inducedMap ψ) := by
  by_cases hW : (congruenceVariety F).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hW
    refine continuous_pi fun i ↦ ?_
    have hsurjF : Function.Surjective (F.mkₐ Trop) := F.mkₐ_surjective
    obtain ⟨g, hg⟩ := hsurjF (ψ (E.mkₐ Trop (Tropical.RatFunc.X i)))
    have hgne : g ≠ 0 := by
      intro h0
      have hev : Tropical.RatFunc.quotientEvalReal hy₀ (F.mkₐ Trop g) = 0 := by
        rw [quotientEvalReal_mkₐ, h0, map_zero]
      have hne := inducedMapTrop_ne_zero ψ ⟨y₀, hy₀⟩ i
      rw [inducedMapTrop_apply, ← hg] at hne
      exact hne hev
    have hfun : (fun y : congruenceVariety F ↦ inducedMap ψ y i) =
        fun y : congruenceVariety F ↦ Tropical.RatFunc.evalToReal g y.1 := by
      funext y
      rw [inducedMap, inducedMapTrop_apply, ← hg,
        quotientEvalReal_mkₐ y.2 g, Tropical.RatFunc.evalToReal_def]
    rw [hfun]
    exact (Tropical.RatFunc.continuous_evalToReal hgne).comp continuous_subtype_val
  · have : IsEmpty (congruenceVariety F) :=
      ⟨fun y ↦ hW ⟨y.1, y.2⟩⟩
    exact continuous_of_discreteTopology

/-- Continuity of the corestricted induced map `inducedMapToVariety ψ : V(F) → V(E)`. -/
theorem continuous_inducedMapToVariety (ψ : E.Quotient →ₐ[Trop] F.Quotient) :
    Continuous (inducedMapToVariety ψ) :=
  (theorem_3_15_part3 ψ).subtype_mk (theorem_3_15_part2 ψ)

/-- **Theorem 3.15, part (4)** (`thm1`, `main.tex:564`): if `ψ` is surjective, then `θ : V(F) → ℝⁿ`
is a closed embedding. -/
theorem theorem_3_15_part4 (ψ : E.Quotient →ₐ[Trop] F.Quotient)
    (hsurj : Function.Surjective ψ) :
    Topology.IsClosedEmbedding (inducedMap ψ) := by
  by_cases hW : (congruenceVariety F).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hW
    have hsurjE : Function.Surjective (E.mkₐ Trop) := E.mkₐ_surjective
    have hlift : ∀ j : Fin m, ∃ f : TropRatFunc n,
        f ≠ 0 ∧ ψ (E.mkₐ Trop f) = F.mkₐ Trop (Tropical.RatFunc.X j) := fun j ↦ by
      obtain ⟨q, hq⟩ := hsurj (F.mkₐ Trop (Tropical.RatFunc.X j))
      obtain ⟨f, rfl⟩ := hsurjE q
      refine ⟨f, ?_, hq⟩
      intro hf0
      have hev := theorem_3_15_part1 ψ f ⟨y₀, hy₀⟩
      rw [hq, quotientEvalReal_mkₐ hy₀, Tropical.RatFunc.evalReal_X, hf0, map_zero] at hev
      exact MaxTropical.trop_coe_ne_zero (y₀ j) hev
    choose f hfne hfeq using hlift
    let g : (Fin n → ℝ) → (Fin m → ℝ) := fun x j ↦ Tropical.RatFunc.evalToReal (f j) x
    have hg_cont : Continuous g :=
      continuous_pi fun j ↦ Tropical.RatFunc.continuous_evalToReal (hfne j)
    have hleft : ∀ y : congruenceVariety F, g (inducedMap ψ y) = y.1 := fun y ↦ by
      funext j
      change Tropical.RatFunc.evalToReal (f j) (inducedMap ψ y) = y.1 j
      rw [Tropical.RatFunc.evalToReal_def, ← theorem_3_15_part1 ψ (f j) y, hfeq j,
        quotientEvalReal_mkₐ y.2, Tropical.RatFunc.evalReal_X]
      simp
    have hinj : Function.Injective (inducedMap ψ) := by
      intro x y hxy
      apply Subtype.ext
      rw [← hleft x, ← hleft y, hxy]
    have hclosed : IsClosedMap (inducedMap ψ) := by
      intro S hS
      have hS_val : IsClosed (Subtype.val '' S : Set (Fin m → ℝ)) :=
        (Tropical.RatFunc.isClosed_congruenceVariety F).isClosedEmbedding_subtypeVal.isClosedMap
          S hS
      rw [← isSeqClosed_iff_isClosed]
      intro u z hu hlim
      choose v hv hv_eq using hu
      have hlim_v : Tendsto (fun k ↦ (v k : Fin m → ℝ)) atTop (𝓝 (g z)) := by
        have hcomp : Tendsto (fun k ↦ g (u k)) atTop (𝓝 (g z)) :=
          (hg_cont.tendsto z).comp hlim
        have heq_fn : (fun k ↦ g (u k)) = fun k ↦ (v k : Fin m → ℝ) := by
          funext k
          rw [← hv_eq k, hleft (v k)]
        rwa [heq_fn] at hcomp
      have hgz_mem : g z ∈ (Subtype.val '' S : Set (Fin m → ℝ)) :=
        hS_val.isSeqClosed (fun k ↦ ⟨v k, hv k, rfl⟩) hlim_v
      obtain ⟨y, hyS, hy_eq⟩ := hgz_mem
      have hlim_sub : Tendsto v atTop (𝓝 y) := by
        rw [tendsto_subtype_rng]
        rw [hy_eq]
        exact hlim_v
      have hlim_u : Tendsto u atTop (𝓝 (inducedMap ψ y)) := by
        have h := ((theorem_3_15_part3 ψ).tendsto y).comp hlim_sub
        have heq_u : inducedMap ψ ∘ v = u := funext hv_eq
        rwa [heq_u] at h
      have hz_eq : z = inducedMap ψ y := tendsto_nhds_unique hlim hlim_u
      exact ⟨y, hyS, hz_eq.symm⟩
    exact Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      (theorem_3_15_part3 ψ) hinj hclosed
  · have : IsEmpty (congruenceVariety F) := ⟨fun y ↦ hW ⟨y.1, y.2⟩⟩
    exact Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      (theorem_3_15_part3 ψ) (fun x ↦ isEmptyElim x) (fun S _ ↦ by
        have hS_empty : S = ∅ := Set.eq_empty_of_isEmpty S
        rw [hS_empty, Set.image_empty]
        exact isClosed_empty)

/-- Closed-embedding property for `inducedMapToVariety ψ : V(F) → V(E)` when `ψ` is surjective. -/
theorem isClosedEmbedding_inducedMapToVariety (ψ : E.Quotient →ₐ[Trop] F.Quotient)
    (hsurj : Function.Surjective ψ) :
    Topology.IsClosedEmbedding (inducedMapToVariety ψ) := by
  have hce := theorem_3_15_part4 ψ hsurj
  have hval := (Tropical.RatFunc.isClosed_congruenceVariety E).isClosedEmbedding_subtypeVal
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_inducedMapToVariety ψ) ?_ ?_
  · intro x y hxy
    exact hce.injective (congrArg Subtype.val hxy)
  · intro S hS
    rw [hval.isClosed_iff_image_isClosed, ← Set.image_comp]
    exact hce.isClosedMap S hS

private lemma exists_quotientEvalReal_ne_of_ne
    (hF : F = vanishingCon (congruenceVariety F)) {a b : F.Quotient} (hab : a ≠ b) :
    ∃ y : congruenceVariety F,
      Tropical.RatFunc.quotientEvalReal y.2 a ≠ Tropical.RatFunc.quotientEvalReal y.2 b := by
  have hsurjF : Function.Surjective (F.mkₐ Trop) := F.mkₐ_surjective
  obtain ⟨g₁, rfl⟩ := hsurjF a
  obtain ⟨g₂, rfl⟩ := hsurjF b
  by_contra h
  push Not at h
  apply hab
  refine Quotient.sound' (?_ : F g₁ g₂)
  rw [hF, Tropical.RatFunc.vanishingCon_apply]
  intro y hy
  have h' := h ⟨y, hy⟩
  simpa only [quotientEvalReal_mkₐ] using h'

/-- **Theorem 3.15, part (5)** (`thm1`, `main.tex:566`): if `ψ` is injective, `F = E(W)`, and
`Im(θ)` is closed in `ℝⁿ`, then `V(E) ⊆ Im(θ)`. -/
theorem theorem_3_15_part5 (ψ : E.Quotient →ₐ[Trop] F.Quotient)
    (hinj : Function.Injective ψ)
    (hF : F = vanishingCon (congruenceVariety F))
    (hclosed : IsClosed (Set.range (inducedMap ψ))) :
    congruenceVariety E ⊆ Set.range (inducedMap ψ) := by
  by_cases hW : (congruenceVariety F).Nonempty
  · intro x hx
    by_contra hx_not_mem
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl x hx_not_mem
    have hdist : ∀ y : congruenceVariety F, ε ≤ dist (inducedMap ψ y) x := fun y ↦ by
      by_contra hlt
      push Not at hlt
      exact hball (Metric.mem_ball.mpr hlt) ⟨y, rfl⟩
    let f : TropRatFunc n := Tropical.RatFunc.tropBump x ε
    let c : TropRatFunc n :=
      Tropical.RatFunc.C (Fin n) (MaxTropical.trop ((-ε : ℝ) : WithBot ℝ))
    have hEq_on_W : ∀ y : congruenceVariety F,
        Tropical.RatFunc.quotientEvalReal y.2 (ψ (E.mkₐ Trop f)) =
          Tropical.RatFunc.quotientEvalReal y.2 (ψ (E.mkₐ Trop c)) := fun y ↦ by
      rw [theorem_3_15_part1 ψ f y, theorem_3_15_part1 ψ c y, Tropical.RatFunc.evalReal_C,
        ← Tropical.RatFunc.trop_evalToReal_of_ne_zero (Tropical.RatFunc.tropBump_ne_zero x ε),
        Tropical.RatFunc.evalToReal_tropBump_eq_neg_of_dist_ge x (hdist y)]
    have hψ_eq : ψ (E.mkₐ Trop f) = ψ (E.mkₐ Trop c) := by
      by_contra hne
      obtain ⟨y, hy⟩ := exists_quotientEvalReal_ne_of_ne hF hne
      exact hy (hEq_on_W y)
    have hE_rel : E f c := E.eq.mp (hinj hψ_eq)
    have hev_x : Tropical.RatFunc.evalReal x f = Tropical.RatFunc.evalReal x c :=
      (Tropical.RatFunc.mem_congruenceVariety_iff.mp hx) hE_rel
    have hreal_x : Tropical.RatFunc.evalToReal f x = Tropical.RatFunc.evalToReal c x := by
      rw [Tropical.RatFunc.evalToReal_def, Tropical.RatFunc.evalToReal_def, hev_x]
    rw [Tropical.RatFunc.evalToReal_tropBump_self_of_pos x hε,
      Tropical.RatFunc.evalToReal_C_trop (-ε) x] at hreal_x
    linarith
  · have hW_empty : congruenceVariety F = ∅ := Set.not_nonempty_iff_eq_empty.mp hW
    have hF_top : F = ⊤ := by
      rw [hF, hW_empty]
      ext g₁ g₂
      simp [Tropical.RatFunc.vanishingCon_apply]
    have hsurjF : Function.Surjective (F.mkₐ Trop) := F.mkₐ_surjective
    have hF_sub : ∀ a b : F.Quotient, a = b := fun a b ↦ by
      obtain ⟨g₁, rfl⟩ := hsurjF a
      obtain ⟨g₂, rfl⟩ := hsurjF b
      exact Quotient.sound' (hF_top.symm ▸ trivial)
    have hE_not_nontriv : ¬ Nontrivial E.Quotient := by
      rintro ⟨a, b, hab⟩
      exact hab (hinj (hF_sub (ψ a) (ψ b)))
    have hV_empty : congruenceVariety E = ∅ := by
      apply lemma_3_7 E
      intro hsf
      have hsf' := (isSemifieldOverTrop_iff E.Quotient).mp hsf
      exact hE_not_nontriv ((Tropical.RatFunc.isSemifieldRing_iff E.Quotient).mp hsf'.1).1
    rw [hV_empty]
    exact Set.empty_subset _

/-- The homeomorphism `V(F) ≃ₜ V(E)` induced by a bijective `Trop`-algebra homomorphism
`ψ : E.Quotient →ₐ[Trop] F.Quotient` when `F = vanishingCon (congruenceVariety F)`
(Theorem 3.15, part (6), `main.tex:568`). -/
noncomputable def inducedHomeomorphOfBijective (ψ : E.Quotient →ₐ[Trop] F.Quotient)
    (hbij : Function.Bijective ψ)
    (hF : F = vanishingCon (congruenceVariety F)) :
    congruenceVariety F ≃ₜ congruenceVariety E := by
  have hce := isClosedEmbedding_inducedMapToVariety ψ hbij.2
  have hsurj : Function.Surjective (inducedMapToVariety ψ) := by
    intro ⟨x, hx⟩
    have hsub := theorem_3_15_part5 ψ hbij.1 hF (theorem_3_15_part4 ψ hbij.2).isClosed_range
    obtain ⟨y, hy⟩ := hsub hx
    exact ⟨y, Subtype.ext hy⟩
  exact hce.isEmbedding.toHomeomorphOfSurjective hsurj

/-- The underlying function of `inducedHomeomorphOfBijective` is `inducedMapToVariety ψ`. -/
@[simp]
theorem coe_inducedHomeomorphOfBijective (ψ : E.Quotient →ₐ[Trop] F.Quotient)
    (hbij : Function.Bijective ψ)
    (hF : F = vanishingCon (congruenceVariety F)) :
    (inducedHomeomorphOfBijective ψ hbij hF : congruenceVariety F → congruenceVariety E) =
      inducedMapToVariety ψ := by
  rfl

/-- Pointwise evaluation of `inducedHomeomorphOfBijective`. -/
@[simp]
theorem inducedHomeomorphOfBijective_apply (ψ : E.Quotient →ₐ[Trop] F.Quotient)
    (hbij : Function.Bijective ψ)
    (hF : F = vanishingCon (congruenceVariety F))
    (y : congruenceVariety F) :
    inducedHomeomorphOfBijective ψ hbij hF y = inducedMapToVariety ψ y := by
  rfl

/-- **Theorem 3.15, part (6)** (`thm1`, `main.tex:568`): if `ψ` is bijective and `F = E(W)`, then
`V(F)` and `V(E)` are homeomorphic via `inducedMapToVariety ψ`. -/
theorem theorem_3_15_part6 (ψ : E.Quotient →ₐ[Trop] F.Quotient)
    (hbij : Function.Bijective ψ)
    (hF : F = vanishingCon (congruenceVariety F)) :
    ∃ h : congruenceVariety F ≃ₜ congruenceVariety E,
      (h : congruenceVariety F → congruenceVariety E) = inducedMapToVariety ψ :=
  ⟨inducedHomeomorphOfBijective ψ hbij hF, rfl⟩

/-- **Theorem 3.15** (`thm1`, `main.tex:551-648`): complete bundled statement of parts (1)–(6) for
the map induced by a `Trop`-algebra homomorphism `ψ : E.Quotient →ₐ[Trop] F.Quotient`. -/
theorem theorem_3_15 (ψ : E.Quotient →ₐ[Trop] F.Quotient) :
    (∀ (f : TropRatFunc n) (y : congruenceVariety F),
        Tropical.RatFunc.quotientEvalReal y.2 (ψ (E.mkₐ Trop f)) =
          Tropical.RatFunc.evalReal (inducedMap ψ y) f) ∧
      Set.range (inducedMap ψ) ⊆ congruenceVariety E ∧
      Continuous (inducedMap ψ) ∧
      (Function.Surjective ψ → Topology.IsClosedEmbedding (inducedMap ψ)) ∧
      (Function.Injective ψ → F = vanishingCon (congruenceVariety F) →
        IsClosed (Set.range (inducedMap ψ)) →
        congruenceVariety E ⊆ Set.range (inducedMap ψ)) ∧
      (Function.Bijective ψ → F = vanishingCon (congruenceVariety F) →
        ∃ h : congruenceVariety F ≃ₜ congruenceVariety E,
          (h : congruenceVariety F → congruenceVariety E) = inducedMapToVariety ψ) :=
  ⟨theorem_3_15_part1 ψ, range_inducedMap_subset ψ, theorem_3_15_part3 ψ,
    theorem_3_15_part4 ψ, theorem_3_15_part5 ψ, theorem_3_15_part6 ψ⟩

/-! ### Corollary 3.16 (`main.tex:652-662`) -/

/-- **Corollary 3.16** (`main.tex:652-662`): if `ψ : E.Quotient →ₐ[Trop] F.Quotient` is injective
and `F = E(V(F))`, then `E = E(V(E))`. -/
theorem cor_3_16 (ψ : E.Quotient →ₐ[Trop] F.Quotient)
    (hinj : Function.Injective ψ)
    (hF : F = vanishingCon (congruenceVariety F)) :
    E = vanishingCon (congruenceVariety E) := by
  refine le_antisymm (Tropical.RatFunc.le_vanishingCon_congruenceVariety E) ?_
  intro f g hfg
  rw [Tropical.RatFunc.vanishingCon_apply] at hfg
  have hψ_eq : ψ (E.mkₐ Trop f) = ψ (E.mkₐ Trop g) := by
    by_contra hne
    obtain ⟨y, hy⟩ := exists_quotientEvalReal_ne_of_ne hF hne
    rw [theorem_3_15_part1 ψ f y, theorem_3_15_part1 ψ g y] at hy
    exact hy (hfg (inducedMap ψ y) (theorem_3_15_part2 ψ y))
  exact E.eq.mp (hinj hψ_eq)

/-- Isomorphism form of **Corollary 3.16** (`main.tex:654`): if `E.Quotient` and `F.Quotient`
are isomorphic `Trop`-algebras, then `E = E(V(E))` if and only if `F = E(V(F))`. -/
theorem cor_3_16_equiv (e : E.Quotient ≃ₐ[Trop] F.Quotient) :
    E = vanishingCon (congruenceVariety E) ↔ F = vanishingCon (congruenceVariety F) :=
  ⟨fun hE ↦ cor_3_16 e.symm.toAlgHom e.symm.injective hE,
   fun hF ↦ cor_3_16 e.toAlgHom e.injective hF⟩

end InducedMap

/-! ### Corollary 3.17 (`cor1`, `main.tex:664-708`) -/

section SupremaAndInfima

/-- Coercion from the tropical semifield `Trop = MaxTropical (WithBot ℝ)` into `EReal`, sending
`0` (`-∞`) to `⊥` and `trop r` to `(r : EReal)`. -/
noncomputable def tropToEReal (a : Trop) : EReal :=
  match MaxTropical.untrop a with
  | ⊥ => ⊥
  | (r : ℝ) => (r : EReal)

/-- Definitional unfolding of `tropToEReal`. -/
theorem tropToEReal_def (a : Trop) :
    tropToEReal a = match MaxTropical.untrop a with
      | ⊥ => ⊥
      | (r : ℝ) => (r : EReal) := by
  rfl

/-- `tropToEReal` maps tropical zero (`-∞`) to `⊥`. -/
@[simp]
theorem tropToEReal_zero : tropToEReal 0 = ⊥ := by
  rfl

/-- `tropToEReal` maps tropical one (`0 ∈ ℝ`) to `0 : EReal`. -/
@[simp]
theorem tropToEReal_one : tropToEReal 1 = 0 := by
  rfl

/-- `tropToEReal` maps a finite tropical scalar `trop r` to `(r : EReal)`. -/
@[simp]
theorem tropToEReal_trop_coe (r : ℝ) :
    tropToEReal (MaxTropical.trop (r : WithBot ℝ)) = (r : EReal) := by
  rfl

/-- For a nonzero `a : Trop`, `tropToEReal a⁻¹ = -tropToEReal a`. -/
theorem tropToEReal_inv_of_ne_zero {a : Trop} (ha : a ≠ 0) :
    tropToEReal a⁻¹ = -tropToEReal a := by
  cases h : MaxTropical.untrop a with
  | bot =>
    exact (ha (MaxTropical.untrop_injective h)).elim
  | coe r =>
    have ha_eq : a = MaxTropical.trop (r : WithBot ℝ) := by
      rw [← h, MaxTropical.trop_untrop]
    rw [ha_eq]
    have hmul :
        MaxTropical.trop (r : WithBot ℝ) * MaxTropical.trop ((-r : ℝ) : WithBot ℝ) = 1 := by
      apply MaxTropical.untrop_injective
      change (r : WithBot ℝ) + ((-r : ℝ) : WithBot ℝ) = (0 : WithBot ℝ)
      rw [← WithBot.coe_add, add_neg_cancel]
      rfl
    have hinv : (MaxTropical.trop (r : WithBot ℝ))⁻¹ = MaxTropical.trop ((-r : ℝ) : WithBot ℝ) :=
      inv_eq_of_mul_eq_one_right hmul
    rw [hinv, tropToEReal_trop_coe, tropToEReal_trop_coe, EReal.coe_neg]

private lemma tropToEReal_add_ne_right_iff (a : Trop) (b : ℝ) :
    a + MaxTropical.trop (b : WithBot ℝ) ≠ MaxTropical.trop (b : WithBot ℝ) ↔
      (b : EReal) < tropToEReal a := by
  cases h : MaxTropical.untrop a with
  | bot =>
    have ha : a = 0 := MaxTropical.untrop_injective h
    rw [ha, zero_add, tropToEReal_zero]
    simp
  | coe r =>
    have ha : a = MaxTropical.trop (r : WithBot ℝ) := by
      rw [← h, MaxTropical.trop_untrop]
    rw [ha, tropToEReal_trop_coe, EReal.coe_lt_coe_iff]
    have hsum :
        MaxTropical.trop (r : WithBot ℝ) + MaxTropical.trop (b : WithBot ℝ) =
          MaxTropical.trop ((max r b : ℝ) : WithBot ℝ) := by
      apply MaxTropical.untrop_injective
      change max (r : WithBot ℝ) (b : WithBot ℝ) = ((max r b : ℝ) : WithBot ℝ)
      exact (WithBot.coe_max r b).symm
    rw [hsum]
    constructor
    · intro hne
      by_contra hle
      push Not at hle
      apply hne
      rw [max_eq_right hle]
    · intro hlt heq
      have hmax : max r b = b := WithBot.coe_injective (MaxTropical.trop_injective heq)
      have hle : r ≤ b := max_eq_right_iff.mp hmax
      linarith

/-- Evaluation of a quotient class `q : E.Quotient` at a point `x : congruenceVariety E` with
values in `EReal`. -/
noncomputable def quotientEvalEReal {n : ℕ} {E : RingCon (TropRatFunc n)}
    (x : congruenceVariety E) (q : E.Quotient) : EReal :=
  tropToEReal (Tropical.RatFunc.quotientEvalReal x.2 q)

/-- Definitional unfolding of `quotientEvalEReal`. -/
theorem quotientEvalEReal_def {n : ℕ} {E : RingCon (TropRatFunc n)}
    (x : congruenceVariety E) (q : E.Quotient) :
    quotientEvalEReal x q = tropToEReal (Tropical.RatFunc.quotientEvalReal x.2 q) := by
  rfl

/-- Evaluating `quotientEvalEReal` on a quotient class `E.mkₐ Trop f` agrees with
`tropToEReal (evalReal x.1 f)`. -/
theorem quotientEvalEReal_mk {n : ℕ} {E : RingCon (TropRatFunc n)}
    (x : congruenceVariety E) (f : TropRatFunc n) :
    quotientEvalEReal x (E.mkₐ Trop f) = tropToEReal (Tropical.RatFunc.evalReal x.1 f) := by
  rw [quotientEvalEReal_def, quotientEvalReal_mkₐ]

/-- Compatibility of `quotientEvalEReal` with `inducedMapToVariety`. -/
theorem quotientEvalEReal_inducedMapToVariety {n m : ℕ}
    {E : RingCon (TropRatFunc n)} {F : RingCon (TropRatFunc m)}
    (ψ : E.Quotient →ₐ[Trop] F.Quotient) (y : congruenceVariety F) (q : E.Quotient) :
    quotientEvalEReal (inducedMapToVariety ψ y) q = quotientEvalEReal y (ψ q) := by
  rw [quotientEvalEReal_def, quotientEvalEReal_def, quotientEvalReal_inducedMapToVariety]

variable {n m : ℕ} {E : RingCon (TropRatFunc n)} {F : RingCon (TropRatFunc m)}

/-- **Corollary 3.17, part (1)** (`cor1`, `main.tex:668`): the supremum of `ψ q` on `V(F)` is at
most the supremum of `q` on `V(E)`. -/
theorem cor_3_17_sup_le (ψ : E.Quotient →ₐ[Trop] F.Quotient) (q : E.Quotient) :
    sSup (Set.range (fun y : congruenceVariety F ↦ quotientEvalEReal y (ψ q))) ≤
      sSup (Set.range (fun x : congruenceVariety E ↦ quotientEvalEReal x q)) := by
  apply sSup_le_sSup
  rintro _ ⟨y, rfl⟩
  exact ⟨inducedMapToVariety ψ y, quotientEvalEReal_inducedMapToVariety ψ y q⟩

/-- **Corollary 3.17, part (2)** (`cor1`, `main.tex:670`): the infimum of `q` on `V(E)` is at most
the infimum of `ψ q` on `V(F)`. -/
theorem cor_3_17_inf_le (ψ : E.Quotient →ₐ[Trop] F.Quotient) (q : E.Quotient) :
    sInf (Set.range (fun x : congruenceVariety E ↦ quotientEvalEReal x q)) ≤
      sInf (Set.range (fun y : congruenceVariety F ↦ quotientEvalEReal y (ψ q))) := by
  apply sInf_le_sInf
  rintro _ ⟨y, rfl⟩
  exact ⟨inducedMapToVariety ψ y, quotientEvalEReal_inducedMapToVariety ψ y q⟩

private lemma cor_3_17_sup_eq (ψ : E.Quotient →ₐ[Trop] F.Quotient)
    (hinj : Function.Injective ψ)
    (hF : F = vanishingCon (congruenceVariety F))
    (q : E.Quotient) :
    sSup (Set.range (fun x : congruenceVariety E ↦ quotientEvalEReal x q)) =
      sSup (Set.range (fun y : congruenceVariety F ↦ quotientEvalEReal y (ψ q))) := by
  refine le_antisymm ?_ (cor_3_17_sup_le ψ q)
  by_contra hlt
  push Not at hlt
  obtain ⟨b, hW_lt, hlt_V⟩ := EReal.exists_between_coe_real hlt
  rw [lt_sSup_iff] at hlt_V
  obtain ⟨_, ⟨x, rfl⟩, hb_lt_x⟩ := hlt_V
  let cb : Trop := MaxTropical.trop (b : WithBot ℝ)
  have hq_ne : q + algebraMap Trop E.Quotient cb ≠ algebraMap Trop E.Quotient cb := by
    intro heq
    have hev := congrArg (Tropical.RatFunc.quotientEvalReal x.2) heq
    rw [map_add, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at hev
    exact (tropToEReal_add_ne_right_iff _ b).mpr hb_lt_x hev
  have hψ_ne : ψ (q + algebraMap Trop E.Quotient cb) ≠ ψ (algebraMap Trop E.Quotient cb) :=
    fun h ↦ hq_ne (hinj h)
  obtain ⟨y, hy⟩ := exists_quotientEvalReal_ne_of_ne hF hψ_ne
  rw [map_add, AlgHom.commutes, map_add, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply] at hy
  have hb_lt_y : (b : EReal) < quotientEvalEReal y (ψ q) :=
    (tropToEReal_add_ne_right_iff _ b).mp hy
  have hy_le : quotientEvalEReal y (ψ q) ≤
      sSup (Set.range (fun y : congruenceVariety F ↦ quotientEvalEReal y (ψ q))) :=
    le_sSup ⟨y, rfl⟩
  exact not_lt_of_ge hy_le (lt_trans hW_lt hb_lt_y)

private lemma sInf_range_eq_neg_sSup_range {α : Type*} (g : α → EReal) :
    sInf (Set.range g) = -sSup (Set.range (fun a ↦ -g a)) := by
  apply le_antisymm
  · rw [EReal.le_neg]
    refine sSup_le ?_
    rintro _ ⟨a, rfl⟩
    rw [EReal.neg_le_neg_iff]
    exact sInf_le ⟨a, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨a, rfl⟩
    rw [EReal.neg_le]
    exact le_sSup ⟨a, rfl⟩

/-- **Corollary 3.17, equality part** (`cor1`, `main.tex:672`): if `V(F)` is nonempty, `ψ` is
injective, and `F = E(V(F))`, then both the supremum and infimum of `q` over `V(E)` equal those
of `ψ q` over `V(F)`. -/
theorem cor_3_17_eq (ψ : E.Quotient →ₐ[Trop] F.Quotient)
    (hW : (congruenceVariety F).Nonempty)
    (hinj : Function.Injective ψ)
    (hF : F = vanishingCon (congruenceVariety F))
    (q : E.Quotient) :
    sSup (Set.range (fun x : congruenceVariety E ↦ quotientEvalEReal x q)) =
        sSup (Set.range (fun y : congruenceVariety F ↦ quotientEvalEReal y (ψ q))) ∧
      sInf (Set.range (fun x : congruenceVariety E ↦ quotientEvalEReal x q)) =
        sInf (Set.range (fun y : congruenceVariety F ↦ quotientEvalEReal y (ψ q))) := by
  refine ⟨cor_3_17_sup_eq ψ hinj hF q, ?_⟩
  have hsurjE : Function.Surjective (E.mkₐ Trop) := E.mkₐ_surjective
  obtain ⟨f, rfl⟩ := hsurjE q
  by_cases hf : f = 0
  · subst hf
    obtain ⟨y₀, hy₀⟩ := hW
    have hV_bot :
        Set.range (fun x : congruenceVariety E ↦ quotientEvalEReal x (E.mkₐ Trop 0)) = {⊥} := by
      ext z
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl⟩
        simp [quotientEvalEReal_def]
      · rintro rfl
        exact ⟨inducedMapToVariety ψ ⟨y₀, hy₀⟩, by simp [quotientEvalEReal_def]⟩
    have hW_bot :
        Set.range (fun y : congruenceVariety F ↦ quotientEvalEReal y (ψ (E.mkₐ Trop 0))) = {⊥} := by
      ext z
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, rfl⟩
        simp [quotientEvalEReal_def]
      · rintro rfl
        exact ⟨⟨y₀, hy₀⟩, by simp [quotientEvalEReal_def]⟩
    rw [hV_bot, hW_bot]
  · have hsup_inv := cor_3_17_sup_eq ψ hinj hF (E.mkₐ Trop f⁻¹)
    rw [sInf_range_eq_neg_sSup_range, sInf_range_eq_neg_sSup_range]
    congr 1
    have hneg_V :
        (fun x : congruenceVariety E ↦ -quotientEvalEReal x (E.mkₐ Trop f)) =
          fun x : congruenceVariety E ↦ quotientEvalEReal x (E.mkₐ Trop f⁻¹) := by
      funext x
      rw [quotientEvalEReal_mk, quotientEvalEReal_mk, Tropical.RatFunc.evalReal_inv,
        tropToEReal_inv_of_ne_zero (Tropical.RatFunc.evalReal_ne_zero_of_ne_zero hf x.1)]
    have hneg_W :
        (fun y : congruenceVariety F ↦ -quotientEvalEReal y (ψ (E.mkₐ Trop f))) =
          fun y : congruenceVariety F ↦ quotientEvalEReal y (ψ (E.mkₐ Trop f⁻¹)) := by
      funext y
      rw [← quotientEvalEReal_inducedMapToVariety ψ y (E.mkₐ Trop f),
        ← quotientEvalEReal_inducedMapToVariety ψ y (E.mkₐ Trop f⁻¹),
        quotientEvalEReal_mk, quotientEvalEReal_mk, Tropical.RatFunc.evalReal_inv,
        tropToEReal_inv_of_ne_zero (Tropical.RatFunc.evalReal_ne_zero_of_ne_zero hf _)]
    rw [hneg_V, hneg_W]
    exact hsup_inv

/-- **Corollary 3.17** (`cor1`, `main.tex:664-708`): bundled inequalities and equalities for
suprema and infima of evaluated quotient classes under `ψ`. -/
theorem cor_3_17 (ψ : E.Quotient →ₐ[Trop] F.Quotient) (q : E.Quotient) :
    sSup (Set.range (fun y : congruenceVariety F ↦ quotientEvalEReal y (ψ q))) ≤
        sSup (Set.range (fun x : congruenceVariety E ↦ quotientEvalEReal x q)) ∧
      sInf (Set.range (fun x : congruenceVariety E ↦ quotientEvalEReal x q)) ≤
        sInf (Set.range (fun y : congruenceVariety F ↦ quotientEvalEReal y (ψ q))) ∧
      ((congruenceVariety F).Nonempty → Function.Injective ψ →
        F = vanishingCon (congruenceVariety F) →
        sSup (Set.range (fun x : congruenceVariety E ↦ quotientEvalEReal x q)) =
          sSup (Set.range (fun y : congruenceVariety F ↦ quotientEvalEReal y (ψ q))) ∧
        sInf (Set.range (fun x : congruenceVariety E ↦ quotientEvalEReal x q)) =
          sInf (Set.range (fun y : congruenceVariety F ↦ quotientEvalEReal y (ψ q)))) :=
  ⟨cor_3_17_sup_le ψ q, cor_3_17_inf_le ψ q, fun hW hinj hF ↦ cor_3_17_eq ψ hW hinj hF q⟩

end SupremaAndInfima

/-! ### Lemma 3.19 (`lemma5`, `main.tex:806-840`) and Corollary 3.20 (`cor2`, `main.tex:842-849`) -/

section FunctorialityAndIsomorphisms

/-- **Lemma 3.19, part (1)** (`lemma5`, `main.tex:822`): contravariant functoriality of the
induced map on congruence varieties, `θ_{φ ∘ ψ} = θ_ψ ∘ θ_φ`. -/
theorem lemma_3_19_part1 {n m l : ℕ}
    {E : RingCon (TropRatFunc n)} {F : RingCon (TropRatFunc m)} {G : RingCon (TropRatFunc l)}
    (ψ : E.Quotient →ₐ[Trop] F.Quotient)
    (φ : F.Quotient →ₐ[Trop] G.Quotient) :
    inducedMapToVariety (φ.comp ψ) = inducedMapToVariety ψ ∘ inducedMapToVariety φ := by
  funext z
  apply Subtype.ext
  funext i
  change inducedMap (φ.comp ψ) z i = inducedMap ψ (inducedMapToVariety φ z) i
  have htrop :
      inducedMapTrop (φ.comp ψ) z i = inducedMapTrop ψ (inducedMapToVariety φ z) i := by
    rw [inducedMapTrop_apply, inducedMapTrop_apply, quotientEvalReal_inducedMapToVariety]
    rfl
  rw [inducedMap_def, inducedMap_def]
  exact congrArg (fun a : Trop ↦ (MaxTropical.untrop a).unbotD 0) htrop

/-- The identity `Trop`-algebra homomorphism induces the identity map on `congruenceVariety E`. -/
theorem inducedMapToVariety_id {n : ℕ} (E : RingCon (TropRatFunc n)) :
    inducedMapToVariety (AlgHom.id Trop E.Quotient) = id := by
  funext x
  apply Subtype.ext
  funext i
  change inducedMap (AlgHom.id Trop E.Quotient) x i = x.1 i
  have htrop :
      inducedMapTrop (AlgHom.id Trop E.Quotient) x i = MaxTropical.trop (x.1 i : WithBot ℝ) := by
    rw [inducedMapTrop_apply, AlgHom.id_apply, quotientEvalReal_mkₐ,
      Tropical.RatFunc.evalReal_X]
  rw [inducedMap_def]
  dsimp only
  rw [htrop]
  rfl

/-- **Lemma 3.19, part (2)** (`lemma5`, `main.tex:824`): if `φ ∘ ψ = id` on `E.Quotient`, then
`θ_{φ ∘ ψ} = id` on `congruenceVariety E`. -/
theorem lemma_3_19_part2 {n m : ℕ}
    {E : RingCon (TropRatFunc n)} {F : RingCon (TropRatFunc m)}
    (ψ : E.Quotient →ₐ[Trop] F.Quotient)
    (φ : F.Quotient →ₐ[Trop] E.Quotient)
    (hcomp : φ.comp ψ = AlgHom.id Trop E.Quotient) :
    inducedMapToVariety (φ.comp ψ) = id := by
  rw [hcomp]
  exact inducedMapToVariety_id E

/-- The homeomorphism `V(F) ≃ₜ V(E)` induced by any `Trop`-algebra isomorphism
`e : E.Quotient ≃ₐ[Trop] F.Quotient`, with inverse induced by `e.symm` (without assuming
`F = vanishingCon (congruenceVariety F)`, `main.tex:842-849`). -/
noncomputable def inducedHomeomorphOfEquiv {n m : ℕ}
    {E : RingCon (TropRatFunc n)} {F : RingCon (TropRatFunc m)}
    (e : E.Quotient ≃ₐ[Trop] F.Quotient) :
    congruenceVariety F ≃ₜ congruenceVariety E where
  toFun := inducedMapToVariety e.toAlgHom
  invFun := inducedMapToVariety e.symm.toAlgHom
  left_inv y := by
    have hcomp : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id Trop F.Quotient := by
      ext q
      exact e.apply_symm_apply q
    have h := lemma_3_19_part1 e.symm.toAlgHom e.toAlgHom
    rw [lemma_3_19_part2 e.symm.toAlgHom e.toAlgHom hcomp] at h
    exact congrFun h.symm y
  right_inv x := by
    have hcomp : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id Trop E.Quotient := by
      ext q
      exact e.symm_apply_apply q
    have h := lemma_3_19_part1 e.toAlgHom e.symm.toAlgHom
    rw [lemma_3_19_part2 e.toAlgHom e.symm.toAlgHom hcomp] at h
    exact congrFun h.symm x
  continuous_toFun := continuous_inducedMapToVariety e.toAlgHom
  continuous_invFun := continuous_inducedMapToVariety e.symm.toAlgHom

/-- The underlying function of `inducedHomeomorphOfEquiv e` is `inducedMapToVariety e.toAlgHom`. -/
@[simp]
theorem coe_inducedHomeomorphOfEquiv {n m : ℕ}
    {E : RingCon (TropRatFunc n)} {F : RingCon (TropRatFunc m)}
    (e : E.Quotient ≃ₐ[Trop] F.Quotient) :
    (inducedHomeomorphOfEquiv e : congruenceVariety F → congruenceVariety E) =
      inducedMapToVariety e.toAlgHom := by
  rfl

/-- The underlying function of `(inducedHomeomorphOfEquiv e).symm` is
`inducedMapToVariety e.symm.toAlgHom`. -/
@[simp]
theorem coe_inducedHomeomorphOfEquiv_symm {n m : ℕ}
    {E : RingCon (TropRatFunc n)} {F : RingCon (TropRatFunc m)}
    (e : E.Quotient ≃ₐ[Trop] F.Quotient) :
    ((inducedHomeomorphOfEquiv e).symm : congruenceVariety E → congruenceVariety F) =
      inducedMapToVariety e.symm.toAlgHom := by
  rfl

/-- **Corollary 3.20** (`cor2`, `main.tex:842-849`): if `e : E.Quotient ≃ₐ[Trop] F.Quotient` is a
`Trop`-algebra isomorphism (without assuming `F = E(V(F))`), then `V(F)` and `V(E)` are
homeomorphic via `inducedMapToVariety e.toAlgHom`. -/
theorem cor_3_20 {n m : ℕ}
    {E : RingCon (TropRatFunc n)} {F : RingCon (TropRatFunc m)}
    (e : E.Quotient ≃ₐ[Trop] F.Quotient) :
    ∃ h : congruenceVariety F ≃ₜ congruenceVariety E,
      (h : congruenceVariety F → congruenceVariety E) = inducedMapToVariety e.toAlgHom :=
  ⟨inducedHomeomorphOfEquiv e, rfl⟩

end FunctorialityAndIsomorphisms

end Papers.arxiv_2305_04204

end

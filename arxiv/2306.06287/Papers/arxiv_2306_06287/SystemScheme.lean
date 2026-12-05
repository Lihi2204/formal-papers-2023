module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guosheng Fu, Stanley Osher, Will Pazner,
   Wuchen Li, "Generalized optimal transport and mean field control problems for
   reaction-diffusion systems with high-order finite element computation", arXiv:2306.06287,
   https://arxiv.org/abs/2306.06287v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06287.SystemPointSpace

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# High-Order Finite Element Saddle-Point Scheme and Duality for System MFC (§3.2, §4)

Quadrature-discretized saddle-point formulations `(SY-scalarh1)` and `(SY-scalarh3)`, nodal
Legendre–Fenchel duality, augmented Lagrangian equivalence, the literal `(SY-scalarh3)` initial
quadrature discrepancy, and the mean field planning specialization `(SY-scalarh3X)` for
multi-species reaction-diffusion mean field control systems from `arXiv:2306.06287v1` (§3.2, §4),
verified under standard Lean axioms.

## Source correspondence & errata

* `arXiv:2306.06287v1`, Section 3.2 (`SY-scalarh1`, `SY-scalarh3`) and Section 4 (`SY-scalarh3X`).
* Erratum (`ams.tex:1759`, `(SY-scalarh3)`): the initial-density boundary term is written with
  the space-time quadrature `\stint{\brrho^0 \cdot \bpphi_h(0,\cdot)}` rather than the spatial
  quadrature `\sint{\brrho^0 \cdot \bpphi_h(0,\cdot)}` used in `(SY-scalarh1)` (`ams.tex:1700`)
  and `(SY-scalarh3X)` (`ams.tex:1941`). Since temporal Gauss–Legendre weights sum to `T`
  (`spaceTimeGLQuad_spaceOnly_eq_mul_T`), the literal expression scales the initial term by `T`,
  agreeing with the repaired formulation at `T = 1`
  (`systemAugSaddleLagLiteral_eq_of_T_eq_one`) but breaking saddle-point equivalence for `T ≠ 1`
  (`exists_counterexample_systemAugSaddleLagLiteral` at `T = 2`).
-/

public section
noncomputable section

namespace Papers.arxiv_2306_06287

open MeasureTheory TopologicalSpace FiniteElement Quadrature Set TauCeti AugmentedLagrangian
open scoped NNReal InnerProductSpace Polynomial

private lemma lsc_add_sys {X : Type*} [TopologicalSpace X] {f g : X → EReal}
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (hfb : ∀ x, f x ≠ ⊥) (hgb : ∀ x, g x ≠ ⊥) : LowerSemicontinuous (fun x ↦ f x + g x) :=
  LowerSemicontinuous.add' hf hg fun x ↦ EReal.continuousAt_add (.inr (hgb x)) (.inl (hfb x))

private lemma conv_epi_add {X : Type*} [AddCommMonoid X] [Module ℝ X] {f g : X → EReal}
    (hfb : ∀ x, f x ≠ ⊥) (hgb : ∀ x, g x ≠ ⊥)
    (hf : Convex ℝ {q : X × ℝ | f q.1 ≤ q.2}) (hg : Convex ℝ {q : X × ℝ | g q.1 ≤ q.2}) :
    Convex ℝ {q : X × ℝ | f q.1 + g q.1 ≤ q.2} := by
  rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ a b ha hb hab
  change f x₁ + g x₁ ≤ (y₁ : EReal) at h₁; change f x₂ + g x₂ ≤ (y₂ : EReal) at h₂
  have hnt : ∀ {h h' : X → EReal} {x : X} {y : ℝ}, (∀ z, h' z ≠ ⊥) → h x + h' x ≤ y → h x ≠ ⊤ :=
    fun hb' hxy ht ↦ not_le.mpr (EReal.coe_lt_top _)
      (by rw [ht, EReal.top_add_of_ne_bot (hb' _)] at hxy; exact hxy)
  have hfx₁ := hnt hgb h₁; have hfx₂ := hnt hgb h₂
  have hgx₁ := hnt hfb (add_comm (f x₁) (g x₁) ▸ h₁)
  have hgx₂ := hnt hfb (add_comm (f x₂) (g x₂) ▸ h₂)
  change f (a • x₁ + b • x₂) + g (a • x₁ + b • x₂) ≤ ((a * y₁ + b * y₂ : ℝ) : EReal)
  refine (add_le_add (le_coe_of_convex_epigraph hf hfx₁ hfx₂ ha hb hab)
    (le_coe_of_convex_epigraph hg hgx₁ hgx₂ ha hb hab)).trans ?_
  rw [← EReal.coe_toReal hfx₁ (hfb _), ← EReal.coe_toReal hgx₁ (hgb _), ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h₁
  rw [← EReal.coe_toReal hfx₂ (hfb _), ← EReal.coe_toReal hgx₂ (hgb _), ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h₂
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]; nlinarith

private lemma conv_epi_prod_add {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℝ H₁]
    [AddCommGroup H₂] [Module ℝ H₂] {f : H₁ → EReal} {g : H₂ → EReal}
    (hfb : ∀ x, f x ≠ ⊥) (hgb : ∀ y, g y ≠ ⊥)
    (hf : Convex ℝ {q : H₁ × ℝ | f q.1 ≤ q.2}) (hg : Convex ℝ {q : H₂ × ℝ | g q.1 ≤ q.2}) :
    Convex ℝ {q : WithLp 2 (H₁ × H₂) × ℝ | f q.1.ofLp.1 + g q.1.ofLp.2 ≤ q.2} :=
  conv_epi_add (fun z : WithLp 2 (H₁ × H₂) ↦ hfb z.ofLp.1)
    (fun z : WithLp 2 (H₁ × H₂) ↦ hgb z.ofLp.2)
    (fun ⟨z₁, y₁⟩ hx ⟨z₂, y₂⟩ hy _ _ ha hb hab ↦ hf (x := (z₁.ofLp.1, y₁)) hx
      (y := (z₂.ofLp.1, y₂)) hy ha hb hab)
    (fun ⟨z₁, y₁⟩ hx ⟨z₂, y₂⟩ hy _ _ ha hb hab ↦ hg (x := (z₁.ofLp.2, y₁)) hx
      (y := (z₂.ofLp.2, y₂)) hy ha hb hab)

/-! ### 3. Quadrature-Discretized Scheme, Augmented Lagrangian & Mean Field Planning -/

/-- Multi-species discrete conforming multiplier space `(V_h^k × [V_h^k]_0^d)^M`. -/
abbrev SystemDiscreteH1 (T : ℝ) (M d N_T N_s k : ℕ)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :=
  PiLp 2 (fun _ : Fin M ↦ ScalarDiscreteH1 T d N_T N_s k hT hNT hNs)

/-- Quadrature-weighted multi-species discrete physical/dual Hilbert space on `q`-point
Gauss–Legendre nodes. -/
abbrev SystemDiscreteDual (T : ℝ) (M R d N_T N_s q : ℕ)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :=
  WithLp 2
    (WeightedPiL2 (spaceTimeGLWeight (d := d) T N_T N_s q)
      (spaceTimeGLWeight_pos (d := d) hT hNT hNs q) (SystemPointSpace M R d) ×
     WeightedPiL2 (spatialGLWeight (d := d) N_s q) (spatialGLWeight_pos (d := d) hNs q)
      (EuclideanSpace ℝ (Fin M)))

/-- Total quadrature-weighted multi-species discrete convex objective `Φ_h(u_h, ρ_{T,h})`. -/
def systemDiscretePhi (T : ℝ) {M R d N_T N_s q : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
    (F G : (Fin M → ℝ) → ℝ) (z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) : EReal :=
  weightedSumEReal _ _ (fun _ ↦ systemH V₁ V₃ V₂ F) (WithLp.fst z) +
  weightedSumEReal _ _ (fun _ ↦ systemTermG G) (WithLp.snd z)

/-- Unapplied definitional unfolding of `systemDiscretePhi`. -/
theorem systemDiscretePhi_def (T : ℝ) {M R d N_T N_s q : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ) (F G : (Fin M → ℝ) → ℝ) :
    systemDiscretePhi T hT hNT hNs (d := d) (q := q) V₁ V₃ V₂ F G =
      fun z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs ↦
        weightedSumEReal _ _ (fun _ ↦ systemH V₁ V₃ V₂ F) (WithLp.fst z) +
        weightedSumEReal _ _ (fun _ ↦ systemTermG G) (WithLp.snd z) := by rfl

@[simp, grind =] theorem systemDiscretePhi_apply (T : ℝ) {M R d N_T N_s q : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
    (F G : (Fin M → ℝ) → ℝ) (z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) :
    systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G z =
      weightedSumEReal _ _ (fun _ ↦ systemH V₁ V₃ V₂ F) (WithLp.fst z) +
      weightedSumEReal _ _ (fun _ ↦ systemTermG G) (WithLp.snd z) := by rfl

/-- Properness of `systemDiscretePhi` when `V₁ i 0, V₃ i 0 ≥ 0` and `V₂ p 0 ≥ 0`. -/
theorem isProper_systemDiscretePhi {T : ℝ} (hT : 0 < T) {M R d N_T N_s q : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) {V₁ V₃ : Fin M → ℝ → ℝ}
    {V₂ : Fin R → (Fin M → ℝ) → ℝ} (F G : (Fin M → ℝ) → ℝ)
    (hV₁ : ∀ i : Fin M, 0 ≤ V₁ i 0) (hV₃ : ∀ i : Fin M, 0 ≤ V₃ i 0)
    (hV₂ : ∀ p : Fin R, 0 ≤ V₂ p 0) :
    IsProper (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G (d := d) (q := q)) := by
  have h1 := isProper_weightedSumEReal (w := spaceTimeGLWeight (d := d) T N_T N_s q)
    (hw := spaceTimeGLWeight_pos hT hNT hNs q) fun _ ↦ isProper_systemH F d hV₁ hV₃ hV₂
  have h2 := isProper_weightedSumEReal (w := spatialGLWeight (d := d) N_s q)
    (hw := spatialGLWeight_pos hNs q) fun _ ↦ isProper_systemTermG G
  obtain ⟨u₀, hu₀⟩ := h1.exists_ne_top; obtain ⟨v₀, hv₀⟩ := h2.exists_ne_top
  exact isProper_iff.mpr ⟨fun _ ↦ EReal.add_ne_bot_iff.mpr ⟨h1.ne_bot _, h2.ne_bot _⟩,
    WithLp.toLp 2 (u₀, v₀), EReal.add_ne_top hu₀ hv₀⟩

/-- Epigraph convexity of `systemDiscretePhi` under concavity of `V₁, V₃, V₂, F` and convexity of
`G`. -/
theorem convex_epigraph_systemDiscretePhi {T : ℝ} (hT : 0 < T) {M R d N_T N_s q : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) {V₁ V₃ : Fin M → ℝ → ℝ}
    {V₂ : Fin R → (Fin M → ℝ) → ℝ} {F G : (Fin M → ℝ) → ℝ}
    (hV₁ : ∀ i : Fin M, ConcaveOn ℝ (Ici (0 : ℝ)) (V₁ i))
    (hV₃ : ∀ i : Fin M, ConcaveOn ℝ (Ici (0 : ℝ)) (V₃ i))
    (hV₂ : ∀ p : Fin R, ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) (V₂ p))
    (hF : ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) F)
    (hV₁_0 : ∀ i : Fin M, 0 ≤ V₁ i 0) (hV₃_0 : ∀ i : Fin M, 0 ≤ V₃ i 0)
    (hV₂_0 : ∀ p : Fin R, 0 ≤ V₂ p 0)
    (hG : ConvexOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) G) :
    Convex ℝ {p : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs × ℝ |
      systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G p.1 ≤ p.2} :=
  conv_epi_prod_add
    (fun u ↦ weightedSumEReal_ne_bot (fun _ ↦ systemH_ne_bot V₁ V₃ V₂ F) u)
    (fun v ↦ weightedSumEReal_ne_bot (fun _ ↦ systemTermG_ne_bot G) v)
    (convex_epigraph_weightedSumEReal (fun _ ↦ isProper_systemH F d hV₁_0 hV₃_0 hV₂_0)
      fun _ ↦ convex_epigraph_systemH hV₁ hV₃ hV₂ hF)
    (convex_epigraph_weightedSumEReal (fun _ ↦ isProper_systemTermG G)
      fun _ ↦ convex_epigraph_systemTermG hG)

/-- Lower semicontinuity of `systemDiscretePhi` when `V₁, V₃, V₂, F, G` are continuous on
`[0, ∞)` / `ℝ_+^M`. -/
theorem lowerSemicontinuous_systemDiscretePhi {T : ℝ} (hT : 0 < T) {M R d N_T N_s q : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) {V₁ V₃ : Fin M → ℝ → ℝ}
    {V₂ : Fin R → (Fin M → ℝ) → ℝ} {F G : (Fin M → ℝ) → ℝ}
    (hV₁_0 : ∀ i : Fin M, 0 ≤ V₁ i 0) (hV₃_0 : ∀ i : Fin M, 0 ≤ V₃ i 0)
    (hV₂_0 : ∀ p : Fin R, 0 ≤ V₂ p 0)
    (hV₁ : ∀ i : Fin M, ContinuousOn (V₁ i) (Ici (0 : ℝ)))
    (hV₃ : ∀ i : Fin M, ContinuousOn (V₃ i) (Ici (0 : ℝ)))
    (hV₂ : ∀ p : Fin R, ContinuousOn (V₂ p) (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)))
    (hF : ContinuousOn F (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)))
    (hG : ContinuousOn G (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ))) :
    LowerSemicontinuous (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G (d := d) (q := q)) :=
  lsc_add_sys
    ((lowerSemicontinuous_weightedSumEReal (fun _ ↦ isProper_systemH F d hV₁_0 hV₃_0 hV₂_0)
      fun _ ↦ lowerSemicontinuous_systemH hV₁ hV₃ hV₂ hF).comp
      (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)))
    ((lowerSemicontinuous_weightedSumEReal (fun _ ↦ isProper_systemTermG G)
      fun _ ↦ lowerSemicontinuous_systemTermG hG).comp
      (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)))
    (fun _ ↦ weightedSumEReal_ne_bot (fun _ ↦ systemH_ne_bot V₁ V₃ V₂ F) _)
    (fun _ ↦ weightedSumEReal_ne_bot (fun _ ↦ systemTermG_ne_bot G) _)

/-- Exact nodal Fenchel conjugate decoupling of `systemDiscretePhi`. -/
theorem fenchelConjugate_systemDiscretePhi {T : ℝ} (hT : 0 < T) {M R d N_T N_s q : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) {V₁ V₃ : Fin M → ℝ → ℝ}
    {V₂ : Fin R → (Fin M → ℝ) → ℝ} (F G : (Fin M → ℝ) → ℝ)
    (hV₁ : ∀ i : Fin M, 0 ≤ V₁ i 0) (hV₃ : ∀ i : Fin M, 0 ≤ V₃ i 0)
    (hV₂ : ∀ p : Fin R, 0 ≤ V₂ p 0)
    (zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) :
    fenchelConjugate (innerₗ _) (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G) zStar =
      (∑ idx : STNodeIdx d N_T N_s q, ((spaceTimeGLWeight T N_T N_s q idx : ℝ) : EReal) *
        fenchelConjugate (innerₗ (SystemPointSpace M R d)) (systemH V₁ V₃ V₂ F)
          ((WithLp.fst zStar).toFun idx)) +
      (∑ ix : SNodeIdx d N_s q, ((spatialGLWeight N_s q ix : ℝ) : EReal) *
        fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin M))) (systemTermG G)
          ((WithLp.snd zStar).toFun ix)) := by
  have hH := isProper_systemH F d hV₁ hV₃ hV₂; have hG := isProper_systemTermG G
  rw [systemDiscretePhi_def]
  change fenchelConjugate (innerₗ _) (fun z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs ↦
    weightedSumEReal _ _ (fun _ ↦ systemH V₁ V₃ V₂ F) z.ofLp.1 +
    weightedSumEReal _ _ (fun _ ↦ systemTermG G) z.ofLp.2) zStar = _
  rw [fenchelConjugate_withLp_prod_add (isProper_weightedSumEReal fun _ ↦ hH)
      (isProper_weightedSumEReal fun _ ↦ hG),
    fenchelConjugate_weightedSumEReal (fun _ ↦ hH),
    fenchelConjugate_weightedSumEReal (fun _ ↦ hG)]
  rfl

/-- Discrete nodal linear operator `Λ_h(φ_h, σ_h) = (𝒟(φ_h, σ_h)(node), -φ_h(T, node))`. -/
def systemDiscreteOpLinear (β T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    SystemDiscreteH1 T M d N_T N_s k hT hNT hNs →ₗ[ℝ]
      SystemDiscreteDual T M R d N_T N_s q hT hNT hNs where
  toFun Φ := WithLp.toLp 2
    (⟨fun idx ↦ systemDiffOp β Γ (fun i ↦ (Φ i).1.val, fun i ↦ (Φ i).2.val)
        (spaceTimeGLNode T N_T N_s q idx)⟩,
     ⟨fun ix ↦ WithLp.toLp 2 fun i : Fin M ↦
        - (Φ i).1.val (spaceTimePair T (spatialGLNode N_s q ix))⟩)
  map_add' Φ Ψ := WithLp.ofLp_injective (p := 2) (Prod.ext
    (WeightedPiL2.ext fun idx ↦ by
      have hp := spaceTimeGLNode_mem_cell hT hNT hNs q idx.1.1 idx.1.2 idx.2.1 idx.2.2
      apply SystemPointSpace.ext
      · ext i; simp [systemDiffOp_ρ_apply,
          SpaceTimeFEMFun.dt_add_of_mem_cell _ _ idx.1.1 idx.2.1 hp,
          SpaceTimeNormalZeroFEMFun.divX_add_of_mem_cell _ _ idx.1.1 idx.2.1 hp]; ring
      · ext i r
        simp [systemDiffOp_m_apply, SpaceTimeFEMFun.gradX_add_of_mem_cell _ _ idx.1.1 idx.2.1 hp]
      · ext q'; simp [systemDiffOp_s_apply, mul_add, Finset.sum_add_distrib]
      · ext i r; simp [systemDiffOp_n_apply])
    (WeightedPiL2.ext fun ix ↦ by
      ext i; change -(((Φ i).1.val + (Ψ i).1.val) _) = -(Φ i).1.val _ + -(Ψ i).1.val _
      simp; ring))
  map_smul' c Φ := WithLp.ofLp_injective (p := 2) (Prod.ext
    (WeightedPiL2.ext fun idx ↦ by
      have hp := spaceTimeGLNode_mem_cell hT hNT hNs q idx.1.1 idx.1.2 idx.2.1 idx.2.2
      apply SystemPointSpace.ext
      · ext i; simp [systemDiffOp_ρ_apply,
          SpaceTimeFEMFun.dt_smul_of_mem_cell c _ idx.1.1 idx.2.1 hp,
          SpaceTimeNormalZeroFEMFun.divX_smul_of_mem_cell c _ idx.1.1 idx.2.1 hp]; ring
      · ext i r
        simp [systemDiffOp_m_apply, SpaceTimeFEMFun.gradX_smul_of_mem_cell c _ idx.1.1 idx.2.1 hp]
      · ext q'
        simp only [PiLp.smul_apply, Prod.smul_fst, FEMEvalHilbert.smul_val,
          Prod.smul_snd, systemDiffOp_s_apply, SpaceTimeFEMFun.smul_apply,
          RingHom.id_apply, WithLp.ofLp_smul, Prod.smul_mk,
          WeightedPiL2.smul_toFun, SystemPointSpace.s_smul, smul_eq_mul]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · ext i r; simp [systemDiffOp_n_apply])
    (WeightedPiL2.ext fun ix ↦ by
      ext i; change -((c • (Φ i).1.val) _) = c * -(Φ i).1.val _; simp))

/-- Continuous linear map form of `systemDiscreteOpLinear`. -/
def systemDiscreteOpCLM (β T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    SystemDiscreteH1 T M d N_T N_s k hT hNT hNs →L[ℝ]
      SystemDiscreteDual T M R d N_T N_s q hT hNT hNs :=
  (systemDiscreteOpLinear β T Γ hT hNT hNs).toContinuousLinearMap

/-- Definitional unfolding of `systemDiscreteOpCLM`. -/
theorem systemDiscreteOpCLM_def (β T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    systemDiscreteOpCLM (d := d) (q := q) (k := k) β T Γ hT hNT hNs =
      (systemDiscreteOpLinear β T Γ hT hNT hNs).toContinuousLinearMap := by rfl

@[simp, grind =] theorem systemDiscreteOpCLM_fst_toFun (β T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs) (idx : STNodeIdx d N_T N_s q) :
    (WithLp.fst (systemDiscreteOpCLM β T Γ hT hNT hNs Φ)).toFun idx =
      systemDiffOp β Γ (fun i ↦ (Φ i).1.val, fun i ↦ (Φ i).2.val)
        (spaceTimeGLNode T N_T N_s q idx) := by rfl

@[simp, grind =] theorem systemDiscreteOpCLM_snd_toFun (β T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs) (ix : SNodeIdx d N_s q) :
    (WithLp.snd (systemDiscreteOpCLM β T Γ hT hNT hNs Φ)).toFun ix =
      WithLp.toLp 2 (fun i : Fin M ↦ - (Φ i).1.val (spaceTimePair T (spatialGLNode N_s q ix))) :=
  by rfl

/-- Discrete multi-species initial-density linear functional
`ℓ_h(φ_h, σ_h) = -⟨∑_i ρ_i⁰ φ_{i,h}(0, ·)⟩_h`. -/
def systemInitLinear {M d N_T N_s q k : ℕ} (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    SystemDiscreteH1 T M d N_T N_s k hT hNT hNs →ₗ[ℝ] ℝ where
  toFun Φ := - spatialGLQuad N_s q (fun x ↦ ∑ i : Fin M, ρ0 i x * (Φ i).1.val (spaceTimePair 0 x))
  map_add' Φ Ψ := by
    rw [show (fun x ↦ ∑ i : Fin M, ρ0 i x * ((Φ + Ψ) i).1.val (spaceTimePair 0 x)) =
        fun x ↦ (∑ i : Fin M, ρ0 i x * (Φ i).1.val (spaceTimePair 0 x)) +
          ∑ i : Fin M, ρ0 i x * (Ψ i).1.val (spaceTimePair 0 x) by
      ext x; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
        change ρ0 i x * ((Φ i).1.val _ + (Ψ i).1.val _) = _; ring, spatialGLQuad_add]; ring
  map_smul' c Φ := by
    rw [show (fun x ↦ ∑ i : Fin M, ρ0 i x * ((c • Φ) i).1.val (spaceTimePair 0 x)) =
        fun x ↦ c * ∑ i : Fin M, ρ0 i x * (Φ i).1.val (spaceTimePair 0 x) by
      ext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        change ρ0 i x * (c * (Φ i).1.val _) = _; ring, spatialGLQuad_smul]; simp

/-- Continuous linear functional form of `systemInitLinear`. -/
def systemInitCLM {M d N_T N_s q k : ℕ} (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    StrongDual ℝ (SystemDiscreteH1 T M d N_T N_s k hT hNT hNs) :=
  (systemInitLinear (q := q) ρ0 T hT hNT hNs).toContinuousLinearMap

/-- Definitional unfolding of `systemInitCLM`. -/
theorem systemInitCLM_def {M d N_T N_s q k : ℕ} (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    systemInitCLM (q := q) (k := k) ρ0 T hT hNT hNs =
      (systemInitLinear (q := q) ρ0 T hT hNT hNs).toContinuousLinearMap := by rfl

@[simp, grind =] theorem systemInitCLM_apply {M d N_T N_s q k : ℕ}
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs) :
    systemInitCLM (q := q) ρ0 T hT hNT hNs Φ = - spatialGLQuad N_s q
      (fun x ↦ ∑ i : Fin M, ρ0 i x * (Φ i).1.val (spaceTimePair 0 x)) := by rfl

/-- Quadrature-discretized multi-species primal-dual Lagrangian `L_h(z, Φ_h)`. -/
def systemPrimalSaddleLag (β T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
    (F G : (Fin M → ℝ) → ℝ) (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs) : EReal :=
  primalLag (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G)
    (systemDiscreteOpCLM β T Γ hT hNT hNs) (systemInitCLM (q := q) ρ0 T hT hNT hNs) z Φ

/-- Definitional unfolding of `systemPrimalSaddleLag`. -/
theorem systemPrimalSaddleLag_def (β T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
    (F G : (Fin M → ℝ) → ℝ) (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs) :
    systemPrimalSaddleLag β T Γ hT hNT hNs V₁ V₃ V₂ F G ρ0 z Φ =
      primalLag (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G)
        (systemDiscreteOpCLM β T Γ hT hNT hNs) (systemInitCLM (q := q) ρ0 T hT hNT hNs) z Φ := by
  rfl

/-- Multi-species dual split Lagrangian with `𝐇^*(u_h^*)` and `𝐆^*(ρ_{T,h}^*)`. -/
def systemDualSaddleLag (β T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
    (F G : (Fin M → ℝ) → ℝ) (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs)
    (zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) : EReal :=
  dualSplitLag (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G)
    (systemDiscreteOpCLM β T Γ hT hNT hNs) (systemInitCLM (q := q) ρ0 T hT hNT hNs) z Φ zStar

/-- Definitional unfolding of `systemDualSaddleLag`. -/
theorem systemDualSaddleLag_def (β T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
    (F G : (Fin M → ℝ) → ℝ) (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs)
    (zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) :
    systemDualSaddleLag β T Γ hT hNT hNs V₁ V₃ V₂ F G ρ0 z Φ zStar =
      dualSplitLag (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G)
        (systemDiscreteOpCLM β T Γ hT hNT hNs)
        (systemInitCLM (q := q) ρ0 T hT hNT hNs) z Φ zStar := by rfl

/-- Repaired quadrature-discretized multi-species augmented Lagrangian with spatial initial
quadrature and penalty parameter `r`. -/
def systemAugSaddleLag (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
    (F G : (Fin M → ℝ) → ℝ) (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs)
    (zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) : EReal :=
  augSplitLag (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G)
    (systemDiscreteOpCLM β T Γ hT hNT hNs) (systemInitCLM (q := q) ρ0 T hT hNT hNs) r z Φ zStar

/-- Definitional unfolding of `systemAugSaddleLag`. -/
theorem systemAugSaddleLag_def (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
    (F G : (Fin M → ℝ) → ℝ) (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs)
    (zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) :
    systemAugSaddleLag β r T Γ hT hNT hNs V₁ V₃ V₂ F G ρ0 z Φ zStar =
      augSplitLag (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G)
        (systemDiscreteOpCLM β T Γ hT hNT hNs)
        (systemInitCLM (q := q) ρ0 T hT hNT hNs) r z Φ zStar := by rfl

/-- Explicit nodal expansion of `systemAugSaddleLag` matching the discrete multi-species augmented
Lagrangian. -/
theorem systemAugSaddleLag_eq_sum (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    {V₁ V₃ : Fin M → ℝ → ℝ} {V₂ : Fin R → (Fin M → ℝ) → ℝ} (F G : (Fin M → ℝ) → ℝ)
    (hV₁ : ∀ i : Fin M, 0 ≤ V₁ i 0) (hV₃ : ∀ i : Fin M, 0 ≤ V₃ i 0)
    (hV₂ : ∀ p : Fin R, 0 ≤ V₂ p 0) (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs)
    (zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) :
    systemAugSaddleLag β r T Γ hT hNT hNs V₁ V₃ V₂ F G ρ0 z Φ zStar =
      (∑ idx : STNodeIdx d N_T N_s q, ((spaceTimeGLWeight T N_T N_s q idx : ℝ) : EReal) *
        fenchelConjugate (innerₗ (SystemPointSpace M R d)) (systemH V₁ V₃ V₂ F)
          ((WithLp.fst zStar).toFun idx)) +
      (∑ ix : SNodeIdx d N_s q, ((spatialGLWeight N_s q ix : ℝ) : EReal) *
        fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin M))) (systemTermG G)
          ((WithLp.snd zStar).toFun ix)) +
      (((∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
          ⟪(WithLp.fst z).toFun idx,
            systemDiffOp β Γ (fun i ↦ (Φ i).1.val, fun i ↦ (Φ i).2.val)
              (spaceTimeGLNode T N_T N_s q idx) - (WithLp.fst zStar).toFun idx⟫_ℝ) +
        (∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix * (- ∑ i : Fin M,
          (WithLp.snd z).toFun ix i *
            ((Φ i).1.val (spaceTimePair T (spatialGLNode N_s q ix)) +
              (WithLp.snd zStar).toFun ix i))) +
        spatialGLQuad N_s q
          (fun x ↦ ∑ i : Fin M, ρ0 i x * (Φ i).1.val (spaceTimePair 0 x)) : ℝ) : EReal) +
      (((r / 2) * (∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
          ‖systemDiffOp β Γ (fun i ↦ (Φ i).1.val, fun i ↦ (Φ i).2.val)
            (spaceTimeGLNode T N_T N_s q idx) - (WithLp.fst zStar).toFun idx‖ ^ 2) +
        (r / 2) * (∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
          ∑ i : Fin M,
            ((Φ i).1.val (spaceTimePair T (spatialGLNode N_s q ix)) +
              (WithLp.snd zStar).toFun ix i) ^ 2) : ℝ) : EReal) := by
  have hprod : ∀ {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
      [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] (x d : WithLp 2 (H₁ × H₂)),
      ⟪x, d⟫_ℝ = ⟪WithLp.fst x, WithLp.fst d⟫_ℝ + ⟪WithLp.snd x, WithLp.snd d⟫_ℝ ∧
      ‖d‖ ^ 2 = ‖WithLp.fst d‖ ^ 2 + ‖WithLp.snd d‖ ^ 2 := fun x d ↦
    ⟨WithLp.prod_inner_apply x d, WithLp.prod_norm_sq_eq_of_L2 d⟩
  rw [systemAugSaddleLag_def, augSplitLag_def, dualSplitLag_def,
    fenchelConjugate_systemDiscretePhi hT hNT hNs F G hV₁ hV₃ hV₂,
    (hprod z _).1, (hprod z _).2]
  congr 1
  · congr 1
    rw [EReal.coe_eq_coe_iff, WeightedPiL2.inner_eq, WeightedPiL2.inner_eq, systemInitCLM_apply]
    have h1 : ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
        ⟪(WithLp.fst z).toFun idx,
          (WithLp.fst (systemDiscreteOpCLM β T Γ hT hNT hNs Φ - zStar)).toFun idx⟫_ℝ =
        ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
          ⟪(WithLp.fst z).toFun idx,
            systemDiffOp β Γ (fun i ↦ (Φ i).1.val, fun i ↦ (Φ i).2.val)
              (spaceTimeGLNode T N_T N_s q idx) - (WithLp.fst zStar).toFun idx⟫_ℝ := rfl
    have h2 : ∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
        ⟪(WithLp.snd z).toFun ix,
          (WithLp.snd (systemDiscreteOpCLM β T Γ hT hNT hNs Φ - zStar)).toFun ix⟫_ℝ =
        ∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix * (- ∑ i : Fin M,
          (WithLp.snd z).toFun ix i * ((Φ i).1.val (spaceTimePair T (spatialGLNode N_s q ix)) +
            (WithLp.snd zStar).toFun ix i)) :=
      Finset.sum_congr rfl fun ix _ ↦ by
        rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by
          change (- (Φ i).1.val _ - (WithLp.snd zStar).toFun ix i) * (WithLp.snd z).toFun ix i = _
          ring
    rw [h1, h2]; ring
  · rw [EReal.coe_eq_coe_iff, WeightedPiL2.norm_sq_eq, WeightedPiL2.norm_sq_eq]
    have h1 : ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
        ‖(WithLp.fst (systemDiscreteOpCLM β T Γ hT hNT hNs Φ - zStar)).toFun idx‖ ^ 2 =
        ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
          ‖systemDiffOp β Γ (fun i ↦ (Φ i).1.val, fun i ↦ (Φ i).2.val)
            (spaceTimeGLNode T N_T N_s q idx) - (WithLp.fst zStar).toFun idx‖ ^ 2 := rfl
    have h2 : ∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
        ‖(WithLp.snd (systemDiscreteOpCLM β T Γ hT hNT hNs Φ - zStar)).toFun ix‖ ^ 2 =
        ∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix * ∑ i : Fin M,
          ((Φ i).1.val (spaceTimePair T (spatialGLNode N_s q ix)) +
            (WithLp.snd zStar).toFun ix i) ^ 2 :=
      Finset.sum_congr rfl fun ix _ ↦ by
        rw [EuclideanSpace.real_norm_sq_eq]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by
          change (- (Φ i).1.val _ - (WithLp.snd zStar).toFun ix i) ^ 2 = _; ring
    rw [h1, h2]; ring

/-- Space-time quadrature-weighted nodal Hilbert space for multi-species mean field planning. -/
abbrev SystemPlanningDual (T : ℝ) (M R d N_T N_s q : ℕ)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :=
  WeightedPiL2 (spaceTimeGLWeight (d := d) T N_T N_s q)
    (spaceTimeGLWeight_pos (d := d) hT hNT hNs q) (SystemPointSpace M R d)

/-- Space-time discrete convex objective `Φ_{plan}(u_h) = ⟪𝐇(u_h)⟫_h` for multi-species mean
field planning. -/
def systemPlanningPhi (T : ℝ) {M R d N_T N_s q : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
    (F : (Fin M → ℝ) → ℝ) (u : SystemPlanningDual T M R d N_T N_s q hT hNT hNs) : EReal :=
  weightedSumEReal _ _ (fun _ ↦ systemH V₁ V₃ V₂ F) u

/-- Unapplied definitional unfolding of `systemPlanningPhi`. -/
theorem systemPlanningPhi_def (T : ℝ) {M R d N_T N_s q : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ) (F : (Fin M → ℝ) → ℝ) :
    systemPlanningPhi T hT hNT hNs (d := d) (q := q) V₁ V₃ V₂ F =
      (weightedSumEReal _ _ (fun _ ↦ systemH V₁ V₃ V₂ F) :
        SystemPlanningDual T M R d N_T N_s q hT hNT hNs → EReal) := by rfl

@[simp, grind =] theorem systemPlanningPhi_apply (T : ℝ) {M R d N_T N_s q : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
    (F : (Fin M → ℝ) → ℝ) (u : SystemPlanningDual T M R d N_T N_s q hT hNT hNs) :
    systemPlanningPhi T hT hNT hNs V₁ V₃ V₂ F u =
      weightedSumEReal _ _ (fun _ ↦ systemH V₁ V₃ V₂ F) u := by rfl

/-- Space-time nodal operator `Λ_{plan}(φ_h, σ_h) = 𝒟(φ_h, σ_h)(node)` for multi-species mean
field planning. -/
def systemPlanningOpCLM (β T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    SystemDiscreteH1 T M d N_T N_s k hT hNT hNs →L[ℝ]
      SystemPlanningDual T M R d N_T N_s q hT hNT hNs :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
      (systemDiscreteOpCLM β T Γ hT hNT hNs))

/-- Definitional unfolding of `systemPlanningOpCLM`. -/
theorem systemPlanningOpCLM_def (β T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    systemPlanningOpCLM (d := d) (q := q) (k := k) β T Γ hT hNT hNs =
      (ContinuousLinearMap.fst ℝ _ _).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
          (systemDiscreteOpCLM β T Γ hT hNT hNs)) := by rfl

@[simp, grind =] theorem systemPlanningOpCLM_toFun (β T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs) (idx : STNodeIdx d N_T N_s q) :
    (systemPlanningOpCLM β T Γ hT hNT hNs Φ).toFun idx =
      systemDiffOp β Γ (fun i ↦ (Φ i).1.val, fun i ↦ (Φ i).2.val)
        (spaceTimeGLNode T N_T N_s q idx) := by rfl

/-- Prescribed initial-terminal linear map for multi-species mean field planning. -/
def systemPlanningInitLinear {M d N_T N_s q k : ℕ}
    (ρ0 ρ1 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    SystemDiscreteH1 T M d N_T N_s k hT hNT hNs →ₗ[ℝ] ℝ where
  toFun Φ := spatialGLQuad N_s q (fun x ↦ ∑ i : Fin M,
    (ρ1 i x * (Φ i).1.val (spaceTimePair T x) - ρ0 i x * (Φ i).1.val (spaceTimePair 0 x)))
  map_add' Φ Ψ := by
    rw [show (fun x ↦ ∑ i : Fin M, (ρ1 i x * ((Φ + Ψ) i).1.val (spaceTimePair T x) -
          ρ0 i x * ((Φ + Ψ) i).1.val (spaceTimePair 0 x))) = fun x ↦
        (∑ i : Fin M, (ρ1 i x * (Φ i).1.val (spaceTimePair T x) -
          ρ0 i x * (Φ i).1.val (spaceTimePair 0 x))) +
        ∑ i : Fin M, (ρ1 i x * (Ψ i).1.val (spaceTimePair T x) -
          ρ0 i x * (Ψ i).1.val (spaceTimePair 0 x)) by
      ext x; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
        change ρ1 i x * ((Φ i).1.val _ + (Ψ i).1.val _) -
          ρ0 i x * ((Φ i).1.val _ + (Ψ i).1.val _) = _; ring, spatialGLQuad_add]
  map_smul' c Φ := by
    rw [show (fun x ↦ ∑ i : Fin M, (ρ1 i x * ((c • Φ) i).1.val (spaceTimePair T x) -
          ρ0 i x * ((c • Φ) i).1.val (spaceTimePair 0 x))) = fun x ↦ c * ∑ i : Fin M,
        (ρ1 i x * (Φ i).1.val (spaceTimePair T x) - ρ0 i x * (Φ i).1.val (spaceTimePair 0 x)) by
      ext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        change ρ1 i x * (c * (Φ i).1.val _) - ρ0 i x * (c * (Φ i).1.val _) = _; ring,
      spatialGLQuad_smul]; simp

/-- Prescribed initial-terminal functional `⟨∑_i (ρ_i¹ φ_{i,h}(T, ·) - ρ_i⁰ φ_{i,h}(0, ·))⟩_h`
for multi-species mean field planning. -/
def systemPlanningInitCLM {M d N_T N_s q k : ℕ}
    (ρ0 ρ1 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    StrongDual ℝ (SystemDiscreteH1 T M d N_T N_s k hT hNT hNs) :=
  (systemPlanningInitLinear (q := q) ρ0 ρ1 T hT hNT hNs).toContinuousLinearMap

/-- Definitional unfolding of `systemPlanningInitCLM`. -/
theorem systemPlanningInitCLM_def {M d N_T N_s q k : ℕ}
    (ρ0 ρ1 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    systemPlanningInitCLM (q := q) (k := k) ρ0 ρ1 T hT hNT hNs =
      (systemPlanningInitLinear (q := q) ρ0 ρ1 T hT hNT hNs).toContinuousLinearMap := by rfl

@[simp, grind =] theorem systemPlanningInitCLM_apply {M d N_T N_s q k : ℕ}
    (ρ0 ρ1 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs) :
    systemPlanningInitCLM (q := q) ρ0 ρ1 T hT hNT hNs Φ = spatialGLQuad N_s q (fun x ↦
      ∑ i : Fin M, (ρ1 i x * (Φ i).1.val (spaceTimePair T x) -
        ρ0 i x * (Φ i).1.val (spaceTimePair 0 x))) := by rfl

/-- Multi-species mean field planning augmented Lagrangian. -/
def systemPlanningAugLag (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
    (F : (Fin M → ℝ) → ℝ) (ρ0 ρ1 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : SystemPlanningDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs)
    (uStar : SystemPlanningDual T M R d N_T N_s q hT hNT hNs) : EReal :=
  (∑ idx : STNodeIdx d N_T N_s q, ((spaceTimeGLWeight T N_T N_s q idx : ℝ) : EReal) *
    fenchelConjugate (innerₗ (SystemPointSpace M R d)) (systemH V₁ V₃ V₂ F) (uStar.toFun idx)) +
  (((∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
      ⟪u.toFun idx, systemDiffOp β Γ (fun i ↦ (Φ i).1.val, fun i ↦ (Φ i).2.val)
        (spaceTimeGLNode T N_T N_s q idx) - uStar.toFun idx⟫_ℝ) +
    spatialGLQuad N_s q (fun x ↦ ∑ i : Fin M,
      (- ρ1 i x * (Φ i).1.val (spaceTimePair T x) + ρ0 i x * (Φ i).1.val (spaceTimePair 0 x))) :
    ℝ) : EReal) +
  (((r / 2) * (∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
      ‖systemDiffOp β Γ (fun i ↦ (Φ i).1.val, fun i ↦ (Φ i).2.val)
        (spaceTimeGLNode T N_T N_s q idx) - uStar.toFun idx‖ ^ 2) : ℝ) : EReal)

/-- Definitional unfolding of `systemPlanningAugLag`. -/
theorem systemPlanningAugLag_def (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
    (F : (Fin M → ℝ) → ℝ) (ρ0 ρ1 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : SystemPlanningDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs)
    (uStar : SystemPlanningDual T M R d N_T N_s q hT hNT hNs) :
    systemPlanningAugLag β r T Γ hT hNT hNs V₁ V₃ V₂ F ρ0 ρ1 u Φ uStar =
      (∑ idx : STNodeIdx d N_T N_s q, ((spaceTimeGLWeight T N_T N_s q idx : ℝ) : EReal) *
        fenchelConjugate (innerₗ (SystemPointSpace M R d)) (systemH V₁ V₃ V₂ F)
          (uStar.toFun idx)) +
      (((∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
          ⟪u.toFun idx, systemDiffOp β Γ (fun i ↦ (Φ i).1.val, fun i ↦ (Φ i).2.val)
            (spaceTimeGLNode T N_T N_s q idx) - uStar.toFun idx⟫_ℝ) +
        spatialGLQuad N_s q (fun x ↦ ∑ i : Fin M, (- ρ1 i x * (Φ i).1.val (spaceTimePair T x) +
          ρ0 i x * (Φ i).1.val (spaceTimePair 0 x))) : ℝ) : EReal) +
      (((r / 2) * (∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
          ‖systemDiffOp β Γ (fun i ↦ (Φ i).1.val, fun i ↦ (Φ i).2.val)
            (spaceTimeGLNode T N_T N_s q idx) - uStar.toFun idx‖ ^ 2) : ℝ) : EReal) := by rfl

/-- Identification of `systemPlanningAugLag` with `augSplitLag` on `SystemPlanningDual`. -/
theorem systemPlanningAugLag_eq_augSplitLag (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    {V₁ V₃ : Fin M → ℝ → ℝ} {V₂ : Fin R → (Fin M → ℝ) → ℝ} (F : (Fin M → ℝ) → ℝ)
    (hV₁ : ∀ i : Fin M, 0 ≤ V₁ i 0) (hV₃ : ∀ i : Fin M, 0 ≤ V₃ i 0)
    (hV₂ : ∀ p : Fin R, 0 ≤ V₂ p 0) (ρ0 ρ1 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : SystemPlanningDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs)
    (uStar : SystemPlanningDual T M R d N_T N_s q hT hNT hNs) :
    systemPlanningAugLag β r T Γ hT hNT hNs V₁ V₃ V₂ F ρ0 ρ1 u Φ uStar =
      augSplitLag (systemPlanningPhi T hT hNT hNs V₁ V₃ V₂ F)
        (systemPlanningOpCLM β T Γ hT hNT hNs)
        (systemPlanningInitCLM (q := q) ρ0 ρ1 T hT hNT hNs) r u Φ uStar := by
  rw [systemPlanningAugLag_def, systemPlanningPhi_def]
  change _ = augSplitLag (weightedSumEReal _ _ (fun _ ↦ systemH V₁ V₃ V₂ F)) _ _ r u Φ uStar
  rw [augSplitLag_def, dualSplitLag_def,
    fenchelConjugate_weightedSumEReal (fun _ ↦ isProper_systemH F d hV₁ hV₃ hV₂)]
  congr 1
  · congr 1
    rw [EReal.coe_eq_coe_iff, WeightedPiL2.inner_eq, systemPlanningInitCLM_apply]
    have hsp : spatialGLQuad N_s q (fun x ↦ ∑ i : Fin M, (- ρ1 i x *
          (Φ i).1.val (spaceTimePair T x) + ρ0 i x * (Φ i).1.val (spaceTimePair 0 x))) =
        - spatialGLQuad N_s q (fun x ↦ ∑ i : Fin M, (ρ1 i x *
          (Φ i).1.val (spaceTimePair T x) - ρ0 i x * (Φ i).1.val (spaceTimePair 0 x))) := by
      simp only [spatialGLQuad_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [hsp]; rfl
  · rw [EReal.coe_eq_coe_iff, WeightedPiL2.norm_sq_eq]; rfl

section SystemDualityChain
variable (β : ℝ) {r T : ℝ} (hr : 0 ≤ r) (hT : 0 < T) {M R d N_T N_s q k : ℕ}
  (Γ : Matrix (Fin M) (Fin R) ℝ) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
  {V₁ V₃ : Fin M → ℝ → ℝ} {V₂ : Fin R → (Fin M → ℝ) → ℝ} {F G : (Fin M → ℝ) → ℝ}
  (hV₁ : ∀ i : Fin M, ConcaveOn ℝ (Ici (0 : ℝ)) (V₁ i))
  (hV₃ : ∀ i : Fin M, ConcaveOn ℝ (Ici (0 : ℝ)) (V₃ i))
  (hV₂ : ∀ p : Fin R, ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) (V₂ p))
  (hF : ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) F)
  (hV₁_0 : ∀ i : Fin M, 0 ≤ V₁ i 0) (hV₃_0 : ∀ i : Fin M, 0 ≤ V₃ i 0)
  (hV₂_0 : ∀ p : Fin R, 0 ≤ V₂ p 0)
  (hV₁_c : ∀ i : Fin M, ContinuousOn (V₁ i) (Ici (0 : ℝ)))
  (hV₃_c : ∀ i : Fin M, ContinuousOn (V₃ i) (Ici (0 : ℝ)))
  (hV₂_c : ∀ p : Fin R, ContinuousOn (V₂ p) (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)))
  (hF_c : ContinuousOn F (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)))
include hr hV₁ hV₃ hV₂ hF hV₁_0 hV₃_0 hV₂_0 hV₁_c hV₃_c hV₂_c hF_c

/-- Saddle-point equivalence for the multi-species mean field planning augmented Lagrangian
(`r ≥ 0`). -/
theorem systemPlanningSaddle_iff (ρ0 ρ1 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : SystemPlanningDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs)
    (uStar : SystemPlanningDual T M R d N_T N_s q hT hNT hNs) :
    (IsPrimalSaddle (systemPlanningPhi T hT hNT hNs V₁ V₃ V₂ F)
        (systemPlanningOpCLM β T Γ hT hNT hNs)
        (systemPlanningInitCLM (q := q) ρ0 ρ1 T hT hNT hNs) u Φ ∧
      uStar = systemPlanningOpCLM β T Γ hT hNT hNs Φ) ↔
      IsAugSplitSaddle (systemPlanningPhi T hT hNT hNs V₁ V₃ V₂ F)
        (systemPlanningOpCLM β T Γ hT hNT hNs)
        (systemPlanningInitCLM (q := q) ρ0 ρ1 T hT hNT hNs) r u Φ uStar := by
  rw [systemPlanningPhi_def]
  exact (isPrimalSaddle_and_eq_iff_isDualSplitSaddle
    (isProper_weightedSumEReal fun _ ↦ isProper_systemH F d hV₁_0 hV₃_0 hV₂_0)
    (convex_epigraph_weightedSumEReal (fun _ ↦ isProper_systemH F d hV₁_0 hV₃_0 hV₂_0)
      fun _ ↦ convex_epigraph_systemH hV₁ hV₃ hV₂ hF)
    (lowerSemicontinuous_weightedSumEReal (fun _ ↦ isProper_systemH F d hV₁_0 hV₃_0 hV₂_0)
      fun _ ↦ lowerSemicontinuous_systemH hV₁_c hV₃_c hV₂_c hF_c)
    (systemPlanningOpCLM β T Γ hT hNT hNs)
    (systemPlanningInitCLM (q := q) ρ0 ρ1 T hT hNT hNs) u Φ uStar).trans
    (isDualSplitSaddle_iff_isAugSplitSaddle hr u Φ uStar)

variable (hG : ConvexOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) G)
  (hG_c : ContinuousOn G (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)))
  (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
include hG hG_c

/-- Three-way saddle-point equivalence between the multi-species discrete primal-dual scheme,
the dual split scheme, and the repaired augmented Lagrangian scheme for `0 ≤ r`. -/
theorem systemSaddle_tfae
    (z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs)
    (zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) :
    List.TFAE
      [IsPrimalSaddle (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G)
          (systemDiscreteOpCLM β T Γ hT hNT hNs) (systemInitCLM (q := q) ρ0 T hT hNT hNs) z Φ ∧
        zStar = systemDiscreteOpCLM β T Γ hT hNT hNs Φ,
       IsDualSplitSaddle (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G)
          (systemDiscreteOpCLM β T Γ hT hNT hNs) (systemInitCLM (q := q) ρ0 T hT hNT hNs)
          z Φ zStar,
       IsAugSplitSaddle (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G)
          (systemDiscreteOpCLM β T Γ hT hNT hNs) (systemInitCLM (q := q) ρ0 T hT hNT hNs)
          r z Φ zStar] :=
  isPrimalSaddle_tfae
    (isProper_systemDiscretePhi hT hNT hNs F G hV₁_0 hV₃_0 hV₂_0)
    (convex_epigraph_systemDiscretePhi hT hNT hNs hV₁ hV₃ hV₂ hF hV₁_0 hV₃_0 hV₂_0 hG)
    (lowerSemicontinuous_systemDiscretePhi hT hNT hNs hV₁_0 hV₃_0 hV₂_0
      hV₁_c hV₃_c hV₂_c hF_c hG_c)
    (systemDiscreteOpCLM β T Γ hT hNT hNs) (systemInitCLM (q := q) ρ0 T hT hNT hNs) hr z Φ zStar

/-- Direct equivalence between multi-species primal saddle points and repaired
augmented-Lagrangian saddle points. -/
theorem isSystemPrimalSaddle_and_eq_iff_isSystemAugSaddle
    (z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs)
    (zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) :
    (IsPrimalSaddle (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G)
        (systemDiscreteOpCLM β T Γ hT hNT hNs) (systemInitCLM (q := q) ρ0 T hT hNT hNs) z Φ ∧
      zStar = systemDiscreteOpCLM β T Γ hT hNT hNs Φ) ↔
      IsAugSplitSaddle (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G)
        (systemDiscreteOpCLM β T Γ hT hNT hNs) (systemInitCLM (q := q) ρ0 T hT hNT hNs)
        r z Φ zStar :=
  (isPrimalSaddle_and_eq_iff_isDualSplitSaddle
    (isProper_systemDiscretePhi hT hNT hNs F G hV₁_0 hV₃_0 hV₂_0)
    (convex_epigraph_systemDiscretePhi hT hNT hNs hV₁ hV₃ hV₂ hF hV₁_0 hV₃_0 hV₂_0 hG)
    (lowerSemicontinuous_systemDiscretePhi hT hNT hNs hV₁_0 hV₃_0 hV₂_0
      hV₁_c hV₃_c hV₂_c hF_c hG_c)
    (systemDiscreteOpCLM β T Γ hT hNT hNs) (systemInitCLM (q := q) ρ0 T hT hNT hNs)
    z Φ zStar).trans (isDualSplitSaddle_iff_isAugSplitSaddle hr z Φ zStar)

end SystemDualityChain

/-! ### 4. Compiled Initial-Term Discrepancy & Concrete `T = 2` Counterexample -/

/-- Space-time composite `q`-point Gauss–Legendre quadrature of a purely spatial integrand
`p ↦ g (spaceCoord p)` equals `T * spatialGLQuad N_s q g` whenever `1 ≤ q`. -/
theorem spaceTimeGLQuad_spaceOnly_eq_mul_T (T : ℝ) {d N_T N_s q : ℕ}
    (hNT : 1 ≤ N_T) (hq : 1 ≤ q) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    spaceTimeGLQuad T N_T N_s q (fun p ↦ g (spaceCoord p)) = T * spatialGLQuad N_s q g := by
  rw [spaceTimeGLQuad_apply, spatialGLQuad_apply, Fintype.sum_prod_type]
  have h1d : ∑ it : Fin N_T × Fin q, compositeGLWeight1D 0 T N_T q it = T := by
    simpa using sum_compositeGLWeight1D 0 T hNT hq
  calc ∑ it : Fin N_T × Fin q, ∑ ix : SNodeIdx d N_s q, spaceTimeGLWeight T N_T N_s q (it, ix) *
        g (spaceCoord (spaceTimeGLNode T N_T N_s q (it, ix)))
      = ∑ it : Fin N_T × Fin q, compositeGLWeight1D 0 T N_T q it *
          ∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix * g (spatialGLNode N_s q ix) :=
        Finset.sum_congr rfl fun it _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ix _ ↦ by
            rw [spaceTimeGLWeight_apply, spaceCoord_spaceTimeGLNode]; ring
    _ = (∑ it : Fin N_T × Fin q, compositeGLWeight1D 0 T N_T q it) *
          ∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix * g (spatialGLNode N_s q ix) :=
        (Finset.sum_mul _ _ _).symm
    _ = T * ∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix * g (spatialGLNode N_s q ix) := by
        rw [h1d]

/-- Literal initial-density linear map using `\stint{\brrho^0 \cdot \bpphi_h(0,\cdot)}` as written
in `(SY-scalarh3)` (`ams.tex:1759`). -/
def systemInitLiteralLinear {M d N_T N_s q k : ℕ}
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    SystemDiscreteH1 T M d N_T N_s k hT hNT hNs →ₗ[ℝ] ℝ where
  toFun Φ := - spaceTimeGLQuad T N_T N_s q (fun p ↦ ∑ i : Fin M,
    ρ0 i (spaceCoord p) * (Φ i).1.val (spaceTimePair 0 (spaceCoord p)))
  map_add' Φ Ψ := by
    rw [show (fun p ↦ ∑ i : Fin M, ρ0 i (spaceCoord p) *
          ((Φ + Ψ) i).1.val (spaceTimePair 0 (spaceCoord p))) = fun p ↦
        (∑ i : Fin M, ρ0 i (spaceCoord p) * (Φ i).1.val (spaceTimePair 0 (spaceCoord p))) +
        ∑ i : Fin M, ρ0 i (spaceCoord p) * (Ψ i).1.val (spaceTimePair 0 (spaceCoord p)) by
      ext p; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
        change ρ0 i _ * ((Φ i).1.val _ + (Ψ i).1.val _) = _; ring, spaceTimeGLQuad_add]; ring
  map_smul' c Φ := by
    rw [show (fun p ↦ ∑ i : Fin M, ρ0 i (spaceCoord p) *
          ((c • Φ) i).1.val (spaceTimePair 0 (spaceCoord p))) = fun p ↦ c * ∑ i : Fin M,
        ρ0 i (spaceCoord p) * (Φ i).1.val (spaceTimePair 0 (spaceCoord p)) by
      ext p; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        change ρ0 i _ * (c * (Φ i).1.val _) = _; ring, spaceTimeGLQuad_smul]; simp

/-- Continuous linear functional form of `systemInitLiteralLinear`. -/
def systemInitLiteralCLM {M d N_T N_s q k : ℕ}
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    StrongDual ℝ (SystemDiscreteH1 T M d N_T N_s k hT hNT hNs) :=
  (systemInitLiteralLinear (q := q) ρ0 T hT hNT hNs).toContinuousLinearMap

/-- Definitional unfolding of `systemInitLiteralCLM`. -/
theorem systemInitLiteralCLM_def {M d N_T N_s q k : ℕ}
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    systemInitLiteralCLM (q := q) (k := k) ρ0 T hT hNT hNs =
      (systemInitLiteralLinear (q := q) ρ0 T hT hNT hNs).toContinuousLinearMap := by rfl

@[simp, grind =] theorem systemInitLiteralCLM_apply {M d N_T N_s q k : ℕ}
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs) :
    systemInitLiteralCLM (q := q) ρ0 T hT hNT hNs Φ = - spaceTimeGLQuad T N_T N_s q (fun p ↦
      ∑ i : Fin M, ρ0 i (spaceCoord p) * (Φ i).1.val (spaceTimePair 0 (spaceCoord p))) := by rfl

/-- Exact scaling relation `systemInitLiteralCLM = T • systemInitCLM` for `1 ≤ q`. -/
theorem systemInitLiteralCLM_eq_smul {M d N_T N_s q k : ℕ}
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (hq : 1 ≤ q) :
    systemInitLiteralCLM (q := q) (k := k) ρ0 T hT hNT hNs =
      T • systemInitCLM (q := q) (k := k) ρ0 T hT hNT hNs := by
  ext Φ; rw [systemInitLiteralCLM_apply, smul_apply, systemInitCLM_apply, smul_eq_mul,
    spaceTimeGLQuad_spaceOnly_eq_mul_T T hNT hq
      (fun x ↦ ∑ i : Fin M, ρ0 i x * (Φ i).1.val (spaceTimePair 0 x))]; ring

/-- Literal multi-species augmented Lagrangian with space-time quadrature on the initial term. -/
def systemAugSaddleLagLiteral (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
    (F G : (Fin M → ℝ) → ℝ) (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs)
    (zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) : EReal :=
  augSplitLag (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G)
    (systemDiscreteOpCLM β T Γ hT hNT hNs) (systemInitLiteralCLM (q := q) ρ0 T hT hNT hNs)
    r z Φ zStar

/-- Definitional unfolding of `systemAugSaddleLagLiteral`. -/
theorem systemAugSaddleLagLiteral_def (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
    (F G : (Fin M → ℝ) → ℝ) (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs)
    (zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) :
    systemAugSaddleLagLiteral β r T Γ hT hNT hNs V₁ V₃ V₂ F G ρ0 z Φ zStar =
      augSplitLag (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G)
        (systemDiscreteOpCLM β T Γ hT hNT hNs)
        (systemInitLiteralCLM (q := q) ρ0 T hT hNT hNs) r z Φ zStar := by rfl

/-- At `T = 1` (`1 ≤ q`), `systemAugSaddleLagLiteral` agrees identically with
`systemAugSaddleLag`. -/
theorem systemAugSaddleLagLiteral_eq_of_T_eq_one (β r : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (hq : 1 ≤ q)
    (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
    (F G : (Fin M → ℝ) → ℝ) (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : SystemDiscreteDual 1 M R d N_T N_s q zero_lt_one hNT hNs)
    (Φ : SystemDiscreteH1 1 M d N_T N_s k zero_lt_one hNT hNs)
    (zStar : SystemDiscreteDual 1 M R d N_T N_s q zero_lt_one hNT hNs) :
    systemAugSaddleLagLiteral β r 1 Γ zero_lt_one hNT hNs V₁ V₃ V₂ F G ρ0 z Φ zStar =
      systemAugSaddleLag β r 1 Γ zero_lt_one hNT hNs V₁ V₃ V₂ F G ρ0 z Φ zStar := by
  rw [systemAugSaddleLagLiteral_def, systemAugSaddleLag_def,
    systemInitLiteralCLM_eq_smul ρ0 1 zero_lt_one hNT hNs hq, one_smul]

private lemma uniformMeshNode_mem_Icc_sys {a b : ℝ} (hab : a ≤ b) {N i : ℕ} (hN : 1 ≤ N)
    (hi : i ≤ N) : uniformMeshNode a b N i ∈ Set.Icc a b := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hle : (i : ℝ) / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hi) hNpos.le
  rw [uniformMeshNode_def, Set.mem_Icc]
  refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i)
    (div_nonneg (sub_nonneg.mpr hab) hNpos.le)), ?_⟩
  calc a + (i : ℝ) * ((b - a) / (N : ℝ)) = a + ((i : ℝ) / (N : ℝ)) * (b - a) := by ring
    _ ≤ a + 1 * (b - a) := by gcongr
    _ = b := by ring

private lemma exists_poly_line_of_mem_coordPoly {n k : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hq : q ∈ coordPolySubmodule (fun _ : Fin n ↦ k))
    (p₀ : EuclideanSpace ℝ (Fin n)) (r : Fin n) :
    ∃ Q : ℝ[X], Q.natDegree ≤ k ∧ ∀ s, Q.eval s = q (p₀ + s • EuclideanSpace.single r 1) := by
  rw [coordPolySubmodule_def] at hq
  refine Submodule.span_induction ?_ ⟨0, by simp, fun _ ↦ by simp⟩
    (fun f g _ _ ⟨Qf, hQf, hf⟩ ⟨Qg, hQg, hg⟩ ↦
      ⟨Qf + Qg, (Polynomial.natDegree_add_le Qf Qg).trans (max_le hQf hQg),
        fun s ↦ by simp [hf s, hg s]⟩)
    (fun c f _ ⟨Qf, hQf, hf⟩ ↦
      ⟨c • Qf, (Polynomial.natDegree_smul_le c Qf).trans hQf, fun s ↦ by simp [hf s]⟩) hq
  rintro _ ⟨α, hα, rfl⟩
  let C_rest : ℝ := ∏ i ∈ Finset.univ.erase r, (p₀ i) ^ α i
  refine ⟨Polynomial.C C_rest * (Polynomial.X + Polynomial.C (p₀ r)) ^ (α r), ?_, fun s ↦ ?_⟩
  · refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans ?_)
    have hlin : (Polynomial.X + Polynomial.C (p₀ r)).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left (α r) hlin).trans (by simpa using hα r)
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, monomialFun_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    rw [mul_comm C_rest _]; refine congrArg₂ (· * ·) (by simp [add_comm]) ?_
    exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]

private lemma compositeGLQuad1D_spaceTimeFEMFun_deriv {T : ℝ}
    {d N_T N_s q k : ℕ} (hq : 1 ≤ q) (hkq : k ≤ 2 * q)
    (u : SpaceTimeFEMFun d T N_T N_s k) {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    (r : Fin (d + 1)) (γ : ℝ → EuclideanSpace ℝ (Fin (d + 1)))
    (hγ_eq : ∀ s : ℝ, γ s = γ 0 + s • EuclideanSpace.single r 1)
    (hγ_clos : ∀ s ∈ Set.Icc a b,
      γ s ∈ closure (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (cellIdx : Fin N → Fin N_T × (Fin d → Fin N_s))
    (hγ_cell : ∀ (j : Fin N) {s : ℝ},
      s ∈ Set.Ioo (uniformMeshNode a b N j.val) (uniformMeshNode a b N (j.val + 1)) →
      γ s ∈ spaceTimeCellBox T N_T N_s (cellIdx j).1 (cellIdx j).2) :
    compositeGLQuad1D a b N q (fun s ↦ fderiv ℝ u (γ s) (EuclideanSpace.single r 1)) =
      u (γ b) - u (γ a) := by
  have hγ_cont : Continuous γ :=
    (continuous_const.add (continuous_id.smul continuous_const)).congr fun s ↦ (hγ_eq s).symm
  have hcont : ContinuousOn (fun s ↦ u (γ s)) (Set.Icc a b) :=
    u.continuousOn_closure.comp hγ_cont.continuousOn hγ_clos
  choose P hP_mem hP_eq using fun j : Fin N ↦ u.cell_mem_coordPoly (cellIdx j).1 (cellIdx j).2
  choose Q hQ_deg hQ_eq0 using
    fun j : Fin N ↦ exists_poly_line_of_mem_coordPoly (hP_mem j) (γ 0) r
  have hQ_eq : ∀ j : Fin N, Set.EqOn (fun s ↦ u (γ s)) (fun s ↦ (Q j).eval s) (Set.Ioo
      (uniformMeshNode a b N j.val) (uniformMeshNode a b N (j.val + 1))) := fun j s hs ↦ by
    change u.toFun (γ s) = (Q j).eval s; rw [hP_eq j (hγ_cell j hs), hγ_eq s, hQ_eq0 j s]
  have hcell (j : Fin N) :
      glQuad (uniformMeshNode a b N j.val) (uniformMeshNode a b N (j.val + 1)) q
        (fun s ↦ fderiv ℝ u (γ s) (EuclideanSpace.single r 1)) =
        u (γ (uniformMeshNode a b N (j.val + 1))) - u (γ (uniformMeshNode a b N j.val)) := by
    let aj := uniformMeshNode a b N j.val; let bj := uniformMeshNode a b N (j.val + 1)
    have hlt : aj < bj := by
      dsimp only [aj, bj]; rw [uniformMeshNode_succ]
      exact lt_add_of_pos_right _ (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN))
    have hdeg' : (Q j).derivative.natDegree ≤ 2 * q - 1 := by
      have hd := Polynomial.natDegree_derivative_le (Q j); have hqj := hQ_deg j; omega
    have hftc : (∫ s in aj..bj, (Q j).derivative.eval s) = (Q j).eval bj - (Q j).eval aj :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (Q j).hasDerivAt s)
        ((Polynomial.continuous (Q j).derivative).intervalIntegrable aj bj)
    have hIcc : Set.Icc aj bj ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (uniformMeshNode_mem_Icc_sys hab.le hN j.isLt.le).1
        (uniformMeshNode_mem_Icc_sys hab.le hN j.isLt).2
    have hclos : Set.EqOn (fun s ↦ u (γ s)) (fun s ↦ (Q j).eval s) (Set.Icc aj bj) :=
      (hQ_eq j).of_subset_closure (hcont.mono hIcc) (Polynomial.continuous (Q j)).continuousOn
        Set.Ioo_subset_Icc_self (by rw [closure_Ioo hlt.ne])
    have hQ'_eq : ∀ m : Fin q,
        fderiv ℝ u (γ (glNode aj bj q m)) (EuclideanSpace.single r 1) =
          (Q j).derivative.eval (glNode aj bj q m) := fun m ↦ by
      have hs := glNode_mem_Ioo hlt q m
      have hd_line : HasDerivAt γ (EuclideanSpace.single r 1) (glNode aj bj q m) := by
        have h0 : HasDerivAt (fun x : ℝ ↦ γ 0 + x • EuclideanSpace.single r 1)
            ((1 : ℝ) • EuclideanSpace.single r 1) (glNode aj bj q m) :=
          ((hasDerivAt_id (glNode aj bj q m)).smul_const
            (EuclideanSpace.single r 1)).const_add (γ 0)
        rw [one_smul] at h0; exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall hγ_eq)
      have hd_u := (u.differentiableAt_of_mem_cell (cellIdx j).1 (cellIdx j).2
        (hγ_cell j hs)).hasFDerivAt.comp_hasDerivAt _ hd_line
      have hev : (fun w ↦ u (γ w)) =ᶠ[nhds (glNode aj bj q m)] fun w ↦ (Q j).eval w :=
        Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun w hw ↦ hQ_eq j hw
      exact ((Q j).hasDerivAt _ |>.congr_of_eventuallyEq hev).unique hd_u |>.symm
    rw [glQuad_congr aj bj q (g := fun s ↦ (Q j).derivative.eval s) hQ'_eq,
      glQuad_exact_poly aj bj hq hdeg', hftc]
    have hcr := hclos (Set.right_mem_Icc.mpr hlt.le)
    have hcl := hclos (Set.left_mem_Icc.mpr hlt.le)
    dsimp only at hcr hcl; rw [← hcr, ← hcl]
  rw [compositeGLQuad1D_eq_sum_cells, Fin.sum_univ_eq_sum_range (fun m ↦ glQuad
      (uniformMeshNode a b N m) (uniformMeshNode a b N (m + 1)) q _),
    Finset.sum_congr rfl fun m hm ↦ by simpa using hcell ⟨m, Finset.mem_range.mp hm⟩,
    Finset.sum_range_sub (fun m ↦ u (γ (uniformMeshNode a b N m))) N,
    uniformMeshNode_zero, uniformMeshNode_last a b hN]

private lemma glQuad_line_deriv_eq_sub {T : ℝ} (hT : 0 < T) {d N_T N_s q k : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (hq : 1 ≤ q) (hkq : k ≤ 2 * q)
    (φ : SpaceTimeFEMFun d T N_T N_s k) :
    spaceTimeGLQuad T N_T N_s q (fun p ↦ φ.dt p) =
      spatialGLQuad N_s q (fun x ↦ φ (spaceTimePair T x) - φ (spaceTimePair 0 x)) := by
  rw [spaceTimeGLQuad_apply, spatialGLQuad_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ix _ ↦ ?_
  rw [show (∑ it : Fin N_T × Fin q, spaceTimeGLWeight T N_T N_s q (it, ix) *
        φ.dt (spaceTimeGLNode T N_T N_s q (it, ix))) = spatialGLWeight N_s q ix *
      compositeGLQuad1D 0 T N_T q (fun s ↦ φ.dt (spaceTimePair s (spatialGLNode N_s q ix))) by
    rw [compositeGLQuad1D_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun it _ ↦ ?_
    rw [spaceTimeGLWeight_apply, spaceTimeGLNode_def]; ring]
  congr 1; let x := spatialGLNode N_s q ix
  simp_rw [SpaceTimeFEMFun.dt_def]
  exact compositeGLQuad1D_spaceTimeFEMFun_deriv hq hkq φ hT hNT 0
    (fun s ↦ spaceTimePair s x) (fun s ↦ by ext i; induction i using Fin.cases <;> simp)
    (fun _ hs ↦ spaceTimePair_mem_closure_spaceTimeBox hT hs
      (subset_closure (spatialGLNode_mem_openBox hNs q ix)))
    (fun j ↦ (j, ix.1)) (fun j s hs ↦ (mem_spaceTimeCellBox_iff T N_T N_s j ix.1 _).mpr
      ⟨hs, spatialGLNode_mem_cartesianCellBox hNs q ix.1 ix.2⟩)

private lemma spaceTimeGLQuad_divX_eq_zero {T : ℝ} (hT : 0 < T) {d N_T N_s q k : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (hq : 1 ≤ q) (hkq : k ≤ 2 * q)
    (σ : SpaceTimeNormalZeroFEMFun d T N_T N_s k) :
    spaceTimeGLQuad T N_T N_s q (fun p ↦ σ.divX p) = 0 := by
  have hcomp (r : Fin d) : spaceTimeGLQuad T N_T N_s q (fun p ↦ (σ.comp r).gradX p r) = 0 := by
    rw [spaceTimeGLQuad_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun it _ ↦ ?_
    let t := compositeGLNode1D 0 T N_T q it
    let eqv : SNodeIdx d N_s q ≃
        (Fin N_s × Fin q) × (∀ _ : {i : Fin d // i ≠ r}, Fin N_s × Fin q) :=
      { toFun := fun ix ↦ ((ix.1 r, ix.2 r), fun i ↦ (ix.1 i.1, ix.2 i.1))
        invFun := fun p ↦ (fun i ↦ if h : i = r then p.1.1 else (p.2 ⟨i, h⟩).1,
          fun i ↦ if h : i = r then p.1.2 else (p.2 ⟨i, h⟩).2)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ by by_cases h : i = r <;> simp [h])
          (funext fun i ↦ by by_cases h : i = r <;> simp [h])
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Prod.ext (Prod.ext (by simp) (by simp))
          (funext fun ⟨_, hi⟩ ↦ Prod.ext (by simp [hi]) (by simp [hi])) }
    rw [← (Fintype.sum_equiv eqv _ (fun p ↦ spaceTimeGLWeight T N_T N_s q (it, eqv.symm p) *
        ((σ.comp r).gradX (spaceTimeGLNode T N_T N_s q (it, eqv.symm p))).ofLp r)
        (fun _ ↦ by rw [Equiv.symm_apply_apply])).symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun α_rem _ ↦ ?_
    let mkX : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ WithLp.toLp 2 fun i : Fin d ↦
      if h : i = r then s else compositeGLNode1D 0 1 N_s q (α_rem ⟨i, h⟩)
    have hfactor : (∑ j0 : Fin N_s × Fin q,
        spaceTimeGLWeight T N_T N_s q (it, eqv.symm (j0, α_rem)) *
          ((σ.comp r).gradX (spaceTimeGLNode T N_T N_s q (it, eqv.symm (j0, α_rem)))).ofLp r) =
        compositeGLWeight1D 0 T N_T q it *
          (∏ i : {i : Fin d // i ≠ r}, compositeGLWeight1D 0 1 N_s q (α_rem i)) *
          compositeGLQuad1D 0 1 N_s q (fun s ↦ (σ.comp r).gradX (spaceTimePair t (mkX s)) r) := by
      rw [compositeGLQuad1D_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun j0 _ ↦ ?_
      have hw : spaceTimeGLWeight T N_T N_s q (it, eqv.symm (j0, α_rem)) =
          compositeGLWeight1D 0 T N_T q it *
            ((∏ i : {i : Fin d // i ≠ r}, compositeGLWeight1D 0 1 N_s q (α_rem i)) *
              compositeGLWeight1D 0 1 N_s q j0) := by
        rw [spaceTimeGLWeight_apply, spatialGLWeight_apply]
        refine congrArg (compositeGLWeight1D 0 T N_T q it * ·) ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), mul_comm]
        refine congrArg₂ (· * ·) ?_ (by dsimp only [eqv]; simp)
        rw [Finset.prod_subtype (Finset.univ.erase r) (p := fun i ↦ i ≠ r) (by simp)]
        exact Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ by dsimp only [eqv]; simp [hi]
      have hn : spaceTimeGLNode T N_T N_s q (it, eqv.symm (j0, α_rem)) =
          spaceTimePair t (mkX (compositeGLNode1D 0 1 N_s q j0)) := by
        ext m; induction m using Fin.cases with
        | zero => rfl
        | succ i => dsimp only [eqv, mkX, spaceTimeGLNode_def, spatialGLNode_def]
                    by_cases h : i = r <;> simp [h]
      rw [hw, hn]; ring
    have hmkX_clos : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        spaceTimePair t (mkX s) ∈ closure (spaceTimeBox T d : Set _) := fun s hs ↦
      spaceTimePair_mem_closure_spaceTimeBox hT
        (Set.Ioo_subset_Icc_self (compositeGLNode1D_mem_Ioo hT hNT q it))
        ((closure_openBox_eq (a := (0 : Fin d → ℝ)) (b := (1 : Fin d → ℝ))
          (fun _ ↦ zero_lt_one)) ▸ fun i ↦ by
          by_cases h : i = r <;> [subst h; skip]
          · simpa [mkX] using hs
          · simpa [mkX, h] using Set.Ioo_subset_Icc_self
              (compositeGLNode1D_mem_Ioo zero_lt_one hNs q (α_rem ⟨i, h⟩)))
    let α_cell : Fin d → Fin N_s := fun i ↦ if h : i = r then ⟨0, hNs⟩ else (α_rem ⟨i, h⟩).1
    have hpair : ∀ s : ℝ, spaceTimePair t (mkX s) =
        spaceTimePair t (mkX 0) + s • EuclideanSpace.single r.succ 1 := by
      intro s; ext m; induction m using Fin.cases with
      | zero => simp
      | succ i =>
        by_cases h : i = r
        · subst h; simp [mkX]
        · have hne : i.succ ≠ r.succ := fun heq ↦ h (Fin.succ_inj.mp heq); simp [mkX, h, hne]
    have h0 : compositeGLQuad1D 0 1 N_s q
        (fun s ↦ ((σ.comp r).gradX (spaceTimePair t (mkX s))).ofLp r) = 0 := by
      have hderiv := compositeGLQuad1D_spaceTimeFEMFun_deriv hq hkq (σ.comp r)
        zero_lt_one hNs r.succ (fun s ↦ spaceTimePair t (mkX s)) hpair hmkX_clos
        (fun j ↦ (it.1, Function.update α_cell r j)) fun j s hs ↦
          (mem_spaceTimeCellBox_iff T N_T N_s it.1 _ _).mpr
            ⟨compositeGLNode1D_mem_Ioo_cell hT hNT q it, (mem_cartesianCellBox_iff _ _ _).mpr
              fun i ↦ by
                by_cases h : i = r <;> [subst h; skip]
                · simpa [mkX] using hs
                · simpa [mkX, α_cell, h] using
                    compositeGLNode1D_mem_Ioo_cell zero_lt_one hNs q (α_rem ⟨i, h⟩)⟩
      simp_rw [SpaceTimeFEMFun.gradX_apply]
      rw [hderiv, σ.bc_zero r _ (hmkX_clos 1 (Set.right_mem_Icc.mpr zero_le_one))
          (Or.inr (by simp [mkX])),
        σ.bc_zero r _ (hmkX_clos 0 (Set.left_mem_Icc.mpr zero_le_one)) (Or.inl (by simp [mkX])),
        sub_self]
    rw [hfactor, h0, mul_zero]
  rw [show spaceTimeGLQuad T N_T N_s q (fun p ↦ σ.divX p) =
      ∑ r : Fin d, spaceTimeGLQuad T N_T N_s q (fun p ↦ (σ.comp r).gradX p r) by
    simp_rw [spaceTimeGLQuad_apply, SpaceTimeNormalZeroFEMFun.divX_def, Finset.mul_sum]
    exact Finset.sum_comm]
  exact Finset.sum_eq_zero fun r _ ↦ hcomp r

private def constOneFEMFun (T : ℝ) (d N_T N_s k : ℕ)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) : SpaceTimeFEMFun d T N_T N_s k where
  toFun p := @ite ℝ (p ∈ closure (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (Classical.propDecidable _) 1 0
  continuousOn_closure := continuousOn_const.congr fun p hp ↦ by
    classical exact ite_eq_left_iff.mpr fun h ↦ absurd hp h
  cell_mem_coordPoly := fun j α ↦ ⟨monomialFun 0,
    monomialFun_mem_coordPolySubmodule fun _ ↦ Nat.zero_le k, fun p hp ↦ by
      classical
      have hp_cl : p ∈ closure (spaceTimeBox T d : Set _) :=
        subset_closure (spaceTimeCellBox_le_spaceTimeBox hT hNT hNs j α hp)
      dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hp_cl h, monomialFun_def]; simp⟩
  eq_zero_of_notMem := fun p hp ↦ by classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hp

/-- Concrete `T = 2` counterexample for the literal space-time initial quadrature term:
for any `d`, `N_T ≥ 1`, `N_s ≥ 1`, `k ≥ 1`, `β : ℝ`, `r > 0`, with `M = 2`, `R = 1`,
`Γ = pairwiseReactionMatrix ![0] ![1]`, `V₁ = V₃ = 1`, `V₂ = 1`, `F = 0`,
`G(ρ) = ‖ρ - 1‖² / 2`, and `ρ⁰ = 1`, there exists a discrete triple `(z, Φ, zStar)` (`q = k + 1`)
that is a primal saddle point (`IsPrimalSaddle`) and repaired augmented-Lagrangian saddle point
(`IsAugSplitSaddle` for `systemAugSaddleLag`), yet is not a saddle point of
`systemAugSaddleLagLiteral`. -/
theorem exists_counterexample_systemAugSaddleLagLiteral (β : ℝ) {r : ℝ} (hr : 0 < r)
    (d : ℕ) {N_T N_s k : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (hk : 1 ≤ k) :
    let T : ℝ := 2; let hT : 0 < T := two_pos; let q : ℕ := k + 1
    let Γ : Matrix (Fin 2) (Fin 1) ℝ := pairwiseReactionMatrix ![0] ![1]
    let V₁ : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1; let V₃ : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
    let V₂ : Fin 1 → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ 1; let F : (Fin 2 → ℝ) → ℝ := fun _ ↦ 0
    let G : (Fin 2 → ℝ) → ℝ := fun ρ ↦ ((ρ 0 - 1) ^ 2 + (ρ 1 - 1) ^ 2) / 2
    let ρ0 : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 1
    ∃ (z : SystemDiscreteDual T 2 1 d N_T N_s q hT hNT hNs)
      (Φ : SystemDiscreteH1 T 2 d N_T N_s k hT hNT hNs)
      (zStar : SystemDiscreteDual T 2 1 d N_T N_s q hT hNT hNs),
      IsMassConservingMatrix Γ ∧
      IsPrimalSaddle (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G)
        (systemDiscreteOpCLM β T Γ hT hNT hNs) (systemInitCLM (q := q) ρ0 T hT hNT hNs) z Φ ∧
      IsAugSplitSaddle (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G)
        (systemDiscreteOpCLM β T Γ hT hNT hNs) (systemInitCLM (q := q) ρ0 T hT hNT hNs)
        r z Φ zStar ∧
      ¬ IsAugSplitSaddle (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G)
        (systemDiscreteOpCLM β T Γ hT hNT hNs) (systemInitLiteralCLM (q := q) ρ0 T hT hNT hNs)
        r z Φ zStar := by
  intro T hT q Γ V₁ V₃ V₂ F G ρ0
  have hq : 1 ≤ q := Nat.le_add_left 1 k; have hkq : k ≤ 2 * q := by dsimp [q]; omega
  let oneVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  let u₀ : SystemPointSpace 2 1 d := mkSystemPt oneVec 0 0 0
  let z : SystemDiscreteDual T 2 1 d N_T N_s q hT hNT hNs :=
    WithLp.toLp 2 (⟨fun _ ↦ u₀⟩, ⟨fun _ ↦ oneVec⟩)
  let Φ : SystemDiscreteH1 T 2 d N_T N_s k hT hNT hNs := 0
  let zStar : SystemDiscreteDual T 2 1 d N_T N_s q hT hNT hNs := 0
  have hG_c : ConvexOn ℝ (Set.pi univ fun _ : Fin 2 ↦ Ici (0 : ℝ)) G :=
    (convexOn_table2SqTerminal (by positivity : (0 : ℝ) ≤ 1 / 2) ![1, 1]).congr
      fun ρ _ ↦ by simp [G, Fin.sum_univ_two]; ring
  have hG_cont : ContinuousOn G (Set.pi univ fun _ : Fin 2 ↦ Ici (0 : ℝ)) :=
    ((((continuous_apply 0).sub continuous_const).pow 2).add
      (((continuous_apply 1).sub continuous_const).pow 2)).div_const 2 |>.continuousOn
  have hH_u0 : systemH V₁ V₃ V₂ F u₀ = 0 := by
    have hu0ρ : ∀ i : Fin 2, 0 ≤ u₀.ρ i := fun i ↦ by simp [u₀, oneVec]
    rw [systemH_of_nonneg _ _ _ _ hu0ρ]; simp [u₀, V₁, V₃, V₂, F]
  have hG_one : systemTermG G oneVec = 0 := by
    rw [systemTermG_of_nonneg _ (fun _ ↦ zero_le_one)]; simp [G, oneVec]
  have hPhi_z : systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G z = 0 := by
    rw [systemDiscretePhi_apply, weightedSumEReal_apply, weightedSumEReal_apply,
      Finset.sum_eq_zero fun _ _ ↦ by change _ * systemH V₁ V₃ V₂ F u₀ = 0; rw [hH_u0, mul_zero],
      Finset.sum_eq_zero fun _ _ ↦ by change _ * systemTermG G oneVec = 0; rw [hG_one, mul_zero],
      add_zero]
  have hsub : systemDiscreteOpCLM β T Γ hT hNT hNs (q := q) Φ ∈
      subdifferential (innerₗ _) (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G) z := by
    rw [show systemDiscreteOpCLM β T Γ hT hNT hNs (q := q) Φ = 0 from map_zero _,
      mem_subdifferential_iff]
    refine ⟨(isProper_systemDiscretePhi hT hNT hNs F G (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
      (fun _ ↦ zero_le_one)).ne_bot z, by rw [hPhi_z]; exact EReal.coe_ne_top 0, fun z' ↦ ?_⟩
    rw [hPhi_z, innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, zero_add,
      systemDiscretePhi_apply]
    refine add_nonneg (Finset.sum_nonneg fun idx _ ↦ mul_nonneg
      (EReal.coe_nonneg.mpr (spaceTimeGLWeight_pos hT hNT hNs q idx).le) ?_)
      (Finset.sum_nonneg fun ix _ ↦ mul_nonneg
        (EReal.coe_nonneg.mpr (spatialGLWeight_pos hNs q ix).le) ?_)
    · by_cases hρ : ∀ i : Fin 2, 0 ≤ ((WithLp.fst z').toFun idx).ρ i
      · change 0 ≤ systemH V₁ V₃ V₂ F ((WithLp.fst z').toFun idx)
        rw [systemH_of_nonneg _ _ _ _ hρ, show ((-F (fun i ↦ ((WithLp.fst z').toFun idx).ρ i) :
          ℝ) : EReal) = 0 by simp [F], add_zero]
        have h2 : (0 : EReal) ≤ ((2⁻¹ : ℝ) : EReal) := EReal.coe_nonneg.mpr (by positivity)
        exact add_nonneg (Finset.sum_nonneg fun i _ ↦ add_nonneg
          (mul_nonneg h2 (Convex.vectorPerspective_nonneg _ _))
          (mul_nonneg h2 (Convex.vectorPerspective_nonneg _ _)))
          (Finset.sum_nonneg fun p _ ↦ mul_nonneg h2 (Convex.vectorPerspective_nonneg _ _))
      · change 0 ≤ systemH V₁ V₃ V₂ F ((WithLp.fst z').toFun idx)
        rw [systemH_of_not_nonneg _ _ _ _ hρ]; exact le_top
    · by_cases hρ : ∀ i : Fin 2, 0 ≤ ((WithLp.snd z').toFun ix) i
      · change 0 ≤ systemTermG G ((WithLp.snd z').toFun ix)
        rw [systemTermG_of_nonneg _ hρ, ← EReal.coe_zero, EReal.coe_le_coe_iff]
        dsimp only [G]; positivity
      · change 0 ≤ systemTermG G ((WithLp.snd z').toFun ix)
        rw [systemTermG_of_not_nonneg _ hρ]; exact le_top
  have hlin : ∀ Ψ : SystemDiscreteH1 T 2 d N_T N_s k hT hNT hNs, ⟪z,
      systemDiscreteOpCLM β T Γ hT hNT hNs Ψ⟫_ℝ = systemInitCLM (q := q) ρ0 T hT hNT hNs Ψ := by
    intro Ψ; rw [WithLp.prod_inner_apply, WeightedPiL2.inner_eq, WeightedPiL2.inner_eq]
    have h1 : ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
        ⟪z.ofLp.1.toFun idx, (systemDiscreteOpCLM β T Γ hT hNT hNs Ψ).ofLp.1.toFun idx⟫_ℝ =
        ∑ i : Fin 2, spatialGLQuad N_s q
          (fun x ↦ (Ψ i).1.val (spaceTimePair T x) - (Ψ i).1.val (spaceTimePair 0 x)) := by
      rw [Finset.sum_congr rfl fun idx _ ↦ by
        change spaceTimeGLWeight T N_T N_s q idx *
          ⟪u₀, systemDiffOp β Γ (fun i ↦ (Ψ i).1.val, fun i ↦ (Ψ i).2.val)
            (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ =
          ∑ i : Fin 2, spaceTimeGLWeight T N_T N_s q idx *
            ((Ψ i).1.val.dt (spaceTimeGLNode T N_T N_s q idx) +
              β * (Ψ i).2.val.divX (spaceTimeGLNode T N_T N_s q idx))
        rw [inner_systemDiffOp_eq, Finset.sum_eq_zero fun q' _ ↦
          Finset.sum_eq_zero fun i _ ↦ by simp [u₀], add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hm0 : u₀.m i = 0 := by simp [u₀]
        have hn0 : u₀.n i = 0 := by simp [u₀]
        have hρ1 : u₀.ρ i = 1 := by simp [u₀, oneVec]
        rw [hm0, hn0, hρ1, inner_zero_left, inner_zero_left, add_zero, add_zero, one_mul],
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdiv0 := spaceTimeGLQuad_divX_eq_zero hT hNT hNs hq hkq (Ψ i).2.val
      have hsum : (∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
            ((Ψ.ofLp i).1.val.dt (spaceTimeGLNode T N_T N_s q idx) +
              β * (Ψ.ofLp i).2.val.divX (spaceTimeGLNode T N_T N_s q idx))) =
          spaceTimeGLQuad T N_T N_s q (fun p ↦ (Ψ i).1.val.dt p) +
          β * spaceTimeGLQuad T N_T N_s q (fun p ↦ (Ψ i).2.val.divX p) := by
        simp only [spaceTimeGLQuad_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum, hdiv0, mul_zero, add_zero, ← glQuad_line_deriv_eq_sub hT hNT hNs hq hkq]
    have h2 : ∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
        ⟪z.ofLp.2.toFun ix, (systemDiscreteOpCLM β T Γ hT hNT hNs Ψ).ofLp.2.toFun ix⟫_ℝ =
        ∑ i : Fin 2, spatialGLQuad N_s q (fun x ↦ - (Ψ i).1.val (spaceTimePair T x)) := by
      rw [Finset.sum_congr rfl fun ix _ ↦ by
        change spatialGLWeight N_s q ix * ⟪oneVec, WithLp.toLp 2 (fun i : Fin 2 ↦
            - (Ψ i).1.val (spaceTimePair T (spatialGLNode N_s q ix)))⟫_ℝ =
          ∑ i : Fin 2, spatialGLWeight N_s q ix *
            (- (Ψ i).1.val (spaceTimePair T (spatialGLNode N_s q ix)))
        rw [PiLp.inner_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [oneVec, RCLike.inner_apply, conj_trivial, mul_one], Finset.sum_comm]; rfl
    rw [h1, h2, ← Finset.sum_add_distrib, systemInitCLM_apply]
    have hcomb : (∑ i : Fin 2, (spatialGLQuad N_s q
          (fun x ↦ (Ψ i).1.val (spaceTimePair T x) - (Ψ i).1.val (spaceTimePair 0 x)) +
          spatialGLQuad N_s q (fun x ↦ - (Ψ i).1.val (spaceTimePair T x)))) =
        - ∑ i : Fin 2, spatialGLQuad N_s q (fun x ↦ (Ψ i).1.val (spaceTimePair 0 x)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← spatialGLQuad_add, show (fun x ↦ ((Ψ i).1.val (spaceTimePair T x) -
          (Ψ i).1.val (spaceTimePair 0 x)) + (- (Ψ i).1.val (spaceTimePair T x))) =
          fun x ↦ (-1 : ℝ) * (Ψ i).1.val (spaceTimePair 0 x) from by ext x; ring,
        spatialGLQuad_smul]; ring
    rw [hcomb]; congr 1; simp_rw [spatialGLQuad_apply]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ix _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [ρ0]
  have hprimal := isPrimalSaddle_iff_kkt.mpr ⟨hsub, hlin⟩
  have haug := (isSystemPrimalSaddle_and_eq_iff_isSystemAugSaddle β hr.le hT Γ hNT hNs
    (fun _ ↦ concaveOn_const 1 (convex_Ici 0)) (fun _ ↦ concaveOn_const 1 (convex_Ici 0))
    (fun _ ↦ concaveOn_const 1 (convex_pi fun _ _ ↦ convex_Ici 0))
    (concaveOn_const 0 (convex_pi fun _ _ ↦ convex_Ici 0))
    (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
    (fun _ ↦ continuousOn_const) (fun _ ↦ continuousOn_const) (fun _ ↦ continuousOn_const)
    continuousOn_const hG_c hG_cont ρ0 z Φ zStar).mp ⟨hprimal, (map_zero _).symm⟩
  refine ⟨z, Φ, zStar, isMassConservingMatrix_pairwiseReactionMatrix ![0] ![1],
    hprimal, haug, fun hbad ↦ ?_⟩
  obtain ⟨_, hlin_bad⟩ := (isDualSplitSaddle_iff_kkt.mp
    ((isDualSplitSaddle_iff_isAugSplitSaddle hr.le z Φ zStar).mpr hbad)).2
  let φ₁ := constOneFEMFun T d N_T N_s k hT hNT hNs
  let Ψ₀ : SystemDiscreteH1 T 2 d N_T N_s k hT hNT hNs := WithLp.toLp 2 fun _ ↦ (⟨φ₁⟩, 0)
  have hinit_val : systemInitCLM (q := q) ρ0 T hT hNT hNs Ψ₀ = -2 := by
    rw [systemInitCLM_apply, spatialGLQuad_apply]
    have hterm (ix : SNodeIdx d N_s q) : (∑ i : Fin 2, ρ0 i (spatialGLNode N_s q ix) *
        (Ψ₀ i).1.val (spaceTimePair 0 (spatialGLNode N_s q ix))) = 2 := by
      have hcl := spaceTimePair_mem_closure_spaceTimeBox hT (Set.left_mem_Icc.mpr hT.le)
        (subset_closure (spatialGLNode_mem_openBox hNs q ix))
      have h1 : φ₁ (spaceTimePair 0 (spatialGLNode N_s q ix)) = 1 := by
        classical
        change @ite ℝ (spaceTimePair 0 (spatialGLNode N_s q ix) ∈
            closure (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))))
          (Classical.propDecidable _) 1 0 = 1
        exact ite_eq_left_iff.mpr fun h ↦ absurd hcl h
      simp only [Ψ₀, ρ0, one_mul, Fin.sum_univ_two]
      change φ₁.toFun (spaceTimePair 0 _) + φ₁.toFun (spaceTimePair 0 _) = 2
      rw [show φ₁.toFun (spaceTimePair 0 (spatialGLNode N_s q ix)) = 1 from h1]; norm_num
    simp_rw [hterm, ← Finset.sum_mul, sum_spatialGLWeight hNs hq, one_mul]
  have hlit := hlin_bad Ψ₀
  rw [hlin Ψ₀, hinit_val, systemInitLiteralCLM_eq_smul ρ0 T hT hNT hNs hq, smul_apply,
    hinit_val, smul_eq_mul] at hlit
  norm_num [T] at hlit

end Papers.arxiv_2306_06287

end
end

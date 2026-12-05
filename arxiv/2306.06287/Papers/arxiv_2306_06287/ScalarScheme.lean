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

public import PaperLib.Analysis.Convex.MobilityPerspective
public import Papers.arxiv_2306_06287.EllipticStepA

/-!
# High-Order Finite Element Saddle-Point Scheme and Duality for Scalar MFC (§3.1)

Continuous, semi-discrete, and quadrature-discretized saddle-point formulations, nodal
Legendre–Fenchel duality, augmented Lagrangian equivalence, the literal `(SD-scalarh2)` dual
discrepancy, and the mean field planning specialization `(SD-scalarh3X)` from
`arXiv:2306.06287v1` (§3.1, §4), verified under standard Lean axioms.

## Source correspondence & errata

* `arXiv:2306.06287v1`, Section 3.1 (`model-scalar`–`SD-scalarh3`) and Section 4 (`SD-scalarh3X`).
* Erratum (`ams.tex:1419`, `(SD-scalarh2)`): literal `ℋ^*(u_h)` collapses `⨅ uStar` to `⊥`
  (`scalarDualSaddleLagLiteral_iInf_eq_bot_of_ne_zero`,
  `scalarDualSaddleLagLiteral_counterexample`); repaired `scalarDualSaddleLag` (`ℋ^*(u_h^*)`)
  satisfies `scalarSaddle_tfae`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2306_06287

open MeasureTheory TopologicalSpace FiniteElement Quadrature Set TauCeti AugmentedLagrangian
open scoped NNReal InnerProductSpace

/-! ### 1. Pointwise State Space and Nonlinear Convex Energies -/

/-- Pointwise Euclidean state space `ℝ × ℝ^d × ℝ × ℝ^d` for `u = (ρ, m, s, n)`. -/
abbrev ScalarPointSpace (d : ℕ) :=
  WithLp 2 (ℝ × WithLp 2 (EuclideanSpace ℝ (Fin d) × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))))

/-- Constructor assembling `(ρ, m, s, n)` in `ScalarPointSpace d`. -/
def mkScalarPt {d : ℕ} (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : ScalarPointSpace d :=
  WithLp.toLp 2 (ρ, WithLp.toLp 2 (m, WithLp.toLp 2 (s, n)))

/-- Definitional unfolding of `mkScalarPt`. -/
theorem mkScalarPt_def {d : ℕ} (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) :
    mkScalarPt ρ m s n = WithLp.toLp 2 (ρ, WithLp.toLp 2 (m, WithLp.toLp 2 (s, n))) := rfl

namespace ScalarPointSpace
variable {d : ℕ}

/-- Density component `ρ` of `u : ScalarPointSpace d`. -/
def ρ (u : ScalarPointSpace d) : ℝ := u.ofLp.1
/-- Flux component `m` of `u : ScalarPointSpace d`. -/
def m (u : ScalarPointSpace d) : EuclideanSpace ℝ (Fin d) := u.ofLp.2.ofLp.1
/-- Source component `s` of `u : ScalarPointSpace d`. -/
def s (u : ScalarPointSpace d) : ℝ := u.ofLp.2.ofLp.2.ofLp.1
/-- Auxiliary density-gradient component `n` of `u : ScalarPointSpace d`. -/
def n (u : ScalarPointSpace d) : EuclideanSpace ℝ (Fin d) := u.ofLp.2.ofLp.2.ofLp.2

/-- Componentwise extensionality on `ScalarPointSpace d`. -/
@[ext] theorem ext {u v : ScalarPointSpace d} (hρ : u.ρ = v.ρ) (hm : u.m = v.m)
    (hs : u.s = v.s) (hn : u.n = v.n) : u = v :=
  WithLp.ofLp_injective (p := 2) (Prod.ext hρ (WithLp.ofLp_injective (p := 2)
    (Prod.ext hm (WithLp.ofLp_injective (p := 2) (Prod.ext hs hn)))))

@[simp, grind =] theorem mk_eta (u : ScalarPointSpace d) : mkScalarPt u.ρ u.m u.s u.n = u := rfl
@[simp, grind =] theorem ρ_mk (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : (mkScalarPt ρ m s n).ρ = ρ := rfl
@[simp, grind =] theorem m_mk (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : (mkScalarPt ρ m s n).m = m := rfl
@[simp, grind =] theorem s_mk (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : (mkScalarPt ρ m s n).s = s := rfl
@[simp, grind =] theorem n_mk (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : (mkScalarPt ρ m s n).n = n := rfl
@[simp, grind =] theorem ρ_zero : (0 : ScalarPointSpace d).ρ = 0 := rfl
@[simp, grind =] theorem m_zero : (0 : ScalarPointSpace d).m = 0 := rfl
@[simp, grind =] theorem s_zero : (0 : ScalarPointSpace d).s = 0 := rfl
@[simp, grind =] theorem n_zero : (0 : ScalarPointSpace d).n = 0 := rfl
@[simp, grind =] theorem ρ_add (u v : ScalarPointSpace d) : (u + v).ρ = u.ρ + v.ρ := rfl
@[simp, grind =] theorem m_add (u v : ScalarPointSpace d) : (u + v).m = u.m + v.m := rfl
@[simp, grind =] theorem s_add (u v : ScalarPointSpace d) : (u + v).s = u.s + v.s := rfl
@[simp, grind =] theorem n_add (u v : ScalarPointSpace d) : (u + v).n = u.n + v.n := rfl
@[simp, grind =] theorem ρ_sub (u v : ScalarPointSpace d) : (u - v).ρ = u.ρ - v.ρ := rfl
@[simp, grind =] theorem m_sub (u v : ScalarPointSpace d) : (u - v).m = u.m - v.m := rfl
@[simp, grind =] theorem s_sub (u v : ScalarPointSpace d) : (u - v).s = u.s - v.s := rfl
@[simp, grind =] theorem n_sub (u v : ScalarPointSpace d) : (u - v).n = u.n - v.n := rfl
@[simp, grind =] theorem ρ_neg (u : ScalarPointSpace d) : (-u).ρ = -u.ρ := rfl
@[simp, grind =] theorem m_neg (u : ScalarPointSpace d) : (-u).m = -u.m := rfl
@[simp, grind =] theorem s_neg (u : ScalarPointSpace d) : (-u).s = -u.s := rfl
@[simp, grind =] theorem n_neg (u : ScalarPointSpace d) : (-u).n = -u.n := rfl
@[simp, grind =] theorem ρ_smul (c : ℝ) (u : ScalarPointSpace d) : (c • u).ρ = c * u.ρ := rfl
@[simp, grind =] theorem m_smul (c : ℝ) (u : ScalarPointSpace d) : (c • u).m = c • u.m := rfl
@[simp, grind =] theorem s_smul (c : ℝ) (u : ScalarPointSpace d) : (c • u).s = c * u.s := rfl
@[simp, grind =] theorem n_smul (c : ℝ) (u : ScalarPointSpace d) : (c • u).n = c • u.n := rfl

/-- Euclidean inner product on `ScalarPointSpace d`. -/
theorem inner_eq (u v : ScalarPointSpace d) :
    ⟪u, v⟫_ℝ = u.ρ * v.ρ + ⟪u.m, v.m⟫_ℝ + u.s * v.s + ⟪u.n, v.n⟫_ℝ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]; dsimp only [ρ, m, s, n]; ring

/-- Squared Euclidean norm on `ScalarPointSpace d`. -/
theorem norm_sq_eq (u : ScalarPointSpace d) :
    ‖u‖ ^ 2 = u.ρ ^ 2 + ‖u.m‖ ^ 2 + u.s ^ 2 + ‖u.n‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, ← sq, ← sq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

end ScalarPointSpace

private lemma coe_mul_ereal_ne_bot {c : ℝ} (hc : 0 < c) {x : EReal} (hx : x ≠ ⊥) :
    ((c : ℝ) : EReal) * x ≠ ⊥ := by
  induction x using EReal.rec <;> simp_all [EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul]

private lemma lsc_ereal_add {X : Type*} [TopologicalSpace X] {f g : X → EReal}
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (hfb : ∀ x, f x ≠ ⊥) (hgb : ∀ x, g x ≠ ⊥) : LowerSemicontinuous (fun x ↦ f x + g x) :=
  LowerSemicontinuous.add' hf hg fun x ↦ EReal.continuousAt_add (.inr (hgb x)) (.inl (hfb x))

private lemma lowerSemicontinuous_coe_mul_ereal {X : Type*} [TopologicalSpace X] {c : ℝ}
    (hc : 0 < c) {f : X → EReal} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun x ↦ ((c : ℝ) : EReal) * f x) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage] at hf ⊢; intro y; induction y with
  | top => simp
  | bot =>
    convert hf ⊥ using 1; ext x; simp only [mem_preimage, mem_Iic, le_bot_iff]
    induction f x using EReal.rec <;> simp [EReal.coe_mul_bot_of_pos hc,
      EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul, EReal.coe_ne_bot]
  | coe r =>
    convert hf ((r / c : ℝ) : EReal) using 1; ext x; simp only [mem_preimage, mem_Iic]
    induction f x using EReal.rec <;> simp [EReal.coe_mul_bot_of_pos hc,
      EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul, le_div_iff₀ hc, mul_comm]

private lemma convex_epigraph_ereal_add {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {f g : X → EReal} (hfb : ∀ x, f x ≠ ⊥) (hgb : ∀ x, g x ≠ ⊥)
    (hf : Convex ℝ {q : X × ℝ | f q.1 ≤ q.2}) (hg : Convex ℝ {q : X × ℝ | g q.1 ≤ q.2}) :
    Convex ℝ {q : X × ℝ | f q.1 + g q.1 ≤ q.2} := by
  rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ a b ha hb hab
  change f x₁ + g x₁ ≤ (y₁ : EReal) at h₁; change f x₂ + g x₂ ≤ (y₂ : EReal) at h₂
  have hfx₁ : f x₁ ≠ ⊤ := fun ht ↦ not_le.mpr (EReal.coe_lt_top y₁)
    (by rw [ht, EReal.top_add_of_ne_bot (hgb _)] at h₁; exact h₁)
  have hgx₁ : g x₁ ≠ ⊤ := fun ht ↦ not_le.mpr (EReal.coe_lt_top y₁)
    (by rw [ht, EReal.add_top_of_ne_bot (hfb _)] at h₁; exact h₁)
  have hfx₂ : f x₂ ≠ ⊤ := fun ht ↦ not_le.mpr (EReal.coe_lt_top y₂)
    (by rw [ht, EReal.top_add_of_ne_bot (hgb _)] at h₂; exact h₂)
  have hgx₂ : g x₂ ≠ ⊤ := fun ht ↦ not_le.mpr (EReal.coe_lt_top y₂)
    (by rw [ht, EReal.add_top_of_ne_bot (hfb _)] at h₂; exact h₂)
  have hc₁ := hf (x := (x₁, (f x₁).toReal)) (EReal.coe_toReal hfx₁ (hfb _)).ge
    (y := (x₂, (f x₂).toReal)) (EReal.coe_toReal hfx₂ (hfb _)).ge ha hb hab
  have hc₂ := hg (x := (x₁, (g x₁).toReal)) (EReal.coe_toReal hgx₁ (hgb _)).ge
    (y := (x₂, (g x₂).toReal)) (EReal.coe_toReal hgx₂ (hgb _)).ge ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hc₁ hc₂
  change f (a • x₁ + b • x₂) + g (a • x₁ + b • x₂) ≤ ((a * y₁ + b * y₂ : ℝ) : EReal)
  refine (add_le_add hc₁ hc₂).trans ?_
  rw [← EReal.coe_toReal hfx₁ (hfb _), ← EReal.coe_toReal hgx₁ (hgb _), ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h₁
  rw [← EReal.coe_toReal hfx₂ (hfb _), ← EReal.coe_toReal hgx₂ (hgb _), ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h₂
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]; nlinarith

private lemma convex_epigraph_withLp_prod_add {H₁ H₂ : Type*}
    [AddCommGroup H₁] [Module ℝ H₁] [AddCommGroup H₂] [Module ℝ H₂]
    {f : H₁ → EReal} {g : H₂ → EReal} (hfb : ∀ x, f x ≠ ⊥) (hgb : ∀ y, g y ≠ ⊥)
    (hf : Convex ℝ {q : H₁ × ℝ | f q.1 ≤ q.2}) (hg : Convex ℝ {q : H₂ × ℝ | g q.1 ≤ q.2}) :
    Convex ℝ {q : WithLp 2 (H₁ × H₂) × ℝ | f q.1.ofLp.1 + g q.1.ofLp.2 ≤ q.2} :=
  convex_epigraph_ereal_add
    (fun z : WithLp 2 (H₁ × H₂) ↦ hfb z.ofLp.1) (fun z : WithLp 2 (H₁ × H₂) ↦ hgb z.ofLp.2)
    (fun ⟨z₁, y₁⟩ hx ⟨z₂, y₂⟩ hy _ _ ha hb hab ↦
      hf (x := (z₁.ofLp.1, y₁)) hx (y := (z₂.ofLp.1, y₂)) hy ha hb hab)
    (fun ⟨z₁, y₁⟩ hx ⟨z₂, y₂⟩ hy _ _ ha hb hab ↦
      hg (x := (z₁.ofLp.2, y₁)) hx (y := (z₂.ofLp.2, y₂)) hy ha hb hab)

/-- Pointwise extended-real terminal energy `𝒢(ρ_T)` enforcing `0 ≤ ρ_T`. -/
def scalarTermG (G : ℝ → ℝ) (ρT : ℝ) : EReal := if 0 ≤ ρT then ((G ρT : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `scalarTermG`. -/
theorem scalarTermG_def (G : ℝ → ℝ) (ρT : ℝ) :
    scalarTermG G ρT = if 0 ≤ ρT then ((G ρT : ℝ) : EReal) else ⊤ := rfl

@[simp, grind =] theorem scalarTermG_of_nonneg (G : ℝ → ℝ) {ρT : ℝ} (hρ : 0 ≤ ρT) :
    scalarTermG G ρT = ((G ρT : ℝ) : EReal) := ite_eq_left_iff.mpr fun h ↦ absurd hρ h
@[simp, grind =] theorem scalarTermG_of_neg (G : ℝ → ℝ) {ρT : ℝ} (hρ : ρT < 0) :
    scalarTermG G ρT = ⊤ := ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hρ)

/-- `scalarTermG` never takes the value `⊥`. -/
theorem scalarTermG_ne_bot (G : ℝ → ℝ) (ρT : ℝ) : scalarTermG G ρT ≠ ⊥ := by
  rw [scalarTermG_def]; split_ifs <;> simp

/-- Properness of `scalarTermG`. -/
theorem isProper_scalarTermG (G : ℝ → ℝ) : IsProper (scalarTermG G) :=
  isProper_iff.mpr ⟨scalarTermG_ne_bot G, 0, by simp⟩

/-- Epigraph convexity of `scalarTermG` when `G` is convex on `[0, ∞)`. -/
theorem convex_epigraph_scalarTermG {G : ℝ → ℝ} (hG : ConvexOn ℝ (Ici (0 : ℝ)) G) :
    Convex ℝ {q : ℝ × ℝ | scalarTermG G q.1 ≤ q.2} := by
  rintro ⟨r₁, y₁⟩ h₁ ⟨r₂, y₂⟩ h₂ a b ha hb hab
  change scalarTermG G r₁ ≤ (y₁ : EReal) at h₁; change scalarTermG G r₂ ≤ (y₂ : EReal) at h₂
  change scalarTermG G (a * r₁ + b * r₂) ≤ ((a * y₁ + b * y₂ : ℝ) : EReal)
  have hr₁ : 0 ≤ r₁ := by_contra fun h ↦ by simp [scalarTermG_of_neg _ (not_le.mp h)] at h₁
  have hr₂ : 0 ≤ r₂ := by_contra fun h ↦ by simp [scalarTermG_of_neg _ (not_le.mp h)] at h₂
  rw [scalarTermG_of_nonneg _ hr₁, EReal.coe_le_coe_iff] at h₁
  rw [scalarTermG_of_nonneg _ hr₂, EReal.coe_le_coe_iff] at h₂
  rw [scalarTermG_of_nonneg _ (by positivity), EReal.coe_le_coe_iff]
  have hGc := hG.2 (mem_Ici.mpr hr₁) (mem_Ici.mpr hr₂) ha hb hab
  simp only [smul_eq_mul] at hGc; nlinarith

/-- Lower semicontinuity of `scalarTermG` when `G` is continuous on `[0, ∞)`. -/
theorem lowerSemicontinuous_scalarTermG {G : ℝ → ℝ} (hG : ContinuousOn G (Ici (0 : ℝ))) :
    LowerSemicontinuous (scalarTermG G) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y; induction y with
  | top => simp
  | bot => convert isClosed_empty using 1; ext r; by_cases hr : 0 ≤ r <;> simp [hr, scalarTermG_def]
  | coe c =>
    have hsub : {r : ℝ | scalarTermG G r ≤ (c : EReal)} = {r : ℝ | r ∈ Ici 0 ∧ G r ≤ c} := by
      ext r; by_cases hr : 0 ≤ r
      · simp [hr]
      · simp [hr, scalarTermG_of_neg _ (not_le.mp hr)]
    change IsClosed {r : ℝ | scalarTermG G r ≤ (c : EReal)}
    rw [hsub]; exact hG.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic

/-- Pointwise extended-real nonlinear perspective energy `ℋ(u)` on `ScalarPointSpace d`. -/
def scalarH (V₁ V₂ V₃ F : ℝ → ℝ) {d : ℕ} (u : ScalarPointSpace d) : EReal :=
  if 0 ≤ u.ρ then
    ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective u.m (V₁ u.ρ) +
    ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective u.s (V₂ u.ρ) +
    ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective u.n (V₃ u.ρ) + ((-F u.ρ : ℝ) : EReal)
  else ⊤

/-- Definitional unfolding of `scalarH`. -/
theorem scalarH_def (V₁ V₂ V₃ F : ℝ → ℝ) {d : ℕ} (u : ScalarPointSpace d) :
    scalarH V₁ V₂ V₃ F u = if 0 ≤ u.ρ then
      ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective u.m (V₁ u.ρ) +
      ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective u.s (V₂ u.ρ) +
      ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective u.n (V₃ u.ρ) + ((-F u.ρ : ℝ) : EReal)
      else ⊤ := rfl

@[simp, grind =] theorem scalarH_of_nonneg (V₁ V₂ V₃ F : ℝ → ℝ) {d : ℕ} {u : ScalarPointSpace d}
    (hρ : 0 ≤ u.ρ) : scalarH V₁ V₂ V₃ F u =
      ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective u.m (V₁ u.ρ) +
      ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective u.s (V₂ u.ρ) +
      ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective u.n (V₃ u.ρ) + ((-F u.ρ : ℝ) : EReal) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hρ h

@[simp, grind =] theorem scalarH_of_neg (V₁ V₂ V₃ F : ℝ → ℝ) {d : ℕ} {u : ScalarPointSpace d}
    (hρ : u.ρ < 0) : scalarH V₁ V₂ V₃ F u = ⊤ :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hρ)

/-- `scalarH` never takes the value `⊥`. -/
theorem scalarH_ne_bot (V₁ V₂ V₃ F : ℝ → ℝ) {d : ℕ} (u : ScalarPointSpace d) :
    scalarH V₁ V₂ V₃ F u ≠ ⊥ := by
  rw [scalarH_def]; split_ifs
  · have h2 : (0 : ℝ) < 2⁻¹ := inv_pos.mpr zero_lt_two
    exact EReal.add_ne_bot_iff.mpr ⟨EReal.add_ne_bot_iff.mpr ⟨EReal.add_ne_bot_iff.mpr
      ⟨coe_mul_ereal_ne_bot h2 (Convex.vectorPerspective_ne_bot _ _),
       coe_mul_ereal_ne_bot h2 (Convex.vectorPerspective_ne_bot _ _)⟩,
      coe_mul_ereal_ne_bot h2 (Convex.vectorPerspective_ne_bot _ _)⟩, EReal.coe_ne_bot _⟩
  · simp

private lemma scalarH_eq_sum_mobility (V₁ V₂ V₃ F : ℝ → ℝ) {d : ℕ} :
    scalarH V₁ V₂ V₃ F (d := d) = fun u ↦
      ((2⁻¹ : ℝ) : EReal) * Convex.mobilityPerspective (Ici 0) V₁ u.m u.ρ +
      ((2⁻¹ : ℝ) : EReal) * Convex.mobilityPerspective (Ici 0) V₂ u.s u.ρ +
      ((2⁻¹ : ℝ) : EReal) * Convex.mobilityPerspective (Ici 0) V₃ u.n u.ρ +
      scalarTermG (-F) u.ρ := by
  have h2 : (0 : ℝ) < 2⁻¹ := inv_pos.mpr zero_lt_two
  ext u; by_cases hρ : 0 ≤ u.ρ
  · have hm : u.ρ ∈ Ici (0 : ℝ) := hρ
    rw [scalarH_of_nonneg _ _ _ _ hρ, Convex.mobilityPerspective_of_mem V₁ u.m hm,
      Convex.mobilityPerspective_of_mem V₂ u.s hm, Convex.mobilityPerspective_of_mem V₃ u.n hm,
      scalarTermG_of_nonneg _ hρ, Pi.neg_apply]
  · have hm : u.ρ ∉ Ici (0 : ℝ) := hρ
    rw [scalarH_of_neg _ _ _ _ (not_le.mp hρ), Convex.mobilityPerspective_of_notMem V₁ u.m hm,
      Convex.mobilityPerspective_of_notMem V₂ u.s hm,
      Convex.mobilityPerspective_of_notMem V₃ u.n hm,
      scalarTermG_of_neg _ (not_le.mp hρ), EReal.coe_mul_top_of_pos h2]; simp

/-- Real-valued pointwise kinetic-reaction-diffusion energy density. -/
def scalarHReal (V₁ V₂ V₃ F : ℝ → ℝ) {d : ℕ} (u : ScalarPointSpace d) : ℝ :=
  ‖u.m‖ ^ 2 / (2 * V₁ u.ρ) + |u.s| ^ 2 / (2 * V₂ u.ρ) + ‖u.n‖ ^ 2 / (2 * V₃ u.ρ) - F u.ρ

/-- Definitional unfolding of `scalarHReal`. -/
theorem scalarHReal_def (V₁ V₂ V₃ F : ℝ → ℝ) {d : ℕ} (u : ScalarPointSpace d) :
    scalarHReal V₁ V₂ V₃ F u =
      ‖u.m‖ ^ 2 / (2 * V₁ u.ρ) + |u.s| ^ 2 / (2 * V₂ u.ρ) + ‖u.n‖ ^ 2 / (2 * V₃ u.ρ) - F u.ρ := rfl

@[simp, grind =] theorem scalarHReal_apply (V₁ V₂ V₃ F : ℝ → ℝ) {d : ℕ} (u : ScalarPointSpace d) :
    scalarHReal V₁ V₂ V₃ F u =
      ‖u.m‖ ^ 2 / (2 * V₁ u.ρ) + |u.s| ^ 2 / (2 * V₂ u.ρ) + ‖u.n‖ ^ 2 / (2 * V₃ u.ρ) - F u.ρ := rfl

/-- When `scalarH V₁ V₂ V₃ F u` is finite, it equals `(scalarHReal V₁ V₂ V₃ F u : EReal)`. -/
theorem scalarH_eq_coe_scalarHReal {V₁ V₂ V₃ F : ℝ → ℝ} {d : ℕ} {u : ScalarPointSpace d}
    (hfin : scalarH V₁ V₂ V₃ F u ≠ ⊤) :
    scalarH V₁ V₂ V₃ F u = ((scalarHReal V₁ V₂ V₃ F u : ℝ) : EReal) := by
  have hρ : 0 ≤ u.ρ := by_contra fun h ↦ hfin (scalarH_of_neg _ _ _ _ (not_le.mp h))
  rw [scalarH_of_nonneg _ _ _ _ hρ] at hfin ⊢
  have h2 : (0 : ℝ) < 2⁻¹ := inv_pos.mpr zero_lt_two
  have hterm : ∀ {E : Type} [NormedAddCommGroup E] (v : E) (t : ℝ),
      ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective v t ≠ ⊤ →
      ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective v t = ((‖v‖ ^ 2 / (2 * t) : ℝ) : EReal) := by
    intro E _ v t hvt
    have hvt' : Convex.vectorPerspective v t ≠ ⊤ := fun ht ↦ hvt (by
      rw [ht, EReal.coe_mul_top_of_pos h2])
    rcases (Convex.vectorPerspective_ne_top_iff v t).mp hvt' with ht | ⟨rfl, rfl⟩
    · rw [Convex.vectorPerspective_of_pos v ht, ← EReal.coe_mul, EReal.coe_eq_coe_iff]; ring
    · simp
  have hl : ∀ {a b : EReal}, b ≠ ⊥ → a + b ≠ ⊤ → a ≠ ⊤ := fun hb h ha ↦
    h (by rw [ha, EReal.top_add_of_ne_bot hb])
  have hr : ∀ {a b : EReal}, a ≠ ⊥ → a + b ≠ ⊤ → b ≠ ⊤ := fun ha h hb ↦
    h (by rw [hb, EReal.add_top_of_ne_bot ha])
  have hnb : ∀ {E : Type} [NormedAddCommGroup E] (v : E) (t : ℝ),
      ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective v t ≠ ⊥ := fun v t ↦
    coe_mul_ereal_ne_bot h2 (Convex.vectorPerspective_ne_bot v t)
  have h123 := hl (EReal.coe_ne_bot _) hfin
  have h12 := hl (hnb _ _) h123
  rw [hterm u.m _ (hl (hnb _ _) h12), hterm u.s _ (hr (hnb _ _) h12),
    hterm u.n _ (hr (EReal.add_ne_bot_iff.mpr ⟨hnb _ _, hnb _ _⟩) h123),
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff,
    scalarHReal_apply, Real.norm_eq_abs]; ring

/-- Properness of `scalarH` when `V₁ 0, V₂ 0, V₃ 0 ≥ 0`. -/
theorem isProper_scalarH {V₁ V₂ V₃ : ℝ → ℝ} (F : ℝ → ℝ) (d : ℕ)
    (hV₁ : 0 ≤ V₁ 0) (hV₂ : 0 ≤ V₂ 0) (hV₃ : 0 ≤ V₃ 0) :
    IsProper (scalarH V₁ V₂ V₃ F (d := d)) :=
  isProper_iff.mpr ⟨scalarH_ne_bot V₁ V₂ V₃ F, 0, by
    rw [scalarH_of_nonneg _ _ _ _ le_rfl]
    simp [Convex.vectorPerspective_zero_of_nonneg hV₁, Convex.vectorPerspective_zero_of_nonneg hV₂,
      Convex.vectorPerspective_zero_of_nonneg hV₃]⟩

private lemma convex_epigraph_half_mob_comp (d : ℕ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : ScalarPointSpace d →ₗ[ℝ] E) {V : ℝ → ℝ}
    (hV : ConcaveOn ℝ (Ici (0 : ℝ)) V) :
    Convex ℝ {q : ScalarPointSpace d × ℝ |
      ((2⁻¹ : ℝ) : EReal) * Convex.mobilityPerspective (Ici (0 : ℝ)) V (L q.1) q.1.ρ ≤ q.2} := by
  have h2 : (0 : ℝ) < 2⁻¹ := inv_pos.mpr zero_lt_two
  rintro ⟨u₁, y₁⟩ h₁ ⟨u₂, y₂⟩ h₂ a b ha hb hab
  have hle : ∀ {u : ScalarPointSpace d} {y : ℝ},
      ((2⁻¹ : ℝ) : EReal) * Convex.mobilityPerspective (Ici 0) V (L u) u.ρ ≤ (y : EReal) →
      Convex.mobilityPerspective (Ici 0) V (L u) u.ρ ≤ ((2 * y : ℝ) : EReal) := fun {u y} hy ↦ by
    have hnt : Convex.mobilityPerspective (Ici 0) V (L u) u.ρ ≠ ⊤ := fun ht ↦
      not_le.mpr (EReal.coe_lt_top y) (by rw [ht, EReal.coe_mul_top_of_pos h2] at hy; exact hy)
    have hnb := Convex.mobilityPerspective_ne_bot (Ici (0 : ℝ)) V (L u) u.ρ
    rw [← EReal.coe_toReal hnt hnb, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hy
    rw [← EReal.coe_toReal hnt hnb, EReal.coe_le_coe_iff]; linarith
  have hc := Convex.convex_epigraph_mobilityPerspective hV
    (x := ((L u₁, u₁.ρ), 2 * y₁)) (hle h₁) (y := ((L u₂, u₂.ρ), 2 * y₂)) (hle h₂) ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, ← map_smul, ← map_add] at hc
  change ((2⁻¹ : ℝ) : EReal) * Convex.mobilityPerspective (Ici 0) V (L (a • u₁ + b • u₂))
    (a * u₁.ρ + b * u₂.ρ) ≤ ((a * y₁ + b * y₂ : ℝ) : EReal)
  refine (mul_le_mul_of_nonneg_left hc (EReal.coe_nonneg.mpr h2.le)).trans ?_
  rw [← EReal.coe_mul, EReal.coe_le_coe_iff]; linarith

/-- Joint convexity of the epigraph of `scalarH` when `V₁, V₂, V₃, F` are concave on `[0, ∞)`. -/
theorem convex_epigraph_scalarH {V₁ V₂ V₃ F : ℝ → ℝ} {d : ℕ}
    (hV₁ : ConcaveOn ℝ (Ici (0 : ℝ)) V₁) (hV₂ : ConcaveOn ℝ (Ici (0 : ℝ)) V₂)
    (hV₃ : ConcaveOn ℝ (Ici (0 : ℝ)) V₃) (hF : ConcaveOn ℝ (Ici (0 : ℝ)) F) :
    Convex ℝ {q : ScalarPointSpace d × ℝ | scalarH V₁ V₂ V₃ F q.1 ≤ q.2} := by
  have h2 : (0 : ℝ) < 2⁻¹ := inv_pos.mpr zero_lt_two
  have hm := convex_epigraph_half_mob_comp d (EuclideanSpace ℝ (Fin d))
    ⟨⟨ScalarPointSpace.m, ScalarPointSpace.m_add⟩, ScalarPointSpace.m_smul⟩ hV₁
  have hs := convex_epigraph_half_mob_comp d ℝ
    ⟨⟨ScalarPointSpace.s, ScalarPointSpace.s_add⟩, ScalarPointSpace.s_smul⟩ hV₂
  have hn := convex_epigraph_half_mob_comp d (EuclideanSpace ℝ (Fin d))
    ⟨⟨ScalarPointSpace.n, ScalarPointSpace.n_add⟩, ScalarPointSpace.n_smul⟩ hV₃
  have hF' : Convex ℝ {q : ScalarPointSpace d × ℝ | scalarTermG (-F) q.1.ρ ≤ q.2} :=
    fun ⟨u₁, y₁⟩ h₁ ⟨u₂, y₂⟩ h₂ _ _ ha hb hab ↦
      convex_epigraph_scalarTermG hF.neg (x := (u₁.ρ, y₁)) h₁ (y := (u₂.ρ, y₂)) h₂ ha hb hab
  have hnb1 := fun u : ScalarPointSpace d ↦
    coe_mul_ereal_ne_bot h2 (Convex.mobilityPerspective_ne_bot (Ici 0) V₁ u.m u.ρ)
  have hnb2 := fun u : ScalarPointSpace d ↦
    coe_mul_ereal_ne_bot h2 (Convex.mobilityPerspective_ne_bot (Ici 0) V₂ u.s u.ρ)
  have hnb3 := fun u : ScalarPointSpace d ↦
    coe_mul_ereal_ne_bot h2 (Convex.mobilityPerspective_ne_bot (Ici 0) V₃ u.n u.ρ)
  rw [scalarH_eq_sum_mobility]
  exact convex_epigraph_ereal_add
    (fun u ↦ EReal.add_ne_bot_iff.mpr ⟨EReal.add_ne_bot_iff.mpr ⟨hnb1 u, hnb2 u⟩, hnb3 u⟩)
    (fun u ↦ scalarTermG_ne_bot (-F) u.ρ)
    (convex_epigraph_ereal_add (fun u ↦ EReal.add_ne_bot_iff.mpr ⟨hnb1 u, hnb2 u⟩) hnb3
      (convex_epigraph_ereal_add hnb1 hnb2 hm hs) hn) hF'

/-- Lower semicontinuity of `scalarH` when `V₁, V₂, V₃, F` are continuous on `[0, ∞)`. -/
theorem lowerSemicontinuous_scalarH {V₁ V₂ V₃ F : ℝ → ℝ} {d : ℕ}
    (hV₁ : ContinuousOn V₁ (Ici (0 : ℝ))) (hV₂ : ContinuousOn V₂ (Ici (0 : ℝ)))
    (hV₃ : ContinuousOn V₃ (Ici (0 : ℝ))) (hF : ContinuousOn F (Ici (0 : ℝ))) :
    LowerSemicontinuous (scalarH V₁ V₂ V₃ F (d := d)) := by
  have h2 : (0 : ℝ) < 2⁻¹ := inv_pos.mpr zero_lt_two
  have h0 : Continuous (WithLp.ofLp : ScalarPointSpace d → _) := WithLp.prod_continuous_ofLp 2 _ _
  have h1 : Continuous (fun u : ScalarPointSpace d ↦ u.ofLp.2.ofLp) :=
    (WithLp.prod_continuous_ofLp 2 _ _).comp (continuous_snd.comp h0)
  have h2' : Continuous (fun u : ScalarPointSpace d ↦ u.ofLp.2.ofLp.2.ofLp) :=
    (WithLp.prod_continuous_ofLp 2 _ _).comp (continuous_snd.comp h1)
  have hρc : Continuous (ScalarPointSpace.ρ (d := d)) := continuous_fst.comp h0
  have hlsc_c : ∀ {E : Type} [NormedAddCommGroup E] {V : ℝ → ℝ} (hV : ContinuousOn V (Ici 0))
      {L : ScalarPointSpace d → E} (hL : Continuous L), LowerSemicontinuous
        (fun u ↦ ((2⁻¹ : ℝ) : EReal) * Convex.mobilityPerspective (Ici 0) V (L u) u.ρ) := by
    intro E _ V hV L hL
    exact lowerSemicontinuous_coe_mul_ereal h2
      ((Convex.lowerSemicontinuous_mobilityPerspective isClosed_Ici hV).comp (hL.prodMk hρc))
  have hnb1 := fun u : ScalarPointSpace d ↦
    coe_mul_ereal_ne_bot h2 (Convex.mobilityPerspective_ne_bot (Ici 0) V₁ u.m u.ρ)
  have hnb2 := fun u : ScalarPointSpace d ↦
    coe_mul_ereal_ne_bot h2 (Convex.mobilityPerspective_ne_bot (Ici 0) V₂ u.s u.ρ)
  have hnb3 := fun u : ScalarPointSpace d ↦
    coe_mul_ereal_ne_bot h2 (Convex.mobilityPerspective_ne_bot (Ici 0) V₃ u.n u.ρ)
  rw [scalarH_eq_sum_mobility]
  exact lsc_ereal_add (lsc_ereal_add
    (lsc_ereal_add (hlsc_c hV₁ (continuous_fst.comp h1))
      (hlsc_c hV₂ (continuous_fst.comp h2')) hnb1 hnb2)
    (hlsc_c hV₃ (continuous_snd.comp h2'))
    (fun u ↦ EReal.add_ne_bot_iff.mpr ⟨hnb1 u, hnb2 u⟩) hnb3)
    ((lowerSemicontinuous_scalarTermG hF.neg).comp hρc)
    (fun u ↦ EReal.add_ne_bot_iff.mpr ⟨EReal.add_ne_bot_iff.mpr ⟨hnb1 u, hnb2 u⟩, hnb3 u⟩)
    (fun u ↦ scalarTermG_ne_bot (-F) u.ρ)

/-! ### 2. Continuous and Semi-Discrete FEM Saddle-Point Formulations -/

/-- Pointwise finite-element differential operator
`𝒟(Φ_h) = (∂_t φ_h + β ∇·σ_h, ∇φ_h, φ_h, σ_h)`. -/
def scalarDiffOp (β : ℝ) {d : ℕ} {T : ℝ} {N_T N_s k : ℕ}
    (Φ : SpaceTimeFEMFun d T N_T N_s k × SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : ScalarPointSpace d :=
  mkScalarPt (Φ.1.dt p + β * Φ.2.divX p) (Φ.1.gradX p) (Φ.1 p) (Φ.2 p)

/-- Definitional unfolding of `scalarDiffOp`. -/
theorem scalarDiffOp_def (β : ℝ) {d : ℕ} {T : ℝ} {N_T N_s k : ℕ}
    (Φ : SpaceTimeFEMFun d T N_T N_s k × SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) :
    scalarDiffOp β Φ p = mkScalarPt (Φ.1.dt p + β * Φ.2.divX p) (Φ.1.gradX p) (Φ.1 p) (Φ.2 p) := rfl

@[simp, grind =] theorem scalarDiffOp_ρ (β : ℝ) {d : ℕ} {T : ℝ} {N_T N_s k : ℕ}
    (Φ : SpaceTimeFEMFun d T N_T N_s k × SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : (scalarDiffOp β Φ p).ρ = Φ.1.dt p + β * Φ.2.divX p := rfl
@[simp, grind =] theorem scalarDiffOp_m (β : ℝ) {d : ℕ} {T : ℝ} {N_T N_s k : ℕ}
    (Φ : SpaceTimeFEMFun d T N_T N_s k × SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : (scalarDiffOp β Φ p).m = Φ.1.gradX p := rfl
@[simp, grind =] theorem scalarDiffOp_s (β : ℝ) {d : ℕ} {T : ℝ} {N_T N_s k : ℕ}
    (Φ : SpaceTimeFEMFun d T N_T N_s k × SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : (scalarDiffOp β Φ p).s = Φ.1 p := rfl
@[simp, grind =] theorem scalarDiffOp_n (β : ℝ) {d : ℕ} {T : ℝ} {N_T N_s k : ℕ}
    (Φ : SpaceTimeFEMFun d T N_T N_s k × SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : (scalarDiffOp β Φ p).n = Φ.2 p := rfl

/-- Continuous Sobolev weak differential operator `𝒟(φ, σ)`. -/
def scalarContDiffOp (β : ℝ) {T : ℝ} {d : ℕ} (φ : TauCeti.W1p volume (spaceTimeBox T d) 2)
    (σ : Fin d → TauCeti.W1p volume (spaceTimeBox T d) 2)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : ScalarPointSpace d :=
  mkScalarPt
    ((TauCeti.W1p.gradient φ : _ → _) p 0 +
      β * ∑ r : Fin d, (TauCeti.W1p.gradient (σ r) : _ → _) p r.succ)
    (WithLp.toLp 2 fun r : Fin d ↦ (TauCeti.W1p.gradient φ : _ → _) p r.succ)
    ((TauCeti.W1p.value φ : _ → ℝ) p)
    (WithLp.toLp 2 fun r : Fin d ↦ (TauCeti.W1p.value (σ r) : _ → ℝ) p)

/-- Expanded continuous saddle-point Lagrangian over `Ω_T = (0, T) × (0, 1)^d`. -/
def scalarContSaddleLagZ (β : ℝ) {T : ℝ} {d : ℕ} (V₁ V₂ V₃ F G : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin (d + 1)) → ScalarPointSpace d)
    (ρT ρ0 : EuclideanSpace ℝ (Fin d) → ℝ) (φ : TauCeti.W1p volume (spaceTimeBox T d) 2)
    (σ : Fin d → TauCeti.W1p volume (spaceTimeBox T d) 2)
    (φ0 φT : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ p in (spaceTimeBox T d : Set _), (‖(u p).m‖ ^ 2 / (2 * V₁ (u p).ρ) +
    |(u p).s| ^ 2 / (2 * V₂ (u p).ρ) + ‖(u p).n‖ ^ 2 / (2 * V₃ (u p).ρ) - F (u p).ρ)) -
  (∫ p in (spaceTimeBox T d : Set _),
    (((u p).ρ * (TauCeti.W1p.gradient φ : _ → _) p 0 +
      ⟪(u p).m, WithLp.toLp 2 fun r : Fin d ↦ (TauCeti.W1p.gradient φ : _ → _) p r.succ⟫_ℝ +
      (u p).s * (TauCeti.W1p.value φ : _ → ℝ) p) +
     (⟪(u p).n, WithLp.toLp 2 fun r : Fin d ↦ (TauCeti.W1p.value (σ r) : _ → ℝ) p⟫_ℝ +
      β * (u p).ρ * ∑ r : Fin d, (TauCeti.W1p.gradient (σ r) : _ → _) p r.succ))) +
  (∫ x in (openBox (0 : Fin d → ℝ) 1 : Set _), (ρT x * φT x - ρ0 x * φ0 x)) +
  (∫ x in (openBox (0 : Fin d → ℝ) 1 : Set _), G (ρT x))

/-- Collected continuous saddle-point Lagrangian via `scalarHReal` and `scalarContDiffOp`. -/
def scalarContSaddleLag (β : ℝ) {T : ℝ} {d : ℕ} (V₁ V₂ V₃ F G : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin (d + 1)) → ScalarPointSpace d)
    (ρT ρ0 : EuclideanSpace ℝ (Fin d) → ℝ) (φ : TauCeti.W1p volume (spaceTimeBox T d) 2)
    (σ : Fin d → TauCeti.W1p volume (spaceTimeBox T d) 2)
    (φ0 φT : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ p in (spaceTimeBox T d : Set _), scalarHReal V₁ V₂ V₃ F (u p)) -
  (∫ p in (spaceTimeBox T d : Set _), ⟪u p, scalarContDiffOp β φ σ p⟫_ℝ) +
  ((∫ x in (openBox (0 : Fin d → ℝ) 1 : Set _), G (ρT x)) +
   (∫ x in (openBox (0 : Fin d → ℝ) 1 : Set _), (ρT x * φT x - ρ0 x * φ0 x)))

/-- Algebraic equivalence between expanded and collected continuous saddle-point Lagrangians. -/
theorem scalarContSaddleLagZ_eq_scalarContSaddleLag (β : ℝ) {T : ℝ} {d : ℕ} (V₁ V₂ V₃ F G : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin (d + 1)) → ScalarPointSpace d)
    (ρT ρ0 : EuclideanSpace ℝ (Fin d) → ℝ) (φ : TauCeti.W1p volume (spaceTimeBox T d) 2)
    (σ : Fin d → TauCeti.W1p volume (spaceTimeBox T d) 2) (φ0 φT : EuclideanSpace ℝ (Fin d) → ℝ) :
    scalarContSaddleLagZ β V₁ V₂ V₃ F G u ρT ρ0 φ σ φ0 φT =
      scalarContSaddleLag β V₁ V₂ V₃ F G u ρT ρ0 φ σ φ0 φT := by
  dsimp only [scalarContSaddleLagZ, scalarContSaddleLag, scalarHReal]
  have hcongr : (∫ p in (spaceTimeBox T d : Set _),
      (((u p).ρ * (TauCeti.W1p.gradient φ : _ → _) p 0 +
        ⟪(u p).m, WithLp.toLp 2 fun r : Fin d ↦ (TauCeti.W1p.gradient φ : _ → _) p r.succ⟫_ℝ +
        (u p).s * (TauCeti.W1p.value φ : _ → ℝ) p) +
       (⟪(u p).n, WithLp.toLp 2 fun r : Fin d ↦ (TauCeti.W1p.value (σ r) : _ → ℝ) p⟫_ℝ +
        β * (u p).ρ * ∑ r : Fin d, (TauCeti.W1p.gradient (σ r) : _ → _) p r.succ))) =
      ∫ p in (spaceTimeBox T d : Set _), ⟪u p, scalarContDiffOp β φ σ p⟫_ℝ :=
    setIntegral_congr_fun (spaceTimeBox T d).isOpen.measurableSet fun p _ ↦ by
      dsimp only [scalarContDiffOp]
      simp only [ScalarPointSpace.inner_eq, ScalarPointSpace.ρ_mk, ScalarPointSpace.m_mk,
        ScalarPointSpace.s_mk, ScalarPointSpace.n_mk]; ring
  linarith [hcongr]

/-- Pointwise evaluation of `(ρ_h, m_h, s_h, n_h) ∈ [W_h^{k-1}]^{2d+2}` in `ScalarPointSpace d`. -/
def scalarDGFunPt {d : ℕ} {T : ℝ} {N_T N_s k : ℕ}
    (ρh sh : SpaceTimeDGFun d T N_T N_s k) (mh nh : Fin d → SpaceTimeDGFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : ScalarPointSpace d :=
  mkScalarPt (ρh p) (WithLp.toLp 2 fun r ↦ mh r p) (sh p) (WithLp.toLp 2 fun r ↦ nh r p)

/-- Semi-discrete finite-element saddle-point Lagrangian prior to numerical quadrature. -/
def scalarSemiDiscreteSaddleLag (β : ℝ) {d : ℕ} {T : ℝ} {N_T N_s k : ℕ} (V₁ V₂ V₃ F G : ℝ → ℝ)
    (ρh sh : SpaceTimeDGFun d T N_T N_s k) (mh nh : Fin d → SpaceTimeDGFun d T N_T N_s k)
    (ρTh : SpatialDGFun d N_s k) (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (Φh : SpaceTimeFEMFun d T N_T N_s k × SpaceTimeNormalZeroFEMFun d T N_T N_s k) : ℝ :=
  (∫ p in (spaceTimeBox T d : Set _), scalarHReal V₁ V₂ V₃ F (scalarDGFunPt ρh sh mh nh p)) -
  (∫ p in (spaceTimeBox T d : Set _), ⟪scalarDGFunPt ρh sh mh nh p, scalarDiffOp β Φh p⟫_ℝ) +
  ((∫ x in (openBox (0 : Fin d → ℝ) 1 : Set _), G (ρTh x)) +
   (∫ x in (openBox (0 : Fin d → ℝ) 1 : Set _),
    (ρTh x * Φh.1 (spaceTimePair T x) - ρ0 x * Φh.1 (spaceTimePair 0 x))))

/-- Almost-everywhere compatibility between `scalarContDiffOp` under `toW1p` / `toW1pVec` and
`scalarDiffOp`. -/
theorem scalarContDiffOp_toW1p_ae (β : ℝ) {T : ℝ} (hT : 0 < T) {d N_T N_s k : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (Φh : SpaceTimeFEMFun d T N_T N_s k × SpaceTimeNormalZeroFEMFun d T N_T N_s k) :
    scalarContDiffOp β (SpaceTimeFEMFun.toW1p hT hNT hNs Φh.1)
      (SpaceTimeNormalZeroFEMFun.toW1pVec hT hNT hNs Φh.2) =ᵐ[
      volume.restrict (spaceTimeBox T d : Set _)] scalarDiffOp β Φh := by
  filter_upwards [SpaceTimeFEMFun.value_toW1p_ae hT hNT hNs Φh.1,
    SpaceTimeFEMFun.gradient_toW1p_ae hT hNT hNs Φh.1,
    ae_all_iff.mpr fun r ↦ SpaceTimeFEMFun.value_toW1p_ae hT hNT hNs (Φh.2.comp r),
    ae_all_iff.mpr fun r ↦ SpaceTimeFEMFun.gradient_toW1p_ae hT hNT hNs (Φh.2.comp r)]
    with p hpv hpg hsv hsg
  apply ScalarPointSpace.ext
  · simp [scalarContDiffOp, hpg, hsg, SpaceTimeNormalZeroFEMFun.divX_def]
  · ext r; simp [scalarContDiffOp, hpg]
  · simp [scalarContDiffOp, hpv]
  · ext r; simp [scalarContDiffOp, hsv]

/-- Embedding finite-element arguments via `toLp`, `toW1p`, and `toW1pVec` identifies
`scalarSemiDiscreteSaddleLag` with `scalarContSaddleLag`. -/
theorem scalarSemiDiscreteSaddleLag_eq_scalarContSaddleLag (β : ℝ) {T : ℝ} (hT : 0 < T)
    {d N_T N_s k : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (hk : 1 ≤ k) (V₁ V₂ V₃ F G : ℝ → ℝ)
    (ρh sh : SpaceTimeDGFun d T N_T N_s k) (mh nh : Fin d → SpaceTimeDGFun d T N_T N_s k)
    (ρTh : SpatialDGFun d N_s k) (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (Φh : SpaceTimeFEMFun d T N_T N_s k × SpaceTimeNormalZeroFEMFun d T N_T N_s k) :
    scalarSemiDiscreteSaddleLag β V₁ V₂ V₃ F G ρh sh mh nh ρTh ρ0 Φh =
      scalarContSaddleLag β V₁ V₂ V₃ F G
        (fun p ↦ mkScalarPt (SpaceTimeDGFun.toLp hT hNT hNs hk ρh p)
          (WithLp.toLp 2 fun r ↦ SpaceTimeDGFun.toLp hT hNT hNs hk (mh r) p)
          (SpaceTimeDGFun.toLp hT hNT hNs hk sh p)
          (WithLp.toLp 2 fun r ↦ SpaceTimeDGFun.toLp hT hNT hNs hk (nh r) p))
        (SpatialDGFun.toLp hNs hk ρTh) ρ0
        (SpaceTimeFEMFun.toW1p hT hNT hNs Φh.1)
        (SpaceTimeNormalZeroFEMFun.toW1pVec hT hNT hNs Φh.2)
        (fun x ↦ Φh.1 (spaceTimePair 0 x)) (fun x ↦ Φh.1 (spaceTimePair T x)) := by
  have hu_ae : scalarDGFunPt ρh sh mh nh =ᵐ[volume.restrict (spaceTimeBox T d : Set _)]
      fun p ↦ mkScalarPt (SpaceTimeDGFun.toLp hT hNT hNs hk ρh p)
        (WithLp.toLp 2 fun r ↦ SpaceTimeDGFun.toLp hT hNT hNs hk (mh r) p)
        (SpaceTimeDGFun.toLp hT hNT hNs hk sh p)
        (WithLp.toLp 2 fun r ↦ SpaceTimeDGFun.toLp hT hNT hNs hk (nh r) p) := by
    filter_upwards [SpaceTimeDGFun.toLp_ae hT hNT hNs hk ρh,
      SpaceTimeDGFun.toLp_ae hT hNT hNs hk sh,
      ae_all_iff.mpr fun r ↦ SpaceTimeDGFun.toLp_ae hT hNT hNs hk (mh r),
      ae_all_iff.mpr fun r ↦ SpaceTimeDGFun.toLp_ae hT hNT hNs hk (nh r)] with p hρ hs hm hn
    apply ScalarPointSpace.ext <;> simp [scalarDGFunPt, hρ, hs, hm, hn]
  have hρT_ae := (SpatialDGFun.toLp_ae hNs hk ρTh).symm
  have hD_ae := (scalarContDiffOp_toW1p_ae β hT hNT hNs Φh).symm
  exact congrArg₂ (· + ·)
    (congrArg₂ (· - ·)
      (integral_congr_ae (hu_ae.mono fun p hp ↦ by dsimp only; rw [hp]))
      (integral_congr_ae ((hu_ae.and hD_ae).mono fun p ⟨hpu, hpD⟩ ↦ by dsimp only; rw [hpu, hpD])))
    (congrArg₂ (· + ·)
      (integral_congr_ae (hρT_ae.mono fun x hx ↦ by dsimp only; rw [hx]))
      (integral_congr_ae (hρT_ae.mono fun x hx ↦ by dsimp only; rw [hx])))

/-! ### 3. Finite-Element Hilbert Carriers, Quadrature Reduction, and Nodal Operators -/

/-- Finite-dimensional Hilbert space induced on `V` by an injective linear evaluation `eval`. -/
structure FEMEvalHilbert {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (eval : V →ₗ[ℝ] W) (heval : Function.Injective eval) where
  /-- Underlying finite-element function. -/
  val : V

namespace FEMEvalHilbert
section
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {eval : V →ₗ[ℝ] W} {heval : Function.Injective eval}

/-- Extensionality on `FEMEvalHilbert`. -/
@[ext] theorem ext {x y : FEMEvalHilbert eval heval} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- Zero element of `FEMEvalHilbert`. -/
instance instZero : Zero (FEMEvalHilbert eval heval) := ⟨⟨0⟩⟩
/-- Addition on `FEMEvalHilbert`. -/
instance instAdd : Add (FEMEvalHilbert eval heval) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
/-- Negation on `FEMEvalHilbert`. -/
instance instNeg : Neg (FEMEvalHilbert eval heval) := ⟨fun x ↦ ⟨-x.val⟩⟩
/-- Subtraction on `FEMEvalHilbert`. -/
instance instSub : Sub (FEMEvalHilbert eval heval) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
/-- Real scalar multiplication on `FEMEvalHilbert`. -/
instance instSMul : SMul ℝ (FEMEvalHilbert eval heval) := ⟨fun c x ↦ ⟨c • x.val⟩⟩

@[simp, grind =] theorem zero_val : (0 : FEMEvalHilbert eval heval).val = 0 := rfl
@[simp, grind =] theorem add_val (x y : FEMEvalHilbert eval heval) :
    (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem neg_val (x : FEMEvalHilbert eval heval) : (-x).val = -x.val := rfl
@[simp, grind =] theorem sub_val (x y : FEMEvalHilbert eval heval) :
    (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem smul_val (c : ℝ) (x : FEMEvalHilbert eval heval) :
    (c • x).val = c • x.val := rfl

/-- Additive group structure on `FEMEvalHilbert`. -/
instance instAddCommGroup : AddCommGroup (FEMEvalHilbert eval heval) where
  add_assoc _ _ _ := ext (add_assoc _ _ _); zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _); nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := ext (neg_add_cancel _); add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

/-- Real vector space structure on `FEMEvalHilbert`. -/
instance instModule : Module ℝ (FEMEvalHilbert eval heval) where
  one_smul _ := ext (one_smul _ _); mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _); smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _); zero_smul _ := ext (zero_smul _ _)

/-- Inner product core pulled back along `eval`. -/
@[implicit_reducible] def core (eval : V →ₗ[ℝ] W) (heval : Function.Injective eval) :
    InnerProductSpace.Core ℝ (FEMEvalHilbert eval heval) where
  inner x y := ⟪eval x.val, eval y.val⟫_ℝ
  conj_inner_symm _ _ := by simp only [starRingEnd_apply, star_trivial, real_inner_comm]
  re_inner_nonneg _ := by simp
  add_left x y z := by change ⟪eval (x.val + y.val), eval z.val⟫_ℝ = _; rw [map_add, inner_add_left]
  smul_left x y c := by
    change ⟪eval (c • x.val), eval y.val⟫_ℝ = _
    rw [map_smul, real_inner_smul_left, starRingEnd_apply, star_trivial]
  definite x hx := ext (heval (by
    change eval x.val = eval 0; rw [map_zero]; exact inner_self_eq_zero.mp hx))

/-- Normed additive group structure on `FEMEvalHilbert`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (FEMEvalHilbert eval heval) :=
  (core eval heval).toNormedAddCommGroup
/-- Inner product space structure on `FEMEvalHilbert`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (FEMEvalHilbert eval heval) :=
  InnerProductSpace.ofCore (core eval heval).toCore
/-- Finite-dimensionality of `FEMEvalHilbert`. -/
instance instFiniteDimensional [FiniteDimensional ℝ W] :
    FiniteDimensional ℝ (FEMEvalHilbert eval heval) :=
  FiniteDimensional.of_injective ⟨⟨fun x ↦ eval x.val, fun _ _ ↦ map_add eval _ _⟩,
    fun _ _ ↦ map_smul eval _ _⟩ fun _ _ h ↦ ext (heval h)
/-- Completeness of `FEMEvalHilbert`. -/
instance instCompleteSpace [FiniteDimensional ℝ W] :
    CompleteSpace (FEMEvalHilbert eval heval) := FiniteDimensional.completeSpace ℝ _

@[simp] theorem inner_eq (x y : FEMEvalHilbert eval heval) :
    ⟪x, y⟫_ℝ = ⟪eval x.val, eval y.val⟫_ℝ := rfl

end
end FEMEvalHilbert

/-- Finite-dimensional Hilbert space structure on `V_h^k` via `(k + 1)`-point GL evaluation. -/
abbrev ScalarFEMHilbert (T : ℝ) (d N_T N_s k : ℕ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :=
  FEMEvalHilbert (evalSpaceTimeFEMGL (d := d) (T := T) (N_T := N_T) (N_s := N_s) (k := k))
    (injective_evalSpaceTimeFEMGL hT hNT hNs)

/-- Finite-dimensional Hilbert space structure on `[V_h^k]_0^d` via `(k + 1)`-point GL
evaluation. -/
abbrev ScalarNormalZeroFEMHilbert (T : ℝ) (d N_T N_s k : ℕ)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :=
  FEMEvalHilbert (evalNormalZeroFEMGL (d := d) (T := T) (N_T := N_T) (N_s := N_s) (k := k))
    (injective_evalNormalZeroFEMGL hT hNT hNs)

/-- Discrete conforming multiplier product space `V_h^k × [V_h^k]_0^d`. -/
abbrev ScalarDiscreteH1 (T : ℝ) (d N_T N_s k : ℕ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :=
  ScalarFEMHilbert T d N_T N_s k hT hNT hNs × ScalarNormalZeroFEMHilbert T d N_T N_s k hT hNT hNs

/-- Quadrature-weighted discrete physical/dual Hilbert space on `q`-point Gauss–Legendre nodes. -/
abbrev ScalarDiscreteDual (T : ℝ) (d N_T N_s q : ℕ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :=
  WithLp 2
    (WeightedPiL2 (spaceTimeGLWeight (d := d) T N_T N_s q)
      (spaceTimeGLWeight_pos (d := d) hT hNT hNs q) (ScalarPointSpace d) ×
     WeightedPiL2 (spatialGLWeight (d := d) N_s q) (spatialGLWeight_pos (d := d) hNs q) ℝ)

/-- Nodal evaluation of `(ρ_h, m_h, s_h, n_h) ∈ [W_h^{k-1}]^{2d+2}` at space-time node `idx`. -/
def scalarDGNodal {d : ℕ} {T : ℝ} {N_T N_s k : ℕ}
    (ρh sh : SpaceTimeDGFun d T N_T N_s k) (mh nh : Fin d → SpaceTimeDGFun d T N_T N_s k)
    (idx : STNodeIdx d N_T N_s k) : ScalarPointSpace d :=
  mkScalarPt (ρh.coeffs idx) (WithLp.toLp 2 fun r ↦ (mh r).coeffs idx)
    (sh.coeffs idx) (WithLp.toLp 2 fun r ↦ (nh r).coeffs idx)

/-- Exact nodal quadrature decoupling for `(ρ_h, m_h, s_h, n_h) ∈ [W_h^{k-1}]^{2d+2}`. -/
theorem scalarSTQuad_nodal_reduction {T : ℝ} (hT : 0 < T) {d N_T N_s k : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (f : ScalarPointSpace d → ℝ)
    (ρh sh : SpaceTimeDGFun d T N_T N_s k) (mh nh : Fin d → SpaceTimeDGFun d T N_T N_s k) :
    spaceTimeGLQuad T N_T N_s k (fun p ↦ f (scalarDGFunPt ρh sh mh nh p)) =
      ∑ idx : STNodeIdx d N_T N_s k,
        spaceTimeGLWeight T N_T N_s k idx * f (scalarDGNodal ρh sh mh nh idx) :=
  Finset.sum_congr rfl fun idx _ ↦ by
    simp only [scalarDGFunPt, SpaceTimeDGFun.eval_node hT hNT hNs, scalarDGNodal]

/-- Total quadrature-weighted discrete convex objective `Φ_h(u_h, ρ_{T,h})`. -/
def scalarDiscretePhi (T : ℝ) {d N_T N_s q : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (V₁ V₂ V₃ F G : ℝ → ℝ) (z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs) : EReal :=
  weightedSumEReal _ _ (fun _ ↦ scalarH V₁ V₂ V₃ F) z.ofLp.1 +
  weightedSumEReal _ _ (fun _ ↦ scalarTermG G) z.ofLp.2

/-- Definitional unfolding of `scalarDiscretePhi`. -/
theorem scalarDiscretePhi_def (T : ℝ) {d N_T N_s q : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (V₁ V₂ V₃ F G : ℝ → ℝ) (z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs) :
    scalarDiscretePhi T hT hNT hNs V₁ V₂ V₃ F G z =
      weightedSumEReal _ _ (fun _ ↦ scalarH V₁ V₂ V₃ F) z.ofLp.1 +
      weightedSumEReal _ _ (fun _ ↦ scalarTermG G) z.ofLp.2 := rfl

/-- Properness of `scalarDiscretePhi` when `V₁ 0, V₂ 0, V₃ 0 ≥ 0`. -/
theorem isProper_scalarDiscretePhi {T : ℝ} (hT : 0 < T) {d N_T N_s q : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) {V₁ V₂ V₃ : ℝ → ℝ} (F G : ℝ → ℝ)
    (hV₁ : 0 ≤ V₁ 0) (hV₂ : 0 ≤ V₂ 0) (hV₃ : 0 ≤ V₃ 0) :
    IsProper (scalarDiscretePhi T hT hNT hNs V₁ V₂ V₃ F G (d := d) (q := q)) := by
  have h1 := isProper_weightedSumEReal (w := spaceTimeGLWeight (d := d) T N_T N_s q)
    (hw := spaceTimeGLWeight_pos hT hNT hNs q) fun _ ↦ isProper_scalarH F d hV₁ hV₂ hV₃
  have h2 := isProper_weightedSumEReal (w := spatialGLWeight (d := d) N_s q)
    (hw := spatialGLWeight_pos hNs q) fun _ ↦ isProper_scalarTermG G
  obtain ⟨u₀, hu₀⟩ := h1.exists_ne_top; obtain ⟨v₀, hv₀⟩ := h2.exists_ne_top
  exact isProper_iff.mpr ⟨fun _ ↦ EReal.add_ne_bot_iff.mpr ⟨h1.ne_bot _, h2.ne_bot _⟩,
    WithLp.toLp 2 (u₀, v₀), EReal.add_ne_top hu₀ hv₀⟩

/-- Epigraph convexity of `scalarDiscretePhi` under concavity of `V₁, V₂, V₃, F` and convexity of
`G`. -/
theorem convex_epigraph_scalarDiscretePhi {T : ℝ} (hT : 0 < T) {d N_T N_s q : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) {V₁ V₂ V₃ F G : ℝ → ℝ}
    (hV₁ : ConcaveOn ℝ (Ici (0 : ℝ)) V₁) (hV₂ : ConcaveOn ℝ (Ici (0 : ℝ)) V₂)
    (hV₃ : ConcaveOn ℝ (Ici (0 : ℝ)) V₃) (hF : ConcaveOn ℝ (Ici (0 : ℝ)) F)
    (hV₁_0 : 0 ≤ V₁ 0) (hV₂_0 : 0 ≤ V₂ 0) (hV₃_0 : 0 ≤ V₃ 0)
    (hG : ConvexOn ℝ (Ici (0 : ℝ)) G) :
    Convex ℝ {p : ScalarDiscreteDual T d N_T N_s q hT hNT hNs × ℝ |
      scalarDiscretePhi T hT hNT hNs V₁ V₂ V₃ F G p.1 ≤ p.2} :=
  convex_epigraph_withLp_prod_add
    (fun u ↦ weightedSumEReal_ne_bot (fun _ ↦ scalarH_ne_bot V₁ V₂ V₃ F) u)
    (fun v ↦ weightedSumEReal_ne_bot (fun _ ↦ scalarTermG_ne_bot G) v)
    (convex_epigraph_weightedSumEReal (fun _ ↦ isProper_scalarH F d hV₁_0 hV₂_0 hV₃_0)
      fun _ ↦ convex_epigraph_scalarH hV₁ hV₂ hV₃ hF)
    (convex_epigraph_weightedSumEReal (fun _ ↦ isProper_scalarTermG G)
      fun _ ↦ convex_epigraph_scalarTermG hG)

/-- Lower semicontinuity of `scalarDiscretePhi` when `V₁, V₂, V₃, F, G` are continuous on
`[0, ∞)`. -/
theorem lowerSemicontinuous_scalarDiscretePhi {T : ℝ} (hT : 0 < T) {d N_T N_s q : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) {V₁ V₂ V₃ F G : ℝ → ℝ}
    (hV₁_0 : 0 ≤ V₁ 0) (hV₂_0 : 0 ≤ V₂ 0) (hV₃_0 : 0 ≤ V₃ 0)
    (hV₁ : ContinuousOn V₁ (Ici (0 : ℝ))) (hV₂ : ContinuousOn V₂ (Ici (0 : ℝ)))
    (hV₃ : ContinuousOn V₃ (Ici (0 : ℝ))) (hF : ContinuousOn F (Ici (0 : ℝ)))
    (hG : ContinuousOn G (Ici (0 : ℝ))) :
    LowerSemicontinuous (scalarDiscretePhi T hT hNT hNs V₁ V₂ V₃ F G (d := d) (q := q)) :=
  lsc_ereal_add
    ((lowerSemicontinuous_weightedSumEReal (fun _ ↦ isProper_scalarH F d hV₁_0 hV₂_0 hV₃_0)
      fun _ ↦ lowerSemicontinuous_scalarH hV₁ hV₂ hV₃ hF).comp
      (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)))
    ((lowerSemicontinuous_weightedSumEReal (fun _ ↦ isProper_scalarTermG G)
      fun _ ↦ lowerSemicontinuous_scalarTermG hG).comp
      (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)))
    (fun _ ↦ weightedSumEReal_ne_bot (fun _ ↦ scalarH_ne_bot V₁ V₂ V₃ F) _)
    (fun _ ↦ weightedSumEReal_ne_bot (fun _ ↦ scalarTermG_ne_bot G) _)

/-- Exact nodal Fenchel conjugate decoupling of `scalarDiscretePhi`. -/
theorem fenchelConjugate_scalarDiscretePhi {T : ℝ} (hT : 0 < T) {d N_T N_s q : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) {V₁ V₂ V₃ : ℝ → ℝ} (F G : ℝ → ℝ)
    (hV₁ : 0 ≤ V₁ 0) (hV₂ : 0 ≤ V₂ 0) (hV₃ : 0 ≤ V₃ 0)
    (zStar : ScalarDiscreteDual T d N_T N_s q hT hNT hNs) :
    fenchelConjugate (innerₗ _) (scalarDiscretePhi T hT hNT hNs V₁ V₂ V₃ F G) zStar =
      (∑ idx : STNodeIdx d N_T N_s q, ((spaceTimeGLWeight T N_T N_s q idx : ℝ) : EReal) *
        fenchelConjugate (innerₗ (ScalarPointSpace d)) (scalarH V₁ V₂ V₃ F)
          (zStar.ofLp.1.toFun idx)) +
      (∑ ix : SNodeIdx d N_s q, ((spatialGLWeight N_s q ix : ℝ) : EReal) *
        fenchelConjugate (innerₗ ℝ) (scalarTermG G) (zStar.ofLp.2.toFun ix)) := by
  have hH := isProper_scalarH F d hV₁ hV₂ hV₃; have hG := isProper_scalarTermG G
  change fenchelConjugate (innerₗ _) (fun z ↦ _ + _) zStar = _
  rw [fenchelConjugate_withLp_prod_add
      (isProper_weightedSumEReal fun _ ↦ hH) (isProper_weightedSumEReal fun _ ↦ hG),
    fenchelConjugate_weightedSumEReal (fun _ ↦ hH),
    fenchelConjugate_weightedSumEReal (fun _ ↦ hG)]

/-- Discrete nodal linear operator `Λ_h(φ_h, σ_h) = (𝒟(φ_h, σ_h)(node), -φ_h(T, node))`. -/
def scalarDiscreteOpLinear (β T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    ScalarDiscreteH1 T d N_T N_s k hT hNT hNs →ₗ[ℝ]
      ScalarDiscreteDual T d N_T N_s q hT hNT hNs where
  toFun Φ := WithLp.toLp 2
    (⟨fun idx ↦ scalarDiffOp β (Φ.1.val, Φ.2.val) (spaceTimeGLNode T N_T N_s q idx)⟩,
     ⟨fun ix ↦ - Φ.1.val (spaceTimePair T (spatialGLNode N_s q ix))⟩)
  map_add' Φ Ψ := WithLp.ofLp_injective (p := 2) (Prod.ext
    (WeightedPiL2.ext fun idx ↦ by
      have hp := spaceTimeGLNode_mem_cell hT hNT hNs q idx.1.1 idx.1.2 idx.2.1 idx.2.2
      apply ScalarPointSpace.ext <;>
        simp [scalarDiffOp, SpaceTimeFEMFun.dt_add_of_mem_cell _ _ idx.1.1 idx.2.1 hp,
          SpaceTimeNormalZeroFEMFun.divX_add_of_mem_cell _ _ idx.1.1 idx.2.1 hp,
          SpaceTimeFEMFun.gradX_add_of_mem_cell _ _ idx.1.1 idx.2.1 hp]; ring)
    (WeightedPiL2.ext fun ix ↦ by
      change -((Φ.1.val + Ψ.1.val) _) = -(Φ.1.val _) + -(Ψ.1.val _); simp; ring))
  map_smul' c Φ := WithLp.ofLp_injective (p := 2) (Prod.ext
    (WeightedPiL2.ext fun idx ↦ by
      have hp := spaceTimeGLNode_mem_cell hT hNT hNs q idx.1.1 idx.1.2 idx.2.1 idx.2.2
      apply ScalarPointSpace.ext <;>
        simp [scalarDiffOp, SpaceTimeFEMFun.dt_smul_of_mem_cell c _ idx.1.1 idx.2.1 hp,
          SpaceTimeNormalZeroFEMFun.divX_smul_of_mem_cell c _ idx.1.1 idx.2.1 hp,
          SpaceTimeFEMFun.gradX_smul_of_mem_cell c _ idx.1.1 idx.2.1 hp]; ring)
    (WeightedPiL2.ext fun ix ↦ by change -((c • Φ.1.val) _) = c • -(Φ.1.val _); simp))

/-- Continuous linear map form of `scalarDiscreteOpLinear`. -/
def scalarDiscreteOpCLM (β T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    ScalarDiscreteH1 T d N_T N_s k hT hNT hNs →L[ℝ]
      ScalarDiscreteDual T d N_T N_s q hT hNT hNs :=
  (scalarDiscreteOpLinear β T hT hNT hNs).toContinuousLinearMap

@[simp, grind =] theorem scalarDiscreteOpCLM_fst_toFun (β T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs) (idx : STNodeIdx d N_T N_s q) :
    (WithLp.fst (scalarDiscreteOpCLM β T hT hNT hNs Φ)).toFun idx =
      scalarDiffOp β (Φ.1.val, Φ.2.val) (spaceTimeGLNode T N_T N_s q idx) := rfl

@[simp, grind =] theorem scalarDiscreteOpCLM_snd_toFun (β T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs) (ix : SNodeIdx d N_s q) :
    (WithLp.snd (scalarDiscreteOpCLM β T hT hNT hNs Φ)).toFun ix =
      - Φ.1.val (spaceTimePair T (spatialGLNode N_s q ix)) := rfl

/-- Discrete initial-density linear functional `ℓ_h(φ_h, σ_h) = -⟨ρ⁰ φ_h(0, ·)⟩_h`. -/
def scalarInitLinear {d N_T N_s q k : ℕ} (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    ScalarDiscreteH1 T d N_T N_s k hT hNT hNs →ₗ[ℝ] ℝ where
  toFun Φ := - spatialGLQuad N_s q (fun x ↦ ρ0 x * Φ.1.val (spaceTimePair 0 x))
  map_add' Φ Ψ := by
    rw [show (fun x ↦ ρ0 x * (Φ + Ψ).1.val (spaceTimePair 0 x)) =
        fun x ↦ ρ0 x * Φ.1.val (spaceTimePair 0 x) + ρ0 x * Ψ.1.val (spaceTimePair 0 x) by
      ext x; simp [mul_add], spatialGLQuad_add]; ring
  map_smul' c Φ := by
    rw [show (fun x ↦ ρ0 x * (c • Φ).1.val (spaceTimePair 0 x)) =
        fun x ↦ c * (ρ0 x * Φ.1.val (spaceTimePair 0 x)) by ext x; simp; ring,
      spatialGLQuad_smul, RingHom.id_apply, smul_eq_mul]; ring

/-- Continuous linear functional form of `scalarInitLinear`. -/
def scalarInitCLM {d N_T N_s q k : ℕ} (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    StrongDual ℝ (ScalarDiscreteH1 T d N_T N_s k hT hNT hNs) :=
  (scalarInitLinear (q := q) ρ0 T hT hNT hNs).toContinuousLinearMap

@[simp, grind =] theorem scalarInitCLM_apply {d N_T N_s q k : ℕ}
    (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs) :
    scalarInitCLM (q := q) ρ0 T hT hNT hNs Φ =
      - spatialGLQuad N_s q (fun x ↦ ρ0 x * Φ.1.val (spaceTimePair 0 x)) := rfl

/-! ### 4. Discrete Saddle-Point Chain, Literal Discrepancy, and Mean Field Planning -/

/-- Quadrature-discretized primal-dual Lagrangian `L_h(z, Φ_h)`. -/
def scalarPrimalSaddleLag (β T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (V₁ V₂ V₃ F G : ℝ → ℝ) (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs) : EReal :=
  primalLag (scalarDiscretePhi T hT hNT hNs V₁ V₂ V₃ F G)
    (scalarDiscreteOpCLM β T hT hNT hNs) (scalarInitCLM (q := q) ρ0 T hT hNT hNs) z Φ

/-- Repaired quadrature-discretized dual split Lagrangian with `ℋ^*(u_h^*)` and `𝒢^*(ρ_{T,h}^*)`. -/
def scalarDualSaddleLag (β T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (V₁ V₂ V₃ F G : ℝ → ℝ) (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs)
    (zStar : ScalarDiscreteDual T d N_T N_s q hT hNT hNs) : EReal :=
  dualSplitLag (scalarDiscretePhi T hT hNT hNs V₁ V₂ V₃ F G)
    (scalarDiscreteOpCLM β T hT hNT hNs) (scalarInitCLM (q := q) ρ0 T hT hNT hNs) z Φ zStar

/-- Quadrature-discretized augmented Lagrangian with penalty parameter `r`. -/
def scalarAugSaddleLag (β r T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (V₁ V₂ V₃ F G : ℝ → ℝ) (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs)
    (zStar : ScalarDiscreteDual T d N_T N_s q hT hNT hNs) : EReal :=
  augSplitLag (scalarDiscretePhi T hT hNT hNs V₁ V₂ V₃ F G)
    (scalarDiscreteOpCLM β T hT hNT hNs) (scalarInitCLM (q := q) ρ0 T hT hNT hNs) r z Φ zStar

/-- Explicit nodal expansion of `scalarAugSaddleLag` matching the discrete augmented Lagrangian. -/
theorem scalarAugSaddleLag_eq_sum (β r T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    {V₁ V₂ V₃ : ℝ → ℝ} (F G : ℝ → ℝ) (hV₁ : 0 ≤ V₁ 0) (hV₂ : 0 ≤ V₂ 0) (hV₃ : 0 ≤ V₃ 0)
    (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs)
    (zStar : ScalarDiscreteDual T d N_T N_s q hT hNT hNs) :
    scalarAugSaddleLag β r T hT hNT hNs V₁ V₂ V₃ F G ρ0 z Φ zStar =
      (∑ idx : STNodeIdx d N_T N_s q, ((spaceTimeGLWeight T N_T N_s q idx : ℝ) : EReal) *
        fenchelConjugate (innerₗ (ScalarPointSpace d)) (scalarH V₁ V₂ V₃ F)
          (zStar.ofLp.1.toFun idx)) +
      (∑ ix : SNodeIdx d N_s q, ((spatialGLWeight N_s q ix : ℝ) : EReal) *
        fenchelConjugate (innerₗ ℝ) (scalarTermG G) (zStar.ofLp.2.toFun ix)) +
      (((∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
          ⟪z.ofLp.1.toFun idx, scalarDiffOp β (Φ.1.val, Φ.2.val)
            (spaceTimeGLNode T N_T N_s q idx) - zStar.ofLp.1.toFun idx⟫_ℝ) +
        (∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix * (- z.ofLp.2.toFun ix *
          (Φ.1.val (spaceTimePair T (spatialGLNode N_s q ix)) + zStar.ofLp.2.toFun ix))) +
        spatialGLQuad N_s q (fun x ↦ ρ0 x * Φ.1.val (spaceTimePair 0 x)) : ℝ) : EReal) +
      (((r / 2) * (∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
          ‖scalarDiffOp β (Φ.1.val, Φ.2.val) (spaceTimeGLNode T N_T N_s q idx) -
            zStar.ofLp.1.toFun idx‖ ^ 2) +
        (r / 2) * (∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
          (Φ.1.val (spaceTimePair T (spatialGLNode N_s q ix)) +
            zStar.ofLp.2.toFun ix) ^ 2) : ℝ) : EReal) := by
  have hprod : ∀ {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
      [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] (x d : WithLp 2 (H₁ × H₂)),
      ⟪x, d⟫_ℝ = ⟪x.ofLp.1, d.ofLp.1⟫_ℝ + ⟪x.ofLp.2, d.ofLp.2⟫_ℝ ∧
      ‖d‖ ^ 2 = ‖d.ofLp.1‖ ^ 2 + ‖d.ofLp.2‖ ^ 2 := fun x d ↦
    ⟨WithLp.prod_inner_apply x d, WithLp.prod_norm_sq_eq_of_L2 d⟩
  dsimp only [scalarAugSaddleLag]
  rw [augSplitLag_def, dualSplitLag_def,
    fenchelConjugate_scalarDiscretePhi hT hNT hNs F G hV₁ hV₂ hV₃,
    (hprod z _).1, (hprod z _).2]
  congr 1
  · congr 1; rw [EReal.coe_eq_coe_iff, WeightedPiL2.inner_eq, WeightedPiL2.inner_eq,
      scalarInitCLM_apply]
    have h1 : ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
        ⟪z.ofLp.1.toFun idx, (scalarDiscreteOpCLM β T hT hNT hNs Φ - zStar).ofLp.1.toFun idx⟫_ℝ =
        ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
          ⟪z.ofLp.1.toFun idx, scalarDiffOp β (Φ.1.val, Φ.2.val)
            (spaceTimeGLNode T N_T N_s q idx) - zStar.ofLp.1.toFun idx⟫_ℝ := rfl
    have h2 : ∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
        ⟪z.ofLp.2.toFun ix, (scalarDiscreteOpCLM β T hT hNT hNs Φ - zStar).ofLp.2.toFun ix⟫_ℝ =
        ∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix * (- z.ofLp.2.toFun ix *
          (Φ.1.val (spaceTimePair T (spatialGLNode N_s q ix)) + zStar.ofLp.2.toFun ix)) :=
      Finset.sum_congr rfl fun ix _ ↦ by
        change _ * ⟪z.ofLp.2.toFun ix, - Φ.1.val _ - zStar.ofLp.2.toFun ix⟫_ℝ = _
        simp only [RCLike.inner_apply, conj_trivial]; ring
    rw [h1, h2]; ring
  · rw [EReal.coe_eq_coe_iff, WeightedPiL2.norm_sq_eq, WeightedPiL2.norm_sq_eq]
    have h1 : ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
        ‖(scalarDiscreteOpCLM β T hT hNT hNs Φ - zStar).ofLp.1.toFun idx‖ ^ 2 =
        ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
          ‖scalarDiffOp β (Φ.1.val, Φ.2.val) (spaceTimeGLNode T N_T N_s q idx) -
            zStar.ofLp.1.toFun idx‖ ^ 2 := rfl
    have h2 : ∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
        ‖(scalarDiscreteOpCLM β T hT hNT hNs Φ - zStar).ofLp.2.toFun ix‖ ^ 2 =
        ∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
          (Φ.1.val (spaceTimePair T (spatialGLNode N_s q ix)) + zStar.ofLp.2.toFun ix) ^ 2 :=
      Finset.sum_congr rfl fun ix _ ↦ by
        change _ * ‖- Φ.1.val _ - zStar.ofLp.2.toFun ix‖ ^ 2 = _
        rw [Real.norm_eq_abs, sq_abs]; ring
    rw [h1, h2]; ring

/-- Space-time quadrature-weighted nodal Hilbert space for mean field planning. -/
abbrev ScalarPlanningDual (T : ℝ) (d N_T N_s q : ℕ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :=
  WeightedPiL2 (spaceTimeGLWeight (d := d) T N_T N_s q)
    (spaceTimeGLWeight_pos (d := d) hT hNT hNs q) (ScalarPointSpace d)

/-- Space-time discrete convex objective `Φ_{plan}(u_h) = ⟪ℋ(u_h)⟫_h` for mean field planning. -/
def scalarPlanningPhi (T : ℝ) {d N_T N_s q : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (V₁ V₂ V₃ F : ℝ → ℝ) (u : ScalarPlanningDual T d N_T N_s q hT hNT hNs) : EReal :=
  weightedSumEReal _ _ (fun _ ↦ scalarH V₁ V₂ V₃ F) u

/-- Space-time nodal operator `Λ_{plan}(φ_h, σ_h) = 𝒟(φ_h, σ_h)(node)` for mean field planning. -/
def scalarPlanningOpCLM (β T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    ScalarDiscreteH1 T d N_T N_s k hT hNT hNs →L[ℝ]
      ScalarPlanningDual T d N_T N_s q hT hNT hNs :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
      (scalarDiscreteOpCLM β T hT hNT hNs))

/-- Prescribed initial-terminal linear map for mean field planning. -/
def scalarPlanningInitLinear {d N_T N_s q k : ℕ} (ρ0 ρ1 : EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    ScalarDiscreteH1 T d N_T N_s k hT hNT hNs →ₗ[ℝ] ℝ where
  toFun Φ := spatialGLQuad N_s q
    (fun x ↦ ρ1 x * Φ.1.val (spaceTimePair T x) - ρ0 x * Φ.1.val (spaceTimePair 0 x))
  map_add' Φ Ψ := by
    rw [show (fun x ↦ ρ1 x * (Φ + Ψ).1.val (spaceTimePair T x) -
        ρ0 x * (Φ + Ψ).1.val (spaceTimePair 0 x)) =
        fun x ↦ (ρ1 x * Φ.1.val (spaceTimePair T x) - ρ0 x * Φ.1.val (spaceTimePair 0 x)) +
          (ρ1 x * Ψ.1.val (spaceTimePair T x) - ρ0 x * Ψ.1.val (spaceTimePair 0 x)) by
      ext x; simp; ring, spatialGLQuad_add]
  map_smul' c Φ := by
    rw [show (fun x ↦ ρ1 x * (c • Φ).1.val (spaceTimePair T x) -
        ρ0 x * (c • Φ).1.val (spaceTimePair 0 x)) =
        fun x ↦ c * (ρ1 x * Φ.1.val (spaceTimePair T x) -
          ρ0 x * Φ.1.val (spaceTimePair 0 x)) by ext x; simp; ring,
      spatialGLQuad_smul, RingHom.id_apply, smul_eq_mul]

/-- Prescribed initial-terminal functional `⟨ρ¹ φ_h(T, ·) - ρ⁰ φ_h(0, ·)⟩_h` for mean field
planning. -/
def scalarPlanningInitCLM {d N_T N_s q k : ℕ} (ρ0 ρ1 : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    StrongDual ℝ (ScalarDiscreteH1 T d N_T N_s k hT hNT hNs) :=
  (scalarPlanningInitLinear (q := q) ρ0 ρ1 T hT hNT hNs).toContinuousLinearMap

@[simp, grind =] theorem scalarPlanningInitCLM_apply {d N_T N_s q k : ℕ}
    (ρ0 ρ1 : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs) :
    scalarPlanningInitCLM (q := q) ρ0 ρ1 T hT hNT hNs Φ = spatialGLQuad N_s q
      (fun x ↦ ρ1 x * Φ.1.val (spaceTimePair T x) - ρ0 x * Φ.1.val (spaceTimePair 0 x)) := rfl

/-- Mean field planning augmented Lagrangian with prescribed boundary densities `ρ⁰` and `ρ¹`. -/
def scalarPlanningAugLag (β r T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (V₁ V₂ V₃ F : ℝ → ℝ) (ρ0 ρ1 : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ScalarPlanningDual T d N_T N_s q hT hNT hNs)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs)
    (uStar : ScalarPlanningDual T d N_T N_s q hT hNT hNs) : EReal :=
  (∑ idx : STNodeIdx d N_T N_s q, ((spaceTimeGLWeight T N_T N_s q idx : ℝ) : EReal) *
    fenchelConjugate (innerₗ (ScalarPointSpace d)) (scalarH V₁ V₂ V₃ F) (uStar.toFun idx)) +
  (((∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
      ⟪u.toFun idx, scalarDiffOp β (Φ.1.val, Φ.2.val) (spaceTimeGLNode T N_T N_s q idx) -
        uStar.toFun idx⟫_ℝ) +
    spatialGLQuad N_s q
      (fun x ↦ - ρ1 x * Φ.1.val (spaceTimePair T x) + ρ0 x * Φ.1.val (spaceTimePair 0 x)) : ℝ) :
    EReal) +
  (((r / 2) * (∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
      ‖scalarDiffOp β (Φ.1.val, Φ.2.val) (spaceTimeGLNode T N_T N_s q idx) -
        uStar.toFun idx‖ ^ 2) : ℝ) : EReal)

/-- Identification of `scalarPlanningAugLag` with `augSplitLag` on `ScalarPlanningDual`. -/
theorem scalarPlanningAugLag_eq_augSplitLag (β r T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    {V₁ V₂ V₃ : ℝ → ℝ} (F : ℝ → ℝ) (hV₁ : 0 ≤ V₁ 0) (hV₂ : 0 ≤ V₂ 0) (hV₃ : 0 ≤ V₃ 0)
    (ρ0 ρ1 : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ScalarPlanningDual T d N_T N_s q hT hNT hNs)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs)
    (uStar : ScalarPlanningDual T d N_T N_s q hT hNT hNs) :
    scalarPlanningAugLag β r T hT hNT hNs V₁ V₂ V₃ F ρ0 ρ1 u Φ uStar =
      augSplitLag (scalarPlanningPhi T hT hNT hNs V₁ V₂ V₃ F)
        (scalarPlanningOpCLM β T hT hNT hNs) (scalarPlanningInitCLM (q := q) ρ0 ρ1 T hT hNT hNs)
        r u Φ uStar := by
  dsimp only [scalarPlanningAugLag]
  change _ = augSplitLag (weightedSumEReal _ _ (fun _ ↦ scalarH V₁ V₂ V₃ F)) _ _ r u Φ uStar
  rw [augSplitLag_def, dualSplitLag_def,
    fenchelConjugate_weightedSumEReal (fun _ ↦ isProper_scalarH F d hV₁ hV₂ hV₃)]
  congr 1
  · congr 1; rw [EReal.coe_eq_coe_iff, WeightedPiL2.inner_eq, scalarPlanningInitCLM_apply]
    have hsp : spatialGLQuad N_s q
        (fun x ↦ - ρ1 x * Φ.1.val (spaceTimePair T x) + ρ0 x * Φ.1.val (spaceTimePair 0 x)) =
        - spatialGLQuad N_s q
          (fun x ↦ ρ1 x * Φ.1.val (spaceTimePair T x) - ρ0 x * Φ.1.val (spaceTimePair 0 x)) := by
      simp only [spatialGLQuad_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsp]; rfl
  · rw [EReal.coe_eq_coe_iff, WeightedPiL2.norm_sq_eq]; rfl

section DualityChain
variable (β : ℝ) {r T : ℝ} (hr : 0 ≤ r) (hT : 0 < T) {d N_T N_s q k : ℕ}
  (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) {V₁ V₂ V₃ F G : ℝ → ℝ}
  (hV₁ : ConcaveOn ℝ (Ici (0 : ℝ)) V₁) (hV₂ : ConcaveOn ℝ (Ici (0 : ℝ)) V₂)
  (hV₃ : ConcaveOn ℝ (Ici (0 : ℝ)) V₃) (hF : ConcaveOn ℝ (Ici (0 : ℝ)) F)
  (hV₁_0 : 0 ≤ V₁ 0) (hV₂_0 : 0 ≤ V₂ 0) (hV₃_0 : 0 ≤ V₃ 0)
  (hV₁_c : ContinuousOn V₁ (Ici (0 : ℝ))) (hV₂_c : ContinuousOn V₂ (Ici (0 : ℝ)))
  (hV₃_c : ContinuousOn V₃ (Ici (0 : ℝ))) (hF_c : ContinuousOn F (Ici (0 : ℝ)))
include hr hV₁ hV₂ hV₃ hF hV₁_0 hV₂_0 hV₃_0 hV₁_c hV₂_c hV₃_c hF_c

/-- Saddle-point equivalence for the mean field planning augmented Lagrangian (`r ≥ 0`). -/
theorem scalarPlanningSaddle_iff (ρ0 ρ1 : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ScalarPlanningDual T d N_T N_s q hT hNT hNs)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs)
    (uStar : ScalarPlanningDual T d N_T N_s q hT hNT hNs) :
    (IsPrimalSaddle (scalarPlanningPhi T hT hNT hNs V₁ V₂ V₃ F)
        (scalarPlanningOpCLM β T hT hNT hNs)
        (scalarPlanningInitCLM (q := q) ρ0 ρ1 T hT hNT hNs) u Φ ∧
      uStar = scalarPlanningOpCLM β T hT hNT hNs Φ) ↔
      IsAugSplitSaddle (scalarPlanningPhi T hT hNT hNs V₁ V₂ V₃ F)
        (scalarPlanningOpCLM β T hT hNT hNs)
        (scalarPlanningInitCLM (q := q) ρ0 ρ1 T hT hNT hNs) r u Φ uStar :=
  (isPrimalSaddle_and_eq_iff_isDualSplitSaddle
    (isProper_weightedSumEReal fun _ ↦ isProper_scalarH F d hV₁_0 hV₂_0 hV₃_0)
    (convex_epigraph_weightedSumEReal (fun _ ↦ isProper_scalarH F d hV₁_0 hV₂_0 hV₃_0)
      fun _ ↦ convex_epigraph_scalarH hV₁ hV₂ hV₃ hF)
    (lowerSemicontinuous_weightedSumEReal (fun _ ↦ isProper_scalarH F d hV₁_0 hV₂_0 hV₃_0)
      fun _ ↦ lowerSemicontinuous_scalarH hV₁_c hV₂_c hV₃_c hF_c)
    (scalarPlanningOpCLM β T hT hNT hNs)
    (scalarPlanningInitCLM (q := q) ρ0 ρ1 T hT hNT hNs) u Φ uStar).trans
    (isDualSplitSaddle_iff_isAugSplitSaddle hr u Φ uStar)

variable (hG : ConvexOn ℝ (Ici (0 : ℝ)) G) (hG_c : ContinuousOn G (Ici (0 : ℝ)))
  (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ)
include hG hG_c

/-- Three-way saddle-point equivalence between the discrete primal-dual scheme, the repaired dual
split scheme, and the augmented Lagrangian scheme for `0 ≤ r`. -/
theorem scalarSaddle_tfae
    (z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs)
    (zStar : ScalarDiscreteDual T d N_T N_s q hT hNT hNs) :
    List.TFAE
      [IsPrimalSaddle (scalarDiscretePhi T hT hNT hNs V₁ V₂ V₃ F G)
          (scalarDiscreteOpCLM β T hT hNT hNs) (scalarInitCLM (q := q) ρ0 T hT hNT hNs) z Φ ∧
        zStar = scalarDiscreteOpCLM β T hT hNT hNs Φ,
       IsDualSplitSaddle (scalarDiscretePhi T hT hNT hNs V₁ V₂ V₃ F G)
          (scalarDiscreteOpCLM β T hT hNT hNs) (scalarInitCLM (q := q) ρ0 T hT hNT hNs) z Φ zStar,
       IsAugSplitSaddle (scalarDiscretePhi T hT hNT hNs V₁ V₂ V₃ F G)
          (scalarDiscreteOpCLM β T hT hNT hNs) (scalarInitCLM (q := q) ρ0 T hT hNT hNs)
          r z Φ zStar] :=
  isPrimalSaddle_tfae
    (isProper_scalarDiscretePhi hT hNT hNs F G hV₁_0 hV₂_0 hV₃_0)
    (convex_epigraph_scalarDiscretePhi hT hNT hNs hV₁ hV₂ hV₃ hF hV₁_0 hV₂_0 hV₃_0 hG)
    (lowerSemicontinuous_scalarDiscretePhi hT hNT hNs hV₁_0 hV₂_0 hV₃_0 hV₁_c hV₂_c hV₃_c hF_c hG_c)
    (scalarDiscreteOpCLM β T hT hNT hNs) (scalarInitCLM (q := q) ρ0 T hT hNT hNs) hr z Φ zStar

/-- Direct equivalence between primal saddle points and augmented-Lagrangian saddle points. -/
theorem isScalarPrimalSaddle_and_eq_iff_isScalarAugSaddle
    (z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs)
    (zStar : ScalarDiscreteDual T d N_T N_s q hT hNT hNs) :
    (IsPrimalSaddle (scalarDiscretePhi T hT hNT hNs V₁ V₂ V₃ F G)
        (scalarDiscreteOpCLM β T hT hNT hNs) (scalarInitCLM (q := q) ρ0 T hT hNT hNs) z Φ ∧
      zStar = scalarDiscreteOpCLM β T hT hNT hNs Φ) ↔
      IsAugSplitSaddle (scalarDiscretePhi T hT hNT hNs V₁ V₂ V₃ F G)
        (scalarDiscreteOpCLM β T hT hNT hNs) (scalarInitCLM (q := q) ρ0 T hT hNT hNs)
        r z Φ zStar :=
  (isPrimalSaddle_and_eq_iff_isDualSplitSaddle
    (isProper_scalarDiscretePhi hT hNT hNs F G hV₁_0 hV₂_0 hV₃_0)
    (convex_epigraph_scalarDiscretePhi hT hNT hNs hV₁ hV₂ hV₃ hF hV₁_0 hV₂_0 hV₃_0 hG)
    (lowerSemicontinuous_scalarDiscretePhi hT hNT hNs hV₁_0 hV₂_0 hV₃_0 hV₁_c hV₂_c hV₃_c hF_c hG_c)
    (scalarDiscreteOpCLM β T hT hNT hNs) (scalarInitCLM (q := q) ρ0 T hT hNT hNs) z Φ zStar).trans
    (isDualSplitSaddle_iff_isAugSplitSaddle hr z Φ zStar)

end DualityChain

/-- Literal dual split Lagrangian with `ℋ^*(u_h)` in place of `ℋ^*(u_h^*)`. -/
def scalarDualSaddleLagLiteral (β T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (V₁ V₂ V₃ F G : ℝ → ℝ) (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs)
    (zStar : ScalarDiscreteDual T d N_T N_s q hT hNT hNs) : EReal :=
  (∑ idx : STNodeIdx d N_T N_s q, ((spaceTimeGLWeight T N_T N_s q idx : ℝ) : EReal) *
    fenchelConjugate (innerₗ (ScalarPointSpace d)) (scalarH V₁ V₂ V₃ F) (z.ofLp.1.toFun idx)) +
  (∑ ix : SNodeIdx d N_s q, ((spatialGLWeight N_s q ix : ℝ) : EReal) *
    fenchelConjugate (innerₗ ℝ) (scalarTermG G) (zStar.ofLp.2.toFun ix)) +
  ((⟪z, scalarDiscreteOpCLM β T hT hNT hNs Φ - zStar⟫_ℝ -
    scalarInitCLM (q := q) ρ0 T hT hNT hNs Φ : ℝ) : EReal)

/-- For any nonzero primal space-time node vector `z.ofLp.1 ≠ 0` with finite nodal conjugates,
taking `⨅ uStar` of `scalarDualSaddleLagLiteral` collapses to `⊥`. -/
theorem scalarDualSaddleLagLiteral_iInf_eq_bot_of_ne_zero (β T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    {V₁ V₂ V₃ : ℝ → ℝ} (F G : ℝ → ℝ) (hV₁ : 0 ≤ V₁ 0) (hV₂ : 0 ≤ V₂ 0) (hV₃ : 0 ≤ V₃ 0)
    (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs) (hu : z.ofLp.1 ≠ 0)
    (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs)
    (ρTStar : WeightedPiL2 (spatialGLWeight (d := d) N_s q) (spatialGLWeight_pos hNs q) ℝ)
    (hH_nt : ∀ idx, fenchelConjugate (innerₗ (ScalarPointSpace d))
      (scalarH V₁ V₂ V₃ F) (z.ofLp.1.toFun idx) ≠ ⊤)
    (hG_nt : ∀ ix, fenchelConjugate (innerₗ ℝ) (scalarTermG G) (ρTStar.toFun ix) ≠ ⊤) :
    (⨅ uStar : WeightedPiL2 (spaceTimeGLWeight (d := d) T N_T N_s q)
        (spaceTimeGLWeight_pos hT hNT hNs q) (ScalarPointSpace d),
      scalarDualSaddleLagLiteral β T hT hNT hNs V₁ V₂ V₃ F G ρ0 z Φ
        (WithLp.toLp 2 (uStar, ρTStar))) = ⊥ := by
  have hH_prop := isProper_scalarH F d hV₁ hV₂ hV₃; have hG_prop := isProper_scalarTermG G
  set fcH := fenchelConjugate (innerₗ _)
    (weightedSumEReal _ _ (fun _ ↦ scalarH V₁ V₂ V₃ F)) z.ofLp.1
  set fcG := fenchelConjugate (innerₗ _)
    (weightedSumEReal _ _ (fun _ ↦ scalarTermG G)) ρTStar
  have hfcH_nb : fcH ≠ ⊥ := fenchelConjugate_ne_bot (innerₗ _)
    (isProper_weightedSumEReal fun _ ↦ hH_prop).exists_ne_top.choose_spec z.ofLp.1
  have hfcG_nb : fcG ≠ ⊥ := fenchelConjugate_ne_bot (innerₗ _)
    (isProper_weightedSumEReal fun _ ↦ hG_prop).exists_ne_top.choose_spec ρTStar
  have hmul_nt : ∀ {w : ℝ} {x : EReal}, x ≠ ⊥ → x ≠ ⊤ → ((w : ℝ) : EReal) * x ≠ ⊤ :=
    fun {w x} hxb hxt ↦ by induction x using EReal.rec <;> simp_all [← EReal.coe_mul]
  have hfcH_nt : fcH ≠ ⊤ := by
    rw [show fcH = _ from fenchelConjugate_weightedSumEReal (fun _ ↦ hH_prop) z.ofLp.1]
    exact Finset.sum_induction _ (· ≠ ⊤) (fun _ _ ↦ EReal.add_ne_top) (EReal.coe_ne_top 0)
      fun idx _ ↦ hmul_nt
        (fenchelConjugate_ne_bot (innerₗ _) hH_prop.exists_ne_top.choose_spec _) (hH_nt idx)
  have hfcG_nt : fcG ≠ ⊤ := by
    rw [show fcG = _ from fenchelConjugate_weightedSumEReal (fun _ ↦ hG_prop) ρTStar]
    exact Finset.sum_induction _ (· ≠ ⊤) (fun _ _ ↦ EReal.add_ne_top) (EReal.coe_ne_top 0)
      fun ix _ ↦ hmul_nt
        (fenchelConjugate_ne_bot (innerₗ ℝ) hG_prop.exists_ne_top.choose_spec _) (hG_nt ix)
  have hnorm_pos : 0 < ‖z.ofLp.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  set C := fcH.toReal + fcG.toReal + ⟪z.ofLp.1, (scalarDiscreteOpCLM β T hT hNT hNs Φ).ofLp.1⟫_ℝ +
    ⟪z.ofLp.2, (scalarDiscreteOpCLM β T hT hNT hNs Φ).ofLp.2 - ρTStar⟫_ℝ -
    scalarInitCLM (q := q) ρ0 T hT hNT hNs Φ
  have hle : ∀ M : ℝ, (⨅ uStar, scalarDualSaddleLagLiteral β T hT hNT hNs V₁ V₂ V₃ F G ρ0 z Φ
      (WithLp.toLp 2 (uStar, ρTStar))) ≤ (M : EReal) := fun M ↦ by
    refine iInf_le_of_le (((C - M) / ‖z.ofLp.1‖ ^ 2) • z.ofLp.1) ?_
    dsimp only [scalarDualSaddleLagLiteral]
    rw [← fenchelConjugate_weightedSumEReal (fun _ ↦ hH_prop) z.ofLp.1,
      ← fenchelConjugate_weightedSumEReal (fun _ ↦ hG_prop) ρTStar,
      show fenchelConjugate _ _ z.ofLp.1 = (fcH.toReal : EReal) from
        (EReal.coe_toReal hfcH_nt hfcH_nb).symm,
      show fenchelConjugate _ _ ρTStar = (fcG.toReal : EReal) from
        (EReal.coe_toReal hfcG_nt hfcG_nb).symm,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, WithLp.prod_inner_apply]
    change fcH.toReal + fcG.toReal +
      ((⟪z.ofLp.1, (scalarDiscreteOpCLM β T hT hNT hNs Φ).ofLp.1 -
          ((C - M) / ‖z.ofLp.1‖ ^ 2) • z.ofLp.1⟫_ℝ +
        ⟪z.ofLp.2, (scalarDiscreteOpCLM β T hT hNT hNs Φ).ofLp.2 - ρTStar⟫_ℝ) -
        scalarInitCLM (q := q) ρ0 T hT hNT hNs Φ) ≤ M
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hnorm_pos.ne']
    dsimp only [C]; linarith
  generalize (⨅ uStar, scalarDualSaddleLagLiteral β T hT hNT hNs V₁ V₂ V₃ F G ρ0 z Φ
      (WithLp.toLp 2 (uStar, ρTStar))) = I at hle
  induction I using EReal.rec with
  | bot => rfl
  | top => exact absurd (hle 0) (not_le.mpr (EReal.coe_lt_top 0))
  | coe r => have hr := EReal.coe_le_coe_iff.mp (hle (r - 1)); linarith

/-- Concrete counterexample under standing hypotheses (`V = 1`, `F(ρ) = -ρ²`, `G(ρ) = ρ²`,
`ρ = 1`): `scalarDualSaddleLagLiteral` has `⨅ zStar = ⊥`, while `scalarDualSaddleLag` does not. -/
theorem scalarDualSaddleLagLiteral_counterexample (β : ℝ) {T : ℝ} (hT : 0 < T)
    {d N_T N_s q k : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (hq : 1 ≤ q)
    (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ) (Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs) :
    let V : ℝ → ℝ := fun _ ↦ 1
    let z : ScalarDiscreteDual T d N_T N_s q hT hNT hNs :=
      WithLp.toLp 2 (⟨fun _ ↦ mkScalarPt 1 0 0 0⟩, 0)
    (⨅ zStar, scalarDualSaddleLagLiteral β T hT hNT hNs V V V
      (fun ρ ↦ -ρ ^ 2) (fun ρ ↦ ρ ^ 2) ρ0 z Φ zStar) = ⊥ ∧
    (⨅ zStar, scalarDualSaddleLag β T hT hNT hNs V V V
      (fun ρ ↦ -ρ ^ 2) (fun ρ ↦ ρ ^ 2) ρ0 z Φ zStar) ≠ ⊥ := by
  intro V z; set F₀ : ℝ → ℝ := fun ρ ↦ -ρ ^ 2; set G₀ : ℝ → ℝ := fun ρ ↦ ρ ^ 2
  have hne : z.ofLp.1 ≠ 0 := fun h0 ↦ by
    have idx₀ : STNodeIdx d N_T N_s q :=
      ((⟨0, by omega⟩, ⟨0, by omega⟩), (fun _ ↦ ⟨0, by omega⟩, fun _ ↦ ⟨0, by omega⟩))
    have h1 : (z.ofLp.1.toFun idx₀).ρ = 0 := by rw [h0]; rfl
    simp [z] at h1
  have hH_nt : ∀ u : ScalarPointSpace d,
      fenchelConjugate (innerₗ _) (scalarH V V V F₀) u ≠ ⊤ := fun u ↦ by
    refine ne_top_of_le_ne_top (EReal.coe_ne_top ((‖u‖ ^ 2 / 2 : ℝ)))
      (fenchelConjugate_le (innerₗ _) fun v ↦ ?_)
    by_cases hv : 0 ≤ v.ρ
    · rw [scalarH_of_nonneg _ _ _ _ hv]
      simp only [V, F₀, Convex.vectorPerspective_of_pos _ zero_lt_one, div_one, neg_neg,
        ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub, innerₗ_apply_apply,
        EReal.coe_le_coe_iff, ScalarPointSpace.inner_eq, ScalarPointSpace.norm_sq_eq,
        Real.norm_eq_abs, sq_abs]
      nlinarith [two_mul_le_add_sq ‖v.m‖ ‖u.m‖, two_mul_le_add_sq ‖v.n‖ ‖u.n‖,
        real_inner_le_norm v.m u.m, real_inner_le_norm v.n u.n,
        sq_nonneg (v.ρ - u.ρ), sq_nonneg v.ρ, sq_nonneg (v.s - u.s)]
    · rw [scalarH_of_neg _ _ _ _ (not_le.mp hv), EReal.sub_top]; exact bot_le
  have hG_nt : fenchelConjugate (innerₗ ℝ) (scalarTermG G₀) 0 ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top (0 : ℝ)) (fenchelConjugate_le (innerₗ ℝ) fun v ↦ by
      by_cases hv : 0 ≤ v
      · rw [scalarTermG_of_nonneg _ hv, innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        simp only [G₀, RCLike.inner_apply, conj_trivial]; nlinarith [sq_nonneg v]
      · rw [scalarTermG_of_neg _ (not_le.mp hv), EReal.sub_top]; exact bot_le)
  refine ⟨le_bot_iff.mp ?_, fun hbot ↦ ?_⟩
  · rw [← scalarDualSaddleLagLiteral_iInf_eq_bot_of_ne_zero β T hT hNT hNs F₀ G₀
      zero_le_one zero_le_one zero_le_one ρ0 z hne Φ 0 (fun _ ↦ hH_nt _) (fun _ ↦ hG_nt)]
    exact le_iInf fun uStar ↦ iInf_le _ (WithLp.toLp 2 (uStar, 0))
  · have hpeq := primalLag_eq_neg_iInf_dualSplitLag
      (isProper_scalarDiscretePhi hT hNT hNs F₀ G₀ zero_le_one zero_le_one zero_le_one)
      (convex_epigraph_scalarDiscretePhi hT hNT hNs (concaveOn_const 1 (convex_Ici 0))
        (concaveOn_const 1 (convex_Ici 0)) (concaveOn_const 1 (convex_Ici 0)) (convexOn_pow 2).neg
        zero_le_one zero_le_one zero_le_one (convexOn_pow 2))
      (lowerSemicontinuous_scalarDiscretePhi hT hNT hNs zero_le_one zero_le_one zero_le_one
        continuousOn_const continuousOn_const continuousOn_const
        (continuous_pow 2).neg.continuousOn (continuous_pow 2).continuousOn)
      (scalarDiscreteOpCLM β T hT hNT hNs) (scalarInitCLM (q := q) ρ0 T hT hNT hNs) z Φ
    change primalLag _ _ _ z Φ =
      - (⨅ zStar, scalarDualSaddleLag β T hT hNT hNs V V V F₀ G₀ ρ0 z Φ zStar) at hpeq
    rw [hbot, EReal.neg_bot] at hpeq
    have hz_nt : scalarDiscretePhi T hT hNT hNs V V V F₀ G₀ z ≠ ⊤ := by
      rw [scalarDiscretePhi_def]; dsimp only [z, WithLp.ofLp_toLp, weightedSumEReal_apply]
      have h1 : ∀ _ : STNodeIdx d N_T N_s q,
          scalarH V V V F₀ (mkScalarPt (d := d) 1 0 0 0) = (1 : EReal) :=
        fun _ ↦ by rw [scalarH_of_nonneg _ _ _ _ zero_le_one]; simp [V, F₀]
      have h2 : ∀ _ : SNodeIdx d N_s q, scalarTermG G₀ 0 = (0 : EReal) :=
        fun _ ↦ by rw [scalarTermG_of_nonneg _ le_rfl]; simp [G₀]
      have hsum1 : ∑ i : STNodeIdx d N_T N_s q,
          ((spaceTimeGLWeight T N_T N_s q i : ℝ) : EReal) *
            scalarH V V V F₀ (mkScalarPt (d := d) 1 0 0 0) =
          ∑ i : STNodeIdx d N_T N_s q, ((spaceTimeGLWeight T N_T N_s q i : ℝ) : EReal) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [h1 i, mul_one]
      have hsum2 : ∑ x : SNodeIdx d N_s q,
          ((spatialGLWeight N_s q x : ℝ) : EReal) * scalarTermG G₀ (z.ofLp.2.toFun x) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          change _ * scalarTermG G₀ 0 = 0; rw [h2 x, mul_zero]
      rw [hsum1, hsum2, add_zero]
      exact Finset.sum_induction _ (· ≠ ⊤) (fun _ _ ↦ EReal.add_ne_top) (EReal.coe_ne_top 0)
        fun _ _ ↦ EReal.coe_ne_top _
    exact primalLag_ne_top hz_nt _ _ Φ hpeq

end Papers.arxiv_2306_06287

end
end

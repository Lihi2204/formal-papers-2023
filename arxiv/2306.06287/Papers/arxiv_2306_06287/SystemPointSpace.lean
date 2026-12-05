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

public import Papers.arxiv_2306_06287.ScalarScheme
public import Papers.arxiv_2306_06287.SystemMFC

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# High-Order Finite Element Saddle-Point Scheme and Duality for System MFC (§3.2, §4)

Continuous, semi-discrete, and quadrature-discretized saddle-point formulations, nodal
Legendre–Fenchel duality, augmented Lagrangian equivalence, the literal `(SY-scalarh3)` initial
quadrature discrepancy, and the mean field planning specialization `(SY-scalarh3X)` for
multi-species reaction-diffusion mean field control systems from `arXiv:2306.06287v1` (§3.2, §4),
verified under standard Lean axioms.

## Source correspondence & errata

* `arXiv:2306.06287v1`, Section 3.2 (`model-system`, `MY1`–`MY3`, `SY-scalar`, `SY-scalarh1`,
  `SY-scalarh3`) and Section 4 (`SY-scalarh3X`).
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

/-! ### Private `EReal` and Quadrature Helpers -/

private lemma coe_mul_nb {c : ℝ} (hc : 0 < c) {x : EReal} (hx : x ≠ ⊥) :
    ((c : ℝ) : EReal) * x ≠ ⊥ := by
  induction x using EReal.rec <;> simp_all [EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul]

private lemma sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ :=
  Finset.sum_induction _ (· ≠ ⊥) (fun _ _ h1 h2 ↦ EReal.add_ne_bot_iff.mpr ⟨h1, h2⟩) (by simp) hf

private lemma coe_sum_sys {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, ((f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | @insert a t hat ih => simp [Finset.sum_insert hat, EReal.coe_add, ih]

private lemma lsc_add_sys {X : Type*} [TopologicalSpace X] {f g : X → EReal}
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (hfb : ∀ x, f x ≠ ⊥) (hgb : ∀ x, g x ≠ ⊥) : LowerSemicontinuous (fun x ↦ f x + g x) :=
  LowerSemicontinuous.add' hf hg fun x ↦ EReal.continuousAt_add (.inr (hgb x)) (.inl (hfb x))

private lemma lsc_coe_mul_sys {X : Type*} [TopologicalSpace X] {c : ℝ} (hc : 0 < c)
    {f : X → EReal} (hf : LowerSemicontinuous f) :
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

private lemma lsc_sum_sys {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → EReal} (hfb : ∀ i ∈ s, ∀ x, f i x ≠ ⊥)
    (hlsc : ∀ i ∈ s, LowerSemicontinuous (f i)) :
    LowerSemicontinuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lowerSemicontinuous_const
  | @insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact lsc_add_sys (hlsc a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hfb i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hlsc i (Finset.mem_insert_of_mem hi)))
      (fun x ↦ hfb a (Finset.mem_insert_self a t) x)
      (fun x ↦ sum_ne_bot t fun i hi ↦ hfb i (Finset.mem_insert_of_mem hi) x)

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

private lemma conv_epi_sum {X ι : Type*} [AddCommMonoid X] [Module ℝ X] (s : Finset ι)
    {f : ι → X → EReal} (hfb : ∀ i ∈ s, ∀ x, f i x ≠ ⊥)
    (hf : ∀ i ∈ s, Convex ℝ {q : X × ℝ | f i q.1 ≤ q.2}) :
    Convex ℝ {q : X × ℝ | ∑ i ∈ s, f i q.1 ≤ q.2} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine fun ⟨_, y₁⟩ h₁ ⟨_, y₂⟩ h₂ a b ha hb _ ↦ ?_
    change (0 : EReal) ≤ (y₁ : EReal) at h₁; change (0 : EReal) ≤ (y₂ : EReal) at h₂
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h₁ h₂
    change (0 : EReal) ≤ ((a * y₁ + b * y₂ : ℝ) : EReal)
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; positivity
  | @insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact conv_epi_add (hfb a (Finset.mem_insert_self a t))
      (fun x ↦ sum_ne_bot t fun i hi ↦ hfb i (Finset.mem_insert_of_mem hi) x)
      (hf a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hfb i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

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

/-! ### 1. Pointwise Multi-Species State Space `SystemPointSpace M R d` & Nonlinear Energies -/

/-- Pointwise Euclidean state space `ℝ^M × (ℝ^d)^M × ℝ^R × (ℝ^d)^M` for `u = (ρ, m, s, n)`. -/
abbrev SystemPointSpace (M R d : ℕ) :=
  WithLp 2 (EuclideanSpace ℝ (Fin M) × WithLp 2 (PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin d))
    × WithLp 2 (EuclideanSpace ℝ (Fin R) × PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin d)))))

/-- Constructor assembling `(ρ, m, s, n)` in `SystemPointSpace M R d`. -/
def mkSystemPt {M R d : ℕ} (ρ : EuclideanSpace ℝ (Fin M))
    (m : PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin d))) (s : EuclideanSpace ℝ (Fin R))
    (n : PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin d))) : SystemPointSpace M R d :=
  WithLp.toLp 2 (ρ, WithLp.toLp 2 (m, WithLp.toLp 2 (s, n)))

/-- Definitional unfolding of `mkSystemPt`. -/
theorem mkSystemPt_def {M R d : ℕ} (ρ : EuclideanSpace ℝ (Fin M))
    (m : PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin d))) (s : EuclideanSpace ℝ (Fin R))
    (n : PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin d))) :
    mkSystemPt ρ m s n = WithLp.toLp 2 (ρ, WithLp.toLp 2 (m, WithLp.toLp 2 (s, n))) := by rfl

namespace SystemPointSpace
variable {M R d : ℕ}
/-- Species density vector `ρ` of `u : SystemPointSpace M R d`. -/
def ρ (u : SystemPointSpace M R d) : EuclideanSpace ℝ (Fin M) := u.ofLp.1
/-- Species flux vector `m` of `u : SystemPointSpace M R d`. -/
def m (u : SystemPointSpace M R d) : PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin d)) :=
  u.ofLp.2.ofLp.1
/-- Reaction source vector `s` of `u : SystemPointSpace M R d`. -/
def s (u : SystemPointSpace M R d) : EuclideanSpace ℝ (Fin R) := u.ofLp.2.ofLp.2.ofLp.1
/-- Auxiliary density-gradient vector `n` of `u : SystemPointSpace M R d`. -/
def n (u : SystemPointSpace M R d) : PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin d)) :=
  u.ofLp.2.ofLp.2.ofLp.2
/-- Definitional unfolding of `SystemPointSpace.ρ`. -/
theorem ρ_def (u : SystemPointSpace M R d) : u.ρ = u.ofLp.1 := by rfl
/-- Definitional unfolding of `SystemPointSpace.m`. -/
theorem m_def (u : SystemPointSpace M R d) : u.m = u.ofLp.2.ofLp.1 := by rfl
/-- Definitional unfolding of `SystemPointSpace.s`. -/
theorem s_def (u : SystemPointSpace M R d) : u.s = u.ofLp.2.ofLp.2.ofLp.1 := by rfl
/-- Definitional unfolding of `SystemPointSpace.n`. -/
theorem n_def (u : SystemPointSpace M R d) : u.n = u.ofLp.2.ofLp.2.ofLp.2 := by rfl

/-- Componentwise extensionality on `SystemPointSpace M R d`. -/
@[ext] theorem ext {u v : SystemPointSpace M R d} (hρ : u.ρ = v.ρ) (hm : u.m = v.m)
    (hs : u.s = v.s) (hn : u.n = v.n) : u = v :=
  WithLp.ofLp_injective (p := 2) (Prod.ext hρ (WithLp.ofLp_injective (p := 2)
    (Prod.ext hm (WithLp.ofLp_injective (p := 2) (Prod.ext hs hn)))))

@[simp, grind =] theorem mk_eta (u : SystemPointSpace M R d) :
    mkSystemPt u.ρ u.m u.s u.n = u := by rfl
@[simp, grind =] theorem ρ_mk (ρ : EuclideanSpace ℝ (Fin M))
    (m : PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin d))) (s : EuclideanSpace ℝ (Fin R))
    (n : PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin d))) : (mkSystemPt ρ m s n).ρ = ρ := by rfl
@[simp, grind =] theorem m_mk (ρ : EuclideanSpace ℝ (Fin M))
    (m : PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin d))) (s : EuclideanSpace ℝ (Fin R))
    (n : PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin d))) : (mkSystemPt ρ m s n).m = m := by rfl
@[simp, grind =] theorem s_mk (ρ : EuclideanSpace ℝ (Fin M))
    (m : PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin d))) (s : EuclideanSpace ℝ (Fin R))
    (n : PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin d))) : (mkSystemPt ρ m s n).s = s := by rfl
@[simp, grind =] theorem n_mk (ρ : EuclideanSpace ℝ (Fin M))
    (m : PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin d))) (s : EuclideanSpace ℝ (Fin R))
    (n : PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin d))) : (mkSystemPt ρ m s n).n = n := by rfl
@[simp, grind =] theorem ρ_zero : (0 : SystemPointSpace M R d).ρ = 0 := by rfl
@[simp, grind =] theorem m_zero : (0 : SystemPointSpace M R d).m = 0 := by rfl
@[simp, grind =] theorem s_zero : (0 : SystemPointSpace M R d).s = 0 := by rfl
@[simp, grind =] theorem n_zero : (0 : SystemPointSpace M R d).n = 0 := by rfl
@[simp, grind =] theorem ρ_add (u v : SystemPointSpace M R d) : (u + v).ρ = u.ρ + v.ρ := by rfl
@[simp, grind =] theorem m_add (u v : SystemPointSpace M R d) : (u + v).m = u.m + v.m := by rfl
@[simp, grind =] theorem s_add (u v : SystemPointSpace M R d) : (u + v).s = u.s + v.s := by rfl
@[simp, grind =] theorem n_add (u v : SystemPointSpace M R d) : (u + v).n = u.n + v.n := by rfl
@[simp, grind =] theorem ρ_sub (u v : SystemPointSpace M R d) : (u - v).ρ = u.ρ - v.ρ := by rfl
@[simp, grind =] theorem m_sub (u v : SystemPointSpace M R d) : (u - v).m = u.m - v.m := by rfl
@[simp, grind =] theorem s_sub (u v : SystemPointSpace M R d) : (u - v).s = u.s - v.s := by rfl
@[simp, grind =] theorem n_sub (u v : SystemPointSpace M R d) : (u - v).n = u.n - v.n := by rfl
@[simp, grind =] theorem ρ_neg (u : SystemPointSpace M R d) : (-u).ρ = -u.ρ := by rfl
@[simp, grind =] theorem m_neg (u : SystemPointSpace M R d) : (-u).m = -u.m := by rfl
@[simp, grind =] theorem s_neg (u : SystemPointSpace M R d) : (-u).s = -u.s := by rfl
@[simp, grind =] theorem n_neg (u : SystemPointSpace M R d) : (-u).n = -u.n := by rfl
@[simp, grind =] theorem ρ_smul (c : ℝ) (u : SystemPointSpace M R d) :
    (c • u).ρ = c • u.ρ := by rfl
@[simp, grind =] theorem m_smul (c : ℝ) (u : SystemPointSpace M R d) :
    (c • u).m = c • u.m := by rfl
@[simp, grind =] theorem s_smul (c : ℝ) (u : SystemPointSpace M R d) :
    (c • u).s = c • u.s := by rfl
@[simp, grind =] theorem n_smul (c : ℝ) (u : SystemPointSpace M R d) :
    (c • u).n = c • u.n := by rfl

/-- Euclidean inner product on `SystemPointSpace M R d`. -/
theorem inner_eq (u v : SystemPointSpace M R d) :
    ⟪u, v⟫_ℝ = (∑ i : Fin M, u.ρ i * v.ρ i) + (∑ i : Fin M, ⟪u.m i, v.m i⟫_ℝ) +
      (∑ p : Fin R, u.s p * v.s p) + ∑ i : Fin M, ⟪u.n i, v.n i⟫_ℝ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪u.ρ, v.ρ⟫_ℝ + (⟪u.m, v.m⟫_ℝ + (⟪u.s, v.s⟫_ℝ + ⟪u.n, v.n⟫_ℝ)) = _
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]; ring

/-- Squared Euclidean norm on `SystemPointSpace M R d`. -/
theorem norm_sq_eq (u : SystemPointSpace M R d) :
    ‖u‖ ^ 2 = (∑ i : Fin M, (u.ρ i) ^ 2) + (∑ i : Fin M, ‖u.m i‖ ^ 2) +
      (∑ p : Fin R, (u.s p) ^ 2) + ∑ i : Fin M, ‖u.n i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]; simp only [sq, real_inner_self_eq_norm_sq]

end SystemPointSpace

/-- Nonnegative species density orthant `ℝ_+^M` inside `EuclideanSpace ℝ (Fin M)`. -/
def systemNonnegOrthant (M : ℕ) : Set (EuclideanSpace ℝ (Fin M)) := {ρ | ∀ i : Fin M, 0 ≤ ρ i}
/-- Definitional unfolding of `systemNonnegOrthant`. -/
theorem systemNonnegOrthant_def (M : ℕ) :
    systemNonnegOrthant M = {ρ : EuclideanSpace ℝ (Fin M) | ∀ i : Fin M, 0 ≤ ρ i} := by rfl
@[simp, grind =] theorem mem_systemNonnegOrthant_iff {M : ℕ} (ρ : EuclideanSpace ℝ (Fin M)) :
    ρ ∈ systemNonnegOrthant M ↔ ∀ i : Fin M, 0 ≤ ρ i := by rfl
/-- Zero belongs to `systemNonnegOrthant M`. -/
theorem zero_mem_systemNonnegOrthant (M : ℕ) :
    (0 : EuclideanSpace ℝ (Fin M)) ∈ systemNonnegOrthant M := fun _ ↦ le_rfl
/-- `systemNonnegOrthant M` is nonempty. -/
theorem nonempty_systemNonnegOrthant (M : ℕ) : (systemNonnegOrthant M).Nonempty :=
  ⟨0, zero_mem_systemNonnegOrthant M⟩
/-- `systemNonnegOrthant M` is closed in `EuclideanSpace ℝ (Fin M)`. -/
theorem isClosed_systemNonnegOrthant (M : ℕ) : IsClosed (systemNonnegOrthant M) := by
  rw [show systemNonnegOrthant M =
      ⋂ i : Fin M, (fun ρ : EuclideanSpace ℝ (Fin M) ↦ ρ i) ⁻¹' Ici (0 : ℝ) by ext ρ; simp]
  exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (PiLp.continuous_apply 2 _ i)
/-- `systemNonnegOrthant M` is convex in `EuclideanSpace ℝ (Fin M)`. -/
theorem convex_systemNonnegOrthant (M : ℕ) : Convex ℝ (systemNonnegOrthant M) :=
  fun ρ₁ h₁ ρ₂ h₂ _ _ ha hb _ i ↦ by
    have h1 := h₁ i; have h2 := h₂ i; change 0 ≤ _ * ρ₁ i + _ * ρ₂ i; positivity

private lemma concaveOn_orthant_of_pi {M : ℕ} {f : (Fin M → ℝ) → ℝ}
    (hf : ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) f) :
    ConcaveOn ℝ (systemNonnegOrthant M) (fun ρ : EuclideanSpace ℝ (Fin M) ↦ f (fun i ↦ ρ i)) :=
  ⟨convex_systemNonnegOrthant M, fun _ h₁ _ h₂ _ _ ha hb hab ↦
    hf.2 (fun i _ ↦ h₁ i) (fun i _ ↦ h₂ i) ha hb hab⟩

private lemma continuousOn_orthant_of_pi {M : ℕ} {f : (Fin M → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ))) :
    ContinuousOn (fun ρ : EuclideanSpace ℝ (Fin M) ↦ f (fun i ↦ ρ i))
      (systemNonnegOrthant M) :=
  hf.comp (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i).continuousOn fun _ hρ i _ ↦ hρ i

/-- Pointwise extended-real multi-species terminal energy `𝐆(ρ_T)` enforcing `ρ_T ∈ ℝ_+^M`. -/
def systemTermG {M : ℕ} (G : (Fin M → ℝ) → ℝ) (ρT : EuclideanSpace ℝ (Fin M)) : EReal :=
  if ∀ i : Fin M, 0 ≤ ρT i then ((G (fun i ↦ ρT i) : ℝ) : EReal) else ⊤
/-- Definitional unfolding of `systemTermG`. -/
theorem systemTermG_def {M : ℕ} (G : (Fin M → ℝ) → ℝ) (ρT : EuclideanSpace ℝ (Fin M)) :
    systemTermG G ρT =
      if ∀ i : Fin M, 0 ≤ ρT i then ((G (fun i ↦ ρT i) : ℝ) : EReal) else ⊤ := by rfl
@[simp, grind =] theorem systemTermG_of_nonneg {M : ℕ} (G : (Fin M → ℝ) → ℝ)
    {ρT : EuclideanSpace ℝ (Fin M)} (hρ : ∀ i : Fin M, 0 ≤ ρT i) :
    systemTermG G ρT = ((G (fun i ↦ ρT i) : ℝ) : EReal) := ite_eq_left_iff.mpr fun h ↦ absurd hρ h
@[simp, grind =] theorem systemTermG_of_not_nonneg {M : ℕ} (G : (Fin M → ℝ) → ℝ)
    {ρT : EuclideanSpace ℝ (Fin M)} (hρ : ¬ ∀ i : Fin M, 0 ≤ ρT i) :
    systemTermG G ρT = ⊤ := ite_eq_right_iff.mpr fun h ↦ absurd h hρ
/-- `systemTermG` never takes the value `⊥`. -/
theorem systemTermG_ne_bot {M : ℕ} (G : (Fin M → ℝ) → ℝ) (ρT : EuclideanSpace ℝ (Fin M)) :
    systemTermG G ρT ≠ ⊥ := by rw [systemTermG_def]; split_ifs <;> simp
/-- Properness of `systemTermG`. -/
theorem isProper_systemTermG {M : ℕ} (G : (Fin M → ℝ) → ℝ) : IsProper (systemTermG G) :=
  isProper_iff.mpr ⟨systemTermG_ne_bot G, 0, by
    rw [systemTermG_of_nonneg G fun _ ↦ le_rfl]; exact EReal.coe_ne_top _⟩

/-- Epigraph convexity of `systemTermG` when `G` is convex on `ℝ_+^M`. -/
theorem convex_epigraph_systemTermG {M : ℕ} {G : (Fin M → ℝ) → ℝ}
    (hG : ConvexOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) G) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin M) × ℝ | systemTermG G q.1 ≤ q.2} := by
  rintro ⟨r₁, y₁⟩ h₁ ⟨r₂, y₂⟩ h₂ a b ha hb hab
  change systemTermG G r₁ ≤ (y₁ : EReal) at h₁; change systemTermG G r₂ ≤ (y₂ : EReal) at h₂
  change systemTermG G (a • r₁ + b • r₂) ≤ ((a * y₁ + b * y₂ : ℝ) : EReal)
  have hr₁ : ∀ i, 0 ≤ r₁ i := by_contra fun h ↦ by simp [systemTermG_of_not_nonneg _ h] at h₁
  have hr₂ : ∀ i, 0 ≤ r₂ i := by_contra fun h ↦ by simp [systemTermG_of_not_nonneg _ h] at h₂
  have hr₁₂ : ∀ i, 0 ≤ (a • r₁ + b • r₂) i := fun i ↦ by
    change 0 ≤ a * r₁ i + b * r₂ i; positivity [hr₁ i, hr₂ i]
  rw [systemTermG_of_nonneg _ hr₁, EReal.coe_le_coe_iff] at h₁
  rw [systemTermG_of_nonneg _ hr₂, EReal.coe_le_coe_iff] at h₂
  rw [systemTermG_of_nonneg _ hr₁₂, EReal.coe_le_coe_iff]
  have hGc := hG.2 (fun i _ ↦ hr₁ i) (fun i _ ↦ hr₂ i) ha hb hab
  have hcomp : (fun i : Fin M ↦ (a • r₁ + b • r₂) i) =
      a • (fun i ↦ r₁ i) + b • (fun i ↦ r₂ i) := by ext i; simp [smul_eq_mul]
  simp only [smul_eq_mul] at hGc
  rw [hcomp]; exact hGc.trans (by nlinarith)

/-- Lower semicontinuity of `systemTermG` when `G` is continuous on `ℝ_+^M`. -/
theorem lowerSemicontinuous_systemTermG {M : ℕ} {G : (Fin M → ℝ) → ℝ}
    (hG : ContinuousOn G (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ))) :
    LowerSemicontinuous (systemTermG G) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y; induction y with
  | top => simp
  | bot => convert isClosed_empty using 1; ext r; by_cases hr : ∀ i : Fin M, 0 ≤ r i <;> simp [hr]
  | coe c =>
    have hsub : {r : EuclideanSpace ℝ (Fin M) | systemTermG G r ≤ (c : EReal)} =
        {r : EuclideanSpace ℝ (Fin M) | r ∈ systemNonnegOrthant M ∧ G (fun i ↦ r i) ≤ c} := by
      ext r; by_cases hr : ∀ i : Fin M, 0 ≤ r i <;> simp [hr, mem_systemNonnegOrthant_iff]
    change IsClosed {r : EuclideanSpace ℝ (Fin M) | systemTermG G r ≤ (c : EReal)}
    rw [hsub]; exact (continuousOn_orthant_of_pi hG).preimage_isClosed_of_isClosed
      (isClosed_systemNonnegOrthant M) isClosed_Iic

/-- Pointwise extended-real multi-species nonlinear perspective energy `𝐇(u)` on
`SystemPointSpace M R d`. -/
def systemH {M R : ℕ} (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
    (F : (Fin M → ℝ) → ℝ) {d : ℕ} (u : SystemPointSpace M R d) : EReal :=
  if ∀ i : Fin M, 0 ≤ u.ρ i then
    (∑ i : Fin M, (((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective (u.m i) (V₁ i (u.ρ i)) +
      ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective (u.n i) (V₃ i (u.ρ i)))) +
      (∑ p : Fin R, ((2⁻¹ : ℝ) : EReal) *
        Convex.vectorPerspective (u.s p) (V₂ p (fun i ↦ u.ρ i))) +
      ((-F (fun i ↦ u.ρ i) : ℝ) : EReal)
  else ⊤

/-- Definitional unfolding of `systemH`. -/
theorem systemH_def {M R : ℕ} (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
    (F : (Fin M → ℝ) → ℝ) {d : ℕ} (u : SystemPointSpace M R d) :
    systemH V₁ V₃ V₂ F u =
      if ∀ i : Fin M, 0 ≤ u.ρ i then
        (∑ i : Fin M, (((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective (u.m i) (V₁ i (u.ρ i)) +
          ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective (u.n i) (V₃ i (u.ρ i)))) +
          (∑ p : Fin R, ((2⁻¹ : ℝ) : EReal) *
            Convex.vectorPerspective (u.s p) (V₂ p (fun i ↦ u.ρ i))) +
          ((-F (fun i ↦ u.ρ i) : ℝ) : EReal)
      else ⊤ := by rfl

@[simp, grind =] theorem systemH_of_nonneg {M R : ℕ} (V₁ V₃ : Fin M → ℝ → ℝ)
    (V₂ : Fin R → (Fin M → ℝ) → ℝ) (F : (Fin M → ℝ) → ℝ) {d : ℕ} {u : SystemPointSpace M R d}
    (hρ : ∀ i : Fin M, 0 ≤ u.ρ i) :
    systemH V₁ V₃ V₂ F u =
      (∑ i : Fin M, (((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective (u.m i) (V₁ i (u.ρ i)) +
        ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective (u.n i) (V₃ i (u.ρ i)))) +
        (∑ p : Fin R, ((2⁻¹ : ℝ) : EReal) *
          Convex.vectorPerspective (u.s p) (V₂ p (fun i ↦ u.ρ i))) +
        ((-F (fun i ↦ u.ρ i) : ℝ) : EReal) := ite_eq_left_iff.mpr fun h ↦ absurd hρ h

@[simp, grind =] theorem systemH_of_not_nonneg {M R : ℕ} (V₁ V₃ : Fin M → ℝ → ℝ)
    (V₂ : Fin R → (Fin M → ℝ) → ℝ) (F : (Fin M → ℝ) → ℝ) {d : ℕ} {u : SystemPointSpace M R d}
    (hρ : ¬ ∀ i : Fin M, 0 ≤ u.ρ i) : systemH V₁ V₃ V₂ F u = ⊤ :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hρ

/-- `systemH` never takes the value `⊥`. -/
theorem systemH_ne_bot {M R : ℕ} (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
    (F : (Fin M → ℝ) → ℝ) {d : ℕ} (u : SystemPointSpace M R d) :
    systemH V₁ V₃ V₂ F u ≠ ⊥ := by
  have h2 : (0 : ℝ) < 2⁻¹ := inv_pos.mpr zero_lt_two
  rw [systemH_def]; split_ifs
  · exact EReal.add_ne_bot_iff.mpr ⟨EReal.add_ne_bot_iff.mpr
      ⟨sum_ne_bot Finset.univ fun i _ ↦ EReal.add_ne_bot_iff.mpr
        ⟨coe_mul_nb h2 (Convex.vectorPerspective_ne_bot _ _),
         coe_mul_nb h2 (Convex.vectorPerspective_ne_bot _ _)⟩,
       sum_ne_bot Finset.univ fun p _ ↦
         coe_mul_nb h2 (Convex.vectorPerspective_ne_bot _ _)⟩, EReal.coe_ne_bot _⟩
  · simp

private lemma systemH_eq_sum_mobility {M R : ℕ} (V₁ V₃ : Fin M → ℝ → ℝ)
    (V₂ : Fin R → (Fin M → ℝ) → ℝ) (F : (Fin M → ℝ) → ℝ) {d : ℕ} :
    systemH V₁ V₃ V₂ F (d := d) = fun u ↦
      (∑ i : Fin M,
        (((2⁻¹ : ℝ) : EReal) * Convex.mobilityPerspective (Ici 0) (V₁ i) (u.m i) (u.ρ i) +
          ((2⁻¹ : ℝ) : EReal) * Convex.mobilityPerspective (Ici 0) (V₃ i) (u.n i) (u.ρ i))) +
      (∑ p : Fin R, ((2⁻¹ : ℝ) : EReal) *
        Convex.mobilityPerspective (systemNonnegOrthant M)
          (fun ρ : EuclideanSpace ℝ (Fin M) ↦ V₂ p (fun i ↦ ρ i)) (u.s p) u.ρ) +
      systemTermG (-F) u.ρ := by
  have h2 : (0 : ℝ) < 2⁻¹ := inv_pos.mpr zero_lt_two
  ext u; by_cases hρ : ∀ i : Fin M, 0 ≤ u.ρ i
  · rw [systemH_of_nonneg _ _ _ _ hρ, systemTermG_of_nonneg _ hρ]; congr 2
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Convex.mobilityPerspective_of_mem (V₁ i) (u.m i) (mem_Ici.mpr (hρ i)),
        Convex.mobilityPerspective_of_mem (V₃ i) (u.n i) (mem_Ici.mpr (hρ i))]
    · exact Finset.sum_congr rfl fun p _ ↦ by rw [Convex.mobilityPerspective_of_mem _ (u.s p) hρ]
  · rw [systemH_of_not_nonneg _ _ _ _ hρ, systemTermG_of_not_nonneg _ hρ]
    have hnb1 := sum_ne_bot (Finset.univ : Finset (Fin M)) fun i _ ↦ EReal.add_ne_bot_iff.mpr
      ⟨coe_mul_nb h2 (Convex.mobilityPerspective_ne_bot (Ici 0) (V₁ i) (u.m i) (u.ρ i)),
       coe_mul_nb h2 (Convex.mobilityPerspective_ne_bot (Ici 0) (V₃ i) (u.n i) (u.ρ i))⟩
    have hnb2 := sum_ne_bot (Finset.univ : Finset (Fin R)) fun p _ ↦ coe_mul_nb h2
      (Convex.mobilityPerspective_ne_bot (systemNonnegOrthant M)
        (fun ρ : EuclideanSpace ℝ (Fin M) ↦ V₂ p (fun i ↦ ρ i)) (u.s p) u.ρ)
    rw [EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨hnb1, hnb2⟩)]

/-- Real-valued pointwise multi-species kinetic-reaction-diffusion energy density. -/
def systemHReal {M R : ℕ} (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
    (F : (Fin M → ℝ) → ℝ) {d : ℕ} (u : SystemPointSpace M R d) : ℝ :=
  (∑ i : Fin M, (‖u.m i‖ ^ 2 / (2 * V₁ i (u.ρ i)) + ‖u.n i‖ ^ 2 / (2 * V₃ i (u.ρ i)))) +
    (∑ p : Fin R, |u.s p| ^ 2 / (2 * V₂ p (fun i ↦ u.ρ i))) - F (fun i ↦ u.ρ i)

/-- Definitional unfolding of `systemHReal`. -/
theorem systemHReal_def {M R : ℕ} (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
    (F : (Fin M → ℝ) → ℝ) {d : ℕ} (u : SystemPointSpace M R d) :
    systemHReal V₁ V₃ V₂ F u =
      (∑ i : Fin M, (‖u.m i‖ ^ 2 / (2 * V₁ i (u.ρ i)) + ‖u.n i‖ ^ 2 / (2 * V₃ i (u.ρ i)))) +
        (∑ p : Fin R, |u.s p| ^ 2 / (2 * V₂ p (fun i ↦ u.ρ i))) - F (fun i ↦ u.ρ i) := by rfl

@[simp, grind =] theorem systemHReal_apply {M R : ℕ} (V₁ V₃ : Fin M → ℝ → ℝ)
    (V₂ : Fin R → (Fin M → ℝ) → ℝ) (F : (Fin M → ℝ) → ℝ) {d : ℕ} (u : SystemPointSpace M R d) :
    systemHReal V₁ V₃ V₂ F u =
      (∑ i : Fin M, (‖u.m i‖ ^ 2 / (2 * V₁ i (u.ρ i)) + ‖u.n i‖ ^ 2 / (2 * V₃ i (u.ρ i)))) +
        (∑ p : Fin R, |u.s p| ^ 2 / (2 * V₂ p (fun i ↦ u.ρ i))) - F (fun i ↦ u.ρ i) := by rfl

/-- When `systemH V₁ V₃ V₂ F u` is finite, it equals `(systemHReal V₁ V₃ V₂ F u : EReal)`. -/
theorem systemH_eq_coe_systemHReal {M R : ℕ} {V₁ V₃ : Fin M → ℝ → ℝ}
    {V₂ : Fin R → (Fin M → ℝ) → ℝ} {F : (Fin M → ℝ) → ℝ} {d : ℕ} {u : SystemPointSpace M R d}
    (hfin : systemH V₁ V₃ V₂ F u ≠ ⊤) :
    systemH V₁ V₃ V₂ F u = ((systemHReal V₁ V₃ V₂ F u : ℝ) : EReal) := by
  have hρ : ∀ i : Fin M, 0 ≤ u.ρ i :=
    by_contra fun h ↦ hfin (systemH_of_not_nonneg _ _ _ _ h)
  rw [systemH_of_nonneg _ _ _ _ hρ] at hfin ⊢
  have h2 : (0 : ℝ) < 2⁻¹ := inv_pos.mpr zero_lt_two
  have hnb : ∀ {E : Type} [NormedAddCommGroup E] (v : E) (t : ℝ),
      ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective v t ≠ ⊥ := fun v t ↦
    coe_mul_nb h2 (Convex.vectorPerspective_ne_bot v t)
  have hterm : ∀ {E : Type} [NormedAddCommGroup E] (v : E) (t : ℝ),
      ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective v t ≠ ⊤ →
      ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective v t = ((‖v‖ ^ 2 / (2 * t) : ℝ) : EReal) := by
    intro E _ v t hvt
    rcases (Convex.vectorPerspective_ne_top_iff v t).mp (EReal.ne_top_of_coe_mul_ne_top h2 hvt)
      with ht | ⟨rfl, rfl⟩
    · rw [Convex.vectorPerspective_of_pos v ht, ← EReal.coe_mul, EReal.coe_eq_coe_iff]; ring
    · simp
  have hl : ∀ {a b : EReal}, b ≠ ⊥ → a + b ≠ ⊤ → a ≠ ⊤ := fun hb h ha ↦
    h (by rw [ha, EReal.top_add_of_ne_bot hb])
  have hr : ∀ {a b : EReal}, a ≠ ⊥ → a + b ≠ ⊤ → b ≠ ⊤ := fun ha h hb ↦
    h (by rw [hb, EReal.add_top_of_ne_bot ha])
  have hsum_nt : ∀ {ι : Type} (s : Finset ι) {f : ι → EReal},
      (∀ i ∈ s, f i ≠ ⊥) → (∑ i ∈ s, f i) ≠ ⊤ → ∀ i ∈ s, f i ≠ ⊤ := by
    intro ι s f hnb' hnt i hi htop; classical
    rw [← Finset.add_sum_erase s f hi, htop,
      EReal.top_add_of_ne_bot (sum_ne_bot _ fun j hj ↦ hnb' j (Finset.mem_of_mem_erase hj))]
      at hnt
    exact hnt rfl
  have hs1_nb := sum_ne_bot (Finset.univ : Finset (Fin M)) fun i _ ↦
    EReal.add_ne_bot_iff.mpr ⟨hnb (u.m i) (V₁ i (u.ρ i)), hnb (u.n i) (V₃ i (u.ρ i))⟩
  have hs2_nb := sum_ne_bot (Finset.univ : Finset (Fin R)) fun p _ ↦
    hnb (u.s p) (V₂ p (fun i ↦ u.ρ i))
  have hs12_nt := hl (EReal.coe_ne_bot _) hfin
  have hi_nt := hsum_nt Finset.univ (fun i _ ↦ EReal.add_ne_bot_iff.mpr
    ⟨hnb (u.m i) (V₁ i (u.ρ i)), hnb (u.n i) (V₃ i (u.ρ i))⟩) (hl hs2_nb hs12_nt)
  have hp_nt := hsum_nt Finset.univ (fun p _ ↦ hnb (u.s p) (V₂ p (fun i ↦ u.ρ i)))
    (hr hs1_nb hs12_nt)
  have hs1_eq : (∑ i : Fin M, (((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective (u.m i) (V₁ i (u.ρ i))
        + ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective (u.n i) (V₃ i (u.ρ i)))) =
      ((∑ i : Fin M, (‖u.m i‖ ^ 2 / (2 * V₁ i (u.ρ i)) +
        ‖u.n i‖ ^ 2 / (2 * V₃ i (u.ρ i))) : ℝ) : EReal) := by
    rw [coe_sum_sys]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hterm _ _ (hl (hnb (u.n i) (V₃ i (u.ρ i))) (hi_nt i hi)),
      hterm _ _ (hr (hnb (u.m i) (V₁ i (u.ρ i))) (hi_nt i hi)), ← EReal.coe_add]
  have hs2_eq : (∑ p : Fin R, ((2⁻¹ : ℝ) : EReal) *
        Convex.vectorPerspective (u.s p) (V₂ p (fun i ↦ u.ρ i))) =
      ((∑ p : Fin R, |u.s p| ^ 2 / (2 * V₂ p (fun i ↦ u.ρ i)) : ℝ) : EReal) := by
    rw [coe_sum_sys]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [hterm _ _ (hp_nt p hp), Real.norm_eq_abs]
  rw [hs1_eq, hs2_eq, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff, systemHReal_apply]
  ring

/-- Properness of `systemH` when `V₁ i 0, V₃ i 0 ≥ 0` and `V₂ p 0 ≥ 0`. -/
theorem isProper_systemH {M R : ℕ} {V₁ V₃ : Fin M → ℝ → ℝ} {V₂ : Fin R → (Fin M → ℝ) → ℝ}
    (F : (Fin M → ℝ) → ℝ) (d : ℕ) (hV₁ : ∀ i : Fin M, 0 ≤ V₁ i 0)
    (hV₃ : ∀ i : Fin M, 0 ≤ V₃ i 0) (hV₂ : ∀ p : Fin R, 0 ≤ V₂ p 0) :
    IsProper (systemH V₁ V₃ V₂ F (d := d)) :=
  isProper_iff.mpr ⟨systemH_ne_bot V₁ V₃ V₂ F, 0, by
    rw [systemH_of_nonneg _ _ _ _ fun _ ↦ le_rfl]
    change (∑ i : Fin M, (((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective (0 : EuclideanSpace ℝ
      (Fin d)) (V₁ i 0) + ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective (0 : EuclideanSpace ℝ
      (Fin d)) (V₃ i 0))) + (∑ p : Fin R, ((2⁻¹ : ℝ) : EReal) *
      Convex.vectorPerspective (0 : ℝ) (V₂ p 0)) + ((-F (fun _ ↦ 0) : ℝ) : EReal) ≠ ⊤
    simp [Convex.vectorPerspective_zero_of_nonneg (hV₁ _),
      Convex.vectorPerspective_zero_of_nonneg (hV₃ _),
      Convex.vectorPerspective_zero_of_nonneg (hV₂ _)]⟩

/-- Joint convexity of the epigraph of `systemH` when `V₁, V₃, V₂, F` are concave on `[0, ∞)` /
`ℝ_+^M`. -/
theorem convex_epigraph_systemH {M R d : ℕ} {V₁ V₃ : Fin M → ℝ → ℝ}
    {V₂ : Fin R → (Fin M → ℝ) → ℝ} {F : (Fin M → ℝ) → ℝ}
    (hV₁ : ∀ i : Fin M, ConcaveOn ℝ (Ici (0 : ℝ)) (V₁ i))
    (hV₃ : ∀ i : Fin M, ConcaveOn ℝ (Ici (0 : ℝ)) (V₃ i))
    (hV₂ : ∀ p : Fin R, ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) (V₂ p))
    (hF : ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) F) :
    Convex ℝ {q : SystemPointSpace M R d × ℝ | systemH V₁ V₃ V₂ F q.1 ≤ q.2} := by
  have h2 : (0 : ℝ) < 2⁻¹ := inv_pos.mpr zero_lt_two
  have hmob : ∀ (i : Fin M) (L : SystemPointSpace M R d →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
      {V : ℝ → ℝ}, ConcaveOn ℝ (Ici (0 : ℝ)) V →
      Convex ℝ {q : SystemPointSpace M R d × ℝ | ((2⁻¹ : ℝ) : EReal) *
        Convex.mobilityPerspective (Ici 0) V (L q.1) (q.1.ρ i) ≤ q.2} := fun i L {V} hV ↦ by
    rw [convex_epigraph_coe_mul_iff h2 (fun u : SystemPointSpace M R d ↦
      Convex.mobilityPerspective (Ici 0) V (L u) (u.ρ i))]
    rintro ⟨u₁, y₁⟩ h₁ ⟨u₂, y₂⟩ h₂ a b ha hb hab
    simpa [map_add, map_smul] using Convex.convex_epigraph_mobilityPerspective hV
      (x := ((L u₁, u₁.ρ i), y₁)) h₁ (y := ((L u₂, u₂.ρ i), y₂)) h₂ ha hb hab
  have hnb1 := fun (i : Fin M) (u : SystemPointSpace M R d) ↦
    coe_mul_nb h2 (Convex.mobilityPerspective_ne_bot (Ici 0) (V₁ i) (u.m i) (u.ρ i))
  have hnb3 := fun (i : Fin M) (u : SystemPointSpace M R d) ↦
    coe_mul_nb h2 (Convex.mobilityPerspective_ne_bot (Ici 0) (V₃ i) (u.n i) (u.ρ i))
  have hnb2 := fun (p : Fin R) (u : SystemPointSpace M R d) ↦ coe_mul_nb h2
    (Convex.mobilityPerspective_ne_bot (systemNonnegOrthant M)
      (fun ρ : EuclideanSpace ℝ (Fin M) ↦ V₂ p (fun i ↦ ρ i)) (u.s p) u.ρ)
  have hs1 := conv_epi_sum Finset.univ (fun i _ u ↦ EReal.add_ne_bot_iff.mpr ⟨hnb1 i u, hnb3 i u⟩)
    fun i _ ↦ conv_epi_add (hnb1 i) (hnb3 i)
      (hmob i ⟨⟨fun u ↦ u.m i, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ (hV₁ i))
      (hmob i ⟨⟨fun u ↦ u.n i, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ (hV₃ i))
  have hs2 := conv_epi_sum Finset.univ (fun p _ u ↦ hnb2 p u) fun p _ ↦ by
    rw [convex_epigraph_coe_mul_iff h2 (fun u : SystemPointSpace M R d ↦
      Convex.mobilityPerspective (systemNonnegOrthant M)
        (fun ρ : EuclideanSpace ℝ (Fin M) ↦ V₂ p (fun i ↦ ρ i)) (u.s p) u.ρ)]
    rintro ⟨u₁, y₁⟩ h₁ ⟨u₂, y₂⟩ h₂ a b ha hb hab
    simpa using Convex.convex_epigraph_mobilityPerspective (concaveOn_orthant_of_pi (hV₂ p))
      (x := ((u₁.s p, u₁.ρ), y₁)) h₁ (y := ((u₂.s p, u₂.ρ), y₂)) h₂ ha hb hab
  have hs1_nb := fun u ↦ sum_ne_bot Finset.univ
    fun i _ ↦ EReal.add_ne_bot_iff.mpr ⟨hnb1 i u, hnb3 i u⟩
  have hs2_nb := fun u ↦ sum_ne_bot Finset.univ fun p _ ↦ hnb2 p u
  rw [systemH_eq_sum_mobility]
  exact conv_epi_add (fun u ↦ EReal.add_ne_bot_iff.mpr ⟨hs1_nb u, hs2_nb u⟩)
    (fun u ↦ systemTermG_ne_bot (-F) u.ρ) (conv_epi_add hs1_nb hs2_nb hs1 hs2)
    fun ⟨u₁, y₁⟩ h₁ ⟨u₂, y₂⟩ h₂ _ _ ha hb hab ↦
      convex_epigraph_systemTermG hF.neg (x := (u₁.ρ, y₁)) h₁ (y := (u₂.ρ, y₂)) h₂ ha hb hab

/-- Lower semicontinuity of `systemH` when `V₁, V₃, V₂, F` are continuous on `[0, ∞)` /
`ℝ_+^M`. -/
theorem lowerSemicontinuous_systemH {M R d : ℕ} {V₁ V₃ : Fin M → ℝ → ℝ}
    {V₂ : Fin R → (Fin M → ℝ) → ℝ} {F : (Fin M → ℝ) → ℝ}
    (hV₁ : ∀ i : Fin M, ContinuousOn (V₁ i) (Ici (0 : ℝ)))
    (hV₃ : ∀ i : Fin M, ContinuousOn (V₃ i) (Ici (0 : ℝ)))
    (hV₂ : ∀ p : Fin R, ContinuousOn (V₂ p) (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)))
    (hF : ContinuousOn F (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ))) :
    LowerSemicontinuous (systemH V₁ V₃ V₂ F (d := d)) := by
  have h2 : (0 : ℝ) < 2⁻¹ := inv_pos.mpr zero_lt_two
  have h0 : Continuous (WithLp.ofLp : SystemPointSpace M R d → _) :=
    WithLp.prod_continuous_ofLp 2 _ _
  have h1 : Continuous (fun u : SystemPointSpace M R d ↦ u.ofLp.2.ofLp) :=
    (WithLp.prod_continuous_ofLp 2 _ _).comp (continuous_snd.comp h0)
  have h2' : Continuous (fun u : SystemPointSpace M R d ↦ u.ofLp.2.ofLp.2.ofLp) :=
    (WithLp.prod_continuous_ofLp 2 _ _).comp (continuous_snd.comp h1)
  have hρc : Continuous (SystemPointSpace.ρ (M := M) (R := R) (d := d)) := continuous_fst.comp h0
  have hmc : Continuous (SystemPointSpace.m (M := M) (R := R) (d := d)) := continuous_fst.comp h1
  have hsc : Continuous (SystemPointSpace.s (M := M) (R := R) (d := d)) := continuous_fst.comp h2'
  have hnc : Continuous (SystemPointSpace.n (M := M) (R := R) (d := d)) := continuous_snd.comp h2'
  have hnb1 := fun (i : Fin M) (u : SystemPointSpace M R d) ↦
    coe_mul_nb h2 (Convex.mobilityPerspective_ne_bot (Ici 0) (V₁ i) (u.m i) (u.ρ i))
  have hnb3 := fun (i : Fin M) (u : SystemPointSpace M R d) ↦
    coe_mul_nb h2 (Convex.mobilityPerspective_ne_bot (Ici 0) (V₃ i) (u.n i) (u.ρ i))
  have hnb2 := fun (p : Fin R) (u : SystemPointSpace M R d) ↦ coe_mul_nb h2
    (Convex.mobilityPerspective_ne_bot (systemNonnegOrthant M)
      (fun ρ : EuclideanSpace ℝ (Fin M) ↦ V₂ p (fun i ↦ ρ i)) (u.s p) u.ρ)
  have hs1 := lsc_sum_sys Finset.univ (fun i _ u ↦ EReal.add_ne_bot_iff.mpr ⟨hnb1 i u, hnb3 i u⟩)
    fun i _ ↦ lsc_add_sys
      (lsc_coe_mul_sys h2 ((Convex.lowerSemicontinuous_mobilityPerspective isClosed_Ici
        (hV₁ i)).comp (((PiLp.continuous_apply 2 _ i).comp hmc).prodMk
        ((PiLp.continuous_apply 2 _ i).comp hρc))))
      (lsc_coe_mul_sys h2 ((Convex.lowerSemicontinuous_mobilityPerspective isClosed_Ici
        (hV₃ i)).comp (((PiLp.continuous_apply 2 _ i).comp hnc).prodMk
        ((PiLp.continuous_apply 2 _ i).comp hρc))))
      (hnb1 i) (hnb3 i)
  have hs2 := lsc_sum_sys Finset.univ (fun p _ u ↦ hnb2 p u) fun p _ ↦ lsc_coe_mul_sys h2
    ((Convex.lowerSemicontinuous_mobilityPerspective (isClosed_systemNonnegOrthant M)
      (continuousOn_orthant_of_pi (hV₂ p))).comp
      (((PiLp.continuous_apply 2 _ p).comp hsc).prodMk hρc))
  have hs1_nb := fun u ↦ sum_ne_bot Finset.univ
    fun i _ ↦ EReal.add_ne_bot_iff.mpr ⟨hnb1 i u, hnb3 i u⟩
  have hs2_nb := fun u ↦ sum_ne_bot Finset.univ fun p _ ↦ hnb2 p u
  rw [systemH_eq_sum_mobility]
  exact lsc_add_sys (lsc_add_sys hs1 hs2 hs1_nb hs2_nb)
    ((lowerSemicontinuous_systemTermG hF.neg).comp hρc)
    (fun u ↦ EReal.add_ne_bot_iff.mpr ⟨hs1_nb u, hs2_nb u⟩)
    (fun u ↦ systemTermG_ne_bot (-F) u.ρ)

/-- Auxiliary-variable multi-species objective in `(ρ, m, s, n)` prior to substituting
`n_i = β ∇ρ_i`. -/
def systemAuxModelObj {d M R : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ) (F G : (Fin M → ℝ) → ℝ) (T : ℝ)
    (ρ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m n : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, ∫ x in Ω,
    ((∑ i : Fin M, (‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x)) +
        ‖n i t x‖ ^ 2 / (2 * V₃ i (ρ i t x)))) +
      (∑ p : Fin R, |s p t x| ^ 2 / (2 * V₂ p (fun k ↦ ρ k t x))) -
      F (fun k ↦ ρ k t x))) + (∫ x in Ω, G (fun k ↦ ρ k T x))

/-- Definitional unfolding of `systemAuxModelObj`. -/
theorem systemAuxModelObj_def {d M R : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ) (F G : (Fin M → ℝ) → ℝ) (T : ℝ)
    (ρ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m n : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    systemAuxModelObj Ω V₁ V₃ V₂ F G T ρ m n s =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        ((∑ i : Fin M, (‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x)) +
            ‖n i t x‖ ^ 2 / (2 * V₃ i (ρ i t x)))) +
          (∑ p : Fin R, |s p t x| ^ 2 / (2 * V₂ p (fun k ↦ ρ k t x))) -
          F (fun k ↦ ρ k t x))) + (∫ x in Ω, G (fun k ↦ ρ k T x)) := by rfl

@[simp, grind =] theorem systemAuxModelObj_apply {d M R : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ) (F G : (Fin M → ℝ) → ℝ) (T : ℝ)
    (ρ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m n : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    systemAuxModelObj Ω V₁ V₃ V₂ F G T ρ m n s =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        ((∑ i : Fin M, (‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x)) +
            ‖n i t x‖ ^ 2 / (2 * V₃ i (ρ i t x)))) +
          (∑ p : Fin R, |s p t x| ^ 2 / (2 * V₂ p (fun k ↦ ρ k t x))) -
          F (fun k ↦ ρ k t x))) + (∫ x in Ω, G (fun k ↦ ρ k T x)) := by rfl

/-- Exact identification of `systemAuxModelObj` with `systemMFCSimplifiedObj` under the
auxiliary constraint `n_i(t, x) = β ∇ρ_i(t, x)`. -/
theorem systemAuxModelObj_eq_systemMFCSimplifiedObj {d M R : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (V₁ V₃ : Fin M → ℝ → ℝ)
    (V₂ : Fin R → (Fin M → ℝ) → ℝ) (F G : (Fin M → ℝ) → ℝ) (T β : ℝ)
    (ρ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m n : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hn : ∀ i t x, n i t x = β • gradient (ρ i t) x) :
    systemAuxModelObj Ω V₁ V₃ V₂ F G T ρ m n s =
      systemMFCSimplifiedObj Ω V₁ V₃ V₂ (fun _ _ r ↦ F r) (fun _ r ↦ G r) T β ρ m s := by
  rw [systemAuxModelObj_apply, systemMFCSimplifiedObj_apply]
  congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp_rw [show ∀ x, (∑ i : Fin M, (‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x)) +
      ‖n i t x‖ ^ 2 / (2 * V₃ i (ρ i t x)))) =
    ∑ i : Fin M, (‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x)) +
      β ^ 2 * ‖gradient (ρ i t) x‖ ^ 2 / (2 * V₃ i (ρ i t x))) from fun x ↦
    Finset.sum_congr rfl fun i _ ↦ by
      rw [hn i t x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]]

/-! ### 2. Continuous and Semi-Discrete FEM Saddle-Point Formulations -/

/-- Pointwise finite-element multi-species differential operator
`𝒟(Φ_h) = (∂_t φ_h + β ∇·σ_h, ∇φ_h, Γ^T φ_h, σ_h)`. -/
def systemDiffOp (β : ℝ) {M R d : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ)
    {T : ℝ} {N_T N_s k : ℕ}
    (Φ : (Fin M → SpaceTimeFEMFun d T N_T N_s k) ×
      (Fin M → SpaceTimeNormalZeroFEMFun d T N_T N_s k))
    (p : EuclideanSpace ℝ (Fin (d + 1))) : SystemPointSpace M R d :=
  mkSystemPt (WithLp.toLp 2 fun i : Fin M ↦ (Φ.1 i).dt p + β * (Φ.2 i).divX p)
    (WithLp.toLp 2 fun i : Fin M ↦ (Φ.1 i).gradX p)
    (WithLp.toLp 2 fun q : Fin R ↦ ∑ i : Fin M, Γ i q * Φ.1 i p)
    (WithLp.toLp 2 fun i : Fin M ↦ Φ.2 i p)

/-- Definitional unfolding of `systemDiffOp`. -/
theorem systemDiffOp_def (β : ℝ) {M R d : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ)
    {T : ℝ} {N_T N_s k : ℕ}
    (Φ : (Fin M → SpaceTimeFEMFun d T N_T N_s k) ×
      (Fin M → SpaceTimeNormalZeroFEMFun d T N_T N_s k))
    (p : EuclideanSpace ℝ (Fin (d + 1))) :
    systemDiffOp β Γ Φ p = mkSystemPt
      (WithLp.toLp 2 fun i : Fin M ↦ (Φ.1 i).dt p + β * (Φ.2 i).divX p)
      (WithLp.toLp 2 fun i : Fin M ↦ (Φ.1 i).gradX p)
      (WithLp.toLp 2 fun q : Fin R ↦ ∑ i : Fin M, Γ i q * Φ.1 i p)
      (WithLp.toLp 2 fun i : Fin M ↦ Φ.2 i p) := by rfl

@[simp, grind =] theorem systemDiffOp_ρ_apply (β : ℝ) {M R d : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ)
    {T : ℝ} {N_T N_s k : ℕ}
    (Φ : (Fin M → SpaceTimeFEMFun d T N_T N_s k) ×
      (Fin M → SpaceTimeNormalZeroFEMFun d T N_T N_s k))
    (p : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin M) :
    (systemDiffOp β Γ Φ p).ρ i = (Φ.1 i).dt p + β * (Φ.2 i).divX p := by rfl
@[simp, grind =] theorem systemDiffOp_m_apply (β : ℝ) {M R d : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ)
    {T : ℝ} {N_T N_s k : ℕ}
    (Φ : (Fin M → SpaceTimeFEMFun d T N_T N_s k) ×
      (Fin M → SpaceTimeNormalZeroFEMFun d T N_T N_s k))
    (p : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin M) :
    (systemDiffOp β Γ Φ p).m i = (Φ.1 i).gradX p := by rfl
@[simp, grind =] theorem systemDiffOp_s_apply (β : ℝ) {M R d : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ)
    {T : ℝ} {N_T N_s k : ℕ}
    (Φ : (Fin M → SpaceTimeFEMFun d T N_T N_s k) ×
      (Fin M → SpaceTimeNormalZeroFEMFun d T N_T N_s k))
    (p : EuclideanSpace ℝ (Fin (d + 1))) (q : Fin R) :
    (systemDiffOp β Γ Φ p).s q = ∑ i : Fin M, Γ i q * Φ.1 i p := by rfl
@[simp, grind =] theorem systemDiffOp_n_apply (β : ℝ) {M R d : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ)
    {T : ℝ} {N_T N_s k : ℕ}
    (Φ : (Fin M → SpaceTimeFEMFun d T N_T N_s k) ×
      (Fin M → SpaceTimeNormalZeroFEMFun d T N_T N_s k))
    (p : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin M) :
    (systemDiffOp β Γ Φ p).n i = Φ.2 i p := by rfl

/-- Componentwise inner-product expansion `u · 𝒟(Φ_h)`. -/
theorem inner_systemDiffOp_eq (β : ℝ) {M R d : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ)
    {T : ℝ} {N_T N_s k : ℕ} (u : SystemPointSpace M R d)
    (Φ : (Fin M → SpaceTimeFEMFun d T N_T N_s k) ×
      (Fin M → SpaceTimeNormalZeroFEMFun d T N_T N_s k))
    (p : EuclideanSpace ℝ (Fin (d + 1))) :
    ⟪u, systemDiffOp β Γ Φ p⟫_ℝ =
      (∑ i : Fin M, (u.ρ i * ((Φ.1 i).dt p + β * (Φ.2 i).divX p) +
          ⟪u.m i, (Φ.1 i).gradX p⟫_ℝ + ⟪u.n i, Φ.2 i p⟫_ℝ)) +
        ∑ q : Fin R, ∑ i : Fin M, u.s q * Γ i q * Φ.1 i p := by
  rw [SystemPointSpace.inner_eq]
  simp only [systemDiffOp_ρ_apply, systemDiffOp_m_apply, systemDiffOp_s_apply,
    systemDiffOp_n_apply, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]; ring

/-- Continuous Sobolev weak multi-species differential operator `𝒟(φ, σ)`. -/
def systemContDiffOp (β : ℝ) {M R d : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ) {T : ℝ}
    (φ : Fin M → TauCeti.W1p volume (spaceTimeBox T d) 2)
    (σ : Fin M → Fin d → TauCeti.W1p volume (spaceTimeBox T d) 2)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : SystemPointSpace M R d :=
  mkSystemPt
    (WithLp.toLp 2 fun i : Fin M ↦ (TauCeti.W1p.gradient (φ i) : _ → _) p 0 +
      β * ∑ r : Fin d, (TauCeti.W1p.gradient (σ i r) : _ → _) p r.succ)
    (WithLp.toLp 2 fun i : Fin M ↦
      WithLp.toLp 2 fun r : Fin d ↦ (TauCeti.W1p.gradient (φ i) : _ → _) p r.succ)
    (WithLp.toLp 2 fun q : Fin R ↦ ∑ i : Fin M, Γ i q * (TauCeti.W1p.value (φ i) : _ → ℝ) p)
    (WithLp.toLp 2 fun i : Fin M ↦
      WithLp.toLp 2 fun r : Fin d ↦ (TauCeti.W1p.value (σ i r) : _ → ℝ) p)

/-- Definitional unfolding of `systemContDiffOp`. -/
theorem systemContDiffOp_def (β : ℝ) {M R d : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ) {T : ℝ}
    (φ : Fin M → TauCeti.W1p volume (spaceTimeBox T d) 2)
    (σ : Fin M → Fin d → TauCeti.W1p volume (spaceTimeBox T d) 2)
    (p : EuclideanSpace ℝ (Fin (d + 1))) :
    systemContDiffOp β Γ φ σ p = mkSystemPt
      (WithLp.toLp 2 fun i : Fin M ↦ (TauCeti.W1p.gradient (φ i) : _ → _) p 0 +
        β * ∑ r : Fin d, (TauCeti.W1p.gradient (σ i r) : _ → _) p r.succ)
      (WithLp.toLp 2 fun i : Fin M ↦
        WithLp.toLp 2 fun r : Fin d ↦ (TauCeti.W1p.gradient (φ i) : _ → _) p r.succ)
      (WithLp.toLp 2 fun q : Fin R ↦ ∑ i : Fin M, Γ i q * (TauCeti.W1p.value (φ i) : _ → ℝ) p)
      (WithLp.toLp 2 fun i : Fin M ↦
        WithLp.toLp 2 fun r : Fin d ↦ (TauCeti.W1p.value (σ i r) : _ → ℝ) p) := by rfl

/-- Continuous multi-species saddle-point Lagrangian over `Ω_T = (0, T) × (0, 1)^d`. -/
def systemContSaddleLag (β : ℝ) {M R d : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ) {T : ℝ}
    (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ) (F G : (Fin M → ℝ) → ℝ)
    (u : EuclideanSpace ℝ (Fin (d + 1)) → SystemPointSpace M R d)
    (ρT : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : Fin M → TauCeti.W1p volume (spaceTimeBox T d) 2)
    (σ : Fin M → Fin d → TauCeti.W1p volume (spaceTimeBox T d) 2)
    (φ0 φT : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ p in (spaceTimeBox T d : Set _), systemHReal V₁ V₃ V₂ F (u p)) -
  (∫ p in (spaceTimeBox T d : Set _), ⟪u p, systemContDiffOp β Γ φ σ p⟫_ℝ) +
  ((∫ x in (openBox (0 : Fin d → ℝ) 1 : Set _), G (ρT x)) +
   (∫ x in (openBox (0 : Fin d → ℝ) 1 : Set _),
    ∑ i : Fin M, (ρT x i * φT i x - ρ0 i x * φ0 i x)))

/-- Definitional unfolding of `systemContSaddleLag`. -/
theorem systemContSaddleLag_def (β : ℝ) {M R d : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ) {T : ℝ}
    (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ) (F G : (Fin M → ℝ) → ℝ)
    (u : EuclideanSpace ℝ (Fin (d + 1)) → SystemPointSpace M R d)
    (ρT : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : Fin M → TauCeti.W1p volume (spaceTimeBox T d) 2)
    (σ : Fin M → Fin d → TauCeti.W1p volume (spaceTimeBox T d) 2)
    (φ0 φT : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) :
    systemContSaddleLag β Γ V₁ V₃ V₂ F G u ρT ρ0 φ σ φ0 φT =
      (∫ p in (spaceTimeBox T d : Set _), systemHReal V₁ V₃ V₂ F (u p)) -
      (∫ p in (spaceTimeBox T d : Set _), ⟪u p, systemContDiffOp β Γ φ σ p⟫_ℝ) +
      ((∫ x in (openBox (0 : Fin d → ℝ) 1 : Set _), G (ρT x)) +
       (∫ x in (openBox (0 : Fin d → ℝ) 1 : Set _),
        ∑ i : Fin M, (ρT x i * φT i x - ρ0 i x * φ0 i x))) := by rfl

/-- Pointwise evaluation of `(ρ_h, m_h, s_h, n_h) ∈ [W_h^{k-1}]^{(2d+1)M+R}` in
`SystemPointSpace M R d`. -/
def systemDGFunPt {M R d : ℕ} {T : ℝ} {N_T N_s k : ℕ}
    (ρh : Fin M → SpaceTimeDGFun d T N_T N_s k)
    (mh : Fin M → Fin d → SpaceTimeDGFun d T N_T N_s k)
    (sh : Fin R → SpaceTimeDGFun d T N_T N_s k)
    (nh : Fin M → Fin d → SpaceTimeDGFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : SystemPointSpace M R d :=
  mkSystemPt (WithLp.toLp 2 fun i : Fin M ↦ ρh i p)
    (WithLp.toLp 2 fun i : Fin M ↦ WithLp.toLp 2 fun r : Fin d ↦ mh i r p)
    (WithLp.toLp 2 fun q : Fin R ↦ sh q p)
    (WithLp.toLp 2 fun i : Fin M ↦ WithLp.toLp 2 fun r : Fin d ↦ nh i r p)

/-- Definitional unfolding of `systemDGFunPt`. -/
theorem systemDGFunPt_def {M R d : ℕ} {T : ℝ} {N_T N_s k : ℕ}
    (ρh : Fin M → SpaceTimeDGFun d T N_T N_s k)
    (mh : Fin M → Fin d → SpaceTimeDGFun d T N_T N_s k)
    (sh : Fin R → SpaceTimeDGFun d T N_T N_s k)
    (nh : Fin M → Fin d → SpaceTimeDGFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) :
    systemDGFunPt ρh mh sh nh p = mkSystemPt (WithLp.toLp 2 fun i : Fin M ↦ ρh i p)
      (WithLp.toLp 2 fun i : Fin M ↦ WithLp.toLp 2 fun r : Fin d ↦ mh i r p)
      (WithLp.toLp 2 fun q : Fin R ↦ sh q p)
      (WithLp.toLp 2 fun i : Fin M ↦ WithLp.toLp 2 fun r : Fin d ↦ nh i r p) := by rfl

/-- Nodal evaluation of `(ρ_h, m_h, s_h, n_h) ∈ [W_h^{k-1}]^{(2d+1)M+R}` at space-time node
`idx`. -/
def systemDGNodal {M R d : ℕ} {T : ℝ} {N_T N_s k : ℕ}
    (ρh : Fin M → SpaceTimeDGFun d T N_T N_s k)
    (mh : Fin M → Fin d → SpaceTimeDGFun d T N_T N_s k)
    (sh : Fin R → SpaceTimeDGFun d T N_T N_s k)
    (nh : Fin M → Fin d → SpaceTimeDGFun d T N_T N_s k)
    (idx : STNodeIdx d N_T N_s k) : SystemPointSpace M R d :=
  mkSystemPt (WithLp.toLp 2 fun i : Fin M ↦ (ρh i).coeffs idx)
    (WithLp.toLp 2 fun i : Fin M ↦ WithLp.toLp 2 fun r : Fin d ↦ (mh i r).coeffs idx)
    (WithLp.toLp 2 fun q : Fin R ↦ (sh q).coeffs idx)
    (WithLp.toLp 2 fun i : Fin M ↦ WithLp.toLp 2 fun r : Fin d ↦ (nh i r).coeffs idx)

/-- Definitional unfolding of `systemDGNodal`. -/
theorem systemDGNodal_def {M R d : ℕ} {T : ℝ} {N_T N_s k : ℕ}
    (ρh : Fin M → SpaceTimeDGFun d T N_T N_s k)
    (mh : Fin M → Fin d → SpaceTimeDGFun d T N_T N_s k)
    (sh : Fin R → SpaceTimeDGFun d T N_T N_s k)
    (nh : Fin M → Fin d → SpaceTimeDGFun d T N_T N_s k)
    (idx : STNodeIdx d N_T N_s k) :
    systemDGNodal ρh mh sh nh idx =
      mkSystemPt (WithLp.toLp 2 fun i : Fin M ↦ (ρh i).coeffs idx)
        (WithLp.toLp 2 fun i : Fin M ↦ WithLp.toLp 2 fun r : Fin d ↦ (mh i r).coeffs idx)
        (WithLp.toLp 2 fun q : Fin R ↦ (sh q).coeffs idx)
        (WithLp.toLp 2 fun i : Fin M ↦ WithLp.toLp 2 fun r : Fin d ↦ (nh i r).coeffs idx) := by
  rfl

/-- Exact nodal quadrature decoupling for `(ρ_h, m_h, s_h, n_h) ∈ [W_h^{k-1}]^{(2d+1)M+R}`. -/
theorem systemSTQuad_nodal_reduction {T : ℝ} (hT : 0 < T) {M R d N_T N_s k : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (f : SystemPointSpace M R d → ℝ)
    (ρh : Fin M → SpaceTimeDGFun d T N_T N_s k)
    (mh : Fin M → Fin d → SpaceTimeDGFun d T N_T N_s k)
    (sh : Fin R → SpaceTimeDGFun d T N_T N_s k)
    (nh : Fin M → Fin d → SpaceTimeDGFun d T N_T N_s k) :
    spaceTimeGLQuad T N_T N_s k (fun p ↦ f (systemDGFunPt ρh mh sh nh p)) =
      ∑ idx : STNodeIdx d N_T N_s k,
        spaceTimeGLWeight T N_T N_s k idx * f (systemDGNodal ρh mh sh nh idx) :=
  Finset.sum_congr rfl fun _ _ ↦ by
    simp only [systemDGFunPt_def, systemDGNodal_def, SpaceTimeDGFun.eval_node hT hNT hNs]

/-- Semi-discrete multi-species finite-element saddle-point Lagrangian prior to quadrature. -/
def systemSemiDiscreteSaddleLag (β : ℝ) {M R d : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ)
    {T : ℝ} {N_T N_s k : ℕ} (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
    (F G : (Fin M → ℝ) → ℝ)
    (ρh : Fin M → SpaceTimeDGFun d T N_T N_s k)
    (mh : Fin M → Fin d → SpaceTimeDGFun d T N_T N_s k)
    (sh : Fin R → SpaceTimeDGFun d T N_T N_s k)
    (nh : Fin M → Fin d → SpaceTimeDGFun d T N_T N_s k)
    (ρTh : Fin M → SpatialDGFun d N_s k) (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φh : (Fin M → SpaceTimeFEMFun d T N_T N_s k) ×
      (Fin M → SpaceTimeNormalZeroFEMFun d T N_T N_s k)) : ℝ :=
  (∫ p in (spaceTimeBox T d : Set _), systemHReal V₁ V₃ V₂ F (systemDGFunPt ρh mh sh nh p)) -
  (∫ p in (spaceTimeBox T d : Set _), ⟪systemDGFunPt ρh mh sh nh p, systemDiffOp β Γ Φh p⟫_ℝ) +
  ((∫ x in (openBox (0 : Fin d → ℝ) 1 : Set _), G (fun i ↦ ρTh i x)) +
   (∫ x in (openBox (0 : Fin d → ℝ) 1 : Set _),
    ∑ i : Fin M, (ρTh i x * Φh.1 i (spaceTimePair T x) - ρ0 i x * Φh.1 i (spaceTimePair 0 x))))

/-- Definitional unfolding of `systemSemiDiscreteSaddleLag`. -/
theorem systemSemiDiscreteSaddleLag_def (β : ℝ) {M R d : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ)
    {T : ℝ} {N_T N_s k : ℕ} (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
    (F G : (Fin M → ℝ) → ℝ)
    (ρh : Fin M → SpaceTimeDGFun d T N_T N_s k)
    (mh : Fin M → Fin d → SpaceTimeDGFun d T N_T N_s k)
    (sh : Fin R → SpaceTimeDGFun d T N_T N_s k)
    (nh : Fin M → Fin d → SpaceTimeDGFun d T N_T N_s k)
    (ρTh : Fin M → SpatialDGFun d N_s k) (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φh : (Fin M → SpaceTimeFEMFun d T N_T N_s k) ×
      (Fin M → SpaceTimeNormalZeroFEMFun d T N_T N_s k)) :
    systemSemiDiscreteSaddleLag β Γ V₁ V₃ V₂ F G ρh mh sh nh ρTh ρ0 Φh =
      (∫ p in (spaceTimeBox T d : Set _), systemHReal V₁ V₃ V₂ F (systemDGFunPt ρh mh sh nh p)) -
      (∫ p in (spaceTimeBox T d : Set _),
        ⟪systemDGFunPt ρh mh sh nh p, systemDiffOp β Γ Φh p⟫_ℝ) +
      ((∫ x in (openBox (0 : Fin d → ℝ) 1 : Set _), G (fun i ↦ ρTh i x)) +
       (∫ x in (openBox (0 : Fin d → ℝ) 1 : Set _), ∑ i : Fin M,
         (ρTh i x * Φh.1 i (spaceTimePair T x) - ρ0 i x * Φh.1 i (spaceTimePair 0 x)))) := by rfl

/-- Almost-everywhere compatibility between `systemContDiffOp` under `toW1p` / `toW1pVec` and
`systemDiffOp`. -/
theorem systemContDiffOp_toW1p_ae (β : ℝ) {M R d : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ)
    {T : ℝ} (hT : 0 < T) {N_T N_s k : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (Φh : (Fin M → SpaceTimeFEMFun d T N_T N_s k) ×
      (Fin M → SpaceTimeNormalZeroFEMFun d T N_T N_s k)) :
    systemContDiffOp β Γ (fun i ↦ SpaceTimeFEMFun.toW1p hT hNT hNs (Φh.1 i))
      (fun i ↦ SpaceTimeNormalZeroFEMFun.toW1pVec hT hNT hNs (Φh.2 i)) =ᵐ[
      volume.restrict (spaceTimeBox T d : Set _)] systemDiffOp β Γ Φh := by
  filter_upwards [ae_all_iff.mpr fun i ↦ SpaceTimeFEMFun.value_toW1p_ae hT hNT hNs (Φh.1 i),
    ae_all_iff.mpr fun i ↦ SpaceTimeFEMFun.gradient_toW1p_ae hT hNT hNs (Φh.1 i),
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun r ↦
      SpaceTimeFEMFun.value_toW1p_ae hT hNT hNs ((Φh.2 i).comp r),
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun r ↦
      SpaceTimeFEMFun.gradient_toW1p_ae hT hNT hNs ((Φh.2 i).comp r)]
    with p hpv hpg hsv hsg
  apply SystemPointSpace.ext
  · ext i; simp [systemContDiffOp_def, systemDiffOp_def, hpg i, hsg i,
      SpaceTimeNormalZeroFEMFun.divX_def]
  · ext i r; simp [systemContDiffOp_def, systemDiffOp_def, hpg i]
  · ext q; simp [systemContDiffOp_def, systemDiffOp_def, hpv]
  · ext i r; simp [systemContDiffOp_def, systemDiffOp_def, hsv i]

/-- Embedding finite-element arguments via `toLp`, `toW1p`, and `toW1pVec` identifies
`systemSemiDiscreteSaddleLag` with `systemContSaddleLag`. -/
theorem systemSemiDiscreteSaddleLag_eq_systemContSaddleLag (β : ℝ) {M R d : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) {T : ℝ} (hT : 0 < T) {N_T N_s k : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (hk : 1 ≤ k)
    (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ) (F G : (Fin M → ℝ) → ℝ)
    (ρh : Fin M → SpaceTimeDGFun d T N_T N_s k)
    (mh : Fin M → Fin d → SpaceTimeDGFun d T N_T N_s k)
    (sh : Fin R → SpaceTimeDGFun d T N_T N_s k)
    (nh : Fin M → Fin d → SpaceTimeDGFun d T N_T N_s k)
    (ρTh : Fin M → SpatialDGFun d N_s k) (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φh : (Fin M → SpaceTimeFEMFun d T N_T N_s k) ×
      (Fin M → SpaceTimeNormalZeroFEMFun d T N_T N_s k)) :
    systemSemiDiscreteSaddleLag β Γ V₁ V₃ V₂ F G ρh mh sh nh ρTh ρ0 Φh =
      systemContSaddleLag β Γ V₁ V₃ V₂ F G
        (fun p ↦ mkSystemPt
          (WithLp.toLp 2 fun i ↦ SpaceTimeDGFun.toLp hT hNT hNs hk (ρh i) p)
          (WithLp.toLp 2 fun i ↦
            WithLp.toLp 2 fun r ↦ SpaceTimeDGFun.toLp hT hNT hNs hk (mh i r) p)
          (WithLp.toLp 2 fun q ↦ SpaceTimeDGFun.toLp hT hNT hNs hk (sh q) p)
          (WithLp.toLp 2 fun i ↦
            WithLp.toLp 2 fun r ↦ SpaceTimeDGFun.toLp hT hNT hNs hk (nh i r) p))
        (fun x i ↦ SpatialDGFun.toLp hNs hk (ρTh i) x) ρ0
        (fun i ↦ SpaceTimeFEMFun.toW1p hT hNT hNs (Φh.1 i))
        (fun i ↦ SpaceTimeNormalZeroFEMFun.toW1pVec hT hNT hNs (Φh.2 i))
        (fun i x ↦ Φh.1 i (spaceTimePair 0 x)) (fun i x ↦ Φh.1 i (spaceTimePair T x)) := by
  have hu_ae : systemDGFunPt ρh mh sh nh =ᵐ[volume.restrict (spaceTimeBox T d : Set _)]
      fun p ↦ mkSystemPt
        (WithLp.toLp 2 fun i ↦ SpaceTimeDGFun.toLp hT hNT hNs hk (ρh i) p)
        (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun r ↦ SpaceTimeDGFun.toLp hT hNT hNs hk (mh i r) p)
        (WithLp.toLp 2 fun q ↦ SpaceTimeDGFun.toLp hT hNT hNs hk (sh q) p)
        (WithLp.toLp 2 fun i ↦
          WithLp.toLp 2 fun r ↦ SpaceTimeDGFun.toLp hT hNT hNs hk (nh i r) p) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ SpaceTimeDGFun.toLp_ae hT hNT hNs hk (ρh i),
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun r ↦ SpaceTimeDGFun.toLp_ae hT hNT hNs hk (mh i r),
      ae_all_iff.mpr fun q ↦ SpaceTimeDGFun.toLp_ae hT hNT hNs hk (sh q),
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun r ↦
        SpaceTimeDGFun.toLp_ae hT hNT hNs hk (nh i r)] with p hρ hm hs hn
    apply SystemPointSpace.ext
    · ext i; simp [systemDGFunPt_def, hρ i]
    · ext i r; simp [systemDGFunPt_def, hm i r]
    · ext q; simp [systemDGFunPt_def, hs q]
    · ext i r; simp [systemDGFunPt_def, hn i r]
  have hρT_ae : (fun x (i : Fin M) ↦ ρTh i x) =ᵐ[
      volume.restrict (openBox (0 : Fin d → ℝ) 1 : Set _)]
      fun x (i : Fin M) ↦ SpatialDGFun.toLp hNs hk (ρTh i) x := by
    filter_upwards [ae_all_iff.mpr fun i ↦ SpatialDGFun.toLp_ae hNs hk (ρTh i)] with x hx
    ext i; exact (hx i).symm
  have hD_ae := (systemContDiffOp_toW1p_ae β Γ hT hNT hNs Φh).symm
  exact congrArg₂ (· + ·)
    (congrArg₂ (· - ·)
      (integral_congr_ae (hu_ae.mono fun p hp ↦ congrArg (systemHReal V₁ V₃ V₂ F) hp))
      (integral_congr_ae ((hu_ae.and hD_ae).mono fun p ⟨h1, h2⟩ ↦ congrArg₂ (⟪·, ·⟫_ℝ) h1 h2)))
    (congrArg₂ (· + ·)
      (integral_congr_ae (hρT_ae.mono fun x hx ↦ congrArg G hx))
      (integral_congr_ae (hρT_ae.mono fun x hx ↦ Finset.sum_congr rfl fun i _ ↦ by
        rw [show (ρTh i).eval x = SpatialDGFun.toLp hNs hk (ρTh i) x from congrFun hx i])))

end Papers.arxiv_2306_06287

end
end

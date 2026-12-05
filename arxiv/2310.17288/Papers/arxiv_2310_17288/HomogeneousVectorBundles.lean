module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duván Cardona, André Pedroso Kowacs,
   "Global hypoellipticity of $G$-invariant operators on homogeneous vector bundles",
   arXiv:2310.17288, https://arxiv.org/abs/2310.17288. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RepresentationTheory.Basic
public import Papers.arxiv_2310_17288.Defs

import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.RepresentationTheory.Continuous.Unitary.Basic

/-!
# Homogeneous Vector Bundles, $\chi_\tau$, Quantisation, and $K$-Equivariant Fourier Subspaces

This module formalizes Sections 2.0.3–2.0.5 (`\label{Subsection:hom}`, `main.tex:360-440`) of
Duván Cardona and André Pedroso Kowacs, *Global hypoellipticity of $G$-invariant operators on
homogeneous vector bundles* (`arXiv:2310.17288v1`), and establishes the Fourier-side
$K$-equivariant active column subspace `tauEquivariantSubspace` linking `TauEquivariantFun` to
the sharp bundle global hypoellipticity criterion in `HomogeneousHypoellipticity.lean`.
-/

public section

noncomputable section

open Filter Finset
open scoped BigOperators ComplexOrder InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2310_17288

/-! ### 1. Homogeneous Vector Bundles $G \times_\tau E_0$, $\chi_\tau$, and Quantisation -/

section HomogeneousBundleTheory

variable {G : Type*} [Group G] {K : Subgroup G}
variable {E₀ F₀ : Type*} [AddCommGroup E₀] [Module ℂ E₀] [AddCommGroup F₀] [Module ℂ F₀]

private lemma rep_apply_mul (τ : Representation ℂ K E₀) (k₁ k₂ : K) (v : E₀) :
    τ k₁ (τ k₂ v) = τ (k₁ * k₂) v := by
  rw [map_mul]; rfl

private lemma rep_apply_inv_self (τ : Representation ℂ K E₀) (k : K) (v : E₀) :
    τ k (τ k⁻¹ v) = v := by
  rw [rep_apply_mul, mul_inv_cancel, map_one]; rfl

private lemma rep_apply_self_inv (τ : Representation ℂ K E₀) (k : K) (v : E₀) :
    τ k⁻¹ (τ k v) = v := by
  rw [rep_apply_mul, inv_mul_cancel, map_one]; rfl

private lemma rep_one_apply (τ : Representation ℂ K E₀) (v : E₀) :
    τ 1 v = v := by
  rw [map_one]; rfl

/-- Right $K$-orbit equivalence relation on $G \times E_0$ defining $G \times_\tau E_0 =
(G \times E_0)/K$ (`main.tex:372`): $(g, v) \sim (g k, \tau(k)^{-1} v)$ for $k \in K$. -/
def homBundleSetoid (τ : Representation ℂ K E₀) : Setoid (G × E₀) where
  r p q := ∃ k : K, q = (p.1 * (k : G), τ k⁻¹ p.2)
  iseqv := by
    refine ⟨fun ⟨g, v⟩ ↦ ⟨1, by simp⟩, ?_, ?_⟩
    · rintro ⟨g₁, v₁⟩ ⟨g₂, v₂⟩ ⟨k, hk⟩
      rcases Prod.mk.inj hk with ⟨rfl, rfl⟩
      refine ⟨k⁻¹, Prod.ext (by simp [mul_assoc]) ?_⟩
      dsimp only
      rw [inv_inv, rep_apply_inv_self]
    · rintro ⟨g₁, v₁⟩ ⟨g₂, v₂⟩ ⟨g₃, v₃⟩ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
      rcases Prod.mk.inj hk₁ with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hk₂ with ⟨rfl, rfl⟩
      refine ⟨k₁ * k₂, Prod.ext (by simp [mul_assoc]) ?_⟩
      dsimp only
      rw [mul_inv_rev, rep_apply_mul]

variable (G K E₀) in
/-- The homogeneous vector bundle $G \times_\tau E_0 = (G \times E_0)/K$ over $M = G/K$
(`main.tex:372-376`). -/
@[expose]
def HomogeneousBundle (τ : Representation ℂ K E₀) : Type _ :=
  Quotient (homBundleSetoid τ)

/-- Equivalence class $[g, v] \in G \times_\tau E_0$ of $(g, v) \in G \times E_0$. -/
@[expose]
def HomogeneousBundle.mk (τ : Representation ℂ K E₀) (g : G) (v : E₀) :
    HomogeneousBundle G K E₀ τ :=
  Quotient.mk (homBundleSetoid τ) (g, v)

/-- Right $K$-invariance identity $[g k, \tau(k)^{-1} v] = [g, v]$ in $G \times_\tau E_0$. -/
theorem HomogeneousBundle.mk_mul_coe_inv (τ : Representation ℂ K E₀)
    (g : G) (k : K) (v : E₀) :
    HomogeneousBundle.mk τ (g * (k : G)) (τ k⁻¹ v) = HomogeneousBundle.mk τ g v :=
  (@Quotient.sound _ (homBundleSetoid τ) (g, v) (g * (k : G), τ k⁻¹ v) ⟨k, rfl⟩).symm

/-- Equivalent right $K$-invariance identity $[g k, v] = [g, \tau(k) v]$ in $G \times_\tau E_0$. -/
theorem HomogeneousBundle.mk_mul_coe (τ : Representation ℂ K E₀)
    (g : G) (k : K) (v : E₀) :
    HomogeneousBundle.mk τ (g * (k : G)) v = HomogeneousBundle.mk τ g (τ k v) := by
  have h := HomogeneousBundle.mk_mul_coe_inv τ g k (τ k v)
  rwa [rep_apply_self_inv] at h

/-- Bundle projection $p : G \times_\tau E_0 \to G/K$ sending $[g, v] \mapsto g K$
(`main.tex:362, 372`). -/
@[expose]
def HomogeneousBundle.proj {τ : Representation ℂ K E₀} :
    HomogeneousBundle G K E₀ τ → G ⧸ K :=
  Quotient.lift (fun p : G × E₀ ↦ QuotientGroup.mk p.1) (by
    rintro ⟨g₁, v₁⟩ ⟨g₂, v₂⟩ ⟨k, hk⟩
    rcases Prod.mk.inj hk with ⟨rfl, -⟩
    exact (QuotientGroup.eq.mpr (by simp [mul_assoc])).symm)

/-- The projection of $[g, v]$ is the coset $g K$. -/
@[simp, grind =]
theorem HomogeneousBundle.proj_mk (τ : Representation ℂ K E₀) (g : G) (v : E₀) :
    HomogeneousBundle.proj (HomogeneousBundle.mk τ g v) = QuotientGroup.mk g := by
  rfl

/-- Left $G$-action on $G \times_\tau E_0$ given by $h \cdot [g, v] = [h g, v]$
(`main.tex:362-366`). -/
instance HomogeneousBundle.instMulAction (τ : Representation ℂ K E₀) :
    MulAction G (HomogeneousBundle G K E₀ τ) where
  smul h := Quotient.lift (fun p : G × E₀ ↦ HomogeneousBundle.mk τ (h * p.1) p.2) (by
    rintro ⟨g₁, v₁⟩ ⟨g₂, v₂⟩ ⟨k, hk⟩
    rcases Prod.mk.inj hk with ⟨rfl, rfl⟩
    simpa [mul_assoc] using (HomogeneousBundle.mk_mul_coe_inv τ (h * g₁) k v₁).symm)
  one_smul z := Quotient.inductionOn z fun ⟨g, v⟩ ↦ by
    change HomogeneousBundle.mk τ (1 * g) v = HomogeneousBundle.mk τ g v
    rw [one_mul]
  mul_smul h₁ h₂ z := Quotient.inductionOn z fun ⟨g, v⟩ ↦ by
    change HomogeneousBundle.mk τ ((h₁ * h₂) * g) v = HomogeneousBundle.mk τ (h₁ * (h₂ * g)) v
    rw [mul_assoc]

/-- Evaluation of the left $G$-action on $[g, v] \in G \times_\tau E_0$. -/
@[simp, grind =]
theorem HomogeneousBundle.smul_mk (τ : Representation ℂ K E₀) (h g : G) (v : E₀) :
    h • HomogeneousBundle.mk τ g v = HomogeneousBundle.mk τ (h * g) v := by
  rfl

/-- Equivariance of the bundle projection: $p(h \cdot z) = h \cdot p(z)$, expressing
$h \cdot E_x = E_{h x}$ (`main.tex:364`). -/
@[simp, grind =]
theorem HomogeneousBundle.proj_smul {τ : Representation ℂ K E₀}
    (h : G) (z : HomogeneousBundle G K E₀ τ) :
    HomogeneousBundle.proj (h • z) = h • HomogeneousBundle.proj z :=
  Quotient.inductionOn z fun ⟨_, _⟩ ↦ rfl

/-- Canonical retraction onto the fiber $E_0 = p^{-1}(e_G K)$ at the identity coset, sending
$[k, v] \mapsto \tau(k) v$ for $k \in K$ (`main.tex:372, 385`). -/
def HomogeneousBundle.fiberAtOne (τ : Representation ℂ K E₀) :
    HomogeneousBundle G K E₀ τ → E₀ :=
  Quotient.lift
    (fun p : G × E₀ ↦ by
      classical
      exact if hk : p.1 ∈ K then τ ⟨p.1, hk⟩ p.2 else 0)
    (by
      rintro ⟨g₁, v₁⟩ ⟨g₂, v₂⟩ ⟨k, hk⟩
      rcases Prod.mk.inj hk with ⟨rfl, rfl⟩
      classical
      by_cases hg₁ : g₁ ∈ K
      · have hg₂ : g₁ * (k : G) ∈ K := K.mul_mem hg₁ k.2
        have hsub : (⟨g₁ * (k : G), hg₂⟩ : K) = ⟨g₁, hg₁⟩ * k := rfl
        dsimp only
        simp only [hg₁, hg₂, ↓reduceDIte, hsub, ← rep_apply_mul, rep_apply_inv_self]
      · have hg₂ : g₁ * (k : G) ∉ K := fun h ↦ hg₁ ((K.mul_mem_cancel_right k.2).mp h)
        dsimp only
        simp only [hg₁, hg₂, ↓reduceDIte])

/-- On the identity fiber $[1, v]$, `fiberAtOne` recovers $v$. -/
@[simp, grind =]
theorem HomogeneousBundle.fiberAtOne_mk_one (τ : Representation ℂ K E₀) (v : E₀) :
    HomogeneousBundle.fiberAtOne τ (HomogeneousBundle.mk τ 1 v) = v := by
  classical
  change (if hk : (1 : G) ∈ K then τ ⟨1, hk⟩ v else 0) = v
  simp only [K.one_mem, ↓reduceDIte]
  exact rep_one_apply τ v

/-- On $[k, v]$ for $k \in K$, `fiberAtOne` gives $\tau(k) v$. -/
@[simp, grind =]
theorem HomogeneousBundle.fiberAtOne_mk_coe (τ : Representation ℂ K E₀) (k : K) (v : E₀) :
    HomogeneousBundle.fiberAtOne τ (HomogeneousBundle.mk τ (k : G) v) = τ k v := by
  classical
  change (if hk : (k : G) ∈ K then τ ⟨(k : G), hk⟩ v else 0) = τ k v
  simp only [k.2, ↓reduceDIte]

/-- Every element $z \in p^{-1}(e_G K)$ in the fiber over the identity coset satisfies
$[1, \mathrm{fiberAtOne}(z)] = z$. -/
theorem HomogeneousBundle.mk_one_fiberAtOne (τ : Representation ℂ K E₀)
    {z : HomogeneousBundle G K E₀ τ}
    (hz : HomogeneousBundle.proj z = QuotientGroup.mk (1 : G)) :
    HomogeneousBundle.mk τ 1 (HomogeneousBundle.fiberAtOne τ z) = z := by
  refine Quotient.inductionOn z (fun ⟨g, v⟩ hproj ↦ ?_) hz
  change QuotientGroup.mk g = QuotientGroup.mk (1 : G) at hproj
  have hg : g ∈ K := by
    have h1 := QuotientGroup.eq.mp hproj
    simpa using K.inv_mem h1
  let k : K := ⟨g, hg⟩
  change HomogeneousBundle.mk τ 1
    (HomogeneousBundle.fiberAtOne τ (HomogeneousBundle.mk τ (k : G) v)) =
    HomogeneousBundle.mk τ (k : G) v
  rw [HomogeneousBundle.fiberAtOne_mk_coe]
  simpa using (HomogeneousBundle.mk_mul_coe τ 1 k v).symm

variable (G K E₀) in
/-- Space of sections $\Gamma(E)$ of the homogeneous vector bundle $E = G \times_\tau E_0 \to G/K$
(`main.tex:367`). -/
structure BundleSection (τ : Representation ℂ K E₀) where
  /-- Underlying map $G/K \to G \times_\tau E_0$ of a section. -/
  toFun : G ⧸ K → HomogeneousBundle G K E₀ τ
  /-- Section condition $p(s(x)) = x$ for every $x \in G/K$. -/
  proj_toFun : ∀ x : G ⧸ K, HomogeneousBundle.proj (toFun x) = x

/-- `FunLike` instance for sections $s \in \Gamma(E)$. -/
instance BundleSection.instFunLike (τ : Representation ℂ K E₀) :
    FunLike (BundleSection G K E₀ τ) (G ⧸ K) (HomogeneousBundle G K E₀ τ) where
  coe s := s.toFun
  coe_injective s₁ s₂ h := by cases s₁; cases s₂; congr

/-- A section $s \in \Gamma(E)$ projects to the identity on $M = G/K$: $p(s(x)) = x$. -/
@[simp, grind =]
theorem BundleSection.proj_apply {τ : Representation ℂ K E₀}
    (s : BundleSection G K E₀ τ) (x : G ⧸ K) :
    HomogeneousBundle.proj (s x) = x :=
  s.proj_toFun x

/-- Extensionality for bundle sections. -/
@[ext]
theorem BundleSection.ext {τ : Representation ℂ K E₀}
    {s₁ s₂ : BundleSection G K E₀ τ} (h : ∀ x : G ⧸ K, s₁ x = s₂ x) : s₁ = s₂ :=
  DFunLike.ext s₁ s₂ h

/-- Left $G$-action on sections $\Gamma(E)$ given by $(g \cdot s)(x) = g \cdot s(g^{-1} x)$
(`main.tex:367-370`). -/
instance BundleSection.instMulAction (τ : Representation ℂ K E₀) :
    MulAction G (BundleSection G K E₀ τ) where
  smul g s :=
    ⟨fun x ↦ g • s (g⁻¹ • x), fun x ↦ by
      rw [HomogeneousBundle.proj_smul, BundleSection.proj_apply, smul_inv_smul]⟩
  one_smul s := by ext x; change (1 : G) • s ((1 : G)⁻¹ • x) = s x; simp
  mul_smul g₁ g₂ s := by
    ext x
    change (g₁ * g₂) • s ((g₁ * g₂)⁻¹ • x) = g₁ • (g₂ • s (g₂⁻¹ • (g₁⁻¹ • x)))
    simp [mul_smul]

/-- Pointwise evaluation of the left $G$-action on a section (`main.tex:369`). -/
@[simp, grind =]
theorem BundleSection.smul_apply {τ : Representation ℂ K E₀}
    (g : G) (s : BundleSection G K E₀ τ) (x : G ⧸ K) :
    (g • s) x = g • s (g⁻¹ • x) := by
  rfl

/-- Right $K$-equivariance condition $f(g k) = \tau(k)^{-1} f(g)$ defining $C(G, E_0)^\tau$
(equation (2.2), `main.tex:379`). -/
@[expose]
def IsTauEquivariant (τ : Representation ℂ K E₀) (f : G → E₀) : Prop :=
  ∀ (g : G) (k : K), f (g * (k : G)) = τ k⁻¹ (f g)

/-- Unfolding of `IsTauEquivariant`. -/
@[simp, grind =]
theorem isTauEquivariant_iff (τ : Representation ℂ K E₀) (f : G → E₀) :
    IsTauEquivariant τ f ↔ ∀ (g : G) (k : K), f (g * (k : G)) = τ k⁻¹ (f g) :=
  Iff.rfl

variable (G K E₀) in
/-- The space $C(G, E_0)^\tau = \{f : G \to E_0 \mid \forall g \in G, \forall k \in K,
f(g k) = \tau(k)^{-1} f(g)\}$ (`main.tex:379`). -/
structure TauEquivariantFun (τ : Representation ℂ K E₀) where
  /-- Underlying function $G \to E_0$. -/
  toFun : G → E₀
  /-- Right $K$-equivariance property $f(g k) = \tau(k)^{-1} f(g)$. -/
  equivariant' : IsTauEquivariant τ toFun

/-- `FunLike` instance for $\tau$-equivariant functions. -/
instance TauEquivariantFun.instFunLike (τ : Representation ℂ K E₀) :
    FunLike (TauEquivariantFun G K E₀ τ) G E₀ where
  coe f := f.toFun
  coe_injective f₁ f₂ h := by cases f₁; cases f₂; congr

/-- Every $f \in C(G, E_0)^\tau$ satisfies $f(g k) = \tau(k)^{-1} f(g)$. -/
theorem TauEquivariantFun.equivariant {τ : Representation ℂ K E₀}
    (f : TauEquivariantFun G K E₀ τ) (g : G) (k : K) :
    f (g * (k : G)) = τ k⁻¹ (f g) :=
  f.equivariant' g k

/-- Extensionality for $\tau$-equivariant functions. -/
@[ext]
theorem TauEquivariantFun.ext {τ : Representation ℂ K E₀}
    {f₁ f₂ : TauEquivariantFun G K E₀ τ} (h : ∀ g : G, f₁ g = f₂ g) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

/-- Left translation $G$-action on $C(G, E_0)^\tau$ given by $(h \cdot f)(g) = f(h^{-1} g)$. -/
instance TauEquivariantFun.instMulAction (τ : Representation ℂ K E₀) :
    MulAction G (TauEquivariantFun G K E₀ τ) where
  smul h f :=
    ⟨fun g ↦ f (h⁻¹ * g), fun g k ↦ by
      dsimp only
      rw [← mul_assoc]
      exact f.equivariant (h⁻¹ * g) k⟩
  one_smul f := by ext g; change f ((1 : G)⁻¹ * g) = f g; simp
  mul_smul h₁ h₂ f := by
    ext g
    change f ((h₁ * h₂)⁻¹ * g) = f (h₂⁻¹ * (h₁⁻¹ * g))
    simp [mul_assoc]

/-- Pointwise evaluation of the left $G$-action on $C(G, E_0)^\tau$. -/
@[simp, grind =]
theorem TauEquivariantFun.smul_apply {τ : Representation ℂ K E₀}
    (h : G) (f : TauEquivariantFun G K E₀ τ) (g : G) :
    (h • f) g = f (h⁻¹ * g) := by
  rfl

/-- **Remark 2.1** (`\chi_\tau` identification, equation (2.3), `main.tex:382-388`): canonical
bijection $\chi_\tau : \Gamma(E) \xrightarrow{\sim} C(G, E_0)^\tau$ given by
$\chi_\tau(s)(g) = g^{-1} \cdot s(g K) \in E_0$, with inverse
$\chi_\tau^{-1}(f)(g K) = [g, f(g)]$. -/
def chiTauEquiv (τ : Representation ℂ K E₀) :
    BundleSection G K E₀ τ ≃ TauEquivariantFun G K E₀ τ where
  toFun s :=
    ⟨fun g ↦ HomogeneousBundle.fiberAtOne τ (g⁻¹ • s (QuotientGroup.mk g)), fun g k ↦ by
      dsimp only
      have hcoset : (QuotientGroup.mk (g * (k : G)) : G ⧸ K) = QuotientGroup.mk g :=
        QuotientGroup.eq.mpr (by simp [mul_assoc])
      have hproj :
          HomogeneousBundle.proj (g⁻¹ • s (QuotientGroup.mk g)) = QuotientGroup.mk (1 : G) := by
        rw [HomogeneousBundle.proj_smul, BundleSection.proj_apply]
        exact QuotientGroup.eq.mpr (by simp)
      have hmk := HomogeneousBundle.mk_one_fiberAtOne τ hproj
      rw [hcoset, mul_inv_rev, mul_smul]
      conv_lhs => rw [← hmk]
      rw [HomogeneousBundle.smul_mk, mul_one]
      exact HomogeneousBundle.fiberAtOne_mk_coe τ k⁻¹ _⟩
  invFun f :=
    ⟨fun x ↦
      Quotient.liftOn' x (fun g ↦ HomogeneousBundle.mk τ g (f g)) (by
        intro g₁ g₂ h
        have hk_mem : g₁⁻¹ * g₂ ∈ K := QuotientGroup.leftRel_apply.mp h
        let k : K := ⟨g₁⁻¹ * g₂, hk_mem⟩
        have hg₂ : g₂ = g₁ * (k : G) := by simp [k]
        rw [hg₂, f.equivariant g₁ k, HomogeneousBundle.mk_mul_coe_inv]),
      fun x ↦ Quotient.inductionOn' x fun g ↦ HomogeneousBundle.proj_mk τ g (f g)⟩
  left_inv s := by
    ext x
    refine Quotient.inductionOn' x fun g ↦ ?_
    change HomogeneousBundle.mk τ g
        (HomogeneousBundle.fiberAtOne τ (g⁻¹ • s (QuotientGroup.mk g))) =
      s (QuotientGroup.mk g)
    have hproj :
        HomogeneousBundle.proj (g⁻¹ • s (QuotientGroup.mk g)) = QuotientGroup.mk (1 : G) := by
      rw [HomogeneousBundle.proj_smul, BundleSection.proj_apply]
      exact QuotientGroup.eq.mpr (by simp)
    calc
      HomogeneousBundle.mk τ g
          (HomogeneousBundle.fiberAtOne τ (g⁻¹ • s (QuotientGroup.mk g)))
        = g • HomogeneousBundle.mk τ 1
            (HomogeneousBundle.fiberAtOne τ (g⁻¹ • s (QuotientGroup.mk g))) := by simp
      _ = g • (g⁻¹ • s (QuotientGroup.mk g)) := by
          rw [HomogeneousBundle.mk_one_fiberAtOne τ hproj]
      _ = s (QuotientGroup.mk g) := smul_inv_smul g _
  right_inv f := by
    ext g
    change HomogeneousBundle.fiberAtOne τ (g⁻¹ • HomogeneousBundle.mk τ g (f g)) = f g
    simp

/-- Evaluation of $\chi_\tau(s)(g) = \mathrm{fiberAtOne}(g^{-1} \cdot s(g K))$
(equation (2.3), `main.tex:385`). -/
theorem chiTauEquiv_apply (τ : Representation ℂ K E₀)
    (s : BundleSection G K E₀ τ) (g : G) :
    chiTauEquiv τ s g = HomogeneousBundle.fiberAtOne τ (g⁻¹ • s (QuotientGroup.mk g)) := by
  rfl

/-- Inverse formula $\chi_\tau^{-1}(f)(g K) = [g, f(g)]$ (`main.tex:428-430`). -/
@[simp, grind =]
theorem chiTauEquiv_symm_apply_mk (τ : Representation ℂ K E₀)
    (f : TauEquivariantFun G K E₀ τ) (g : G) :
    (chiTauEquiv τ).symm f (QuotientGroup.mk g) = HomogeneousBundle.mk τ g (f g) := by
  rfl

/-- Reconstruction identity $[g, \chi_\tau(s)(g)] = s(g K)$ (`main.tex:385`). -/
@[simp, grind =]
theorem mk_chiTauEquiv_apply (τ : Representation ℂ K E₀)
    (s : BundleSection G K E₀ τ) (g : G) :
    HomogeneousBundle.mk τ g (chiTauEquiv τ s g) = s (QuotientGroup.mk g) := by
  have h := DFunLike.congr_fun ((chiTauEquiv τ).symm_apply_apply s) (QuotientGroup.mk g)
  rwa [chiTauEquiv_symm_apply_mk] at h

/-- $G$-equivariance of $\chi_\tau$: $\chi_\tau(h \cdot s) = h \cdot \chi_\tau(s)$
(`main.tex:385`). -/
@[simp, grind =]
theorem chiTauEquiv_smul (τ : Representation ℂ K E₀)
    (h : G) (s : BundleSection G K E₀ τ) :
    chiTauEquiv τ (h • s) = h • chiTauEquiv τ s := by
  ext g
  rw [TauEquivariantFun.smul_apply, chiTauEquiv_apply, chiTauEquiv_apply,
    BundleSection.smul_apply, mul_inv_rev, inv_inv, ← mul_smul]
  rfl

/-- $G$-equivariance of $\chi_\tau^{-1}$:
$\chi_\tau^{-1}(h \cdot f) = h \cdot \chi_\tau^{-1}(f)$. -/
@[simp, grind =]
theorem chiTauEquiv_symm_smul (τ : Representation ℂ K E₀)
    (h : G) (f : TauEquivariantFun G K E₀ τ) :
    (chiTauEquiv τ).symm (h • f) = h • (chiTauEquiv τ).symm f := by
  apply (chiTauEquiv τ).injective
  simp

/-- A section operator $\tilde{D} : \Gamma(E) \to \Gamma(F)$ is $G$-invariant (or homogeneous) if
$\tilde{D}(g \cdot s) = g \cdot (\tilde{D} s)$ for all $g \in G$ and $s \in \Gamma(E)$
(`main.tex:389-393`). -/
def IsGInvariantSectionOp {τ : Representation ℂ K E₀} {ω : Representation ℂ K F₀}
    (D_tilde : BundleSection G K E₀ τ → BundleSection G K F₀ ω) : Prop :=
  ∀ (g : G) (s : BundleSection G K E₀ τ), D_tilde (g • s) = g • D_tilde s

/-- Unfolding of `IsGInvariantSectionOp`. -/
@[simp, grind =]
theorem isGInvariantSectionOp_iff {τ : Representation ℂ K E₀} {ω : Representation ℂ K F₀}
    (D_tilde : BundleSection G K E₀ τ → BundleSection G K F₀ ω) :
    IsGInvariantSectionOp D_tilde ↔
      ∀ (g : G) (s : BundleSection G K E₀ τ), D_tilde (g • s) = g • D_tilde s :=
  Iff.rfl

/-- Operator $A = \chi_\omega \circ \tilde{A} \circ \chi_\tau^{-1} : C(G, E_0)^\tau \to
C(G, F_0)^\omega$ induced by a bundle operator $\tilde{A} : \Gamma(E) \to \Gamma(F)$
(equation (2.4), `main.tex:396`). -/
def inducedEquivariantOp (τ : Representation ℂ K E₀) (ω : Representation ℂ K F₀)
    (A_tilde : BundleSection G K E₀ τ → BundleSection G K F₀ ω) :
    TauEquivariantFun G K E₀ τ → TauEquivariantFun G K F₀ ω :=
  chiTauEquiv ω ∘ A_tilde ∘ (chiTauEquiv τ).symm

/-- Evaluation of `inducedEquivariantOp`. -/
@[simp, grind =]
theorem inducedEquivariantOp_apply (τ : Representation ℂ K E₀) (ω : Representation ℂ K F₀)
    (A_tilde : BundleSection G K E₀ τ → BundleSection G K F₀ ω)
    (f : TauEquivariantFun G K E₀ τ) :
    inducedEquivariantOp τ ω A_tilde f = chiTauEquiv ω (A_tilde ((chiTauEquiv τ).symm f)) := by
  rfl

/-- **Remark 2.2** (`main.tex:399-401`): $\tilde{A} : \Gamma(E) \to \Gamma(F)$ is $G$-invariant
if and only if the induced operator $A = \chi_\omega \circ \tilde{A} \circ \chi_\tau^{-1}$ commutes
with the left translation action of $G$. -/
theorem isGInvariantSectionOp_iff_commutes_leftTranslation
    (τ : Representation ℂ K E₀) (ω : Representation ℂ K F₀)
    (A_tilde : BundleSection G K E₀ τ → BundleSection G K F₀ ω) :
    IsGInvariantSectionOp A_tilde ↔
      ∀ (g : G) (f : TauEquivariantFun G K E₀ τ),
        inducedEquivariantOp τ ω A_tilde (g • f) = g • inducedEquivariantOp τ ω A_tilde f := by
  constructor
  · intro hA g f
    simp [inducedEquivariantOp, hA g ((chiTauEquiv τ).symm f)]
  · intro h g s
    apply (chiTauEquiv ω).injective
    have hs := h g (chiTauEquiv τ s)
    simpa [inducedEquivariantOp] using hs

end HomogeneousBundleTheory

section VectorAndBundleQuantisation

variable {G ι : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G}
variable {E₀ F₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
variable [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀]
variable {d_τ d_ω : ℕ}

/-- Vector-valued quantisation formula (equation (2.6),
`main.tex:424`, with target basis vectors $e_{r, F_0}$). -/
def vectorQuantisationTarget (models : ι → TauCeti.IrrepModel ℂ G) (S : Finset ι)
    (B_F : OrthonormalBasis (Fin d_ω) ℂ F₀)
    (σ_A : Fin d_τ → Fin d_ω → G → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) (x : G) : F₀ :=
  ∑ r : Fin d_ω, ∑ i : Fin d_τ,
    (∑ ξ ∈ S, ((models ξ).dim : ℂ) * (repMatrix (models ξ) x * σ_A i r x ξ * u i ξ).trace) •
      B_F r

/-- Definitional expansion of `vectorQuantisationTarget`. -/
theorem vectorQuantisationTarget_def (models : ι → TauCeti.IrrepModel ℂ G) (S : Finset ι)
    (B_F : OrthonormalBasis (Fin d_ω) ℂ F₀)
    (σ_A : Fin d_τ → Fin d_ω → G → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) (x : G) :
    vectorQuantisationTarget models S B_F σ_A u x =
      ∑ r : Fin d_ω, ∑ i : Fin d_τ,
        (∑ ξ ∈ S, ((models ξ).dim : ℂ) * (repMatrix (models ξ) x * σ_A i r x ξ * u i ξ).trace) •
          B_F r := by
  rfl

/-- Bundle quantisation formula at $g K \in M = G/K$ (equation (2.7),
`main.tex:428-430`). -/
def bundleQuantisation (ω : Representation ℂ K F₀)
    (models : ι → TauCeti.IrrepModel ℂ G) (S : Finset ι)
    (B_F : OrthonormalBasis (Fin d_ω) ℂ F₀)
    (σ_A : Fin d_τ → Fin d_ω → G → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (g : G) : HomogeneousBundle G K F₀ ω :=
  HomogeneousBundle.mk ω g (vectorQuantisationTarget models S B_F σ_A u g)

/-- Equivalence between the two lines of equation (2.7) (`\label{bundlequantisation}`,
`main.tex:428-430`). -/
theorem bundleQuantisation_eq_chiTauEquiv_symm (ω : Representation ℂ K F₀)
    (models : ι → TauCeti.IrrepModel ℂ G) (S : Finset ι)
    (B_F : OrthonormalBasis (Fin d_ω) ℂ F₀)
    (σ_A : Fin d_τ → Fin d_ω → G → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (u : Fin d_τ → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (f : TauEquivariantFun G K F₀ ω)
    (hf : ∀ g : G, f g = vectorQuantisationTarget models S B_F σ_A u g) (g : G) :
    (chiTauEquiv ω).symm f (QuotientGroup.mk g) =
      bundleQuantisation ω models S B_F σ_A u g := by
  rw [chiTauEquiv_symm_apply_mk, bundleQuantisation, hf g]

omit [Group G] [TopologicalSpace G] in
/-- **Remark 2.3** (`main.tex:432-440`): unitary change-of-basis invariance
$\sigma_A(i, r, x, \xi) = \sigma_{U_F A U_E^*}(i, r, x, \xi)$. -/
theorem changeOfBasis_symbol_eq
    (B_E : OrthonormalBasis (Fin d_τ) ℂ E₀) (B_F : OrthonormalBasis (Fin d_ω) ℂ F₀)
    (U_E : E₀ ≃ₗᵢ[ℂ] E₀) (U_F : F₀ ≃ₗᵢ[ℂ] F₀)
    (A : (G → E₀) → (G → F₀)) (φ : G → ℂ) (i : Fin d_τ) (r : Fin d_ω) (x : G) :
    ⟪(B_F.map U_F) r,
      (fun f y ↦ U_F (A (fun z ↦ U_E.symm (f z)) y))
        (fun z ↦ φ z • (B_E.map U_E) i) x⟫_ℂ =
      ⟪B_F r, A (fun z ↦ φ z • B_E i) x⟫_ℂ := by
  dsimp only
  have hinput :
      (fun z ↦ U_E.symm (φ z • (B_E.map U_E) i)) = (fun z ↦ φ z • B_E i) := by
    ext z; simp
  rw [OrthonormalBasis.map_apply, hinput, LinearIsometryEquiv.inner_map_map]

end VectorAndBundleQuantisation

/-! ### 2. Vector-Valued Fourier Coefficients and $K$-Equivariant Active Subspace -/

section EquivariantFourierSubspace

variable {G : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G}
variable {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] {d_τ : ℕ}

/-- Vector-valued $B_{E_0}$-Fourier transform $\widehat{f}(i, \xi) = \int_G e_{i, E_0}^*(f(x))
\xi(x)^* \, dx$ (`main.tex:404-407`). -/
def vectorFourierCoeff [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (B_E : OrthonormalBasis (Fin d_τ) ℂ E₀) (m : TauCeti.IrrepModel ℂ G)
    (f : G → E₀) (i : Fin d_τ) : Matrix (Fin m.dim) (Fin m.dim) ℂ :=
  groupFourierMatrix m (fun x ↦ ⟪B_E i, f x⟫_ℂ)

/-- Definitional expansion of `vectorFourierCoeff`. -/
theorem vectorFourierCoeff_def [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (B_E : OrthonormalBasis (Fin d_τ) ℂ E₀) (m : TauCeti.IrrepModel ℂ G)
    (f : G → E₀) (i : Fin d_τ) :
    vectorFourierCoeff B_E m f i = groupFourierMatrix m (fun x ↦ ⟪B_E i, f x⟫_ℂ) := by
  rfl

/-- Matrix of $\tau(k)$ in the orthonormal basis `B_E` of `E₀`. -/
def repBasisMatrix (B_E : OrthonormalBasis (Fin d_τ) ℂ E₀) (τ : Representation ℂ K E₀) (k : K) :
    Matrix (Fin d_τ) (Fin d_τ) ℂ :=
  LinearMap.toMatrix B_E.toBasis B_E.toBasis (τ k)

/-- The $K$-equivariant active column subspace $V_\xi(\tau) \subseteq
\mathbb{C}^{d_\tau \times d_\xi}$ cut out by the Fourier transform of the equivariance condition
$f(g k) = \tau(k)^{-1} f(g)$:
$$w(i, a) = \sum_{j=1}^{d_\tau} \sum_{b=1}^{d_\xi}
  (\tau(k))_{i, j}\, \xi(k)_{a, b}\, w(j, b) \qquad (\forall k \in K).$$
-/
def tauEquivariantSubspace (B_E : OrthonormalBasis (Fin d_τ) ℂ E₀) (τ : Representation ℂ K E₀)
    (m : TauCeti.IrrepModel ℂ G) :
    Submodule ℂ (EuclideanSpace ℂ (Fin d_τ × Fin m.dim)) where
  carrier :=
    {w | ∀ (k : K) (i : Fin d_τ) (a : Fin m.dim),
      w (i, a) =
        ∑ j : Fin d_τ, ∑ b : Fin m.dim,
          repBasisMatrix B_E τ k i j * repMatrix m (k : G) a b * w (j, b)}
  zero_mem' := by intro k i a; simp
  add_mem' := by
    intro w₁ w₂ hw₁ hw₂ k i a
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (hw₁ k i a) (hw₂ k i a)
  smul_mem' := by
    intro c w hw k i a
    simp only [PiLp.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum]
    exact congrArg (c * ·) (hw k i a)

/-- Membership characterization of `tauEquivariantSubspace`. -/
@[simp, grind =]
theorem mem_tauEquivariantSubspace_iff (B_E : OrthonormalBasis (Fin d_τ) ℂ E₀)
    (τ : Representation ℂ K E₀) (m : TauCeti.IrrepModel ℂ G)
    (w : EuclideanSpace ℂ (Fin d_τ × Fin m.dim)) :
    w ∈ tauEquivariantSubspace B_E τ m ↔
      ∀ (k : K) (i : Fin d_τ) (a : Fin m.dim),
        w (i, a) =
          ∑ j : Fin d_τ, ∑ b : Fin m.dim,
            repBasisMatrix B_E τ k i j * repMatrix m (k : G) a b * w (j, b) :=
  Iff.rfl

private lemma inner_repMatrix_eq (m : TauCeti.IrrepModel ℂ G) (x : G) (a b : Fin m.dim) :
    repMatrix m x a b = ⟪m.basis a, m.rep x (m.basis b)⟫_ℂ := by
  rw [repMatrix_def, LinearMap.toMatrix_apply]
  simp [OrthonormalBasis.repr_apply_apply]

omit [TopologicalSpace G] in
private lemma inner_repBasisMatrix_eq (B_E : OrthonormalBasis (Fin d_τ) ℂ E₀)
    (τ : Representation ℂ K E₀) (k : K) (i j : Fin d_τ) :
    repBasisMatrix B_E τ k i j = ⟪B_E i, τ k (B_E j)⟫_ℂ := by
  rw [repBasisMatrix, LinearMap.toMatrix_apply]
  simp [OrthonormalBasis.repr_apply_apply]

private lemma groupFourierMatrix_apply_eq_integral [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (m : TauCeti.IrrepModel ℂ G) {φ : G → ℂ}
    (hφ : MeasureTheory.Integrable φ (TauCeti.haarProb G)) (a c : Fin m.dim) :
    groupFourierMatrix m φ a c =
      ∫ x : G, φ x * ⟪m.rep x (m.basis a), m.basis c⟫_ℂ ∂TauCeti.haarProb G := by
  rw [groupFourierMatrix_def, LinearMap.toMatrix_apply]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    ContinuousLinearMap.coe_coe]
  exact m.inner_fourierOp_right hφ (m.basis a) (m.basis c)

omit [TopologicalSpace G] in
private lemma coord_tauEquivariant_mul_right_inv (B_E : OrthonormalBasis (Fin d_τ) ℂ E₀)
    (τ : Representation ℂ K E₀) (f : TauEquivariantFun G K E₀ τ) (i : Fin d_τ) (x : G) (k : K) :
    ⟪B_E i, f (x * (k : G)⁻¹)⟫_ℂ =
      ∑ j : Fin d_τ, repBasisMatrix B_E τ k i j * ⟪B_E j, f x⟫_ℂ := by
  have heq : f (x * (k⁻¹ : K)) = τ k (f x) := by
    simpa [inv_inv] using f.equivariant x k⁻¹
  change ⟪B_E i, f (x * (k⁻¹ : K))⟫_ℂ = _
  rw [heq]
  conv_lhs => rw [← B_E.sum_repr (f x)]
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, inner_smul_right, B_E.repr_apply_apply, inner_repBasisMatrix_eq, mul_comm]

private lemma inner_rep_mul_right_inv (m : TauCeti.IrrepModel ℂ G) (x : G) (k : K)
    (a c : Fin m.dim) :
    ⟪m.rep (x * (k : G)⁻¹) (m.basis a), m.basis c⟫_ℂ =
      ∑ b : Fin m.dim,
        repMatrix m (k : G) a b * ⟪m.rep x (m.basis b), m.basis c⟫_ℂ := by
  have h1 : m.rep (x * (k : G)⁻¹) (m.basis a) = m.rep x (m.rep (k : G)⁻¹ (m.basis a)) := by
    rw [map_mul]; rfl
  rw [h1, ← m.basis.sum_repr (m.rep (k : G)⁻¹ (m.basis a)), map_sum, sum_inner]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, inner_smul_left, m.basis.repr_apply_apply]
  congr 1
  have hstar :
      starRingEnd ℂ ⟪m.basis b, m.rep (k : G)⁻¹ (m.basis a)⟫_ℂ =
        ⟪m.rep (k : G)⁻¹ (m.basis a), m.basis b⟫_ℂ := inner_conj_symm _ _
  rw [hstar, inner_repMatrix_eq]
  have hu : ⟪m.rep (k : G) (m.rep (k : G)⁻¹ (m.basis a)), m.rep (k : G) (m.basis b)⟫_ℂ =
      ⟪m.rep (k : G)⁻¹ (m.basis a), m.basis b⟫_ℂ :=
    m.isUnitary.inner_map_map (k : G) (m.rep (k : G)⁻¹ (m.basis a)) (m.basis b)
  have hmul : m.rep (k : G) (m.rep (k : G)⁻¹ (m.basis a)) = m.basis a := by
    have hm : (m.rep (k : G)) (m.rep (k : G)⁻¹ (m.basis a)) =
        m.rep ((k : G) * (k : G)⁻¹) (m.basis a) := by rw [map_mul]; rfl
    rw [hm, mul_inv_cancel, map_one]; rfl
  rw [hmul] at hu
  exact hu.symm

private lemma integrable_mul_inner_rep [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (m : TauCeti.IrrepModel ℂ G) {φ : G → ℂ}
    (hφ : MeasureTheory.Integrable φ (TauCeti.haarProb G)) (b c : Fin m.dim) :
    MeasureTheory.Integrable (fun x : G ↦ φ x * ⟪m.rep x (m.basis b), m.basis c⟫_ℂ)
      (TauCeti.haarProb G) := by
  have hcont : Continuous fun x : G ↦ ⟪m.rep x (m.basis b), m.basis c⟫_ℂ :=
    ((m.continuous_rep.clm_apply continuous_const).inner continuous_const)
  have hbd : ∀ x : G, ‖⟪m.rep x (m.basis b), m.basis c⟫_ℂ‖ ≤ 1 := fun x ↦ by
    have hnorm : ‖m.rep x (m.basis b)‖ = 1 := by
      have h1 : ‖m.rep x (m.basis b)‖ = ‖m.basis b‖ := m.isUnitary.norm_map x (m.basis b)
      rw [h1, m.basis.orthonormal.1 b]
    calc ‖⟪m.rep x (m.basis b), m.basis c⟫_ℂ‖
        ≤ ‖m.rep x (m.basis b)‖ * ‖m.basis c‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hnorm, m.basis.orthonormal.1 c, mul_one]
  have hmul := hφ.bdd_mul hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbd)
  simpa only [mul_comm] using hmul

/-- **Fourier-side $K$-equivariance of `TauEquivariantFun`** (`main.tex:379, 406, 517-534`):
for any integrable $\tau$-equivariant function `f : TauEquivariantFun G K E₀ τ`, every column `c`
of the matrix-valued Fourier transform `vectorFourierCoeff B_E m f` belongs to the $K$-equivariant
subspace `tauEquivariantSubspace B_E τ m`. -/
theorem colVec_vectorFourierCoeff_mem_tauEquivariantSubspace
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (B_E : OrthonormalBasis (Fin d_τ) ℂ E₀) (τ : Representation ℂ K E₀)
    (m : TauCeti.IrrepModel ℂ G) (f : TauEquivariantFun G K E₀ τ)
    (hf : ∀ i : Fin d_τ, MeasureTheory.Integrable (fun x ↦ ⟪B_E i, f x⟫_ℂ) (TauCeti.haarProb G))
    (c : Fin m.dim) :
    WithLp.toLp 2 (fun p : Fin d_τ × Fin m.dim ↦ vectorFourierCoeff B_E m f p.1 p.2 c) ∈
      tauEquivariantSubspace B_E τ m := by
  rw [mem_tauEquivariantSubspace_iff]
  intro k i a
  have : (TauCeti.haarProb G).IsMulRightInvariant :=
    MeasureTheory.Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure _
  change vectorFourierCoeff B_E m f i a c =
    ∑ j : Fin d_τ, ∑ b : Fin m.dim,
      repBasisMatrix B_E τ k i j * repMatrix m (k : G) a b *
        vectorFourierCoeff B_E m f j b c
  rw [vectorFourierCoeff_def, groupFourierMatrix_apply_eq_integral m (hf i) a c]
  rw [← MeasureTheory.integral_mul_right_eq_self
    (fun x ↦ ⟪B_E i, f x⟫_ℂ * ⟪m.rep x (m.basis a), m.basis c⟫_ℂ) (k : G)⁻¹]
  have hpt : ∀ x : G,
      ⟪B_E i, f (x * (k : G)⁻¹)⟫_ℂ * ⟪m.rep (x * (k : G)⁻¹) (m.basis a), m.basis c⟫_ℂ =
        ∑ j : Fin d_τ, ∑ b : Fin m.dim,
          (repBasisMatrix B_E τ k i j * repMatrix m (k : G) a b) *
            (⟪B_E j, f x⟫_ℂ * ⟪m.rep x (m.basis b), m.basis c⟫_ℂ) := fun x ↦ by
    rw [coord_tauEquivariant_mul_right_inv B_E τ f i x k,
      inner_rep_mul_right_inv m x k a c, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun b _ ↦
      (integrable_mul_inner_rep m (hf j) b c).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum Finset.univ fun b _ ↦
    (integrable_mul_inner_rep m (hf j) b c).const_mul _]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, vectorFourierCoeff_def,
    groupFourierMatrix_apply_eq_integral m (hf j) b c]

end EquivariantFourierSubspace

end Papers.arxiv_2310_17288

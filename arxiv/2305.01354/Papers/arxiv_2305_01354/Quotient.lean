module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matti Richter, "Positive Harmonic Functions
   on Graphs with Nilpotent Group Actions", arXiv:2305.01354, https://arxiv.org/abs/2305.01354.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Homeomorph.Defs
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import «Papers».arxiv_2305_01354.Harnack

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Factoring Graphs and Schrödinger Operators by a Normal Subgroup

This module formalizes Section 2.2 (and the induced quotient identifications used in Section 3.2)
of Matti Richter, *Positive Harmonic Functions on Graphs with Nilpotent Group Actions*,
`arXiv:2305.01354v1`, under standard Lean axioms.

## Main declarations

* `FactoredSpace`, `factoredSpace_mk_smul_mk`: canonical factored space `X_R` realized as
  `MulAction.orbitRel.Quotient R X` with its `(G ⧸ R)`-action for normal `R ≤ G`.
* `WeightedDigraph.factoredDigraph`, `WeightedDigraph.factoredDigraph_deg_mk`,
  `WeightedDigraph.factoredDigraph_b_mk_eq_tsum_subgroup_of_free`: factored weighted digraph
  `(b_R, c_R)` on `X_R`, preservation of vertex degrees, and equivalence with the `R`-indexed sum
  under free `R`-actions.
* `WeightedDigraph.isGraphInvariant_factoredDigraph`,
  `WeightedDigraph.isOpInvariant_factoredDigraph`, `isCocompactAction_factoredSpace`,
  `WeightedDigraph.isConnected_factoredDigraph`,
  `WeightedDigraph.isLocallyFinite_factoredDigraph`, `smul_eq_self_imp_eq_one_factoredSpace`,
  `WeightedDigraph.factoredDigraph_subPotential`: parts (a)–(f) of `Lemma factorsLem`.
* `factoredFunHomeomorph`, `WeightedDigraph.factoredDomHomeomorph`,
  `WeightedDigraph.isSubgroupInvariant_schrodingerOp`,
  `WeightedDigraph.schrodingerOp_factoredFunHomeomorph`,
  `WeightedDigraph.factoredPosHarmonicHomeomorph`: parts (g)–(h) of `Lemma factorsLem`.
* `WeightedDigraph.factoredNormPosHarmonicClosureHomeomorph`, `shiftOp_factoredFunHomeomorph`,
  `exists_isMultiplicative_factoredFunHomeomorph_iff`,
  `WeightedDigraph.factoredMultNormPosHarmonicClosureHomeomorph`: induced quotient homeomorphisms
  on `𝒦` and `ℳ` and `(G ⧸ R)`-equivariance.

## Source correspondence

* `\label{factorsDef}` and Lemma 2.8 (`main.tex` lines 407–436): `FactoredSpace`,
  `factoredSpace_mk_smul_mk`, `WeightedDigraph.factoredDigraph`,
  `WeightedDigraph.factoredDigraph_deg_mk`,
  `WeightedDigraph.factoredDigraph_b_mk_eq_tsum_subgroup_of_free`.
* `\label{factorsLem}` (a)–(h) (`main.tex` lines 438–521): invariance, cocompactness,
  connectedness, local finiteness, freeness, potential shifts, and the homeomorphism `Φ` on
  `C(X)^R`, `Dom(H)`, and `ℋ⁺`.
* Proof of `\label{thm3}` (`main.tex` lines 913–916): induced homeomorphisms on `𝒦` and `ℳ`.
-/

public section

namespace Papers.arxiv_2305_01354

open Function Set
open scoped Topology

private theorem hasSum_fiberwise {X Y : Type*} (q : X → Y) {f : X → ℝ} (hf : Summable f) :
    HasSum (fun ω : Y ↦ ∑' y' : {y : X // q y = ω}, f y'.1) (∑' y : X, f y) := by
  let e : (Σ ω : Y, {y : X // q y = ω}) ≃ X := Equiv.sigmaFiberEquiv q
  have hf_sigma : HasSum (f ∘ e) (∑' y : X, f y) := e.hasSum_iff.mpr hf.hasSum
  refine hf_sigma.sigma fun ω ↦ ?_
  have h_inner : Summable (fun y' : {y : X // q y = ω} ↦ f y'.1) :=
    hf.comp_injective Subtype.val_injective
  exact h_inner.hasSum

/-- The factored vertex space `X_R = {R x | x ∈ X}`, realized canonically as the orbit quotient
`MulAction.orbitRel.Quotient R X`. When `[R.Normal]`, it carries the canonical `(G ⧸ R)`-action
`MulAction.orbitRel.Quotient.instMulActionQuotientGroup`. -/
abbrev FactoredSpace {G : Type*} [Group G] (R : Subgroup G) (X : Type*) [MulAction G X] : Type _ :=
  MulAction.orbitRel.Quotient R X

section FactoredSpaceAPI

variable {G X : Type*} [Group G] [MulAction G X]

/-- Group-action compatibility for `(G ⧸ R)` acting on `X_R` (`Lemma 2.8`, `main.tex` lines
418–436): `(R g) • (R x) = R (g • x)`. -/
theorem factoredSpace_mk_smul_mk (R : Subgroup G) [R.Normal] (g : G) (x : X) :
    (g : G ⧸ R) • (Quotient.mk (MulAction.orbitRel R X) x) =
      Quotient.mk (MulAction.orbitRel R X) (g • x) :=
  MulAction.orbitRel.Quotient.mk_smul_mk R g x

/-- Explicit cocompactness cover transfer (`Lemma factorsLem` (b), `main.tex` line 442): if
`V ⊆ X` is finite and `G · V = X`, then `V_R = q_R '' V` is finite and `(G ⧸ R) · V_R = X_R`. -/
theorem cocompact_cover_factoredSpace (R : Subgroup G) [R.Normal] {V : Set X}
    (hV_fin : V.Finite) (hV_cov : ∀ x : X, ∃ g : G, ∃ v ∈ V, g • v = x) :
    (Quotient.mk (MulAction.orbitRel R X) '' V).Finite ∧
      ∀ ω : MulAction.orbitRel.Quotient R X,
        ∃ q : G ⧸ R, ∃ u ∈ Quotient.mk (MulAction.orbitRel R X) '' V, q • u = ω := by
  refine ⟨hV_fin.image _, fun ω ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep ω
  rcases hV_cov x with ⟨g, v, hv, rfl⟩
  exact ⟨(g : G ⧸ R), Quotient.mk (MulAction.orbitRel R X) v, Set.mem_image_of_mem _ hv,
    MulAction.orbitRel.Quotient.mk_smul_mk R g v⟩

/-- `Lemma factorsLem` (b): cocompactness of `G` on `X` descends to cocompactness of `G ⧸ R` on
`X_R`. -/
theorem isCocompactAction_factoredSpace (R : Subgroup G) [R.Normal]
    (h : IsCocompactAction G X) :
    IsCocompactAction (G ⧸ R) (MulAction.orbitRel.Quotient R X) := by
  rw [isCocompactAction_def] at h ⊢
  rcases h with ⟨V, hV_fin, hV_cov⟩
  exact ⟨Quotient.mk (MulAction.orbitRel R X) '' V,
    cocompact_cover_factoredSpace R hV_fin hV_cov⟩

/-- `Lemma factorsLem` (e): if `R` contains the `G`-stabilizer of every vertex `x ∈ X`, then the
induced `(G ⧸ R)`-action on `X_R` is free. -/
theorem smul_eq_self_imp_eq_one_factoredSpace (R : Subgroup G) [R.Normal]
    (hstab : ∀ x : X, MulAction.stabilizer G x ≤ R)
    (q : G ⧸ R) (ω : MulAction.orbitRel.Quotient R X) (hq : q • ω = ω) :
    q = 1 := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨x, rfl⟩ := Quotient.exists_rep ω
    rw [factoredSpace_mk_smul_mk] at hq
    obtain ⟨r, hr⟩ : MulAction.orbitRel R X (g • x) x := Quotient.exact hq
    have hfix : ((r : G)⁻¹ * g) • x = x := by
      have hr' : (r : G) • x = g • x := hr
      rw [mul_smul, ← hr', inv_smul_smul]
    have hmem : (r : G)⁻¹ * g ∈ R := hstab x (MulAction.mem_stabilizer_iff.mpr hfix)
    have hg : g ∈ R := by
      have hmul := R.mul_mem r.2 hmem
      simpa using hmul
    exact (QuotientGroup.eq_one_iff g).mpr hg

/-- Homeomorphism `Φ : C(X)^R ≃ₜ C(X_R)` (`Lemma factorsLem` (g), `main.tex` lines 447–449)
equipped with the topology of pointwise convergence, satisfying `Φ(f)(R x) = f(x)`. -/
def factoredFunHomeomorph (R : Subgroup G) :
    {f : X → ℝ // IsSubgroupInvariant R f} ≃ₜ (MulAction.orbitRel.Quotient R X → ℝ) where
  toFun f ω :=
    Quotient.liftOn' ω f.1 fun x₁ x₂ hrel ↦ by
      obtain ⟨r, rfl⟩ := hrel
      exact (isSubgroupInvariant_iff_forall_eval R f.1).mp f.2 r r.2 x₂
  invFun f' :=
    ⟨fun x ↦ f' (Quotient.mk (MulAction.orbitRel R X) x), by
      rw [isSubgroupInvariant_iff_forall_eval]
      intro g hg x
      congr 1
      exact Quotient.sound ⟨⟨g, hg⟩, rfl⟩⟩
  left_inv f := Subtype.ext <| funext fun _ ↦ rfl
  right_inv f' := funext fun ω ↦ Quotient.inductionOn' ω fun _ ↦ rfl
  continuous_toFun :=
    continuous_pi fun ω ↦
      Quotient.inductionOn' ω fun x ↦ (continuous_apply x).comp continuous_subtype_val
  continuous_invFun :=
    continuous_induced_rng.mpr
      (continuous_pi fun x ↦ continuous_apply (Quotient.mk (MulAction.orbitRel R X) x))

@[simp]
theorem factoredFunHomeomorph_apply_mk (R : Subgroup G)
    (f : {f : X → ℝ // IsSubgroupInvariant R f}) (x : X) :
    factoredFunHomeomorph R f (Quotient.mk (MulAction.orbitRel R X) x) = f.1 x := by
  rfl

@[simp]
theorem factoredFunHomeomorph_symm_apply_coe (R : Subgroup G)
    (f' : MulAction.orbitRel.Quotient R X → ℝ) (x : X) :
    ((factoredFunHomeomorph R).symm f').1 x =
      f' (Quotient.mk (MulAction.orbitRel R X) x) := by
  rfl

/-- Normality of `R` implies that `C(X)^R` is preserved by all `G`-shifts `T_g`. -/
theorem isSubgroupInvariant_shiftOp (R : Subgroup G) [hN : R.Normal] (g : G) {f : X → ℝ}
    (hf : IsSubgroupInvariant R f) :
    IsSubgroupInvariant R (shiftOp (G := G) g f) := by
  rw [isSubgroupInvariant_iff_forall_eval] at hf ⊢
  intro r hr x
  rw [shiftOp_apply, shiftOp_apply]
  have hconj : g⁻¹ * r * g ∈ R := by simpa using hN.conj_mem r hr g⁻¹
  have hsmul : g⁻¹ • (r • x) = (g⁻¹ * r * g) • (g⁻¹ • x) := by simp [mul_smul]
  rw [hsmul]
  exact hf (g⁻¹ * r * g) hconj (g⁻¹ • x)

/-- Equivariance of `Φ : C(X)^R ≃ₜ C(X_R)` under `(G ⧸ R)`-shifts. -/
theorem shiftOp_factoredFunHomeomorph (R : Subgroup G) [R.Normal] (g : G)
    (f : {f : X → ℝ // IsSubgroupInvariant R f}) :
    shiftOp (G := G ⧸ R) (g : G ⧸ R) (factoredFunHomeomorph R f) =
      factoredFunHomeomorph R ⟨shiftOp (G := G) g f.1, isSubgroupInvariant_shiftOp R g f.2⟩ := by
  ext ω
  obtain ⟨x, rfl⟩ := Quotient.exists_rep ω
  rw [shiftOp_apply, ← QuotientGroup.mk_inv, factoredSpace_mk_smul_mk,
    factoredFunHomeomorph_apply_mk, factoredFunHomeomorph_apply_mk]
  exact (shiftOp_apply g f.1 x).symm

/-- Correspondence between `(G ⧸ R)`-multiplicativity of `Φ(f)` and `G`-multiplicativity of `f`
for nonzero `R`-invariant functions `f`. -/
theorem exists_isMultiplicative_factoredFunHomeomorph_iff (R : Subgroup G) [R.Normal]
    (f : {f : X → ℝ // IsSubgroupInvariant R f}) (hne : ∃ x : X, f.1 x ≠ 0) :
    (∃ γ' : (G ⧸ R) →* ℝ, IsMultiplicative (G := G ⧸ R) (factoredFunHomeomorph R f) γ') ↔
      ∃ γ : G →* ℝ, IsMultiplicative (G := G) f.1 γ := by
  constructor
  · rintro ⟨γ', hγ'⟩
    have hev' := (isMultiplicative_iff_eval (factoredFunHomeomorph R f) γ').mp hγ'
    refine ⟨γ'.comp (QuotientGroup.mk' R), ?_⟩
    rw [isMultiplicative_iff_eval]
    refine ⟨fun g ↦ hev'.1 (g : G ⧸ R), fun g x ↦ ?_⟩
    have hact := hev'.2 (g : G ⧸ R) (Quotient.mk (MulAction.orbitRel R X) x)
    rwa [factoredSpace_mk_smul_mk, factoredFunHomeomorph_apply_mk,
      factoredFunHomeomorph_apply_mk] at hact
  · rintro ⟨γ, hγ⟩
    have hev := (isMultiplicative_iff_eval f.1 γ).mp hγ
    have hinv := (isSubgroupInvariant_iff_forall_eval R f.1).mp f.2
    rcases hne with ⟨x₀, hx₀⟩
    have hker : R ≤ γ.ker := by
      intro r hr
      rw [MonoidHom.mem_ker]
      have h1 : f.1 (r • x₀) = f.1 x₀ := hinv r hr x₀
      have h2 : f.1 (r • x₀) = γ r * f.1 x₀ := hev.2 r x₀
      exact mul_right_cancel₀ hx₀ (h2.symm.trans h1 |>.trans (one_mul (f.1 x₀)).symm)
    refine ⟨QuotientGroup.lift R γ hker, ?_⟩
    rw [isMultiplicative_iff_eval]
    refine ⟨fun q ↦ ?_, fun q ω ↦ ?_⟩
    · induction q using QuotientGroup.induction_on with
      | H g => exact hev.1 g
    · induction q using QuotientGroup.induction_on with
      | H g =>
        obtain ⟨x, rfl⟩ := Quotient.exists_rep ω
        rw [factoredSpace_mk_smul_mk, factoredFunHomeomorph_apply_mk,
          factoredFunHomeomorph_apply_mk, QuotientGroup.lift_mk]
        exact hev.2 g x

end FactoredSpaceAPI

namespace WeightedDigraph

section FactoredDigraph

variable {G X : Type*} [Group G] [MulAction G X]

theorem IsGraphInvariant.mono {W : WeightedDigraph X} {R₁ R₂ : Subgroup G}
    (h : R₁ ≤ R₂) (hW : W.IsGraphInvariant R₂) :
    W.IsGraphInvariant R₁ := by
  rw [W.isGraphInvariant_def] at hW ⊢
  exact fun g hg ↦ hW g (h hg)

theorem IsGraphInvariant.of_top {W : WeightedDigraph X} (R : Subgroup G)
    (hG : W.IsGraphInvariant (⊤ : Subgroup G)) :
    W.IsGraphInvariant R :=
  hG.mono le_top

theorem IsGraphInvariant.subPotential {W : WeightedDigraph X} {R : Subgroup G}
    (hW : W.IsGraphInvariant R) (l : ℝ) :
    (W.subPotential l).IsGraphInvariant R := by
  rw [W.isGraphInvariant_def] at hW
  rw [(W.subPotential l).isGraphInvariant_def]
  intro g hg x y
  exact ⟨by simpa using (hW g hg x y).1, by simp [(hW g hg x y).2]⟩

private def orbitFiberMulEquiv (R : Subgroup G) (r : R)
    (Ry : MulAction.orbitRel.Quotient R X) :
    {y : X // Quotient.mk (MulAction.orbitRel R X) y = Ry} ≃
      {y : X // Quotient.mk (MulAction.orbitRel R X) y = Ry} where
  toFun y' := ⟨(r⁻¹ : G) • y'.1,
    (Quotient.sound ⟨r⁻¹, rfl⟩ :
      Quotient.mk (MulAction.orbitRel R X) ((r⁻¹ : G) • y'.1) =
        Quotient.mk (MulAction.orbitRel R X) y'.1).trans y'.2⟩
  invFun y' := ⟨(r : G) • y'.1,
    (Quotient.sound ⟨r, rfl⟩ :
      Quotient.mk (MulAction.orbitRel R X) ((r : G) • y'.1) =
        Quotient.mk (MulAction.orbitRel R X) y'.1).trans y'.2⟩
  left_inv y' := Subtype.ext (smul_inv_smul (r : G) y'.1)
  right_inv y' := Subtype.ext (inv_smul_smul (r : G) y'.1)

/-- The factored weighted digraph `(b_R, c_R)` on `X_R = MulAction.orbitRel.Quotient R X`
(`Definition factorsDef` and `Lemma 2.8`, `main.tex` lines 407–436), with edge weights defined by
the canonical orbit-fiber sum `b_R(R x, R y) = ∑'_{y' : q_R ⁻¹' {R y}} b(x, y')` and potential
`c_R(R x) = c(x)`. -/
noncomputable def factoredDigraph (W : WeightedDigraph X) (R : Subgroup G)
    (hW : W.IsGraphInvariant R) :
    WeightedDigraph (MulAction.orbitRel.Quotient R X) where
  b Rx Ry :=
    Quotient.liftOn' Rx
      (fun x ↦ ∑' y' : {y : X // Quotient.mk (MulAction.orbitRel R X) y = Ry}, W.b x y'.1)
      fun x₁ x₂ hrel ↦ by
        obtain ⟨r, rfl⟩ := hrel
        have hW' := (W.isGraphInvariant_def R).mp hW
        refine (tsum_congr fun y' ↦ ?_).trans
          ((orbitFiberMulEquiv R r Ry).tsum_eq
            (fun z : {y : X // Quotient.mk (MulAction.orbitRel R X) y = Ry} ↦ W.b x₂ z.1))
        change W.b ((r : G) • x₂) y'.1 = W.b x₂ (orbitFiberMulEquiv R r Ry y').1
        have hy : y'.1 = (r : G) • (orbitFiberMulEquiv R r Ry y').1 :=
          (smul_inv_smul (r : G) y'.1).symm
        conv_lhs => rw [hy]
        exact (hW' r r.2 x₂ _).1
  c Rx :=
    Quotient.liftOn' Rx W.c fun x₁ x₂ hrel ↦ by
      obtain ⟨r, rfl⟩ := hrel
      exact ((W.isGraphInvariant_def R).mp hW r r.2 x₂ x₂).2
  b_nonneg Rx Ry := by
    induction Rx using Quotient.inductionOn' with
    | h x => exact tsum_nonneg fun y' ↦ W.b_nonneg x y'.1
  b_summable Rx := by
    induction Rx using Quotient.inductionOn' with
    | h x =>
      exact (hasSum_fiberwise (Quotient.mk (MulAction.orbitRel R X)) (W.b_summable x)).summable

@[simp]
theorem factoredDigraph_b_mk (W : WeightedDigraph X) (R : Subgroup G)
    (hW : W.IsGraphInvariant R) (x : X) (Ry : MulAction.orbitRel.Quotient R X) :
    (W.factoredDigraph R hW).b (Quotient.mk (MulAction.orbitRel R X) x) Ry =
      ∑' y' : {y : X // Quotient.mk (MulAction.orbitRel R X) y = Ry}, W.b x y'.1 := by
  rfl

@[simp]
theorem factoredDigraph_c_mk (W : WeightedDigraph X) (R : Subgroup G)
    (hW : W.IsGraphInvariant R) (x : X) :
    (W.factoredDigraph R hW).c (Quotient.mk (MulAction.orbitRel R X) x) = W.c x := by
  rfl

/-- Preservation of vertex degrees under factoring (`Lemma 2.8`, `main.tex` line 427):
`deg_{b_R}(R x) = deg_b(x)`. -/
@[simp]
theorem factoredDigraph_deg_mk (W : WeightedDigraph X) (R : Subgroup G)
    (hW : W.IsGraphInvariant R) (x : X) :
    (W.factoredDigraph R hW).deg (Quotient.mk (MulAction.orbitRel R X) x) = W.deg x := by
  rw [(W.factoredDigraph R hW).deg_def, W.deg_def, factoredDigraph_c_mk]
  congr 1
  exact (hasSum_fiberwise (Quotient.mk (MulAction.orbitRel R X)) (W.b_summable x)).tsum_eq

/-- Each single edge weight `b(x, y)` bounds the factored edge weight `b_R(R x, R y)` from below. -/
theorem b_le_factoredDigraph_b_mk (W : WeightedDigraph X) (R : Subgroup G)
    (hW : W.IsGraphInvariant R) (x y : X) :
    W.b x y ≤ (W.factoredDigraph R hW).b
      (Quotient.mk (MulAction.orbitRel R X) x) (Quotient.mk (MulAction.orbitRel R X) y) := by
  rw [factoredDigraph_b_mk]
  have hsum : Summable
      (fun z : {z : X // Quotient.mk (MulAction.orbitRel R X) z =
        Quotient.mk (MulAction.orbitRel R X) y} ↦ W.b x z.1) :=
    (W.b_summable x).comp_injective Subtype.val_injective
  exact hsum.le_tsum ⟨y, rfl⟩ fun z _ ↦ W.b_nonneg x z.1

/-- When `R` acts freely on `X`, the factored edge weight `b_R(R x, R y)` agrees with the
`R`-indexed sum `∑'_{r : R} b(x, r • y)` (`main.tex` line 411). -/
theorem factoredDigraph_b_mk_eq_tsum_subgroup_of_free (W : WeightedDigraph X) (R : Subgroup G)
    (hW : W.IsGraphInvariant R) (hfree : ∀ r ∈ R, ∀ z : X, r • z = z → r = 1) (x y : X) :
    (W.factoredDigraph R hW).b
        (Quotient.mk (MulAction.orbitRel R X) x) (Quotient.mk (MulAction.orbitRel R X) y) =
      ∑' r : R, W.b x ((r : G) • y) := by
  rw [factoredDigraph_b_mk]
  let φ : R → {z : X // Quotient.mk (MulAction.orbitRel R X) z =
      Quotient.mk (MulAction.orbitRel R X) y} :=
    fun r ↦ ⟨(r : G) • y, Quotient.sound ⟨r, rfl⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun r₁ r₂ heq ↦ ?_, fun z ↦ ?_⟩
    · have hsmul : (r₁ : G) • y = (r₂ : G) • y := congrArg Subtype.val heq
      have hfix : ((r₂ : G)⁻¹ * r₁) • y = y := by rw [mul_smul, hsmul, inv_smul_smul]
      have hmem : (r₂ : G)⁻¹ * r₁ ∈ R := R.mul_mem (R.inv_mem r₂.2) r₁.2
      have hone : (r₂ : G)⁻¹ * r₁ = 1 := hfree _ hmem y hfix
      exact Subtype.ext (inv_mul_eq_one.mp hone).symm
    · obtain ⟨r, hr⟩ := Quotient.exact z.2
      exact ⟨r, Subtype.ext hr⟩
  let e := Equiv.ofBijective φ hbij
  exact (e.tsum_eq fun z ↦ W.b x z.1).symm

/-- `Lemma factorsLem` (a): if `(b, c)` is `G`-invariant and `R` is normal in `G`, then the
factored graph `(b_R, c_R)` is `(G ⧸ R)`-invariant. -/
theorem isGraphInvariant_factoredDigraph (W : WeightedDigraph X) (R : Subgroup G) [R.Normal]
    (hW : W.IsGraphInvariant R) (hG : W.IsGraphInvariant (⊤ : Subgroup G)) :
    (W.factoredDigraph R hW).IsGraphInvariant (⊤ : Subgroup (G ⧸ R)) := by
  rw [(W.factoredDigraph R hW).isGraphInvariant_def]
  have hG' := (W.isGraphInvariant_def (⊤ : Subgroup G)).mp hG
  intro q _ Rx Ry
  induction q using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨x, rfl⟩ := Quotient.exists_rep Rx
    obtain ⟨y, rfl⟩ := Quotient.exists_rep Ry
    rw [factoredSpace_mk_smul_mk, factoredSpace_mk_smul_mk, factoredDigraph_c_mk,
      factoredDigraph_c_mk]
    refine ⟨?_, (hG' g trivial x x).2⟩
    rw [factoredDigraph_b_mk, factoredDigraph_b_mk]
    let e : {w : X // Quotient.mk (MulAction.orbitRel R X) w =
        Quotient.mk (MulAction.orbitRel R X) y} ≃
      {z : X // Quotient.mk (MulAction.orbitRel R X) z =
        Quotient.mk (MulAction.orbitRel R X) (g • y)} :=
      { toFun := fun w ↦ ⟨g • w.1, by
          rw [← factoredSpace_mk_smul_mk, w.2, factoredSpace_mk_smul_mk]⟩
        invFun := fun z ↦ ⟨g⁻¹ • z.1, by
          rw [← factoredSpace_mk_smul_mk, z.2, factoredSpace_mk_smul_mk, inv_smul_smul]⟩
        left_inv := fun w ↦ Subtype.ext (inv_smul_smul g w.1)
        right_inv := fun z ↦ Subtype.ext (smul_inv_smul g z.1) }
    rw [← e.tsum_eq]
    refine tsum_congr fun w ↦ ?_
    exact (hG' g trivial x w.1).1

/-- Operator `(G ⧸ R)`-invariance of `H_{b_R, c_R}` on `X_R` (`Lemma factorsLem` (a) combined with
`Lemma HGinv`). -/
theorem isOpInvariant_factoredDigraph (W : WeightedDigraph X) (R : Subgroup G) [R.Normal]
    (hW : W.IsGraphInvariant R) (hG : W.IsGraphInvariant (⊤ : Subgroup G)) :
    (W.factoredDigraph R hW).IsOpInvariant (⊤ : Subgroup (G ⧸ R)) :=
  (W.factoredDigraph R hW).isOpInvariant_of_isGraphInvariant
    (W.isGraphInvariant_factoredDigraph R hW hG)

/-- `Lemma factorsLem` (c): connectedness descends from `(b, c)` to `(b_R, c_R)`. -/
theorem isConnected_factoredDigraph (W : WeightedDigraph X) (R : Subgroup G)
    (hW : W.IsGraphInvariant R) (hconn : W.IsConnected) :
    (W.factoredDigraph R hW).IsConnected := by
  rw [(W.factoredDigraph R hW).isConnected_def]
  rw [W.isConnected_def] at hconn
  intro Rx Rz
  obtain ⟨x, rfl⟩ := Quotient.exists_rep Rx
  obtain ⟨z, rfl⟩ := Quotient.exists_rep Rz
  have hxz := hconn x z
  induction hxz with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ huv ih =>
    exact ih.tail (huv.trans_le (W.b_le_factoredDigraph_b_mk R hW _ _))

/-- `Lemma factorsLem` (d): local finiteness descends from `(b, c)` to `(b_R, c_R)`. -/
theorem isLocallyFinite_factoredDigraph (W : WeightedDigraph X) (R : Subgroup G)
    (hW : W.IsGraphInvariant R) (hLF : W.IsLocallyFinite) :
    (W.factoredDigraph R hW).IsLocallyFinite := by
  rw [(W.factoredDigraph R hW).isLocallyFinite_def]
  rw [W.isLocallyFinite_def] at hLF
  intro Rx
  obtain ⟨x, rfl⟩ := Quotient.exists_rep Rx
  refine ((hLF x).image (Quotient.mk (MulAction.orbitRel R X))).subset fun Ry hRy ↦ ?_
  simp only [Set.mem_ofPred, factoredDigraph_b_mk] at hRy
  have hex : ∃ z : {y : X // Quotient.mk (MulAction.orbitRel R X) y = Ry}, 0 < W.b x z.1 := by
    by_contra! hall
    have hzero : ∀ z : {y : X // Quotient.mk (MulAction.orbitRel R X) y = Ry}, W.b x z.1 = 0 :=
      fun z ↦ le_antisymm (hall z) (W.b_nonneg x z.1)
    simp [hzero] at hRy
  rcases hex with ⟨z, hz⟩
  exact ⟨z.1, hz, z.2⟩

/-- `Lemma factorsLem` (f): factoring commutes with shifting the potential by a constant `-λ`. -/
theorem factoredDigraph_subPotential (W : WeightedDigraph X) (R : Subgroup G)
    (hW : W.IsGraphInvariant R) (l : ℝ) (hW' : (W.subPotential l).IsGraphInvariant R) :
    (W.subPotential l).factoredDigraph R hW' = (W.factoredDigraph R hW).subPotential l := by
  ext Rx Ry
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep Rx
    simp
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep Rx
    simp

/-- Domain equivalence under `Φ : C(X)^R ≃ₜ C(X_R)` (`Lemma factorsLem` (g), `main.tex` lines
504–507): `Φ(f) ∈ Dom(H_{b_R, c_R}) ↔ f ∈ Dom(H_{b, c})`. -/
theorem mem_schrodingerDom_factoredFunHomeomorph_iff (W : WeightedDigraph X) (R : Subgroup G)
    (hW : W.IsGraphInvariant R) (f : {f : X → ℝ // IsSubgroupInvariant R f}) :
    factoredFunHomeomorph R f ∈ (W.factoredDigraph R hW).schrodingerDom ↔
      f.1 ∈ W.schrodingerDom := by
  rw [(W.factoredDigraph R hW).mem_schrodingerDom_iff, W.mem_schrodingerDom_iff]
  have hterm : ∀ (x : X) (Ry : MulAction.orbitRel.Quotient R X),
      (W.factoredDigraph R hW).b (Quotient.mk (MulAction.orbitRel R X) x) Ry *
          |factoredFunHomeomorph R f Ry| =
        ∑' y' : {y : X // Quotient.mk (MulAction.orbitRel R X) y = Ry},
          W.b x y'.1 * |f.1 y'.1| := by
    intro x Ry
    rw [factoredDigraph_b_mk, ← tsum_mul_right]
    refine tsum_congr fun y' ↦ ?_
    have hy : factoredFunHomeomorph R f Ry = f.1 y'.1 :=
      (congrArg (factoredFunHomeomorph R f) y'.2.symm).trans
        (factoredFunHomeomorph_apply_mk R f y'.1)
    rw [hy]
  constructor
  · intro hdom x
    let e : (Σ Ry : MulAction.orbitRel.Quotient R X,
        {y : X // Quotient.mk (MulAction.orbitRel R X) y = Ry}) ≃ X :=
      Equiv.sigmaFiberEquiv (Quotient.mk (MulAction.orbitRel R X))
    refine e.summable_iff.mp ?_
    change Summable (fun p : (Σ Ry : MulAction.orbitRel.Quotient R X,
        {y : X // Quotient.mk (MulAction.orbitRel R X) y = Ry}) ↦ W.b x p.2.1 * |f.1 p.2.1|)
    rw [summable_sigma_of_nonneg
      (f := fun p : (Σ Ry : MulAction.orbitRel.Quotient R X,
        {y : X // Quotient.mk (MulAction.orbitRel R X) y = Ry}) ↦ W.b x p.2.1 * |f.1 p.2.1|)
      (fun p ↦ mul_nonneg (W.b_nonneg x p.2.1) (abs_nonneg _))]
    refine ⟨fun Ry ↦ ?_, ?_⟩
    · have hconst : (fun y' : {y : X // Quotient.mk (MulAction.orbitRel R X) y = Ry} ↦
          W.b x y'.1 * |f.1 y'.1|) =
        fun y' ↦ W.b x y'.1 * |factoredFunHomeomorph R f Ry| := by
        ext y'
        have hy : factoredFunHomeomorph R f Ry = f.1 y'.1 :=
          (congrArg (factoredFunHomeomorph R f) y'.2.symm).trans
            (factoredFunHomeomorph_apply_mk R f y'.1)
        rw [hy]
      change Summable (fun y' : {y : X // Quotient.mk (MulAction.orbitRel R X) y = Ry} ↦
        W.b x y'.1 * |f.1 y'.1|)
      rw [hconst]
      exact ((W.b_summable x).comp_injective Subtype.val_injective).mul_right _
    · change Summable (fun Ry ↦
        ∑' y' : {y : X // Quotient.mk (MulAction.orbitRel R X) y = Ry}, W.b x y'.1 * |f.1 y'.1|)
      simp_rw [← hterm x]
      exact hdom (Quotient.mk (MulAction.orbitRel R X) x)
  · intro hf Rx
    obtain ⟨x, rfl⟩ := Quotient.exists_rep Rx
    simp_rw [hterm x]
    exact (hasSum_fiberwise (Quotient.mk (MulAction.orbitRel R X)) (hf x)).summable

theorem mem_schrodingerDom_factoredFunHomeomorph_symm_iff (W : WeightedDigraph X)
    (R : Subgroup G) (hW : W.IsGraphInvariant R)
    (f' : MulAction.orbitRel.Quotient R X → ℝ) :
    ((factoredFunHomeomorph R).symm f').1 ∈ W.schrodingerDom ↔
      f' ∈ (W.factoredDigraph R hW).schrodingerDom := by
  rw [← W.mem_schrodingerDom_factoredFunHomeomorph_iff R hW ((factoredFunHomeomorph R).symm f'),
    Homeomorph.apply_symm_apply]

/-- Restricted homeomorphism `C(X)^R ∩ Dom(H_{b, c}) ≃ₜ Dom(H_{b_R, c_R})` (`Lemma factorsLem`
(g)). -/
def factoredDomHomeomorph (W : WeightedDigraph X) (R : Subgroup G) (hW : W.IsGraphInvariant R) :
    {f : X → ℝ // IsSubgroupInvariant R f ∧ f ∈ W.schrodingerDom} ≃ₜ
      (W.factoredDigraph R hW).schrodingerDom where
  toFun f := ⟨factoredFunHomeomorph R ⟨f.1, f.2.1⟩,
    (W.mem_schrodingerDom_factoredFunHomeomorph_iff R hW ⟨f.1, f.2.1⟩).mpr f.2.2⟩
  invFun f' := ⟨((factoredFunHomeomorph R).symm f'.1).1,
    ⟨((factoredFunHomeomorph R).symm f'.1).2,
      (W.mem_schrodingerDom_factoredFunHomeomorph_symm_iff R hW f'.1).mpr f'.2⟩⟩
  left_inv f := by
    ext x
    exact congrFun (congrArg Subtype.val ((factoredFunHomeomorph R).left_inv ⟨f.1, f.2.1⟩)) x
  right_inv f' := Subtype.ext ((factoredFunHomeomorph R).right_inv f'.1)
  continuous_toFun := by
    refine continuous_induced_rng.mpr ?_
    change Continuous (fun f : {f : X → ℝ // IsSubgroupInvariant R f ∧ f ∈ W.schrodingerDom} ↦
      factoredFunHomeomorph R ⟨f.1, f.2.1⟩)
    exact (factoredFunHomeomorph R).continuous.comp
      (continuous_induced_rng.mpr continuous_subtype_val)
  continuous_invFun := by
    refine continuous_induced_rng.mpr ?_
    change Continuous (fun f' : (W.factoredDigraph R hW).schrodingerDom ↦
      ((factoredFunHomeomorph R).symm f'.1).1)
    exact continuous_subtype_val.comp
      ((factoredFunHomeomorph R).symm.continuous.comp continuous_subtype_val)

@[simp]
theorem factoredDomHomeomorph_apply_mk (W : WeightedDigraph X) (R : Subgroup G)
    (hW : W.IsGraphInvariant R)
    (f : {f : X → ℝ // IsSubgroupInvariant R f ∧ f ∈ W.schrodingerDom}) (x : X) :
    ((W.factoredDomHomeomorph R hW f) : MulAction.orbitRel.Quotient R X → ℝ)
        (Quotient.mk (MulAction.orbitRel R X) x) = f.1 x :=
  factoredFunHomeomorph_apply_mk R ⟨f.1, f.2.1⟩ x

/-- `H_{b, c}` maps `C(X)^R ∩ Dom(H_{b, c})` into `C(X)^R` (`Lemma factorsLem` (g), `main.tex`
lines 507–509). -/
theorem isSubgroupInvariant_schrodingerOp (W : WeightedDigraph X) {R : Subgroup G}
    (hW : W.IsGraphInvariant R) {f : X → ℝ} (hf_dom : f ∈ W.schrodingerDom)
    (hf_inv : IsSubgroupInvariant R f) :
    IsSubgroupInvariant R (W.schrodingerOp f) := by
  have hOp := (W.isOpInvariant_def R).mp (W.isOpInvariant_of_isGraphInvariant hW)
  rw [isSubgroupInvariant_def] at hf_inv ⊢
  intro r hr
  rw [← (hOp r hr).2 f hf_dom, hf_inv r hr]

/-- Commutative diagram for `H_{b_R, c_R} ∘ Φ = Φ ∘ H_{b, c}` on `C(X)^R ∩ Dom(H_{b, c})`
(`Lemma factorsLem` (g), `main.tex` lines 452–470 and 509–515). -/
theorem schrodingerOp_factoredFunHomeomorph (W : WeightedDigraph X) (R : Subgroup G)
    (hW : W.IsGraphInvariant R) (f : {f : X → ℝ // IsSubgroupInvariant R f})
    (hf : f.1 ∈ W.schrodingerDom) :
    (W.factoredDigraph R hW).schrodingerOp (factoredFunHomeomorph R f) =
      factoredFunHomeomorph R
        ⟨W.schrodingerOp f.1, W.isSubgroupInvariant_schrodingerOp hW hf f.2⟩ := by
  ext Rx
  obtain ⟨x, rfl⟩ := Quotient.exists_rep Rx
  rw [(W.factoredDigraph R hW).schrodingerOp_apply, factoredDigraph_c_mk,
    factoredFunHomeomorph_apply_mk, factoredFunHomeomorph_apply_mk]
  change (∑' y, (W.factoredDigraph R hW).b (Quotient.mk (MulAction.orbitRel R X) x) y *
      (f.1 x - factoredFunHomeomorph R f y)) + W.c x * f.1 x = W.schrodingerOp f.1 x
  rw [W.schrodingerOp_apply]
  congr 1
  have hterm : ∀ Ry : MulAction.orbitRel.Quotient R X,
      (W.factoredDigraph R hW).b (Quotient.mk (MulAction.orbitRel R X) x) Ry *
          (f.1 x - factoredFunHomeomorph R f Ry) =
        ∑' y' : {y : X // Quotient.mk (MulAction.orbitRel R X) y = Ry},
          W.b x y'.1 * (f.1 x - f.1 y'.1) := by
    intro Ry
    rw [factoredDigraph_b_mk, ← tsum_mul_right]
    refine tsum_congr fun y' ↦ ?_
    have hy : factoredFunHomeomorph R f Ry = f.1 y'.1 :=
      (congrArg (factoredFunHomeomorph R f) y'.2.symm).trans
        (factoredFunHomeomorph_apply_mk R f y'.1)
    rw [hy]
  simp_rw [hterm]
  exact (hasSum_fiberwise (Quotient.mk (MulAction.orbitRel R X))
    (W.summable_b_mul_sub_of_mem_schrodingerDom hf x)).tsum_eq

/-- Harmonicity equivalence under `Φ` on `C(X)^R`. -/
theorem mem_harmonicSet_factoredFunHomeomorph_iff (W : WeightedDigraph X) (R : Subgroup G)
    (hW : W.IsGraphInvariant R) (f : {f : X → ℝ // IsSubgroupInvariant R f}) :
    factoredFunHomeomorph R f ∈ (W.factoredDigraph R hW).harmonicSet ↔
      f.1 ∈ W.harmonicSet := by
  rw [(W.factoredDigraph R hW).mem_harmonicSet_iff, W.mem_harmonicSet_iff,
    W.mem_schrodingerDom_factoredFunHomeomorph_iff R hW f]
  refine and_congr_right fun hf_dom ↦ ?_
  rw [W.schrodingerOp_factoredFunHomeomorph R hW f hf_dom]
  constructor
  · intro h x
    simpa using h (Quotient.mk (MulAction.orbitRel R X) x)
  · intro h Rx
    obtain ⟨x, rfl⟩ := Quotient.exists_rep Rx
    simpa using h x

/-- Positive harmonicity equivalence under `Φ` on `C(X)^R`. -/
theorem mem_posHarmonicSet_factoredFunHomeomorph_iff (W : WeightedDigraph X) (R : Subgroup G)
    (hW : W.IsGraphInvariant R) (f : {f : X → ℝ // IsSubgroupInvariant R f}) :
    factoredFunHomeomorph R f ∈ (W.factoredDigraph R hW).posHarmonicSet ↔
      f.1 ∈ W.posHarmonicSet := by
  rw [(W.factoredDigraph R hW).mem_posHarmonicSet_iff, W.mem_posHarmonicSet_iff,
    W.mem_harmonicSet_factoredFunHomeomorph_iff R hW f]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · constructor
    · intro h x
      simpa using h (Quotient.mk (MulAction.orbitRel R X) x)
    · intro h Rx
      obtain ⟨x, rfl⟩ := Quotient.exists_rep Rx
      simpa using h x
  · constructor
    · rintro ⟨Rx, hRx⟩
      obtain ⟨x, rfl⟩ := Quotient.exists_rep Rx
      exact ⟨x, by simpa using hRx⟩
    · rintro ⟨x, hx⟩
      exact ⟨Quotient.mk (MulAction.orbitRel R X) x, by simpa using hx⟩

/-- `Lemma factorsLem` (h): when every positive harmonic function for `H_{b, c}` is `R`-invariant,
`Φ` restricts to a homeomorphism `ℋ⁺_{b, c} ≃ₜ ℋ⁺_{b_R, c_R}`. -/
def factoredPosHarmonicHomeomorph (W : WeightedDigraph X) (R : Subgroup G)
    (hW : W.IsGraphInvariant R) (hR_inv : ∀ f ∈ W.posHarmonicSet, IsSubgroupInvariant R f) :
    W.posHarmonicSet ≃ₜ (W.factoredDigraph R hW).posHarmonicSet where
  toFun f := ⟨factoredFunHomeomorph R ⟨f.1, hR_inv f.1 f.2⟩,
    (W.mem_posHarmonicSet_factoredFunHomeomorph_iff R hW ⟨f.1, hR_inv f.1 f.2⟩).mpr f.2⟩
  invFun f' := ⟨((factoredFunHomeomorph R).symm f'.1).1,
    (W.mem_posHarmonicSet_factoredFunHomeomorph_iff R hW
      ((factoredFunHomeomorph R).symm f'.1)).mp (by simp)⟩
  left_inv f := by
    ext x
    exact congrFun (congrArg Subtype.val
      ((factoredFunHomeomorph R).left_inv ⟨f.1, hR_inv f.1 f.2⟩)) x
  right_inv f' := Subtype.ext ((factoredFunHomeomorph R).right_inv f'.1)
  continuous_toFun := by
    refine continuous_induced_rng.mpr ?_
    change Continuous (fun f : W.posHarmonicSet ↦ factoredFunHomeomorph R ⟨f.1, hR_inv f.1 f.2⟩)
    exact (factoredFunHomeomorph R).continuous.comp
      (continuous_induced_rng.mpr continuous_subtype_val)
  continuous_invFun := by
    refine continuous_induced_rng.mpr ?_
    change Continuous (fun f' : (W.factoredDigraph R hW).posHarmonicSet ↦
      ((factoredFunHomeomorph R).symm f'.1).1)
    exact continuous_subtype_val.comp
      ((factoredFunHomeomorph R).symm.continuous.comp continuous_subtype_val)

@[simp]
theorem factoredPosHarmonicHomeomorph_apply_mk (W : WeightedDigraph X) (R : Subgroup G)
    (hW : W.IsGraphInvariant R) (hR_inv : ∀ f ∈ W.posHarmonicSet, IsSubgroupInvariant R f)
    (f : W.posHarmonicSet) (x : X) :
    ((W.factoredPosHarmonicHomeomorph R hW hR_inv f) :
        MulAction.orbitRel.Quotient R X → ℝ)
      (Quotient.mk (MulAction.orbitRel R X) x) = f.1 x :=
  factoredFunHomeomorph_apply_mk R ⟨f.1, hR_inv f.1 f.2⟩ x

@[simp]
theorem factoredPosHarmonicHomeomorph_symm_apply_coe (W : WeightedDigraph X) (R : Subgroup G)
    (hW : W.IsGraphInvariant R) (hR_inv : ∀ f ∈ W.posHarmonicSet, IsSubgroupInvariant R f)
    (f' : (W.factoredDigraph R hW).posHarmonicSet) (x : X) :
    (((W.factoredPosHarmonicHomeomorph R hW hR_inv).symm f') : X → ℝ) x =
      f'.1 (Quotient.mk (MulAction.orbitRel R X) x) :=
  factoredFunHomeomorph_symm_apply_coe R f'.1 x

section CompactConicSectionHomeomorphs

/-- Normalized positive harmonicity equivalence under `Φ` on `C(X)^R`. -/
theorem mem_posHarmonicSetOne_factoredFunHomeomorph_iff (W : WeightedDigraph X) (R : Subgroup G)
    (hW : W.IsGraphInvariant R) (x₀ : X) (f : {f : X → ℝ // IsSubgroupInvariant R f}) :
    factoredFunHomeomorph R f ∈
        (W.factoredDigraph R hW).posHarmonicSetOne (Quotient.mk (MulAction.orbitRel R X) x₀) ↔
      f.1 ∈ W.posHarmonicSetOne x₀ := by
  rw [(W.factoredDigraph R hW).mem_posHarmonicSetOne_iff, W.mem_posHarmonicSetOne_iff,
    W.mem_posHarmonicSet_factoredFunHomeomorph_iff R hW f, factoredFunHomeomorph_apply_mk]

/-- If every `f ∈ ℋ⁺` is `R`-invariant, then every `f ∈ 𝒦 = closure ℋ₁⁺` is also `R`-invariant. -/
theorem isSubgroupInvariant_of_mem_normPosHarmonicClosure (W : WeightedDigraph X)
    {R : Subgroup G} (hR_inv : ∀ f ∈ W.posHarmonicSet, IsSubgroupInvariant R f)
    {x₀ : X} {f : X → ℝ} (hf : f ∈ W.normPosHarmonicClosure x₀) :
    IsSubgroupInvariant R f := by
  rw [W.normPosHarmonicClosure_def x₀] at hf
  refine closure_minimal ?_ (isClosed_setOf_isSubgroupInvariant R) hf
  intro g hg
  exact hR_inv g ((W.mem_posHarmonicSetOne_iff x₀).mp hg).1

/-- Closure equivalence `Φ(f) ∈ 𝒦(b_R, c_R) ↔ f ∈ 𝒦(b, c)` when `ℋ⁺ ⊆ C(X)^R`. -/
theorem mem_normPosHarmonicClosure_factoredFunHomeomorph_iff (W : WeightedDigraph X)
    (R : Subgroup G) (hW : W.IsGraphInvariant R)
    (hR_inv : ∀ f ∈ W.posHarmonicSet, IsSubgroupInvariant R f)
    (x₀ : X) (f : {f : X → ℝ // IsSubgroupInvariant R f}) :
    factoredFunHomeomorph R f ∈
        (W.factoredDigraph R hW).normPosHarmonicClosure
          (Quotient.mk (MulAction.orbitRel R X) x₀) ↔
      f.1 ∈ W.normPosHarmonicClosure x₀ := by
  rw [(W.factoredDigraph R hW).normPosHarmonicClosure_def, W.normPosHarmonicClosure_def]
  let A₀ : Set {g : X → ℝ // IsSubgroupInvariant R g} :=
    {g | g.1 ∈ W.posHarmonicSetOne x₀}
  have himg_val : Subtype.val '' A₀ = W.posHarmonicSetOne x₀ := by
    ext g
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact hh
    · intro hg
      exact ⟨⟨g, hR_inv g ((W.mem_posHarmonicSetOne_iff x₀).mp hg).1⟩, hg, rfl⟩
  have himg_phi : factoredFunHomeomorph R '' A₀ =
      (W.factoredDigraph R hW).posHarmonicSetOne (Quotient.mk (MulAction.orbitRel R X) x₀) := by
    ext g'
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact (W.mem_posHarmonicSetOne_factoredFunHomeomorph_iff R hW x₀ h).mpr hh
    · intro hg'
      refine ⟨(factoredFunHomeomorph R).symm g', ?_, (factoredFunHomeomorph R).right_inv g'⟩
      exact (W.mem_posHarmonicSetOne_factoredFunHomeomorph_iff R hW x₀
        ((factoredFunHomeomorph R).symm g')).mp (by simpa using hg')
  have hcl_eq : closure A₀ = Subtype.val ⁻¹' closure (Subtype.val '' A₀) :=
    (Topology.IsInducing.subtypeVal (t := {g : X → ℝ | IsSubgroupInvariant R g})
      |>.closure_eq_preimage_closure_image A₀)
  have hcl_val : f ∈ closure A₀ ↔ f.1 ∈ closure (W.posHarmonicSetOne x₀) := by
    rw [hcl_eq, himg_val]
    rfl
  rw [← himg_phi, ← (factoredFunHomeomorph R).image_closure A₀,
    (factoredFunHomeomorph R).injective.mem_set_image, hcl_val]

/-- Induced homeomorphism `𝒦(b, c) ≃ₜ 𝒦(b_R, c_R)` (`main.tex` line 915) when every `f ∈ ℋ⁺` is
`R`-invariant. -/
def factoredNormPosHarmonicClosureHomeomorph (W : WeightedDigraph X) (R : Subgroup G)
    (hW : W.IsGraphInvariant R) (hR_inv : ∀ f ∈ W.posHarmonicSet, IsSubgroupInvariant R f)
    (x₀ : X) :
    W.normPosHarmonicClosure x₀ ≃ₜ
      (W.factoredDigraph R hW).normPosHarmonicClosure
        (Quotient.mk (MulAction.orbitRel R X) x₀) where
  toFun f :=
    let fR : {g : X → ℝ // IsSubgroupInvariant R g} :=
      ⟨f.1, W.isSubgroupInvariant_of_mem_normPosHarmonicClosure hR_inv f.2⟩
    ⟨factoredFunHomeomorph R fR,
      (W.mem_normPosHarmonicClosure_factoredFunHomeomorph_iff R hW hR_inv x₀ fR).mpr f.2⟩
  invFun f' := ⟨((factoredFunHomeomorph R).symm f'.1).1,
    (W.mem_normPosHarmonicClosure_factoredFunHomeomorph_iff R hW hR_inv x₀
      ((factoredFunHomeomorph R).symm f'.1)).mp (by simp)⟩
  left_inv f := by
    ext x
    exact congrFun (congrArg Subtype.val ((factoredFunHomeomorph R).left_inv
      ⟨f.1, W.isSubgroupInvariant_of_mem_normPosHarmonicClosure hR_inv f.2⟩)) x
  right_inv f' := Subtype.ext ((factoredFunHomeomorph R).right_inv f'.1)
  continuous_toFun := by
    refine continuous_induced_rng.mpr ?_
    change Continuous (fun f : W.normPosHarmonicClosure x₀ ↦
      factoredFunHomeomorph R ⟨f.1, W.isSubgroupInvariant_of_mem_normPosHarmonicClosure hR_inv f.2⟩)
    exact (factoredFunHomeomorph R).continuous.comp
      (continuous_induced_rng.mpr continuous_subtype_val)
  continuous_invFun := by
    refine continuous_induced_rng.mpr ?_
    change Continuous
      (fun f' : (W.factoredDigraph R hW).normPosHarmonicClosure
          (Quotient.mk (MulAction.orbitRel R X) x₀) ↦
        ((factoredFunHomeomorph R).symm f'.1).1)
    exact continuous_subtype_val.comp
      ((factoredFunHomeomorph R).symm.continuous.comp continuous_subtype_val)

@[simp]
theorem factoredNormPosHarmonicClosureHomeomorph_apply_mk (W : WeightedDigraph X) (R : Subgroup G)
    (hW : W.IsGraphInvariant R) (hR_inv : ∀ f ∈ W.posHarmonicSet, IsSubgroupInvariant R f)
    (x₀ : X) (f : W.normPosHarmonicClosure x₀) (x : X) :
    ((W.factoredNormPosHarmonicClosureHomeomorph R hW hR_inv x₀ f) :
        MulAction.orbitRel.Quotient R X → ℝ)
      (Quotient.mk (MulAction.orbitRel R X) x) = f.1 x :=
  factoredFunHomeomorph_apply_mk R
    ⟨f.1, W.isSubgroupInvariant_of_mem_normPosHarmonicClosure hR_inv f.2⟩ x

@[simp]
theorem factoredNormPosHarmonicClosureHomeomorph_symm_apply_coe (W : WeightedDigraph X)
    (R : Subgroup G) (hW : W.IsGraphInvariant R)
    (hR_inv : ∀ f ∈ W.posHarmonicSet, IsSubgroupInvariant R f) (x₀ : X)
    (f' : (W.factoredDigraph R hW).normPosHarmonicClosure
      (Quotient.mk (MulAction.orbitRel R X) x₀)) (x : X) :
    (((W.factoredNormPosHarmonicClosureHomeomorph R hW hR_inv x₀).symm f') : X → ℝ) x =
      f'.1 (Quotient.mk (MulAction.orbitRel R X) x) :=
  factoredFunHomeomorph_symm_apply_coe R f'.1 x

/-- Induced homeomorphism between multiplicative subsets `ℳ(b, c) ≃ₜ ℳ(b_R, c_R)` (`main.tex`
line 915) when `R` is normal in `G` and every `f ∈ ℋ⁺` is `R`-invariant. -/
def factoredMultNormPosHarmonicClosureHomeomorph (W : WeightedDigraph X) (R : Subgroup G)
    [R.Normal] (hW : W.IsGraphInvariant R)
    (hR_inv : ∀ f ∈ W.posHarmonicSet, IsSubgroupInvariant R f) (x₀ : X) :
    {f : X → ℝ | f ∈ W.normPosHarmonicClosure x₀ ∧ ∃ γ : G →* ℝ, IsMultiplicative (G := G) f γ} ≃ₜ
      {f' : MulAction.orbitRel.Quotient R X → ℝ |
        f' ∈ (W.factoredDigraph R hW).normPosHarmonicClosure
            (Quotient.mk (MulAction.orbitRel R X) x₀) ∧
          ∃ γ' : (G ⧸ R) →* ℝ, IsMultiplicative (G := G ⧸ R) f' γ'} where
  toFun f :=
    let fR : {g : X → ℝ // IsSubgroupInvariant R g} :=
      ⟨f.1, W.isSubgroupInvariant_of_mem_normPosHarmonicClosure hR_inv f.2.1⟩
    have hx₀ : f.1 x₀ = 1 :=
      ((W.mem_posSuperharmonicSetOne_iff x₀).mp
        (W.normPosHarmonicClosure_subset_posSuperharmonicSetOne x₀ f.2.1)).2
    ⟨factoredFunHomeomorph R fR,
      ⟨(W.mem_normPosHarmonicClosure_factoredFunHomeomorph_iff R hW hR_inv x₀ fR).mpr f.2.1,
        (exists_isMultiplicative_factoredFunHomeomorph_iff R fR
          ⟨x₀, hx₀.symm ▸ one_ne_zero⟩).mpr f.2.2⟩⟩
  invFun f' :=
    let fR : {g : X → ℝ // IsSubgroupInvariant R g} := (factoredFunHomeomorph R).symm f'.1
    have hmem : fR.1 ∈ W.normPosHarmonicClosure x₀ :=
      (W.mem_normPosHarmonicClosure_factoredFunHomeomorph_iff R hW hR_inv x₀ fR).mp
        (by simpa [fR] using f'.2.1)
    have hx₀ : fR.1 x₀ = 1 :=
      ((W.mem_posSuperharmonicSetOne_iff x₀).mp
        (W.normPosHarmonicClosure_subset_posSuperharmonicSetOne x₀ hmem)).2
    ⟨fR.1, ⟨hmem,
      (exists_isMultiplicative_factoredFunHomeomorph_iff R fR
        ⟨x₀, hx₀.symm ▸ one_ne_zero⟩).mp (by simpa [fR] using f'.2.2)⟩⟩
  left_inv f := by
    ext x
    exact congrFun (congrArg Subtype.val ((factoredFunHomeomorph R).left_inv
      ⟨f.1, W.isSubgroupInvariant_of_mem_normPosHarmonicClosure hR_inv f.2.1⟩)) x
  right_inv f' := Subtype.ext ((factoredFunHomeomorph R).right_inv f'.1)
  continuous_toFun := by
    refine continuous_induced_rng.mpr ?_
    change Continuous
      (fun f : {f : X → ℝ |
          f ∈ W.normPosHarmonicClosure x₀ ∧ ∃ γ : G →* ℝ, IsMultiplicative (G := G) f γ} ↦
        factoredFunHomeomorph R
          ⟨f.1, W.isSubgroupInvariant_of_mem_normPosHarmonicClosure hR_inv f.2.1⟩)
    exact (factoredFunHomeomorph R).continuous.comp
      (continuous_induced_rng.mpr continuous_subtype_val)
  continuous_invFun := by
    refine continuous_induced_rng.mpr ?_
    change Continuous
      (fun f' : {f' : MulAction.orbitRel.Quotient R X → ℝ |
          f' ∈ (W.factoredDigraph R hW).normPosHarmonicClosure
              (Quotient.mk (MulAction.orbitRel R X) x₀) ∧
            ∃ γ' : (G ⧸ R) →* ℝ, IsMultiplicative (G := G ⧸ R) f' γ'} ↦
        ((factoredFunHomeomorph R).symm f'.1).1)
    exact continuous_subtype_val.comp
      ((factoredFunHomeomorph R).symm.continuous.comp continuous_subtype_val)

end CompactConicSectionHomeomorphs

end FactoredDigraph

end WeightedDigraph

end Papers.arxiv_2305_01354

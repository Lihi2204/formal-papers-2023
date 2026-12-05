module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Yuri Nikolayevsky, Joseph A.
   Wolf, Shaoxiang Zhang, "Pseudo-Riemannian geodesic orbit nilmanifolds of signature
   $\boldsymbol{(n-2,2)}$", arXiv:2307.07937, https://arxiv.org/abs/2307.07937. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07937.LorentzDerived
public import Papers.arxiv_2307_07937.TransLorentzCases
public import Papers.arxiv_2307_07937.SO4Normalizer

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Trans-Lorentz Derived Algebra: Case (iii) Elimination and Proposition `p:dernondeg1`

Formalizes the elimination of maximal abelian subalgebra Case (iii) (`\mathfrak{u}_3`) and the
complete proof of Proposition `p:dernondeg1` in Subsection 2.2 (`ss:tld`) of
Chen–Nikolayevsky–Wolf–Zhang (`arXiv:2307.07937`) under standard Lean axioms:

* `lemma_case3gen_a`, `lemma_case3gen_b`, `lemma_case3gen_c`, `lemma_case3gen_d` (`l:case3gen`
  parts (a)–(d)): generic rank-two property of $(U, V)$, $\mathfrak{h}$-invariance of
  $\mathrm{span}(e_{m-1}, e_m)$, identification $\mathfrak{c} = \ker U \cap \ker V$, and generic
  linear independence of the dual $1$-forms $(\xi_e, \eta_e)$.
* `lemma_csple4_a`, `lemma_csple4_b` (`l:csple4` parts (a)–(b)): the dimension bound
  $\dim \mathfrak{c}^\perp \le 4$ via generalized Cartan's Lemma and rank-$2$ pencils, and
  normalization of $\mathrm{span}(K_1, K_2) \subset \mathfrak{so}(\mathfrak{c}^\perp)$ by
  $\pi(\mathfrak{h})$.
* `transLorentz_case3_false`: final contradiction in Case (iii) using $\mathfrak{so}(4)$
  normalizer rigidity, the $4$-dimensional Hodge star identity, and the PSD-skew vanishing lemma.
* `proposition_dernondeg1` (`p:dernondeg1`): a nilpotent geodesic orbit Lie algebra whose derived
  algebra is trans-Lorentz with definite orthogonal complement is abelian or $2$-step nilpotent.
-/

public section

namespace Papers.arxiv_2307_07937

open LinearMap (BilinForm)
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Section 1: Dual Coordinate Map and Local Algebraic Helpers -/

section Helpers

/-- Dual linear map sending $e \in \mathbb{R}^d$ to the $1$-form
$Y \mapsto \langle F(Y), e \rangle$. -/
def dualCoordMap {W : Type*} [AddCommGroup W] [Module ℝ W] {d : ℕ}
    (F : W →ₗ[ℝ] (Fin d → ℝ)) : (Fin d → ℝ) →ₗ[ℝ] Module.Dual ℝ W :=
  LinearMap.mk₂ ℝ (fun e Y ↦ ∑ i, F Y i * e i)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum])

theorem dualCoordMap_def {W : Type*} [AddCommGroup W] [Module ℝ W] {d : ℕ}
    (F : W →ₗ[ℝ] (Fin d → ℝ)) :
    dualCoordMap F =
      LinearMap.mk₂ ℝ (fun e Y ↦ ∑ i, F Y i * e i)
        (fun _ _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
        (fun _ _ _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring)
        (fun _ _ _ ↦ by simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib])
        (fun _ _ _ ↦ by
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]) := by rfl

@[simp]
theorem dualCoordMap_apply {W : Type*} [AddCommGroup W] [Module ℝ W] {d : ℕ}
    (F : W →ₗ[ℝ] (Fin d → ℝ)) (e : Fin d → ℝ) (Y : W) :
    dualCoordMap F e Y = ∑ i, F Y i * e i := by rfl

private theorem dualCoordMap_single {W : Type*} [AddCommGroup W] [Module ℝ W] {d : ℕ}
    (F : W →ₗ[ℝ] (Fin d → ℝ)) (i : Fin d) (Y : W) :
    dualCoordMap F (Pi.single i 1) Y = F Y i := by
  simp [dualCoordMap_apply, Pi.single_apply]

private abbrev der1 (N : Type*) [LieRing N] [LieAlgebra ℝ N] : Submodule ℝ N :=
  LieAlgebra.derivedSeries ℝ N 1

variable {N : Type*} [LieRing N] [LieAlgebra ℝ N]

private abbrev vSub (B : BilinForm ℝ N) : Submodule ℝ N := B.orthogonal (der1 N)
private abbrev cSub (B : BilinForm ℝ N) : Submodule ℝ N := vSub B ⊓ transporter (der1 N) ⊥
private abbrev cPerpSub (B : BilinForm ℝ N) : Submodule ℝ N := vSub B ⊓ B.orthogonal (cSub B)

private theorem lie_mem_derived_one (x y : N) : ⁅x, y⁆ ∈ der1 N := by
  change ⁅x, y⁆ ∈ LieAlgebra.derivedSeries ℝ N 1
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero]; exact LieSubmodule.lie_mem_lie trivial trivial

omit [LieAlgebra ℝ N] in
private theorem jacobi_cyclic (x y z : N) :
    ⁅z, ⁅x, y⁆⁆ + ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ = 0 := by
  have h1 := leibniz_lie x y z
  rw [show ⁅⁅x, y⁆, z⁆ = -⁅z, ⁅x, y⁆⁆ from (lie_skew _ _).symm,
    show ⁅x, z⁆ = -⁅z, x⁆ from (lie_skew _ _).symm, lie_neg] at h1
  rw [h1]; abel

private theorem linearIndependent_pair_iff {V : Type*} [AddCommGroup V] [Module ℝ V] (x y : V) :
    LinearIndependent ℝ ![x, y] ↔ ∀ c₁ c₂ : ℝ, c₁ • x + c₂ • y = 0 → c₁ = 0 ∧ c₂ = 0 := by
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun h c₁ c₂ hcomb ↦ ?_, fun h g hg i ↦ ?_⟩
  · have hc := h ![c₁, c₂] (by simpa [Fin.sum_univ_two] using hcomb); exact ⟨hc 0, hc 1⟩
  · have h01 := h (g 0) (g 1) (by simpa [Fin.sum_univ_two] using hg)
    fin_cases i <;> [exact h01.1; exact h01.2]

private theorem exists_apply_ne_zero {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {f : V →ₗ[ℝ] W} (hf : f ≠ 0) : ∃ x, f x ≠ 0 :=
  not_forall.mp fun h ↦ hf (LinearMap.ext h)

private theorem isDefinite_restrict_submodule [FiniteDimensional ℝ N] {B : BilinForm ℝ N}
    {V W : Submodule ℝ N} (hdef : IsDefinite (B.restrict V)) (hWV : W ≤ V) :
    IsDefinite (B.restrict W) := by
  obtain ⟨hSymmV, _, _⟩ := isDefinite_iff.mp hdef
  have hSymmW : (B.restrict W).IsSymm := ⟨fun x y ↦ hSymmV.eq ⟨x.1, hWV x.2⟩ ⟨y.1, hWV y.2⟩⟩
  have hinj {x : W} (hx : x ≠ 0) : (⟨x.1, hWV x.2⟩ : V) ≠ 0 :=
    fun h ↦ hx (Subtype.ext (congrArg (fun z : V ↦ z.1) h))
  rcases hdef.posDef_or_negPosDef with hpd | hnd
  · exact ((isRiemannianMetric_iff_posDef hSymmW).mpr fun x hx ↦ hpd _ (hinj hx)).isDefinite
  · obtain ⟨_, hnd', hneg'⟩ := isRiemannianMetric_iff.mp <|
      (isRiemannianMetric_iff_posDef hSymmW.neg).mpr fun x hx ↦ hnd _ (hinj hx)
    rw [LinearMap.BilinMap.toQuadraticMap_neg, sigNeg_neg] at hneg'
    exact isDefinite_iff.mpr ⟨hSymmW, ⟨fun x hx ↦ hnd'.1 x fun y ↦ neg_eq_zero.mpr (hx y),
      fun y hy ↦ hnd'.2 y fun x ↦ neg_eq_zero.mpr (hy x)⟩, Or.inr hneg'⟩

private theorem isAdInvariant_c_subspaces {B : BilinForm ℝ N}
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B) :
    IsAdInvariant h (vSub B) ∧ IsAdInvariant h (cSub B) ∧ IsAdInvariant h (cPerpSub B) :=
  have hv := isAdInvariant_orthogonal hh (isAdInvariant_derivedSeries_one (N := N) h)
  have hc := isAdInvariant_inf hv (isAdInvariant_centralizer (isAdInvariant_derivedSeries_one h))
  ⟨hv, hc, isAdInvariant_inf hv (isAdInvariant_orthogonal hh hc)⟩

private theorem isCompl_comap_inf_orthogonal [FiniteDimensional ℝ N] {B : BilinForm ℝ N}
    (hSymm : B.IsSymm) {W U : Submodule ℝ N} (hdefW : IsDefinite (B.restrict W)) (hUW : U ≤ W) :
    IsCompl (U.comap W.subtype) ((W ⊓ B.orthogonal U).comap W.subtype) := by
  have hdefU := isDefinite_restrict_submodule hdefW hUW
  have hnd : ((B.restrict W).restrict (U.comap W.subtype)).Nondegenerate := by
    rw [BilinForm.nondegenerate_iff_ker_eq_bot, eq_bot_iff]; rintro ⟨⟨x, hxW⟩, hxU⟩ hxker
    exact (Submodule.mem_bot ℝ).mpr <| Subtype.ext <| Subtype.ext <| by_contra fun hx0 ↦
      hdefU.apply_self_ne_zero (v := (⟨x, hxU⟩ : U)) (fun h ↦ hx0 (congrArg (fun z : U ↦ z.1) h))
        (LinearMap.congr_fun hxker ⟨⟨x, hxW⟩, hxU⟩)
  have hcompl := (B.restrict W).isCompl_orthogonal_of_restrict_nondegenerate
    (hSymm.restrict W).isRefl hnd
  rwa [show (B.restrict W).orthogonal (U.comap W.subtype) = (W ⊓ B.orthogonal U).comap W.subtype by
    ext ⟨y, hyW⟩; simp only [BilinForm.mem_orthogonal_iff, Submodule.mem_comap,
      Submodule.coe_subtype, Submodule.mem_inf]
    exact ⟨fun hy ↦ ⟨hyW, B.mem_orthogonal_iff.mpr fun z hz ↦ hy ⟨z, hUW hz⟩ hz⟩,
      fun ⟨_, hyO⟩ ⟨z, _⟩ hzc ↦ (B.mem_orthogonal_iff.mp hyO) z hzc⟩] at hcompl

private theorem finrank_comap_subtype_eq {W U : Submodule ℝ N} (hUW : U ≤ W) :
    Module.finrank ℝ (U.comap W.subtype) = Module.finrank ℝ U := by
  rw [← Submodule.finrank_map_subtype_eq W (U.comap W.subtype),
    Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right hUW]

private theorem finrank_compl_sum {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {U W : Submodule ℝ V} (h : IsCompl U W) :
    Module.finrank ℝ U + Module.finrank ℝ W = Module.finrank ℝ V := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [h.sup_eq_top, h.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1; exact h1.symm

private theorem finrank_le_finrank_inf_ker_add_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (W : Submodule ℝ V) (f : Module.Dual ℝ V) :
    Module.finrank ℝ W ≤ Module.finrank ℝ (W ⊓ LinearMap.ker f : Submodule ℝ V) + 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (f.comp W.subtype)
  have hrange : Module.finrank ℝ (LinearMap.range (f.comp W.subtype)) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range (f.comp W.subtype))
  have hmap : (LinearMap.ker (f.comp W.subtype)).map W.subtype = W ⊓ LinearMap.ker f := by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mem_inf]
    exact ⟨fun ⟨⟨y, hyW⟩, hyf, hyx⟩ ↦ ⟨hyx ▸ hyW, hyx ▸ hyf⟩, fun ⟨hxW, hxf⟩ ↦ ⟨⟨x, hxW⟩, hxf, rfl⟩⟩
  have hker : Module.finrank ℝ (LinearMap.ker (f.comp W.subtype)) =
      Module.finrank ℝ (W ⊓ LinearMap.ker f : Submodule ℝ V) := by
    rw [← hmap, Submodule.finrank_map_subtype_eq]
  omega

private theorem forall_of_witt_span {V : Type*} [AddCommGroup V] [Module ℝ V]
    {e₁ e₂ em₁ em : V} {d : ℕ} {eMid : Fin d → V}
    (hSpan : Submodule.span ℝ ({e₁, e₂, em₁, em} ∪ Set.range eMid) = ⊤) (S : Submodule ℝ V)
    (h1 : e₁ ∈ S) (h2 : e₂ ∈ S) (hm1 : em₁ ∈ S) (hm : em ∈ S) (hmid : ∀ i, eMid i ∈ S)
    (Z : V) : Z ∈ S :=
  (by rw [← hSpan, Submodule.span_le]; rintro _ ((rfl | rfl | rfl | rfl) | ⟨i, rfl⟩) <;>
    first | exact h1 | exact h2 | exact hm1 | exact hm | exact hmid i : ⊤ ≤ S) trivial

private theorem lie_mem_of_witt_span {e₁ e₂ em₁ em : der1 N} {d : ℕ} {eMid : Fin d → der1 N}
    (hSpan : Submodule.span ℝ ({e₁, e₂, em₁, em} ∪ Set.range eMid) = ⊤) (Y : N) (P : Submodule ℝ N)
    (h1 : ⁅Y, e₁.1⁆ ∈ P) (h2 : ⁅Y, e₂.1⁆ ∈ P) (hm1 : ⁅Y, em₁.1⁆ ∈ P) (hm : ⁅Y, em.1⁆ ∈ P)
    (hmid : ∀ i, ⁅Y, (eMid i).1⁆ ∈ P) (Z : der1 N) : ⁅Y, Z.1⁆ ∈ P :=
  let S : Submodule ℝ (der1 N) :=
    { carrier := {W : der1 N | ⁅Y, W.1⁆ ∈ P}
      add_mem' := fun {a b} ha hb ↦ by
        change ⁅Y, a.1 + b.1⁆ ∈ P; rw [lie_add]; exact P.add_mem ha hb
      zero_mem' := by change ⁅Y, 0⁆ ∈ P; rw [lie_zero]; exact P.zero_mem
      smul_mem' := fun r x ha ↦ by
        change ⁅Y, r • x.1⁆ ∈ P; rw [lie_smul]; exact P.smul_mem r ha }
  forall_of_witt_span hSpan S h1 h2 hm1 hm hmid Z

private theorem sum_orthonormal_apply {B : BilinForm ℝ N} {W : Submodule ℝ N} {d : ℕ}
    {e : Fin d → W} (he : ∀ i j, B (e i).1 (e j).1 = if i = j then 1 else 0)
    (w : Fin d → ℝ) (i : Fin d) : B (∑ j, w j • (e j).1) (e i).1 = w i := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, he]; simp

private theorem linearMap_eq_zero_on_derived (f : N →ₗ[ℝ] ℝ) (hbr : ∀ a b : N, f ⁅a, b⁆ = 0)
    {X : N} (hX : X ∈ der1 N) : f X = 0 :=
  (by rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]; rintro _ ⟨a, b,
    rfl⟩; exact hbr a b :
    (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ≤ LinearMap.ker f) hX

private theorem mem_sup_of_isCompl {V : Type*} [AddCommGroup V] [Module ℝ V]
    {U W : Submodule ℝ V} (h : IsCompl U W) (x : V) : ∃ u ∈ U, ∃ w ∈ W, u + w = x :=
  Submodule.mem_sup.mp (by rw [h.sup_eq_top]; trivial)

/-- Algebraic Zariski density for pairs of linear maps into a dual space. -/
private theorem eq_zero_forall_of_eq_zero_on_li {E W : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup W] [Module ℝ W] (F₁ F₂ : E →ₗ[ℝ] Module.Dual ℝ W)
    {e₀ : E} (he₀ : LinearIndependent ℝ ![F₁ e₀, F₂ e₀]) {y : W}
    (hy : ∀ e : E, LinearIndependent ℝ ![F₁ e, F₂ e] → F₁ e y = 0 ∧ F₂ e y = 0)
    (e : E) : F₁ e y = 0 ∧ F₂ e y = 0 := by
  have hdet_ex : ∃ u₁ u₂ : W, F₁ e₀ u₁ * F₂ e₀ u₂ - F₁ e₀ u₂ * F₂ e₀ u₁ ≠ 0 := by
    by_contra hall; push Not at hall
    obtain ⟨u₁, hu₁⟩ := exists_apply_ne_zero (by simpa using he₀.ne_zero 0 : F₁ e₀ ≠ 0)
    have hcomb : (F₂ e₀ u₁) • F₁ e₀ + (-F₁ e₀ u₁) • F₂ e₀ = 0 := by
      ext u₂; simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply]; linarith [hall u₁ u₂]
    exact hu₁ (neg_eq_zero.mp ((linearIndependent_pair_iff (F₁ e₀) (F₂ e₀)).mp he₀ _ _ hcomb).2)
  obtain ⟨u₁, u₂, hp⟩ := hdet_ex
  let p : ℝ := F₁ e₀ u₁ * F₂ e₀ u₂ - F₁ e₀ u₂ * F₂ e₀ u₁
  let q : ℝ := F₁ e u₁ * F₂ e₀ u₂ + F₁ e₀ u₁ * F₂ e u₂ -
    F₁ e u₂ * F₂ e₀ u₁ - F₁ e₀ u₂ * F₂ e u₁
  let r : ℝ := F₁ e u₁ * F₂ e u₂ - F₁ e u₂ * F₂ e u₁
  have hli_of_t (t : ℝ) (ht : p * t ^ 2 + q * t + r ≠ 0) :
      LinearIndependent ℝ ![F₁ (e + t • e₀), F₂ (e + t • e₀)] := by
    rw [linearIndependent_pair_iff]; intro c₁ c₂ hcomb
    have h1 := LinearMap.congr_fun hcomb u₁; have h2 := LinearMap.congr_fun hcomb u₂
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] at h1 h2
    have hdet : F₁ (e + t • e₀) u₁ * F₂ (e + t • e₀) u₂ -
        F₁ (e + t • e₀) u₂ * F₂ (e + t • e₀) u₁ = p * t ^ 2 + q * t + r := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        p, q, r]; ring
    have hc₁ : c₁ * (p * t ^ 2 + q * t + r) = 0 := by
      rw [← hdet]; linear_combination F₂ (e + t • e₀) u₂ * h1 - F₂ (e + t • e₀) u₁ * h2
    have hc₂ : c₂ * (p * t ^ 2 + q * t + r) = 0 := by
      rw [← hdet]; linear_combination F₁ (e + t • e₀) u₁ * h2 - F₁ (e + t • e₀) u₂ * h1
    exact ⟨(mul_eq_zero.mp hc₁).resolve_right ht, (mul_eq_zero.mp hc₂).resolve_right ht⟩
  refine ⟨quad_zero_of_eq_zero_of_ne_zero (a := 0) (b := F₁ e₀ y) (c := F₁ e y)
      (p := p) (q := q) (r := r) (Or.inl hp) fun t ht ↦ ?_,
    quad_zero_of_eq_zero_of_ne_zero (a := 0) (b := F₂ e₀ y) (c := F₂ e y)
      (p := p) (q := q) (r := r) (Or.inl hp) fun t ht ↦ ?_⟩
  · have h0 := (hy (e + t • e₀) (hli_of_t t ht)).1
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h0
    linarith
  · have h0 := (hy (e + t • e₀) (hli_of_t t ht)).2
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h0
    linarith

private def mkOmega (B : BilinForm ℝ N) (z : N) : BilinForm ℝ (vSub B) :=
  LinearMap.mk₂ ℝ (fun Y₁ Y₂ ↦ B ⁅Y₁.1, Y₂.1⁆ z)
    (fun _ _ _ ↦ by simp [add_lie]) (fun _ _ _ ↦ by simp [smul_lie])
    (fun _ _ _ ↦ by simp [lie_add]) (fun _ _ _ ↦ by simp [lie_smul])

private theorem mkOmega_apply (B : BilinForm ℝ N) (z : N) (Y₁ Y₂ : vSub B) :
    mkOmega B z Y₁ Y₂ = B ⁅Y₁.1, Y₂.1⁆ z := rfl

private theorem mkOmega_isAlt (B : BilinForm ℝ N) (z : N) : (mkOmega B z).IsAlt :=
  fun _ ↦ by simp [mkOmega_apply]

/-- Internal bundle of Case (iii) Witt-basis and action equations used only by private helpers. -/
private structure Case3Ctx (B : BilinForm ℝ N) where
  e₁ : der1 N
  e₂ : der1 N
  em₁ : der1 N
  em : der1 N
  d : ℕ
  eMid : Fin d → der1 N
  h11 : B e₁.1 e₁.1 = 0
  h22 : B e₂.1 e₂.1 = 0
  hm11 : B em₁.1 em₁.1 = 0
  hmm : B em.1 em.1 = 0
  h12 : B e₁.1 e₂.1 = 0
  h1m : B e₁.1 em.1 = 0
  h2m1 : B e₂.1 em₁.1 = 0
  hm1m : B em₁.1 em.1 = 0
  h1m1 : B e₁.1 em₁.1 = 1
  h2m : B e₂.1 em.1 = 1
  hMidOrth : ∀ i, B e₁.1 (eMid i).1 = 0 ∧ B e₂.1 (eMid i).1 = 0 ∧
    B em₁.1 (eMid i).1 = 0 ∧ B em.1 (eMid i).1 = 0
  hMidON : ∀ i j, B (eMid i).1 (eMid j).1 = if i = j then 1 else 0
  hSpan : Submodule.span ℝ ({e₁, e₂, em₁, em} ∪ Set.range eMid) = ⊤
  β : Module.Dual ℝ (vSub B)
  U : vSub B →ₗ[ℝ] (Fin d → ℝ)
  V : vSub B →ₗ[ℝ] (Fin d → ℝ)
  hAct0 : ∀ Y : vSub B,
    ⁅Y.1, e₁.1⁆ = (∑ i, U Y i • (eMid i).1) + (-β Y) • em.1 ∧
    ⁅Y.1, e₂.1⁆ = (∑ i, V Y i • (eMid i).1) + β Y • em₁.1 ∧
    (∀ i, ⁅Y.1, (eMid i).1⁆ = (-U Y i) • em₁.1 + (-V Y i) • em.1) ∧
    ⁅Y.1, em₁.1⁆ = 0 ∧ ⁅Y.1, em.1⁆ = 0
  hUV : ∀ Y₁ Y₂ : vSub B, ∑ i, U Y₁ i * V Y₂ i = ∑ i, U Y₂ i * V Y₁ i
  hNonprop : ∀ c₁ c₂ : ℝ, c₁ • U + c₂ • V = 0 → c₁ = 0 ∧ c₂ = 0

private theorem Case3Ctx.witt_expand {B : BilinForm ℝ N} (hSymm : B.IsSymm) (C : Case3Ctx B)
    (X : der1 N) :
    X.1 = B X.1 C.em₁.1 • C.e₁.1 + B X.1 C.em.1 • C.e₂.1 +
      (∑ i, B X.1 (C.eMid i).1 • (C.eMid i).1) +
      B X.1 C.e₁.1 • C.em₁.1 + B X.1 C.e₂.1 • C.em.1 := by
  let S : Submodule ℝ (der1 N) :=
    { carrier := {X : der1 N | X.1 = B X.1 C.em₁.1 • C.e₁.1 + B X.1 C.em.1 • C.e₂.1 +
        (∑ i, B X.1 (C.eMid i).1 • (C.eMid i).1) +
        B X.1 C.e₁.1 • C.em₁.1 + B X.1 C.e₂.1 • C.em.1}
      add_mem' := fun {X Y} hX hY ↦ by
        change (X + Y).1 = _; simp only [Submodule.coe_add, map_add, LinearMap.add_apply, add_smul,
          Finset.sum_add_distrib]
        conv_lhs => rw [hX, hY]
        module
      zero_mem' := by change (0 : N) = _; simp
      smul_mem' := fun r X hX ↦ by
        change (r • X).1 = _; simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply,
          smul_eq_mul, mul_smul, ← Finset.smul_sum]
        conv_lhs => rw [hX]
        module }
  have hmo1 (i) := (C.hMidOrth i).1; have hmo2 (i) := (C.hMidOrth i).2.1
  have hmomp (i) := (C.hMidOrth i).2.2.1; have hmom (i) := (C.hMidOrth i).2.2.2
  have hSymm_eq (a b : N) : B a b = B b a := hSymm.eq a b
  exact forall_of_witt_span C.hSpan S
    (by change C.e₁.1 = _; simp [C.h11, C.h12, C.h1m, C.h1m1, hmo1])
    (by change C.e₂.1 = _; simp [C.h22, hSymm_eq C.e₂.1 C.e₁.1, C.h12, C.h2m1, C.h2m, hmo2])
    (by change C.em₁.1 = _; simp [C.hm11, hSymm_eq C.em₁.1 C.e₁.1, hSymm_eq C.em₁.1 C.e₂.1,
          C.h1m1, C.h2m1, C.hm1m, hmomp])
    (by change C.em.1 = _; simp [C.hmm, hSymm_eq C.em.1 C.e₁.1, hSymm_eq C.em.1 C.e₂.1,
          hSymm_eq C.em.1 C.em₁.1, C.h1m, C.h2m, C.hm1m, hmom])
    (fun i ↦ by
      change (C.eMid i).1 = _
      simp [hSymm_eq (C.eMid i).1 C.e₁.1, hSymm_eq (C.eMid i).1 C.e₂.1,
        hSymm_eq (C.eMid i).1 C.em₁.1, hSymm_eq (C.eMid i).1 C.em.1,
        hmo1, hmo2, hmomp, hmom, C.hMidON]) X

private theorem Case3Ctx.triple_bracket_mid_coord {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    (C : Case3Ctx B) (Y₁ Y₂ Y₃ : vSub B) (i : Fin C.d) :
    B ⁅Y₃.1, ⁅Y₁.1, Y₂.1⁆⁆ (C.eMid i).1 =
      mkOmega B C.em₁.1 Y₁ Y₂ * C.U Y₃ i + mkOmega B C.em.1 Y₁ Y₂ * C.V Y₃ i := by
  have hexp := C.witt_expand hSymm ⟨⁅Y₁.1, Y₂.1⁆, lie_mem_derived_one Y₁.1 Y₂.1⟩
  change ⁅Y₁.1, Y₂.1⁆ = B ⁅Y₁.1, Y₂.1⁆ C.em₁.1 • C.e₁.1 + B ⁅Y₁.1, Y₂.1⁆ C.em.1 • C.e₂.1 +
    (∑ j, B ⁅Y₁.1, Y₂.1⁆ (C.eMid j).1 • (C.eMid j).1) +
    B ⁅Y₁.1, Y₂.1⁆ C.e₁.1 • C.em₁.1 + B ⁅Y₁.1, Y₂.1⁆ C.e₂.1 • C.em.1 at hexp
  obtain ⟨h1, h2, hmid, hm1, hm⟩ := C.hAct0 Y₃
  have hmomp (j) := (C.hMidOrth j).2.2.1; have hmom (j) := (C.hMidOrth j).2.2.2
  conv_lhs => rw [hexp]
  simp only [lie_add, lie_smul, lie_sum, h1, h2, hmid, hm1, hm, smul_zero, add_zero]
  have hsum0 : B (∑ j, B ⁅Y₁.1, Y₂.1⁆ (C.eMid j).1 •
      ((-C.U Y₃ j) • C.em₁.1 + (-C.V Y₃ j) • C.em.1)) (C.eMid i).1 = 0 := by
    simp only [map_sum, map_smul, map_add, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.add_apply, hmomp, hmom, smul_zero, add_zero, Finset.sum_const_zero]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hsum0, add_zero, sum_orthonormal_apply C.hMidON, hmomp, hmom, mul_zero]; rfl

private theorem Case3Ctx.jacobi_coord {B : BilinForm ℝ N} (hSymm : B.IsSymm) (C : Case3Ctx B)
    (Y₁ Y₂ Y₃ : vSub B) (i : Fin C.d) :
    (mkOmega B C.em₁.1 Y₁ Y₂ * C.U Y₃ i + mkOmega B C.em₁.1 Y₂ Y₃ * C.U Y₁ i +
        mkOmega B C.em₁.1 Y₃ Y₁ * C.U Y₂ i) +
      (mkOmega B C.em.1 Y₁ Y₂ * C.V Y₃ i + mkOmega B C.em.1 Y₂ Y₃ * C.V Y₁ i +
        mkOmega B C.em.1 Y₃ Y₁ * C.V Y₂ i) = 0 := by
  have hjac := congrArg (fun z ↦ B z (C.eMid i).1) (jacobi_cyclic Y₁.1 Y₂.1 Y₃.1)
  simp only [map_add, map_zero, LinearMap.add_apply, LinearMap.zero_apply] at hjac
  rw [C.triple_bracket_mid_coord hSymm Y₁ Y₂ Y₃ i, C.triple_bracket_mid_coord hSymm Y₂ Y₃ Y₁ i,
    C.triple_bracket_mid_coord hSymm Y₃ Y₁ Y₂ i] at hjac
  linarith

private theorem Case3Ctx.omega_linearIndependent [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) (hTL : IsTransLorentzMetric (B.restrict (der1 N)))
    (hdim : 4 ≤ Module.finrank ℝ (der1 N)) (C : Case3Ctx B) :
    LinearIndependent ℝ ![mkOmega B C.em₁.1, mkOmega B C.em.1] := by
  have hnd' := (isTransLorentzMetric_iff.mp hTL).2.1
  have hab := lemma_tlrn'_abelian hSymm hh hGO hTL hdim
  have hcompl := B.isCompl_orthogonal_of_restrict_nondegenerate hSymm.isRefl hnd'
  refine (linearIndependent_pair_iff (mkOmega B C.em₁.1)
    (mkOmega B C.em.1)).mpr fun c₁ c₂ hcomb ↦ ?_
  let f : N →ₗ[ℝ] ℝ := B.flip (c₁ • C.em₁.1 + c₂ • C.em.1)
  have hfv (Y : vSub B) (X : der1 N) : f ⁅Y.1, X.1⁆ = 0 := by
    have hfz (w : N) : f w = c₁ * B w C.em₁.1 + c₂ * B w C.em.1 := by
      change B w (c₁ • C.em₁.1 + c₂ • C.em.1) = _; simp [map_add, map_smul]
    have hmo1 (i) : B (C.eMid i).1 C.em₁.1 = 0 := by rw [hSymm.eq]; exact (C.hMidOrth i).2.2.1
    have hmom (i) : B (C.eMid i).1 C.em.1 = 0 := by rw [hSymm.eq]; exact (C.hMidOrth i).2.2.2
    have hm1m' : B C.em.1 C.em₁.1 = 0 := by rw [hSymm.eq]; exact C.hm1m
    obtain ⟨h1, h2, hmid, hm1, hm⟩ := C.hAct0 Y
    exact lie_mem_of_witt_span C.hSpan Y.1 (LinearMap.ker f)
      (by change f ⁅Y.1, C.e₁.1⁆ = 0; rw [hfz, h1]
          simp [map_add, map_sum, map_smul, hmo1, hmom, hm1m', C.hmm])
      (by change f ⁅Y.1, C.e₂.1⁆ = 0; rw [hfz, h2]
          simp [map_add, map_sum, map_smul, hmo1, hmom, C.hm11, C.hm1m])
      (by change f ⁅Y.1, C.em₁.1⁆ = 0; rw [hm1, map_zero])
      (by change f ⁅Y.1, C.em.1⁆ = 0; rw [hm, map_zero])
      (fun i ↦ by change f ⁅Y.1, (C.eMid i).1⁆ = 0; rw [hfz, hmid i]
                  simp [map_add, map_smul, C.hm11, C.hmm, C.hm1m, hm1m']) X
  have hfbr (a b : N) : f ⁅a, b⁆ = 0 := by
    obtain ⟨a', ha', av, hav, rfl⟩ := mem_sup_of_isCompl hcompl a
    obtain ⟨b', hb', bv, hbv, rfl⟩ := mem_sup_of_isCompl hcompl b
    simp only [add_lie, lie_add, map_add]
    have h1 : ⁅a', b'⁆ = 0 := hab a' ha' b' hb'
    have h2 : f ⁅a', bv⁆ = 0 := by rw [← lie_skew, map_neg, hfv ⟨bv, hbv⟩ ⟨a', ha'⟩, neg_zero]
    have h3 : f ⁅av, b'⁆ = 0 := hfv ⟨av, hav⟩ ⟨b', hb'⟩
    have h4 : f ⁅av, bv⁆ = 0 := by
      have h0 := LinearMap.congr_fun (LinearMap.congr_fun hcomb ⟨av, hav⟩) ⟨bv, hbv⟩
      change c₁ * B ⁅av, bv⁆ C.em₁.1 + c₂ * B ⁅av, bv⁆ C.em.1 = 0 at h0
      change B ⁅av, bv⁆ (c₁ • C.em₁.1 + c₂ • C.em.1) = 0; simpa [map_add, map_smul] using h0
    rw [h1, map_zero, h2, h3, h4]; ring
  have he1 := linearMap_eq_zero_on_derived f hfbr C.e₁.2
  have he2 := linearMap_eq_zero_on_derived f hfbr C.e₂.2
  change B C.e₁.1 (c₁ • C.em₁.1 + c₂ • C.em.1) = 0 at he1
  change B C.e₂.1 (c₁ • C.em₁.1 + c₂ • C.em.1) = 0 at he2
  simp only [map_add, map_smul, smul_eq_mul, C.h1m1, C.h1m, C.h2m1, C.h2m] at he1 he2
  exact ⟨by linarith, by linarith⟩

end Helpers

/-! ### Section 2: Lemma `l:case3gen` (a)–(d) -/

section Case3Gen

variable {N : Type*} [LieRing N] [LieAlgebra ℝ N]

/-- Generic rank-two property of $(U, V)$ in Case (iii): there exists $Y \in V$ for which
$U(Y)$ and $V(Y)$ are linearly independent. -/
theorem lemma_case3gen_a {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    {U U' : V →ₗ[ℝ] (Fin d → ℝ)}
    (hUV : ∀ Y₁ Y₂ : V, ∑ i, U Y₁ i * U' Y₂ i = ∑ i, U Y₂ i * U' Y₁ i)
    (hNonprop : ∀ c₁ c₂ : ℝ, c₁ • U + c₂ • U' = 0 → c₁ = 0 ∧ c₂ = 0) :
    ∃ Y : V, LinearIndependent ℝ ![U Y, U' Y] := by
  by_contra hall; push Not at hall
  have hdep : ∀ Y : V, ∃ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ c₁ • U Y + c₂ • U' Y = 0 := fun Y ↦ by
    have h := hall Y; rw [linearIndependent_pair_iff] at h; push Not at h
    rcases h with ⟨c₁, c₂, hcomb, hne⟩
    exact ⟨c₁, c₂, if hc₁ : c₁ = 0 then Or.inr (hne hc₁) else Or.inl hc₁, hcomb⟩
  rcases linearMap_rank_le_one_pencil U U' hdep with ⟨c₁, c₂, hne, hcomb⟩ | ⟨w, hw, μ₁, μ₂, hU, hV⟩
  · have h0 := hNonprop c₁ c₂ hcomb; rcases hne with h1 | h2 <;> [exact h1 h0.1; exact h2 h0.2]
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, w i₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hw (funext h0)
    have hSpos : 0 < ∑ i : Fin d, w i * w i :=
      Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (w i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have hμ_symm (Y₁ Y₂ : V) : μ₁ Y₁ * μ₂ Y₂ = μ₁ Y₂ * μ₂ Y₁ := by
      have h1 := hUV Y₁ Y₂; simp only [hU, hV, Pi.smul_apply, smul_eq_mul] at h1
      have hL : (∑ i, μ₁ Y₁ * w i * (μ₂ Y₂ * w i)) = (μ₁ Y₁ * μ₂ Y₂) * ∑ i, w i * w i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hR : (∑ i, μ₁ Y₂ * w i * (μ₂ Y₁ * w i)) = (μ₁ Y₂ * μ₂ Y₁) * ∑ i, w i * w i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hL, hR] at h1; exact mul_right_cancel₀ hSpos.ne' h1
    have hμ₁_ne : μ₁ ≠ 0 := fun h0 ↦ by
      have hU0 : U = 0 := LinearMap.ext fun Y ↦ by rw [hU Y, h0]; simp
      exact one_ne_zero (hNonprop 1 0 (by simp [hU0])).1
    obtain ⟨Y₀, hY₀⟩ := exists_apply_ne_zero hμ₁_ne
    have hcomb : (μ₂ Y₀) • U + (-μ₁ Y₀) • U' = 0 := LinearMap.ext fun Y ↦ by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, hU, hV,
        smul_smul, ← add_smul]
      rw [show μ₂ Y₀ * μ₁ Y + -(μ₁ Y₀) * μ₂ Y = 0 by linarith [hμ_symm Y₀ Y], zero_smul]
    exact hY₀ (neg_eq_zero.mp (hNonprop _ _ hcomb).2)

/-- In Case (iii), the $2$-dimensional isotropic subspace $\mathrm{span}(e_{m-1}, e_m)$ is
$\mathrm{ad}_{\mathfrak{g}}(\mathfrak{h})$-invariant. -/
theorem lemma_case3gen_b {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    {e₁ e₂ em₁ em : (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)} {d : ℕ}
    {eMid : Fin d → (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)}
    (hm11 : B em₁.1 em₁.1 = 0) (hmm : B em.1 em.1 = 0) (hm1m : B em₁.1 em.1 = 0)
    (hMidOrth : ∀ i, B e₁.1 (eMid i).1 = 0 ∧ B e₂.1 (eMid i).1 = 0 ∧
      B em₁.1 (eMid i).1 = 0 ∧ B em.1 (eMid i).1 = 0)
    (hMidON : ∀ i j, B (eMid i).1 (eMid j).1 = if i = j then 1 else 0)
    (hSpan : Submodule.span ℝ ({e₁, e₂, em₁, em} ∪ Set.range eMid) = ⊤)
    {β : Module.Dual ℝ (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))}
    {U V : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) →ₗ[ℝ] (Fin d → ℝ)}
    (hAct0 : ∀ Y : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      ⁅Y.1, e₁.1⁆ = (∑ i, U Y i • (eMid i).1) + (-β Y) • em.1 ∧
      ⁅Y.1, e₂.1⁆ = (∑ i, V Y i • (eMid i).1) + β Y • em₁.1 ∧
      (∀ i, ⁅Y.1, (eMid i).1⁆ = (-U Y i) • em₁.1 + (-V Y i) • em.1) ∧
      ⁅Y.1, em₁.1⁆ = 0 ∧ ⁅Y.1, em.1⁆ = 0)
    (hUV : ∀ Y₁ Y₂ : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      ∑ i, U Y₁ i * V Y₂ i = ∑ i, U Y₂ i * V Y₁ i)
    (hNonprop : ∀ c₁ c₂ : ℝ, c₁ • U + c₂ • V = 0 → c₁ = 0 ∧ c₂ = 0) :
    IsAdInvariant h (Submodule.span ℝ ({em₁.1, em.1} : Set N)) := by
  let W : Submodule ℝ N := bracketSubmodule (vSub B) (der1 N)
  let M : Submodule ℝ N := Submodule.span ℝ (Set.range (fun i ↦ (eMid i).1) ∪ {em₁.1, em.1})
  have hW_inv := isAdInvariant_bracket (isAdInvariant_c_subspaces hh).1
    (isAdInvariant_derivedSeries_one h)
  have hWinv : IsAdInvariant h (W ⊓ B.orthogonal W) :=
    isAdInvariant_inf hW_inv (isAdInvariant_orthogonal hh hW_inv)
  have hWleM : W ≤ M := by
    dsimp only [W]; rw [bracketSubmodule_def, Submodule.span_le]; rintro _ ⟨Y, hY, Z, hZ, rfl⟩
    have hmemMid (i) : (eMid i).1 ∈ M := Submodule.subset_span (Or.inl ⟨i, rfl⟩)
    have hmemm1 : em₁.1 ∈ M := Submodule.subset_span (Or.inr (Set.mem_insert _ _))
    have hmemm : em.1 ∈ M := Submodule.subset_span (Or.inr (Set.mem_insert_of_mem _ rfl))
    obtain ⟨h1, h2, hmid, hm1, hm⟩ := hAct0 ⟨Y, hY⟩
    exact lie_mem_of_witt_span hSpan Y M
      (by rw [h1]; exact M.add_mem (M.sum_mem fun i _ ↦ M.smul_mem _ (hmemMid i))
            (M.smul_mem _ hmemm))
      (by rw [h2]; exact M.add_mem (M.sum_mem fun i _ ↦ M.smul_mem _ (hmemMid i))
            (M.smul_mem _ hmemm1))
      (by rw [hm1]; exact M.zero_mem) (by rw [hm]; exact M.zero_mem)
      (fun i ↦ by rw [hmid i]; exact M.add_mem (M.smul_mem _ hmemm1) (M.smul_mem _ hmemm)) ⟨Z, hZ⟩
  obtain ⟨Y₀, hY₀⟩ := lemma_case3gen_a hUV hNonprop
  let u := U Y₀; let v₀ := V Y₀
  let a : ℝ := ∑ i, u i * u i; let b : ℝ := ∑ i, u i * v₀ i; let c : ℝ := ∑ i, v₀ i * v₀ i
  have hGram_ne : a * c - b ^ 2 ≠ 0 := by
    intro h0
    have hsq : ∑ i, (c * u i - b * v₀ i) ^ 2 = c * (a * c - b ^ 2) := by
      have hexp (i) : (c * u i - b * v₀ i) ^ 2 =
          c ^ 2 * (u i * u i) - 2 * c * b * (u i * v₀ i) + b ^ 2 * (v₀ i * v₀ i) := by ring
      simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change c ^ 2 * a - 2 * c * b * b + b ^ 2 * c = c * (a * c - b ^ 2); ring
    rw [h0, mul_zero] at hsq
    have hterm (i) : c * u i - b * v₀ i = 0 :=
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq i
        (Finset.mem_univ i))
    have hc0 : c = 0 := ((linearIndependent_pair_iff u v₀).mp hY₀ c (-b) (funext fun i ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linarith [hterm i])).1
    exact hY₀.ne_zero 1 (funext fun i ↦ mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp hc0 i (Finset.mem_univ i)))
  have hlin_comb (x : Fin d → ℝ) :
      (-(∑ i, x i * u i)) • em₁.1 + (-(∑ i, x i * v₀ i)) • em.1 ∈ W := by
    have hmem : ∑ i, x i • ⁅Y₀.1, (eMid i).1⁆ ∈ W := W.sum_mem fun i _ ↦ W.smul_mem (x i) <| by
      dsimp only [W]; rw [bracketSubmodule_def]
      exact Submodule.subset_span ⟨Y₀.1, Y₀.2, (eMid i).1, (eMid i).2, rfl⟩
    have heq : (∑ i, x i • ⁅Y₀.1, (eMid i).1⁆) =
        (-(∑ i, x i * u i)) • em₁.1 + (-(∑ i, x i * v₀ i)) • em.1 := by
      simp_rw [(hAct0 Y₀).2.2.1, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
      simp only [mul_neg, Finset.sum_neg_distrib]; rfl
    rwa [heq] at hmem
  have hdot_lin (α γ : ℝ) :
      (∑ i, (α * u i + γ * v₀ i) * u i) = α * a + γ * b ∧
      (∑ i, (α * u i + γ * v₀ i) * v₀ i) = α * b + γ * c := by
    refine ⟨?_, ?_⟩
    · have hexp (i) : (α * u i + γ * v₀ i) * u i = α * (u i * u i) + γ * (u i * v₀ i) := by ring
      simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    · have hexp (i) : (α * u i + γ * v₀ i) * v₀ i = α * (u i * v₀ i) + γ * (v₀ i * v₀ i) := by ring
      simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  let D : ℝ := a * c - b ^ 2; have hD : D ≠ 0 := hGram_ne
  have hem₁W : em₁.1 ∈ W := by
    have hx := hlin_comb (fun i ↦ (-c / D) * u i + (b / D) * v₀ i)
    have hd := hdot_lin (-c / D) (b / D); rw [hd.1, hd.2] at hx
    have h1 : -(-c / D * a + b / D * b) = 1 := by field_simp [hD]; dsimp only [D]; ring
    have h2 : -(-c / D * b + b / D * c) = 0 := by field_simp [hD]; ring
    simpa [h1, h2] using hx
  have hemW : em.1 ∈ W := by
    have hx := hlin_comb (fun i ↦ (b / D) * u i + (-a / D) * v₀ i)
    have hd := hdot_lin (b / D) (-a / D); rw [hd.1, hd.2] at hx
    have h1 : -(b / D * a + -a / D * b) = 0 := by field_simp [hD]; ring
    have h2 : -(b / D * b + -a / D * c) = 1 := by field_simp [hD]; dsimp only [D]; ring
    simpa [h1, h2] using hx
  have hMorth (z : N) (hz : z ∈ M) : B z em₁.1 = 0 ∧ B z em.1 = 0 :=
    (by rw [Submodule.span_le]; rintro _ (⟨i, rfl⟩ | rfl | rfl)
        · exact ⟨by change B (eMid i).1 em₁.1 = 0; rw [hSymm.eq]; exact (hMidOrth i).2.2.1,
            by change B (eMid i).1 em.1 = 0; rw [hSymm.eq]; exact (hMidOrth i).2.2.2⟩
        · exact ⟨hm11, hm1m⟩
        · exact ⟨by change B em.1 em₁.1 = 0; rw [hSymm.eq]; exact hm1m, hmm⟩ :
      M ≤ LinearMap.ker (B.flip em₁.1) ⊓ LinearMap.ker (B.flip em.1)) hz
  have hrad_eq : W ⊓ B.orthogonal W = Submodule.span ℝ ({em₁.1, em.1} : Set N) := by
    apply le_antisymm
    · intro z ⟨hzW, hzO⟩
      have hzM : z ∈ Submodule.span ℝ (Set.range (fun i ↦ (eMid i).1)) ⊔
          Submodule.span ℝ ({em₁.1, em.1} : Set N) := by
        simpa only [M, Submodule.span_union] using hWleM hzW
      rcases Submodule.mem_sup.mp hzM with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
      rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hz₁ with ⟨w, rfl⟩
      have hwsum : (w.sum fun i a ↦ a • (eMid i).1) = ∑ i, w i • (eMid i).1 :=
        Finsupp.sum_fintype w (fun i a ↦ a • (eMid i).1) (fun _ ↦ zero_smul _ _)
      rw [hwsum] at hzW hzO ⊢
      rcases Submodule.mem_span_pair.mp hz₂ with ⟨r₁, r₂, rfl⟩
      have hBzz : B ((∑ i, w i • (eMid i).1) + (r₁ • em₁.1 + r₂ • em.1))
          ((∑ i, w i • (eMid i).1) + (r₁ • em₁.1 + r₂ • em.1)) = 0 :=
        (B.mem_orthogonal_iff.mp hzO) _ hzW
      have hmo1 (i) : B (eMid i).1 em₁.1 = 0 := by rw [hSymm.eq]; exact (hMidOrth i).2.2.1
      have hmom (i) : B (eMid i).1 em.1 = 0 := by rw [hSymm.eq]; exact (hMidOrth i).2.2.2
      have hsum1 : B (∑ i, w i • (eMid i).1) em₁.1 = 0 := by simp [map_sum, map_smul, hmo1]
      have hsumm : B (∑ i, w i • (eMid i).1) em.1 = 0 := by simp [map_sum, map_smul, hmom]
      have hsum_sq : B (∑ i, w i • (eMid i).1) (∑ j, w j • (eMid j).1) = ∑ i, w i ^ 2 := by
        rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [map_smul, smul_eq_mul, sum_orthonormal_apply hMidON, sq]
      have hnorm : B ((∑ i, w i • (eMid i).1) + (r₁ • em₁.1 + r₂ • em.1))
          ((∑ i, w i • (eMid i).1) + (r₁ • em₁.1 + r₂ • em.1)) = ∑ i, w i ^ 2 := by
        have h1s : B em₁.1 (∑ i, w i • (eMid i).1) = 0 := by rw [hSymm.eq]; exact hsum1
        have hms : B em.1 (∑ i, w i • (eMid i).1) = 0 := by rw [hSymm.eq]; exact hsumm
        have hm1m' : B em.1 em₁.1 = 0 := by rw [hSymm.eq]; exact hm1m
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hsum1, hsumm, h1s, hms, hm11, hmm, hm1m, hm1m', hsum_sq]; ring
      rw [hnorm] at hBzz
      have hw0 (i) : w i = 0 := sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hBzz i (Finset.mem_univ i))
      simp only [hw0, zero_smul, Finset.sum_const_zero, zero_add]
      exact Submodule.mem_span_pair.mpr ⟨r₁, r₂, rfl⟩
    · rw [Submodule.span_le]; rintro _ (rfl | rfl)
      · exact ⟨hem₁W, B.mem_orthogonal_iff.mpr fun z hz ↦ (hMorth z (hWleM hz)).1⟩
      · exact ⟨hemW, B.mem_orthogonal_iff.mpr fun z hz ↦ (hMorth z (hWleM hz)).2⟩
  rwa [hrad_eq] at hWinv

/-- In Case (iii), the centraliser of $\mathfrak{n}'$ in $\mathfrak{v}$ coincides with
$\ker U \cap \ker V$, and there exists $Y \in \mathfrak{c}^\perp$ with $U(Y)$ and $V(Y)$ linearly
independent. -/
theorem lemma_case3gen_c [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    (hnd' : (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)).Nondegenerate)
    (hdef : IsDefinite
      (B.restrict (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))))
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h)
    {e₁ e₂ em₁ em : (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)} {d : ℕ}
    {eMid : Fin d → (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)}
    (hm11 : B em₁.1 em₁.1 = 0) (hmm : B em.1 em.1 = 0) (hm1m : B em₁.1 em.1 = 0)
    (h2m : B e₂.1 em.1 = 1)
    (hMidOrth : ∀ i, B e₁.1 (eMid i).1 = 0 ∧ B e₂.1 (eMid i).1 = 0 ∧
      B em₁.1 (eMid i).1 = 0 ∧ B em.1 (eMid i).1 = 0)
    (hMidON : ∀ i j, B (eMid i).1 (eMid j).1 = if i = j then 1 else 0)
    (hSpan : Submodule.span ℝ ({e₁, e₂, em₁, em} ∪ Set.range eMid) = ⊤)
    {β : Module.Dual ℝ (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))}
    {U V : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) →ₗ[ℝ] (Fin d → ℝ)}
    (hAct0 : ∀ Y : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      ⁅Y.1, e₁.1⁆ = (∑ i, U Y i • (eMid i).1) + (-β Y) • em.1 ∧
      ⁅Y.1, e₂.1⁆ = (∑ i, V Y i • (eMid i).1) + β Y • em₁.1 ∧
      (∀ i, ⁅Y.1, (eMid i).1⁆ = (-U Y i) • em₁.1 + (-V Y i) • em.1) ∧
      ⁅Y.1, em₁.1⁆ = 0 ∧ ⁅Y.1, em.1⁆ = 0)
    (hUV : ∀ Y₁ Y₂ : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      ∑ i, U Y₁ i * V Y₂ i = ∑ i, U Y₂ i * V Y₁ i)
    (hNonprop : ∀ c₁ c₂ : ℝ, c₁ • U + c₂ • V = 0 → c₁ = 0 ∧ c₂ = 0) :
    (∀ Y : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      Y.1 ∈ B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
        transporter (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊥ ↔
        U Y = 0 ∧ V Y = 0) ∧
    (∃ Y : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      Y.1 ∈ B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
        B.orthogonal (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
          transporter (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊥) ∧
      LinearIndependent ℝ ![U Y, V Y]) := by
  have hinv_em := lemma_case3gen_b hSymm hh hm11 hmm hm1m hMidOrth hMidON hSpan hAct0 hUV hNonprop
  have hmomp (i) := (hMidOrth i).2.2.1; have hmom (i) := (hMidOrth i).2.2.2
  have hc_iff (Y : vSub B) : Y.1 ∈ cSub B ↔ U Y = 0 ∧ V Y = 0 ∧ β Y = 0 := by
    obtain ⟨h1, h2, hmid, hm1, hm⟩ := hAct0 Y
    refine ⟨fun hYc ↦ ?_, fun ⟨hU0, hV0, hβ0⟩ ↦ ?_⟩
    · have hzero (Z : der1 N) : ⁅Y.1, Z.1⁆ = 0 :=
        (Submodule.mem_bot ℝ).mp ((mem_transporter_iff.mp hYc.2) Z.1 Z.2)
      have hU0 : U Y = 0 := funext fun i ↦ by
        have h := congrArg (fun z ↦ B z (eMid i).1) (hzero e₁)
        rw [h1, map_zero, LinearMap.zero_apply, map_add, LinearMap.add_apply, map_smul,
          LinearMap.smul_apply, smul_eq_mul, sum_orthonormal_apply hMidON, hmom, mul_zero,
          add_zero] at h; exact h
      have hV0 : V Y = 0 := funext fun i ↦ by
        have h := congrArg (fun z ↦ B z (eMid i).1) (hzero e₂)
        rw [h2, map_zero, LinearMap.zero_apply, map_add, LinearMap.add_apply, map_smul,
          LinearMap.smul_apply, smul_eq_mul, sum_orthonormal_apply hMidON, hmomp, mul_zero,
          add_zero] at h; exact h
      have hβ0 : β Y = 0 := by
        have h := congrArg (fun z ↦ B z e₂.1) (hzero e₁)
        rw [h1, hU0] at h
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, map_smul,
          LinearMap.smul_apply, smul_eq_mul, map_zero, LinearMap.zero_apply,
          hSymm.eq em.1 e₂.1, h2m] at h; linarith
      exact ⟨hU0, hV0, hβ0⟩
    · refine ⟨Y.2, mem_transporter_iff.mpr fun Z hZ ↦
        lie_mem_of_witt_span hSpan Y.1 ⊥
          (by rw [Submodule.mem_bot, h1, hU0, hβ0]; simp)
          (by rw [Submodule.mem_bot, h2, hV0, hβ0]; simp)
          (by rw [Submodule.mem_bot, hm1]) (by rw [Submodule.mem_bot, hm])
          (fun i ↦ by rw [Submodule.mem_bot, hmid i, hU0, hV0]; simp) ⟨Z, hZ⟩⟩
  have hcompl := isCompl_comap_inf_orthogonal hSymm hdef (inf_le_left : cSub B ≤ vSub B)
  have hUV_imp_β (Y : vSub B) (hU0 : U Y = 0) (hV0 : V Y = 0) : β Y = 0 := by
    by_contra hβ0
    let P : Submodule ℝ N := Submodule.span ℝ ({em₁.1, em.1} : Set N)
    let L : Submodule ℝ N := cPerpSub B ⊓ transporter (der1 N) P
    have hLinv : IsAdInvariant h L :=
      isAdInvariant_inf (isAdInvariant_c_subspaces hh).2.2
        (isAdInvariant_transporter (isAdInvariant_derivedSeries_one h) hinv_em)
    have hL_iff (X : vSub B) : X.1 ∈ transporter (der1 N) P ↔ U X = 0 ∧ V X = 0 := by
      obtain ⟨h1, h2, hmid, hm1, hm⟩ := hAct0 X
      refine ⟨fun hX ↦ ?_, fun ⟨hUX, hVX⟩ ↦ ?_⟩
      · rcases Submodule.mem_span_pair.mp ((mem_transporter_iff.mp hX) e₁.1 e₁.2) with ⟨r₁, r₂, hr⟩
        rcases Submodule.mem_span_pair.mp ((mem_transporter_iff.mp hX) e₂.1 e₂.2) with ⟨s₁, s₂, hs⟩
        refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
        · have h := congrArg (fun z ↦ B z (eMid i).1) (h1.symm.trans hr.symm)
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            sum_orthonormal_apply hMidON, hmomp, hmom] at h
          simp only [Pi.zero_apply]; linarith
        · have h := congrArg (fun z ↦ B z (eMid i).1) (h2.symm.trans hs.symm)
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            sum_orthonormal_apply hMidON, hmomp, hmom] at h
          simp only [Pi.zero_apply]; linarith
      · exact mem_transporter_iff.mpr fun Z hZ ↦
          lie_mem_of_witt_span hSpan X.1 P
            (by rw [h1, hUX]; simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
                exact Submodule.mem_span_pair.mpr ⟨0, -β X, by simp⟩)
            (by rw [h2, hVX]; simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
                exact Submodule.mem_span_pair.mpr ⟨β X, 0, by simp⟩)
            (by rw [hm1]; exact P.zero_mem) (by rw [hm]; exact P.zero_mem)
            (fun i ↦ by rw [hmid i, hUX, hVX]; simp [P.zero_mem]) ⟨Z, hZ⟩
    obtain ⟨Yc, hYc, Yp, hYp, hsum⟩ := mem_sup_of_isCompl hcompl Y
    have hYc' := (hc_iff Yc).mp hYc
    have hYpU : U Yp = 0 := by
      have := congrArg U hsum; rw [map_add, hYc'.1, zero_add] at this; rw [this, hU0]
    have hYpV : V Yp = 0 := by
      have := congrArg V hsum; rw [map_add, hYc'.2.1, zero_add] at this; rw [this, hV0]
    have hYpβ : β Yp ≠ 0 := by
      have := congrArg β hsum; rw [map_add, hYc'.2.2, zero_add] at this; rwa [this]
    have hYpL : Yp.1 ∈ L := ⟨hYp, (hL_iff Yp).mpr ⟨hYpU, hYpV⟩⟩
    have hYp0 : Yp.1 ≠ 0 := fun h0 ↦ hYpβ (by rw [show Yp = 0 from Subtype.ext h0, map_zero])
    let φ : L →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ β ⟨x.1, x.2.1.1⟩
        map_add' := fun x y ↦ map_add β ⟨x.1, x.2.1.1⟩ ⟨y.1, y.2.1.1⟩
        map_smul' := fun r x ↦ map_smul β r ⟨x.1, x.2.1.1⟩ }
    have hφ_inj : LinearMap.ker φ = ⊥ := by
      rw [eq_bot_iff]; intro ⟨x, hxL⟩ hxker
      have hxUV := (hL_iff ⟨x, hxL.1.1⟩).mp hxL.2
      have hxc : x ∈ cSub B := (hc_iff ⟨x, hxL.1.1⟩).mpr ⟨hxUV.1, hxUV.2, hxker⟩
      exact (Submodule.mem_bot ℝ).mpr (Subtype.ext (by_contra fun hx0 ↦
        hdef.apply_self_ne_zero (v := (⟨x, hxL.1.1⟩ : vSub B))
          (fun h ↦ hx0 (congrArg (fun z : vSub B ↦ z.1) h))
          ((B.mem_orthogonal_iff.mp hxL.1.2) x hxc)))
    have hLdim : Module.finrank ℝ L = 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      rw [hφ_inj, finrank_bot, add_zero] at hrn
      have hle : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
        simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range φ)
      have hpos : 0 < Module.finrank ℝ L :=
        Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨Yp.1, hYpL⟩,
          fun h ↦ hYp0 (congrArg Subtype.val h)⟩
      omega
    exact lemma_csperp_no_one_dim hSymm hnd' hdef hh hGO inf_le_left hLinv hLdim
  have hmain (Y : vSub B) : Y.1 ∈ cSub B ↔ U Y = 0 ∧ V Y = 0 :=
    ⟨fun hY ↦ ⟨((hc_iff Y).mp hY).1, ((hc_iff Y).mp hY).2.1⟩,
      fun ⟨hU0, hV0⟩ ↦ (hc_iff Y).mpr ⟨hU0, hV0, hUV_imp_β Y hU0 hV0⟩⟩
  refine ⟨hmain, ?_⟩
  obtain ⟨Y₀, hY₀⟩ := lemma_case3gen_a hUV hNonprop
  obtain ⟨Yc, hYc, Yp, hYp, hsum⟩ := mem_sup_of_isCompl hcompl Y₀
  have hYcUV := (hmain Yc).mp hYc
  have hUp : U Yp = U Y₀ := by have := congrArg U hsum; rwa [map_add, hYcUV.1, zero_add] at this
  have hVp : V Yp = V Y₀ := by have := congrArg V hsum; rwa [map_add, hYcUV.2, zero_add] at this
  exact ⟨Yp, hYp, by rwa [hUp, hVp]⟩

/-- In Case (iii), there exists $e \in \mathbb{R}^{m-4}$ such that the dual $1$-forms
$\xi_e(Y) = \langle U(Y), e \rangle$ and $\eta_e(Y) = \langle V(Y), e \rangle$ on $\mathfrak{v}$
are linearly independent. -/
theorem lemma_case3gen_d [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    (hnd' : (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)).Nondegenerate)
    (hdef : IsDefinite
      (B.restrict (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))))
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) {d : ℕ}
    {U V : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) →ₗ[ℝ] (Fin d → ℝ)}
    (hcEq : ∀ Y : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      Y.1 ∈ B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
        transporter (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊥ ↔
        U Y = 0 ∧ V Y = 0)
    (hExPerp : ∃ Y : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      Y.1 ∈ B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
        B.orthogonal (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
          transporter (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊥) ∧
      LinearIndependent ℝ ![U Y, V Y])
    (hNonprop : ∀ c₁ c₂ : ℝ, c₁ • U + c₂ • V = 0 → c₁ = 0 ∧ c₂ = 0) :
    ∃ e : Fin d → ℝ, LinearIndependent ℝ ![dualCoordMap U e, dualCoordMap V e] := by
  let ξ := dualCoordMap U; let η := dualCoordMap V
  by_contra hall; push Not at hall
  have hdep : ∀ e : Fin d → ℝ, ∃ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ c₁ • ξ e + c₂ • η e = 0 :=
    fun e ↦ by
      have h := hall e; rw [linearIndependent_pair_iff] at h; push Not at h
      rcases h with ⟨c₁, c₂, hcomb, hne⟩
      exact ⟨c₁, c₂, if hc₁ : c₁ = 0 then Or.inr (hne hc₁) else Or.inl hc₁, hcomb⟩
  rcases linearMap_rank_le_one_pencil ξ η hdep with ⟨c₁, c₂, hne, hcomb⟩ | ⟨w, hw, l₁, l₂, hξ, hη⟩
  · have hUV0 : c₁ • U + c₂ • V = 0 := LinearMap.ext fun Y ↦ funext fun i ↦ by
      simpa only [ξ, η, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, dualCoordMap_single] using
        LinearMap.congr_fun (LinearMap.congr_fun hcomb (Pi.single i 1)) Y
    have h0 := hNonprop c₁ c₂ hUV0; rcases hne with h1 | h2 <;> [exact h1 h0.1; exact h2 h0.2]
  · have hker_le : LinearMap.ker w ≤ (cSub B).comap (vSub B).subtype := fun Y hYw ↦ by
      change Y.1 ∈ cSub B; rw [hcEq Y]
      refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
      · have h1 := LinearMap.congr_fun (hξ (Pi.single i 1)) Y
        rwa [dualCoordMap_single, LinearMap.smul_apply, smul_eq_mul, hYw, mul_zero] at h1
      · have h2 := LinearMap.congr_fun (hη (Pi.single i 1)) Y
        rwa [dualCoordMap_single, LinearMap.smul_apply, smul_eq_mul, hYw, mul_zero] at h2
    have hsum := finrank_compl_sum (isCompl_comap_inf_orthogonal hSymm hdef
      (inf_le_left : cSub B ≤ vSub B))
    rw [finrank_comap_subtype_eq (inf_le_left : cSub B ≤ vSub B),
      finrank_comap_subtype_eq (inf_le_left : cPerpSub B ≤ vSub B)] at hsum
    change Module.finrank ℝ (cSub B) + Module.finrank ℝ (cPerpSub B) =
      Module.finrank ℝ (vSub B) at hsum
    have hker_dim : Module.finrank ℝ (LinearMap.ker w) + 1 = Module.finrank ℝ (vSub B) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker w
      change Module.finrank ℝ (LinearMap.range w) + Module.finrank ℝ (LinearMap.ker w) =
        Module.finrank ℝ (vSub B) at hrn
      have hle : Module.finrank ℝ (LinearMap.range w) ≤ 1 := by
        simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range w)
      obtain ⟨Y, hY⟩ := exists_apply_ne_zero hw
      have hpos : 0 < Module.finrank ℝ (LinearMap.range w) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨w Y, Y, rfl⟩,
          fun h ↦ hY (congrArg Subtype.val h)⟩
      omega
    have hmono : Module.finrank ℝ (LinearMap.ker w) ≤ Module.finrank ℝ (cSub B) := by
      rw [← finrank_comap_subtype_eq (inf_le_left : cSub B ≤ vSub B)]
      exact Submodule.finrank_mono hker_le
    obtain ⟨Yp, hYp, hYpli⟩ := hExPerp
    have hYp0 : Yp.1 ≠ 0 := fun h0 ↦ hYpli.ne_zero 0 (by
      rw [show Yp = 0 from Subtype.ext h0, map_zero]; rfl)
    have hpos : 0 < Module.finrank ℝ (cPerpSub B) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨Yp.1, hYp⟩,
        fun h ↦ hYp0 (congrArg Subtype.val h)⟩
    have hdim1 : Module.finrank ℝ (cPerpSub B) = 1 := by omega
    exact lemma_csperp_no_one_dim hSymm hnd' hdef hh hGO le_rfl
      (isAdInvariant_c_subspaces hh).2.2 hdim1

end Case3Gen

/-! ### Section 3: Lemma `l:csple4` (a)–(b) -/

section CspLe4

variable {N : Type*} [LieRing N] [LieAlgebra ℝ N]

/-- In Case (iii), $\dim \mathfrak{c}^\perp \le 4$. -/
theorem lemma_csple4_a [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    (hdef : IsDefinite
      (B.restrict (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))))
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h)
    (hTL : IsTransLorentzMetric (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)))
    (hdim : 4 ≤ Module.finrank ℝ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    {e₁ e₂ em₁ em : (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)} {d : ℕ}
    {eMid : Fin d → (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)}
    (h11 : B e₁.1 e₁.1 = 0) (h22 : B e₂.1 e₂.1 = 0) (hm11 : B em₁.1 em₁.1 = 0)
    (hmm : B em.1 em.1 = 0) (h12 : B e₁.1 e₂.1 = 0) (h1m : B e₁.1 em.1 = 0)
    (h2m1 : B e₂.1 em₁.1 = 0) (hm1m : B em₁.1 em.1 = 0) (h1m1 : B e₁.1 em₁.1 = 1)
    (h2m : B e₂.1 em.1 = 1)
    (hMidOrth : ∀ i, B e₁.1 (eMid i).1 = 0 ∧ B e₂.1 (eMid i).1 = 0 ∧
      B em₁.1 (eMid i).1 = 0 ∧ B em.1 (eMid i).1 = 0)
    (hMidON : ∀ i j, B (eMid i).1 (eMid j).1 = if i = j then 1 else 0)
    (hSpan : Submodule.span ℝ ({e₁, e₂, em₁, em} ∪ Set.range eMid) = ⊤)
    {β : Module.Dual ℝ (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))}
    {U V : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) →ₗ[ℝ] (Fin d → ℝ)}
    (hAct0 : ∀ Y : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      ⁅Y.1, e₁.1⁆ = (∑ i, U Y i • (eMid i).1) + (-β Y) • em.1 ∧
      ⁅Y.1, e₂.1⁆ = (∑ i, V Y i • (eMid i).1) + β Y • em₁.1 ∧
      (∀ i, ⁅Y.1, (eMid i).1⁆ = (-U Y i) • em₁.1 + (-V Y i) • em.1) ∧
      ⁅Y.1, em₁.1⁆ = 0 ∧ ⁅Y.1, em.1⁆ = 0)
    (hUV : ∀ Y₁ Y₂ : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      ∑ i, U Y₁ i * V Y₂ i = ∑ i, U Y₂ i * V Y₁ i)
    (hNonprop : ∀ c₁ c₂ : ℝ, c₁ • U + c₂ • V = 0 → c₁ = 0 ∧ c₂ = 0) :
    Module.finrank ℝ (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
      B.orthogonal (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
        transporter (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊥) : Submodule ℝ N) ≤ 4 := by
  let C : Case3Ctx B := ⟨e₁, e₂, em₁, em, d, eMid, h11, h22, hm11, hmm, h12, h1m, h2m1, hm1m,
    h1m1, h2m, hMidOrth, hMidON, hSpan, β, U, V, hAct0, hUV, hNonprop⟩
  change Module.finrank ℝ (cPerpSub B) ≤ 4
  have hnd' := (isTransLorentzMetric_iff.mp hTL).2.1
  obtain ⟨hcEq, hExPerp⟩ := lemma_case3gen_c hSymm hnd' hdef hh hGO C.hm11 C.hmm C.hm1m C.h2m
    C.hMidOrth C.hMidON C.hSpan C.hAct0 C.hUV C.hNonprop
  obtain ⟨e₀, he₀⟩ := lemma_case3gen_d hSymm hnd' hdef hh hGO hcEq hExPerp C.hNonprop
  let ω₁ := mkOmega B C.em₁.1; let ω₂ := mkOmega B C.em.1
  let ξ := dualCoordMap C.U; let η := dualCoordMap C.V
  have hω₁_alt : ω₁.IsAlt := mkOmega_isAlt B C.em₁.1
  have hω₂_alt : ω₂.IsAlt := mkOmega_isAlt B C.em.1
  have hω_li := C.omega_linearIndependent hSymm hh hGO hTL hdim
  have hJac (e : Fin C.d → ℝ) (Y₁ Y₂ Y₃ : vSub B) :
      (ω₁ Y₁ Y₂ * ξ e Y₃ + ω₁ Y₂ Y₃ * ξ e Y₁ + ω₁ Y₃ Y₁ * ξ e Y₂) +
        (ω₂ Y₁ Y₂ * η e Y₃ + ω₂ Y₂ Y₃ * η e Y₁ + ω₂ Y₃ Y₁ * η e Y₂) = 0 := by
    have hsum : ∑ i : Fin C.d,
        ((ω₁ Y₁ Y₂ * C.U Y₃ i + ω₁ Y₂ Y₃ * C.U Y₁ i + ω₁ Y₃ Y₁ * C.U Y₂ i) +
          (ω₂ Y₁ Y₂ * C.V Y₃ i + ω₂ Y₂ Y₃ * C.V Y₁ i + ω₂ Y₃ Y₁ * C.V Y₂ i)) * e i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [C.jacobi_coord hSymm Y₁ Y₂ Y₃ i, zero_mul]
    have hrew : (ω₁ Y₁ Y₂ * ξ e Y₃ + ω₁ Y₂ Y₃ * ξ e Y₁ + ω₁ Y₃ Y₁ * ξ e Y₂) +
          (ω₂ Y₁ Y₂ * η e Y₃ + ω₂ Y₂ Y₃ * η e Y₁ + ω₂ Y₃ Y₁ * η e Y₂) =
        ∑ i : Fin C.d,
          ((ω₁ Y₁ Y₂ * C.U Y₃ i + ω₁ Y₂ Y₃ * C.U Y₁ i + ω₁ Y₃ Y₁ * C.U Y₂ i) +
            (ω₂ Y₁ Y₂ * C.V Y₃ i + ω₂ Y₂ Y₃ * C.V Y₁ i + ω₂ Y₃ Y₁ * C.V Y₂ i)) * e i := by
      simp only [ξ, η, dualCoordMap_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew, hsum]
  have hsum_dim := finrank_compl_sum (isCompl_comap_inf_orthogonal hSymm hdef
    (inf_le_left : cSub B ≤ vSub B))
  rw [finrank_comap_subtype_eq (inf_le_left : cSub B ≤ vSub B),
    finrank_comap_subtype_eq (inf_le_left : cPerpSub B ≤ vSub B)] at hsum_dim
  change Module.finrank ℝ (cSub B) + Module.finrank ℝ (cPerpSub B) =
    Module.finrank ℝ (vSub B) at hsum_dim
  by_cases hge4 : ∃ μ₁ μ₂ : ℝ,
      4 ≤ Module.finrank ℝ (vSub B) - Module.finrank ℝ (LinearMap.ker (μ₁ • ω₁ + μ₂ • ω₂))
  · rcases hge4 with ⟨μ₁, μ₂, hcodim_ge⟩
    have hμ_ne : μ₁ ≠ 0 ∨ μ₂ ≠ 0 := by
      by_contra h0; push Not at h0
      rw [h0.1, h0.2, zero_smul, zero_smul, add_zero, LinearMap.ker_zero, finrank_top,
        Nat.sub_self] at hcodim_ge; omega
    obtain ⟨ν₁, ν₂, hdet⟩ : ∃ ν₁ ν₂ : ℝ, μ₁ * ν₂ - μ₂ * ν₁ = 1 := by
      rcases hμ_ne with h1 | h2
      · exact ⟨0, μ₁⁻¹, by field_simp [h1]; ring⟩
      · exact ⟨-μ₂⁻¹, 0, by field_simp [h2]; ring⟩
    let ω₁' : BilinForm ℝ (vSub B) := μ₁ • ω₁ + μ₂ • ω₂
    let ω₂' : BilinForm ℝ (vSub B) := ν₁ • ω₁ + ν₂ • ω₂
    change 4 ≤ Module.finrank ℝ (vSub B) - Module.finrank ℝ (LinearMap.ker ω₁') at hcodim_ge
    have hω₁'_alt : ω₁'.IsAlt := fun x ↦ by simp [ω₁', hω₁_alt.self_eq_zero, hω₂_alt.self_eq_zero]
    have hω₂'_alt : ω₂'.IsAlt := fun x ↦ by simp [ω₂', hω₁_alt.self_eq_zero, hω₂_alt.self_eq_zero]
    have hker_step (e : Fin C.d → ℝ) (he : LinearIndependent ℝ ![ξ e, η e]) :
        Module.finrank ℝ (vSub B) - Module.finrank ℝ (LinearMap.ker ω₁') = 4 ∧
          LinearMap.ker ω₁' ≤ LinearMap.ker (ξ e) ⊓ LinearMap.ker (η e) := by
      let ξ' : Module.Dual ℝ (vSub B) := ν₂ • ξ e + (-ν₁) • η e
      let η' : Module.Dual ℝ (vSub B) := (-μ₂) • ξ e + μ₁ • η e
      have hli' : LinearIndependent ℝ ![ξ', η'] := by
        rw [linearIndependent_pair_iff]; intro a b hcomb
        have hcomb' : (a * ν₂ + b * -μ₂) • ξ e + (a * -ν₁ + b * μ₁) • η e = 0 := by
          rw [show (a * ν₂ + b * -μ₂) • ξ e + (a * -ν₁ + b * μ₁) • η e = a • ξ' + b • η' by
            ext x; simp [ξ', η']; ring, hcomb]
        have h0 := (linearIndependent_pair_iff (ξ e) (η e)).mp he _ _ hcomb'
        exact ⟨by linear_combination μ₁ * h0.1 + μ₂ * h0.2 - a * hdet,
          by linear_combination ν₁ * h0.1 + ν₂ * h0.2 - b * hdet⟩
      have hJac' (x y z : vSub B) :
          (ω₁' x y * ξ' z + ω₁' y z * ξ' x + ω₁' z x * ξ' y) +
            (ω₂' x y * η' z + ω₂' y z * η' x + ω₂' z x * η' y) = 0 := by
        have hbase := hJac e x y z
        simp only [ω₁', ω₂', ξ', η', LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        linear_combination hbase +
          (ω₁ x y * ξ e z + ω₁ y z * ξ e x + ω₁ z x * ξ e y +
            ω₂ x y * η e z + ω₂ y z * η e x + ω₂ z x * η e y) * hdet
      obtain ⟨γ₁₁, γ₁₂, _, hω₁'_eq, _⟩ := cartan_lemma_two hω₁'_alt hω₂'_alt hli' hJac'
      have hcodim_le := finrank_ker_ge_sub_four_of_wedge_two hω₁'_eq
      have hcodim_eq : Module.finrank ℝ (vSub B) - Module.finrank ℝ (LinearMap.ker ω₁') = 4 := by
        omega
      refine ⟨hcodim_eq, fun Y hY ↦ ?_⟩
      obtain ⟨hξY, hηY⟩ := (ker_le_ker_of_codim_four hω₁'_eq hcodim_eq).2 hY
      change ν₂ * ξ e Y + -ν₁ * η e Y = 0 at hξY
      change -μ₂ * ξ e Y + μ₁ * η e Y = 0 at hηY
      exact ⟨by change ξ e Y = 0; linear_combination μ₁ * hξY + ν₁ * hηY - ξ e Y * hdet,
        by change η e Y = 0; linear_combination μ₂ * hξY + ν₂ * hηY - η e Y * hdet⟩
    have hcodim_eq := (hker_step e₀ he₀).1
    have hker_le_c : LinearMap.ker ω₁' ≤ (cSub B).comap (vSub B).subtype := fun Y hY ↦ by
      change Y.1 ∈ cSub B; rw [hcEq Y]
      have hall_e (e) :=
        eq_zero_forall_of_eq_zero_on_li ξ η he₀ (fun e' he' ↦ (hker_step e' he').2 hY) e
      exact ⟨funext fun i ↦ by
          simpa only [ξ, dualCoordMap_single, Pi.zero_apply] using (hall_e (Pi.single i 1)).1,
        funext fun i ↦ by
          simpa only [η, dualCoordMap_single, Pi.zero_apply] using (hall_e (Pi.single i 1)).2⟩
    have hmono : Module.finrank ℝ (LinearMap.ker ω₁') ≤ Module.finrank ℝ (cSub B) := by
      rw [← finrank_comap_subtype_eq (inf_le_left : cSub B ≤ vSub B)]
      exact Submodule.finrank_mono hker_le_c
    omega
  · push Not at hge4
    have hrank2 : ∀ μ₁ μ₂ : ℝ, (μ₁, μ₂) ≠ (0, 0) →
        Module.finrank ℝ (vSub B) - Module.finrank ℝ (LinearMap.ker (μ₁ • ω₁ + μ₂ • ω₂)) ≤ 2 := by
      intro μ₁ μ₂ _
      rcases even_codim_ker_of_isAlt (fun x ↦ by
        simp [hω₁_alt.self_eq_zero, hω₂_alt.self_eq_zero] : (μ₁ • ω₁ + μ₂ • ω₂).IsAlt) with ⟨k, hk⟩
      have hlt := hge4 μ₁ μ₂; omega
    obtain ⟨ζ₁, ζ₂, ζ₃, hζli, hω₁_eq, hω₂_eq⟩ :=
      exists_common_factor_of_rank_two_pencil hω₁_alt hω₂_alt hω_li hrank2
    have hker_le_c : LinearMap.ker ζ₁ ⊓ LinearMap.ker ζ₂ ⊓ LinearMap.ker ζ₃ ≤
        (cSub B).comap (vSub B).subtype := fun Y hY ↦ by
      change Y.1 ∈ cSub B; rw [hcEq Y]
      have hle (e) :=
        ker_inf_le_ker_of_wedge_common_factor hζli (by simpa [hω₁_eq, hω₂_eq] using hJac e)
      exact ⟨funext fun i ↦ by
          simpa only [ξ, dualCoordMap_single, Pi.zero_apply] using
            LinearMap.mem_ker.mp (hle (Pi.single i 1) hY).1,
        funext fun i ↦ by
          simpa only [η, dualCoordMap_single, Pi.zero_apply] using
            LinearMap.mem_ker.mp (hle (Pi.single i 1) hY).2⟩
    have h1 := finrank_le_finrank_inf_ker_add_one (⊤ : Submodule ℝ (vSub B)) ζ₁
    have h2 := finrank_le_finrank_inf_ker_add_one (LinearMap.ker ζ₁) ζ₂
    have h3 := finrank_le_finrank_inf_ker_add_one (LinearMap.ker ζ₁ ⊓ LinearMap.ker ζ₂) ζ₃
    rw [top_inf_eq, finrank_top] at h1
    have hmono : Module.finrank ℝ
        (LinearMap.ker ζ₁ ⊓ LinearMap.ker ζ₂ ⊓ LinearMap.ker ζ₃ : Submodule ℝ (vSub B)) ≤
        Module.finrank ℝ (cSub B) := by
      rw [← finrank_comap_subtype_eq (inf_le_left : cSub B ≤ vSub B)]
      exact Submodule.finrank_mono hker_le_c
    omega

/-- In Case (iii), with respect to any signed orthonormal basis of $\mathfrak{c}^\perp$, the
matrices $K_1, K_2$ of $\omega_1, \omega_2$ are linearly independent skew-symmetric matrices whose
$2$-dimensional span is normalized by the skew-symmetric matrix representation $M(\mathfrak{h})$. -/
theorem lemma_csple4_b [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    (hdef : IsDefinite
      (B.restrict (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))))
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h)
    (hTL : IsTransLorentzMetric (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)))
    (hdim : 4 ≤ Module.finrank ℝ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    {e₁ e₂ em₁ em : (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)} {d : ℕ}
    {eMid : Fin d → (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)}
    (h11 : B e₁.1 e₁.1 = 0) (h22 : B e₂.1 e₂.1 = 0) (hm11 : B em₁.1 em₁.1 = 0)
    (hmm : B em.1 em.1 = 0) (h12 : B e₁.1 e₂.1 = 0) (h1m : B e₁.1 em.1 = 0)
    (h2m1 : B e₂.1 em₁.1 = 0) (hm1m : B em₁.1 em.1 = 0) (h1m1 : B e₁.1 em₁.1 = 1)
    (h2m : B e₂.1 em.1 = 1)
    (hMidOrth : ∀ i, B e₁.1 (eMid i).1 = 0 ∧ B e₂.1 (eMid i).1 = 0 ∧
      B em₁.1 (eMid i).1 = 0 ∧ B em.1 (eMid i).1 = 0)
    (hMidON : ∀ i j, B (eMid i).1 (eMid j).1 = if i = j then 1 else 0)
    (hSpan : Submodule.span ℝ ({e₁, e₂, em₁, em} ∪ Set.range eMid) = ⊤)
    {β : Module.Dual ℝ (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))}
    {U V : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) →ₗ[ℝ] (Fin d → ℝ)}
    (hAct0 : ∀ Y : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      ⁅Y.1, e₁.1⁆ = (∑ i, U Y i • (eMid i).1) + (-β Y) • em.1 ∧
      ⁅Y.1, e₂.1⁆ = (∑ i, V Y i • (eMid i).1) + β Y • em₁.1 ∧
      (∀ i, ⁅Y.1, (eMid i).1⁆ = (-U Y i) • em₁.1 + (-V Y i) • em.1) ∧
      ⁅Y.1, em₁.1⁆ = 0 ∧ ⁅Y.1, em.1⁆ = 0)
    (hUV : ∀ Y₁ Y₂ : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      ∑ i, U Y₁ i * V Y₂ i = ∑ i, U Y₂ i * V Y₁ i)
    (hNonprop : ∀ c₁ c₂ : ℝ, c₁ • U + c₂ • V = 0 → c₁ = 0 ∧ c₂ = 0)
    {k : ℕ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (b : Module.Basis (Fin k) ℝ
      (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
        B.orthogonal (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
          transporter (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊥) : Submodule ℝ N))
    (hb : ∀ i j : Fin k, B (b i).1 (b j).1 = if i = j then ε else 0) :
    let K₁ : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ B ⁅(b i).1, (b j).1⁆ em₁.1
    let K₂ : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ B ⁅(b i).1, (b j).1⁆ em.1
    let M : LieDerivation ℝ N N → Matrix (Fin k) (Fin k) ℝ :=
      fun A ↦ Matrix.of fun i j ↦ ε * B (A (b j).1) (b i).1
    IsSkewMatrix K₁ ∧ IsSkewMatrix K₂ ∧ LinearIndependent ℝ ![K₁, K₂] ∧
      (∀ A ∈ h, IsSkewMatrix (M A)) ∧
      (∀ A ∈ h,
        M A * K₁ - K₁ * M A ∈ Submodule.span ℝ ({K₁, K₂} : Set (Matrix (Fin k) (Fin k) ℝ)) ∧
        M A * K₂ - K₂ * M A ∈ Submodule.span ℝ ({K₁, K₂} : Set (Matrix (Fin k) (Fin k) ℝ))) ∧
      (∀ A₁ ∈ h, ∀ A₂ ∈ h, M A₁ * M A₂ = M A₂ * M A₁ →
        ∀ y ∈ B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
          B.orthogonal (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
            transporter (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊥),
          A₁ (A₂ y) = A₂ (A₁ y)) := by
  intro K₁ K₂ M
  let C : Case3Ctx B := ⟨e₁, e₂, em₁, em, d, eMid, h11, h22, hm11, hmm, h12, h1m, h2m1, hm1m,
    h1m1, h2m, hMidOrth, hMidON, hSpan, β, U, V, hAct0, hUV, hNonprop⟩
  have hnd' := (isTransLorentzMetric_iff.mp hTL).2.1
  have hinv_em := lemma_case3gen_b hSymm hh C.hm11 C.hmm C.hm1m C.hMidOrth C.hMidON C.hSpan
    C.hAct0 C.hUV C.hNonprop
  obtain ⟨hcEq, _⟩ := lemma_case3gen_c hSymm hnd' hdef hh hGO C.hm11 C.hmm C.hm1m C.h2m
    C.hMidOrth C.hMidON C.hSpan C.hAct0 C.hUV C.hNonprop
  have hω_li := C.omega_linearIndependent hSymm hh hGO hTL hdim
  have hinv_cPerp := (isAdInvariant_c_subspaces hh).2.2
  have hεsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hK_skew (z : N) :
      IsSkewMatrix (Matrix.of fun i j : Fin k ↦ B ⁅(b i).1, (b j).1⁆ z) := by
    rw [isSkewMatrix_iff]; ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
    rw [← lie_skew (b i).1 (b j).1, map_neg, LinearMap.neg_apply, neg_neg]
  have hK₁_skew : IsSkewMatrix K₁ := hK_skew C.em₁.1
  have hK₂_skew : IsSkewMatrix K₂ := hK_skew C.em.1
  have hω_c (Y₁ Y₂ : vSub B) (hY₁ : Y₁.1 ∈ cSub B) :
      mkOmega B C.em₁.1 Y₁ Y₂ = 0 ∧ mkOmega B C.em.1 Y₁ Y₂ = 0 := by
    obtain ⟨Yc, hYc, Yp, hYp, hsum⟩ := mem_sup_of_isCompl
      (isCompl_comap_inf_orthogonal hSymm hdef (inf_le_left : cSub B ≤ vSub B)) Y₂
    have hcc : mkOmega B C.em₁.1 Y₁ Yc = 0 ∧ mkOmega B C.em.1 Y₁ Yc = 0 := by
      obtain ⟨Y₃, hY₃⟩ := lemma_case3gen_a C.hUV C.hNonprop
      have h10 := (hcEq Y₁).mp hY₁; have h20 := (hcEq Yc).mp hYc
      have hcomb : mkOmega B C.em₁.1 Y₁ Yc • C.U Y₃ + mkOmega B C.em.1 Y₁ Yc • C.V Y₃ = 0 :=
        funext fun i ↦ by
          have hj := C.jacobi_coord hSymm Y₁ Yc Y₃ i
          simp only [h10.1, h10.2, h20.1, h20.2, Pi.zero_apply, mul_zero, add_zero] at hj
          simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hj
      exact (linearIndependent_pair_iff (C.U Y₃) (C.V Y₃)).mp hY₃ _ _ hcomb
    have hcp : ⁅Y₁.1, Yp.1⁆ = 0 := by
      have hYp' : Yp.1 ∈ cPerpSub B := hYp
      have horth : Y₁.1 ∈ vSub B ⊓ B.orthogonal (cPerpSub B) :=
        ⟨Y₁.2, B.mem_orthogonal_iff.mpr fun w hw ↦ by
          rw [hSymm.eq]; exact (B.mem_orthogonal_iff.mp hw.2) Y₁.1 hY₁⟩
      rw [← lie_skew, lemma_csperp_ortho_comm hSymm hnd' hdef hh hGO le_rfl hinv_cPerp hYp' horth,
        neg_zero]
    rw [← hsum]
    exact ⟨by rw [map_add, hcc.1, mkOmega_apply, hcp, map_zero, LinearMap.zero_apply, add_zero],
      by rw [map_add, hcc.2, mkOmega_apply, hcp, map_zero, LinearMap.zero_apply, add_zero]⟩
  have hK_li : LinearIndependent ℝ ![K₁, K₂] := by
    rw [linearIndependent_pair_iff]; intro c₁ c₂ hcomb
    have hcomb_ω : c₁ • mkOmega B C.em₁.1 + c₂ • mkOmega B C.em.1 = 0 := by
      have hcompl := isCompl_comap_inf_orthogonal hSymm hdef (inf_le_left : cSub B ≤ vSub B)
      ext Y₁ Y₂
      obtain ⟨Yc₁, hYc₁, Yp₁, hYp₁, hsum₁⟩ := mem_sup_of_isCompl hcompl Y₁
      obtain ⟨Yc₂, hYc₂, Yp₂, hYp₂, hsum₂⟩ := mem_sup_of_isCompl hcompl Y₂
      have hp1 : Yp₁.1 = ∑ i, b.repr ⟨Yp₁.1, hYp₁⟩ i • (b i).1 := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using
          congrArg Subtype.val (b.sum_repr ⟨Yp₁.1, hYp₁⟩).symm
      have hp2 : Yp₂.1 = ∑ j, b.repr ⟨Yp₂.1, hYp₂⟩ j • (b j).1 := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using
          congrArg Subtype.val (b.sum_repr ⟨Yp₂.1, hYp₂⟩).symm
      have hperp_zero : c₁ * B ⁅Yp₁.1, Yp₂.1⁆ C.em₁.1 + c₂ * B ⁅Yp₁.1, Yp₂.1⁆ C.em.1 = 0 := by
        rw [hp1, hp2]
        simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul, LinearMap.sum_apply,
          LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        have hji := congrFun (congrFun hcomb j) i
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
          K₁, K₂, Matrix.of_apply] at hji
        linear_combination b.repr ⟨Yp₁.1, hYp₁⟩ j * b.repr ⟨Yp₂.1, hYp₂⟩ i * hji
      have h1c := hω_c Yc₁ Y₂ hYc₁; have h2c := hω_c Yc₂ Yp₁ hYc₂
      have h2c₁ : mkOmega B C.em₁.1 Yp₁ Yc₂ = 0 := by
        linarith [(mkOmega_isAlt B C.em₁.1).neg_eq Yp₁ Yc₂, h2c.1]
      have h2c₂ : mkOmega B C.em.1 Yp₁ Yc₂ = 0 := by
        linarith [(mkOmega_isAlt B C.em.1).neg_eq Yp₁ Yc₂, h2c.2]
      change c₁ * mkOmega B C.em₁.1 Y₁ Y₂ + c₂ * mkOmega B C.em.1 Y₁ Y₂ = 0
      rw [← hsum₁]; simp only [map_add, LinearMap.add_apply, h1c.1, h1c.2, zero_add]
      rw [← hsum₂]; simp only [map_add, h2c₁, h2c₂, zero_add]; exact hperp_zero
    exact (linearIndependent_pair_iff (mkOmega B C.em₁.1) (mkOmega B C.em.1)).mp hω_li c₁ c₂ hcomb_ω
  have hM_skew (A : LieDerivation ℝ N N) (hA : A ∈ h) : IsSkewMatrix (M A) := by
    rw [isSkewMatrix_iff]; ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, M, Matrix.of_apply]
    have hsk := (LieDerivation.isBilinSkew_iff.mp
      (LieDerivation.mem_bilinSkewSubalgebra.mp (hh hA))) (b i).1 (b j).1
    rw [hSymm.eq (b i).1 (A (b j).1)] at hsk; linear_combination ε * hsk
  have hA_expand (A : LieDerivation ℝ N N) (hA : A ∈ h) (j : Fin k) :
      A (b j).1 = ∑ l, M A l j • (b l).1 := by
    have hmem : A (b j).1 ∈ cPerpSub B := isAdInvariant_iff.mp hinv_cPerp A hA (b j).1 (b j).2
    have hrepr : A (b j).1 = ∑ l, b.repr ⟨A (b j).1, hmem⟩ l • (b l).1 := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (b.sum_repr ⟨A (b j).1, hmem⟩).symm
    have hcoord (l : Fin k) : b.repr ⟨A (b j).1, hmem⟩ l = M A l j := by
      have hB : B (A (b j).1) (b l).1 = b.repr ⟨A (b j).1, hmem⟩ l * ε := by
        conv_lhs => rw [hrepr]
        rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single l]
        · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hb l l]; simp
        · intro x _ hxl
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hb x l]; simp [hxl]
        · intro hl; exact absurd (Finset.mem_univ l) hl
      change b.repr ⟨A (b j).1, hmem⟩ l = ε * B (A (b j).1) (b l).1
      rw [hB]; linear_combination -b.repr ⟨A (b j).1, hmem⟩ l * hεsq
    simpa only [hcoord] using hrepr
  have hnorm (A : LieDerivation ℝ N N) (hA : A ∈ h) :
      M A * K₁ - K₁ * M A ∈ Submodule.span ℝ ({K₁, K₂} : Set (Matrix (Fin k) (Fin k) ℝ)) ∧
      M A * K₂ - K₂ * M A ∈ Submodule.span ℝ ({K₁, K₂} : Set (Matrix (Fin k) (Fin k) ℝ)) := by
    have hMA_skew := hM_skew A hA
    have hAskew :=
      LieDerivation.isBilinSkew_iff.mp (LieDerivation.mem_bilinSkewSubalgebra.mp (hh hA))
    have hcomm_entry (z : N) (i j : Fin k) (Kz : Matrix (Fin k) (Fin k) ℝ)
        (hKz : ∀ a b_i, Kz a b_i = B ⁅(b a).1, (b b_i).1⁆ z) :
        (M A * Kz - Kz * M A) i j = B ⁅(b i).1, (b j).1⁆ (A z) := by
      have h1 : B ⁅A (b i).1, (b j).1⁆ z = -(M A * Kz) i j := by
        rw [hA_expand A hA i, sum_lie, map_sum, LinearMap.sum_apply, Matrix.mul_apply,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by
          rw [smul_lie, map_smul, LinearMap.smul_apply, smul_eq_mul, ← hKz l j,
            hMA_skew.apply_swap i l]; ring
      have h2 : B ⁅(b i).1, A (b j).1⁆ z = (Kz * M A) i j := by
        rw [hA_expand A hA j, lie_sum, map_sum, LinearMap.sum_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun l _ ↦ by
          rw [lie_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, ← hKz i l]; ring
      have hsk := hAskew ⁅(b i).1, (b j).1⁆ z
      rw [LieDerivation.apply_lie_eq_add A (b i).1 (b j).1, map_add, LinearMap.add_apply,
        h1, h2] at hsk
      rw [Matrix.sub_apply]; linarith
    rcases Submodule.mem_span_pair.mp (isAdInvariant_iff.mp hinv_em A hA C.em₁.1
      (Submodule.subset_span (Set.mem_insert _ _))) with ⟨a₁, b₁, ha₁⟩
    rcases Submodule.mem_span_pair.mp (isAdInvariant_iff.mp hinv_em A hA C.em.1
      (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))) with ⟨a₂, b₂, ha₂⟩
    refine ⟨Submodule.mem_span_pair.mpr ⟨a₁, b₁, ?_⟩, Submodule.mem_span_pair.mpr ⟨a₂, b₂, ?_⟩⟩
    · ext i j; rw [hcomm_entry C.em₁.1 i j K₁ (fun _ _ ↦ rfl), ← ha₁]
      simp [Matrix.add_apply, K₁, K₂, map_add, map_smul]; rfl
    · ext i j; rw [hcomm_entry C.em.1 i j K₂ (fun _ _ ↦ rfl), ← ha₂]
      simp [Matrix.add_apply, K₁, K₂, map_add, map_smul]; rfl
  have hcomm_act (A₁ : LieDerivation ℝ N N) (hA₁ : A₁ ∈ h) (A₂ : LieDerivation ℝ N N)
      (hA₂ : A₂ ∈ h) (hMcomm : M A₁ * M A₂ = M A₂ * M A₁) (y : N) (hy : y ∈ cPerpSub B) :
      A₁ (A₂ y) = A₂ (A₁ y) := by
    have hbasis (j : Fin k) : A₁ (A₂ (b j).1) = A₂ (A₁ (b j).1) := by
      have hcomp (X Y : LieDerivation ℝ N N) (hX : X ∈ h) (hY : Y ∈ h) :
          X (Y (b j).1) = ∑ i, (M X * M Y) i j • (b i).1 := by
        rw [hA_expand Y hY j, map_sum]
        simp_rw [map_smul, hA_expand X hX, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mul_apply, Finset.sum_smul]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm]
      rw [hcomp A₁ A₂ hA₁ hA₂, hcomp A₂ A₁ hA₂ hA₁, hMcomm]
    have hy_repr : y = ∑ j, b.repr ⟨y, hy⟩ j • (b j).1 := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (b.sum_repr ⟨y, hy⟩).symm
    conv_lhs => rw [hy_repr]
    conv_rhs => rw [hy_repr]
    simp only [map_sum, map_smul, hbasis]
  exact ⟨hK₁_skew, hK₂_skew, hK_li, hM_skew, hnorm, hcomm_act⟩

end CspLe4

/-! ### Section 4: Final Case (iii) Contradiction and Proposition `p:dernondeg1` -/

section Case3ContradictionAndProp2

variable {N : Type*} [LieRing N] [LieAlgebra ℝ N]

private theorem mat_case3_elim {d : ℕ} {Umat Vmat : Matrix (Fin d) (Fin 4) ℝ}
    {K₁ K₂ K₃ : Matrix (Fin 4) (Fin 4) ℝ} {μ ν : ℝ}
    (hEq : Umat * K₁ + Vmat * K₂ = 0)
    (hUV_symm : (Umatᵀ * Vmat)ᵀ = Umatᵀ * Vmat)
    (hK₂_sq : K₂ * K₂ = μ • (1 : Matrix (Fin 4) (Fin 4) ℝ))
    (hK₁K₂ : K₁ * K₂ = ν • (1 : Matrix (Fin 4) (Fin 4) ℝ) + K₃)
    (hK₃_skew : IsSkewMatrix K₃) (hK₃_unit : IsUnit K₃) :
    Umatᵀ * Umat = 0 := by
  have hmul : Umatᵀ * Umat * K₃ = -(ν • (Umatᵀ * Umat) + μ • (Umatᵀ * Vmat)) := by
    have h0 : Umatᵀ * (Umat * K₁ + Vmat * K₂) * K₂ = 0 := by
      rw [hEq, Matrix.mul_zero, Matrix.zero_mul]
    have hexp : Umatᵀ * (Umat * K₁ + Vmat * K₂) * K₂ =
        ν • (Umatᵀ * Umat) + Umatᵀ * Umat * K₃ + μ • (Umatᵀ * Vmat) := by
      calc Umatᵀ * (Umat * K₁ + Vmat * K₂) * K₂
          = Umatᵀ * Umat * (K₁ * K₂) + Umatᵀ * Vmat * (K₂ * K₂) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = Umatᵀ * Umat * (ν • (1 : Matrix (Fin 4) (Fin 4) ℝ) + K₃) +
              Umatᵀ * Vmat * (μ • (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by rw [hK₁K₂, hK₂_sq]
        _ = ν • (Umatᵀ * Umat) + Umatᵀ * Umat * K₃ + μ • (Umatᵀ * Vmat) := by
              simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    rw [hexp] at h0; exact eq_neg_of_add_eq_zero_left (by rw [← h0]; abel)
  have hsymm : (Umatᵀ * Umat * K₃)ᵀ = Umatᵀ * Umat * K₃ := by
    rw [hmul, Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, hUV_symm]
  exact transpose_mul_self_mul_skew_eq_zero_of_isSymm hK₃_skew hK₃_unit hsymm

/-- Elimination of Case (iii): the Case (iii) normal form with non-proportional $(U, V)$ is
impossible. -/
theorem transLorentz_case3_false [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    (hdef : IsDefinite
      (B.restrict (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))))
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h)
    (hTL : IsTransLorentzMetric (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)))
    (hdim : 4 ≤ Module.finrank ℝ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    {e₁ e₂ em₁ em : (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)} {d : ℕ}
    {eMid : Fin d → (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)}
    (h11 : B e₁.1 e₁.1 = 0) (h22 : B e₂.1 e₂.1 = 0) (hm11 : B em₁.1 em₁.1 = 0)
    (hmm : B em.1 em.1 = 0) (h12 : B e₁.1 e₂.1 = 0) (h1m : B e₁.1 em.1 = 0)
    (h2m1 : B e₂.1 em₁.1 = 0) (hm1m : B em₁.1 em.1 = 0) (h1m1 : B e₁.1 em₁.1 = 1)
    (h2m : B e₂.1 em.1 = 1)
    (hMidOrth : ∀ i, B e₁.1 (eMid i).1 = 0 ∧ B e₂.1 (eMid i).1 = 0 ∧
      B em₁.1 (eMid i).1 = 0 ∧ B em.1 (eMid i).1 = 0)
    (hMidON : ∀ i j, B (eMid i).1 (eMid j).1 = if i = j then 1 else 0)
    (hSpan : Submodule.span ℝ ({e₁, e₂, em₁, em} ∪ Set.range eMid) = ⊤)
    {β : Module.Dual ℝ (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))}
    {U V : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) →ₗ[ℝ] (Fin d → ℝ)}
    (hAct0 : ∀ Y : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      ⁅Y.1, e₁.1⁆ = (∑ i, U Y i • (eMid i).1) + (-β Y) • em.1 ∧
      ⁅Y.1, e₂.1⁆ = (∑ i, V Y i • (eMid i).1) + β Y • em₁.1 ∧
      (∀ i, ⁅Y.1, (eMid i).1⁆ = (-U Y i) • em₁.1 + (-V Y i) • em.1) ∧
      ⁅Y.1, em₁.1⁆ = 0 ∧ ⁅Y.1, em.1⁆ = 0)
    (hUV : ∀ Y₁ Y₂ : B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      ∑ i, U Y₁ i * V Y₂ i = ∑ i, U Y₂ i * V Y₁ i)
    (hNonprop : ∀ c₁ c₂ : ℝ, c₁ • U + c₂ • V = 0 → c₁ = 0 ∧ c₂ = 0) : False := by
  let C : Case3Ctx B := ⟨e₁, e₂, em₁, em, d, eMid, h11, h22, hm11, hmm, h12, h1m, h2m1, hm1m,
    h1m1, h2m, hMidOrth, hMidON, hSpan, β, U, V, hAct0, hUV, hNonprop⟩
  have hnd' := (isTransLorentzMetric_iff.mp hTL).2.1
  obtain ⟨hcEq, hExPerp⟩ := lemma_case3gen_c hSymm hnd' hdef hh hGO C.hm11 C.hmm C.hm1m C.h2m
    C.hMidOrth C.hMidON C.hSpan C.hAct0 C.hUV C.hNonprop
  have hle4 : Module.finrank ℝ (cPerpSub B) ≤ 4 :=
    lemma_csple4_a hSymm hdef hh hGO hTL hdim h11 h22 hm11 hmm h12 h1m h2m1 hm1m h1m1 h2m
      hMidOrth hMidON hSpan hAct0 hUV hNonprop
  have hinv_cPerp := (isAdInvariant_c_subspaces hh).2.2
  have hne0 : Module.finrank ℝ (cPerpSub B) ≠ 0 := by
    obtain ⟨Yp, hYp, hYpli⟩ := hExPerp
    have hYp0 : Yp.1 ≠ 0 := fun h0 ↦ hYpli.ne_zero 0 (by
      rw [show Yp = 0 from Subtype.ext h0, map_zero]; rfl)
    have hpos : 0 < Module.finrank ℝ (cPerpSub B) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨Yp.1, hYp⟩,
        fun h ↦ hYp0 (congrArg Subtype.val h)⟩
    omega
  have hne1 : Module.finrank ℝ (cPerpSub B) ≠ 1 := fun h1 ↦
    lemma_csperp_no_one_dim hSymm hnd' hdef hh hGO le_rfl hinv_cPerp h1
  have hdefC := isDefinite_restrict_submodule hdef (inf_le_left : cPerpSub B ≤ vSub B)
  obtain ⟨ε, hε, b₀, hb₀⟩ := exists_signed_orthonormal_basis_of_isDefinite hdefC
  have h4b {k : ℕ} (b : Module.Basis (Fin k) ℝ (cPerpSub B))
      (hb : ∀ i j : Fin k, B (b i).1 (b j).1 = if i = j then ε else 0) :=
    lemma_csple4_b hSymm hdef hh hGO hTL hdim h11 h22 hm11 hmm h12 h1m h2m1 hm1m h1m1 h2m
      hMidOrth hMidON hSpan hAct0 hUV hNonprop hε b hb
  have hnonab_cPerp : ¬ (∀ A₁ ∈ h, ∀ A₂ ∈ h, ∀ y ∈ cPerpSub B, A₁ (A₂ y) = A₂ (A₁ y)) := by
    intro hAb
    obtain ⟨Y₃, hY₃⟩ := lemma_case3gen_a C.hUV C.hNonprop
    have hli := (h4b b₀ hb₀).2.2.1
    apply hli.ne_zero 0; ext i j; change B ⁅(b₀ i).1, (b₀ j).1⁆ C.em₁.1 = 0
    have hcent := lemma_csperp_abelian_pi_center hSymm hnd' hdef hh hGO hAb (b₀ i).2 (b₀ j).2 Y₃.1
    have hcomb : mkOmega B C.em₁.1 ⟨(b₀ i).1, (b₀ i).2.1⟩ ⟨(b₀ j).1, (b₀ j).2.1⟩ • C.U Y₃ +
        mkOmega B C.em.1 ⟨(b₀ i).1, (b₀ i).2.1⟩ ⟨(b₀ j).1, (b₀ j).2.1⟩ • C.V Y₃ = 0 :=
      funext fun r ↦ by
        have ht := C.triple_bracket_mid_coord hSymm
          ⟨(b₀ i).1, (b₀ i).2.1⟩ ⟨(b₀ j).1, (b₀ j).2.1⟩ Y₃ r
        rw [hcent, map_zero, LinearMap.zero_apply] at ht
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using ht.symm
    exact ((linearIndependent_pair_iff (C.U Y₃) (C.V Y₃)).mp hY₃ _ _ hcomb).1
  have hcases : Module.finrank ℝ (cPerpSub B) = 2 ∨ Module.finrank ℝ (cPerpSub B) = 3 ∨
      Module.finrank ℝ (cPerpSub B) = 4 := by omega
  rcases hcases with hk2 | hk3 | hk4
  · let b := b₀.reindex (finCongr hk2)
    have hb (i j : Fin 2) : B (b i).1 (b j).1 = if i = j then ε else 0 := by
      simpa [b, Module.Basis.reindex_apply, Equiv.apply_eq_iff_eq] using
        hb₀ ((finCongr hk2).symm i) ((finCongr hk2).symm j)
    obtain ⟨_, _, _, hM_skew, _, hcomm_act⟩ := h4b b hb
    exact hnonab_cPerp fun A₁ hA₁ A₂ hA₂ y hy ↦
      hcomm_act A₁ hA₁ A₂ hA₂ (skewMatrix_two_comm (hM_skew A₁ hA₁) (hM_skew A₂ hA₂)) y hy
  · let b := b₀.reindex (finCongr hk3)
    have hb (i j : Fin 3) : B (b i).1 (b j).1 = if i = j then ε else 0 := by
      simpa [b, Module.Basis.reindex_apply, Equiv.apply_eq_iff_eq] using
        hb₀ ((finCongr hk3).symm i) ((finCongr hk3).symm j)
    obtain ⟨hK₁_skew, hK₂_skew, hK_li, hM_skew, hnorm, hcomm_act⟩ := h4b b hb
    let M : LieDerivation ℝ N N → Matrix (Fin 3) (Fin 3) ℝ :=
      fun A ↦ Matrix.of fun i j ↦ ε * B (A (b j).1) (b i).1
    have hH_comm := normalizer_two_dim_so3_comm hK₁_skew hK₂_skew hK_li
      (H := M '' (h : Set (LieDerivation ℝ N N)))
      (by rintro _ ⟨A, hA, rfl⟩; exact hM_skew A hA)
      (by rintro _ ⟨A, hA, rfl⟩; exact hnorm A hA)
    exact hnonab_cPerp fun A₁ hA₁ A₂ hA₂ y hy ↦
      hcomm_act A₁ hA₁ A₂ hA₂ (hH_comm (M A₁) ⟨A₁, hA₁, rfl⟩ (M A₂) ⟨A₂, hA₂, rfl⟩) y hy
  · let b := b₀.reindex (finCongr hk4)
    have hb (i j : Fin 4) : B (b i).1 (b j).1 = if i = j then ε else 0 := by
      simpa [b, Module.Basis.reindex_apply, Equiv.apply_eq_iff_eq] using
        hb₀ ((finCongr hk4).symm i) ((finCongr hk4).symm j)
    obtain ⟨hK₁_skew, hK₂_skew, hK_li, hM_skew, hnorm, hcomm_act⟩ := h4b b hb
    let K₁ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ B ⁅(b i).1, (b j).1⁆ C.em₁.1
    let K₂ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ B ⁅(b i).1, (b j).1⁆ C.em.1
    let M : LieDerivation ℝ N N → Matrix (Fin 4) (Fin 4) ℝ :=
      fun A ↦ Matrix.of fun i j ↦ ε * B (A (b j).1) (b i).1
    let H : Set (Matrix (Fin 4) (Fin 4) ℝ) := M '' (h : Set (LieDerivation ℝ N N))
    have hH_nonab : ∃ A₁ ∈ H, ∃ A₂ ∈ H, A₁ * A₂ ≠ A₂ * A₁ := by
      by_contra hcomm; push Not at hcomm
      exact hnonab_cPerp fun A₁ hA₁ A₂ hA₂ y hy ↦
        hcomm_act A₁ hA₁ A₂ hA₂ (hcomm (M A₁) ⟨A₁, hA₁, rfl⟩ (M A₂) ⟨A₂, hA₂, rfl⟩) y hy
    have hsd_or_asd := normalizer_two_dim_so4_nonabelian hK₁_skew hK₂_skew (H := H)
      (by rintro _ ⟨A, hA, rfl⟩; exact hM_skew A hA)
      (by rintro _ ⟨A, hA, rfl⟩; exact hnorm A hA) hH_nonab
    let Umat : Matrix (Fin C.d) (Fin 4) ℝ := Matrix.of fun i j ↦ C.U ⟨(b j).1, (b j).2.1⟩ i
    let Vmat : Matrix (Fin C.d) (Fin 4) ℝ := Matrix.of fun i j ↦ C.V ⟨(b j).1, (b j).2.1⟩ i
    have hUV_symm : (Umatᵀ * Vmat)ᵀ = Umatᵀ * Vmat := by
      ext j₁ j₂; simp only [Matrix.transpose_apply, Matrix.mul_apply, Umat, Vmat, Matrix.of_apply]
      exact C.hUV ⟨(b j₂).1, (b j₂).2.1⟩ ⟨(b j₁).1, (b j₁).2.1⟩
    have hHodge_eq : Umat * hodgeStar4 K₁ + Vmat * hodgeStar4 K₂ = 0 := by
      have hvec (i : Fin C.d) :
          hodgeStar4 K₁ *ᵥ (fun j ↦ Umat i j) + hodgeStar4 K₂ *ᵥ (fun j ↦ Vmat i j) = 0 := by
        refine hodgeStar4_wedge_eq_zero hK₁_skew hK₂_skew _ _ fun x y z ↦ ?_
        have hK_eval (Kz : Matrix (Fin 4) (Fin 4) ℝ) (z0 : N)
            (hKz : ∀ a c, Kz a c = B ⁅(b a).1, (b c).1⁆ z0) (p q : Fin 4 → ℝ) :
            dotProduct p (Kz *ᵥ q) =
              mkOmega B z0 (∑ a : Fin 4, p a • ⟨(b a).1, (b a).2.1⟩)
                (∑ c : Fin 4, q c • ⟨(b c).1, (b c).2.1⟩) := by
          simp only [dotProduct, Matrix.mulVec, map_sum, map_smul, LinearMap.sum_apply,
            LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hKz a c, mkOmega_apply]; ring
        have hF_eval (F : vSub B →ₗ[ℝ] (Fin C.d → ℝ)) (p : Fin 4 → ℝ) :
            dotProduct (fun j ↦ F ⟨(b j).1, (b j).2.1⟩ i) p =
              F (∑ a : Fin 4, p a • ⟨(b a).1, (b a).2.1⟩) i := by
          simp only [dotProduct, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        dsimp only [Umat, Vmat, Matrix.of_apply]
        rw [hK_eval K₁ C.em₁.1 (fun _ _ ↦ rfl) x y, hK_eval K₁ C.em₁.1 (fun _ _ ↦ rfl) y z,
          hK_eval K₁ C.em₁.1 (fun _ _ ↦ rfl) z x, hK_eval K₂ C.em.1 (fun _ _ ↦ rfl) x y,
          hK_eval K₂ C.em.1 (fun _ _ ↦ rfl) y z, hK_eval K₂ C.em.1 (fun _ _ ↦ rfl) z x,
          hF_eval C.U z, hF_eval C.U x, hF_eval C.U y, hF_eval C.V z, hF_eval C.V x, hF_eval C.V y]
        exact C.jacobi_coord hSymm _ _ _ i
      ext i j
      have hv := congrFun (hvec i) j
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hv
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply]
      have h1 : ∑ l, Umat i l * hodgeStar4 K₁ l j = -(∑ l, hodgeStar4 K₁ j l * Umat i l) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by
          rw [(isSkewMatrix_hodgeStar4 K₁).apply_swap j l]; ring
      have h2 : ∑ l, Vmat i l * hodgeStar4 K₂ l j = -(∑ l, hodgeStar4 K₂ j l * Vmat i l) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by
          rw [(isSkewMatrix_hodgeStar4 K₂).apply_swap j l]; ring
      rw [h1, h2]; linarith
    have hUV_mat_eq : Umat * K₁ + Vmat * K₂ = 0 := by
      rcases hsd_or_asd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [h1, h2] at hHodge_eq
      · rwa [h1, h2, Matrix.mul_neg, Matrix.mul_neg, ← neg_add, neg_eq_zero] at hHodge_eq
    let K₃ : Matrix (Fin 4) (Fin 4) ℝ := (1 / 2 : ℝ) • (K₁ * K₂ - K₂ * K₁)
    have hK₃_skew : IsSkewMatrix K₃ := by
      rw [isSkewMatrix_iff, Matrix.transpose_smul,
        isSkewMatrix_iff.mp (hK₁_skew.commutator hK₂_skew), smul_neg]
    have hUtU : Umatᵀ * Umat = 0 := by
      rcases hsd_or_asd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hne : K₃ ≠ 0 := fun h0 ↦ commutator_ne_zero_of_linearIndependent_selfDual
          hK₁_skew hK₂_skew h1 h2 hK_li ((smul_eq_zero.mp h0).resolve_left (by norm_num))
        exact mat_case3_elim hUV_mat_eq hUV_symm (selfDual_sq hK₂_skew h2)
          (selfDual_mul_eq hK₁_skew hK₂_skew h1 h2) hK₃_skew
          (isUnit_of_selfDual_ne_zero hK₃_skew
            (by rw [hodgeStar4_smul, hodgeStar4_commutator_selfDual hK₁_skew hK₂_skew h1 h2]) hne)
      · have hne : K₃ ≠ 0 := fun h0 ↦ commutator_ne_zero_of_linearIndependent_antiSelfDual
          hK₁_skew hK₂_skew h1 h2 hK_li ((smul_eq_zero.mp h0).resolve_left (by norm_num))
        exact mat_case3_elim hUV_mat_eq hUV_symm (antiSelfDual_sq hK₂_skew h2)
          (antiSelfDual_mul_eq hK₁_skew hK₂_skew h1 h2) hK₃_skew
          (isUnit_of_antiSelfDual_ne_zero hK₃_skew
            (by rw [hodgeStar4_smul, hodgeStar4_commutator_antiSelfDual hK₁_skew hK₂_skew h1 h2,
              smul_neg]) hne)
    have hUb (j : Fin 4) : C.U ⟨(b j).1, (b j).2.1⟩ = 0 := funext fun i ↦ by
      have hdiag := congrFun (congrFun hUtU j) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hdiag
      exact mul_self_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp hdiag i
          (Finset.mem_univ i))
    have hU0 : C.U = 0 := LinearMap.ext fun Y ↦ by
      obtain ⟨Yc, hYc, Yp, hYp, hsum⟩ := mem_sup_of_isCompl
        (isCompl_comap_inf_orthogonal hSymm hdef (inf_le_left : cSub B ≤ vSub B)) Y
      have hYp0 : C.U Yp = 0 := by
        have hrepr : Yp = ∑ j : Fin 4, b.repr ⟨Yp.1, hYp⟩ j • ⟨(b j).1, (b j).2.1⟩ :=
          Subtype.ext <| by
            simpa only [Submodule.coe_sum, SetLike.val_smul] using
              congrArg Subtype.val (b.sum_repr ⟨Yp.1, hYp⟩).symm
        rw [hrepr, map_sum]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, hUb j, smul_zero]
      rw [← hsum, map_add, ((hcEq Yc).mp hYc).1, hYp0, add_zero]; rfl
    exact one_ne_zero (C.hNonprop 1 0 (by simp [hU0])).1

end Case3ContradictionAndProp2

/-- If the restriction of $B$ to the derived algebra $\mathfrak{n}'$ is trans-Lorentz and its
restriction to $\mathfrak{v} = (\mathfrak{n}')^\perp$ is definite, then the nilpotent geodesic
orbit Lie algebra $\mathfrak{n}$ is abelian or $2$-step nilpotent. -/
theorem proposition_dernondeg1 {N : Type*} [LieRing N] [LieAlgebra ℝ N]
    [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm) (hnd : B.Nondegenerate)
    (hTL' : IsTransLorentzMetric
      (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)))
    (hDv : IsDefinite
      (B.restrict (B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))))
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) :
    IsLieAbelian N ∨ LieModule.nilpotencyLength N N = 2 := by
  let n' : Submodule ℝ N := LieAlgebra.derivedSeries ℝ N 1
  obtain ⟨hSymm', hnd', hneg'⟩ := isTransLorentzMetric_iff.mp hTL'
  change sigNeg (B.restrict n').toQuadraticMap = 2 at hneg'
  have hsigSum : sigPos (B.restrict n').toQuadraticMap +
      sigNeg (B.restrict n').toQuadraticMap = Module.finrank ℝ n' :=
    sigPos_add_sigNeg_eq hSymm' hnd'
  by_cases hm2 : Module.finrank ℝ n' = 2
  · have hpos0 : sigPos (B.restrict n').toQuadraticMap = 0 := by omega
    exact atMostTwoStep_of_definite_derived hSymm
      (isDefinite_iff.mpr ⟨hSymm', hnd', Or.inr hpos0⟩) hh hGO
  · by_cases hm3 : Module.finrank ℝ n' = 3
    · have hpos1 : sigPos (B.restrict n').toQuadraticMap = 1 := by omega
      have horth_neg : (-B).orthogonal n' = B.orthogonal n' := by
        ext x; simp [BilinForm.mem_orthogonal_iff]
      have hres_neg (W : Submodule ℝ N) : (-B).restrict W = -(B.restrict W) := by ext x y; rfl
      have hL'Neg : IsLorentzMetric ((-B).restrict n') := by
        rw [isLorentzMetric_iff, hres_neg, LinearMap.BilinMap.toQuadraticMap_neg, sigNeg_neg]
        exact ⟨hSymm'.neg, nondegenerate_neg hnd', hpos1⟩
      have hDvNeg : IsDefinite ((-B).restrict ((-B).orthogonal n')) := by
        rw [horth_neg, hres_neg, isDefinite_iff]
        obtain ⟨hSv, hndv, hnegv | hposv⟩ := isDefinite_iff.mp hDv
        · refine ⟨hSv.neg, nondegenerate_neg hndv, Or.inr ?_⟩
          rw [LinearMap.BilinMap.toQuadraticMap_neg,
            ← sigNeg_neg (Q := -(B.restrict (B.orthogonal n')).toQuadraticMap), neg_neg]
          exact hnegv
        · refine ⟨hSv.neg, nondegenerate_neg hndv, Or.inl ?_⟩
          rw [LinearMap.BilinMap.toQuadraticMap_neg, sigNeg_neg]; exact hposv
      have hhNeg : h ≤ LieDerivation.bilinSkewSubalgebra (-B) := fun A hA ↦
        LieDerivation.mem_bilinSkewSubalgebra.mpr (LieDerivation.isBilinSkew_iff.mpr fun x y ↦ by
          have h0 := (LieDerivation.isBilinSkew_iff.mp
            (LieDerivation.mem_bilinSkewSubalgebra.mp (hh hA))) x y
          change -(B (A x) y) + -(B x (A y)) = 0; linarith)
      have hGONeg : IsGeodesicOrbit (-B) h := isGeodesicOrbit_iff.mpr fun T ↦ by
        obtain ⟨A, hA, k, hgo⟩ := isGeodesicOrbit_iff.mp hGO T
        exact ⟨A, hA, k, fun T' ↦ by
          change -(B (⁅T, T'⁆ + A T') T) = k * -(B T T'); linarith [hgo T']⟩
      exact atMostTwoStep_of_lorentz_derived_definite_ortho hSymm.neg (nondegenerate_neg hnd)
        hL'Neg hDvNeg hhNeg hGONeg
    · have hdim : 4 ≤ Module.finrank ℝ n' := by omega
      by_contra hStep
      obtain ⟨e₁, e₂, em₁, em, eMid, h11, h22, hm11, hmm, h12, h1m, h2m1, hm1m, h1m1, h2m,
        hMidOrth, hMidON, hSpan, β, U, V, hAct0, hUV, hNonprop⟩ :=
        transLorentz_exists_case3_data hSymm hh hGO hTL' hdim hDv hStep
      exact transLorentz_case3_false hSymm hDv hh hGO hTL' hdim h11 h22 hm11 hmm h12 h1m h2m1
        hm1m h1m1 h2m hMidOrth hMidON hSpan hAct0 hUV hNonprop

end Papers.arxiv_2307_07937

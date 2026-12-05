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

public import Papers.arxiv_2307_07937.DoubleExtensionBase

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Degenerate Index-1 Case and Theorem 2 (Double-Extension Reduction)

This module completes Section 3 (`s:double`) of Chen–Nikolayevsky–Wolf–Zhang (`arXiv:2307.07937`)
under standard Lean axioms:

* The Lie subalgebra $\mathfrak{f} = \{T \in \mathfrak{n} \mid \forall X \in \mathfrak{n}',\;
  \langle [T, X], X \rangle = 0\}$.
* Lemma `l:skewonn'` parts (a)–(c): structure of $\mathfrak{f}$, simultaneous triangular basis of
  $\mathfrak{n}'$ in the degeneracy-$1$, index-$1$ case, and $\mathfrak{h}$-invariance of
  $\mathrm{span}(u, e_{m-1})$ and $\mathbb{R} e_{m-1}$.
* Lemma `l:fe`: bracket identities `eq:hfe`, `eq:fev`, `eq:ffev`, `eq:fffe` for a null complement
  $f$ of $\mathfrak{n}_0$ with $\langle f, e \rangle = 1$.
* Proposition `p:em10`: $e$ lies in the centre of $\mathfrak{m}_1 = \mathfrak{n}' + \mathfrak{v}$,
  yielding the double-extension reduction pair in Case 3 (`doubleExt_deg_one_index_one`).
* **Theorem 2 (`th:deg`, `theorem_deg_derived`)**: every trans-Lorentz $G$-geodesic orbit
  nilpotent Lie algebra with degenerate derived algebra is either a $2$-dimensional double
  extension of a Lorentz geodesic orbit nilpotent Lie algebra or a $4$-dimensional double extension
  of a Riemannian geodesic orbit nilpotent Lie algebra.

## Main declarations

* `Papers.arxiv_2307_07937.derivedSkewSubalgebra`
* `Papers.arxiv_2307_07937.lemma_skewonn'_a`
* `Papers.arxiv_2307_07937.lemma_skewonn'_b`
* `Papers.arxiv_2307_07937.lemma_skewonn'_c`
* `Papers.arxiv_2307_07937.lemma_fe`
* `Papers.arxiv_2307_07937.proposition_em1_center`
* `Papers.arxiv_2307_07937.doubleExt_deg_one_index_one`
* `Papers.arxiv_2307_07937.theorem_deg_derived`

## Source correspondence

In `main.tex` (`arXiv:2307.07937`, Section 3):
* L728: `derivedSkewSubalgebra`.
* Lemma `l:skewonn'` (L730–769): `lemma_skewonn'_a`, `lemma_skewonn'_b`, `lemma_skewonn'_c`.
* Lemma `l:fe` (L774–803): `lemma_fe`.
* Proposition `p:em10` (L721–807): `proposition_em1_center`, `doubleExt_deg_one_index_one`.
* Theorem 2 (`th:deg`, L254–256 & L809): `theorem_deg_derived`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_07937

open LinearMap (BilinForm)

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Section 1: The subalgebra $\mathfrak{f}$ and shared geometric helpers -/

section DerivedSkewSubalgebra

variable {N : Type*} [LieRing N] [LieAlgebra ℝ N]

private theorem lie_mem_derived_one (a b : N) :
    ⁅a, b⁆ ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) := by
  change ⁅a, b⁆ ∈ LieAlgebra.derivedSeries ℝ N 1
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie trivial trivial

/-- The Lie subalgebra $\mathfrak{f} = \{T \in \mathfrak{n} \mid \forall X \in \mathfrak{n}',\;
\langle [T, X], X \rangle = 0\}$ of elements acting skew-symmetrically on $\mathfrak{n}'$. -/
def derivedSkewSubalgebra (B : BilinForm ℝ N) (hSymm : B.IsSymm) : LieSubalgebra ℝ N where
  toSubmodule :=
    { carrier := {T : N | ∀ X ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N), B ⁅T, X⁆ X = 0}
      add_mem' := fun h1 h2 X hX ↦ by
        rw [add_lie, map_add, LinearMap.add_apply, h1 X hX, h2 X hX, add_zero]
      zero_mem' := fun X _ ↦ by simp
      smul_mem' := fun r T hT X hX ↦ by
        rw [smul_lie, map_smul, LinearMap.smul_apply, hT X hX, smul_zero] }
  lie_mem' := fun {T₁ T₂} h₁ h₂ X hX ↦ by
    have hpol : ∀ {T : N},
        (∀ Z ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N), B ⁅T, Z⁆ Z = 0) →
        ∀ X₁ ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
        ∀ X₂ ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
        B ⁅T, X₁⁆ X₂ + B X₁ ⁅T, X₂⁆ = 0 := by
      intro T hT X₁ hX₁ X₂ hX₂
      have hsum := hT (X₁ + X₂) (Submodule.add_mem _ hX₁ hX₂)
      simp only [lie_add, map_add, LinearMap.add_apply, hT X₁ hX₁, hT X₂ hX₂,
        zero_add, add_zero] at hsum
      rw [hSymm.eq ⁅T, X₂⁆ X₁] at hsum; linarith
    rw [lie_lie, map_sub, LinearMap.sub_apply]
    have e1 := hpol h₁ ⁅T₂, X⁆ (lie_mem_derived_one T₂ X) X hX
    have e2 := hpol h₂ ⁅T₁, X⁆ (lie_mem_derived_one T₁ X) X hX
    have e3 := hSymm.eq ⁅T₂, X⁆ ⁅T₁, X⁆
    linarith

@[simp]
theorem mem_derivedSkewSubalgebra_iff {B : BilinForm ℝ N} {hSymm : B.IsSymm} {T : N} :
    T ∈ derivedSkewSubalgebra B hSymm ↔
      ∀ X ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N), B ⁅T, X⁆ X = 0 := Iff.rfl

/-- Polarized skew-symmetry on $\mathfrak{n}'$ for elements of `derivedSkewSubalgebra`. -/
theorem derivedSkewSubalgebra_skew {B : BilinForm ℝ N} {hSymm : B.IsSymm} {T : N}
    (hT : T ∈ derivedSkewSubalgebra B hSymm)
    {X₁ X₂ : N} (hX₁ : X₁ ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (hX₂ : X₂ ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)) :
    B ⁅T, X₁⁆ X₂ + B X₁ ⁅T, X₂⁆ = 0 := by
  have h1 := (mem_derivedSkewSubalgebra_iff.mp hT) X₁ hX₁
  have h2 := (mem_derivedSkewSubalgebra_iff.mp hT) X₂ hX₂
  have h12 := (mem_derivedSkewSubalgebra_iff.mp hT) (X₁ + X₂) (Submodule.add_mem _ hX₁ hX₂)
  simp only [lie_add, map_add, LinearMap.add_apply, h1, h2, zero_add, add_zero] at h12
  rw [hSymm.eq ⁅T, X₂⁆ X₁] at h12; linarith

private def adDerivedMap {B : BilinForm ℝ N} {hSymm : B.IsSymm} (x : N) :
    derivedSkewSubalgebra B hSymm →ₗ[ℝ] (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) where
  toFun T := ⟨⁅T.1, x⁆, lie_mem_derived_one T.1 x⟩
  map_add' T₁ T₂ := Subtype.ext (add_lie T₁.1 T₂.1 x)
  map_smul' r T := Subtype.ext (smul_lie r T.1 x)

private theorem pos_self_of_mem_span_orthonormal {B : BilinForm ℝ N} {d : ℕ} {eMid : Fin d → N}
    (heMid : ∀ i j, B (eMid i) (eMid j) = if i = j then 1 else 0)
    {x : N} (hx : x ∈ Submodule.span ℝ (Set.range eMid)) (hx0 : x ≠ 0) :
    0 < B x x := by
  have hexp := eq_sum_of_mem_span_orthonormal heMid hx
  have hB : B x x = ∑ i : Fin d, (B x (eMid i)) ^ 2 := by
    conv_lhs => rw [hexp]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, heMid,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sq]
  rw [hB]
  by_contra hle; push Not at hle
  have hsum0 : ∑ i : Fin d, (B x (eMid i)) ^ 2 = 0 :=
    le_antisymm hle (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hall0 : ∀ i : Fin d, B x (eMid i) = 0 := fun i ↦ sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
  exact hx0 (by rw [hexp]; simp [hall0])

private theorem ortho_span_of_ortho_range {B : BilinForm ℝ N} {d : ℕ} {eMid : Fin d → N}
    {v : N} (hv : ∀ i, B v (eMid i) = 0) {x : N}
    (hx : x ∈ Submodule.span ℝ (Set.range eMid)) : B v x = 0 := by
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩; exact hv i
  · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
  · intro r a _ ha; rw [map_smul, ha, smul_zero]

private theorem restrict_n0_nondegenerate [FiniteDimensional ℝ N] {B : BilinForm ℝ N}
    (hSymm : B.IsSymm)
    (hdeg1 : Module.finrank ℝ ((LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
      B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) : Submodule ℝ N) = 1)
    {e : N}
    (he_mem : e ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
      B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (he0 : e ≠ 0) {n₀ : Submodule ℝ N}
    (hn₀_le : n₀ ≤ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (hn₀_sup : n₀ ⊔ (ℝ ∙ e) = (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (hn₀_disj : Disjoint n₀ (ℝ ∙ e)) :
    (B.restrict n₀).Nondegenerate := by
  let n' : Submodule ℝ N := LieAlgebra.derivedSeries ℝ N 1
  have hspan_e : ℝ ∙ e = n' ⊓ B.orthogonal n' :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr he_mem)
      (by rw [finrank_span_singleton he0, hdeg1])
  have hsep : (B.restrict n₀).SeparatingLeft := by
    intro x hx
    have hmem : x.1 ∈ n' ⊓ B.orthogonal n' := by
      refine ⟨hn₀_le x.2, B.mem_orthogonal_iff.mpr fun y hy ↦ ?_⟩
      have hy' : y ∈ n₀ ⊔ (ℝ ∙ e) := hn₀_sup.symm ▸ hy
      rcases Submodule.mem_sup.mp hy' with ⟨a, ha, b, hb, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
      have hax : B x.1 a = 0 := hx ⟨a, ha⟩
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hSymm.eq a x.1, hax, hSymm.eq e x.1,
        (B.mem_orthogonal_iff.mp he_mem.2) x.1 (hn₀_le x.2), mul_zero, add_zero]
    rw [← hspan_e] at hmem
    exact Subtype.ext (Submodule.disjoint_def.mp hn₀_disj x.1 x.2 hmem)
  exact ⟨hsep, fun y hy ↦ hsep y fun x ↦ by rw [(hSymm.restrict n₀).eq]; exact hy x⟩

private theorem m1_eq_orthogonal_span_e [FiniteDimensional ℝ N] {B : BilinForm ℝ N}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate)
    (hdeg1 : Module.finrank ℝ ((LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
      B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) : Submodule ℝ N) = 1)
    {e : N}
    (he_mem : e ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
      B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (he0 : e ≠ 0) :
    ((LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊔
      B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)) = B.orthogonal (ℝ ∙ e) := by
  let n' : Submodule ℝ N := LieAlgebra.derivedSeries ℝ N 1
  let v : Submodule ℝ N := B.orthogonal n'
  have hle : n' ⊔ v ≤ B.orthogonal (ℝ ∙ e) := fun y hy ↦ B.mem_orthogonal_iff.mpr fun z hz ↦ by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rcases Submodule.mem_sup.mp hy with ⟨X, hX, Y, hY, rfl⟩
    rw [map_smul, LinearMap.smul_apply, map_add, hSymm.eq e X,
      (B.mem_orthogonal_iff.mp he_mem.2) X hX,
      (B.mem_orthogonal_iff.mp hY) e he_mem.1, add_zero, smul_zero]
  have hdim : Module.finrank ℝ (n' ⊔ v : Submodule ℝ N) =
      Module.finrank ℝ (B.orthogonal (ℝ ∙ e)) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq n' v
    have h2 : Module.finrank ℝ v = Module.finrank ℝ N - Module.finrank ℝ n' :=
      B.finrank_orthogonal hnd n'
    have h3 := B.finrank_orthogonal hnd (ℝ ∙ e)
    have h4 : Module.finrank ℝ (ℝ ∙ e : Submodule ℝ N) = 1 := finrank_span_singleton he0
    have h5 : Module.finrank ℝ (n' ⊓ v : Submodule ℝ N) = 1 := hdeg1
    have hle_n' := Submodule.finrank_le n'
    have hle_e := Submodule.finrank_le (ℝ ∙ e : Submodule ℝ N)
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle hdim

private theorem span_f_sup_m1_eq_top [FiniteDimensional ℝ N] {B : BilinForm ℝ N}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate)
    (hdeg1 : Module.finrank ℝ ((LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
      B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) : Submodule ℝ N) = 1)
    {e f : N}
    (he_mem : e ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
      B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (he0 : e ≠ 0) (hfe_ip : B f e = 1) :
    (ℝ ∙ f) ⊔ ((LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊔
      B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)) = ⊤ := by
  let m1 : Submodule ℝ N := (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊔
    B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)
  have hm1_eq : m1 = B.orthogonal (ℝ ∙ e) := m1_eq_orthogonal_span_e hSymm hnd hdeg1 he_mem he0
  have hf_not : f ∉ m1 := fun hf ↦ by
    have h0 := (B.mem_orthogonal_iff.mp (hm1_eq ▸ hf)) e (Submodule.mem_span_singleton_self e)
    rw [hSymm.eq, hfe_ip] at h0; norm_num at h0
  have hlt : m1 < (ℝ ∙ f) ⊔ m1 := lt_of_le_of_ne le_sup_right fun heq ↦
    hf_not (heq ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self f))
  have hgt := Submodule.finrank_lt_finrank_of_lt hlt
  have hle_rk := Submodule.finrank_le ((ℝ ∙ f) ⊔ m1)
  have hm1_dim : Module.finrank ℝ m1 + 1 = Module.finrank ℝ N := by
    rw [hm1_eq, B.finrank_orthogonal hnd (ℝ ∙ e), finrank_span_singleton he0]
    have := Submodule.finrank_le (ℝ ∙ e : Submodule ℝ N)
    rw [finrank_span_singleton he0] at this; omega
  exact Submodule.eq_top_of_finrank_eq
    (by change Module.finrank ℝ ((ℝ ∙ f) ⊔ m1 : Submodule ℝ N) = Module.finrank ℝ N; omega)

private theorem mem_n'_decomp {e e₁ em1 : N} {d : ℕ} {eMid : Fin d → N} {n₀ : Submodule ℝ N}
    (hn₀_sup : n₀ ⊔ (ℝ ∙ e) = (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (hspan_n₀ : Submodule.span ℝ ({e₁, em1} ∪ Set.range eMid) = n₀)
    {X : N} (hX : X ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)) :
    ∃ x₁ xm1 xe : ℝ, ∃ xL ∈ Submodule.span ℝ (Set.range eMid),
      X = x₁ • e₁ + xL + xm1 • em1 + xe • e := by
  have hX' : X ∈ n₀ ⊔ (ℝ ∙ e) := hn₀_sup.symm ▸ hX
  rcases Submodule.mem_sup.mp hX' with ⟨x₀, hx₀, b, hb, rfl⟩
  obtain ⟨xe, rfl⟩ := Submodule.mem_span_singleton.mp hb
  rw [← hspan_n₀, Submodule.span_union] at hx₀
  rcases Submodule.mem_sup.mp hx₀ with ⟨p, hp, xL, hxL, rfl⟩
  obtain ⟨x₁, xm1, rfl⟩ := Submodule.mem_span_pair.mp hp
  exact ⟨x₁, xm1, xe, xL, hxL, by abel⟩

end DerivedSkewSubalgebra

/-! ### Section 2: Lemma `l:skewonn'` (parts (a), (b), and (c)) -/

section LemmaSkewOnDerived

variable {N : Type*} [LieRing N] [LieAlgebra ℝ N]

/-- First part of the skew-action lemma on $\mathfrak{n}'$: $\mathfrak{v} \subset \mathfrak{f}$
and $[\mathfrak{f}, e] = 0$ (so in particular $[e, \mathfrak{v}] = 0$). -/
theorem lemma_skewonn'_a [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h)
    (hdeg1 : Module.finrank ℝ ((LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
      B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) : Submodule ℝ N) = 1)
    {e : N}
    (he_mem : e ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
      B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)) :
    (∀ Y ∈ B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      Y ∈ derivedSkewSubalgebra B hSymm) ∧
    (∀ T ∈ derivedSkewSubalgebra B hSymm, ⁅T, e⁆ = 0) ∧
    (∀ Y ∈ B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N), ⁅e, Y⁆ = 0) := by
  let n' : Submodule ℝ N := LieAlgebra.derivedSeries ℝ N 1
  let v : Submodule ℝ N := B.orthogonal n'
  have hv_le : ∀ Y ∈ v, Y ∈ derivedSkewSubalgebra B hSymm := fun Y hY ↦
    mem_derivedSkewSubalgebra_iff.mpr fun X hX ↦ geodesicOrbit_ortho_derived_skew hSymm hh hGO hY hX
  have hfe : ∀ T ∈ derivedSkewSubalgebra B hSymm, ⁅T, e⁆ = 0 := by
    intro T hT
    by_cases he0 : e = 0
    · simp [he0]
    have hspan_eq : ℝ ∙ e = n' ⊓ v :=
      Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr he_mem)
        (by rw [finrank_span_singleton he0, hdeg1])
    have hmem : ⁅T, e⁆ ∈ n' ⊓ v := by
      refine ⟨lie_mem_derived_one T e, B.mem_orthogonal_iff.mpr fun X hX ↦ ?_⟩
      have hsk := derivedSkewSubalgebra_skew hT he_mem.1 hX
      have h1 : B e ⁅T, X⁆ = 0 := by
        rw [hSymm.eq]; exact (B.mem_orthogonal_iff.mp he_mem.2) _ (lie_mem_derived_one T X)
      rw [hSymm.eq]; linarith
    rw [← hspan_eq] at hmem
    exact lie_eq_zero_of_mem_span_singleton hmem
  exact ⟨hv_le, hfe, fun Y hY ↦ by rw [← lie_skew, hfe Y (hv_le Y hY), neg_zero]⟩

/-- Second part of the skew-action lemma on $\mathfrak{n}'$: when $B|_{\mathfrak{n}'}$ has
degeneracy $1$, negative index $1$, and $[e, \mathfrak{n}' + \mathfrak{v}] \neq 0$, there exist a
hyperplane complement $\mathfrak{n}_0$ to $\mathbb{R} e$ in $\mathfrak{n}'$ containing
$[e, \mathfrak{n}']$, a Witt basis $\{e_1, e_2, \dots, e_{m-2}, e_{m-1}\}$ of $\mathfrak{n}_0$ with
$L = \mathrm{span}(e_2, \dots, e_{m-2})$, a nonzero $u \in L$, and linear maps
$V, W : \mathfrak{f} \to L$ and $a \in \mathfrak{f}^*$ giving the triangular normal form for
$\mathrm{ad}_{\mathfrak{n}'} T$ and $\mathrm{ad}_{\mathfrak{n}'} e$. -/
theorem lemma_skewonn'_b [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h)
    (hdeg1 : Module.finrank ℝ ((LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
      B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) : Submodule ℝ N) = 1)
    (hsig1 : sigNeg (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)).toQuadraticMap =
      1)
    {e : N}
    (he_mem : e ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
      B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (he0 : e ≠ 0)
    (hne : ¬ ∀ y ∈ ((LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊔
      B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) : Submodule ℝ N),
      ⁅e, y⁆ = 0) :
    ∃ (n₀ : Submodule ℝ N) (e₁ em1 : N) (eMid : Fin (Module.finrank ℝ n₀ - 2) → N) (u : N)
      (V W : derivedSkewSubalgebra B hSymm →ₗ[ℝ] Submodule.span ℝ (Set.range eMid))
      (a : derivedSkewSubalgebra B hSymm →ₗ[ℝ] ℝ),
      n₀ ≤ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ∧
      n₀ ⊔ (ℝ ∙ e) = (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ∧
      Disjoint n₀ (ℝ ∙ e) ∧
      (∀ X ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N), ⁅e, X⁆ ∈ n₀) ∧
      e₁ ∈ n₀ ∧ em1 ∈ n₀ ∧ (∀ i, eMid i ∈ n₀) ∧
      Submodule.span ℝ ({e₁, em1} ∪ Set.range eMid) = n₀ ∧
      B e₁ e₁ = 0 ∧ B em1 em1 = 0 ∧ B e₁ em1 = 1 ∧
      (∀ i, B e₁ (eMid i) = 0 ∧ B em1 (eMid i) = 0) ∧
      (∀ i j, B (eMid i) (eMid j) = if i = j then 1 else 0) ∧
      u ∈ Submodule.span ℝ (Set.range eMid) ∧ u ≠ 0 ∧ 0 < B u u ∧
      (∀ T : derivedSkewSubalgebra B hSymm,
        ⁅T.1, e₁⁆ = (V T).1 + a T • e ∧
        ⁅T.1, em1⁆ = 0 ∧
        ∀ x ∈ Submodule.span ℝ (Set.range eMid),
          ⁅T.1, x⁆ = (-B (V T).1 x) • em1 + B (W T).1 x • e) ∧
      (⁅e, e₁⁆ = u ∧ ⁅e, em1⁆ = 0 ∧
        ∀ x ∈ Submodule.span ℝ (Set.range eMid), ⁅e, x⁆ = (-B u x) • em1) := by
  let n' : Submodule ℝ N := LieAlgebra.derivedSeries ℝ N 1
  have ⟨hv_le, hfe, hev⟩ := lemma_skewonn'_a hSymm hh hGO hdeg1 he_mem
  -- Step 1: Choose complement n₀ to ℝ e in n' containing [e, n']
  let adE : n' →ₗ[ℝ] n' :=
    { toFun := fun x ↦ ⟨⁅e, x.1⁆, lie_mem_derived_one e x.1⟩
      map_add' := fun a b ↦ Subtype.ext (lie_add e a.1 b.1)
      map_smul' := fun r a ↦ Subtype.ext (lie_smul r e a.1) }
  let R : Submodule ℝ n' := LinearMap.range adE
  let E : Submodule ℝ n' := ℝ ∙ (⟨e, he_mem.1⟩ : n')
  have hER_disj : Disjoint E R := by
    rw [Submodule.disjoint_def]
    rintro x hxE ⟨y, hy⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxE
    have hval : ⁅e, y.1⁆ = c • e := (congrArg Subtype.val hy).trans (congrArg Subtype.val hc.symm)
    have h0 : ⁅e, y.1⁆ = 0 := lie_eq_zero_of_mem_span_singleton_left
      (hval ▸ Submodule.smul_mem _ c (Submodule.mem_span_singleton_self e))
    exact Subtype.ext ((congrArg Subtype.val hy).symm.trans h0)
  obtain ⟨Q', hQ'⟩ := Submodule.exists_isCompl (E.map R.mkQ)
  let N₀' : Submodule ℝ n' := Q'.comap R.mkQ
  have hR_le : R ≤ N₀' := fun x hx ↦ by
    change Submodule.Quotient.mk x ∈ Q'
    rw [(Submodule.Quotient.mk_eq_zero R).mpr hx]; exact Q'.zero_mem
  have hcompl' : IsCompl N₀' E := by
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxN, hxE⟩ ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
    · have hmk : R.mkQ x ∈ (E.map R.mkQ) ⊓ Q' := ⟨⟨x, hxE, rfl⟩, hxN⟩
      rw [hQ'.inf_eq_bot] at hmk
      have hxR : x ∈ R := (Submodule.Quotient.mk_eq_zero R).mp ((Submodule.mem_bot ℝ).mp hmk)
      exact (Submodule.disjoint_def.mp hER_disj x hxE hxR) ▸ Submodule.zero_mem _
    · have hq : R.mkQ x ∈ (E.map R.mkQ) ⊔ Q' := by rw [hQ'.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hq with ⟨_, ⟨y, hyE, rfl⟩, q, hqQ, hsum⟩
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective R q
      have hdiff : x - y - z ∈ R := by
        rw [← Submodule.Quotient.mk_eq_zero R]
        change R.mkQ (x - y - z) = 0
        rw [map_sub, map_sub]
        have hqz : R.mkQ z = Submodule.Quotient.mk z := rfl
        rw [hqz, ← hsum]; abel
      have hdecomp : x = (z + (x - y - z)) + y := by abel
      rw [hdecomp]
      exact Submodule.add_mem_sup (N₀'.add_mem hqQ (hR_le hdiff)) hyE
  let n₀ : Submodule ℝ N := N₀'.map n'.subtype
  have hn₀_le : n₀ ≤ n' := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hn₀_sup : n₀ ⊔ (ℝ ∙ e) = n' := by
    refine le_antisymm (sup_le hn₀_le ((Submodule.span_singleton_le_iff_mem _ _).mpr he_mem.1)) ?_
    intro x hx
    have hx' : (⟨x, hx⟩ : n') ∈ N₀' ⊔ E := by rw [hcompl'.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx' with ⟨a, ha, b, hb, hab⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hb
    have hval : a.1 + c • e = x := by
      have := congrArg Subtype.val hab; rwa [← hc] at this
    rw [← hval]
    exact Submodule.add_mem_sup ⟨a, ha, rfl⟩
      (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self e))
  have hn₀_disj : Disjoint n₀ (ℝ ∙ e) := by
    rw [Submodule.disjoint_def]
    rintro x ⟨a, haN, rfl⟩ hxE
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxE
    have haE : a ∈ E := Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext hc⟩
    exact congrArg Subtype.val ((Submodule.mem_bot ℝ).mp (hcompl'.inf_eq_bot ▸ ⟨haN, haE⟩))
  have he_n₀ : ∀ X ∈ n', ⁅e, X⁆ ∈ n₀ := fun X hX ↦ ⟨adE ⟨X, hX⟩, hR_le ⟨⟨X, hX⟩, rfl⟩, rfl⟩
  -- Step 2: Show B|_{n₀} is Lorentz
  have hB_n₀_nd : (B.restrict n₀).Nondegenerate :=
    restrict_n0_nondegenerate hSymm hdeg1 he_mem he0 hn₀_le hn₀_sup hn₀_disj
  have hB_n₀_sig : sigNeg (B.restrict n₀).toQuadraticMap = 1 := by
    let g : (n₀ × (ℝ ∙ e : Submodule ℝ N)) →ₗ[ℝ] n' :=
      { toFun := fun p ↦ ⟨p.1.1 + p.2.1, n'.add_mem (hn₀_le p.1.2)
          ((Submodule.span_singleton_le_iff_mem _ _).mpr he_mem.1 p.2.2)⟩
        map_add' := fun p q ↦ Subtype.ext (by
          change (p.1.1 + q.1.1) + (p.2.1 + q.2.1) = (p.1.1 + p.2.1) + (q.1.1 + q.2.1); abel)
        map_smul' := fun r p ↦ Subtype.ext (by simp [smul_add]) }
    have hg_bij : Function.Bijective g :=
      ⟨(injective_iff_map_eq_zero g).mpr fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ h0 ↦ by
          have hab : a + b = 0 := congrArg Subtype.val h0
          have ha0 : a = 0 := Submodule.disjoint_def.mp hn₀_disj a ha
            (eq_neg_of_add_eq_zero_left hab ▸ Submodule.neg_mem _ hb)
          exact Prod.ext (Subtype.ext ha0) (Subtype.ext (by rwa [ha0, zero_add] at hab)),
       fun ⟨x, hx⟩ ↦ by
          rcases Submodule.mem_sup.mp (hn₀_sup.symm ▸ hx) with ⟨a, ha, b, hb, rfl⟩
          exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext rfl⟩⟩
    have hQeqv : ((B.restrict n₀).toQuadraticMap.prod
        (0 : QuadraticForm ℝ (ℝ ∙ e : Submodule ℝ N))).Equivalent (B.restrict n').toQuadraticMap :=
      ⟨{ toLinearEquiv := LinearEquiv.ofBijective g hg_bij
         map_app' := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
           obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
           change B (a + c • e) (a + c • e) = B a a + 0
           have hbe : B a e = 0 := (B.mem_orthogonal_iff.mp he_mem.2) a (hn₀_le ha)
           have hee : B e e = 0 := (B.mem_orthogonal_iff.mp he_mem.2) e he_mem.1
           simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
             hbe, hSymm.eq e a, hee]; ring }⟩
    have h0sig : sigNeg (0 : QuadraticForm ℝ (ℝ ∙ e : Submodule ℝ N)) = 0 :=
      (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero _).mp (fun _ ↦ le_rfl)
    have hprod := hQeqv.sigNeg_eq
    rw [QuadraticForm.sigNeg_prod, h0sig, add_zero] at hprod
    exact hprod.trans hsig1
  have hB_n₀_lor : IsLorentzMetric (B.restrict n₀) :=
    isLorentzMetric_iff.mpr ⟨hSymm.restrict n₀, hB_n₀_nd, hB_n₀_sig⟩
  -- Step 3: Projections π₀ : n' → n₀ and μ : n' → ℝ with x = π₀ x + μ x • e
  let π₀' : n' →ₗ[ℝ] N₀' := N₀'.projectionOnto E hcompl'
  let πE' : n' →ₗ[ℝ] E := E.projectionOnto N₀' hcompl'.symm
  let π₀ : n' →ₗ[ℝ] n₀ :=
    { toFun := fun x ↦ ⟨(π₀' x).1.1, ⟨(π₀' x).1, (π₀' x).2, rfl⟩⟩
      map_add' := fun a b ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun r a ↦ Subtype.ext (by simp [map_smul]) }
  have hdecomp_n' : ∀ x : n', x = (π₀' x).1 + (πE' x).1 := fun x ↦ by
    have hx : x ∈ N₀' ⊔ E := by rw [hcompl'.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    simp only [π₀', πE', map_add, Submodule.projectionOnto_apply_left _ ⟨a, ha⟩,
      Submodule.projectionOnto_apply_right _ ⟨b, hb⟩,
      Submodule.projectionOnto_apply_left _ ⟨b, hb⟩,
      Submodule.projectionOnto_apply_right _ ⟨a, ha⟩, add_zero, zero_add]
  let e_equiv : ℝ ≃ₗ[ℝ] E := LinearEquiv.ofBijective
    { toFun := fun r ↦ ⟨r • ⟨e, he_mem.1⟩,
      Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)⟩
      map_add' := fun r s ↦ Subtype.ext (Subtype.ext (add_smul r s e))
      map_smul' := fun r s ↦ Subtype.ext (Subtype.ext (smul_assoc r s e)) }
    ⟨fun r s h ↦ sub_eq_zero.mp <| (smul_eq_zero.mp (by
        rw [sub_smul, sub_eq_zero]; exact congrArg (fun z : E ↦ z.1.1) h)).resolve_right he0,
     fun ⟨_, hy⟩ ↦ by obtain ⟨r, hr⟩ :=
       Submodule.mem_span_singleton.mp hy; exact ⟨r, Subtype.ext hr⟩⟩
  let μ : n' →ₗ[ℝ] ℝ := e_equiv.symm.toLinearMap.comp πE'
  have hdecomp_val : ∀ x : n', x.1 = (π₀ x).1 + μ x • e := fun x ↦ by
    have h1 : x.1 = (π₀' x).1.1 + (πE' x).1.1 := congrArg Subtype.val (hdecomp_n' x)
    have h2 : (πE' x).1.1 = μ x • e :=
      (congrArg (fun z : E ↦ z.1.1) (e_equiv.apply_symm_apply (πE' x))).symm
    exact h1.trans (by rw [h2]; rfl)
  have hμ_n₀ : ∀ x : n', x.1 ∈ n₀ → μ x = 0 := fun x hx ↦ by
    have hmem : μ x • e ∈ n₀ := (eq_sub_of_add_eq' (hdecomp_val x).symm) ▸ n₀.sub_mem hx (π₀ x).2
    exact (smul_eq_zero.mp (Submodule.disjoint_def.mp hn₀_disj _ hmem
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)))).resolve_right he0
  -- Step 4: Build Lie homomorphism φ : f → Module.End ℝ n₀
  let φ : derivedSkewSubalgebra B hSymm →ₗ⁅ℝ⁆ Module.End ℝ n₀ :=
    { toFun := fun T ↦
        { toFun := fun x ↦ π₀ (adDerivedMap x.1 T)
          map_add' := fun a b ↦ by
            have h1 : adDerivedMap (a + b).1 T = adDerivedMap a.1 T + adDerivedMap b.1 T :=
              Subtype.ext (lie_add T.1 a.1 b.1)
            rw [h1, map_add]
          map_smul' := fun r a ↦ by
            have h1 : adDerivedMap (r • a).1 T = r • adDerivedMap a.1 T :=
              Subtype.ext (lie_smul r T.1 a.1)
            rw [h1, map_smul]; rfl }
      map_add' := fun T₁ T₂ ↦ by
        ext x; exact congrArg Subtype.val (map_add (π₀.comp (adDerivedMap x.1)) T₁ T₂)
      map_smul' := fun r T ↦ by
        ext x; exact congrArg Subtype.val (map_smul (π₀.comp (adDerivedMap x.1)) r T)
      map_lie' := fun {T₁ T₂} ↦ by
        ext x
        have hstep : ∀ (A B' : derivedSkewSubalgebra B hSymm),
            ⁅A.1, (π₀ (adDerivedMap x.1 B')).1⁆ = ⁅A.1, ⁅B'.1, x.1⁆⁆ := fun A B' ↦ by
          have hd : ⁅B'.1, x.1⁆ = (π₀ (adDerivedMap x.1 B')).1 + μ (adDerivedMap x.1 B') • e :=
            hdecomp_val (adDerivedMap x.1 B')
          conv_rhs => rw [hd]
          rw [lie_add, lie_smul, hfe A.1 A.2, smul_zero, add_zero]
        have hjac : adDerivedMap x.1 ⁅T₁, T₂⁆ =
            adDerivedMap (π₀ (adDerivedMap x.1 T₂)).1 T₁ -
            adDerivedMap (π₀ (adDerivedMap x.1 T₁)).1 T₂ := by
          apply Subtype.ext
          change ⁅⁅T₁.1, T₂.1⁆, x.1⁆ =
            ⁅T₁.1, (π₀ (adDerivedMap x.1 T₂)).1⁆ - ⁅T₂.1, (π₀ (adDerivedMap x.1 T₁)).1⁆
          rw [hstep T₁ T₂, hstep T₂ T₁, lie_lie]
        change (π₀ (adDerivedMap x.1 ⁅T₁, T₂⁆)).1 = _
        rw [hjac, map_sub]; rfl }
  have hφ_decomp : ∀ (T : derivedSkewSubalgebra B hSymm) (x : n₀),
      ⁅T.1, x.1⁆ = (φ T x).1 + μ (adDerivedMap x.1 T) • e :=
    fun T x ↦ hdecomp_val (adDerivedMap x.1 T)
  have hφ_skew : ∀ g ∈ φ.range, ∀ x y : n₀,
      B.restrict n₀ (g x) y + B.restrict n₀ x (g y) = 0 := by
    rintro _ ⟨T, rfl⟩ x y
    change B (φ T x).1 y.1 + B x.1 (φ T y).1 = 0
    have hsk := derivedSkewSubalgebra_skew T.2 (hn₀_le x.2) (hn₀_le y.2)
    have hey : B e y.1 = 0 := by
      rw [hSymm.eq]; exact (B.mem_orthogonal_iff.mp he_mem.2) y.1 (hn₀_le y.2)
    have hxe : B x.1 e = 0 := (B.mem_orthogonal_iff.mp he_mem.2) x.1 (hn₀_le x.2)
    rw [hφ_decomp T x, hφ_decomp T y] at hsk
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hey, hxe, mul_zero, add_zero] at hsk
    exact hsk
  have hφ_nilp : ∀ g ∈ φ.range, IsNilpotent (g : Module.End ℝ n₀) := by
    rintro _ ⟨T, rfl⟩
    obtain ⟨k, hk⟩ := LieModule.isNilpotent_toEnd_of_isNilpotent (R := ℝ) (L := N) (M := N) T.1
    refine ⟨k, ?_⟩
    ext x
    have hpow : ∀ m : ℕ, ((φ T ^ m) x).1 - ((LieModule.toEnd ℝ N N T.1) ^ m) x.1 ∈ ℝ ∙ e := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ih
        have hstep1 : ⁅T.1, ((φ T ^ m) x).1⁆ = ((LieModule.toEnd ℝ N N T.1) ^ (m + 1)) x.1 := by
          rw [pow_succ', mul_apply_eq_comp]
          change ⁅T.1, ((φ T ^ m) x).1⁆ = ⁅T.1, ((LieModule.toEnd ℝ N N T.1) ^ m) x.1⁆
          have hsub : ⁅T.1, ((φ T ^ m) x).1 - ((LieModule.toEnd ℝ N N T.1) ^ m) x.1⁆ = 0 := by
            rw [← hc, lie_smul, hfe T.1 T.2, smul_zero]
          rwa [lie_sub, sub_eq_zero] at hsub
        rw [pow_succ', mul_apply_eq_comp, ← hstep1]
        have hd := hφ_decomp T ((φ T ^ m) x)
        have heq : (φ T ((φ T ^ m) x)).1 - ⁅T.1, ((φ T ^ m) x).1⁆ =
            (-μ (adDerivedMap ((φ T ^ m) x).1 T)) • e := by
          rw [hd, neg_smul]; abel
        rw [heq]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)
    have hk_mem := hpow k
    rw [hk, LinearMap.zero_apply, sub_zero] at hk_mem
    exact Submodule.disjoint_def.mp hn₀_disj _ ((φ T ^ k) x).2 hk_mem
  -- Step 5: Show finrank n₀ ≥ 2 and apply Lorentz simultaneous triangularization
  have he_in_f : e ∈ derivedSkewSubalgebra B hSymm := hv_le e he_mem.2
  have hn₀_dim2 : 2 ≤ Module.finrank ℝ n₀ := by
    by_contra hlt; push Not at hlt
    have hbot := eq_bot_of_lorentz_finrank_le_one hB_n₀_lor (by omega) φ.range hφ_nilp hφ_skew
    have hmem_bot : φ ⟨e, he_in_f⟩ ∈ (⊥ : LieSubalgebra ℝ (Module.End ℝ n₀)) :=
      hbot ▸ ⟨⟨e, he_in_f⟩, rfl⟩
    have hφe0 : φ ⟨e, he_in_f⟩ = 0 := (LieSubalgebra.mem_bot _).mp hmem_bot
    apply hne
    intro y hy
    rcases Submodule.mem_sup.mp hy with ⟨X, hX, Y, hY, rfl⟩
    rw [lie_add, hev Y hY, add_zero]
    have hX' : X ∈ n₀ ⊔ (ℝ ∙ e) := hn₀_sup.symm ▸ hX
    rcases Submodule.mem_sup.mp hX' with ⟨x₀, hx₀, c_e, hc_e, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hc_e
    rw [lie_add, lie_smul, lie_self, smul_zero, add_zero]
    have h1 := hφ_decomp ⟨e, he_in_f⟩ ⟨x₀, hx₀⟩
    have hμ0 : μ (adDerivedMap x₀ ⟨e, he_in_f⟩) = 0 := hμ_n₀ _ (he_n₀ x₀ (hn₀_le hx₀))
    rw [hφe0, LinearMap.zero_apply, hμ0, zero_smul, add_zero] at h1; exact h1
  obtain ⟨e₁', em1', eMid', h11, hmm, h1m, horth_mid, hon_mid, hspan_n₀', htri⟩ :=
    exists_lorentz_triangular_basis hB_n₀_lor hn₀_dim2 φ.range hφ_nilp hφ_skew
  let e₁ : N := e₁'.1
  let em1 : N := em1'.1
  let eMid : Fin (Module.finrank ℝ n₀ - 2) → N := fun i ↦ (eMid' i).1
  let L : Submodule ℝ N := Submodule.span ℝ (Set.range eMid)
  have hon_mid' : ∀ i j, B (eMid i) (eMid j) = if i = j then 1 else 0 := hon_mid
  have hspan_n₀ : Submodule.span ℝ ({e₁, em1} ∪ Set.range eMid) = n₀ := by
    have hmap : (Submodule.span ℝ ({e₁', em1'} ∪ Set.range eMid')).map n₀.subtype = n₀ := by
      rw [hspan_n₀', Submodule.map_top, Submodule.range_subtype]
    have hset : n₀.subtype '' ({e₁', em1'} ∪ Set.range eMid') = {e₁, em1} ∪ Set.range eMid := by
      ext x
      simp only [Set.mem_image, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_range, Submodule.coe_subtype, e₁, em1, eMid]
      constructor
      · rintro ⟨_, (rfl | rfl) | ⟨i, rfl⟩, rfl⟩
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨i, rfl⟩
      · rintro ((rfl | rfl) | ⟨i, rfl⟩)
        · exact ⟨e₁', Or.inl (Or.inl rfl), rfl⟩
        · exact ⟨em1', Or.inl (Or.inr rfl), rfl⟩
        · exact ⟨eMid' i, Or.inr ⟨i, rfl⟩, rfl⟩
    rw [← hset, ← Submodule.map_span]; exact hmap
  have hφ_e1_L : ∀ T : derivedSkewSubalgebra B hSymm, (φ T e₁').1 ∈ L := fun T ↦ by
    have hmap : (φ T e₁').1 ∈ (Submodule.span ℝ (Set.range eMid')).map n₀.subtype :=
      ⟨φ T e₁', (htri (φ T) ⟨T, rfl⟩).2.1, rfl⟩
    rw [Submodule.map_span] at hmap
    have hset : n₀.subtype '' Set.range eMid' = Set.range eMid := by ext x; simp [eMid]
    rwa [hset] at hmap
  let V : derivedSkewSubalgebra B hSymm →ₗ[ℝ] L :=
    { toFun := fun T ↦ ⟨(φ T e₁').1, hφ_e1_L T⟩
      map_add' := fun T₁ T₂ ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun r T ↦ Subtype.ext (by simp [map_smul]) }
  let a : derivedSkewSubalgebra B hSymm →ₗ[ℝ] ℝ := μ.comp (adDerivedMap e₁)
  let b : derivedSkewSubalgebra B hSymm →ₗ[ℝ] ℝ := μ.comp (adDerivedMap em1)
  let W : derivedSkewSubalgebra B hSymm →ₗ[ℝ] L :=
    ∑ i, ((μ.comp (adDerivedMap (eMid i))).smulRight
      ⟨eMid i, Submodule.subset_span ⟨i, rfl⟩⟩)
  have hWT_val : ∀ T : derivedSkewSubalgebra B hSymm,
      (W T).1 = ∑ j, μ (adDerivedMap (eMid j) T) • eMid j := fun T ↦ by
    simp only [W, LinearMap.coe_sum, Finset.sum_apply, Submodule.coe_sum,
      LinearMap.smulRight_apply, LinearMap.comp_apply, SetLike.val_smul]
  have hTe1 : ∀ T : derivedSkewSubalgebra B hSymm, ⁅T.1, e₁⁆ = (V T).1 + a T • e :=
    fun T ↦ hφ_decomp T e₁'
  have hTem1 : ∀ T : derivedSkewSubalgebra B hSymm, ⁅T.1, em1⁆ = b T • e := fun T ↦ by
    have h1 := hφ_decomp T em1'
    rw [(htri (φ T) ⟨T, rfl⟩).1] at h1
    change ⁅T.1, em1⁆ = (0 : N) + b T • e at h1
    rwa [zero_add] at h1
  have hTL : ∀ (T : derivedSkewSubalgebra B hSymm), ∀ x ∈ L,
      ⁅T.1, x⁆ = (-B (V T).1 x) • em1 + B (W T).1 x • e := by
    intro T x hx
    refine Submodule.span_induction ?_ (by simp) ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      have h1 := hφ_decomp T (eMid' i)
      have h2val : (φ T (eMid' i)).1 = (-B (V T).1 (eMid i)) • em1 :=
        congrArg Subtype.val ((htri (φ T) ⟨T, rfl⟩).2.2 i)
      have hWval : B (W T).1 (eMid i) = μ (adDerivedMap (eMid i) T) := by
        rw [hWT_val T]
        simp [map_sum, map_smul, hon_mid']
      rw [h2val, ← hWval] at h1; exact h1
    · intro x₁ x₂ _ _ hx₁ hx₂
      rw [lie_add, hx₁, hx₂, map_add, map_add, neg_add, add_smul, add_smul]; abel
    · intro r x₁ _ hx₁
      rw [lie_smul, hx₁, map_smul, map_smul]
      simp only [smul_add, smul_smul, smul_eq_mul, neg_mul, mul_comm r]
  -- Step 6: Evaluate at T = e to get u = V e ≠ 0 and deduce b = 0
  let u : N := (V ⟨e, he_in_f⟩).1
  have huL : u ∈ L := (V ⟨e, he_in_f⟩).2
  have hae : a ⟨e, he_in_f⟩ = 0 := hμ_n₀ _ (he_n₀ e₁ (hn₀_le e₁'.2))
  have hbe : b ⟨e, he_in_f⟩ = 0 := hμ_n₀ _ (he_n₀ em1 (hn₀_le em1'.2))
  have hWe : (W ⟨e, he_in_f⟩).1 = 0 := by
    rw [hWT_val]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [hμ_n₀ _ (he_n₀ (eMid i) (hn₀_le (eMid' i).2)), zero_smul]
  have hee1 : ⁅e, e₁⁆ = u := by simpa [u, hae] using hTe1 ⟨e, he_in_f⟩
  have heem1 : ⁅e, em1⁆ = 0 := by simpa [hbe] using hTem1 ⟨e, he_in_f⟩
  have heL : ∀ x ∈ L, ⁅e, x⁆ = (-B u x) • em1 := fun x hx ↦ by
    simpa [u, hWe] using hTL ⟨e, he_in_f⟩ x hx
  have hu0 : u ≠ 0 := fun hu ↦ hne fun y hy ↦ by
    rcases Submodule.mem_sup.mp hy with ⟨X, hX, Y, hY, rfl⟩
    rw [lie_add, hev Y hY, add_zero]
    obtain ⟨x₁, xm1, xe, xL, hxL, rfl⟩ := mem_n'_decomp hn₀_sup hspan_n₀ hX
    simp [lie_add, lie_smul, hee1, heem1, heL xL hxL, hu]
  have huu_pos : 0 < B u u := pos_self_of_mem_span_orthonormal hon_mid' huL hu0
  have hb0 : ∀ T : derivedSkewSubalgebra B hSymm, b T = 0 := fun T ↦ by
    have hTeu : ⁅T.1, ⁅e, u⁆⁆ = (-B u u * b T) • e := by
      rw [heL u huL, lie_smul, hTem1 T, smul_smul]
    have h1 : ⁅T.1, ⁅e, u⁆⁆ = ⁅e, ⁅T.1, u⁆⁆ := by
      rw [leibniz_lie, hfe T.1 T.2, zero_lie, zero_add]
    have hjac : ⁅⁅T.1, u⁆, e⁆ = (B u u * b T) • e := by
      have h2 : ⁅⁅T.1, u⁆, e⁆ = -⁅e, ⁅T.1, u⁆⁆ := (lie_skew _ _).symm
      rw [h2, ← h1, hTeu, ← neg_smul, neg_mul_eq_neg_mul, neg_neg]
    have h0 := lie_eq_zero_of_mem_span_singleton
      (hjac ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e))
    rw [hjac] at h0
    exact (mul_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right he0)).resolve_left huu_pos.ne'
  refine ⟨n₀, e₁, em1, eMid, u, V, W, a, hn₀_le, hn₀_sup, hn₀_disj, he_n₀,
    e₁'.2, em1'.2, fun i ↦ (eMid' i).2, hspan_n₀, h11, hmm, h1m, horth_mid, hon_mid',
    huL, hu0, huu_pos, fun T ↦ ⟨hTe1 T, by rw [hTem1 T, hb0 T, zero_smul], hTL T⟩,
    hee1, heem1, heL⟩

/-- Third part of the skew-action lemma on $\mathfrak{n}'$: the subspaces
$\mathrm{span}(u, e_{m-1})$ and $\mathbb{R} e_{m-1}$ are $\mathfrak{h}$-invariant, and there
exist linear functionals $\alpha, \beta, \gamma \in \mathfrak{h}^*$ such that
$A(e) = \alpha(A) e$, $A(u) = \beta(A) e_{m-1}$, and $A(e_{m-1}) = \gamma(A) e_{m-1}$ for all
$A \in \mathfrak{h}$. -/
theorem lemma_skewonn'_c [FiniteDimensional ℝ N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm) (hnd : B.Nondegenerate)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hdeg1 : Module.finrank ℝ ((LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
      B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) : Submodule ℝ N) = 1)
    {e : N}
    (he_mem : e ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
      B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (he0 : e ≠ 0)
    {n₀ : Submodule ℝ N} {e₁ em1 : N} {d : ℕ} {eMid : Fin d → N} {u : N}
    (hn₀_sup : n₀ ⊔ (ℝ ∙ e) = (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (he₁_n₀ : e₁ ∈ n₀) (hspan_n₀ : Submodule.span ℝ ({e₁, em1} ∪ Set.range eMid) = n₀)
    (h1m : B e₁ em1 = 1) (horth_mid : ∀ i, B e₁ (eMid i) = 0 ∧ B em1 (eMid i) = 0)
    (huL : u ∈ Submodule.span ℝ (Set.range eMid)) (huu_pos : 0 < B u u)
    (hee1 : ⁅e, e₁⁆ = u) (heem1 : ⁅e, em1⁆ = 0)
    (heL : ∀ x ∈ Submodule.span ℝ (Set.range eMid), ⁅e, x⁆ = (-B u x) • em1) :
    IsAdInvariant h (Submodule.span ℝ ({u, em1} : Set N)) ∧
    IsAdInvariant h (ℝ ∙ em1) ∧
    ∃ (α β γ : h →ₗ[ℝ] ℝ), ∀ A : h,
      A.1 e = α A • e ∧ A.1 u = β A • em1 ∧ A.1 em1 = γ A • em1 := by
  let n' : Submodule ℝ N := LieAlgebra.derivedSeries ℝ N 1
  have hinvN' : IsAdInvariant h n' := isAdInvariant_derivedSeries_one h
  have hspan_e : ℝ ∙ e = n' ⊓ B.orthogonal n' :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr he_mem)
      (by rw [finrank_span_singleton he0, hdeg1])
  have hinv_e : IsAdInvariant h (ℝ ∙ e) :=
    hspan_e ▸ isAdInvariant_inf hinvN' (isAdInvariant_orthogonal hh hinvN')
  have heu : ⁅e, u⁆ = (-B u u) • em1 := heL u huL
  have hem1_eq : em1 = (-(B u u)⁻¹) • ⁅e, u⁆ := by
    rw [heu, smul_smul, neg_mul_neg, inv_mul_cancel₀ huu_pos.ne', one_smul]
  have hn₀_sup' : n₀ ⊔ (ℝ ∙ e) = n' := hn₀_sup
  have hu_n' : u ∈ n' := by
    have hu_n₀ : u ∈ n₀ := hspan_n₀ ▸ (Submodule.span_mono Set.subset_union_right) huL
    exact hn₀_sup' ▸ Submodule.mem_sup_left hu_n₀
  have he₁_n' : e₁ ∈ n' := hn₀_sup' ▸ Submodule.mem_sup_left he₁_n₀
  have hbr1 : bracketSubmodule (ℝ ∙ e) n' = Submodule.span ℝ ({u, em1} : Set N) := by
    refine le_antisymm ?_ ?_
    · rw [bracketSubmodule_def, Submodule.span_le]
      rintro _ ⟨a, ha, X, hX, rfl⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
      rw [smul_lie]
      refine Submodule.smul_mem _ r ?_
      obtain ⟨x₁, xm1, xe, xL, hxL, rfl⟩ := mem_n'_decomp hn₀_sup hspan_n₀ hX
      simp only [lie_add, lie_smul, hee1, heem1, heL xL hxL, lie_self, smul_zero, add_zero]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [Submodule.span_le]
      intro y hy
      rcases hy with rfl | rfl
      · exact hee1 ▸ lie_mem_bracketSubmodule (Submodule.mem_span_singleton_self e) he₁_n'
      · rw [hem1_eq]
        exact Submodule.smul_mem _ _
          (lie_mem_bracketSubmodule (Submodule.mem_span_singleton_self e) hu_n')
  have hinv_uem1 : IsAdInvariant h (Submodule.span ℝ ({u, em1} : Set N)) :=
    hbr1 ▸ isAdInvariant_bracket hinv_e hinvN'
  have hbr2 : bracketSubmodule (ℝ ∙ e) (Submodule.span ℝ ({u, em1} : Set N)) = ℝ ∙ em1 := by
    refine le_antisymm ?_ ?_
    · rw [bracketSubmodule_def, Submodule.span_le]
      rintro _ ⟨a, ha, y, hy, rfl⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
      obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.mp hy
      rw [smul_lie, lie_add, lie_smul, lie_smul, heu, heem1, smul_zero, add_zero, smul_smul,
        smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self em1)
    · rw [Submodule.span_singleton_le_iff_mem, hem1_eq]
      exact Submodule.smul_mem _ _ (lie_mem_bracketSubmodule (Submodule.mem_span_singleton_self e)
        (Submodule.subset_span (by simp)))
  have hinv_em1 : IsAdInvariant h (ℝ ∙ em1) := hbr2 ▸ isAdInvariant_bracket hinv_e hinv_uem1
  obtain ⟨w, hwe⟩ : ∃ w : N, B w e = 1 := by
    have hne_w : ∃ w : N, B w e ≠ 0 := by by_contra hall; push Not at hall; exact he0 (hnd.2 e hall)
    obtain ⟨w, hw⟩ := hne_w
    exact ⟨(B w e)⁻¹ • w, by simp [map_smul, inv_mul_cancel₀ hw]⟩
  let α : h →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ B w (A.1 e), map_add' := fun _ _ ↦ by simp [map_add],
      map_smul' := fun _ _ ↦ by simp [map_smul] }
  let β : h →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ B e₁ (A.1 u), map_add' := fun _ _ ↦ by simp [map_add],
      map_smul' := fun _ _ ↦ by simp [map_smul] }
  let γ : h →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ B e₁ (A.1 em1), map_add' := fun _ _ ↦ by simp [map_add],
      map_smul' := fun _ _ ↦ by simp [map_smul] }
  refine ⟨hinv_uem1, hinv_em1, α, β, γ, fun A ↦ ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (isAdInvariant_iff.mp hinv_e A.1 A.2 e (Submodule.mem_span_singleton_self e))
    have hα : α A = c := by change B w (A.1 e) = c; rw [← hc, map_smul, hwe, smul_eq_mul, mul_one]
    rw [hα, hc]
  · obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp
      (isAdInvariant_iff.mp hinv_uem1 A.1 A.2 u (Submodule.subset_span (by simp)))
    have hsk : B (A.1 u) u = 0 := by
      have h2 := (LieDerivation.isBilinSkew_iff.mp
        (LieDerivation.mem_bilinSkewSubalgebra.mp (hh A.2))) u u
      rw [hSymm.eq u (A.1 u)] at h2; linarith
    have hem1u : B em1 u = 0 := ortho_span_of_ortho_range (fun i ↦ (horth_mid i).2) huL
    rw [← hc, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hem1u, mul_zero, add_zero] at hsk
    have hc1 : c₁ = 0 := (mul_eq_zero.mp hsk).resolve_right huu_pos.ne'
    rw [hc1, zero_smul, zero_add] at hc
    have hβ : β A = c₂ := by
      change B e₁ (A.1 u) = c₂; rw [← hc, map_smul, h1m, smul_eq_mul, mul_one]
    rw [hβ, hc]
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (isAdInvariant_iff.mp hinv_em1 A.1 A.2 em1 (Submodule.mem_span_singleton_self em1))
    have hγ : γ A = c := by
      change B e₁ (A.1 em1) = c; rw [← hc, map_smul, h1m, smul_eq_mul, mul_one]
    rw [hγ, hc]

end LemmaSkewOnDerived

/-! ### Section 3: Lemma `l:fe`, Proposition `p:em10`, and Case 3 -/

section LemmaFEAndProp

variable {N : Type*} [LieRing N] [LieAlgebra ℝ N]

/-- Bracket identities for a vector $f \notin \mathfrak{m}_1$ orthogonal to $\mathfrak{n}_0$
with $\langle f, e \rangle = 1$: $[\mathfrak{h}, [f, e]] = 0$,
$[e, [f, \mathfrak{v}]] = [[f, e], \mathfrak{v}] = 0$, $[\mathfrak{v}, [f, [f, e]]] = 0$, and
$[f, [f, [f, e]]] = 0$. -/
theorem lemma_fe [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm) (hnd : B.Nondegenerate)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h)
    (hdeg1 : Module.finrank ℝ ((LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
      B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) : Submodule ℝ N) = 1)
    {e : N}
    (he_mem : e ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
      B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (he0 : e ≠ 0)
    {n₀ : Submodule ℝ N} {e₁ em1 : N} {d : ℕ} {eMid : Fin d → N} {u : N}
    {V W : derivedSkewSubalgebra B hSymm →ₗ[ℝ] Submodule.span ℝ (Set.range eMid)}
    {a : derivedSkewSubalgebra B hSymm →ₗ[ℝ] ℝ}
    (hn₀_le : n₀ ≤ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (hn₀_sup : n₀ ⊔ (ℝ ∙ e) = (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
    (he_n₀ : ∀ X ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N), ⁅e, X⁆ ∈ n₀)
    (he₁_n₀ : e₁ ∈ n₀) (hem1_n₀ : em1 ∈ n₀) (heMid_n₀ : ∀ i, eMid i ∈ n₀)
    (hspan_n₀ : Submodule.span ℝ ({e₁, em1} ∪ Set.range eMid) = n₀)
    (hmm : B em1 em1 = 0) (h1m : B e₁ em1 = 1)
    (horth_mid : ∀ i, B e₁ (eMid i) = 0 ∧ B em1 (eMid i) = 0)
    (huL : u ∈ Submodule.span ℝ (Set.range eMid)) (huu_pos : 0 < B u u)
    (hTf : ∀ T : derivedSkewSubalgebra B hSymm,
      ⁅T.1, e₁⁆ = (V T).1 + a T • e ∧
      ⁅T.1, em1⁆ = 0 ∧
      ∀ x ∈ Submodule.span ℝ (Set.range eMid),
        ⁅T.1, x⁆ = (-B (V T).1 x) • em1 + B (W T).1 x • e)
    (hee1 : ⁅e, e₁⁆ = u) (heem1 : ⁅e, em1⁆ = 0)
    (heL : ∀ x ∈ Submodule.span ℝ (Set.range eMid), ⁅e, x⁆ = (-B u x) • em1)
    {f : N} (hfn₀ : ∀ x ∈ n₀, B f x = 0) (hfe_ip : B f e = 1) :
    (∀ A ∈ h, A ⁅f, e⁆ = 0) ∧
    (∀ Y ∈ B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      ⁅e, ⁅f, Y⁆⁆ = 0 ∧ ⁅⁅f, e⁆, Y⁆ = 0) ∧
    (∀ Y ∈ B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N),
      ⁅Y, ⁅f, ⁅f, e⁆⁆⁆ = 0) ∧
    ⁅f, ⁅f, ⁅f, e⁆⁆⁆ = 0 := by
  let n' : Submodule ℝ N := LieAlgebra.derivedSeries ℝ N 1
  let v : Submodule ℝ N := B.orthogonal n'
  let m1 : Submodule ℝ N := n' ⊔ v
  let L : Submodule ℝ N := Submodule.span ℝ (Set.range eMid)
  have ⟨hv_le, _, hev⟩ := lemma_skewonn'_a hSymm hh hGO hdeg1 he_mem
  have ⟨_, _, α, β, γ, hA_act⟩ := lemma_skewonn'_c hSymm hnd hh hdeg1 he_mem he0
    hn₀_sup he₁_n₀ hspan_n₀ h1m horth_mid huL huu_pos hee1 heem1 heL
  have hspan_e : ℝ ∙ e = n' ⊓ v :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr he_mem)
      (by rw [finrank_span_singleton he0, hdeg1])
  have hL_le_n₀ : L ≤ n₀ := by rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact heMid_n₀ i
  have hm1_eq_orth : m1 = B.orthogonal (ℝ ∙ e) := m1_eq_orthogonal_span_e hSymm hnd hdeg1 he_mem he0
  have htop_f : (ℝ ∙ f) ⊔ m1 = ⊤ := span_f_sup_m1_eq_top hSymm hnd hdeg1 he_mem he0 hfe_ip
  have hL_orth_e1 : ∀ x ∈ L, B e₁ x = 0 := fun x hx ↦
    ortho_span_of_ortho_range (fun i ↦ (horth_mid i).1) hx
  have hL_orth_em1 : ∀ x ∈ L, B em1 x = 0 := fun x hx ↦
    ortho_span_of_ortho_range (fun i ↦ (horth_mid i).2) hx
  have hem1_ne : em1 ≠ 0 := by intro h0; rw [h0, map_zero] at h1m; norm_num at h1m
  -- Step 1: Prove eq:hfe: A [f, e] = 0 for all A ∈ h
  have hfe_h : ∀ A ∈ h, A ⁅f, e⁆ = 0 := by
    intro A hA
    obtain ⟨hAe, hAu, hAem1⟩ := hA_act ⟨A, hA⟩
    have hAskew : ∀ x y : N, B (A x) y + B x (A y) = 0 :=
      LieDerivation.isBilinSkew_iff.mp (LieDerivation.mem_bilinSkewSubalgebra.mp (hh hA))
    have hAf_e : B (A f) e = -α ⟨A, hA⟩ := by
      have h1 := hAskew f e; rw [hAe, map_smul, hfe_ip, smul_eq_mul, mul_one] at h1; linarith
    have hAf_em1 : B (A f) em1 = 0 := by
      have h1 := hAskew f em1
      rw [hAem1, map_smul, hfn₀ em1 hem1_n₀, smul_zero, add_zero] at h1; exact h1
    have hAf_u : B (A f) u = 0 := by
      have h1 := hAskew f u
      rw [hAu, map_smul, hfn₀ em1 hem1_n₀, smul_zero, add_zero] at h1; exact h1
    have hz_m1 : A f + α ⟨A, hA⟩ • f ∈ m1 := by
      rw [hm1_eq_orth, B.mem_orthogonal_iff]
      intro z hz; obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
      simp only [map_smul, map_add, LinearMap.smul_apply, smul_eq_mul]
      rw [hSymm.eq e (A f), hAf_e, hSymm.eq e f, hfe_ip]; ring
    rcases Submodule.mem_sup.mp hz_m1 with ⟨X, hX, Y, hY, hXY⟩
    obtain ⟨x₁, xm1, xe, xL, hxL, rfl⟩ := mem_n'_decomp hn₀_sup hspan_n₀ hX
    have hBY_em1 : B Y em1 = 0 := by
      rw [hSymm.eq]; exact (B.mem_orthogonal_iff.mp hY) em1 (hn₀_le hem1_n₀)
    have hBY_u : B Y u = 0 := by
      rw [hSymm.eq]; exact (B.mem_orthogonal_iff.mp hY) u (hn₀_le (hL_le_n₀ huL))
    have hX_em1 : B (x₁ • e₁ + xL + xm1 • em1 + xe • e) em1 = x₁ := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        h1m, hmm, hSymm.eq xL em1, hL_orth_em1 xL hxL, hSymm.eq e em1,
        (B.mem_orthogonal_iff.mp he_mem.2) em1 (hn₀_le hem1_n₀)]; ring
    have hx1 : x₁ = 0 := by
      have h1 : B (A f + α ⟨A, hA⟩ • f) em1 = 0 := by
        simp [map_add, map_smul, hAf_em1, hfn₀ em1 hem1_n₀]
      rwa [← hXY, map_add, LinearMap.add_apply, hBY_em1, add_zero, hX_em1] at h1
    have hX_u : B (x₁ • e₁ + xL + xm1 • em1 + xe • e) u = B u xL := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hL_orth_e1 u huL, hL_orth_em1 u huL, hSymm.eq xL u, hSymm.eq e u,
        (B.mem_orthogonal_iff.mp he_mem.2) u (hn₀_le (hL_le_n₀ huL))]; ring
    have hBu_xL : B u xL = 0 := by
      have h1 : B (A f + α ⟨A, hA⟩ • f) u = 0 := by
        simp [map_add, map_smul, hAf_u, hfn₀ u (hL_le_n₀ huL)]
      rwa [← hXY, map_add, LinearMap.add_apply, hBY_u, add_zero, hX_u] at h1
    have heX : ⁅e, x₁ • e₁ + xL + xm1 • em1 + xe • e⁆ = 0 := by
      simp only [lie_add, lie_smul, heem1, heL xL hxL, lie_self, hx1, hBu_xL,
        neg_zero, zero_smul, smul_zero, add_zero, lie_zero]
    have hAfe : ⁅A f + α ⟨A, hA⟩ • f, e⁆ = 0 := by
      rw [← hXY, add_lie, ← lie_skew, heX, neg_zero, ← lie_skew, hev Y hY, neg_zero, add_zero]
    rw [add_lie, smul_lie, add_eq_zero_iff_eq_neg] at hAfe
    rw [LieDerivation.apply_lie_eq_add, hAe, hAfe, lie_smul, add_neg_cancel]
  -- Step 2: Prove eq:yfex by quadratic density on non-null vectors
  have hyfex_all : ∀ (μ : ℝ) (Y : N), Y ∈ v → ∀ (X : N), X ∈ n' →
      B ⁅μ • f + Y + X, ⁅f, e⁆⁆ (μ • f + X) = 0 := by
    have hnonnull : ∀ (μ : ℝ) (Y : N), Y ∈ v → ∀ (X : N), X ∈ n' →
        B (μ • f + Y + X) (μ • f + Y + X) ≠ 0 →
        B ⁅μ • f + Y + X, ⁅f, e⁆⁆ (μ • f + X) = 0 := fun μ Y hY X hX hnn ↦ by
      obtain ⟨A, hA, hgo⟩ := hGO.exists_of_not_null hSymm hh hnn
      have h0 := hgo ⁅f, e⁆
      rw [hfe_h A hA, add_zero] at h0
      have hBY : B ⁅μ • f + Y + X, ⁅f, e⁆⁆ Y = 0 :=
        (B.mem_orthogonal_iff.mp hY) _ (lie_mem_derived_one _ _)
      have hsplit : μ • f + Y + X = (μ • f + X) + Y := by abel
      conv_lhs at h0 => arg 2; rw [hsplit]
      rwa [map_add, hBY, add_zero] at h0
    have : Nontrivial N := ⟨⟨e, 0, he0⟩⟩
    obtain ⟨w, hww⟩ := exists_nonnull_of_nondegenerate hSymm hnd
    rcases Submodule.mem_sup.mp (htop_f.symm ▸ trivial : w ∈ (ℝ ∙ f) ⊔ m1) with
      ⟨a₀, ha₀, m₀, hm₀, hw_eq⟩
    obtain ⟨μ₀, rfl⟩ := Submodule.mem_span_singleton.mp ha₀
    rcases Submodule.mem_sup.mp hm₀ with ⟨X₀, hX₀, Y₀, hY₀, rfl⟩
    have hw_decomp : w = μ₀ • f + Y₀ + X₀ := by rw [← hw_eq]; abel
    intro μ Y hY X hX
    let T : N := μ • f + Y + X
    let S : N := μ • f + X
    let S₀ : N := μ₀ • f + X₀
    apply quad_zero_of_eq_zero_of_ne_zero
      (a := B ⁅w, ⁅f, e⁆⁆ S₀) (b := B ⁅T, ⁅f, e⁆⁆ S₀ + B ⁅w, ⁅f, e⁆⁆ S)
      (p := B w w) (q := 2 * B T w) (r := B T T) (Or.inl hww)
    intro t ht
    have hTt : T + t • w = (μ + t * μ₀) • f + (Y + t • Y₀) + (X + t • X₀) := by
      simp only [T, hw_decomp, add_smul, smul_add, mul_smul]; abel
    have hSt : S + t • S₀ = (μ + t * μ₀) • f + (X + t • X₀) := by
      simp only [S, S₀, add_smul, smul_add, mul_smul]; abel
    have hnn_t : B ((μ + t * μ₀) • f + (Y + t • Y₀) + (X + t • X₀))
        ((μ + t * μ₀) • f + (Y + t • Y₀) + (X + t • X₀)) ≠ 0 := by
      rw [← hTt]
      have hexp : B (T + t • w) (T + t • w) = B w w * t ^ 2 + 2 * B T w * t + B T T := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hSymm.eq w T]; ring
      rwa [hexp]
    have hval := hnonnull (μ + t * μ₀) (Y + t • Y₀) (v.add_mem hY (v.smul_mem t hY₀))
      (X + t • X₀) (n'.add_mem hX (n'.smul_mem t hX₀)) hnn_t
    rw [← hTt, ← hSt] at hval
    have hexp2 : B ⁅T + t • w, ⁅f, e⁆⁆ (S + t • S₀) =
        B ⁅w, ⁅f, e⁆⁆ S₀ * t ^ 2 + (B ⁅T, ⁅f, e⁆⁆ S₀ + B ⁅w, ⁅f, e⁆⁆ S) * t +
          B ⁅T, ⁅f, e⁆⁆ S := by
      simp only [add_lie, smul_lie, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul]; ring
    rwa [hexp2] at hval
  have heq_XX : ∀ X ∈ n', B ⁅X, ⁅f, e⁆⁆ X = 0 := fun X hX ↦ by
    simpa using hyfex_all 0 0 v.zero_mem X hX
  have heq_YX : ∀ Y ∈ v, ∀ X ∈ n', B ⁅Y, ⁅f, e⁆⁆ X = 0 := fun Y hY X hX ↦ by
    have h0 := hyfex_all 0 Y hY X hX
    simp only [zero_smul, zero_add, add_lie, map_add, LinearMap.add_apply, heq_XX X hX,
      add_zero] at h0; exact h0
  have heq_ff : B ⁅f, ⁅f, e⁆⁆ f = 0 := by
    simpa using hyfex_all 1 0 v.zero_mem 0 n'.zero_mem
  have heq_fX : ∀ X ∈ n', B ⁅f, ⁅f, e⁆⁆ X + B ⁅X, ⁅f, e⁆⁆ f = 0 := fun X hX ↦ by
    have h0 := hyfex_all 1 0 v.zero_mem X hX
    simp only [one_smul, add_zero, add_lie, map_add, LinearMap.add_apply, heq_ff,
      heq_XX X hX, zero_add] at h0; linarith
  -- Step 3: Prove eq:fev
  have hfev : ∀ Y ∈ v, ⁅e, ⁅f, Y⁆⁆ = 0 ∧ ⁅⁅f, e⁆, Y⁆ = 0 := fun Y hY ↦ by
    have hmem : ⁅Y, ⁅f, e⁆⁆ ∈ n' ⊓ v :=
      ⟨lie_mem_derived_one Y ⁅f, e⁆, B.mem_orthogonal_iff.mpr fun X hX ↦ by
        rw [hSymm.eq]; exact heq_YX Y hY X hX⟩
    have hjac : ⁅Y, ⁅f, e⁆⁆ = ⁅⁅Y, f⁆, e⁆ := by
      have hYe : ⁅Y, e⁆ = 0 := by rw [← lie_skew, hev Y hY, neg_zero]
      rw [leibniz_lie, hYe, lie_zero, add_zero]
    rw [hjac, ← hspan_e] at hmem
    have h0 : ⁅⁅Y, f⁆, e⁆ = 0 := lie_eq_zero_of_mem_span_singleton hmem
    refine ⟨?_, by rw [← lie_skew, hjac.trans h0, neg_zero]⟩
    rw [← lie_skew f Y, lie_neg, ← lie_skew, h0, neg_zero, neg_zero]
  -- Step 4: Prove eq:fem-1f and eq:ffev
  have hfem1f_and_ffe : B ⁅f, em1⁆ f = 0 ∧ ⁅f, ⁅f, e⁆⁆ = B ⁅f, u⁆ f • em1 := by
    let w : N := B ⁅f, u⁆ f • em1 - B ⁅f, em1⁆ f • u
    have hdiff_mem : ⁅f, ⁅f, e⁆⁆ - w ∈ n' ⊓ v := by
      refine ⟨n'.sub_mem (lie_mem_derived_one f ⁅f, e⁆)
        (n'.sub_mem (n'.smul_mem _ (hn₀_le hem1_n₀)) (n'.smul_mem _ (hn₀_le (hL_le_n₀ huL)))),
        B.mem_orthogonal_iff.mpr fun X hX ↦ ?_⟩
      rw [hSymm.eq, map_sub, LinearMap.sub_apply, sub_eq_zero]
      obtain ⟨x₁, xm1, xe, xL, hxL, rfl⟩ := mem_n'_decomp hn₀_sup hspan_n₀ hX
      let Xv : N := x₁ • e₁ + xL + xm1 • em1 + xe • e
      have heX : ⁅e, Xv⁆ = x₁ • u - B u xL • em1 := by
        simp only [Xv, lie_add, lie_smul, hee1, heem1, heL xL hxL, lie_self, smul_zero, add_zero,
          neg_smul, sub_eq_add_neg]
      have hjac : ⁅Xv, ⁅f, e⁆⁆ = -⁅f, ⁅e, Xv⁆⁆ - ⁅e, ⁅Xv, f⁆⁆ := by
        have hj := lie_jacobi Xv f e
        rw [← sub_eq_zero]
        have : ⁅Xv, ⁅f, e⁆⁆ - (-⁅f, ⁅e, Xv⁆⁆ - ⁅e, ⁅Xv, f⁆⁆) =
            ⁅Xv, ⁅f, e⁆⁆ + ⁅f, ⁅e, Xv⁆⁆ + ⁅e, ⁅Xv, f⁆⁆ := by abel
        rw [this, hj]
      have hBeXf : B ⁅e, ⁅Xv, f⁆⁆ f = 0 := by
        rw [hSymm.eq]; exact hfn₀ _ (he_n₀ _ (lie_mem_derived_one _ _))
      have hBXfef : B ⁅Xv, ⁅f, e⁆⁆ f = -x₁ * B ⁅f, u⁆ f + B u xL * B ⁅f, em1⁆ f := by
        rw [hjac, map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, hBeXf, sub_zero,
          heX, lie_sub, lie_smul, lie_smul, map_sub, map_smul, map_smul, LinearMap.sub_apply,
          LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring
      have hBwX : B w Xv = x₁ * B ⁅f, u⁆ f - B u xL * B ⁅f, em1⁆ f := by
        simp only [w, Xv, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          smul_eq_mul, hSymm.eq em1 e₁, h1m, hmm, hL_orth_em1 xL hxL, hL_orth_e1 u huL,
          hL_orth_em1 u huL, hSymm.eq u e₁, hSymm.eq u em1,
          (B.mem_orthogonal_iff.mp he_mem.2) em1 (hn₀_le hem1_n₀),
          (B.mem_orthogonal_iff.mp he_mem.2) u (hn₀_le (hL_le_n₀ huL))]; ring
      have h4 := heq_fX Xv hX
      change B ⁅f, ⁅f, e⁆⁆ Xv = B w Xv; linarith
    rw [← hspan_e] at hdiff_mem
    obtain ⟨η, hη⟩ := Submodule.mem_span_singleton.mp hdiff_mem
    have hffe_eq : ⁅f, ⁅f, e⁆⁆ = w + η • e := eq_add_of_sub_eq' hη.symm
    have hη0 : η = 0 := by
      have h0 := heq_ff
      have hwf : B w f = 0 := by
        simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hSymm.eq em1 f, hSymm.eq u f, hfn₀ em1 hem1_n₀, hfn₀ u (hL_le_n₀ huL)]; ring
      rw [hffe_eq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hwf, zero_add, hSymm.eq e f, hfe_ip, mul_one] at h0; exact h0
    rw [hη0, zero_smul, add_zero] at hffe_eq
    have heffe : ⁅e, ⁅f, ⁅f, e⁆⁆⁆ = 0 := by
      rw [leibniz_lie, (hfev e he_mem.2).1, lie_zero, add_zero, ← lie_skew e f, neg_lie,
        lie_self, neg_zero]
    rw [hffe_eq] at heffe
    have hcomp : ⁅e, w⁆ = (B ⁅f, em1⁆ f * B u u) • em1 := by
      rw [lie_sub, lie_smul, lie_smul, heem1, heL u huL, smul_zero, zero_sub, smul_smul,
        mul_neg, neg_smul, neg_neg]
    rw [hcomp] at heffe
    have hfem1f : B ⁅f, em1⁆ f = 0 :=
      (mul_eq_zero.mp ((smul_eq_zero.mp heffe).resolve_right hem1_ne)).resolve_right huu_pos.ne'
    exact ⟨hfem1f, by rw [hffe_eq]; simp [w, hfem1f]⟩
  have hffev : ∀ Y ∈ v, ⁅Y, ⁅f, ⁅f, e⁆⁆⁆ = 0 := fun Y hY ↦ by
    rw [hfem1f_and_ffe.2, lie_smul, (hTf ⟨Y, hv_le Y hY⟩).2.1, smul_zero]
  -- Step 5: Prove eq:fffe
  have hfe_in_f : ⁅f, e⁆ ∈ derivedSkewSubalgebra B hSymm :=
    mem_derivedSkewSubalgebra_iff.mpr fun X hX ↦ by
      rw [← lie_skew, map_neg, LinearMap.neg_apply, heq_XX X hX, neg_zero]
  have hfem1_0 : ⁅f, em1⁆ = 0 := by
    have h1 := (hTf ⟨⁅f, e⁆, hfe_in_f⟩).2.2 u huL
    have h2 : ⁅e, ⁅f, u⁆⁆ ∈ Submodule.span ℝ ({u, em1} : Set N) := by
      obtain ⟨x₁, xm1, xe, xL, hxL, hfu_eq⟩ := mem_n'_decomp hn₀_sup hspan_n₀
        (lie_mem_derived_one f u)
      rw [hfu_eq]
      simp only [lie_add, lie_smul, hee1, heem1, heL xL hxL, lie_self, smul_zero, add_zero]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    obtain ⟨d₁, d₂, hd⟩ := Submodule.mem_span_pair.mp h2
    have hfeu : ⁅f, ⁅e, u⁆⁆ = ⁅⁅f, e⁆, u⁆ + ⁅e, ⁅f, u⁆⁆ := leibniz_lie f e u
    rw [heL u huL, lie_smul, h1, ← hd] at hfeu
    let ρ₁ : ℝ := -(B u u)⁻¹ * d₁
    let ρ₂ : ℝ := -(B u u)⁻¹ * (d₂ - B (V ⟨⁅f, e⁆, hfe_in_f⟩).1 u)
    let ρ₃ : ℝ := -(B u u)⁻¹ * B (W ⟨⁅f, e⁆, hfe_in_f⟩).1 u
    have hfem1_expr : ⁅f, em1⁆ = ρ₁ • u + ρ₂ • em1 + ρ₃ • e := by
      have hmul : (-(B u u)⁻¹) • ((-B u u) • ⁅f, em1⁆) = ⁅f, em1⁆ := by
        rw [smul_smul, neg_mul_neg, inv_mul_cancel₀ huu_pos.ne', one_smul]
      rw [← hmul, hfeu]
      simp only [ρ₁, ρ₂, ρ₃, smul_add, smul_smul, neg_smul, sub_eq_add_neg, mul_add, mul_neg]
      module
    have hρ₃ : ρ₃ = 0 := by
      have h0 := hfem1f_and_ffe.1; rw [hfem1_expr] at h0
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hSymm.eq u f, hSymm.eq em1 f, hSymm.eq e f, hfn₀ u (hL_le_n₀ huL), hfn₀ em1 hem1_n₀,
        hfe_ip] at h0; linarith
    have hefem1 : ⁅e, ⁅f, em1⁆⁆ = 0 := by
      rw [leibniz_lie, heem1, lie_zero, add_zero, ← lie_skew e f, neg_lie,
        (hTf ⟨⁅f, e⁆, hfe_in_f⟩).2.1, neg_zero]
    rw [hfem1_expr, hρ₃, zero_smul, add_zero, lie_add, lie_smul, lie_smul, heL u huL, heem1,
      smul_zero, add_zero, smul_smul] at hefem1
    have hρ₁ : ρ₁ = 0 := by
      have h0 : -(ρ₁ * B u u) = 0 := by
        linarith [(smul_eq_zero.mp hefem1).resolve_right hem1_ne]
      exact (mul_eq_zero.mp (neg_eq_zero.mp h0)).resolve_right huu_pos.ne'
    exact lie_eq_zero_of_mem_span_singleton <| by
      rw [hfem1_expr, hρ₁, hρ₃, zero_smul, zero_smul, zero_add, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self em1)
  exact ⟨hfe_h, hfev, hffev, by rw [hfem1f_and_ffe.2, lie_smul, hfem1_0, smul_zero]⟩

/-- Centrality in $\mathfrak{m}_1$ for the degeneracy-$1$, negative-index-$1$ case: any
$e \in \mathfrak{n}' \cap (\mathfrak{n}')^\perp$ lies in the centre of
$\mathfrak{m}_1 = \mathfrak{n}' + (\mathfrak{n}')^\perp$. -/
theorem proposition_em1_center [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm) (hnd : B.Nondegenerate)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h)
    (hdeg1 : Module.finrank ℝ ((LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
      B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) : Submodule ℝ N) = 1)
    (hsig1 : sigNeg (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)).toQuadraticMap =
      1)
    {e : N}
    (he_mem : e ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
      B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)) :
    ∀ y ∈ ((LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊔
      B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) : Submodule ℝ N),
      ⁅e, y⁆ = 0 := by
  by_cases he0 : e = 0
  · intro y _; simp [he0]
  by_contra hne
  let n' : Submodule ℝ N := LieAlgebra.derivedSeries ℝ N 1
  let v : Submodule ℝ N := B.orthogonal n'
  have ⟨_, _, hev⟩ := lemma_skewonn'_a hSymm hh hGO hdeg1 he_mem
  obtain ⟨n₀, e₁, em1, eMid, u, V, W, a, hn₀_le, hn₀_sup, hn₀_disj, he_n₀,
    he₁_n₀, hem1_n₀, heMid_n₀, hspan_n₀, _, hmm, h1m, horth_mid, _,
    huL, _, huu_pos, hTf, hee1, heem1, heL⟩ :=
    lemma_skewonn'_b hSymm hh hGO hdeg1 hsig1 he_mem he0 hne
  have hB_n₀_nd := restrict_n0_nondegenerate hSymm hdeg1 he_mem he0 hn₀_le hn₀_sup hn₀_disj
  have hnd_orth := B.nondegenerate_restrict_orthogonal_of_isCompl hSymm.isRefl hnd
    (B.isCompl_orthogonal_of_restrict_nondegenerate hSymm.isRefl hB_n₀_nd)
  have he_orth : e ∈ B.orthogonal n₀ := B.mem_orthogonal_iff.mpr fun x hx ↦
    (B.mem_orthogonal_iff.mp he_mem.2) x (hn₀_le hx)
  obtain ⟨⟨f, hf_orth⟩, _, hef_ip⟩ := exists_hyperbolic_complement
    (hSymm.restrict (B.orthogonal n₀)) hnd_orth (e := ⟨e, he_orth⟩)
    (fun h0 ↦ he0 (congrArg Subtype.val h0)) ((B.mem_orthogonal_iff.mp he_mem.2) e he_mem.1)
  have hfe_ip : B f e = 1 := by rw [hSymm.eq]; exact hef_ip
  have hfn₀ : ∀ x ∈ n₀, B f x = 0 := fun x hx ↦ by
    rw [hSymm.eq]; exact (B.mem_orthogonal_iff.mp hf_orth) x hx
  have ⟨_, hfev, hffev, hfffe⟩ := lemma_fe hSymm hnd hh hGO hdeg1 he_mem he0
    hn₀_le hn₀_sup he_n₀ he₁_n₀ hem1_n₀ heMid_n₀ hspan_n₀ hmm h1m horth_mid
    huL huu_pos hTf hee1 heem1 heL hfn₀ hfe_ip
  -- Frattini generation: Vgen = ℝ f ⊔ v generates N
  let Vgen : Submodule ℝ N := (ℝ ∙ f) ⊔ v
  have hV_sup : Vgen ⊔ n' = ⊤ := by
    have hrearr : Vgen ⊔ n' = (ℝ ∙ f) ⊔ (n' ⊔ v) := by
      simp only [Vgen, sup_assoc, sup_comm v n']
    rw [hrearr]
    exact span_f_sup_m1_eq_top hSymm hnd hdeg1 he_mem he0 hfe_ip
  have hV_gen : LieSubalgebra.lieSpan ℝ N (Vgen : Set N) = ⊤ :=
    lieSpan_eq_top_of_sup_derivedSeries_eq_top hV_sup
  -- Step 1: z₂ = [f, [f, e]] is central in N
  let z₂ : N := ⁅f, ⁅f, e⁆⁆
  have hz₂_central : ∀ x : N, ⁅z₂, x⁆ = 0 := by
    apply lie_eq_zero_of_lieSpan_eq_top hV_gen
    intro w hw
    rcases Submodule.mem_sup.mp hw with ⟨a₀, ha₀, Y, hY, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha₀
    rw [lie_add, lie_smul, ← lie_skew z₂ f, hfffe, neg_zero, smul_zero, zero_add,
      ← lie_skew z₂ Y, hffev Y hY, neg_zero]
  -- Step 2: [[f, e], N] ≤ ℝ z₂, hence [[f, e], n'] = 0
  let S₁ : LieSubalgebra ℝ N :=
    { toSubmodule :=
        { carrier := {x : N | ⁅⁅f, e⁆, x⁆ ∈ ℝ ∙ z₂}
          add_mem' := fun hx hy ↦ by
            change ⁅⁅f, e⁆, _⁆ ∈ ℝ ∙ z₂; rw [lie_add]; exact Submodule.add_mem _ hx hy
          zero_mem' := by change ⁅⁅f, e⁆, 0⁆ ∈ ℝ ∙ z₂; rw [lie_zero]; exact Submodule.zero_mem _
          smul_mem' := fun r x hx ↦ by
            change ⁅⁅f, e⁆, r • x⁆ ∈ ℝ ∙ z₂; rw [lie_smul]; exact Submodule.smul_mem _ r hx }
      lie_mem' := fun {a b} ha hb ↦ by
        change ⁅⁅f, e⁆, ⁅a, b⁆⁆ ∈ ℝ ∙ z₂
        obtain ⟨ca, hca⟩ := Submodule.mem_span_singleton.mp ha
        obtain ⟨cb, hcb⟩ := Submodule.mem_span_singleton.mp hb
        rw [leibniz_lie, ← hca, ← hcb, smul_lie, lie_smul, hz₂_central b,
          ← lie_skew a z₂, hz₂_central a, neg_zero, smul_zero, smul_zero, add_zero]
        exact Submodule.zero_mem _ }
  have hS₁_top : S₁ = ⊤ := by
    rw [← top_le_iff, ← hV_gen, LieSubalgebra.lieSpan_le]
    intro w hw
    rcases Submodule.mem_sup.mp hw with ⟨a₀, ha₀, Y, hY, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha₀
    change ⁅⁅f, e⁆, r • f + Y⁆ ∈ ℝ ∙ z₂
    rw [lie_add, lie_smul, (hfev Y hY).2, add_zero, ← lie_skew ⁅f, e⁆ f]
    exact Submodule.smul_mem _ r (Submodule.neg_mem _ (Submodule.mem_span_singleton_self z₂))
  have hfe_n' : ∀ X ∈ n', ⁅⁅f, e⁆, X⁆ = 0 := by
    intro X hX
    change X ∈ (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) at hX
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hX
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by rw [lie_add, hx, hy,
      add_zero])
      (fun r x _ hx ↦ by rw [lie_smul, hx, smul_zero]) hX
    rintro _ ⟨a, b, rfl⟩
    have ha : a ∈ S₁ := by rw [hS₁_top]; trivial
    have hb : b ∈ S₁ := by rw [hS₁_top]; trivial
    obtain ⟨ca, hca⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨cb, hcb⟩ := Submodule.mem_span_singleton.mp hb
    rw [leibniz_lie, ← hca, ← hcb, smul_lie, lie_smul, hz₂_central b,
      ← lie_skew a z₂, hz₂_central a, neg_zero, smul_zero, smul_zero, add_zero]
  -- Step 3: I = {x | [e, x] = 0 ∧ [[f, e], x] = 0} is a Lie ideal containing [Vgen, Vgen]
  let I_sub : Submodule ℝ N :=
    { carrier := {x : N | ⁅e, x⁆ = 0 ∧ ⁅⁅f, e⁆, x⁆ = 0}
      add_mem' := fun hx hy ↦ ⟨by rw [lie_add, hx.1, hy.1, add_zero],
        by rw [lie_add, hx.2, hy.2, add_zero]⟩
      zero_mem' := ⟨lie_zero e, lie_zero ⁅f, e⁆⟩
      smul_mem' := fun r x hx ↦ ⟨by rw [lie_smul, hx.1, smul_zero],
        by rw [lie_smul, hx.2, smul_zero]⟩ }
  let T₀ : LieSubalgebra ℝ N :=
    { toSubmodule :=
        { carrier := {a : N | ∀ x ∈ I_sub, ⁅a, x⁆ ∈ I_sub}
          add_mem' := fun ha hb x hx ↦ by rw [add_lie]; exact I_sub.add_mem (ha x hx) (hb x hx)
          zero_mem' := fun x _ ↦ by rw [zero_lie]; exact I_sub.zero_mem
          smul_mem' := fun r a ha x hx ↦ by rw [smul_lie]; exact I_sub.smul_mem r (ha x hx) }
      lie_mem' := fun {a b} ha hb x hx ↦ by
        rw [lie_lie]; exact I_sub.sub_mem (ha _ (hb x hx)) (hb _ (ha x hx)) }
  have hT₀_top : T₀ = ⊤ := by
    rw [← top_le_iff, ← hV_gen, LieSubalgebra.lieSpan_le]
    intro w hw x hx
    rcases Submodule.mem_sup.mp hw with ⟨a₀, ha₀, Y, hY, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha₀
    refine ⟨?_, hfe_n' _ (lie_mem_derived_one _ _)⟩
    rw [add_lie, smul_lie, lie_add, lie_smul]
    have h1 : ⁅e, ⁅f, x⁆⁆ = 0 := by
      rw [leibniz_lie, hx.1, lie_zero, add_zero, ← lie_skew e f, neg_lie, hx.2, neg_zero]
    have h2 : ⁅e, ⁅Y, x⁆⁆ = 0 := by
      rw [leibniz_lie, hev Y hY, zero_lie, hx.1, lie_zero, add_zero]
    rw [h1, h2, smul_zero, add_zero]
  let I : LieIdeal ℝ N :=
    { toSubmodule := I_sub
      lie_mem := fun {a x} hx ↦ (hT₀_top ▸ trivial : a ∈ T₀) x hx }
  have hn'_le_I : LieAlgebra.derivedSeries ℝ N 1 ≤ I := by
    apply derivedSeries_one_le_ideal_of_lieSpan_eq_top hV_gen I
    intro u₁ hu₁ u₂ hu₂
    refine ⟨?_, hfe_n' _ (lie_mem_derived_one u₁ u₂)⟩
    rcases Submodule.mem_sup.mp hu₁ with ⟨a₁, ha₁, Y₁, hY₁, rfl⟩
    obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp ha₁
    rcases Submodule.mem_sup.mp hu₂ with ⟨a₂, ha₂, Y₂, hY₂, rfl⟩
    obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp ha₂
    have hbr : ⁅r₁ • f + Y₁, r₂ • f + Y₂⁆ = r₁ • ⁅f, Y₂⁆ - r₂ • ⁅f, Y₁⁆ + ⁅Y₁, Y₂⁆ := by
      rw [add_lie, lie_add, lie_add, smul_lie, lie_smul, lie_self, smul_zero, smul_zero,
        zero_add, smul_lie, lie_smul, ← lie_skew Y₁ f, smul_neg, sub_eq_add_neg]; abel
    have heY12 : ⁅e, ⁅Y₁, Y₂⁆⁆ = 0 := by
      rw [leibniz_lie, hev Y₁ hY₁, zero_lie, hev Y₂ hY₂, lie_zero, add_zero]
    rw [hbr, lie_add, lie_sub, lie_smul, lie_smul, (hfev Y₂ hY₂).1, (hfev Y₁ hY₁).1, heY12]; simp
  apply hne
  intro y hy
  rcases Submodule.mem_sup.mp hy with ⟨X, hX, Y, hY, rfl⟩
  rw [lie_add, (hn'_le_I hX).1, hev Y hY, add_zero]

/-- Degeneracy-$1$, negative-index-$1$ case: if $B|_{\mathfrak{n}'}$ has degeneracy $1$ and
negative index $1$, then $(\mathfrak{n}' \cap \mathfrak{v}, \mathfrak{n}' + \mathfrak{v})$ is a
double-extension reduction pair. -/
theorem doubleExt_deg_one_index_one [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm) (hnd : B.Nondegenerate)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h)
    (hdeg1 : Module.finrank ℝ ((LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
      B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) : Submodule ℝ N) = 1)
    (hsig1 : sigNeg (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)).toQuadraticMap =
      1) :
    IsDoubleExtensionPair B h
      ((LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
        B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
      ((LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊔
        B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)) := by
  let n' : Submodule ℝ N := LieAlgebra.derivedSeries ℝ N 1
  let v : Submodule ℝ N := B.orthogonal n'
  have hinvN' : IsAdInvariant h n' := isAdInvariant_derivedSeries_one h
  have hinvV : IsAdInvariant h v := isAdInvariant_orthogonal hh hinvN'
  have hdim_sum : Module.finrank ℝ (n' ⊔ v : Submodule ℝ N) +
      Module.finrank ℝ (n' ⊓ v : Submodule ℝ N) = Module.finrank ℝ N := by
    rw [Submodule.finrank_sup_add_finrank_inf_eq, B.finrank_orthogonal hnd n']
    have := Submodule.finrank_le n'; omega
  rw [isDoubleExtensionPair_iff]
  refine ⟨inf_le_left, le_sup_left, isAdInvariant_sup hinvN' hinvV,
    isAdInvariant_inf hinvN' hinvV, ?_, fun e he y hy ↦
      proposition_em1_center hSymm hnd hh hGO hdeg1 hsig1 he y hy, hdim_sum⟩
  intro x hx y hy
  rcases Submodule.mem_sup.mp hy with ⟨X, hX, Y, hY, rfl⟩
  rw [map_add, hSymm.eq x X, (B.mem_orthogonal_iff.mp hx.2) X hX,
    (B.mem_orthogonal_iff.mp hY) x hx.1, add_zero]

end LemmaFEAndProp

/-! ### Section 4: Double-extension structure theorem for degenerate derived algebra -/

section TheoremTwo

variable {N : Type*} [LieRing N] [LieAlgebra ℝ N]

/-- Double-extension theorem for degenerate derived algebras: if $(N, B, \mathfrak{h})$ is a
trans-Lorentz $G$-geodesic orbit nilpotent Lie algebra whose derived algebra $\mathfrak{n}'$ is
degenerate, then $(\mathfrak{n}, B)$ admits a double-extension reduction pair
$(\mathfrak{e}, \mathfrak{m}_1)$ such that either:
* $\dim \mathfrak{e} = 1$ ($2$-dimensional double extension) and the quotient metric Lie algebra
  $(\mathfrak{m}_0, B_0)$ is a Lorentz geodesic orbit nilpotent Lie algebra, or
* $\dim \mathfrak{e} = 2$ ($4$-dimensional double extension) and $(\mathfrak{m}_0, B_0)$ is a
  Riemannian geodesic orbit nilpotent Lie algebra. -/
theorem theorem_deg_derived [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hB : IsTransLorentzMetric B)
    (hdeg : ¬ (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)).Nondegenerate)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) :
    ∃ (e m1 : Submodule ℝ N) (hp : IsDoubleExtensionPair B h e m1),
      ((Module.finrank ℝ e = 1 ∧
          IsLorentzMetric (doubleExtQuotientForm (isTransLorentzMetric_iff.mp hB).1 hp)) ∨
       (Module.finrank ℝ e = 2 ∧
          IsRiemannianMetric (doubleExtQuotientForm (isTransLorentzMetric_iff.mp hB).1 hp))) ∧
      IsGeodesicOrbit (doubleExtQuotientForm (isTransLorentzMetric_iff.mp hB).1 hp)
        (LieDerivation.bilinSkewSubalgebra
          (doubleExtQuotientForm (isTransLorentzMetric_iff.mp hB).1 hp)) := by
  have hSymm : B.IsSymm := (isTransLorentzMetric_iff.mp hB).1
  have hnd : B.Nondegenerate := (isTransLorentzMetric_iff.mp hB).2.1
  have hsig2 : sigNeg B.toQuadraticMap = 2 := (isTransLorentzMetric_iff.mp hB).2.2
  let n' : Submodule ℝ N := LieAlgebra.derivedSeries ℝ N 1
  let v : Submodule ℝ N := B.orthogonal n'
  let o : Submodule ℝ N := n' ⊓ v
  let s : Submodule ℝ N := n' ⊔ v
  have ho_pos : 1 ≤ Module.finrank ℝ o := by
    have hker_ne : LinearMap.ker (B.restrict n') ≠ ⊥ :=
      fun hbot ↦ hdeg ((BilinForm.nondegenerate_iff_ker_eq_bot).mpr hbot)
    have hpos : 0 < Module.finrank ℝ (LinearMap.ker (B.restrict n')) :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hker_ne)
    rw [finrank_ker_restrict_eq_inf_orthogonal hSymm n'] at hpos; exact hpos
  have hwitt := finrank_rad_add_sigNeg_le hSymm hnd n'
  rw [hsig2] at hwitt
  have hwrap : ∀ (e m1 : Submodule ℝ N) (hp : IsDoubleExtensionPair B h e m1),
      (Module.finrank ℝ e = 1 ∨ Module.finrank ℝ e = 2) →
      ∃ (e' m1' : Submodule ℝ N) (hp' : IsDoubleExtensionPair B h e' m1'),
        ((Module.finrank ℝ e' = 1 ∧
            IsLorentzMetric (doubleExtQuotientForm hSymm hp')) ∨
         (Module.finrank ℝ e' = 2 ∧
            IsRiemannianMetric (doubleExtQuotientForm hSymm hp'))) ∧
        IsGeodesicOrbit (doubleExtQuotientForm hSymm hp')
          (LieDerivation.bilinSkewSubalgebra (doubleExtQuotientForm hSymm hp')) := by
    intro e m1 hp hdim
    obtain ⟨hS0, hnd0, _, hneg0, hGO0⟩ := lemma_doubleExtension hSymm hnd hh hGO hp
    refine ⟨e, m1, hp, ?_, hGO0⟩
    rcases hdim with h1 | h2
    · exact Or.inl ⟨h1, isLorentzMetric_iff.mpr ⟨hS0, hnd0, by omega⟩⟩
    · exact Or.inr ⟨h2, isRiemannianMetric_iff.mpr ⟨hS0, hnd0, by omega⟩⟩
  have hcases :
      (Module.finrank ℝ o = 1 ∧ sigNeg (B.restrict n').toQuadraticMap = 0) ∨
      (Module.finrank ℝ o = 2 ∧ sigNeg (B.restrict n').toQuadraticMap = 0) ∨
      (Module.finrank ℝ o = 1 ∧ sigNeg (B.restrict n').toQuadraticMap = 1) := by
    change Module.finrank ℝ o + sigNeg (B.restrict n').toQuadraticMap ≤ 2 at hwitt; omega
  rcases hcases with ⟨hdeg1, hsemi⟩ | ⟨hdeg2, _⟩ | ⟨hdeg1, hsig1⟩
  · exact hwrap o s (doubleExt_deg_one_semidef hSymm hnd hh hGO hdeg1 hsemi) (Or.inl hdeg1)
  · have hsemi_s : sigNeg (B.restrict s).toQuadraticMap = 0 := by
      have horth_s : B.orthogonal s = o := by
        have hle : o ≤ B.orthogonal s := fun x hx ↦ B.mem_orthogonal_iff.mpr fun y hy ↦ by
          rcases Submodule.mem_sup.mp hy with ⟨X, hX, Y, hY, rfl⟩
          rw [map_add, LinearMap.add_apply, (B.mem_orthogonal_iff.mp hx.2) X hX,
            hSymm.eq Y x, (B.mem_orthogonal_iff.mp hY) x hx.1, add_zero]
        have hdim_sum : Module.finrank ℝ s + Module.finrank ℝ o = Module.finrank ℝ N := by
          rw [Submodule.finrank_sup_add_finrank_inf_eq, B.finrank_orthogonal hnd n']
          have := Submodule.finrank_le n'; omega
        have hdim : Module.finrank ℝ o = Module.finrank ℝ (B.orthogonal s) := by
          rw [B.finrank_orthogonal hnd s]; omega
        exact (Submodule.eq_of_le_of_finrank_eq hle hdim).symm
      have hrad_s : s ⊓ B.orthogonal s = o := by
        rw [horth_s]; exact inf_eq_right.mpr (inf_le_left.trans le_sup_left)
      have hwitt_s := finrank_rad_add_sigNeg_le hSymm hnd s
      rw [hrad_s, hdeg2, hsig2] at hwitt_s; omega
    rcases doubleExt_deg_two_semidef hSymm hnd hh hGO hdeg2 hsemi_s with hp2 | ⟨e, m1, hp1, hdim1⟩
    · exact hwrap o s hp2 (Or.inr hdeg2)
    · exact hwrap e m1 hp1 (Or.inl hdim1)
  · exact hwrap o s (doubleExt_deg_one_index_one hSymm hnd hh hGO hdeg1 hsig1) (Or.inl hdeg1)

end TheoremTwo

end Papers.arxiv_2307_07937

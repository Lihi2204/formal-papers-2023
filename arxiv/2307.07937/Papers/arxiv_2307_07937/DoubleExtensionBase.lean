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

public import Papers.arxiv_2307_07937.Defs
public import Papers.arxiv_2307_07937.SkewTriangularLorentz

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Double-Extension Reduction and Semidefinite Degenerate Cases

This module formalizes Lemma `l:de` and the first two degenerate cases of Section 3 (`s:double`) of
Chen–Nikolayevsky–Wolf–Zhang (`arXiv:2307.07937`) under standard Lean axioms:

* Symmetry, nondegeneracy, inertia signature reduction, nilpotency, and the geodesic orbit property
  for the quotient metric Lie algebra $(\mathfrak{m}_0, \langle \cdot, \cdot \rangle_0)$ of a
  double-extension reduction pair (`l:de`).
* Nilpotent skew-adjoint endomorphisms on positive semidefinite spaces map into the radical.
* Case 1 (`doubleExt_deg_one_semidef`): degeneracy $1$ and semidefinite derived algebra.
* Case 2 (`doubleExt_deg_two_semidef`): degeneracy $2$ and semidefinite $\mathfrak{n}' +
  (\mathfrak{n}')^\perp$.

## Main declarations

* `Papers.arxiv_2307_07937.doubleExtQuotient_isNilpotent`
* `Papers.arxiv_2307_07937.doubleExtQuotientForm_isSymm`
* `Papers.arxiv_2307_07937.doubleExtQuotientForm_nondegenerate`
* `Papers.arxiv_2307_07937.doubleExtQuotientForm_sigPos`
* `Papers.arxiv_2307_07937.doubleExtQuotientForm_sigNeg`
* `Papers.arxiv_2307_07937.lemma_doubleExtension`
* `Papers.arxiv_2307_07937.lie_eq_zero_of_mem_span_singleton`
* `Papers.arxiv_2307_07937.apply_mem_inf_orthogonal_of_isNilpotent_of_skew_semidef`
* `Papers.arxiv_2307_07937.doubleExt_deg_one_semidef`
* `Papers.arxiv_2307_07937.doubleExt_deg_two_semidef`

## Source correspondence

In `main.tex` (`arXiv:2307.07937`, Section 3):
* Lemma `l:de` (L673–710): `doubleExtQuotientForm_isSymm`, `doubleExtQuotientForm_nondegenerate`,
  `doubleExtQuotientForm_sigPos`, `doubleExtQuotientForm_sigNeg`, `lemma_doubleExtension`.
* Case 1 (L712): `doubleExt_deg_one_semidef`.
* Case 2 (L714): `doubleExt_deg_two_semidef`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_07937

open LinearMap (BilinForm)

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Section 1: Nilpotent eigenvector and semidefinite skew-adjoint helpers -/

section NilpotentSemidefHelpers

/-- In a nilpotent real Lie algebra, if $[T, e] \in \mathbb{R} e$, then $[T, e] = 0$. -/
theorem lie_eq_zero_of_mem_span_singleton {N : Type*} [LieRing N] [LieAlgebra ℝ N]
    [LieRing.IsNilpotent N] {T e : N} (hmem : ⁅T, e⁆ ∈ ℝ ∙ e) :
    ⁅T, e⁆ = 0 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  by_cases he : e = 0
  · simp [he]
  · obtain ⟨k, hk⟩ := LieModule.isNilpotent_toEnd_of_isNilpotent (R := ℝ) (L := N) (M := N) T
    have hpow : ∀ m : ℕ, ((LieModule.toEnd ℝ N N T) ^ m) e = (c ^ m) • e := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul]
        change (c ^ m) • ⁅T, e⁆ = (c ^ (m + 1)) • e
        rw [← hc, smul_smul, pow_succ]
    have h0 : (c ^ k) • e = 0 := by
      rw [← hpow k, hk, LinearMap.zero_apply]
    have hc0 : c = 0 := by
      by_contra hc'
      exact pow_ne_zero k hc' ((smul_eq_zero.mp h0).resolve_right he)
    rw [← hc, hc0, zero_smul]

/-- Symmetric form of `lie_eq_zero_of_mem_span_singleton`: if $[e, T] \in \mathbb{R} e$, then
$[e, T] = 0$. -/
theorem lie_eq_zero_of_mem_span_singleton_left {N : Type*} [LieRing N] [LieAlgebra ℝ N]
    [LieRing.IsNilpotent N] {T e : N} (hmem : ⁅e, T⁆ ∈ ℝ ∙ e) :
    ⁅e, T⁆ = 0 := by
  have hmem' : ⁅T, e⁆ ∈ ℝ ∙ e := by
    rw [← lie_skew]
    exact Submodule.neg_mem _ hmem
  have h0 := lie_eq_zero_of_mem_span_singleton hmem'
  rw [← lie_skew, h0, neg_zero]

/-- On a finite-dimensional real space with a symmetric bilinear form whose restriction to a
subspace $W$ is positive semidefinite ($\mathrm{sigNeg}(B|_W) = 0$), every nilpotent
$B|_W$-skew-adjoint endomorphism of $W$ maps $W$ into its radical $W \cap W^\perp$. -/
theorem apply_mem_inf_orthogonal_of_isNilpotent_of_skew_semidef {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] {B : BilinForm ℝ V} (hSymm : B.IsSymm)
    {W : Submodule ℝ V} (hsemi : sigNeg (B.restrict W).toQuadraticMap = 0)
    {f : Module.End ℝ W} (hnilp : IsNilpotent f)
    (hskew : ∀ x y : W, B (f x).1 y.1 + B x.1 (f y).1 = 0) (x : W) :
    (f x).1 ∈ W ⊓ B.orthogonal W := by
  let K : Submodule ℝ W := LinearMap.ker (B.restrict W)
  have hfK : ∀ u ∈ K, f u ∈ K := by
    intro u hu
    rw [LinearMap.mem_ker] at hu ⊢
    ext y
    change B (f u).1 y.1 = 0
    have h1 : B u.1 (f y).1 = 0 := by
      have := LinearMap.congr_fun hu (f y)
      simpa using this
    have h2 := hskew u y
    linarith
  let fQ : Module.End ℝ (W ⧸ K) := Submodule.mapQ K K f (fun u hu ↦ hfK u hu)
  have hfQ_mk : ∀ u : W, fQ (Submodule.Quotient.mk u) = Submodule.Quotient.mk (f u) := fun _ ↦ rfl
  let step1 : W →ₗ[ℝ] ((W ⧸ K) →ₗ[ℝ] ℝ) :=
    (Submodule.liftQ K (B.restrict W).flip (by
      intro y hy
      ext u
      change B u.1 y.1 = 0
      rw [hSymm.eq]
      have := LinearMap.congr_fun hy u
      simpa using this)).flip
  let BQ : BilinForm ℝ (W ⧸ K) :=
    Submodule.liftQ K step1 (by
      intro u hu
      ext y
      change B u.1 y.1 = 0
      have := LinearMap.congr_fun hu y
      simpa using this)
  have hBQ_symm : BQ.IsSymm := ⟨fun p q ↦ by
    induction p using Submodule.Quotient.induction_on with
    | H u =>
      induction q using Submodule.Quotient.induction_on with
      | H y => exact hSymm.eq u.1 y.1⟩
  have hBQ_nd : BQ.Nondegenerate := by
    refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩
    · induction p using Submodule.Quotient.induction_on with
      | H u =>
        rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
        ext y
        exact hp (Submodule.Quotient.mk y)
    · induction q using Submodule.Quotient.induction_on with
      | H y =>
        rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
        ext u
        change B y.1 u.1 = 0
        rw [hSymm.eq]
        exact hq (Submodule.Quotient.mk u)
  have hBQ_nonneg : ∀ q : W ⧸ K, 0 ≤ BQ.toQuadraticMap q := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H u =>
      change 0 ≤ (B.restrict W).toQuadraticMap u
      exact (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero _).mpr hsemi u
  have hBQ_riem : IsRiemannianMetric BQ :=
    isRiemannianMetric_iff.mpr ⟨hBQ_symm, hBQ_nd,
      (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero _).mp hBQ_nonneg⟩
  have hfQ_nilp : IsNilpotent fQ := by
    obtain ⟨k, hk⟩ := hnilp
    refine ⟨k, ?_⟩
    ext u
    have hpow : ∀ m : ℕ, (fQ ^ m) (Submodule.Quotient.mk u) =
        Submodule.Quotient.mk ((f ^ m) u) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, hfQ_mk, pow_succ', mul_apply_eq_comp]
    change (fQ ^ k) (Submodule.Quotient.mk u) = 0
    rw [hpow k, hk, LinearMap.zero_apply, Submodule.Quotient.mk_zero]
  have hfQ_skew : ∀ p q : W ⧸ K, BQ (fQ p) q + BQ p (fQ q) = 0 := by
    intro p q
    induction p using Submodule.Quotient.induction_on with
    | H u =>
      induction q using Submodule.Quotient.induction_on with
      | H y => exact hskew u y
  have hfQ0 : fQ = 0 :=
    end_eq_zero_of_isNilpotent_of_skew_definite hBQ_riem.isDefinite hfQ_nilp hfQ_skew
  have hfxK : f x ∈ K := by
    have h0 : Submodule.Quotient.mk (p := K) (f x) = 0 := by
      rw [← hfQ_mk, hfQ0, LinearMap.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero K).mp h0
  refine ⟨(f x).2, ?_⟩
  change (f x).1 ∈ B.orthogonal W
  rw [B.mem_orthogonal_iff]
  intro y hyW
  rw [hSymm.eq]
  have := LinearMap.congr_fun (LinearMap.mem_ker.mp hfxK) ⟨y, hyW⟩
  simpa using this

end NilpotentSemidefHelpers

/-! ### Section 2: Lemma 6 (`l:de`) — Double-extension quotient properties -/

section DoubleExtensionLemma

variable {N : Type*} [LieRing N] [LieAlgebra ℝ N]

private theorem mem_doubleExtIdeal_iff {B : BilinForm ℝ N}
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} {e m1 : Submodule ℝ N}
    (hp : IsDoubleExtensionPair B h e m1) (x : N) :
    x ∈ doubleExtIdeal hp ↔ x ∈ m1 := by
  change x ∈ (doubleExtIdeal hp).toSubmodule ↔ x ∈ m1
  rw [coe_doubleExtIdeal hp]

/-- For a double-extension pair $(\mathfrak{e}, \mathfrak{m}_1)$ in a nondegenerate symmetric space,
$\mathfrak{m}_1 = \mathfrak{e}^\perp$. -/
theorem doubleExt_m1_eq_orthogonal [FiniteDimensional ℝ N] {B : BilinForm ℝ N}
    (hnd : B.Nondegenerate) {h : LieSubalgebra ℝ (LieDerivation ℝ N N)}
    {e m1 : Submodule ℝ N} (hp : IsDoubleExtensionPair B h e m1) :
    m1 = B.orthogonal e := by
  have hp' := isDoubleExtensionPair_iff.mp hp
  have hle : m1 ≤ B.orthogonal e := by
    intro y hy
    rw [B.mem_orthogonal_iff]
    intro x hx
    exact hp'.2.2.2.2.1 x hx y hy
  have hdim : Module.finrank ℝ m1 = Module.finrank ℝ (B.orthogonal e) := by
    have h1 := B.finrank_orthogonal hnd e
    have h2 := hp'.2.2.2.2.2.2
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle hdim

/-- For a double-extension pair $(\mathfrak{e}, \mathfrak{m}_1)$ in a nondegenerate symmetric space,
$\mathfrak{m}_1^\perp = \mathfrak{e}$. -/
theorem doubleExt_orthogonal_m1 [FiniteDimensional ℝ N] {B : BilinForm ℝ N}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) {h : LieSubalgebra ℝ (LieDerivation ℝ N N)}
    {e m1 : Submodule ℝ N} (hp : IsDoubleExtensionPair B h e m1) :
    B.orthogonal m1 = e := by
  rw [doubleExt_m1_eq_orthogonal hnd hp]
  exact B.orthogonal_orthogonal hnd hSymm.isRefl e

/-- The quotient Lie algebra $\mathfrak{m}_0 = \mathfrak{m}_1 / \mathfrak{e}$ of a nilpotent Lie
algebra is nilpotent. -/
theorem doubleExtQuotient_isNilpotent [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} {h : LieSubalgebra ℝ (LieDerivation ℝ N N)}
    {e m1 : Submodule ℝ N} (hp : IsDoubleExtensionPair B h e m1) :
    LieRing.IsNilpotent (doubleExtQuotient hp) := by
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff ℝ N N).mp inferInstance
  change LieModule.IsNilpotent (doubleExtQuotient hp) (doubleExtQuotient hp)
  rw [LieModule.isNilpotent_iff ℝ]
  refine ⟨k, ?_⟩
  let q : doubleExtIdeal hp →ₗ⁅ℝ⁆ doubleExtQuotient hp := (doubleExtCenterIdeal hp).mkQ
  have hmap : ∀ m : ℕ, ∀ x : doubleExtQuotient hp,
      x ∈ LieModule.lowerCentralSeries ℝ (doubleExtQuotient hp) (doubleExtQuotient hp) m →
      ∃ y : doubleExtIdeal hp, q y = x ∧
        y.1 ∈ LieModule.lowerCentralSeries ℝ N N m := by
    intro m
    induction m with
    | zero =>
      intro x _
      obtain ⟨y, rfl⟩ := LieIdeal.surjective_mkQ (doubleExtCenterIdeal hp) x
      exact ⟨y, rfl, by rw [LieModule.lowerCentralSeries_zero]; trivial⟩
    | succ m ih =>
      intro x hx
      rw [LieModule.lowerCentralSeries_succ] at hx
      let S : LieIdeal ℝ (doubleExtQuotient hp) :=
        { toSubmodule :=
            ((LieModule.lowerCentralSeries ℝ N N (m + 1) : Submodule ℝ N).comap
              (doubleExtIdeal hp).toSubmodule.subtype).map q.toLinearMap
          lie_mem := by
            intro a z hz
            obtain ⟨a', rfl⟩ := LieIdeal.surjective_mkQ (doubleExtCenterIdeal hp) a
            rcases hz with ⟨y, hy, rfl⟩
            refine ⟨⁅a', y⁆, ?_, q.map_lie a' y⟩
            change ⁅a'.1, y.1⁆ ∈ LieModule.lowerCentralSeries ℝ N N (m + 1)
            exact (LieModule.lowerCentralSeries ℝ N N (m + 1)).lie_mem hy }
      have hle : ⁅(⊤ : LieIdeal ℝ (doubleExtQuotient hp)),
          LieModule.lowerCentralSeries ℝ (doubleExtQuotient hp) (doubleExtQuotient hp) m⁆ ≤ S := by
        rw [LieSubmodule.lie_le_iff]
        intro a _ b hb
        obtain ⟨a', rfl⟩ := LieIdeal.surjective_mkQ (doubleExtCenterIdeal hp) a
        obtain ⟨b', rfl, hb'⟩ := ih b hb
        refine ⟨⁅a', b'⁆, ?_, q.map_lie a' b'⟩
        change ⁅a'.1, b'.1⁆ ∈ LieModule.lowerCentralSeries ℝ N N (m + 1)
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie trivial hb'
      rcases hle hx with ⟨y, hy, rfl⟩
      exact ⟨y, rfl, hy⟩
  rw [eq_bot_iff]
  intro x hx
  rw [LieSubmodule.mem_bot]
  obtain ⟨y, rfl, hy⟩ := hmap k x hx
  rw [hk] at hy
  have hy0 : y = 0 := Subtype.ext ((LieSubmodule.mem_bot _).mp hy)
  rw [hy0, map_zero]

/-- Symmetry of the induced bilinear form $\langle \cdot, \cdot \rangle_0$ on
$\mathfrak{m}_0 = \mathfrak{m}_1 / \mathfrak{e}$. -/
theorem doubleExtQuotientForm_isSymm {B : BilinForm ℝ N} (hSymm : B.IsSymm)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} {e m1 : Submodule ℝ N}
    (hp : IsDoubleExtensionPair B h e m1) :
    (doubleExtQuotientForm hSymm hp).IsSymm :=
  ⟨fun p q ↦ by
    obtain ⟨x, rfl⟩ := LieIdeal.surjective_mkQ (doubleExtCenterIdeal hp) p
    obtain ⟨y, rfl⟩ := LieIdeal.surjective_mkQ (doubleExtCenterIdeal hp) q
    change doubleExtQuotientForm hSymm hp (LieSubmodule.Quotient.mk x)
        (LieSubmodule.Quotient.mk y) =
      doubleExtQuotientForm hSymm hp (LieSubmodule.Quotient.mk y) (LieSubmodule.Quotient.mk x)
    rw [doubleExtQuotientForm_mk, doubleExtQuotientForm_mk]
    exact hSymm.eq x.1 y.1⟩

/-- Nondegeneracy of $\langle \cdot, \cdot \rangle_0$ on
$\mathfrak{m}_0 = \mathfrak{m}_1 / \mathfrak{e}$. -/
theorem doubleExtQuotientForm_nondegenerate [FiniteDimensional ℝ N] {B : BilinForm ℝ N}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) {h : LieSubalgebra ℝ (LieDerivation ℝ N N)}
    {e m1 : Submodule ℝ N} (hp : IsDoubleExtensionPair B h e m1) :
    (doubleExtQuotientForm hSymm hp).Nondegenerate := by
  have horth := doubleExt_orthogonal_m1 hSymm hnd hp
  refine ⟨fun p hp0 ↦ ?_, fun q hq0 ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := LieIdeal.surjective_mkQ (doubleExtCenterIdeal hp) p
    rw [LieIdeal.mkQ_eq_zero, mem_doubleExtCenterIdeal_iff]
    have hmem : x.1 ∈ B.orthogonal m1 := by
      rw [B.mem_orthogonal_iff]
      intro y hy
      rw [hSymm.eq]
      have h1 := hp0 (LieSubmodule.Quotient.mk ⟨y, (mem_doubleExtIdeal_iff hp y).mpr hy⟩)
      simpa [doubleExtQuotientForm_mk] using h1
    exact horth ▸ hmem
  · obtain ⟨y, rfl⟩ := LieIdeal.surjective_mkQ (doubleExtCenterIdeal hp) q
    rw [LieIdeal.mkQ_eq_zero, mem_doubleExtCenterIdeal_iff]
    have hmem : y.1 ∈ B.orthogonal m1 := by
      rw [B.mem_orthogonal_iff]
      intro x hx
      have h1 := hq0 (LieSubmodule.Quotient.mk ⟨x, (mem_doubleExtIdeal_iff hp x).mpr hx⟩)
      simpa [doubleExtQuotientForm_mk] using h1
    exact horth ▸ hmem

private theorem doubleExtQuotientForm_sig_both [FiniteDimensional ℝ N] {B : BilinForm ℝ N}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) {h : LieSubalgebra ℝ (LieDerivation ℝ N N)}
    {e m1 : Submodule ℝ N} (hp : IsDoubleExtensionPair B h e m1) :
    sigPos (doubleExtQuotientForm hSymm hp).toQuadraticMap + Module.finrank ℝ e =
      sigPos B.toQuadraticMap ∧
    sigNeg (doubleExtQuotientForm hSymm hp).toQuadraticMap + Module.finrank ℝ e =
      sigNeg B.toQuadraticMap := by
  have hp' := isDoubleExtensionPair_iff.mp hp
  let B₀ := doubleExtQuotientForm hSymm hp
  have hB₀_nd : B₀.Nondegenerate := doubleExtQuotientForm_nondegenerate hSymm hnd hp
  let e₁ : Submodule ℝ (doubleExtIdeal hp) := (doubleExtCenterIdeal hp).toSubmodule
  obtain ⟨M₀', hcompl'⟩ := Submodule.exists_isCompl e₁
  let M₀ : Submodule ℝ N := M₀'.map (doubleExtIdeal hp).toSubmodule.subtype
  have hM₀_le : M₀ ≤ m1 := by
    rintro _ ⟨x, _, rfl⟩
    exact (mem_doubleExtIdeal_iff hp x.1).mp x.2
  have he_le_m1 : e ≤ m1 := hp'.1.trans hp'.2.1
  have hm1_rank : Module.finrank ℝ (doubleExtIdeal hp) = Module.finrank ℝ m1 := by
    change Module.finrank ℝ (doubleExtIdeal hp).toSubmodule = Module.finrank ℝ m1
    rw [coe_doubleExtIdeal hp]
  have he₁_rank : Module.finrank ℝ e₁ = Module.finrank ℝ e := by
    have hmap : e₁.map (doubleExtIdeal hp).toSubmodule.subtype = e := by
      ext x
      simp only [Submodule.mem_map, Submodule.coe_subtype, e₁]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (mem_doubleExtCenterIdeal_iff hp y).mp hy
      · intro hx
        exact ⟨⟨x, (mem_doubleExtIdeal_iff hp x).mpr (he_le_m1 hx)⟩,
          (mem_doubleExtCenterIdeal_iff hp _).mpr hx, rfl⟩
    have h1 := Submodule.finrank_map_subtype_eq (doubleExtIdeal hp).toSubmodule e₁
    rw [hmap] at h1
    exact h1.symm
  have hM₀_rank : Module.finrank ℝ M₀ + Module.finrank ℝ e = Module.finrank ℝ m1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq e₁ M₀'
    rw [hcompl'.sup_eq_top, hcompl'.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      he₁_rank, hm1_rank] at h1
    have h2 : Module.finrank ℝ M₀ = Module.finrank ℝ M₀' :=
      Submodule.finrank_map_subtype_eq _ _
    omega
  let f : M₀ →ₗ[ℝ] doubleExtQuotient hp :=
    { toFun := fun x ↦ LieSubmodule.Quotient.mk ⟨x.1, (mem_doubleExtIdeal_iff hp x.1).mpr
        (hM₀_le x.2)⟩
      map_add' := fun x y ↦ rfl
      map_smul' := fun r x ↦ rfl }
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro ⟨x, hx⟩ hfx
    rcases hx with ⟨u, huM, rfl⟩
    have hu_ker : u ∈ e₁ := (LieSubmodule.Quotient.mk_eq_zero' (N :=
      doubleExtCenterIdeal hp)).mp hfx
    have hu0 : u = 0 := (Submodule.mem_bot ℝ).mp (hcompl'.inf_eq_bot ▸ ⟨hu_ker, huM⟩)
    apply Subtype.ext
    change (u : N) = 0
    rw [hu0]; rfl
  have hf_surj : Function.Surjective f := by
    intro q
    obtain ⟨u, rfl⟩ := LieIdeal.surjective_mkQ (doubleExtCenterIdeal hp) q
    have hu : u ∈ e₁ ⊔ M₀' := by rw [hcompl'.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hu with ⟨a, ha, b, hb, rfl⟩
    refine ⟨⟨b.1, ⟨b, hb, rfl⟩⟩, ?_⟩
    change (doubleExtCenterIdeal hp).mkQ b = (doubleExtCenterIdeal hp).mkQ (a + b)
    rw [← sub_eq_zero, ← map_sub (doubleExtCenterIdeal hp).mkQ, LieIdeal.mkQ_eq_zero]
    have : b - (a + b) = -a := by abel
    rw [this]
    exact (doubleExtCenterIdeal hp).neg_mem ha
  let eqv : M₀ ≃ₗ[ℝ] doubleExtQuotient hp := LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hQeqv : (B.restrict M₀).toQuadraticMap.Equivalent B₀.toQuadraticMap :=
    ⟨{ toLinearEquiv := eqv
       map_app' := fun x ↦ by
         change B₀ (LieSubmodule.Quotient.mk ⟨x.1, _⟩) (LieSubmodule.Quotient.mk ⟨x.1, _⟩) =
           B x.1 x.1
         exact doubleExtQuotientForm_mk hSymm hp _ _ }⟩
  have hM₀_nd : (B.restrict M₀).Nondegenerate := by
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · apply eqv.injective
      rw [map_zero]
      exact hB₀_nd.1 (eqv x) fun q ↦ by
        obtain ⟨y, rfl⟩ := eqv.surjective q
        change B₀ (LieSubmodule.Quotient.mk ⟨x.1, _⟩) (LieSubmodule.Quotient.mk ⟨y.1, _⟩) = 0
        rw [doubleExtQuotientForm_mk]
        exact hx y
    · apply eqv.injective
      rw [map_zero]
      exact hB₀_nd.2 (eqv y) fun p ↦ by
        obtain ⟨x, rfl⟩ := eqv.surjective p
        change B₀ (LieSubmodule.Quotient.mk ⟨x.1, _⟩) (LieSubmodule.Quotient.mk ⟨y.1, _⟩) = 0
        rw [doubleExtQuotientForm_mk]
        exact hy x
  let H : Submodule ℝ N := B.orthogonal M₀
  have hcomplH : IsCompl M₀ H := B.isCompl_orthogonal_of_restrict_nondegenerate hSymm.isRefl hM₀_nd
  have hH_nd : (B.restrict H).Nondegenerate :=
    B.nondegenerate_restrict_orthogonal_of_isCompl hSymm.isRefl hnd hcomplH
  have hH_dim : Module.finrank ℝ H = 2 * Module.finrank ℝ e := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq M₀ H
    rw [hcomplH.sup_eq_top, hcomplH.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1
    have h2 := hp'.2.2.2.2.2.2
    omega
  have he_le_H : e ≤ H := by
    intro x hx
    rw [B.mem_orthogonal_iff]
    intro y hy
    rw [hSymm.eq]
    exact hp'.2.2.2.2.1 x hx y (hM₀_le hy)
  let eH : Submodule ℝ H := e.comap H.subtype
  have heH_rank : Module.finrank ℝ eH = Module.finrank ℝ e := by
    have hmap : eH.map H.subtype = e := by
      ext x
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, eH]
      exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun hx ↦ ⟨⟨x, he_le_H hx⟩, hx, rfl⟩⟩
    have h1 := Submodule.finrank_map_subtype_eq H eH
    rw [hmap] at h1
    exact h1.symm
  have heH_iso : eH ≤ (B.restrict H).orthogonal eH := by
    intro x hx
    rw [BilinForm.mem_orthogonal_iff]
    intro y hy
    exact hp'.2.2.2.2.1 y.1 hy x.1 (he_le_m1 hx)
  have heH_rad : eH ⊓ (B.restrict H).orthogonal eH = eH := inf_eq_left.mpr heH_iso
  have hpos_ge : Module.finrank ℝ e ≤ sigPos (B.restrict H).toQuadraticMap := by
    have h := finrank_rad_add_sigPos_le (hSymm.restrict H) hH_nd eH
    rw [heH_rad, heH_rank] at h
    omega
  have hneg_ge : Module.finrank ℝ e ≤ sigNeg (B.restrict H).toQuadraticMap := by
    have h := finrank_rad_add_sigNeg_le (hSymm.restrict H) hH_nd eH
    rw [heH_rad, heH_rank] at h
    omega
  have hH_tot := sigPos_add_sigNeg_eq (hSymm.restrict H) hH_nd
  have hpos_add : sigPos (B.restrict M₀).toQuadraticMap +
      sigPos (B.restrict H).toQuadraticMap = sigPos B.toQuadraticMap :=
    sigPos_add_sigPos_orthogonal hSymm hM₀_nd
  have hneg_add : sigNeg (B.restrict M₀).toQuadraticMap +
      sigNeg (B.restrict H).toQuadraticMap = sigNeg B.toQuadraticMap :=
    sigNeg_add_sigNeg_orthogonal hSymm hM₀_nd
  rw [hQeqv.sigPos_eq] at hpos_add
  rw [hQeqv.sigNeg_eq] at hneg_add
  change sigPos B₀.toQuadraticMap + Module.finrank ℝ e = sigPos B.toQuadraticMap ∧
    sigNeg B₀.toQuadraticMap + Module.finrank ℝ e = sigNeg B.toQuadraticMap
  exact ⟨by omega, by omega⟩

/-- Positive inertia index reduction for the double-extension quotient form. -/
theorem doubleExtQuotientForm_sigPos [FiniteDimensional ℝ N] {B : BilinForm ℝ N}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) {h : LieSubalgebra ℝ (LieDerivation ℝ N N)}
    {e m1 : Submodule ℝ N} (hp : IsDoubleExtensionPair B h e m1) :
    sigPos (doubleExtQuotientForm hSymm hp).toQuadraticMap + Module.finrank ℝ e =
      sigPos B.toQuadraticMap :=
  (doubleExtQuotientForm_sig_both hSymm hnd hp).1

/-- Negative inertia index reduction for the double-extension quotient form. -/
theorem doubleExtQuotientForm_sigNeg [FiniteDimensional ℝ N] {B : BilinForm ℝ N}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) {h : LieSubalgebra ℝ (LieDerivation ℝ N N)}
    {e m1 : Submodule ℝ N} (hp : IsDoubleExtensionPair B h e m1) :
    sigNeg (doubleExtQuotientForm hSymm hp).toQuadraticMap + Module.finrank ℝ e =
      sigNeg B.toQuadraticMap :=
  (doubleExtQuotientForm_sig_both hSymm hnd hp).2

/-- Any skew-symmetric derivation $A \in \mathfrak{h}$ descends to a skew-symmetric derivation
of the quotient metric Lie algebra $(\mathfrak{m}_0, \langle \cdot, \cdot \rangle_0)$. -/
private def doubleExtInducedDeriv {B : BilinForm ℝ N}
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)}
    {e m1 : Submodule ℝ N} (hp : IsDoubleExtensionPair B h e m1)
    {A : LieDerivation ℝ N N} (hA : A ∈ h) :
    LieDerivation ℝ (doubleExtQuotient hp) (doubleExtQuotient hp) :=
  let hp' := isDoubleExtensionPair_iff.mp hp
  let I : Submodule ℝ (doubleExtIdeal hp) := (doubleExtCenterIdeal hp).toSubmodule
  let A₁ : doubleExtIdeal hp →ₗ[ℝ] doubleExtIdeal hp :=
    { toFun := fun x ↦ ⟨A x.1, (mem_doubleExtIdeal_iff hp (A x.1)).mpr
        (isAdInvariant_iff.mp hp'.2.2.1 A hA x.1 ((mem_doubleExtIdeal_iff hp x.1).mp x.2))⟩
      map_add' := fun x y ↦ Subtype.ext (map_add A x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul A r x.1) }
  let A₀ : doubleExtQuotient hp →ₗ[ℝ] doubleExtQuotient hp :=
    Submodule.mapQ I I A₁ (fun x hx ↦
      (mem_doubleExtCenterIdeal_iff hp (A₁ x)).mpr
        (isAdInvariant_iff.mp hp'.2.2.2.1 A hA x.1 ((mem_doubleExtCenterIdeal_iff hp x).mp hx)))
  { toLinearMap := A₀
    leibniz' := fun p q ↦ by
      let π := (doubleExtCenterIdeal hp).mkQ
      obtain ⟨x, rfl⟩ := LieIdeal.surjective_mkQ (doubleExtCenterIdeal hp) p
      obtain ⟨y, rfl⟩ := LieIdeal.surjective_mkQ (doubleExtCenterIdeal hp) q
      change π (A₁ ⁅x, y⁆) = ⁅π x, π (A₁ y)⁆ - ⁅π y, π (A₁ x)⁆
      rw [← π.map_lie, ← π.map_lie, ← map_sub π]
      have hleib : A₁ ⁅x, y⁆ = ⁅x, A₁ y⁆ - ⁅y, A₁ x⁆ :=
        Subtype.ext (A.leibniz' x.1 y.1)
      exact congrArg π hleib }

/-- Double-extension reduction lemma: if $(\mathfrak{e}, \mathfrak{m}_1)$ is a double-extension
reduction pair for a pseudo-Riemannian $G$-geodesic orbit nilpotent Lie algebra
$(\mathfrak{n}, B, \mathfrak{h})$, then the quotient metric Lie algebra
$(\mathfrak{m}_0, B_0) = (\mathfrak{m}_1 / \mathfrak{e}, B_0)$ is symmetric, nondegenerate, has
positive and negative inertia indices reduced by $\dim \mathfrak{e}$, and is geodesic orbit
relative to $\mathfrak{so}(\mathfrak{m}_0, B_0) \cap \mathrm{Der}(\mathfrak{m}_0)$. -/
theorem lemma_doubleExtension [FiniteDimensional ℝ N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm) (hnd : B.Nondegenerate)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h) {e m1 : Submodule ℝ N}
    (hp : IsDoubleExtensionPair B h e m1) :
    (doubleExtQuotientForm hSymm hp).IsSymm ∧
    (doubleExtQuotientForm hSymm hp).Nondegenerate ∧
    sigPos (doubleExtQuotientForm hSymm hp).toQuadraticMap + Module.finrank ℝ e =
      sigPos B.toQuadraticMap ∧
    sigNeg (doubleExtQuotientForm hSymm hp).toQuadraticMap + Module.finrank ℝ e =
      sigNeg B.toQuadraticMap ∧
    IsGeodesicOrbit (doubleExtQuotientForm hSymm hp)
      (LieDerivation.bilinSkewSubalgebra (doubleExtQuotientForm hSymm hp)) := by
  refine ⟨doubleExtQuotientForm_isSymm hSymm hp,
    doubleExtQuotientForm_nondegenerate hSymm hnd hp,
    doubleExtQuotientForm_sigPos hSymm hnd hp,
    doubleExtQuotientForm_sigNeg hSymm hnd hp, ?_⟩
  rw [isGeodesicOrbit_iff]
  intro x₀
  let π := (doubleExtCenterIdeal hp).mkQ
  obtain ⟨x, rfl⟩ := LieIdeal.surjective_mkQ (doubleExtCenterIdeal hp) x₀
  obtain ⟨A, hA, k, hgo⟩ := (isGeodesicOrbit_iff.mp hGO) x.1
  let D := doubleExtInducedDeriv hp hA
  have hD_mk : ∀ u : doubleExtIdeal hp,
      D (π u) = π ⟨A u.1, (mem_doubleExtIdeal_iff hp (A u.1)).mpr
        (isAdInvariant_iff.mp (isDoubleExtensionPair_iff.mp hp).2.2.1 A hA u.1
          ((mem_doubleExtIdeal_iff hp u.1).mp u.2))⟩ := fun _ ↦ rfl
  have hD_skew : D ∈ LieDerivation.bilinSkewSubalgebra (doubleExtQuotientForm hSymm hp) := by
    rw [LieDerivation.mem_bilinSkewSubalgebra, LieDerivation.isBilinSkew_iff]
    intro p q
    obtain ⟨u, rfl⟩ := LieIdeal.surjective_mkQ (doubleExtCenterIdeal hp) p
    obtain ⟨w, rfl⟩ := LieIdeal.surjective_mkQ (doubleExtCenterIdeal hp) q
    change doubleExtQuotientForm hSymm hp (D (π u)) (π w) +
      doubleExtQuotientForm hSymm hp (π u) (D (π w)) = 0
    rw [hD_mk u, hD_mk w]
    change doubleExtQuotientForm hSymm hp (LieSubmodule.Quotient.mk _)
        (LieSubmodule.Quotient.mk w) +
      doubleExtQuotientForm hSymm hp (LieSubmodule.Quotient.mk u)
        (LieSubmodule.Quotient.mk _) = 0
    rw [doubleExtQuotientForm_mk, doubleExtQuotientForm_mk]
    exact (LieDerivation.isBilinSkew_iff.mp
      (LieDerivation.mem_bilinSkewSubalgebra.mp (hh hA))) u.1 w.1
  refine ⟨D, hD_skew, k, fun y₀ ↦ ?_⟩
  obtain ⟨y, rfl⟩ := LieIdeal.surjective_mkQ (doubleExtCenterIdeal hp) y₀
  change doubleExtQuotientForm hSymm hp (⁅π x, π y⁆ + D (π y)) (π x) =
    k * doubleExtQuotientForm hSymm hp (π x) (π y)
  rw [hD_mk y, ← π.map_lie, ← map_add π]
  change doubleExtQuotientForm hSymm hp (LieSubmodule.Quotient.mk _)
      (LieSubmodule.Quotient.mk x) =
    k * doubleExtQuotientForm hSymm hp (LieSubmodule.Quotient.mk x) (LieSubmodule.Quotient.mk y)
  rw [doubleExtQuotientForm_mk, doubleExtQuotientForm_mk]
  exact hgo y.1

end DoubleExtensionLemma

/-! ### Section 3: Case 1 (degeneracy 1, semidefinite) and Case 2 (degeneracy 2, semidefinite) -/

section SemidefCases

variable {N : Type*} [LieRing N] [LieAlgebra ℝ N]

/-- Degeneracy-$1$, positive semidefinite derived algebra case: if $B|_{\mathfrak{n}'}$ has
degeneracy $1$ and $\mathrm{sigNeg}(B|_{\mathfrak{n}'}) = 0$, then
$(\mathfrak{n}' \cap \mathfrak{v}, \mathfrak{n}' + \mathfrak{v})$ is a double-extension reduction
pair (valid in arbitrary ambient signature). -/
theorem doubleExt_deg_one_semidef [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm) (hnd : B.Nondegenerate)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h)
    (hdeg1 : Module.finrank ℝ ((LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
      B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) : Submodule ℝ N) = 1)
    (hsemi : sigNeg (B.restrict (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)).toQuadraticMap =
      0) :
    IsDoubleExtensionPair B h
      ((LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
        B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
      ((LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊔
        B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)) := by
  let n' : Submodule ℝ N := LieAlgebra.derivedSeries ℝ N 1
  let v : Submodule ℝ N := B.orthogonal n'
  have hinvN' : IsAdInvariant h n' := isAdInvariant_derivedSeries_one h
  have hinvV : IsAdInvariant h v := isAdInvariant_orthogonal hh hinvN'
  have hlie_mem : ∀ a b : N, ⁅a, b⁆ ∈ n' := fun a b ↦ by
    change ⁅a, b⁆ ∈ LieAlgebra.derivedSeries ℝ N 1
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie trivial trivial
  have hpol : ∀ {Y : N}, Y ∈ v → ∀ X₁ ∈ n', ∀ X₂ ∈ n', B ⁅Y, X₁⁆ X₂ + B X₁ ⁅Y, X₂⁆ = 0 := by
    intro Y hY X₁ hX₁ X₂ hX₂
    have h1 := geodesicOrbit_ortho_derived_skew hSymm hh hGO hY hX₁
    have h2 := geodesicOrbit_ortho_derived_skew hSymm hh hGO hY hX₂
    have h12 := geodesicOrbit_ortho_derived_skew hSymm hh hGO hY (n'.add_mem hX₁ hX₂)
    simp only [lie_add, map_add, LinearMap.add_apply, h1, h2, zero_add, add_zero] at h12
    rw [hSymm.eq ⁅Y, X₂⁆ X₁] at h12
    linarith
  have hdim_sum : Module.finrank ℝ (n' ⊔ v : Submodule ℝ N) +
      Module.finrank ℝ (n' ⊓ v : Submodule ℝ N) = Module.finrank ℝ N := by
    rw [Submodule.finrank_sup_add_finrank_inf_eq, B.finrank_orthogonal hnd n']
    have hle := Submodule.finrank_le n'
    omega
  rw [isDoubleExtensionPair_iff]
  refine ⟨inf_le_left, le_sup_left, isAdInvariant_sup hinvN' hinvV,
    isAdInvariant_inf hinvN' hinvV, ?_, ?_, hdim_sum⟩
  · intro x hx y hy
    rcases Submodule.mem_sup.mp hy with ⟨X, hX, Y, hY, rfl⟩
    rw [map_add, hSymm.eq x X, (B.mem_orthogonal_iff.mp hx.2) X hX,
      (B.mem_orthogonal_iff.mp hY) x hx.1, add_zero]
  · intro e he y hy
    by_cases he0 : e = 0
    · simp [he0]
    have hspan_eq : ℝ ∙ e = n' ⊓ v :=
      Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr he)
        (by rw [finrank_span_singleton he0, hdeg1])
    rcases Submodule.mem_sup.mp hy with ⟨X, hX, Y, hY, rfl⟩
    rw [lie_add]
    have heY : ⁅e, Y⁆ = 0 := by
      have hmem : ⁅Y, e⁆ ∈ n' ⊓ v := by
        refine ⟨hlie_mem Y e, ?_⟩
        change ⁅Y, e⁆ ∈ B.orthogonal n'
        rw [B.mem_orthogonal_iff]
        intro Z hZ
        have hsk := hpol hY e he.1 Z hZ
        have h1 : B e ⁅Y, Z⁆ = 0 := by
          rw [hSymm.eq]; exact (B.mem_orthogonal_iff.mp he.2) _ (hlie_mem Y Z)
        rw [hSymm.eq]
        linarith
      rw [← hspan_eq] at hmem
      have h0 := lie_eq_zero_of_mem_span_singleton hmem
      rw [← lie_skew, h0, neg_zero]
    have heX : ⁅e, X⁆ = 0 := by
      let f : Module.End ℝ n' :=
        { toFun := fun z ↦ ⟨⁅e, z.1⁆, hlie_mem e z.1⟩
          map_add' := fun a b ↦ Subtype.ext (lie_add e a.1 b.1)
          map_smul' := fun r a ↦ Subtype.ext (lie_smul r e a.1) }
      have hf_nilp : IsNilpotent f := by
        obtain ⟨k, hk⟩ := LieModule.isNilpotent_toEnd_of_isNilpotent (R := ℝ) (L := N) (M := N) e
        refine ⟨k, ?_⟩
        ext ⟨z, hz⟩
        have hpow : ∀ m : ℕ, ((f ^ m) ⟨z, hz⟩).1 = ((LieModule.toEnd ℝ N N e) ^ m) z := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
            change ⁅e, ((f ^ m) ⟨z, hz⟩).1⁆ = ⁅e, ((LieModule.toEnd ℝ N N e) ^ m) z⁆
            rw [ih]
        change ((f ^ k) ⟨z, hz⟩).1 = 0
        rw [hpow k, hk, LinearMap.zero_apply]
      have hf_skew : ∀ a b : n', B (f a).1 b.1 + B a.1 (f b).1 = 0 :=
        fun a b ↦ hpol he.2 a.1 a.2 b.1 b.2
      have hmem : ⁅e, X⁆ ∈ n' ⊓ v :=
        apply_mem_inf_orthogonal_of_isNilpotent_of_skew_semidef hSymm hsemi hf_nilp hf_skew
          ⟨X, hX⟩
      rw [← hspan_eq] at hmem
      exact lie_eq_zero_of_mem_span_singleton_left hmem
    rw [heX, heY, add_zero]

/-- Degeneracy-$2$, positive semidefinite case: if
$\mathfrak{o} = \mathfrak{n}' \cap (\mathfrak{n}')^\perp$ has dimension $2$ and
$\mathrm{sigNeg}(B|_{\mathfrak{n}' + (\mathfrak{n}')^\perp}) = 0$, then either
$(\mathfrak{o}, \mathfrak{n}' + (\mathfrak{n}')^\perp)$ is a double-extension pair (of codimension
$2$), or there exists a $1$-dimensional double-extension pair $(\mathfrak{e}, \mathfrak{m}_1)$ with
$\dim \mathfrak{e} = 1$. -/
theorem doubleExt_deg_two_semidef [FiniteDimensional ℝ N] [LieRing.IsNilpotent N]
    {B : BilinForm ℝ N} (hSymm : B.IsSymm) (hnd : B.Nondegenerate)
    {h : LieSubalgebra ℝ (LieDerivation ℝ N N)} (hh : h ≤ LieDerivation.bilinSkewSubalgebra B)
    (hGO : IsGeodesicOrbit B h)
    (hdeg2 : Module.finrank ℝ ((LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
      B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) : Submodule ℝ N) = 2)
    (hsemi_s : sigNeg (B.restrict ((LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊔
      B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))).toQuadraticMap = 0) :
    IsDoubleExtensionPair B h
      ((LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊓
        B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N))
      ((LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N) ⊔
        B.orthogonal (LieAlgebra.derivedSeries ℝ N 1 : Submodule ℝ N)) ∨
    ∃ e m1 : Submodule ℝ N, IsDoubleExtensionPair B h e m1 ∧ Module.finrank ℝ e = 1 := by
  let n' : Submodule ℝ N := LieAlgebra.derivedSeries ℝ N 1
  let v : Submodule ℝ N := B.orthogonal n'
  let o : Submodule ℝ N := n' ⊓ v
  let s : Submodule ℝ N := n' ⊔ v
  have ho_dim : Module.finrank ℝ o = 2 := hdeg2
  have hinvN' : IsAdInvariant h n' := isAdInvariant_derivedSeries_one h
  have hinvV : IsAdInvariant h v := isAdInvariant_orthogonal hh hinvN'
  have hinvO : IsAdInvariant h o := isAdInvariant_inf hinvN' hinvV
  have hinvS : IsAdInvariant h s := isAdInvariant_sup hinvN' hinvV
  have hlie_mem : ∀ a b : N, ⁅a, b⁆ ∈ n' := fun a b ↦ by
    change ⁅a, b⁆ ∈ LieAlgebra.derivedSeries ℝ N 1
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie trivial trivial
  have hdim_sum : Module.finrank ℝ s + Module.finrank ℝ o = Module.finrank ℝ N := by
    rw [Submodule.finrank_sup_add_finrank_inf_eq, B.finrank_orthogonal hnd n']
    have hle := Submodule.finrank_le n'
    omega
  have horth_os : ∀ x ∈ o, ∀ y ∈ s, B x y = 0 := by
    intro x hx y hy
    rcases Submodule.mem_sup.mp hy with ⟨X, hX, Y, hY, rfl⟩
    rw [map_add, hSymm.eq x X, (B.mem_orthogonal_iff.mp hx.2) X hX,
      (B.mem_orthogonal_iff.mp hY) x hx.1, add_zero]
  by_cases hcomm : ∀ x ∈ o, ∀ y ∈ s, ⁅x, y⁆ = 0
  · exact Or.inl (isDoubleExtensionPair_iff.mpr
      ⟨inf_le_left, le_sup_left, hinvS, hinvO, horth_os, hcomm, hdim_sum⟩)
  · right
    have horth_s : B.orthogonal s = o := by
      have hle : o ≤ B.orthogonal s := fun x hx ↦
        B.mem_orthogonal_iff.mpr fun y hy ↦ by rw [hSymm.eq]; exact horth_os x hx y hy
      have hdim : Module.finrank ℝ o = Module.finrank ℝ (B.orthogonal s) := by
        rw [B.finrank_orthogonal hnd s]; omega
      exact (Submodule.eq_of_le_of_finrank_eq hle hdim).symm
    have hrad_s : s ⊓ B.orthogonal s = o := by
      rw [horth_s]
      exact inf_eq_right.mpr (inf_le_left.trans le_sup_left)
    -- Step 1: [e, T] ∈ o for all e ∈ o and T ∈ s
    have hbr_mem_o : ∀ e ∈ o, ∀ T ∈ s, ⁅e, T⁆ ∈ o := by
      intro e he T hT
      have hskew_self : ∀ X ∈ s, B ⁅e, X⁆ X = 0 := by
        intro X hX
        obtain ⟨A, hA, k, hgo⟩ := (isGeodesicOrbit_iff.mp hGO) X
        have h0 := hgo e
        have hXe : B X e = 0 := by rw [hSymm.eq]; exact horth_os e he X hX
        have hAeX : B (A e) X = 0 := horth_os (A e) (isAdInvariant_iff.mp hinvO A hA e he) X hX
        rw [map_add, LinearMap.add_apply, hAeX, add_zero, hXe, mul_zero] at h0
        rw [← lie_skew, map_neg, LinearMap.neg_apply, h0, neg_zero]
      have hpol : ∀ X₁ ∈ s, ∀ X₂ ∈ s, B ⁅e, X₁⁆ X₂ + B X₁ ⁅e, X₂⁆ = 0 := by
        intro X₁ hX₁ X₂ hX₂
        have h12 := hskew_self (X₁ + X₂) (s.add_mem hX₁ hX₂)
        simp only [lie_add, map_add, LinearMap.add_apply, hskew_self X₁ hX₁, hskew_self X₂ hX₂,
          zero_add, add_zero] at h12
        rw [hSymm.eq ⁅e, X₂⁆ X₁] at h12
        linarith
      let f : Module.End ℝ s :=
        { toFun := fun z ↦ ⟨⁅e, z.1⁆, Submodule.mem_sup_left (hlie_mem e z.1)⟩
          map_add' := fun a b ↦ Subtype.ext (lie_add e a.1 b.1)
          map_smul' := fun r a ↦ Subtype.ext (lie_smul r e a.1) }
      have hf_nilp : IsNilpotent f := by
        obtain ⟨k, hk⟩ := LieModule.isNilpotent_toEnd_of_isNilpotent (R := ℝ) (L := N) (M := N) e
        refine ⟨k, ?_⟩
        ext ⟨z, hz⟩
        have hpow : ∀ m : ℕ, ((f ^ m) ⟨z, hz⟩).1 = ((LieModule.toEnd ℝ N N e) ^ m) z := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
            change ⁅e, ((f ^ m) ⟨z, hz⟩).1⁆ = ⁅e, ((LieModule.toEnd ℝ N N e) ^ m) z⁆
            rw [ih]
        change ((f ^ k) ⟨z, hz⟩).1 = 0
        rw [hpow k, hk, LinearMap.zero_apply]
      have hmem := apply_mem_inf_orthogonal_of_isNilpotent_of_skew_semidef hSymm hsemi_s hf_nilp
        (fun a b ↦ hpol a.1 a.2 b.1 b.2) ⟨T, hT⟩
      rwa [hrad_s] at hmem
    -- Step 2: Apply Engel's common-kernel theorem to the action of s on o
    have hbr_so : ∀ T ∈ s, ∀ e ∈ o, ⁅T, e⁆ ∈ o := fun T hT e he ↦ by
      rw [← lie_skew]; exact o.neg_mem (hbr_mem_o e he T hT)
    let sAlg : LieIdeal ℝ N :=
      { toSubmodule := s
        lie_mem := fun _ ↦ Submodule.mem_sup_left (hlie_mem _ _) }
    let φ : sAlg →ₗ⁅ℝ⁆ Module.End ℝ o :=
      { toFun := fun T ↦
          { toFun := fun e ↦ ⟨⁅T.1, e.1⁆, hbr_so T.1 T.2 e.1 e.2⟩
            map_add' := fun a b ↦ Subtype.ext (lie_add T.1 a.1 b.1)
            map_smul' := fun r a ↦ Subtype.ext (lie_smul r T.1 a.1) }
        map_add' := fun a b ↦ by ext e; exact add_lie a.1 b.1 e.1
        map_smul' := fun r a ↦ by ext e; exact smul_lie r a.1 e.1
        map_lie' := fun {a b} ↦ by ext e; exact lie_lie a.1 b.1 e.1 }
    have : Nontrivial o := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    have hφ_nilp : ∀ f ∈ φ.range, IsNilpotent (f : Module.End ℝ o) := by
      rintro _ ⟨T, rfl⟩
      obtain ⟨k, hk⟩ := LieModule.isNilpotent_toEnd_of_isNilpotent (R := ℝ) (L := N) (M := N) T.1
      refine ⟨k, ?_⟩
      ext ⟨e, he⟩
      have hpow : ∀ m : ℕ, ((φ T ^ m) ⟨e, he⟩).1 = ((LieModule.toEnd ℝ N N T.1) ^ m) e := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
          change ⁅T.1, ((φ T ^ m) ⟨e, he⟩).1⁆ = ⁅T.1, ((LieModule.toEnd ℝ N N T.1) ^ m) e⁆
          rw [ih]
      change ((φ T ^ k) ⟨e, he⟩).1 = 0
      rw [hpow k, hk, LinearMap.zero_apply]
    obtain ⟨⟨e₂, he₂o⟩, he₂_ne, hse₂⟩ :=
      exists_ne_zero_common_ker_of_lieSubalgebra_isNilpotent φ.range hφ_nilp
    have he₂0 : e₂ ≠ 0 := fun h0 ↦ he₂_ne (Subtype.ext h0)
    have hse₂' : ∀ T ∈ s, ⁅T, e₂⁆ = 0 := fun T hT ↦
      congrArg Subtype.val (hse₂ (φ ⟨T, hT⟩) ⟨⟨T, hT⟩, rfl⟩)
    -- Step 3: Show [o, s] = ℝ e₂
    have hbr_le : bracketSubmodule o s ≤ ℝ ∙ e₂ := by
      have hne_sub : (ℝ ∙ e₂ : Submodule ℝ N) ≠ o := by
        intro heq
        have h1 : Module.finrank ℝ (ℝ ∙ e₂ : Submodule ℝ N) = 1 := finrank_span_singleton he₂0
        rw [heq] at h1
        omega
      have hle_sub : (ℝ ∙ e₂ : Submodule ℝ N) ≤ o :=
        (Submodule.span_singleton_le_iff_mem _ _).mpr he₂o
      obtain ⟨e₁, he₁o, he₁_not⟩ : ∃ e₁ ∈ o, e₁ ∉ (ℝ ∙ e₂ : Submodule ℝ N) := by
        by_contra hall
        push Not at hall
        exact hne_sub (le_antisymm hle_sub hall)
      have ho_eq : (ℝ ∙ e₁) ⊔ (ℝ ∙ e₂) = o := by
        have hle : (ℝ ∙ e₁) ⊔ (ℝ ∙ e₂) ≤ o :=
          sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr he₁o) hle_sub
        have hlt : (ℝ ∙ e₂ : Submodule ℝ N) < (ℝ ∙ e₁) ⊔ (ℝ ∙ e₂) :=
          lt_of_le_of_ne le_sup_right fun heq ↦
            he₁_not (heq ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self e₁))
        have hgt : Module.finrank ℝ (ℝ ∙ e₂ : Submodule ℝ N) <
            Module.finrank ℝ ((ℝ ∙ e₁) ⊔ (ℝ ∙ e₂) : Submodule ℝ N) :=
          Submodule.finrank_lt_finrank_of_lt hlt
        have hle_rank := Submodule.finrank_mono hle
        rw [finrank_span_singleton he₂0] at hgt
        exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
      have hTe₁ : ∀ T ∈ s, ⁅T, e₁⁆ ∈ ℝ ∙ e₂ := by
        intro T hT
        have hmem : ⁅T, e₁⁆ ∈ (ℝ ∙ e₁) ⊔ (ℝ ∙ e₂) := ho_eq ▸ hbr_so T hT e₁ he₁o
        rcases Submodule.mem_sup.mp hmem with ⟨x₁, hx₁, x₂, hx₂, hsum⟩
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hx₂
        have hpow : ∀ m : ℕ, ((LieModule.toEnd ℝ N N T) ^ m) e₁ - (a ^ m) • e₁ ∈ ℝ ∙ e₂ := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            have hT_sub : ⁅T, ((LieModule.toEnd ℝ N N T) ^ m) e₁ - (a ^ m) • e₁⁆ = 0 := by
              obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ih
              rw [← hc, lie_smul, hse₂' T hT, smul_zero]
            have hstep : ((LieModule.toEnd ℝ N N T) ^ (m + 1)) e₁ =
                (a ^ m) • ⁅T, e₁⁆ := by
              rw [pow_succ', mul_apply_eq_comp]
              change ⁅T, ((LieModule.toEnd ℝ N N T) ^ m) e₁⁆ = _
              rw [lie_sub, lie_smul, sub_eq_zero] at hT_sub
              exact hT_sub
            rw [hstep, ← hsum, smul_add, smul_smul, smul_smul, ← pow_succ,
              add_sub_cancel_left]
            exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₂)
        obtain ⟨k, hk⟩ := LieModule.isNilpotent_toEnd_of_isNilpotent (R := ℝ) (L := N) (M := N) T
        have hk_mem := hpow k
        rw [hk, LinearMap.zero_apply, zero_sub] at hk_mem
        have ha_mem : (a ^ k) • e₁ ∈ ℝ ∙ e₂ := by
          have := Submodule.neg_mem _ hk_mem; simpa using this
        have ha0 : a = 0 := by
          by_contra ha
          have hak : a ^ k ≠ 0 := pow_ne_zero k ha
          have : e₁ ∈ ℝ ∙ e₂ := by
            have := Submodule.smul_mem _ (a ^ k)⁻¹ ha_mem
            rwa [smul_smul, inv_mul_cancel₀ hak, one_smul] at this
          exact he₁_not this
        rw [← hsum, ha0, zero_smul, zero_add]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₂)
      rw [bracketSubmodule_def, Submodule.span_le]
      rintro _ ⟨x, hx, T, hT, rfl⟩
      rw [← ho_eq] at hx
      rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
      obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp hx₂
      rw [add_lie, smul_lie, smul_lie]
      have h1 : ⁅e₂, T⁆ = 0 := by rw [← lie_skew, hse₂' T hT, neg_zero]
      have h2 : ⁅e₁, T⁆ ∈ ℝ ∙ e₂ := by rw [← lie_skew]; exact Submodule.neg_mem _ (hTe₁ T hT)
      rw [h1, smul_zero, add_zero]
      exact Submodule.smul_mem _ _ h2
    have hbr_ne_bot : bracketSubmodule o s ≠ ⊥ := by
      intro hbot
      apply hcomm
      intro x hx y hy
      have hmem : ⁅x, y⁆ ∈ (⊥ : Submodule ℝ N) := hbot ▸ lie_mem_bracketSubmodule hx hy
      exact (Submodule.mem_bot ℝ).mp hmem
    have hbr_eq : bracketSubmodule o s = ℝ ∙ e₂ := by
      have hpos : 0 < Module.finrank ℝ (bracketSubmodule o s) :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hbr_ne_bot)
      have hle_rk := Submodule.finrank_mono hbr_le
      rw [finrank_span_singleton he₂0] at hle_rk
      exact Submodule.eq_of_le_of_finrank_eq hbr_le (by rw [finrank_span_singleton he₂0]; omega)
    -- Step 4: Take e = ℝ e₂ and m1 = e^⊥
    let e : Submodule ℝ N := ℝ ∙ e₂
    let m1 : Submodule ℝ N := B.orthogonal e
    have he_inv : IsAdInvariant h e := by
      change IsAdInvariant h (ℝ ∙ e₂)
      rw [← hbr_eq]
      exact isAdInvariant_bracket hinvO hinvS
    have hm1_inv : IsAdInvariant h m1 := isAdInvariant_orthogonal hh he_inv
    have hs_le_m1 : s ≤ m1 := by
      intro y hy
      rw [B.mem_orthogonal_iff]
      intro x hx
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul, LinearMap.smul_apply, horth_os e₂ he₂o y hy, smul_zero]
    have hdim_e : Module.finrank ℝ e = 1 := finrank_span_singleton he₂0
    have hdim_m1 : Module.finrank ℝ m1 + Module.finrank ℝ e = Module.finrank ℝ N := by
      rw [B.finrank_orthogonal hnd e]
      have hle := Submodule.finrank_le e
      omega
    have horth_m1 : B.orthogonal m1 = e := B.orthogonal_orthogonal hnd hSymm.isRefl e
    refine ⟨e, m1, isDoubleExtensionPair_iff.mpr
      ⟨(Submodule.span_singleton_le_iff_mem _ _).mpr he₂o.1,
        le_sup_left.trans hs_le_m1, hm1_inv, he_inv, ?_, ?_, hdim_m1⟩, hdim_e⟩
    · intro x hx y hy
      exact (B.mem_orthogonal_iff.mp hy) x hx
    · intro x hx y hy
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [smul_lie]
      suffices hye₂ : ⁅y, e₂⁆ = 0 by
        rw [← lie_skew, hye₂, neg_zero, smul_zero]
      by_cases hys : y ∈ s
      · exact hse₂' y hys
      · have hgo_m1 : ∀ T ∈ m1, B ⁅T, e₂⁆ T = 0 := by
          intro T hT
          obtain ⟨A, hA, k, hgo⟩ := (isGeodesicOrbit_iff.mp hGO) T
          have h0 := hgo e₂
          have hTe₂ : B T e₂ = 0 := by
            rw [hSymm.eq]
            exact (B.mem_orthogonal_iff.mp hT) e₂ (Submodule.mem_span_singleton_self _)
          have hAe₂ : B (A e₂) T = 0 :=
            (B.mem_orthogonal_iff.mp hT) (A e₂)
              (isAdInvariant_iff.mp he_inv A hA e₂ (Submodule.mem_span_singleton_self _))
          rw [map_add, LinearMap.add_apply, hAe₂, add_zero, hTe₂, mul_zero] at h0
          exact h0
        have hBy : B ⁅y, e₂⁆ y = 0 := hgo_m1 y hy
        have hBX : ∀ X ∈ s, B ⁅y, e₂⁆ X = 0 := by
          intro X hX
          have hsum := hgo_m1 (y + X) (m1.add_mem hy (hs_le_m1 hX))
          rw [add_lie, hse₂' X hX, add_zero, map_add, hBy, zero_add] at hsum
          exact hsum
        have hm1_eq : (ℝ ∙ y) ⊔ s = m1 := by
          have hle : (ℝ ∙ y) ⊔ s ≤ m1 :=
            sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hy) hs_le_m1
          have hlt : s < (ℝ ∙ y) ⊔ s :=
            lt_of_le_of_ne le_sup_right fun heq ↦
              hys (heq ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self y))
          have hgt := Submodule.finrank_lt_finrank_of_lt hlt
          have hle_rk := Submodule.finrank_mono hle
          exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
        have hmem_e : ⁅y, e₂⁆ ∈ e := by
          rw [← horth_m1, B.mem_orthogonal_iff]
          intro z hz
          rw [← hm1_eq] at hz
          rcases Submodule.mem_sup.mp hz with ⟨a, ha, X, hX, rfl⟩
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
          rw [hSymm.eq y, hBy, hSymm.eq X, hBX X hX]
          ring
        exact lie_eq_zero_of_mem_span_singleton hmem_e

end SemidefCases

end Papers.arxiv_2307_07937

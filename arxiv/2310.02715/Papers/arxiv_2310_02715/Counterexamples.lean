module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Davydov, Stefano Marcugini,
   Fernanda Pambianco, "Further results on covering codes with radius R and codimension tR + 1",
   arXiv:2310.02715 (v1), https://arxiv.org/abs/2310.02715. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2310_02715.ConstantBounds
public import Papers.arxiv_2310_02715.ConstructionBTrace

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples on Canonical Projective and Coding-Theoretic Carriers

This module formalizes under standard Lean axioms three counterexamples on canonical projective
and coding-theoretic carriers (`PG`, `ConstructionBTrace`, `completionSet`, `IsSaturatingSet`,
`codeOfPointSet`, `IsCoveringCodeWithDist`, `TauCeti.IsAMDS`, `TauCeti.IsMDS`, and `cNew`)
illustrating three subtle discrepancies in Section 3 of Davydov, Marcugini, and Pambianco
(`arXiv:2310.02715v1`) under all standing and local assumptions of the paper:

1. **Cross-exclusion in the double-counting sum (`sumDelta`) at step `w ≥ 2`**:
   In `PG (ZMod 17) 3` (`R = 3`, `q = 17`), we construct an explicit 2-step greedy execution
   trace `eq32CounterexampleTrace : ConstructionBTrace (ZMod 17) 3 2` satisfying the greedy
   leading-point average gain inequality at every step as well as `2 * 3 < 17 + 1`,
   `bCount 3 2 1 = 15 ≤ 17 + 1`, and `(bCount 3 2 3 : ℝ) + 17 = 45 < 307`, for which at step
   `w = 2` (`m = 1`) the true double-counting sum `sumDelta (T.hyp 1) (T.K 1)` is strictly smaller
   than the sum of cardinalities of the unions of $\Gamma_{w, B}^j \setminus \mathcal{T}_{w, 1}^j$
   because a single-point trace $\mathcal{T}_{2, 1}^{j_2}$ of one `(R - 1)`-subset lies inside
   $\Gamma_{2, B}^{j_1} \setminus \mathcal{T}_{2, 1}^{j_1}$ for another `(R - 1)`-subset.
2. **Minimum distance `d = R + 2` (MDS) vs `d = R + 1` (AMDS) in Construction B**:
   In `PG (ZMod 5) 3` (`R = 3`, `q = 5`, `w = 1`, `n = 6`), the six rational points of the twisted
   cubic form the 1-step greedy trace `twistedCubicTrace : ConstructionBTrace (ZMod 5) 3 1` whose
   uncovered set is empty (`0 ≤ 3`). Its `2`-saturating completion `S` of size `6` is in
   `4`-general position (`R + 1 = 4`), so for every indexing `e : Fin 6 ≃ S` the associated code
   `codeOfPointSet e` is an MDS `[6, 2, 5]_5 3` covering code (`d = 5 = R + 2`), rather than an
   almost MDS code with minimum distance `d = R + 1 = 4`.
3. **Step count `w` vs cumulative point-set size `#\mathcal{K}_w = (w + 1) R`**:
   Because each step of Construction B adjoins `R` points rather than a single point, every
   `w`-step trace `T : ConstructionBTrace F R w` (`R ≥ 3`) satisfying the step-count lower bound
   `cNew R * (q * log q)^(1 / R) + 1 ≤ w` has both `(T.K (Fin.last w)).card` and
   `(completionSet (T.K (Fin.last w))).card` strictly larger than
   `cNew R * q^(1 / R) * (log q)^(1 / R) + 1 + R`. We instantiate this universally proved bound on
   an explicit greedy trace over `ZMod 54773` (`R = 3`, `w = 108`) satisfying all standing and
   step-level hypotheses simultaneously.

## Main declarations

* `Papers.arxiv_2310_02715.deltaCount_step_one_le_of_notMem_subspaceV`,
  `Papers.arxiv_2310_02715.avg_le_deltaCount_step_one_of_notMem_subspaceV`: general step-`1`
  symmetry of `deltaCount` under projective linear automorphisms fixing `K₀` and preserving `H`.
* `Papers.arxiv_2310_02715.eq32CounterexampleTrace`,
  `Papers.arxiv_2310_02715.sumDelta_lt_sum_wideGamma_eq32CounterexampleTrace`,
  `Papers.arxiv_2310_02715.exists_constructionBTrace_sumDelta_lt_sum_wideGamma`: explicit
  `PG (ZMod 17) 3` greedy trace (starting from the coordinate frame `K₀` with `(T.K 0).card = 3`)
  refuting the unadjusted double-counting identity at `w = 2`.
* `Papers.arxiv_2310_02715.twistedCubicPt`,
  `Papers.arxiv_2310_02715.inGeneralPosition_four_twistedCubicPt`,
  `Papers.arxiv_2310_02715.twistedCubicTrace`,
  `Papers.arxiv_2310_02715.twistedCubicTrace_properties`,
  `Papers.arxiv_2310_02715.twistedCubic_codeOfPointSet_mds_not_amds`: explicit twisted-cubic
  greedy trace in `PG (ZMod 5) 3` yielding an MDS `[6, 2, 5]_5 3` code (`¬ TauCeti.IsAMDS`).
* `Papers.arxiv_2310_02715.lt_card_completionSet_of_step_ge`,
  `Papers.arxiv_2310_02715.exists_constructionBTrace_step_ge_zmod54773`: universal refutation and
  concrete joint-satisfiability witness for the omitted factor `R` between step count `w` and
  point-set cardinality `(w + 1) * R`.

## Source correspondence

* `main.tex` (`arXiv:2310.02715v1`):
  * Subsection 3.1, `\label{eq41:wideGamma}`–`\label{eq41:sum}` (lines 575–597):
    `eq32CounterexampleTrace`, `sumDelta_lt_sum_wideGamma_eq32CounterexampleTrace`,
    `exists_constructionBTrace_sumDelta_lt_sum_wideGamma`.
  * Section 1 (`\label{thm1:main}`, line 215) and Subsection 3.2 (lines 830–832):
    `twistedCubicPt`, `inGeneralPosition_four_twistedCubicPt`, `twistedCubicTrace`,
    `twistedCubicTrace_properties`, `twistedCubic_codeOfPointSet_mds_not_amds`.
  * Subsection 3.2, `\label{lem42:w>=}` and `\label{th32:bound}` (lines 759–826):
    `lt_card_completionSet_of_step_ge`, `exists_constructionBTrace_step_ge_zmod54773`.

## Formalization notes

* Documents with Lean counterexamples on canonical carriers the source discrepancies recorded in
  `Papers/arxiv_2310_02715/README.md` (`## Refuted Key Results` and `## Formalization Notes`) for
  `arXiv:2310.02715v1`.
-/

public section

namespace Papers.arxiv_2310_02715

open Finset Function Matrix Set

local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instFactPrime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

local instance instFactPrime54773 : Fact (Nat.Prime 54773) := ⟨by norm_num⟩

/-! ### 1. Shared projective linear-algebra and step-1 symmetry helpers -/

private def coordForm {F : Type*} [Field F] {R : ℕ} (c : Fin (R + 1) → F) :
    (Fin (R + 1) → F) →ₗ[F] F where
  toFun x := ∑ i : Fin (R + 1), c i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

private def coordHyperplane {F : Type*} [Field F] {R : ℕ} (c : Fin (R + 1) → F) :
    PGSubspace F R :=
  Projectivization.Subspace.submodule.symm (LinearMap.ker (coordForm c))

private lemma mem_coordHyperplane_mk_iff {F : Type*} [Field F] {R : ℕ} {c v : Fin (R + 1) → F}
    (hv : v ≠ 0) :
    Projectivization.mk F v hv ∈ coordHyperplane c ↔ ∑ i : Fin (R + 1), c i * v i = 0 := by
  rw [coordHyperplane, ← Projectivization.Subspace.mem_submodule_iff _ hv,
    OrderIso.apply_symm_apply, LinearMap.mem_ker]
  rfl

private lemma isProjectiveHyperplane_coordHyperplane {F : Type*} [Field F] {R : ℕ}
    {c : Fin (R + 1) → F} (hc : c ≠ 0) :
    IsProjectiveHyperplane (coordHyperplane c) := by
  rw [isProjectiveHyperplane_iff, coordHyperplane, OrderIso.apply_symm_apply]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (R + 1), c i₀ ≠ 0 := Function.ne_iff.mp hc
  have hsurj : Function.Surjective (coordForm c) := fun a ↦ by
    let x : Fin (R + 1) → F := Pi.single i₀ ((c i₀)⁻¹ * a)
    refine ⟨x, ?_⟩
    change ∑ i : Fin (R + 1), c i * x i = a
    rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ by simp [x, Pi.single_eq_of_ne hne])
      (fun hmem ↦ absurd (Finset.mem_univ i₀) hmem)]
    simp [x, mul_inv_cancel_left₀ hi₀]
  have hrng : Module.finrank F (LinearMap.range (coordForm c)) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hnull := LinearMap.finrank_range_add_finrank_ker (coordForm c)
  rw [Module.finrank_fin_fun, hrng] at hnull; omega

private lemma mem_subspace_iff_rep_mem {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {L : Projectivization.Subspace F V} {P : Projectivization F V} :
    P ∈ L ↔ P.rep ∈ L.submodule := by
  rw [← P.mk_rep, ← Projectivization.Subspace.mem_submodule_iff _ P.rep_ne_zero, P.mk_rep]

private lemma vec_mem_span_rep_of_mk_mem {F : Type*} [Field F] {R : ℕ}
    {S : Set (PG F R)} {v : Fin (R + 1) → F} (hv : v ≠ 0)
    (hmem : Projectivization.mk F v hv ∈ S) :
    v ∈ Submodule.span F (Projectivization.rep '' S) := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
  have hrep : v = ((u⁻¹ : Fˣ) : F) • (Projectivization.mk F v hv).rep := by
    change v = u⁻¹ • (Projectivization.mk F v hv).rep; rw [← hu, inv_smul_smul]
  rw [hrep]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hmem, rfl⟩)

private lemma rep_mk_smul_eq {F : Type*} [Field F] {R : ℕ} {v : Fin (R + 1) → F} (hv : v ≠ 0) :
    ∃ a : F, (Projectivization.mk F v hv).rep = a • v := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep F v hv; exact ⟨(u : F), hu.symm⟩

private lemma mk_notMem_subspaceV_of_coordForm_zero {F : Type*} [Field F] {R : ℕ}
    {D : Finset (PG F R)} {c v : Fin (R + 1) → F} (hv : v ≠ 0)
    (hD : ∀ Q ∈ D, coordForm c Q.rep = 0) (hcv : coordForm c v ≠ 0) :
    Projectivization.mk F v hv ∉ subspaceV D := by
  intro hmem
  rw [subspaceV_def, ← Projectivization.Subspace.mem_submodule_iff _ hv,
    Projectivization.Subspace.submodule_span_eq_span_rep] at hmem
  have hzero : ∀ u ∈ Submodule.span F (Projectivization.rep '' (D : Set (PG F R))),
      coordForm c u = 0 := fun u hu ↦
    Submodule.span_induction (fun _ ⟨Q, hQD, hQu⟩ ↦ hQu ▸ hD Q hQD) (map_zero _)
      (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ h₁ ↦ by simp [h₁]) hu
  exact hcv (hzero v hmem)

private lemma mapEquiv_apply_eq_mk_rep {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (φ : V ≃ₗ[F] V) (x : Projectivization F V) (hx0 : φ x.rep ≠ 0) :
    Projectivization.mapEquiv φ x = Projectivization.mk F (φ x.rep) hx0 := by
  calc Projectivization.mapEquiv φ x
      = Projectivization.mapEquiv φ (Projectivization.mk F x.rep x.rep_ne_zero) := by
          rw [x.mk_rep]
    _ = Projectivization.mk F (φ x.rep) hx0 := by rw [Projectivization.mapEquiv_mk]

private lemma isRhoCovered_mapEquiv {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (φ : V ≃ₗ[F] V) {S : Set (Projectivization F V)} {ρ : ℕ} {Q : Projectivization F V}
    (h : IsRhoCovered S ρ Q) :
    IsRhoCovered (Projectivization.mapEquiv φ '' S) ρ (Projectivization.mapEquiv φ Q) := by
  classical
  rcases isRhoCovered_iff.mp h with ⟨T, hTS, hcard, hind, hQT⟩
  let ψ : Projectivization F V ≃ Projectivization F V := Projectivization.mapEquiv φ
  let T' : Finset (Projectivization F V) := T.map ψ.toEmbedding
  have hT'_sub : (T' : Set (Projectivization F V)) ⊆ ψ '' S := by
    rw [Finset.coe_map, Equiv.coe_toEmbedding]; exact Set.image_mono hTS
  have hind' : Projectivization.Independent (fun y : T' ↦ y.1) := by
    let e : T ≃ T' :=
      { toFun := fun x ↦ ⟨ψ x.1, Finset.mem_map_of_mem ψ.toEmbedding x.2⟩
        invFun := fun y ↦ ⟨ψ.symm y.1, by
          obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp y.2; exact (ψ.symm_apply_eq.mpr hzy.symm) ▸ hz⟩
        left_inv := fun x ↦ Subtype.ext (ψ.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (ψ.apply_symm_apply y.1) }
    convert (hind.map φ.toLinearMap φ.injective).comp_injective e.symm.injective using 1
    ext y; change y.1 = ψ (ψ.symm y.1); exact (ψ.apply_symm_apply y.1).symm
  refine isRhoCovered_iff.mpr ⟨T', hT'_sub, (Finset.card_map ψ.toEmbedding).trans hcard, hind', ?_⟩
  have hQ_rep : Q.rep ∈ Submodule.span F
      (Projectivization.rep '' (T : Set (Projectivization F V))) := by
    rw [← Projectivization.Subspace.submodule_span_eq_span_rep]
    exact mem_subspace_iff_rep_mem.mp hQT
  have hφQ : φ Q.rep ∈ Submodule.span F
      (Projectivization.rep '' (T' : Set (Projectivization F V))) := by
    have himg : φ Q.rep ∈ Submodule.map φ.toLinearMap
        (Submodule.span F (Projectivization.rep '' (T : Set (Projectivization F V)))) :=
      Submodule.mem_map_of_mem hQ_rep
    rw [LinearMap.map_span] at himg
    refine Submodule.span_le.mpr ?_ himg
    rintro _ ⟨_, ⟨x, hxT, rfl⟩, rfl⟩
    have hx0 : φ x.rep ≠ 0 := map_zero φ ▸ φ.injective.ne x.rep_ne_zero
    obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep F (φ x.rep) hx0
    have hψx : ψ x = Projectivization.mk F (φ x.rep) hx0 := mapEquiv_apply_eq_mk_rep φ x hx0
    have hsmul : (φ.toLinearMap x.rep) = ((u⁻¹ : Fˣ) : F) • (ψ x).rep := by
      change φ x.rep = (u⁻¹ : Fˣ) • (ψ x).rep; rw [hψx, ← hu, inv_smul_smul]
    rw [hsmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨ψ x, Finset.mem_coe.mpr (Finset.mem_map_of_mem ψ.toEmbedding hxT), rfl⟩)
  have hφQ0 : φ Q.rep ≠ 0 := map_zero φ ▸ φ.injective.ne Q.rep_ne_zero
  have hψQ : ψ Q = Projectivization.mk F (φ Q.rep) hφQ0 := mapEquiv_apply_eq_mk_rep φ Q hφQ0
  rwa [hψQ, ← Projectivization.Subspace.mem_submodule_iff _ hφQ0,
    Projectivization.Subspace.submodule_span_eq_span_rep]

private lemma isRhoCovered_mapEquiv_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (φ : V ≃ₗ[F] V) {S : Set (Projectivization F V)} {ρ : ℕ} {Q : Projectivization F V} :
    IsRhoCovered (Projectivization.mapEquiv φ '' S) ρ (Projectivization.mapEquiv φ Q) ↔
      IsRhoCovered S ρ Q := by
  refine ⟨fun h ↦ ?_, isRhoCovered_mapEquiv φ⟩
  have h' := isRhoCovered_mapEquiv φ.symm h
  let ψ := Projectivization.mapEquiv φ
  have himg : Projectivization.mapEquiv φ.symm '' (Projectivization.mapEquiv φ '' S) = S := by
    rw [← Projectivization.mapEquiv_symm]; change ψ.symm '' (ψ '' S) = S
    ext x
    exact ⟨fun ⟨y, ⟨z, hz, hzy⟩, hyx⟩ ↦ by rw [← hyx, ← hzy, ψ.symm_apply_apply]; exact hz,
      fun hx ↦ ⟨ψ x, ⟨x, hx, rfl⟩, ψ.symm_apply_apply x⟩⟩
  have hpt : Projectivization.mapEquiv φ.symm (Projectivization.mapEquiv φ Q) = Q := by
    rw [← Projectivization.mapEquiv_symm]; exact ψ.symm_apply_apply Q
  rwa [himg, hpt] at h'

private noncomputable def extBasisVec {F : Type*} [Field F] {R : ℕ}
    (K₀ : Finset (PG F R)) (P : PG F R) : Option K₀ → (Fin (R + 1) → F)
  | some x => x.1.rep
  | none => P.rep

private lemma linearIndependent_extBasisVec {F : Type*} [Field F] {R : ℕ} {K₀ : Finset (PG F R)}
    {P : PG F R} (hind₀ : Projectivization.Independent (fun x : K₀ ↦ x.1))
    (hPV : P ∉ subspaceV K₀) :
    LinearIndependent F (extBasisVec K₀ P) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  rw [Fintype.sum_option] at hg
  change g none • P.rep + ∑ x : K₀, g (some x) • x.1.rep = 0 at hg
  have hgn : g none = 0 := by
    by_contra hne; apply hPV
    rw [mem_subspace_iff_rep_mem, subspaceV_def,
      Projectivization.Subspace.submodule_span_eq_span_rep]
    have h1 : g none • P.rep = -∑ x : K₀, g (some x) • x.1.rep := eq_neg_of_add_eq_zero_left hg
    have hP_eq : P.rep = -(g none)⁻¹ • ∑ x : K₀, g (some x) • x.1.rep := by
      calc P.rep = (g none)⁻¹ • (g none • P.rep) := (inv_smul_smul₀ hne P.rep).symm
        _ = -(g none)⁻¹ • ∑ x : K₀, g (some x) • x.1.rep := by rw [h1, smul_neg, neg_smul]
    rw [hP_eq]
    exact Submodule.smul_mem _ _ (sum_mem fun x _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨x.1, x.2, rfl⟩))
  rw [hgn, zero_smul, zero_add] at hg
  have hli₀ := Fintype.linearIndependent_iff.mp (Projectivization.independent_iff.mp hind₀)
    (fun x : K₀ ↦ g (some x)) hg
  intro o
  cases o with
  | none => exact hgn
  | some x => exact hli₀ x

/-- **Step-1 symmetry of `deltaCount`**: for `1 ≤ R`, any `R`-element independent starting set `K₀`
in `PG F R`, and any `A₁ ∈ H \ subspaceV K₀`, every candidate `P ∈ candidateSet H K₀ ∅` satisfies
`deltaCount H K₀ P ≤ deltaCount H K₀ A₁`. -/
theorem deltaCount_step_one_le_of_notMem_subspaceV {F : Type*} [Field F] {R : ℕ}
    (hR : 1 ≤ R) {H : PGSubspace F R} {K₀ : Finset (PG F R)} {A₁ P : PG F R}
    (hK₀_card : K₀.card = R)
    (hK₀_gp : Projectivization.InGeneralPosition R (fun x : K₀ ↦ x.1))
    (hA₁H : A₁ ∈ H) (hA₁V : A₁ ∉ subspaceV K₀) (hP : P ∈ candidateSet H K₀ ∅) :
    deltaCount H (K₀ : Set (PG F R)) P ≤ deltaCount H (K₀ : Set (PG F R)) A₁ := by
  classical
  have hPH : P ∈ H := (mem_candidateSet_iff.mp hP).1
  have hind₀ : Projectivization.Independent (fun x : K₀ ↦ x.1) :=
    (hK₀_gp Finset.univ (by simp [hK₀_card])).comp_injective
      (h := fun x : K₀ ↦ ⟨x, Finset.mem_univ x⟩) (fun _ _ h ↦ Subtype.mk.inj h)
  by_cases hPV : P ∈ subspaceV K₀
  · have hempty : newlyCoveredOutside H (K₀ : Set (PG F R)) P = ∅ := by
      ext B; simp only [mem_newlyCoveredOutside_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hB hcov
      rcases isRhoCovered_iff.mp hcov with ⟨T, hT_sub, _, _, hBT⟩
      have hBV : B ∈ subspaceV K₀ := by
        refine Projectivization.Subspace.span_le_subspace_iff.mpr (fun x hx ↦ ?_) hBT
        rcases Set.mem_insert_iff.mp (hT_sub hx) with rfl | hxK₀
        · exact hPV
        · rw [subspaceV_def]; exact Projectivization.Subspace.subset_span (K₀ : Set (PG F R)) hxK₀
      rw [subspaceV_def] at hBV
      exact (mem_uncoveredSet_iff.mp hB.1).2
        (isRhoCovered_iff.mpr ⟨K₀, Set.Subset.rfl, by omega, hind₀, hBV⟩)
    rw [deltaCount_def, hempty, Set.ncard_empty]; exact Nat.zero_le _
  · refine le_of_eq ?_
    have hcard_opt : Fintype.card (Option K₀) = Module.finrank F (Fin (R + 1) → F) := by
      rw [Fintype.card_option, Fintype.card_coe, hK₀_card, Module.finrank_fin_fun]
    let b₁ : Module.Basis (Option K₀) F (Fin (R + 1) → F) :=
      basisOfLinearIndependentOfCardEqFinrank (linearIndependent_extBasisVec hind₀ hPV) hcard_opt
    let b₂ : Module.Basis (Option K₀) F (Fin (R + 1) → F) :=
      basisOfLinearIndependentOfCardEqFinrank (linearIndependent_extBasisVec hind₀ hA₁V) hcard_opt
    have hb₁ : ∀ o, b₁ o = extBasisVec K₀ P o :=
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _)
    have hb₂ : ∀ o, b₂ o = extBasisVec K₀ A₁ o :=
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _)
    let φ : (Fin (R + 1) → F) ≃ₗ[F] (Fin (R + 1) → F) := b₁.equiv b₂ (Equiv.refl (Option K₀))
    let ψ : PG F R ≃ PG F R := Projectivization.mapEquiv φ
    have hφ_basis : ∀ o : Option K₀, φ (b₁ o) = b₂ o :=
      fun o ↦ by simp [φ]
    have hψ_fix : ∀ x ∈ K₀, ψ x = x := fun x hx ↦ by
      have hφx : φ x.rep = x.rep := by simpa [hb₁, hb₂, extBasisVec] using hφ_basis (some ⟨x, hx⟩)
      conv_lhs => rw [← x.mk_rep]
      rw [Projectivization.mapEquiv_mk]; simp_rw [hφx]; exact x.mk_rep
    have hψP : ψ P = A₁ := by
      have hφP : φ P.rep = A₁.rep := by simpa [hb₁, hb₂, extBasisVec] using hφ_basis none
      conv_lhs => rw [← P.mk_rep]
      rw [Projectivization.mapEquiv_mk]; simp_rw [hφP]; exact A₁.mk_rep
    have hφ_diff : ∀ v : Fin (R + 1) → F, φ v - v ∈ H.submodule := fun v ↦ by
      have hv : v = ∑ o : Option K₀, b₁.repr v o • b₁ o := (b₁.sum_repr v).symm
      have hφv : φ v = ∑ o : Option K₀, b₁.repr v o • b₂ o := by
        conv_lhs => rw [hv]
        rw [map_sum]; refine Finset.sum_congr rfl fun o _ ↦ ?_
        rw [LinearEquiv.map_smul, hφ_basis o]
      have hsub : φ v - v = b₁.repr v none • (A₁.rep - P.rep) := by
        calc φ v - v = (∑ o : Option K₀, b₁.repr v o • b₂ o) -
              (∑ o : Option K₀, b₁.repr v o • b₁ o) := congrArg₂ Sub.sub hφv hv
          _ = b₁.repr v none • (A₁.rep - P.rep) := by
              rw [Fintype.sum_option, Fintype.sum_option]; simp only [hb₁, hb₂, extBasisVec]
              rw [add_sub_add_comm, sub_self, add_zero, ← smul_sub]
      rw [hsub]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (mem_subspace_iff_rep_mem.mp hA₁H) (mem_subspace_iff_rep_mem.mp hPH))
    have hψH : ∀ Q : PG F R, ψ Q ∈ H ↔ Q ∈ H := fun Q ↦ by
      have hQ0 : φ Q.rep ≠ 0 := map_zero φ ▸ φ.injective.ne Q.rep_ne_zero
      have hψQ : ψ Q = Projectivization.mk F (φ Q.rep) hQ0 := mapEquiv_apply_eq_mk_rep φ Q hQ0
      rw [hψQ, ← Projectivization.Subspace.mem_submodule_iff _ hQ0, mem_subspace_iff_rep_mem]
      have hmem := hφ_diff Q.rep
      exact ⟨fun hφ ↦ by simpa using H.submodule.sub_mem hφ hmem,
        fun hQ ↦ by simpa using H.submodule.add_mem hmem hQ⟩
    have himgK₀ : ψ '' (K₀ : Set (PG F R)) = (K₀ : Set (PG F R)) := by
      ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, hψ_fix x hx]; exact hx,
        fun hy ↦ ⟨y, hy, hψ_fix y hy⟩⟩
    have himgIns : ψ '' insert P (K₀ : Set (PG F R)) = insert A₁ (K₀ : Set (PG F R)) := by
      rw [Set.image_insert_eq, hψP, himgK₀]
    have himgNew : ψ '' newlyCoveredOutside H (K₀ : Set (PG F R)) P =
        newlyCoveredOutside H (K₀ : Set (PG F R)) A₁ := by
      ext y
      refine ⟨fun ⟨B, hB, hBy⟩ ↦ ?_, fun hy ↦ ⟨ψ.symm y, ?_, ψ.apply_symm_apply y⟩⟩
      · subst hBy
        obtain ⟨⟨hB_unc, hBH⟩, hB_cov⟩ := mem_newlyCoveredOutside_iff.mp hB
        obtain ⟨hBK₀, hB_ncov⟩ := mem_uncoveredSet_iff.mp hB_unc
        refine mem_newlyCoveredOutside_iff.mpr ⟨⟨mem_uncoveredSet_iff.mpr
          ⟨fun hψK₀ ↦ hBK₀ ?_, fun hψ_cov ↦ hB_ncov ?_⟩, mt (hψH B).mp hBH⟩, ?_⟩
        · rw [← himgK₀] at hψK₀; obtain ⟨z, hzK₀, hzy⟩ := hψK₀; exact ψ.injective hzy ▸ hzK₀
        · rw [← himgK₀] at hψ_cov; exact (isRhoCovered_mapEquiv_iff φ).mp hψ_cov
        · rw [← himgIns]; exact (isRhoCovered_mapEquiv_iff φ).mpr hB_cov
      · set B := ψ.symm y
        have hψB : ψ B = y := ψ.apply_symm_apply y
        obtain ⟨⟨hy_unc, hyH⟩, hy_cov⟩ := mem_newlyCoveredOutside_iff.mp hy
        obtain ⟨hyK₀, hy_ncov⟩ := mem_uncoveredSet_iff.mp hy_unc
        refine mem_newlyCoveredOutside_iff.mpr ⟨⟨mem_uncoveredSet_iff.mpr
          ⟨fun hBK₀ ↦ hyK₀ ?_, fun hB_cov ↦ hy_ncov ?_⟩,
          fun hBH ↦ hyH (hψB ▸ (hψH B).mpr hBH)⟩, ?_⟩
        · rw [← hψB, ← himgK₀]; exact ⟨B, hBK₀, rfl⟩
        · rw [← hψB, ← himgK₀]; exact (isRhoCovered_mapEquiv_iff φ).mpr hB_cov
        · refine (isRhoCovered_mapEquiv_iff φ).mp ?_; rwa [himgIns, hψB]
    rw [deltaCount_def, deltaCount_def, ← himgNew, Set.ncard_image_of_injective _ ψ.injective]

/-- **Step-1 greedy average gain inequality**: for `1 ≤ R`, any `R`-element starting set `K₀` in
`R`-general position in `PG F R`, and any candidate `A₁ ∈ candidateSet H K₀ ∅` outside
`subspaceV K₀`, `A₁` attains at least `sumDelta H K₀ / (candidateSet H K₀ ∅).ncard`. -/
theorem avg_le_deltaCount_step_one_of_notMem_subspaceV {F : Type*} [Field F] [Finite F] {R : ℕ}
    (hR : 1 ≤ R) {H : PGSubspace F R} {K₀ : Finset (PG F R)} {A₁ : PG F R}
    (hK₀_card : K₀.card = R)
    (hK₀_gp : Projectivization.InGeneralPosition R (fun x : K₀ ↦ x.1))
    (hA₁ : A₁ ∈ candidateSet H K₀ ∅) (hA₁V : A₁ ∉ subspaceV K₀) :
    (sumDelta H K₀ : ℝ) / ((candidateSet H K₀ ∅).ncard : ℝ) ≤
      (deltaCount H (K₀ : Set (PG F R)) A₁ : ℝ) := by
  let C := (Set.toFinite (candidateSet H K₀ ∅)).toFinset
  have hC_card : C.card = (candidateSet H K₀ ∅).ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hnat : sumDelta H K₀ ≤
      (candidateSet H K₀ ∅).ncard * deltaCount H (K₀ : Set (PG F R)) A₁ := by
    rw [sumDelta_eq_sum_toFinset]
    refine (Finset.sum_le_sum fun P hPC ↦ ?_).trans_eq
      (by rw [Finset.sum_const, hC_card, smul_eq_mul])
    exact deltaCount_step_one_le_of_notMem_subspaceV hR hK₀_card hK₀_gp
      (mem_candidateSet_iff.mp hA₁).1 hA₁V ((Set.Finite.mem_toFinset _).mp hPC)
  have hpos : 0 < ((candidateSet H K₀ ∅).ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr ⟨A₁, hA₁⟩)
  rw [div_le_iff₀ hpos, mul_comm]; exact_mod_cast hnat

private lemma mem_candidateSet_stepPrefix_of_ambient {F ι : Type*} [Field F] {R : ℕ}
    {f : ι → PG F R} {H : PGSubspace F R} {K_prev : Finset (PG F R)} {P_step : Fin R → PG F R}
    (hgp : Projectivization.InGeneralPosition R f)
    (hK_mem : ∀ x ∈ K_prev, ∃ i : ι, f i = x)
    (hP_mem : ∀ k : Fin R, ∃ i : ι, f i = P_step k)
    (hdisj : Disjoint (H : Set (PG F R)) (K_prev : Set (PG F R)))
    (hP_H : ∀ k : Fin R, P_step k ∈ H) (hinj : Function.Injective P_step) (k : Fin R) :
    P_step k ∈ candidateSet H K_prev (stepPrefix P_step k.1) := by
  classical
  refine mem_candidateSet_iff.mpr ⟨hP_H k, fun hforb ↦ ?_⟩
  obtain ⟨D, hD_sub, hD_card, hDT⟩ := mem_forbiddenUnion_iff.mp hforb
  have hk_not_D : P_step k ∉ D := fun hkD ↦ by
    rcases hD_sub hkD with hkK | hkP
    · exact Set.disjoint_left.mp hdisj (hP_H k) hkK
    · rw [stepPrefix_def] at hkP
      obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hkP)
      exact ((Finset.mem_filter.mp hj).2).ne (congrArg Fin.val (hinj hjk))
  let E : Finset (PG F R) := insert (P_step k) D
  have hE_amb : ∀ x : E, ∃ i : ι, f i = x.1 := fun x ↦ by
    rcases Finset.mem_insert.mp x.2 with hx | hxD
    · rw [hx]; exact hP_mem k
    · rcases hD_sub hxD with hxK | hxP
      · exact hK_mem x.1 hxK
      · rw [stepPrefix_def] at hxP
        obtain ⟨j, _, hjx⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxP)
        rw [← hjx]; exact hP_mem j
  choose g hg using hE_amb
  have hg_inj : Function.Injective g := fun x₁ x₂ h ↦ Subtype.ext (by rw [← hg x₁, ← hg x₂, h])
  have hE_card : E.card = R := by
    have := k.2; rw [Finset.card_insert_of_notMem hk_not_D, hD_card]; omega
  have hindE : Projectivization.Independent (fun x : E ↦ x.1) := by
    have hind_g := (hgp.comp_injective hg_inj) Finset.univ (by simp [hE_card])
    convert hind_g.comp_injective (h := fun x : E ↦ ⟨x, Finset.mem_univ x⟩)
      (fun _ _ h ↦ Subtype.mk.inj h) using 1
    ext x; exact (hg x).symm
  have hdimE : Module.finrank F (subspaceV E).submodule = R := by
    rw [subspaceV_def, Projectivization.Subspace.submodule_span_eq_span_rep]
    have himg : Projectivization.rep '' (E : Set (PG F R)) = Set.range (fun x : E ↦ x.1.rep) := by
      ext v; simp
    rw [himg]
    exact (linearIndependent_iff_card_eq_finrank_span.mp
      (Projectivization.independent_iff.mp hindE)).symm.trans ((Fintype.card_coe E).trans hE_card)
  have hle : (subspaceV E).submodule ≤ (subspaceV D).submodule := by
    apply Projectivization.Subspace.submodule.monotone
    rw [subspaceV_def, Projectivization.Subspace.span_le_subspace_iff]; intro x hx
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxD
    · exact (mem_subspaceT_iff.mp hDT).1
    · rw [subspaceV_def]; exact Projectivization.Subspace.subset_span (D : Set (PG F R)) hxD
  have hdimD_le : Module.finrank F (subspaceV D).submodule ≤ R - 1 := by
    have hD_fin : (D : Set (PG F R)).Finite := D.finite_toSet
    rw [subspaceV_def, Projectivization.Subspace.submodule_span_eq_span_rep]
    exact (finrank_span_le_ncard _ (hD_fin.image _)).trans
      ((Set.ncard_image_le hD_fin).trans (by rw [Set.ncard_coe_finset]; exact hD_card.le))
  have hmono := Submodule.finrank_mono hle
  have hk_pos : 1 ≤ R := Nat.pos_of_ne_zero (Fin.pos k).ne'
  omega

private lemma sumDelta_eq_sum_ncard_biUnion_affineGamma {F : Type*} [Field F] [Finite F]
    {R : ℕ} (hR : 2 ≤ R) {H : PGSubspace F R} {K_prev : Finset (PG F R)}
    (hK_card : R ≤ K_prev.card)
    (hgp : Projectivization.InGeneralPosition R (fun x : K_prev ↦ x.1)) :
    sumDelta H K_prev =
      ∑ B ∈ (Set.toFinite (uncoveredSet (K_prev : Set (PG F R)) \ (H : Set (PG F R)))).toFinset,
        (⋃ D ∈ K_prev.powersetCard (R - 1), affineGamma H K_prev D B).ncard := by
  classical
  let C := (Set.toFinite (candidateSet H K_prev ∅)).toFinset
  let U := (Set.toFinite (uncoveredSet (K_prev : Set (PG F R)) \ (H : Set (PG F R)))).toFinset
  rw [sumDelta_eq_sum_toFinset]
  have hLHS : ∀ P ∈ C, deltaCount H (K_prev : Set (PG F R)) P =
      (U.filter fun B ↦ B ∈ newlyCoveredOutside H (K_prev : Set (PG F R)) P).card := fun P _ ↦ by
    rw [deltaCount_def, ← Set.ncard_coe_finset]; congr 1; ext B
    simp only [Finset.mem_filter, U, Set.Finite.mem_toFinset, Set.mem_sdiff, SetLike.mem_coe,
      mem_newlyCoveredOutside_iff, and_self_left]
  have hRHS : ∀ B ∈ U,
      (⋃ D ∈ K_prev.powersetCard (R - 1), affineGamma H K_prev D B).ncard =
        (C.filter fun P ↦ B ∈ newlyCoveredOutside H (K_prev : Set (PG F R)) P).card :=
      fun B hBU ↦ by
    obtain ⟨hB_unc, hBH⟩ := (Set.Finite.mem_toFinset _).mp hBU
    rw [← Set.ncard_coe_finset]; congr 1; ext P
    simp only [SetLike.mem_coe, Finset.mem_filter, C, Set.Finite.mem_toFinset]
    exact ⟨fun hP_un ↦
        let ⟨D, hD, hPG⟩ := Set.mem_iUnion₂.mp hP_un
        have hPC := affineGamma_subset_candidateSet H K_prev D B hPG
        ⟨hPC, (mem_newlyCoveredOutside_iff_exists_affineGamma hR hK_card hgp hPC hB_unc hBH).mpr
          ⟨D, hD, hPG⟩⟩,
      fun ⟨hPC, hB_new⟩ ↦
        let ⟨D, hD, hPG⟩ :=
          (mem_newlyCoveredOutside_iff_exists_affineGamma hR hK_card hgp hPC hB_unc hBH).mp hB_new
        Set.mem_iUnion₂.mpr ⟨D, hD, hPG⟩⟩
  rw [Finset.sum_congr rfl hLHS, Finset.sum_congr rfl hRHS]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; exact Finset.sum_comm

/-! ### 2. Counterexample 1: Cross-exclusion in `sumDelta` (`PG (ZMod 17) 3`, `w = 2`) -/

private def ce1Vec : Fin 6 → Fin 4 → ZMod 17
  | 0 => ![1, 0, 0, 0]
  | 1 => ![0, 1, 0, 0]
  | 2 => ![0, 0, 1, 0]
  | 3 => ![0, 0, 16, 1]
  | 4 => ![0, 16, 0, 1]
  | 5 => ![16, 0, 0, 1]

private lemma ce1Vec_ne_zero (i : Fin 6) : ce1Vec i ≠ 0 := by
  fin_cases i <;> intro h <;>
    first
    | (have := congrFun h 0; revert this; decide)
    | (have := congrFun h 1; revert this; decide)
    | (have := congrFun h 2; revert this; decide)

private def ce1Pt (i : Fin 6) : PG (ZMod 17) 3 :=
  Projectivization.mk (ZMod 17) (ce1Vec i) (ce1Vec_ne_zero i)

private lemma ce1Pt_mem_coordHyperplane_iff (i : Fin 6) (c : Fin 4 → ZMod 17) :
    ce1Pt i ∈ coordHyperplane c ↔ ∑ m : Fin 4, c m * ce1Vec i m = 0 :=
  mem_coordHyperplane_mk_iff (ce1Vec_ne_zero i)

private lemma ce1_minors_nonzero :
    ∀ i j k : Fin 6, i < j → j < k →
      ∃ c₀ c₁ c₂ : Fin 4,
        Matrix.det (Matrix.of fun (r c : Fin 3) ↦
          ce1Vec (![i, j, k] r) (![c₀, c₁, c₂] c)) ≠ 0 := by decide

private lemma ce1Pt_inGeneralPosition_three :
    Projectivization.InGeneralPosition 3 ce1Pt := by
  intro s hs; classical
  obtain ⟨t, hst, -, ht_card⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hs (by decide)
  let emb : Fin 3 ↪o Fin 6 := t.orderEmbOfFin ht_card
  obtain ⟨c₀, c₁, c₂, hdet⟩ := ce1_minors_nonzero (emb 0) (emb 1) (emb 2)
    (emb.strictMono (by decide)) (emb.strictMono (by decide))
  have hli3 : LinearIndependent (ZMod 17) (fun r : Fin 3 ↦ ce1Vec (emb r)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    let M : Matrix (Fin 3) (Fin 3) (ZMod 17) :=
      Matrix.of fun r c ↦ ce1Vec (emb r) (![c₀, c₁, c₂] c)
    have hM_det : M.det ≠ 0 := by convert hdet using 2; ext r c; fin_cases r <;> rfl
    have hvec : M.vecMul g = 0 := by
      ext c; change ∑ r : Fin 3, g r * ce1Vec (emb r) (![c₀, c₁, c₂] c) = 0
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg (![c₀, c₁, c₂] c)
    exact fun r ↦ congrFun (Matrix.eq_zero_of_vecMul_eq_zero hM_det hvec) r
  have hind3 : Projectivization.Independent (fun r : Fin 3 ↦ ce1Pt (emb r)) :=
    Projectivization.Independent.mk (fun r : Fin 3 ↦ ce1Vec (emb r))
      (fun r ↦ ce1Vec_ne_zero (emb r)) hli3
  have hs_mem : ∀ x : s, ∃ r : Fin 3, emb r = x.1 := fun x ↦ by
    have hx_rng : x.1 ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin t ht_card]; exact hst x.2
    exact hx_rng
  choose idx hidx using hs_mem
  have hidx_inj : Function.Injective idx := fun x₁ x₂ h ↦
    Subtype.ext (by rw [← hidx x₁, ← hidx x₂, h])
  convert hind3.comp_injective hidx_inj using 1
  ext x; exact congrArg ce1Pt (hidx x).symm

private lemma ce1Pt_injective : Function.Injective ce1Pt :=
  Projectivization.inGeneralPosition_two_iff_injective.mp
    (ce1Pt_inGeneralPosition_three.mono (by decide))

private def ce1Hyp1 : PGSubspace (ZMod 17) 3 := coordHyperplane ![1, 1, 1, 1]
private def ce1Hyp2 : PGSubspace (ZMod 17) 3 := coordHyperplane ![1, 2, 3, 5]

private def ce1Step1Pts : Fin 3 → PG (ZMod 17) 3
  | 0 => ce1Pt 3
  | 1 => ce1Pt 4
  | 2 => ce1Pt 5

private noncomputable def ce1K0 : Finset (PG (ZMod 17) 3) := by
  classical exact ({0, 1, 2} : Finset (Fin 6)).image ce1Pt

private noncomputable def ce1K1 : Finset (PG (ZMod 17) 3) := by
  classical exact Finset.univ.image ce1Pt

private lemma ce1K0_eq_image [DecidableEq (PG (ZMod 17) 3)] :
    ce1K0 = ({0, 1, 2} : Finset (Fin 6)).image ce1Pt := by unfold ce1K0; ext x; simp

private lemma ce1K0_card : ce1K0.card = 3 := by
  classical rw [ce1K0_eq_image, Finset.card_image_of_injective _ ce1Pt_injective]; decide

private lemma ce1K0_gp : Projectivization.InGeneralPosition 3 (fun x : ce1K0 ↦ x.1) := by
  classical
  have himg : ∀ x : ce1K0, ∃ i : Fin 6, ce1Pt i = x.1 := fun x ↦ by
    let y : PG (ZMod 17) 3 := x.1
    have hy : y ∈ ce1K0 := x.2
    rw [ce1K0_eq_image] at hy; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy; exact ⟨i, hi⟩
  choose g hg using himg
  have hg_inj : Function.Injective g := fun x₁ x₂ h ↦ Subtype.ext (by rw [← hg x₁, ← hg x₂, h])
  convert ce1Pt_inGeneralPosition_three.comp_injective hg_inj using 1
  ext x; exact (hg x).symm

private lemma ce1Hyp1_isHyperplane : IsProjectiveHyperplane ce1Hyp1 :=
  isProjectiveHyperplane_coordHyperplane (by intro h; have := congrFun h 0; revert this; decide)

private lemma ce1Hyp2_isHyperplane : IsProjectiveHyperplane ce1Hyp2 :=
  isProjectiveHyperplane_coordHyperplane (by intro h; have := congrFun h 0; revert this; decide)

private lemma ce1Hyp1_disjoint_K0 :
    Disjoint (ce1Hyp1 : Set (PG (ZMod 17) 3)) (ce1K0 : Set (PG (ZMod 17) 3)) := by
  classical
  rw [Set.disjoint_right]; intro P hP hPH
  have hP' : P ∈ ({0, 1, 2} : Finset (Fin 6)).image ce1Pt := by rwa [← ce1K0_eq_image]
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hP'
  rw [SetLike.mem_coe, ce1Hyp1, ce1Pt_mem_coordHyperplane_iff] at hPH
  have hcheck : ∀ i : Fin 6, i ∈ ({0, 1, 2} : Finset (Fin 6)) →
      ∑ m : Fin 4, ![1, 1, 1, 1] m * ce1Vec i m ≠ 0 := by decide
  exact hcheck i hi hPH

private lemma ce1Hyp2_disjoint_K1 :
    Disjoint (ce1Hyp2 : Set (PG (ZMod 17) 3)) (ce1K1 : Set (PG (ZMod 17) 3)) := by
  classical
  rw [Set.disjoint_right]; intro P hP hPH
  have hP' : P ∈ Finset.univ.image ce1Pt := by simpa [ce1K1] using hP
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP'
  rw [SetLike.mem_coe, ce1Hyp2, ce1Pt_mem_coordHyperplane_iff] at hPH
  revert hPH; fin_cases i <;> decide

private lemma ce1Step1Pts_mem (k : Fin 3) :
    ce1Step1Pts k ∈ candidateSet ce1Hyp1 ce1K0 (stepPrefix ce1Step1Pts k.1) := by
  refine mem_candidateSet_stepPrefix_of_ambient ce1Pt_inGeneralPosition_three
    (fun x hx ↦ ?_) (fun j ↦ ?_) ce1Hyp1_disjoint_K0 (fun j ↦ ?_) (fun a b hab ↦ ?_) k
  · classical rw [ce1K0_eq_image] at hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i, rfl⟩
  · fin_cases j <;> [exact ⟨3, rfl⟩; exact ⟨4, rfl⟩; exact ⟨5, rfl⟩]
  · fin_cases j <;> (dsimp [ce1Step1Pts, ce1Hyp1]; rw [ce1Pt_mem_coordHyperplane_iff]; decide)
  · fin_cases a <;> fin_cases b <;>
      first | rfl | (exfalso; have := ce1Pt_injective hab; revert this; decide)

private lemma ce1K1_card_and_gp :
    ce1K1.card = 2 * 3 ∧ Projectivization.InGeneralPosition 3 (fun x : ce1K1 ↦ x.1) := by
  classical
  have heq : ce1K1 = Finset.univ.image ce1Pt := by unfold ce1K1; ext x; simp
  refine ⟨by rw [heq, Finset.card_image_of_injective _ ce1Pt_injective, Finset.card_fin], ?_⟩
  have himg : ∀ x : ce1K1, ∃ i : Fin 6, ce1Pt i = x.1 := fun x ↦ by
    let y : PG (ZMod 17) 3 := x.1
    have hy : y ∈ ce1K1 := x.2
    rw [heq] at hy; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy; exact ⟨i, hi⟩
  choose g hg using himg
  have hg_inj : Function.Injective g := fun x₁ x₂ h ↦ Subtype.ext (by rw [← hg x₁, ← hg x₂, h])
  convert ce1Pt_inGeneralPosition_three.comp_injective hg_inj using 1
  ext x; exact (hg x).symm

private lemma ce1_step2_exists :
    ∃ P_step₂ : Fin 3 → PG (ZMod 17) 3,
      (∀ k : Fin 3, P_step₂ k ∈ candidateSet ce1Hyp2 ce1K1 (stepPrefix P_step₂ k.1)) ∧
      (sumDelta ce1Hyp2 ce1K1 : ℝ) / ((candidateSet ce1Hyp2 ce1K1 ∅).ncard : ℝ) ≤
        (deltaCount ce1Hyp2 (ce1K1 : Set (PG (ZMod 17) 3)) (P_step₂ 0) : ℝ) := by
  classical
  obtain ⟨hK1_card, hK1_gp⟩ := ce1K1_card_and_gp
  have hgpU : Projectivization.InGeneralPosition 3
      (fun x : (ce1K1 ∪ ∅ : Finset (PG (ZMod 17) 3)) ↦ x.1) := by
    rw [Finset.union_empty]; exact hK1_gp
  have hb1 : bCount 3 2 1 ≤ Fintype.card (ZMod 17) + 1 := by rw [bCount_def, ZMod.card]; decide
  have hne := candidateSet_nonempty_of_bCount_le_card_add_one (R := 3) (w := 2) (i := 1)
    le_rfl (by decide) le_rfl (by decide) ce1Hyp2_isHyperplane ce1Hyp2_disjoint_K1
    (by simp) hK1_card (by simp) hgpU hb1
  obtain ⟨A₁, hA₁, _, hA₁_avg⟩ := exists_leading_point_ge_avg hne
  have hsuff : (bCount 3 2 3 : ℝ) + (Fintype.card (ZMod 17) : ℝ) <
      ((Fintype.card (ZMod 17) : ℝ) ^ 3 - 1) /
        ((Fintype.card (ZMod 17) : ℝ) ^ (3 - 2) - 1) := by
    have hb3 : bCount 3 2 3 = 28 := by rw [bCount_def]; decide
    rw [hb3, ZMod.card]; norm_num
  obtain ⟨P_step₂, hP0, hP_mem⟩ := exists_stepPts_extending_leading (R := 3) (w := 2)
    le_rfl (by decide) ce1Hyp2_isHyperplane ce1Hyp2_disjoint_K1 hK1_card hK1_gp hA₁ hsuff
  exact ⟨P_step₂, hP_mem, hP0.symm ▸ hA₁_avg⟩

/-- Explicit 2-step greedy `ConstructionBTrace` in `PG (ZMod 17) 3` witnessing strict
cross-exclusion in `sumDelta` at step `w = 2`. -/
noncomputable def eq32CounterexampleTrace : ConstructionBTrace (ZMod 17) 3 2 where
  K
    | 0 => ce1K0
    | 1 => ce1K1
    | 2 => by classical exact ce1K1 ∪ Finset.univ.image ce1_step2_exists.choose
  hyp
    | 0 => ce1Hyp1
    | 1 => ce1Hyp2
  stepPts
    | 0 => ce1Step1Pts
    | 1 => ce1_step2_exists.choose
  card_zero := ce1K0_card
  gp_zero := ce1K0_gp
  hyp_isHyperplane m := by fin_cases m <;> [exact ce1Hyp1_isHyperplane; exact ce1Hyp2_isHyperplane]
  hyp_disjoint m := by fin_cases m <;> [exact ce1Hyp1_disjoint_K0; exact ce1Hyp2_disjoint_K1]
  stepPts_mem m k := by
    fin_cases m <;> [exact ce1Step1Pts_mem k; exact ce1_step2_exists.choose_spec.1 k]
  K_succ m := by
    classical
    fin_cases m
    · change (ce1K1 : Set (PG (ZMod 17) 3)) =
        (ce1K0 : Set (PG (ZMod 17) 3)) ∪ Set.range ce1Step1Pts
      have heq : (ce1K1 : Set (PG (ZMod 17) 3)) = Set.range ce1Pt := by unfold ce1K1; ext x; simp
      rw [heq, ce1K0_eq_image, Finset.coe_image]
      ext P
      simp only [Set.mem_range, Set.mem_union, Set.mem_image, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun ⟨i, hi⟩ ↦ by
          subst hi; fin_cases i
          · exact Or.inl ⟨0, Or.inl rfl, rfl⟩
          · exact Or.inl ⟨1, Or.inr (Or.inl rfl), rfl⟩
          · exact Or.inl ⟨2, Or.inr (Or.inr rfl), rfl⟩
          · exact Or.inr ⟨0, rfl⟩
          · exact Or.inr ⟨1, rfl⟩
          · exact Or.inr ⟨2, rfl⟩,
        fun h ↦ by
          rcases h with ⟨i, rfl | rfl | rfl, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · fin_cases k <;> [exact ⟨3, rfl⟩; exact ⟨4, rfl⟩; exact ⟨5, rfl⟩]⟩
    · dsimp only [Fin.succ, Fin.castSucc]; ext x; simp

private lemma ce1_B0_dets_nonzero :
    ∀ i j k : Fin 6, i < j → j < k →
      Matrix.det ![ce1Vec i, ce1Vec j, ce1Vec k, ![2, 16, 16, 3]] ≠ (0 : ZMod 17) := by decide

/-- **Strict failure of the unadjusted double-counting identity at step `w = 2` in
`PG (ZMod 17) 3`**: on `T := eq32CounterexampleTrace`, all standing and step-level assumptions hold
(`2 * 3 < 17 + 1`, `bCount 3 2 1 ≤ 17 + 1`, `(bCount 3 2 3 : ℝ) + 17 < (17^3 - 1) / (17 - 1)`),
every step chooses a greedy leading point exceeding the average gain, and at step `w = 2` (`m = 1`)
`sumDelta (T.hyp 1) (T.K 1)` is strictly smaller than the sum over uncovered points outside
`T.hyp 1` of the cardinalities of
`⋃ D ∈ (T.K 1).powersetCard (3 - 1), (subspaceGamma (T.hyp 1) D B \ subspaceT (T.hyp 1) D)`. -/
theorem sumDelta_lt_sum_wideGamma_eq32CounterexampleTrace :
    let T := eq32CounterexampleTrace
    (T.K 0).card = 3 ∧
      2 * 3 < Fintype.card (ZMod 17) + 1 ∧
      bCount 3 2 1 ≤ Fintype.card (ZMod 17) + 1 ∧
      (bCount 3 2 3 : ℝ) + (Fintype.card (ZMod 17) : ℝ) <
        ((Fintype.card (ZMod 17) : ℝ) ^ 3 - 1) /
          ((Fintype.card (ZMod 17) : ℝ) ^ (3 - 2) - 1) ∧
      (∀ m : Fin 2,
        (sumDelta (T.hyp m) (T.K m.castSucc) : ℝ) /
            ((candidateSet (T.hyp m) (T.K m.castSucc) ∅).ncard : ℝ) ≤
          (deltaCount (T.hyp m) (T.K m.castSucc : Set (PG (ZMod 17) 3)) (T.stepPts m 0) : ℝ)) ∧
      sumDelta (T.hyp 1) (T.K 1) <
        ∑ B ∈ (Set.toFinite
            (uncoveredSet (T.K 1 : Set (PG (ZMod 17) 3)) \
              (T.hyp 1 : Set (PG (ZMod 17) 3)))).toFinset,
          (⋃ D ∈ (T.K 1).powersetCard (3 - 1),
            ((subspaceGamma (T.hyp 1) D B : Set (PG (ZMod 17) 3)) \
              (subspaceT (T.hyp 1) D : Set (PG (ZMod 17) 3)))).ncard := by
  classical
  dsimp only
  have hskew : 2 * 3 < Fintype.card (ZMod 17) + 1 := by rw [ZMod.card]; decide
  have hb1 : bCount 3 2 1 ≤ Fintype.card (ZMod 17) + 1 := by rw [bCount_def, ZMod.card]; decide
  have hsuff : (bCount 3 2 3 : ℝ) + (Fintype.card (ZMod 17) : ℝ) <
      ((Fintype.card (ZMod 17) : ℝ) ^ 3 - 1) /
        ((Fintype.card (ZMod 17) : ℝ) ^ (3 - 2) - 1) := by
    have hb3 : bCount 3 2 3 = 28 := by rw [bCount_def]; decide
    rw [hb3, ZMod.card]; norm_num
  have havg : ∀ m : Fin 2,
      (sumDelta (eq32CounterexampleTrace.hyp m) (eq32CounterexampleTrace.K m.castSucc) : ℝ) /
          ((candidateSet (eq32CounterexampleTrace.hyp m)
            (eq32CounterexampleTrace.K m.castSucc) ∅).ncard : ℝ) ≤
        (deltaCount (eq32CounterexampleTrace.hyp m)
          (eq32CounterexampleTrace.K m.castSucc : Set (PG (ZMod 17) 3))
          (eq32CounterexampleTrace.stepPts m 0) : ℝ) := fun m ↦ by
    fin_cases m
    · dsimp [eq32CounterexampleTrace]
      have hA4_cand : ce1Step1Pts 0 ∈ candidateSet ce1Hyp1 ce1K0 ∅ := by
        simpa using ce1Step1Pts_mem 0
      have hA4_notV : ce1Step1Pts 0 ∉ subspaceV ce1K0 := by
        refine mk_notMem_subspaceV_of_coordForm_zero (c := ![0, 0, 0, 1]) (ce1Vec_ne_zero 3)
          (fun Q hQ ↦ ?_) (by decide)
        rw [ce1K0_eq_image] at hQ
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hQ
        obtain ⟨a, ha⟩ := rep_mk_smul_eq (ce1Vec_ne_zero i)
        rw [ce1Pt, ha, LinearMap.map_smul]
        have h0 : ∀ j ∈ ({0, 1, 2} : Finset (Fin 6)),
            coordForm ![0, 0, 0, 1] (ce1Vec j) = 0 := by decide
        simp [h0 i hi]
      exact avg_le_deltaCount_step_one_of_notMem_subspaceV (by decide) ce1K0_card ce1K0_gp
        hA4_cand hA4_notV
    · dsimp [eq32CounterexampleTrace]; exact ce1_step2_exists.choose_spec.2
  refine ⟨eq32CounterexampleTrace.card_zero, hskew, hb1, hsuff, havg, ?_⟩
  change sumDelta ce1Hyp2 ce1K1 < _
  obtain ⟨hK1_card, hK1_gp⟩ := ce1K1_card_and_gp
  rw [sumDelta_eq_sum_ncard_biUnion_affineGamma (by decide) (by omega : 3 ≤ ce1K1.card) hK1_gp]
  let U := (Set.toFinite (uncoveredSet (ce1K1 : Set (PG (ZMod 17) 3)) \
    (ce1Hyp2 : Set (PG (ZMod 17) 3)))).toFinset
  let affU : PG (ZMod 17) 3 → Set (PG (ZMod 17) 3) := fun B ↦
    ⋃ D ∈ ce1K1.powersetCard (3 - 1), affineGamma ce1Hyp2 ce1K1 D B
  let wideU : PG (ZMod 17) 3 → Set (PG (ZMod 17) 3) := fun B ↦
    ⋃ D ∈ ce1K1.powersetCard (3 - 1),
      ((subspaceGamma ce1Hyp2 D B : Set (PG (ZMod 17) 3)) \
        (subspaceT ce1Hyp2 D : Set (PG (ZMod 17) 3)))
  have hsub_all : ∀ B : PG (ZMod 17) 3, affU B ⊆ wideU B := fun B P hP ↦ by
    obtain ⟨D, hD, hPG⟩ := Set.mem_iUnion₂.mp hP
    obtain ⟨hPG_gam, hPG_nforb⟩ := mem_affineGamma_iff.mp hPG
    refine Set.mem_iUnion₂.mpr ⟨D, hD, hPG_gam, fun hPT ↦ hPG_nforb ?_⟩
    rw [forbiddenUnion_def]
    have hDU : D ∈ (ce1K1 ∪ ∅).powersetCard (3 - 1) := by simpa using hD
    exact Set.mem_biUnion hDU hPT
  have hle_all : ∀ B ∈ U, (affU B).ncard ≤ (wideU B).ncard :=
    fun B _ ↦ Set.ncard_le_ncard (hsub_all B) (Set.toFinite _)
  let vB₀ : Fin 4 → ZMod 17 := ![2, 16, 16, 3]
  have hvB₀ : vB₀ ≠ 0 := by intro h; have := congrFun h 0; revert this; decide
  let B₀ : PG (ZMod 17) 3 := Projectivization.mk (ZMod 17) vB₀ hvB₀
  let vP₀ : Fin 4 → ZMod 17 := ![2, 16, 0, 0]
  have hvP₀ : vP₀ ≠ 0 := by intro h; have := congrFun h 0; revert this; decide
  let P₀ : PG (ZMod 17) 3 := Projectivization.mk (ZMod 17) vP₀ hvP₀
  have hK1_coe : (ce1K1 : Set (PG (ZMod 17) 3)) = Set.range ce1Pt := by unfold ce1K1; ext x; simp
  have hB₀_not_H : B₀ ∉ ce1Hyp2 := by rw [ce1Hyp2, mem_coordHyperplane_mk_iff]; decide
  have hB₀_not_cov : ¬ IsRhoCovered (ce1K1 : Set (PG (ZMod 17) 3)) (3 - 1) B₀ := by
    intro hcov; rcases isRhoCovered_iff.mp hcov with ⟨T, hTK₁, hT_card, _, hBT⟩
    have hex_idx : ∀ x : T, ∃ i : Fin 6, ce1Pt i = x.1 := fun x ↦ by
      have hx := hTK₁ x.2; rwa [hK1_coe] at hx
    choose idx hidx using hex_idx
    have hidx_inj : Function.Injective idx := fun x₁ x₂ h ↦
      Subtype.ext (by rw [← hidx x₁, ← hidx x₂, h])
    let s : Finset (Fin 6) := T.attach.map ⟨idx, hidx_inj⟩
    have hs_card : s.card = 3 := by simpa [s] using hT_card
    let emb : Fin 3 ↪o Fin 6 := s.orderEmbOfFin hs_card
    have hdet := ce1_B0_dets_nonzero (emb 0) (emb 1) (emb 2)
      (emb.strictMono (by decide)) (emb.strictMono (by decide))
    have hvB_span : vB₀ ∈ Submodule.span (ZMod 17) (Set.range fun r : Fin 3 ↦ ce1Vec (emb r)) := by
      have h1 : vB₀ ∈ Submodule.span (ZMod 17)
          (Projectivization.rep '' (T : Set (PG (ZMod 17) 3))) := by
        rw [← Projectivization.Subspace.submodule_span_eq_span_rep,
          Projectivization.Subspace.mem_submodule_iff _ hvB₀]; exact hBT
      refine Submodule.span_le.mpr ?_ h1
      rintro _ ⟨x, hxT, rfl⟩
      have hmem_rng : idx ⟨x, hxT⟩ ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin s hs_card]
        exact Finset.mem_map_of_mem _ (Finset.mem_attach T ⟨x, hxT⟩)
      obtain ⟨r, hr⟩ := hmem_rng
      have hce : ce1Pt (emb r) = x := by rw [hr, hidx ⟨x, hxT⟩]
      obtain ⟨a, ha⟩ := rep_mk_smul_eq (ce1Vec_ne_zero (emb r))
      rw [← hce, ce1Pt, ha]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 17)).mp hvB_span
    let c : Fin 4 → ZMod 17 := ![g 0, g 1, g 2, -1]
    have hc_ne : c ≠ 0 := fun h ↦ by
      have h3 : (-1 : ZMod 17) = 0 := congrFun h 3
      revert h3; decide
    let M : Matrix (Fin 4) (Fin 4) (ZMod 17) :=
      Matrix.of ![ce1Vec (emb 0), ce1Vec (emb 1), ce1Vec (emb 2), vB₀]
    have hmul : M.vecMul c = 0 := by
      ext j
      change (∑ r : Fin 4, c r * M r j) = 0
      rw [Fin.sum_univ_four]
      have hc0 : c 0 = g 0 := rfl
      have hc1 : c 1 = g 1 := rfl
      have hc2 : c 2 = g 2 := rfl
      have hc3 : c 3 = -1 := rfl
      have hm0 : M 0 j = ce1Vec (emb 0) j := rfl
      have hm1 : M 1 j = ce1Vec (emb 1) j := rfl
      have hm2 : M 2 j = ce1Vec (emb 2) j := rfl
      have hm3 : M 3 j = vB₀ j := rfl
      rw [hc0, hc1, hc2, hc3, hm0, hm1, hm2, hm3]
      have hj := congrFun hg j
      simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
      linear_combination hj
    exact hc_ne (Matrix.eq_zero_of_vecMul_eq_zero hdet hmul)
  have hB₀_unc : B₀ ∈ uncoveredSet (ce1K1 : Set (PG (ZMod 17) 3)) := by
    have hind0 : Projectivization.Independent (fun x : eq32CounterexampleTrace.K 0 ↦ x.1) :=
      (eq32CounterexampleTrace.gp_zero Finset.univ
        (by simp [eq32CounterexampleTrace.card_zero])).comp_injective
        (h := fun x ↦ ⟨x, Finset.mem_univ x⟩) (fun _ _ h ↦ Subtype.mk.inj h)
    exact (mem_uncoveredSet_iff_not_isRhoCovered (by decide)
      (Finset.coe_subset.mpr (eq32CounterexampleTrace.K_zero_subset 1))
      eq32CounterexampleTrace.card_zero hind0).mpr hB₀_not_cov
  have hB₀U : B₀ ∈ U := (Set.Finite.mem_toFinset _).mpr ⟨hB₀_unc, hB₀_not_H⟩
  let D₁ : Finset (PG (ZMod 17) 3) := {ce1Pt 2, ce1Pt 3}
  let D₂ : Finset (PG (ZMod 17) 3) := {ce1Pt 0, ce1Pt 1}
  have hD₁_mem : D₁ ∈ ce1K1.powersetCard (3 - 1) := by
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_,
      Finset.card_pair (fun h ↦ by have := ce1Pt_injective h; revert this; decide)⟩
    rw [← Finset.mem_coe, hK1_coe]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ⟨2, rfl⟩
    · exact ⟨3, (Finset.mem_singleton.mp hx').symm⟩
  have hD₂_mem : D₂ ∈ ce1K1.powersetCard (3 - 1) := by
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_,
      Finset.card_pair (fun h ↦ by have := ce1Pt_injective h; revert this; decide)⟩
    rw [← Finset.mem_coe, hK1_coe]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ⟨0, rfl⟩
    · exact ⟨1, (Finset.mem_singleton.mp hx').symm⟩
  have hP₀_H : P₀ ∈ ce1Hyp2 := by rw [ce1Hyp2, mem_coordHyperplane_mk_iff]; decide
  have hP₀_V₂ : P₀ ∈ subspaceV D₂ := by
    rw [subspaceV_def, ← Projectivization.Subspace.mem_submodule_iff _ hvP₀,
      Projectivization.Subspace.submodule_span_eq_span_rep]
    have hlin : vP₀ = (2 : ZMod 17) • ce1Vec 0 + (16 : ZMod 17) • ce1Vec 1 := by
      ext j; fin_cases j <;> decide
    rw [hlin]; exact add_mem
      (Submodule.smul_mem _ _ (vec_mem_span_rep_of_mk_mem (ce1Vec_ne_zero 0) (by simp [D₂, ce1Pt])))
      (Submodule.smul_mem _ _ (vec_mem_span_rep_of_mk_mem (ce1Vec_ne_zero 1) (by simp [D₂, ce1Pt])))
  have hP₀_forb : P₀ ∈ forbiddenUnion ce1Hyp2 ce1K1 ∅ := by
    rw [forbiddenUnion_def]
    exact Set.mem_biUnion (by simpa using hD₂_mem) (mem_subspaceT_iff.mpr ⟨hP₀_V₂, hP₀_H⟩)
  have hP₀_not_aff : P₀ ∉ affU B₀ := fun hmem ↦ by
    obtain ⟨D, _, hPG⟩ := Set.mem_iUnion₂.mp hmem; exact (mem_affineGamma_iff.mp hPG).2 hP₀_forb
  have hP₀_Sig₁ : P₀ ∈ subspaceSigma D₁ B₀ := by
    rw [subspaceSigma_def, ← Projectivization.Subspace.mem_submodule_iff _ hvP₀,
      Projectivization.Subspace.submodule_span_eq_span_rep]
    have hlin : vP₀ = (1 : ZMod 17) • vB₀ + (15 : ZMod 17) • ce1Vec 2 +
        (14 : ZMod 17) • ce1Vec 3 := by ext j; fin_cases j <;> decide
    rw [hlin]; exact add_mem (add_mem
        (Submodule.smul_mem _ _ (vec_mem_span_rep_of_mk_mem hvB₀ (Set.mem_insert B₀ _)))
        (Submodule.smul_mem _ _ (vec_mem_span_rep_of_mk_mem (ce1Vec_ne_zero 2)
          (Set.mem_insert_of_mem B₀ (by simp [D₁, ce1Pt])))))
      (Submodule.smul_mem _ _ (vec_mem_span_rep_of_mk_mem (ce1Vec_ne_zero 3)
        (Set.mem_insert_of_mem B₀ (by simp [D₁, ce1Pt]))))
  have hP₀_not_V₁ : P₀ ∉ subspaceV D₁ := by
    refine mk_notMem_subspaceV_of_coordForm_zero (c := ![1, 0, 0, 0]) hvP₀
      (fun Q hQ ↦ ?_) (by decide)
    rcases Finset.mem_insert.mp hQ with rfl | hQ'
    · obtain ⟨a, ha⟩ := rep_mk_smul_eq (ce1Vec_ne_zero 2); rw [ce1Pt, ha, LinearMap.map_smul]
      suffices h0 : coordForm ![1, 0, 0, 0] (ce1Vec 2) = 0 by simp [h0]
      decide
    · rw [Finset.mem_singleton.mp hQ']
      obtain ⟨a, ha⟩ := rep_mk_smul_eq (ce1Vec_ne_zero 3); rw [ce1Pt, ha, LinearMap.map_smul]
      suffices h0 : coordForm ![1, 0, 0, 0] (ce1Vec 3) = 0 by simp [h0]
      decide
  have hP₀_wide : P₀ ∈ wideU B₀ :=
    Set.mem_iUnion₂.mpr ⟨D₁, hD₁_mem, mem_subspaceGamma_iff.mpr ⟨hP₀_Sig₁, hP₀_H⟩,
      fun hT₁ ↦ hP₀_not_V₁ (mem_subspaceT_iff.mp hT₁).1⟩
  have hlt_B₀ : (affU B₀).ncard < (wideU B₀).ncard :=
    Set.ncard_lt_ncard ⟨hsub_all B₀, fun hrev ↦ hP₀_not_aff (hrev hP₀_wide)⟩ (Set.toFinite _)
  exact Finset.sum_lt_sum hle_all ⟨B₀, hB₀U, hlt_B₀⟩

/-- Existential summary of the `PG (ZMod 17) 3` greedy trace counterexample at step `w = 2`. -/
theorem exists_constructionBTrace_sumDelta_lt_sum_wideGamma :
    ∃ T : ConstructionBTrace (ZMod 17) 3 2,
      2 * 3 < Fintype.card (ZMod 17) + 1 ∧
      bCount 3 2 1 ≤ Fintype.card (ZMod 17) + 1 ∧
      (bCount 3 2 3 : ℝ) + (Fintype.card (ZMod 17) : ℝ) <
        ((Fintype.card (ZMod 17) : ℝ) ^ 3 - 1) /
          ((Fintype.card (ZMod 17) : ℝ) ^ (3 - 2) - 1) ∧
      (∀ m : Fin 2,
        (sumDelta (T.hyp m) (T.K m.castSucc) : ℝ) /
            ((candidateSet (T.hyp m) (T.K m.castSucc) ∅).ncard : ℝ) ≤
          (deltaCount (T.hyp m) (T.K m.castSucc : Set (PG (ZMod 17) 3)) (T.stepPts m 0) : ℝ)) ∧
      sumDelta (T.hyp 1) (T.K 1) <
        ∑ B ∈ (Set.toFinite
            (uncoveredSet (T.K 1 : Set (PG (ZMod 17) 3)) \
              (T.hyp 1 : Set (PG (ZMod 17) 3)))).toFinset,
          (⋃ D ∈ (T.K 1).powersetCard (3 - 1),
            ((subspaceGamma (T.hyp 1) D B : Set (PG (ZMod 17) 3)) \
              (subspaceT (T.hyp 1) D : Set (PG (ZMod 17) 3)))).ncard := by
  obtain ⟨_, hskew, hb1, hsuff, havg, hlt⟩ := sumDelta_lt_sum_wideGamma_eq32CounterexampleTrace
  exact ⟨eq32CounterexampleTrace, hskew, hb1, hsuff, havg, hlt⟩

/-! ### 3. Counterexample 2: Twisted cubic MDS (`d = R + 2`) vs AMDS (`d = R + 1`) in `PG(3, 5)` -/

private def tcParamU : Fin 6 → ZMod 5 := ![0, 1, 2, 3, 4, 1]
private def tcParamW : Fin 6 → ZMod 5 := ![1, 1, 1, 1, 1, 0]

private def twistedCubicVec (i : Fin 6) : Fin 4 → ZMod 5 :=
  Matrix.rectVandermonde tcParamU tcParamW 4 i

private lemma twistedCubicVec_ne_zero (i : Fin 6) : twistedCubicVec i ≠ 0 := by
  fin_cases i <;> intro h <;>
    first
    | (have := congrFun h 0; revert this; decide)
    | (have := congrFun h 3; revert this; decide)

/-- The six rational points of the twisted cubic in `PG (ZMod 5) 3`:
`[1 : t : t^2 : t^3]` for `t ∈ {0, 1, 2, 3, 4}` together with `[0 : 0 : 0 : 1]`. -/
def twistedCubicPt (i : Fin 6) : PG (ZMod 5) 3 :=
  Projectivization.mk (ZMod 5) (twistedCubicVec i) (twistedCubicVec_ne_zero i)

private lemma tcPt_mem_coordHyperplane_iff (i : Fin 6) (c : Fin 4 → ZMod 5) :
    twistedCubicPt i ∈ coordHyperplane c ↔ ∑ m : Fin 4, c m * twistedCubicVec i m = 0 :=
  mem_coordHyperplane_mk_iff (twistedCubicVec_ne_zero i)

private lemma twistedCubicVec_of_zmod (t : ZMod 5) :
    twistedCubicVec ⟨t.val, by have := ZMod.val_lt t; omega⟩ = ![1, t, t ^ 2, t ^ 3] := by
  fin_cases t <;> decide

private lemma twistedCubicVec_of_fin5 (i : Fin 5) :
    twistedCubicVec ⟨i.1, by omega⟩ =
      ![1, (i.1 : ZMod 5), (i.1 : ZMod 5) ^ 2, (i.1 : ZMod 5) ^ 3] := by
  fin_cases i <;> decide

private lemma tcParam_cross_ne_zero {i j : Fin 6} (hij : i ≠ j) :
    tcParamU j * tcParamW i - tcParamU i * tcParamW j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Every four distinct points of `twistedCubicPt` in `PG (ZMod 5) 3` are projectively independent
(`Projectivization.InGeneralPosition 4`). -/
theorem inGeneralPosition_four_twistedCubicPt :
    Projectivization.InGeneralPosition 4 twistedCubicPt := by
  intro s hs; classical
  obtain ⟨t, hst, -, ht_card⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hs (by decide)
  let emb : Fin 4 ↪o Fin 6 := t.orderEmbOfFin ht_card
  have hdet_ne : (Matrix.projVandermonde (tcParamU ∘ emb) (tcParamW ∘ emb)).det ≠ 0 := by
    rw [Matrix.det_projVandermonde]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
      tcParam_cross_ne_zero (emb.injective.ne (Finset.mem_Ioi.mp hj).ne)
  have hli4 : LinearIndependent (ZMod 5) (fun r : Fin 4 ↦ twistedCubicVec (emb r)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hvec : (Matrix.projVandermonde (tcParamU ∘ emb) (tcParamW ∘ emb)).vecMul g = 0 := by
      ext c
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        twistedCubicVec, Matrix.projVandermonde, Matrix.rectVandermonde] using congrFun hg c
    exact fun r ↦ congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet_ne hvec) r
  have hind4 : Projectivization.Independent (fun r : Fin 4 ↦ twistedCubicPt (emb r)) :=
    Projectivization.Independent.mk (fun r : Fin 4 ↦ twistedCubicVec (emb r))
      (fun r ↦ twistedCubicVec_ne_zero (emb r)) hli4
  have hs_mem : ∀ x : s, ∃ r : Fin 4, emb r = x.1 := fun x ↦ by
    have hx_rng : x.1 ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin t ht_card]; exact hst x.2
    exact hx_rng
  choose idx hidx using hs_mem
  have hidx_inj : Function.Injective idx := fun x₁ x₂ h ↦
    Subtype.ext (by rw [← hidx x₁, ← hidx x₂, h])
  convert hind4.comp_injective hidx_inj using 1
  ext x; exact congrArg twistedCubicPt (hidx x).symm

private lemma tcPt_injective : Function.Injective twistedCubicPt :=
  Projectivization.inGeneralPosition_two_iff_injective.mp
    (inGeneralPosition_four_twistedCubicPt.mono (by decide))

private noncomputable def tcK0 : Finset (PG (ZMod 5) 3) := by
  classical exact ({0, 1, 2} : Finset (Fin 6)).image twistedCubicPt

private def tcHyp : PGSubspace (ZMod 5) 3 := coordHyperplane ![2, 3, 1, 0]

private def tcStepPts : Fin 3 → PG (ZMod 5) 3
  | 0 => twistedCubicPt 3
  | 1 => twistedCubicPt 4
  | 2 => twistedCubicPt 5

private lemma tcK0_eq_image [DecidableEq (PG (ZMod 5) 3)] :
    tcK0 = ({0, 1, 2} : Finset (Fin 6)).image twistedCubicPt := by unfold tcK0; ext x; simp

private lemma tcK0_card : tcK0.card = 3 := by
  classical rw [tcK0_eq_image, Finset.card_image_of_injective _ tcPt_injective]; decide

private lemma tc_inGeneralPosition_subset {S : Finset (PG (ZMod 5) 3)}
    (hS : ∀ x ∈ S, ∃ i : Fin 6, twistedCubicPt i = x) :
    Projectivization.InGeneralPosition 4 (fun x : S ↦ x.1) := by
  choose g hg using fun x : S ↦ hS x.1 x.2
  have hg_inj : Function.Injective g := fun x₁ x₂ h ↦ Subtype.ext (by rw [← hg x₁, ← hg x₂, h])
  convert inGeneralPosition_four_twistedCubicPt.comp_injective hg_inj using 1
  ext x; exact (hg x).symm

private lemma tcK0_gp : Projectivization.InGeneralPosition 3 (fun x : tcK0 ↦ x.1) := by
  refine (tc_inGeneralPosition_subset fun x hx ↦ ?_).mono (by decide)
  classical rw [tcK0_eq_image] at hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨i, rfl⟩

private lemma tcHyp_isHyperplane : IsProjectiveHyperplane tcHyp :=
  isProjectiveHyperplane_coordHyperplane (by intro h; have := congrFun h 0; revert this; decide)

private lemma tcHyp_disjoint_K0 :
    Disjoint (tcHyp : Set (PG (ZMod 5) 3)) (tcK0 : Set (PG (ZMod 5) 3)) := by
  classical
  rw [Set.disjoint_right]; intro P hP hPH
  have hP' : P ∈ ({0, 1, 2} : Finset (Fin 6)).image twistedCubicPt := by rwa [← tcK0_eq_image]
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hP'
  rw [SetLike.mem_coe, tcHyp, tcPt_mem_coordHyperplane_iff] at hPH
  have hcheck : ∀ i : Fin 6, i ∈ ({0, 1, 2} : Finset (Fin 6)) →
      ∑ m : Fin 4, ![2, 3, 1, 0] m * twistedCubicVec i m ≠ 0 := by decide
  exact hcheck i hi hPH

private lemma tcStepPts_mem (k : Fin 3) :
    tcStepPts k ∈ candidateSet tcHyp tcK0 (stepPrefix tcStepPts k.1) := by
  refine mem_candidateSet_stepPrefix_of_ambient
    (inGeneralPosition_four_twistedCubicPt.mono (by decide))
    (fun x hx ↦ ?_) (fun j ↦ ?_) tcHyp_disjoint_K0 (fun j ↦ ?_) (fun a b hab ↦ ?_) k
  · classical rw [tcK0_eq_image] at hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨i, rfl⟩
  · fin_cases j <;> [exact ⟨3, rfl⟩; exact ⟨4, rfl⟩; exact ⟨5, rfl⟩]
  · fin_cases j <;> (dsimp [tcStepPts, tcHyp]; rw [tcPt_mem_coordHyperplane_iff]; decide)
  · fin_cases a <;> fin_cases b <;>
      first | rfl | (exfalso; have := tcPt_injective hab; revert this; decide)

/-- Explicit 1-step greedy `ConstructionBTrace` in `PG (ZMod 5) 3` whose cumulative point set is
the six-point twisted cubic. -/
noncomputable def twistedCubicTrace : ConstructionBTrace (ZMod 5) 3 1 where
  K
    | 0 => tcK0
    | 1 => by classical exact Finset.univ.image twistedCubicPt
  hyp _ := tcHyp
  stepPts _ := tcStepPts
  card_zero := tcK0_card
  gp_zero := tcK0_gp
  hyp_isHyperplane _ := tcHyp_isHyperplane
  hyp_disjoint m := by fin_cases m; exact tcHyp_disjoint_K0
  stepPts_mem m k := by fin_cases m; exact tcStepPts_mem k
  K_succ m := by
    classical
    fin_cases m
    change ((Finset.univ.image twistedCubicPt : Finset _) : Set (PG (ZMod 5) 3)) =
      (tcK0 : Set (PG (ZMod 5) 3)) ∪ Set.range tcStepPts
    rw [tcK0_eq_image, Finset.coe_image, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    ext P
    simp only [Set.mem_range, Set.mem_union, Set.mem_image, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨i, hi⟩ ↦ by
        subst hi; fin_cases i
        · exact Or.inl ⟨0, Or.inl rfl, rfl⟩
        · exact Or.inl ⟨1, Or.inr (Or.inl rfl), rfl⟩
        · exact Or.inl ⟨2, Or.inr (Or.inr rfl), rfl⟩
        · exact Or.inr ⟨0, rfl⟩
        · exact Or.inr ⟨1, rfl⟩
        · exact Or.inr ⟨2, rfl⟩,
      fun h ↦ by
        rcases h with ⟨i, rfl | rfl | rfl, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · fin_cases k <;> [exact ⟨3, rfl⟩; exact ⟨4, rfl⟩; exact ⟨5, rfl⟩]⟩

private lemma tc_secant_one (y₁ y₂ : ZMod 5) :
    ∃ i j : Fin 5, ∃ a : ZMod 5,
      a * (i.1 : ZMod 5) + (1 - a) * (j.1 : ZMod 5) = y₁ ∧
        a * (i.1 : ZMod 5) ^ 2 + (1 - a) * (j.1 : ZMod 5) ^ 2 = y₂ := by
  have h : ∀ u₁ u₂ : ZMod 5, ∃ i j : Fin 5, ∃ a : ZMod 5,
      a * (i.1 : ZMod 5) + (1 - a) * (j.1 : ZMod 5) = u₁ ∧
        a * (i.1 : ZMod 5) ^ 2 + (1 - a) * (j.1 : ZMod 5) ^ 2 = u₂ := by
    have hfin : ∀ u₁ u₂ : Fin 5, ∃ i j a : Fin 5,
        (a.1 : ZMod 5) * (i.1 : ZMod 5) + (1 - (a.1 : ZMod 5)) * (j.1 : ZMod 5) = (u₁.1 : ZMod 5) ∧
          (a.1 : ZMod 5) * (i.1 : ZMod 5) ^ 2 + (1 - (a.1 : ZMod 5)) * (j.1 : ZMod 5) ^ 2 =
            (u₂.1 : ZMod 5) := by decide
    intro u₁ u₂
    obtain ⟨i, j, a, h1, h2⟩ := hfin ⟨u₁.val, ZMod.val_lt u₁⟩ ⟨u₂.val, ZMod.val_lt u₂⟩
    exact ⟨i, j, a.1, by simpa [ZMod.natCast_zmod_val] using h1,
      by simpa [ZMod.natCast_zmod_val] using h2⟩
  exact h y₁ y₂

private lemma tc_triple_zero_zero_one (y₃ : ZMod 5) :
    ∃ i j k : Fin 5, i < j ∧ j < k ∧
      ∃ a b c : ZMod 5,
        a • twistedCubicVec ⟨i.1, by omega⟩ + b • twistedCubicVec ⟨j.1, by omega⟩ +
          c • twistedCubicVec ⟨k.1, by omega⟩ = ![0, 0, 1, y₃] := by
  fin_cases y₃ <;> decide

private lemma forall_isRhoCovered_two_twistedCubic :
    ∀ P : PG (ZMod 5) 3, IsRhoCovered (Set.range twistedCubicPt) 2 P := by
  classical
  rw [forall_isRhoCovered_iff_forall_mem_span_card_le (by rw [Module.finrank_fin_fun]; decide)]
  intro P
  have hv_5 : twistedCubicVec 5 = ![0, 0, 0, 1] := by ext m; fin_cases m <;> decide
  have hvec_span : ∀ y : Fin 4 → ZMod 5, ∃ i j k : Fin 6, ∃ a b c : ZMod 5,
      y = a • twistedCubicVec i + b • twistedCubicVec j + c • twistedCubicVec k := by
    intro y
    by_cases hy0 : y 0 ≠ 0
    · obtain ⟨i, j, u, hay1, hay2⟩ := tc_secant_one (y 1 * (y 0)⁻¹) (y 2 * (y 0)⁻¹)
      let t₁ : ZMod 5 := i.1; let t₂ : ZMod 5 := j.1
      let a : ZMod 5 := y 0 * u; let b : ZMod 5 := y 0 * (1 - u)
      let c : ZMod 5 := y 3 - (a * t₁ ^ 3 + b * t₂ ^ 3)
      refine ⟨⟨i.1, by omega⟩, ⟨j.1, by omega⟩, 5, a, b, c, ?_⟩
      rw [twistedCubicVec_of_fin5 i, twistedCubicVec_of_fin5 j, hv_5]
      ext m; fin_cases m
      · change y 0 = a * 1 + b * 1 + c * 0; dsimp only [a, b]; ring
      · change y 1 = a * t₁ + b * t₂ + c * 0
        have h1 : a * t₁ + b * t₂ = y 0 * (y 1 * (y 0)⁻¹) := by
          calc a * t₁ + b * t₂ = y 0 * (u * t₁ + (1 - u) * t₂) := by dsimp only [a, b]; ring
            _ = y 0 * (y 1 * (y 0)⁻¹) := by rw [hay1]
        rw [mul_zero, add_zero, h1, mul_comm, inv_mul_cancel_right₀ hy0]
      · change y 2 = a * t₁ ^ 2 + b * t₂ ^ 2 + c * 0
        have h2 : a * t₁ ^ 2 + b * t₂ ^ 2 = y 0 * (y 2 * (y 0)⁻¹) := by
          calc a * t₁ ^ 2 + b * t₂ ^ 2 = y 0 * (u * t₁ ^ 2 + (1 - u) * t₂ ^ 2) := by
                dsimp only [a, b]; ring
            _ = y 0 * (y 2 * (y 0)⁻¹) := by rw [hay2]
        rw [mul_zero, add_zero, h2, mul_comm, inv_mul_cancel_right₀ hy0]
      · change y 3 = a * t₁ ^ 3 + b * t₂ ^ 3 + c * 1; dsimp only [c]; ring
    · push Not at hy0
      by_cases hy1 : y 1 ≠ 0
      · let r : ZMod 5 := y 2 * (y 1)⁻¹
        let t₁ : ZMod 5 := 3 * r + 3; let t₂ : ZMod 5 := 3 * r + 2
        let a : ZMod 5 := y 1; let b : ZMod 5 := -y 1
        let c : ZMod 5 := y 3 - (a * t₁ ^ 3 + b * t₂ ^ 3)
        refine ⟨⟨t₁.val, by have := ZMod.val_lt t₁; omega⟩,
          ⟨t₂.val, by have := ZMod.val_lt t₂; omega⟩, 5, a, b, c, ?_⟩
        rw [twistedCubicVec_of_zmod t₁, twistedCubicVec_of_zmod t₂, hv_5]
        ext m; fin_cases m
        · change y 0 = a * 1 + b * 1 + c * 0; rw [hy0]; dsimp only [a, b]; ring
        · change y 1 = a * t₁ + b * t₂ + c * 0; dsimp only [a, b, t₁, t₂]; ring
        · change y 2 = a * t₁ ^ 2 + b * t₂ ^ 2 + c * 0
          have hy2 : y 2 = y 1 * r := by dsimp only [r]; rw [mul_comm, inv_mul_cancel_right₀ hy1]
          have hpoly : a * t₁ ^ 2 + b * t₂ ^ 2 + c * 0 =
              y 1 * ((6 : ZMod 5) * r + (5 : ZMod 5)) := by dsimp only [a, b, t₁, t₂]; ring
          rw [hpoly, show (6 : ZMod 5) = 1 by decide, show (5 : ZMod 5) = 0 by decide,
            one_mul, add_zero, hy2]
        · change y 3 = a * t₁ ^ 3 + b * t₂ ^ 3 + c * 1; dsimp only [c]; ring
      · push Not at hy1
        by_cases hy2 : y 2 ≠ 0
        · obtain ⟨i, j, k, _, _, a, b, c, hcomb⟩ := tc_triple_zero_zero_one (y 3 * (y 2)⁻¹)
          refine ⟨⟨i.1, by omega⟩, ⟨j.1, by omega⟩, ⟨k.1, by omega⟩,
            y 2 * a, y 2 * b, y 2 * c, ?_⟩
          ext m
          have hm := congrFun (congrArg ((y 2) • ·) hcomb) m
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hm ⊢
          have hm' : y 2 * a * twistedCubicVec ⟨i.1, by omega⟩ m +
              y 2 * b * twistedCubicVec ⟨j.1, by omega⟩ m +
              y 2 * c * twistedCubicVec ⟨k.1, by omega⟩ m =
              y 2 * (![0, 0, 1, y 3 * (y 2)⁻¹] m) := by linear_combination hm
          rw [hm']
          fin_cases m
          · simp [hy0]
          · simp [hy1]
          · simp
          · change y 3 = y 2 * (y 3 * (y 2)⁻¹); rw [mul_comm, inv_mul_cancel_right₀ hy2]
        · push Not at hy2
          refine ⟨5, 5, 5, y 3, 0, 0, ?_⟩
          rw [hv_5]; ext m; fin_cases m <;> simp [hy0, hy1, hy2]
  obtain ⟨i, j, k, a, b, c, hP_eq⟩ := hvec_span P.rep
  let s : Finset (Fin 6) := {i, j, k}
  let T : Finset (PG (ZMod 5) 3) := s.image twistedCubicPt
  refine ⟨T, fun _ hx ↦ by obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨m, rfl⟩,
    Finset.card_image_le.trans
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)), ?_⟩
  rw [← P.mk_rep, ← Projectivization.Subspace.mem_submodule_iff _ P.rep_ne_zero,
    Projectivization.Subspace.submodule_span_eq_span_rep, hP_eq]
  exact add_mem
    (add_mem
      (Submodule.smul_mem _ _ (vec_mem_span_rep_of_mk_mem (twistedCubicVec_ne_zero i)
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp [s])))))
      (Submodule.smul_mem _ _ (vec_mem_span_rep_of_mk_mem (twistedCubicVec_ne_zero j)
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp [s]))))))
    (Submodule.smul_mem _ _ (vec_mem_span_rep_of_mk_mem (twistedCubicVec_ne_zero k)
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp [s])))))

private lemma not_isRhoCovered_one_twistedCubic :
    ¬ ∀ P : PG (ZMod 5) 3, IsRhoCovered (Set.range twistedCubicPt) 1 P := by
  classical
  intro hcov
  let vQ : Fin 4 → ZMod 5 := ![0, 0, 1, 0]
  have hvQ : vQ ≠ 0 := by intro h; have := congrFun h 2; revert this; decide
  rcases isRhoCovered_iff.mp (hcov (Projectivization.mk (ZMod 5) vQ hvQ)) with
    ⟨T, hTS, hT_card, _, hQT⟩
  obtain ⟨Q₁, Q₂, hne, hTeq⟩ := Finset.card_eq_two.mp hT_card
  rw [hTeq] at hTS hQT
  obtain ⟨i, rfl⟩ := hTS (Finset.mem_insert_self Q₁ {Q₂})
  obtain ⟨j, rfl⟩ := hTS (Finset.mem_insert_of_mem (Finset.mem_singleton_self Q₂))
  have hij : i ≠ j := fun h ↦ hne (congrArg twistedCubicPt h)
  have hvQ_span : vQ ∈ Submodule.span (ZMod 5) {twistedCubicVec i, twistedCubicVec j} := by
    have h1 : vQ ∈ Submodule.span (ZMod 5)
        (Projectivization.rep '' ({twistedCubicPt i, twistedCubicPt j} : Set (PG (ZMod 5) 3))) := by
      rw [← Projectivization.Subspace.submodule_span_eq_span_rep,
        Projectivization.Subspace.mem_submodule_iff _ hvQ]
      simpa using hQT
    refine Submodule.span_le.mpr ?_ h1
    rintro _ ⟨P, hP, rfl⟩
    rcases Set.mem_insert_iff.mp hP with rfl | hP'
    · obtain ⟨a, ha⟩ := rep_mk_smul_eq (twistedCubicVec_ne_zero i)
      rw [twistedCubicPt, ha]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · rw [Set.mem_singleton_iff.mp hP']
      obtain ⟨a, ha⟩ := rep_mk_smul_eq (twistedCubicVec_ne_zero j)
      rw [twistedCubicPt, ha]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  rw [Submodule.mem_span_pair] at hvQ_span
  obtain ⟨a, b, hab⟩ := hvQ_span
  have hno : ∀ i j : Fin 6, i ≠ j → ∀ a b : ZMod 5,
      a • twistedCubicVec i + b • twistedCubicVec j ≠ ![0, 0, 1, 0] := by decide
  exact hno i j hij a b hab

/-- **Greedy, saturation, and `4`-general-position properties of `twistedCubicTrace` in
`PG (ZMod 5) 3`**: `T := twistedCubicTrace` satisfies all standing and step-`1` hypotheses
(`1 * 3 < 5 + 1`, `bCount 3 1 1 ≤ 5 + 1`, `(bCount 3 1 3 : ℝ) + 5 < (5^3 - 1) / (5 - 1)`),
chooses a greedy leading point exceeding the average gain, leaves zero uncovered points
(`(uncoveredSet (T.K 1)).ncard = 0 ≤ 3`), and its completion `S := completionSet (T.K (Fin.last 1))`
is a `6`-point `(3 - 1)`-saturating set in `4`-general position. -/
theorem twistedCubicTrace_properties :
    let T := twistedCubicTrace
    let S := completionSet (T.K (Fin.last 1))
    1 * 3 < Fintype.card (ZMod 5) + 1 ∧
      bCount 3 1 1 ≤ Fintype.card (ZMod 5) + 1 ∧
      (bCount 3 1 3 : ℝ) + (Fintype.card (ZMod 5) : ℝ) <
        ((Fintype.card (ZMod 5) : ℝ) ^ 3 - 1) /
          ((Fintype.card (ZMod 5) : ℝ) ^ (3 - 2) - 1) ∧
      (∀ m : Fin 1,
        (sumDelta (T.hyp m) (T.K m.castSucc) : ℝ) /
            ((candidateSet (T.hyp m) (T.K m.castSucc) ∅).ncard : ℝ) ≤
          (deltaCount (T.hyp m) (T.K m.castSucc : Set (PG (ZMod 5) 3)) (T.stepPts m 0) : ℝ)) ∧
      (uncoveredSet (T.K (Fin.last 1) : Set (PG (ZMod 5) 3))).ncard = 0 ∧
      S = T.K (Fin.last 1) ∧
      S.card = 6 ∧
      IsSaturatingSet (S : Set (PG (ZMod 5) 3)) (3 - 1) ∧
      Projectivization.InGeneralPosition (3 + 1) (fun x : S ↦ x.1) := by
  classical
  dsimp only
  have hskew : 1 * 3 < Fintype.card (ZMod 5) + 1 := by rw [ZMod.card]; decide
  have hb1 : bCount 3 1 1 ≤ Fintype.card (ZMod 5) + 1 := by rw [bCount_def, ZMod.card]; decide
  have hsuff : (bCount 3 1 3 : ℝ) + (Fintype.card (ZMod 5) : ℝ) <
      ((Fintype.card (ZMod 5) : ℝ) ^ 3 - 1) /
        ((Fintype.card (ZMod 5) : ℝ) ^ (3 - 2) - 1) := by
    have hb3 : bCount 3 1 3 = 10 := by rw [bCount_def]; decide
    rw [hb3, ZMod.card]; norm_num
  have havg : ∀ m : Fin 1,
      (sumDelta (twistedCubicTrace.hyp m) (twistedCubicTrace.K m.castSucc) : ℝ) /
          ((candidateSet (twistedCubicTrace.hyp m) (twistedCubicTrace.K m.castSucc) ∅).ncard : ℝ) ≤
        (deltaCount (twistedCubicTrace.hyp m)
          (twistedCubicTrace.K m.castSucc : Set (PG (ZMod 5) 3))
          (twistedCubicTrace.stepPts m 0) : ℝ) := fun m ↦ by
    fin_cases m
    dsimp [twistedCubicTrace]
    have hcand : tcStepPts 0 ∈ candidateSet tcHyp tcK0 ∅ := by simpa using tcStepPts_mem 0
    have hnotV : tcStepPts 0 ∉ subspaceV tcK0 := by
      refine mk_notMem_subspaceV_of_coordForm_zero (c := ![0, 2, 2, 1])
        (twistedCubicVec_ne_zero 3) (fun Q hQ ↦ ?_) (by decide)
      rw [tcK0_eq_image] at hQ
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hQ
      obtain ⟨a, ha⟩ := rep_mk_smul_eq (twistedCubicVec_ne_zero i)
      rw [twistedCubicPt, ha, LinearMap.map_smul]
      have h0 : ∀ j ∈ ({0, 1, 2} : Finset (Fin 6)),
          coordForm ![0, 2, 2, 1] (twistedCubicVec j) = 0 := by decide
      simp [h0 i hi]
    exact avg_le_deltaCount_step_one_of_notMem_subspaceV (by decide) tcK0_card tcK0_gp hcand hnotV
  have hK1_coe : (twistedCubicTrace.K (Fin.last 1) : Set (PG (ZMod 5) 3)) =
      Set.range twistedCubicPt := by dsimp [twistedCubicTrace]; ext x; simp
  have hunc_empty : uncoveredSet (twistedCubicTrace.K (Fin.last 1) : Set (PG (ZMod 5) 3)) = ∅ := by
    ext P; simp only [mem_uncoveredSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _; rw [hK1_coe]; exact not_not.mpr (forall_isRhoCovered_two_twistedCubic P)
  have hunc0 :
      (uncoveredSet (twistedCubicTrace.K (Fin.last 1) : Set (PG (ZMod 5) 3))).ncard = 0 := by
    rw [hunc_empty, Set.ncard_empty]
  have hS_eq : completionSet (twistedCubicTrace.K (Fin.last 1)) =
      twistedCubicTrace.K (Fin.last 1) := by rw [completionSet_def, hunc_empty]; simp
  have hS_card : (completionSet (twistedCubicTrace.K (Fin.last 1))).card = 6 := by
    rw [hS_eq]; exact twistedCubicTrace.card_K (by decide) (Fin.last 1)
  have hsat : IsSaturatingSet
      (completionSet (twistedCubicTrace.K (Fin.last 1)) : Set (PG (ZMod 5) 3)) (3 - 1) := by
    rw [hS_eq, hK1_coe,
      isSaturatingSet_iff_of_one_le (by decide) (by rw [Module.finrank_fin_fun]; decide)]
    exact ⟨forall_isRhoCovered_two_twistedCubic, not_isRhoCovered_one_twistedCubic⟩
  have hgp4 : Projectivization.InGeneralPosition (3 + 1)
      (fun x : completionSet (twistedCubicTrace.K (Fin.last 1)) ↦ x.1) := by
    refine tc_inGeneralPosition_subset fun x hx ↦ ?_
    rw [hS_eq] at hx
    have hx' : x ∈ (twistedCubicTrace.K (Fin.last 1) : Set (PG (ZMod 5) 3)) := hx
    rwa [hK1_coe] at hx'
  exact ⟨hskew, hb1, hsuff, havg, hunc0, hS_eq, hS_card, hsat, hgp4⟩

/-- **Counterexample to AMDS minimum distance `d = R + 1` in Construction B**: for every indexing
`e : Fin 6 ≃ completionSet (twistedCubicTrace.K (Fin.last 1))` of the 1-step twisted-cubic greedy
Construction B completion in `PG (ZMod 5) 3` (`R = 3`), `codeOfPointSet e` is an MDS
`[6, 2, 5]_5 3` covering code (`d = R + 2 = 5`), so its minimum distance is not `R + 1 = 4` and it
is not almost MDS (`¬ TauCeti.IsAMDS (codeOfPointSet e)`). Moreover, such an indexing `e` exists. -/
theorem twistedCubic_codeOfPointSet_mds_not_amds :
    let S := completionSet (twistedCubicTrace.K (Fin.last 1))
    Nonempty (Fin 6 ≃ S) ∧
      ∀ e : Fin 6 ≃ S,
        IsCoveringCodeWithDist (codeOfPointSet e) (3 + 1) (3 + 2) 3 ∧
          (codeOfPointSet e : Set (Fin 6 → ZMod 5)).hammingMinDist ≠ 3 + 1 ∧
          ¬ IsCoveringCodeWithDist (codeOfPointSet e) (3 + 1) (3 + 1) 3 ∧
          TauCeti.IsMDS (codeOfPointSet e) ∧
          ¬ TauCeti.IsAMDS (codeOfPointSet e) := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, hS_card, hsat, hgp4⟩ := twistedCubicTrace_properties
  let S := completionSet (twistedCubicTrace.K (Fin.last 1))
  have hcard_coe : Fintype.card S = 6 := (Fintype.card_coe S).trans hS_card
  refine ⟨⟨(Fintype.equivFinOfCardEq hcard_coe).symm⟩, fun e ↦ ?_⟩
  have hcov : IsCoveringCode (codeOfPointSet e) (3 + 1) 3 :=
    (isSaturatingSet_iff_isCoveringCode_codeOfPointSet e (by decide) (by decide)).mp hsat
  have hmds : TauCeti.IsMDS (codeOfPointSet e) :=
    (isMDS_codeOfPointSet_iff e (by decide) hsat).mpr hgp4
  have hgp3 : Projectivization.InGeneralPosition 3 (fun x : S ↦ x.1) := hgp4.mono (by decide)
  have hnot_amds : ¬ TauCeti.IsAMDS (codeOfPointSet e) :=
    fun hamds ↦ ((isAMDS_codeOfPointSet_iff e (by decide) hsat hgp3).mp hamds) hgp4
  have hbounds := hammingMinDist_codeOfPointSet_bounds e (by decide) hsat hgp3
  have hd_ne_4 : (codeOfPointSet e : Set (Fin 6 → ZMod 5)).hammingMinDist ≠ 3 + 1 :=
    fun hd4 ↦ ((hammingMinDist_codeOfPointSet_eq_add_one_iff e (by decide) hsat hgp3).mp hd4) hgp4
  have hd_eq_5 : (codeOfPointSet e : Set (Fin 6 → ZMod 5)).hammingMinDist = 3 + 2 := by omega
  exact ⟨isCoveringCodeWithDist_iff.mpr ⟨hcov, hd_eq_5⟩, hd_ne_4,
    fun h4 ↦ hd_ne_4 (isCoveringCodeWithDist_iff.mp h4).2, hmds, hnot_amds⟩

/-! ### 4. Counterexample 3: Step count `w` vs point-set size `#\mathcal{K}_w = (w + 1) * R` -/

/-- **Universal refutation of substituting step count `w` for `#\mathcal{K}_w`**: for every finite
field `F`, every covering radius `R ≥ 3`, every step count `w : ℕ` satisfying
`cNew R * (q * log q)^(1 / R) + 1 ≤ w` (`q = Fintype.card F`), and every `w`-step trace
`T : ConstructionBTrace F R w`, the unscaled expression
`cNew R * q^(1 / R) * (log q)^(1 / R) + 1 + R` is strictly smaller than both
`((T.K (Fin.last w)).card : ℝ)` and `((completionSet (T.K (Fin.last w))).card : ℝ)`. -/
theorem lt_card_completionSet_of_step_ge {F : Type*} [Field F] [Fintype F] {R w : ℕ}
    (hR : 3 ≤ R)
    (hw : cNew R * ((Fintype.card F : ℝ) * Real.log (Fintype.card F)) ^ (1 / (R : ℝ)) + 1 ≤
      (w : ℝ))
    (T : ConstructionBTrace F R w) :
    cNew R * (Fintype.card F : ℝ) ^ (1 / (R : ℝ)) *
        (Real.log (Fintype.card F)) ^ (1 / (R : ℝ)) + 1 + (R : ℝ) <
      ((T.K (Fin.last w)).card : ℝ) ∧
    cNew R * (Fintype.card F : ℝ) ^ (1 / (R : ℝ)) *
        (Real.log (Fintype.card F)) ^ (1 / (R : ℝ)) + 1 + (R : ℝ) <
      ((completionSet (T.K (Fin.last w))).card : ℝ) := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_gt_one : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hq2
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (Fintype.card F) := Real.log_pos hq_gt_one
  have hc_pos : 0 < cNew R := cNew_pos (by omega)
  have hrpow_pos :
      0 < ((Fintype.card F : ℝ) * Real.log (Fintype.card F)) ^ (1 / (R : ℝ)) := by positivity
  have hw_gt_one : (1 : ℝ) < (w : ℝ) := by nlinarith
  have hw2 : 2 ≤ w := Nat.succ_le_of_lt (by exact_mod_cast hw_gt_one)
  have hrpow_split :
      ((Fintype.card F : ℝ) * Real.log (Fintype.card F)) ^ (1 / (R : ℝ)) =
        (Fintype.card F : ℝ) ^ (1 / (R : ℝ)) * (Real.log (Fintype.card F)) ^ (1 / (R : ℝ)) :=
    Real.mul_rpow hq_pos.le hlog_pos.le
  have hlhs_le :
      cNew R * (Fintype.card F : ℝ) ^ (1 / (R : ℝ)) *
          (Real.log (Fintype.card F)) ^ (1 / (R : ℝ)) + 1 + (R : ℝ) ≤
        (w : ℝ) + (R : ℝ) := by rw [mul_assoc, ← hrpow_split]; linarith
  have hK_card : (T.K (Fin.last w)).card = (w + 1) * R := by
    simpa using T.card_K (by omega) (Fin.last w)
  obtain ⟨hcomp_card, _⟩ := T.completionSet_last_card_and_covered (by omega)
  have hlt_nat : w + R < (w + 1) * R := by
    have hmul : 2 * 2 ≤ w * (R - 1) := Nat.mul_le_mul hw2 (by omega)
    have hR1 : R = (R - 1) + 1 := by omega
    have hexp : (w + 1) * R = w + R + w * (R - 1) := by
      calc (w + 1) * R = (w + 1) * ((R - 1) + 1) := by congr 1
        _ = w + ((R - 1) + 1) + w * (R - 1) := by ring
        _ = w + R + w * (R - 1) := by rw [← hR1]
    omega
  have hlt_K : (w : ℝ) + (R : ℝ) < ((T.K (Fin.last w)).card : ℝ) := by
    rw [hK_card]; exact_mod_cast hlt_nat
  have hle_comp : ((T.K (Fin.last w)).card : ℝ) ≤
      ((completionSet (T.K (Fin.last w))).card : ℝ) := by
    rw [hK_card, hcomp_card]; exact_mod_cast Nat.le_add_right ((w + 1) * R) _
  exact ⟨lt_of_le_of_lt hlhs_le hlt_K, lt_of_le_of_lt hlhs_le (lt_of_lt_of_le hlt_K hle_comp)⟩

/-- **Concrete joint-satisfiability witness over `ZMod 54773` (`R = 3`, `w = 108`)**: there exists
a 108-step greedy `T : ConstructionBTrace (ZMod 54773) 3 108` simultaneously satisfying all
standing and step-level assumptions (`108 * 3 < 54773 + 1`, `bCount 3 108 1 ≤ 54773 + 1`,
`(bCount 3 108 3 : ℝ) + 54773 < (54773^3 - 1) / (54773 - 1)`), the greedy average gain inequality
at every step, and the step-count lower bound
`cNew 3 * (54773 * log 54773)^(1 / 3) + 1 ≤ 108`, while strictly violating the unscaled bound on
`#(\mathcal{K}_w \cup \mathscr{U}_w)`. -/
theorem exists_constructionBTrace_step_ge_zmod54773 :
    ∃ T : ConstructionBTrace (ZMod 54773) 3 108,
      108 * 3 < Fintype.card (ZMod 54773) + 1 ∧
      bCount 3 108 1 ≤ Fintype.card (ZMod 54773) + 1 ∧
      (bCount 3 108 3 : ℝ) + (Fintype.card (ZMod 54773) : ℝ) <
        ((Fintype.card (ZMod 54773) : ℝ) ^ 3 - 1) /
          ((Fintype.card (ZMod 54773) : ℝ) ^ (3 - 2) - 1) ∧
      (∀ m : Fin 108,
        (sumDelta (T.hyp m) (T.K m.castSucc) : ℝ) /
            ((candidateSet (T.hyp m) (T.K m.castSucc) ∅).ncard : ℝ) ≤
          (deltaCount (T.hyp m) (T.K m.castSucc : Set (PG (ZMod 54773) 3))
            (T.stepPts m 0) : ℝ)) ∧
      cNew 3 *
          ((Fintype.card (ZMod 54773) : ℝ) * Real.log (Fintype.card (ZMod 54773))) ^
            (1 / (3 : ℝ)) + 1 ≤ (108 : ℝ) ∧
      cNew 3 * (Fintype.card (ZMod 54773) : ℝ) ^ (1 / (3 : ℝ)) *
          (Real.log (Fintype.card (ZMod 54773))) ^ (1 / (3 : ℝ)) + 1 + (3 : ℝ) <
        ((completionSet (T.K (Fin.last 108))).card : ℝ) := by
  have hcard : Fintype.card (ZMod 54773) = 54773 := ZMod.card 54773
  have hskew : 108 * 3 < Fintype.card (ZMod 54773) + 1 := by rw [hcard]; norm_num
  have hb1 : bCount 3 108 1 ≤ Fintype.card (ZMod 54773) + 1 := by
    rw [bCount_def, hcard, show 108 * 3 + 1 - 1 = 324 by norm_num,
      show 3 - 1 = 2 by norm_num, Nat.choose_two_right]; norm_num
  have hsuff : (bCount 3 108 3 : ℝ) + (Fintype.card (ZMod 54773) : ℝ) <
      ((Fintype.card (ZMod 54773) : ℝ) ^ 3 - 1) /
        ((Fintype.card (ZMod 54773) : ℝ) ^ (3 - 2) - 1) := by
    have hb3 : bCount 3 108 3 = 52975 := by
      rw [bCount_def, show 108 * 3 + 3 - 1 = 326 by norm_num,
        show 3 - 1 = 2 by norm_num, Nat.choose_two_right]
    rw [hb3, hcard]; norm_num
  obtain ⟨T, _, havg⟩ := exists_constructionBTrace (F := ZMod 54773) (R := 3) (w := 108) le_rfl
    (card_stdStartingSet (ZMod 54773) 3) (inGeneralPosition_stdStartingSet (ZMod 54773) 3)
    hskew hsuff
  have hlog_lt : Real.log 54773 < 11 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp_gt : (27 / 10 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have hpow : (27 / 10 : ℝ) ^ 11 < (Real.exp 1) ^ 11 :=
      pow_lt_pow_left₀ hexp_gt (by norm_num) (by norm_num)
    have hexp11 : (Real.exp 1) ^ 11 = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
    have hnum : (54773 : ℝ) < (27 / 10 : ℝ) ^ 11 := by norm_num
    linarith
  have hlog_pos : 0 < Real.log 54773 := Real.log_pos (by norm_num)
  have hw_bound :
      cNew 3 * ((Fintype.card (ZMod 54773) : ℝ) * Real.log (Fintype.card (ZMod 54773))) ^
        (1 / (3 : ℝ)) + 1 ≤ (108 : ℝ) := by
    rw [hcard, Nat.cast_ofNat, cNew_three, ← Real.mul_rpow (by norm_num) (by positivity)]
    have hprod : (2 : ℝ) * (54773 * Real.log 54773) < (107 : ℝ) ^ (3 : ℝ) := by
      have h107 : (107 : ℝ) ^ (3 : ℝ) = 1225043 := by norm_num
      rw [h107]; linarith
    have hrpow : ((2 : ℝ) * (54773 * Real.log 54773)) ^ (1 / (3 : ℝ)) <
        ((107 : ℝ) ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) :=
      Real.rpow_lt_rpow (by positivity) hprod (by norm_num)
    rw [← Real.rpow_mul (by norm_num)] at hrpow; norm_num at hrpow; linarith
  have hlt := (lt_card_completionSet_of_step_ge (R := 3) (w := 108) le_rfl hw_bound T).2
  exact ⟨T, hskew, hb1, hsuff, havg, hw_bound, hlt⟩

end Papers.arxiv_2310_02715

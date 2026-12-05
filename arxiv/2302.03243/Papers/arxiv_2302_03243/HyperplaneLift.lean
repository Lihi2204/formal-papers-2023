module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aiden A Bruen, "The Extension of the
   Desargues Theorem, the Converse, Symmetry and Enumeration", arXiv:2302.03243v1,
   https://arxiv.org/abs/2302.03243v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03243.SimplexBasics

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases

/-!
# Conway–Ryba Lift and Projection Proof of the Edge-Meet Hyperplane Theorem

Coordinate-free formalization of Section 12 of Aiden A. Bruen,
*"The Extension of the Desargues Theorem, the Converse, Symmetry and Enumeration"*
(`arXiv:2302.03243v1`), proving that the intersections of corresponding edges of two disjoint
`n`-simplexes (`2 ≤ n`) in perspective from a point `V₀` lie in a hyperplane over an arbitrary
division ring `K`, via the Conway–Ryba single-vertex `(n + 1)`-dimensional lift and projection
in `ℙ K (V × K)`.

## Main declarations

* `conway_ryba_planar_edge_meets_collinear`: planar (`n = 2`) theorem producing the projective
  line `L` obtained by projecting the intersection line `L^* = H₁ ⊓ H₂` of the lifted planes in
  `ℙ K (V × K)` from `W = [(0, 1)]` onto `π = ℙ K (V × {0})`.
* `exists_hyperplane_edge_meets_of_inPerspectiveFromPoint`: general `2 ≤ n` theorem producing the
  codimension-`1` hyperplane `H` containing `joinLine (A i) (A j) ⊓ joinLine (B i) (B j)` for all
  `i ≠ j` via the single-vertex `(n + 1)`-dimensional lift `(A^*, B^*)` and projection from `W`.

## Source correspondence

Citing `BruenDesarguesExtension.tex` (`arXiv:2302.03243v1`):

* Section 12 (, Theorem 12.1 / Theorem 10.1):
  `conway_ryba_planar_edge_meets_collinear` (planar `n = 2` Conway–Ryba argument) and
  `exists_hyperplane_edge_meets_of_inPerspectiveFromPoint` (general `n`-dimensional lift and
  projection proof).

## Formalization Notes

None for Section 12 (`exists_hyperplane_edge_meets_of_inPerspectiveFromPoint` holds for all
`2 ≤ n` and all centers `V₀`, including `V₀ ∈ Set.range A ∪ Set.range B`, over every division
ring `K`).
-/

public section

namespace Papers.arxiv_2302_03243

open Projectivization
open scoped LinearAlgebra.Projectivization

section FourthProof

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

private lemma subspace_inf_le_left {L E : Type*} [DivisionRing L] [AddCommGroup E] [Module L E]
    (M₁ M₂ : Projectivization.Subspace L E) : M₁ ⊓ M₂ ≤ M₁ := by
  rw [← Projectivization.Subspace.submodule.le_iff_le, Projectivization.Subspace.submodule_inf]
  exact inf_le_left

private lemma subspace_inf_le_right {L E : Type*} [DivisionRing L] [AddCommGroup E] [Module L E]
    (M₁ M₂ : Projectivization.Subspace L E) : M₁ ⊓ M₂ ≤ M₂ := by
  rw [← Projectivization.Subspace.submodule.le_iff_le, Projectivization.Subspace.submodule_inf]
  exact inf_le_right

private lemma subspace_le_inf {L E : Type*} [DivisionRing L] [AddCommGroup E] [Module L E]
    {N M₁ M₂ : Projectivization.Subspace L E} (h₁ : N ≤ M₁) (h₂ : N ≤ M₂) : N ≤ M₁ ⊓ M₂ := by
  rw [← Projectivization.Subspace.submodule.le_iff_le, Projectivization.Subspace.submodule_inf]
  exact le_inf (Projectivization.Subspace.submodule.monotone h₁)
    (Projectivization.Subspace.submodule.monotone h₂)

private lemma subspace_inf_of_le_right {L E : Type*} [DivisionRing L] [AddCommGroup E]
    [Module L E] {M₁ M₂ : Projectivization.Subspace L E} (h : M₂ ≤ M₁) : M₁ ⊓ M₂ = M₂ :=
  le_antisymm (subspace_inf_le_right M₁ M₂) (subspace_le_inf h le_rfl)

private lemma subspace_submodule_sup {L E : Type*} [DivisionRing L] [AddCommGroup E] [Module L E]
    (M₁ M₂ : Projectivization.Subspace L E) :
    (M₁ ⊔ M₂).submodule = M₁.submodule ⊔ M₂.submodule :=
  OrderIso.map_sup Projectivization.Subspace.submodule M₁ M₂

private lemma mem_joinLine_decomp_hl {L E : Type*} [DivisionRing L] [AddCommGroup E] [Module L E]
    {a b p : ℙ L E} (hp : p ∈ joinLine a b) :
    ∃ α β : L, p.rep = α • a.rep + β • b.rep := by
  have hp' : p.rep ∈ (joinLine a b).submodule :=
    (Projectivization.Subspace.mem_submodule_iff _ (rep_ne_zero p)).mpr (by simpa using hp)
  rw [submodule_joinLine, Projectivization.submodule_eq, Projectivization.submodule_eq,
    Submodule.mem_sup] at hp'
  obtain ⟨u, hu, v, hv, huv⟩ := hp'
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hv
  exact ⟨α, β, huv.symm⟩

private lemma mk_mem_joinLine_of_vec_hl {L E : Type*} [DivisionRing L] [AddCommGroup E]
    [Module L E] {v a b : E} (hv : v ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (α β : L)
    (heq : v = α • a + β • b) :
    Projectivization.mk L v hv ∈
      joinLine (Projectivization.mk L a ha) (Projectivization.mk L b hb) := by
  rw [← Projectivization.Subspace.mem_submodule_iff _ hv, submodule_joinLine,
    Projectivization.submodule_eq, Projectivization.submodule_eq, Submodule.mem_sup, heq]
  obtain ⟨uA, huA⟩ := exists_smul_eq_mk_rep L a ha
  obtain ⟨uB, huB⟩ := exists_smul_eq_mk_rep L b hb
  refine ⟨α • a, Submodule.mem_span_singleton.mpr ⟨α * (uA⁻¹ : Lˣ), ?_⟩,
    β • b, Submodule.mem_span_singleton.mpr ⟨β * (uB⁻¹ : Lˣ), ?_⟩, rfl⟩
  · rw [mul_smul, ← Units.smul_def, ← huA, inv_smul_smul]
  · rw [mul_smul, ← Units.smul_def, ← huB, inv_smul_smul]

private lemma mem_span_singleton_iff_hl {L E : Type*} [DivisionRing L] [AddCommGroup E]
    [Module L E] {p q : ℙ L E} : p ∈ Projectivization.Subspace.span {q} ↔ p = q := by
  refine ⟨fun h ↦ Projectivization.submodule_injective ?_,
    fun h ↦ h ▸ Projectivization.Subspace.subset_span _ rfl⟩
  have hle : p.submodule ≤ q.submodule := by
    have := Projectivization.Subspace.submodule.monotone
      (Projectivization.Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr h))
    simpa [Projectivization.Subspace.submodule_span_singleton] using this
  have := Module.finite_of_finrank_eq_succ q.finrank_submodule
  exact Submodule.eq_of_le_of_finrank_eq hle (by simp [Projectivization.finrank_submodule])

private lemma joinLine_eq_of_mem_hl {L E : Type*} [DivisionRing L] [AddCommGroup E] [Module L E]
    {a b c d : ℙ L E} (hab : a ≠ b) (hcd : c ≠ d) (ha : a ∈ joinLine c d)
    (hb : b ∈ joinLine c d) : joinLine a b = joinLine c d := by
  apply Projectivization.Subspace.submodule.injective
  exact Submodule.eq_of_le_of_finrank_eq
    (Projectivization.Subspace.submodule.monotone (joinLine_le_iff.mpr ⟨ha, hb⟩))
    (by rw [finrank_submodule_joinLine_eq_two_iff.mpr hab,
      finrank_submodule_joinLine_eq_two_iff.mpr hcd])

private lemma span_singleton_eq_of_finrank_eq_one_hl {L E : Type*} [DivisionRing L]
    [AddCommGroup E] [Module L E] {M : Projectivization.Subspace L E}
    (hM : Module.finrank L M.submodule = 1) {p : ℙ L E} (hp : p ∈ M) :
    Projectivization.Subspace.span {p} = M := by
  have := Module.finite_of_finrank_eq_succ hM
  apply Projectivization.Subspace.submodule.injective
  exact Submodule.eq_of_le_of_finrank_eq
    (Projectivization.Subspace.submodule.monotone
      (Projectivization.Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr hp)))
    (by rw [Projectivization.Subspace.submodule_span_singleton, Projectivization.finrank_submodule,
      hM])

private lemma subspace_eq_of_le_of_finrank_eq_hl {L E : Type*} [DivisionRing L] [AddCommGroup E]
    [Module L E] {M₁ M₂ : Projectivization.Subspace L E} [Module.Finite L M₂.submodule]
    (hle : M₁ ≤ M₂) (hdim : Module.finrank L M₁.submodule = Module.finrank L M₂.submodule) :
    M₁ = M₂ :=
  Projectivization.Subspace.submodule.injective
    (Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hle) hdim)

private lemma exists_lift_index {n : ℕ} (hn : 2 ≤ n) {A B : Fin (n + 1) → ℙ K V}
    (hA : IsSimplex A) (hB : IsSimplex B) (V₀ : ℙ K V) :
    ∃ m : Fin (n + 1), V₀ ≠ A m ∧ V₀ ≠ B m := by
  classical
  have hle : (Finset.univ.filter (fun i ↦ A i = V₀) ∪
      Finset.univ.filter (fun i ↦ B i = V₀)).card ≤ 2 := by
    have ha : (Finset.univ.filter fun i ↦ A i = V₀).card ≤ 1 :=
      Finset.card_le_one.mpr fun x hx y hy ↦ hA.injective
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    have hb : (Finset.univ.filter fun i ↦ B i = V₀).card ≤ 1 :=
      Finset.card_le_one.mpr fun x hx y hy ↦ hB.injective
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    exact (Finset.card_union_le _ _).trans (by omega)
  have hlt : (Finset.univ.filter (fun i ↦ A i = V₀) ∪
      Finset.univ.filter (fun i ↦ B i = V₀)).card <
      (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_fin]; omega
  obtain ⟨m, _, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hm
  exact ⟨m, Ne.symm hm.1, Ne.symm hm.2⟩

private lemma edge_ne_of_inPerspectiveFromPoint {n : ℕ} (hn : 2 ≤ n)
    {A B : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) (hB : IsSimplex B)
    (hdisj : DisjointSimplexes A B) {V₀ : ℙ K V} (hpersp : InPerspectiveFromPoint A B V₀)
    {i j : Fin (n + 1)} (hij : i ≠ j) : joinLine (A i) (A j) ≠ joinLine (B i) (B j) := by
  classical
  intro heq
  have hBi_in : B i ∈ joinLine (A i) (A j) := heq ▸ mem_joinLine_left (B i) (B j)
  have hline_V : joinLine (A i) (B i) = joinLine (A i) (A j) :=
    joinLine_eq_of_mem_hl (hdisj.ne_point i i) (hA.injective.ne hij)
      (mem_joinLine_left _ _) hBi_in
  have hV_in : V₀ ∈ joinLine (A i) (A j) := hline_V ▸ hpersp.mem_joinLine i
  have hlt_ij : ({i, j} : Finset (Fin (n + 1))).card <
      (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_fin, Finset.card_pair hij]; omega
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_ij
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  have hne_face : simplexFace B r = simplexFace A r := by
    have hle_face : simplexFace B r ≤ simplexFace A r := by
      rw [simplexFace_def, Projectivization.Subspace.span_le_subspace_iff]
      rintro _ ⟨⟨k, hkr⟩, rfl⟩
      by_cases hki : k = i
      · subst hki
        exact (joinLine_le_iff.mpr ⟨hA.mem_simplexFace_self_iff.mpr hkr,
          hA.mem_simplexFace_self_iff.mpr (Ne.symm hr.2)⟩) hBi_in
      · by_cases hkj : k = j
        · subst hkj
          have hBj_in : B k ∈ joinLine (A i) (A k) := heq ▸ mem_joinLine_right (B i) (B k)
          exact (joinLine_le_iff.mpr ⟨hA.mem_simplexFace_self_iff.mpr (Ne.symm hr.1),
            hA.mem_simplexFace_self_iff.mpr hkr⟩) hBj_in
        · have hVk : V₀ ≠ A k := fun h ↦ by
            have hmem : A k ∈ simplexSubspan A {i, j} := by
              rw [simplexSubspan_pair]; exact h ▸ hV_in
            rw [hA.mem_simplexSubspan_self_iff, Finset.mem_insert, Finset.mem_singleton] at hmem
            exact hmem.elim hki hkj
          have hline_k : joinLine (A k) V₀ = joinLine (A k) (B k) :=
            joinLine_eq_of_mem_hl hVk.symm (hdisj.ne_point k k) (mem_joinLine_left _ _)
              (hpersp.mem_joinLine k)
          have hV_face : V₀ ∈ simplexFace A r :=
            (joinLine_le_iff.mpr ⟨hA.mem_simplexFace_self_iff.mpr (Ne.symm hr.1),
              hA.mem_simplexFace_self_iff.mpr (Ne.symm hr.2)⟩) hV_in
          exact (joinLine_le_iff.mpr ⟨hA.mem_simplexFace_self_iff.mpr hkr, hV_face⟩)
            (hline_k ▸ mem_joinLine_right (A k) (B k))
    have := hA.finiteDimensional
    exact subspace_eq_of_le_of_finrank_eq_hl hle_face
      (by rw [hB.finrank_simplexFace r, hA.finrank_simplexFace r])
  exact hdisj.ne_face r r hne_face.symm

private lemma span_point_sup_finrank_hl {L E : Type*} [DivisionRing L] [AddCommGroup E]
    [Module L E] {p : ℙ L E} {M : Projectivization.Subspace L E} [Module.Finite L M.submodule]
    (hp : p ∉ M) :
    Module.finrank L (Projectivization.Subspace.span {p} ⊔ M).submodule =
      Module.finrank L M.submodule + 1 := by
  have : Module.Finite L (Projectivization.Subspace.span {p}).submodule := by
    rw [Projectivization.Subspace.submodule_span_singleton]; infer_instance
  have hinf : Projectivization.Subspace.span {p} ⊓ M = ⊥ := by
    rw [eq_bot_iff]; intro q ⟨hq1, hq2⟩
    exact False.elim (hp (mem_span_singleton_iff_hl.mp hq1 ▸ hq2))
  have hgrass := Projectivization.Subspace.finrank_sup_add_finrank_inf_eq
    (Projectivization.Subspace.span {p}) M
  have hinf0 : Module.finrank L (Projectivization.Subspace.span {p} ⊓ M).submodule = 0 := by
    rw [hinf, Projectivization.Subspace.submodule.map_bot, finrank_bot]
  have hp1 : Module.finrank L (Projectivization.Subspace.span {p}).submodule = 1 := by
    rw [Projectivization.Subspace.submodule_span_singleton, finrank_submodule]
  omega

private lemma mem_pi_iff_snd_zero {v : V × K} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈
      (LinearMap.range (LinearMap.inl K V K)).projectivization ↔ v.2 = 0 := by
  rw [Submodule.mk_mem_projectivization_iff, LinearMap.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx]; rfl, fun h2 ↦ ⟨v.1, Prod.ext rfl h2.symm⟩⟩

private lemma not_mem_pi_iff_snd_ne_zero {v : V × K} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∉
      (LinearMap.range (LinearMap.inl K V K)).projectivization ↔ v.2 ≠ 0 := by
  rw [mem_pi_iff_snd_zero hv]

private lemma map_inl_mem_pi (p : ℙ K V) :
    Projectivization.map (LinearMap.inl K V K) LinearMap.inl_injective p ∈
      (LinearMap.range (LinearMap.inl K V K)).projectivization := by
  induction p using Projectivization.ind with | h v hv =>
  rw [Projectivization.map_mk]
  exact (mem_pi_iff_snd_zero _).mpr rfl

private lemma span_point_sup_inf_eq_of_not_mem {L E : Type*} [DivisionRing L] [AddCommGroup E]
    [Module L E] {W : ℙ L E} {π M : Projectivization.Subspace L E} (hW : W ∉ π) (hM : M ≤ π) :
    (Projectivization.Subspace.span {W} ⊔ M) ⊓ π = M := by
  rw [sup_comm, Projectivization.Subspace.sup_inf_eq_of_le (Projectivization.Subspace.span {W}) hM]
  have hinf : Projectivization.Subspace.span {W} ⊓ π = ⊥ := by
    rw [eq_bot_iff]; intro q ⟨hqW, hqπ⟩
    exact False.elim (hW (mem_span_singleton_iff_hl.mp hqW ▸ hqπ))
  rw [hinf, sup_bot_eq]

private lemma lifted_span_props {n : ℕ} {X : Fin (n + 1) → ℙ K V} (hX : IsSimplex X)
    (m : Fin (n + 1)) {v_m : V} (hv_m : v_m ≠ 0)
    (hvm_eq : Projectivization.mk K v_m hv_m = X m) :
    let inl := LinearMap.inl K V K
    let hinl : Function.Injective inl := LinearMap.inl_injective
    let π := (LinearMap.range inl).projectivization
    let W := Projectivization.mk K ((0 : V), (1 : K))
      (fun h ↦ one_ne_zero (congrArg Prod.snd h))
    let X_star : Fin (n + 1) → ℙ K (V × K) := fun i ↦
      if i = m then
        Projectivization.mk K (v_m, (1 : K)) (fun h ↦ one_ne_zero (congrArg Prod.snd h))
      else Projectivization.map inl hinl (X i)
    let H := Projectivization.Subspace.span (Set.range X_star)
    Module.finrank K H.submodule = n + 1 ∧
      W ∉ H ∧
      H ⊓ π = Projectivization.Subspace.map inl hinl (simplexFace X m) := by
  classical
  have : FiniteDimensional K V := hX.finiteDimensional
  have : FiniteDimensional K (V × K) := inferInstance
  intro inl hinl π W X_star H
  have hXm_pi : X_star m = Projectivization.mk K (v_m, (1 : K))
      (fun h ↦ one_ne_zero (congrArg Prod.snd h)) := ite_eq_left rfl
  have hXi_pi : ∀ i ≠ m, X_star i = Projectivization.map inl hinl (X i) :=
    fun i him ↦ ite_eq_right him
  have hface_map : Projectivization.Subspace.span
      (Set.range fun j : {j : Fin (n + 1) // j ≠ m} ↦ X_star j.1) =
      Projectivization.Subspace.map inl hinl (simplexFace X m) := by
    apply Projectivization.Subspace.submodule.injective
    rw [Projectivization.Subspace.submodule_map, simplexFace_def,
      Projectivization.Subspace.submodule_span, Projectivization.Subspace.submodule_span,
      iSup_range, iSup_range, Submodule.map_iSup]
    refine iSup_congr fun j ↦ ?_
    rw [hXi_pi j.1 j.2, Projectivization.submodule_map]
  let F := Projectivization.Subspace.map inl hinl (simplexFace X m)
  have hF_le_pi : F ≤ π := by
    rw [← Projectivization.Subspace.submodule.map_rel_iff,
      Projectivization.Subspace.submodule_map]
    have heq : π.submodule = LinearMap.range inl :=
      Projectivization.Subspace.submodule.apply_symm_apply _
    rw [heq]; rintro _ ⟨z, _, rfl⟩; exact ⟨z, rfl⟩
  have hXm_npi : X_star m ∉ π := by
    rw [hXm_pi]; exact (not_mem_pi_iff_snd_ne_zero _).mpr one_ne_zero
  have hXm_nF : X_star m ∉ F := fun h ↦ hXm_npi (hF_le_pi h)
  have hH_eq : H = Projectivization.Subspace.span {X_star m} ⊔ F := by
    dsimp only [H, F]
    rw [← hface_map]
    refine le_antisymm ?_ ?_
    · rw [Projectivization.Subspace.span_le_subspace_iff]
      rintro _ ⟨i, rfl⟩
      by_cases him : i = m
      · subst him
        exact (le_sup_left : Projectivization.Subspace.span {X_star i} ≤ _)
          (Projectivization.Subspace.subset_span _ rfl)
      · exact (le_sup_right :
            Projectivization.Subspace.span
              (Set.range fun j : {j : Fin (n + 1) // j ≠ m} ↦ X_star j.1) ≤ _)
          (Projectivization.Subspace.subset_span _ ⟨⟨i, him⟩, rfl⟩)
    · refine sup_le ?_ ?_
      · exact Projectivization.Subspace.span_le_subspace_iff.mpr
          (Set.singleton_subset_iff.mpr (Projectivization.Subspace.subset_span _ ⟨m, rfl⟩))
      · rw [Projectivization.Subspace.span_le_subspace_iff]
        rintro _ ⟨j, rfl⟩
        exact Projectivization.Subspace.subset_span _ ⟨j.1, rfl⟩
  have hF_rk : Module.finrank K F.submodule = n := by
    rw [Projectivization.Subspace.submodule_map,
      (Submodule.equivMapOfInjective inl hinl (simplexFace X m).submodule).symm.finrank_eq,
      hX.finrank_simplexFace m]
  have hH_rk : Module.finrank K H.submodule = n + 1 := by
    rw [hH_eq, span_point_sup_finrank_hl hXm_nF, hF_rk]
  have hW_nH : W ∉ H := fun hWH ↦ by
    have hsub : H.submodule = (K ∙ (v_m, (1 : K))) ⊔ F.submodule := by
      rw [hH_eq, subspace_submodule_sup,
        Projectivization.Subspace.submodule_span_singleton, hXm_pi, Projectivization.submodule_mk]
    have hmemW : ((0 : V), (1 : K)) ∈ H.submodule := by
      simpa [W] using (Projectivization.Subspace.mem_submodule_iff H _).mpr hWH
    rw [hsub, Submodule.mem_sup] at hmemW
    obtain ⟨u, hu, y, hy, huy⟩ := hmemW
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [Projectivization.Subspace.submodule_map, Submodule.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have h2 : c * 1 + 0 = (1 : K) := congrArg Prod.snd huy
    have hc : c = 1 := by simpa using h2
    have h1 : (c • (v_m, (1 : K)) + inl z).1 = 0 := congrArg Prod.fst huy
    have hsum1 : v_m + z = 0 := by simpa [hc, inl, LinearMap.inl_apply] using h1
    have hvm_face : v_m ∈ (simplexFace X m).submodule := by
      rw [eq_neg_of_add_eq_zero_left hsum1]; exact Submodule.neg_mem _ hz
    have hXm_face : X m ∈ simplexFace X m := by
      rw [← hvm_eq, ← Projectivization.Subspace.mem_submodule_iff _ hv_m]
      exact hvm_face
    exact (hX.mem_simplexFace_self_iff.mp hXm_face) rfl
  have hH_inf_pi : H ⊓ π = F := by
    refine (subspace_eq_of_le_of_finrank_eq_hl ?_ ?_).symm
    · exact subspace_le_inf (hH_eq ▸ le_sup_right) hF_le_pi
    · have hH_nle : ¬ H ≤ π := fun h ↦ hXm_npi (h (hH_eq ▸
        (le_sup_left : Projectivization.Subspace.span {X_star m} ≤ _)
        (Projectivization.Subspace.subset_span _ rfl)))
      have hπ_rk : Module.finrank K π.submodule = n + 1 := by
        have heq : π.submodule = LinearMap.range inl :=
          Projectivization.Subspace.submodule.apply_symm_apply _
        rw [heq, LinearMap.finrank_range_of_inj hinl, hX.finrank_eq]
      have hsup_gt : n + 1 < Module.finrank K (H ⊔ π).submodule := by
        have hlt := Submodule.finrank_lt_finrank_of_lt
          (Projectivization.Subspace.submodule.strictMono
            (lt_of_le_of_ne le_sup_right fun h ↦
              hH_nle (le_trans (le_sup_left : H ≤ H ⊔ π) h.symm.le)))
        omega
      have hfull : Module.finrank K (V × K) = n + 2 := by
        rw [Module.finrank_prod, hX.finrank_eq, Module.finrank_self]
      have hsup_rk : Module.finrank K (H ⊔ π).submodule = n + 2 := by
        have hle := Submodule.finrank_le (H ⊔ π).submodule
        rw [hfull] at hle
        omega
      have hgrass := Projectivization.Subspace.finrank_sup_add_finrank_inf_eq H π
      omega
  exact ⟨hH_rk, hW_nH, hH_inf_pi⟩

private lemma conway_ryba_lift_core {n : ℕ} (hn : 2 ≤ n) {A B : Fin (n + 1) → ℙ K V}
    (hA : IsSimplex A) (hB : IsSimplex B) (hdisj : DisjointSimplexes A B)
    {V₀ : ℙ K V} (hpersp : InPerspectiveFromPoint A B V₀) :
    ∃ (m : Fin (n + 1)) (A_star B_star : Fin (n + 1) → ℙ K (V × K))
      (W V_pi : ℙ K (V × K)) (π H₁ H₂ L_star H_proj : Projectivization.Subspace K (V × K))
      (H : Projectivization.Subspace K V),
      V_pi = Projectivization.map (LinearMap.inl K V K) LinearMap.inl_injective V₀ ∧
      π = (LinearMap.range (LinearMap.inl K V K)).projectivization ∧
      W ∉ π ∧
      A_star m ∈ joinLine W (Projectivization.map (LinearMap.inl K V K)
        LinearMap.inl_injective (A m)) ∧
      A_star m ≠ W ∧ A_star m ∉ π ∧
      B_star m ∈ joinLine V_pi (A_star m) ⊓
        joinLine W (Projectivization.map (LinearMap.inl K V K)
          LinearMap.inl_injective (B m)) ∧
      B_star m ∉ π ∧
      (∀ i ≠ m, A_star i = Projectivization.map (LinearMap.inl K V K)
        LinearMap.inl_injective (A i)) ∧
      (∀ i ≠ m, B_star i = Projectivization.map (LinearMap.inl K V K)
        LinearMap.inl_injective (B i)) ∧
      InPerspectiveFromPoint A_star B_star V_pi ∧
      H₁ = Projectivization.Subspace.span (Set.range A_star) ∧
      H₂ = Projectivization.Subspace.span (Set.range B_star) ∧
      Module.finrank K H₁.submodule = n + 1 ∧
      Module.finrank K H₂.submodule = n + 1 ∧
      H₁ ≠ H₂ ∧
      L_star = H₁ ⊓ H₂ ∧
      Module.finrank K L_star.submodule = n ∧
      W ∉ L_star ∧
      H_proj = (Projectivization.Subspace.span {W} ⊔ L_star) ⊓ π ∧
      Module.finrank K H_proj.submodule = n ∧
      H = Projectivization.Subspace.comap (LinearMap.inl K V K) LinearMap.inl_injective H_proj ∧
      Module.finrank K (V ⧸ H.submodule) = 1 ∧
      (∀ i j : Fin (n + 1), i ≠ j →
        ((joinLine (A_star i) (A_star j) : Set (ℙ K (V × K))) ∩
          joinLine (B_star i) (B_star j)).Nonempty) ∧
      (∀ i j : Fin (n + 1), i ≠ j →
        joinLine (A_star i) (A_star j) ⊓ joinLine (B_star i) (B_star j) ≤ L_star) ∧
      (∀ i j : Fin (n + 1), i ≠ j →
        joinLine (A i) (A j) ⊓ joinLine (B i) (B j) ≤ H) := by
  classical
  have : FiniteDimensional K V := hA.finiteDimensional
  have : FiniteDimensional K (V × K) := inferInstance
  let inl := LinearMap.inl K V K
  have hinl : Function.Injective inl := LinearMap.inl_injective
  let π : Projectivization.Subspace K (V × K) := (LinearMap.range inl).projectivization
  have hπ_rk : Module.finrank K π.submodule = n + 1 := by
    have heq : π.submodule = LinearMap.range inl :=
      Projectivization.Subspace.submodule.apply_symm_apply _
    rw [heq, LinearMap.finrank_range_of_inj hinl, hA.finrank_eq]
  have hw0 : ((0 : V), (1 : K)) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.snd h)
  let W : ℙ K (V × K) := Projectivization.mk K ((0 : V), (1 : K)) hw0
  have hW_pi : W ∉ π := (not_mem_pi_iff_snd_ne_zero hw0).mpr one_ne_zero
  obtain ⟨m, hmA, hmB⟩ := exists_lift_index hn hA hB V₀
  obtain ⟨α, β, hVdec⟩ := mem_joinLine_decomp_hl (hpersp.mem_joinLine m)
  have hα : α ≠ 0 := fun h ↦ by
    rw [h, zero_smul, zero_add] at hVdec
    have : V₀ = B m := by
      rw [← V₀.mk_rep, ← (B m).mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨β, hVdec.symm⟩
    exact hmB this
  have hβ : β ≠ 0 := fun h ↦ by
    rw [h, zero_smul, add_zero] at hVdec
    have : V₀ = A m := by
      rw [← V₀.mk_rep, ← (A m).mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨α, hVdec.symm⟩
    exact hmA this
  let a_m : V := α • (A m).rep
  let b_m : V := (-β) • (B m).rep
  have ha_m : a_m ≠ 0 := smul_ne_zero hα (rep_ne_zero (A m))
  have hb_m : b_m ≠ 0 := smul_ne_zero (neg_ne_zero.mpr hβ) (rep_ne_zero (B m))
  have hab_V : a_m - b_m = V₀.rep := by
    simp only [a_m, b_m, neg_smul, sub_neg_eq_add]; exact hVdec.symm
  have ha_mk : Projectivization.mk K a_m ha_m = A m := by
    rw [← (A m).mk_rep, Projectivization.mk_eq_mk_iff']; exact ⟨α, rfl⟩
  have hb_mk : Projectivization.mk K b_m hb_m = B m := by
    rw [← (B m).mk_rep, Projectivization.mk_eq_mk_iff']; exact ⟨-β, rfl⟩
  have ham_star_ne : (a_m, (1 : K)) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.snd h)
  have hbm_star_ne : (b_m, (1 : K)) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.snd h)
  let A_m_star : ℙ K (V × K) := Projectivization.mk K (a_m, (1 : K)) ham_star_ne
  let B_m_star : ℙ K (V × K) := Projectivization.mk K (b_m, (1 : K)) hbm_star_ne
  let A_pi : Fin (n + 1) → ℙ K (V × K) := fun i ↦ Projectivization.map inl hinl (A i)
  let B_pi : Fin (n + 1) → ℙ K (V × K) := fun i ↦ Projectivization.map inl hinl (B i)
  let V_pi : ℙ K (V × K) := Projectivization.map inl hinl V₀
  let A_star : Fin (n + 1) → ℙ K (V × K) := fun i ↦ if i = m then A_m_star else A_pi i
  let B_star : Fin (n + 1) → ℙ K (V × K) := fun i ↦ if i = m then B_m_star else B_pi i
  have hAm_pi_vec : Projectivization.mk K (a_m, (0 : K)) (fun h ↦ ha_m (congrArg Prod.fst h)) =
      A_pi m := by
    dsimp only [A_pi]; rw [← ha_mk]; simp [Projectivization.map_mk, inl]
  have hBm_pi_vec : Projectivization.mk K (b_m, (0 : K)) (fun h ↦ hb_m (congrArg Prod.fst h)) =
      B_pi m := by
    dsimp only [B_pi]; rw [← hb_mk]; simp [Projectivization.map_mk, inl]
  have hV_pi_vec : Projectivization.mk K (V₀.rep, (0 : K))
      (fun h ↦ rep_ne_zero V₀ (congrArg Prod.fst h)) = V_pi := by
    change Projectivization.mk K (inl V₀.rep) _ = Projectivization.map inl hinl V₀
    rw [← Projectivization.map_mk, V₀.mk_rep]
    exact rep_ne_zero V₀
  have hAm_jl : A_m_star ∈ joinLine W (A_pi m) := by
    rw [← hAm_pi_vec]
    exact mk_mem_joinLine_of_vec_hl ham_star_ne hw0 (fun h ↦ ha_m (congrArg Prod.fst h)) 1 1
      (Prod.ext (by simp) (by simp))
  have hAm_ne_W : A_m_star ≠ W := fun h ↦ by
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h
    have h1 := congrArg Prod.fst hu
    simp only [Prod.smul_fst, smul_zero] at h1
    exact ha_m h1.symm
  have hAm_npi : A_m_star ∉ π := (not_mem_pi_iff_snd_ne_zero ham_star_ne).mpr one_ne_zero
  have hBm_jl_V : B_m_star ∈ joinLine V_pi A_m_star := by
    rw [← hV_pi_vec]
    exact mk_mem_joinLine_of_vec_hl hbm_star_ne
      (fun h ↦ rep_ne_zero V₀ (congrArg Prod.fst h)) ham_star_ne (-1) 1
      (Prod.ext (by simp [← hab_V, sub_eq_neg_add]) (by simp))
  have hBm_jl_W : B_m_star ∈ joinLine W (B_pi m) := by
    rw [← hBm_pi_vec]
    exact mk_mem_joinLine_of_vec_hl hbm_star_ne hw0 (fun h ↦ hb_m (congrArg Prod.fst h)) 1 1
      (Prod.ext (by simp) (by simp))
  have hBm_npi : B_m_star ∉ π := (not_mem_pi_iff_snd_ne_zero hbm_star_ne).mpr one_ne_zero
  have hAm_ne_Bm : A_m_star ≠ B_m_star := fun h ↦ by
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h
    have h2 : u • (1 : K) = 1 := congrArg Prod.snd hu
    have hu1 : u = 1 := Units.ext (by simpa [Units.smul_def] using h2)
    have h1 : (u • (b_m, (1 : K))).1 = a_m := congrArg Prod.fst hu
    have hba : b_m = a_m := by simpa [hu1] using h1
    exact rep_ne_zero V₀ (by rw [← hab_V, hba, sub_self])
  have hAB_star_ne : ∀ i : Fin (n + 1), A_star i ≠ B_star i := fun i ↦ by
    by_cases him : i = m
    · subst him; simpa [A_star, B_star] using hAm_ne_Bm
    · simp only [A_star, B_star, him, ↓reduceIte, A_pi, B_pi]
      exact fun h ↦ hdisj.ne_point i i (Projectivization.map_injective inl hinl h)
  have hA_star_inj : Function.Injective A_star := fun i j hij ↦ by
    by_cases him : i = m <;> by_cases hjm : j = m
    · exact him.trans hjm.symm
    · subst him; simp only [A_star, ↓reduceIte, hjm, A_pi] at hij
      exact absurd (hij ▸ map_inl_mem_pi (A j)) hAm_npi
    · subst hjm; simp only [A_star, ↓reduceIte, him, A_pi] at hij
      exact absurd (hij.symm ▸ map_inl_mem_pi (A i)) hAm_npi
    · simp only [A_star, him, hjm, ↓reduceIte, A_pi] at hij
      exact hA.injective (Projectivization.map_injective inl hinl hij)
  have hB_star_inj : Function.Injective B_star := fun i j hij ↦ by
    by_cases him : i = m <;> by_cases hjm : j = m
    · exact him.trans hjm.symm
    · subst him; simp only [B_star, ↓reduceIte, hjm, B_pi] at hij
      exact absurd (hij ▸ map_inl_mem_pi (B j)) hBm_npi
    · subst hjm; simp only [B_star, ↓reduceIte, him, B_pi] at hij
      exact absurd (hij.symm ▸ map_inl_mem_pi (B i)) hBm_npi
    · simp only [B_star, him, hjm, ↓reduceIte, B_pi] at hij
      exact hB.injective (Projectivization.map_injective inl hinl hij)
  have hpersp_star : InPerspectiveFromPoint A_star B_star V_pi :=
    inPerspectiveFromPoint_iff.mpr fun i ↦ by
      by_cases him : i = m
      · subst him
        simp only [A_star, B_star, ↓reduceIte]
        have hAm_ne_V : V_pi ≠ A_m_star := fun h ↦ hAm_npi (h ▸ map_inl_mem_pi V₀)
        have heq_jl : joinLine V_pi A_m_star = joinLine A_m_star B_m_star := by
          rw [joinLine_comm A_m_star B_m_star]
          exact (joinLine_eq_of_mem_hl hAm_ne_Bm.symm hAm_ne_V hBm_jl_V
            (mem_joinLine_right _ _)).symm
        exact heq_jl ▸ mem_joinLine_left _ _
      · simp only [A_star, B_star, him, ↓reduceIte]
        have hcol : Projectivization.Subspace.map inl hinl (joinLine (A i) (B i)) =
            joinLine (A_pi i) (B_pi i) := by
          rw [joinLine_eq_sup, joinLine_eq_sup, Projectivization.Subspace.map_sup]
          congr 1 <;>
            · apply Projectivization.Subspace.submodule.injective
              rw [Projectivization.Subspace.submodule_map,
                Projectivization.Subspace.submodule_span_singleton,
                Projectivization.Subspace.submodule_span_singleton,
                Projectivization.submodule_map]
        rw [← hcol, Projectivization.Subspace.mem_map_iff]
        exact ⟨V₀, hpersp.mem_joinLine i, rfl⟩
  let H₁ := Projectivization.Subspace.span (Set.range A_star)
  let H₂ := Projectivization.Subspace.span (Set.range B_star)
  have hlift₁ := lifted_span_props hA m ha_m ha_mk
  have hlift₂ := lifted_span_props hB m hb_m hb_mk
  have hH₁_rk : Module.finrank K H₁.submodule = n + 1 := hlift₁.1
  have hW_H₁ : W ∉ H₁ := hlift₁.2.1
  have hH₁_pi : H₁ ⊓ π = Projectivization.Subspace.map inl hinl (simplexFace A m) := hlift₁.2.2
  have hH₂_rk : Module.finrank K H₂.submodule = n + 1 := hlift₂.1
  have hH₂_pi : H₂ ⊓ π = Projectivization.Subspace.map inl hinl (simplexFace B m) := hlift₂.2.2
  have hH₁_ne_H₂ : H₁ ≠ H₂ := fun heq ↦ by
    have hinf_eq : Projectivization.Subspace.map inl hinl (simplexFace A m) =
        Projectivization.Subspace.map inl hinl (simplexFace B m) := by
      rw [← hH₁_pi, ← hH₂_pi, heq]
    have hface_eq : simplexFace A m = simplexFace B m := by
      apply Projectivization.Subspace.submodule.injective
      have hmap := congrArg Projectivization.Subspace.submodule hinf_eq
      rw [Projectivization.Subspace.submodule_map, Projectivization.Subspace.submodule_map] at hmap
      exact Submodule.map_injective_of_injective hinl hmap
    exact hdisj.ne_face m m hface_eq
  let L_star := H₁ ⊓ H₂
  have hfull_prod : Module.finrank K (V × K) = n + 2 := by
    rw [Module.finrank_prod, hA.finrank_eq, Module.finrank_self]
  have hH₁₂_top : H₁ ⊔ H₂ = ⊤ := by
    have hlt : H₁ < H₁ ⊔ H₂ := lt_of_le_of_ne le_sup_left fun h ↦ hH₁_ne_H₂
      (subspace_eq_of_le_of_finrank_eq_hl (h.symm ▸ (le_sup_right : H₂ ≤ H₁ ⊔ H₂))
        (hH₂_rk.trans hH₁_rk.symm)).symm
    have hdim_lt :=
      Submodule.finrank_lt_finrank_of_lt (Projectivization.Subspace.submodule.strictMono hlt)
    refine subspace_eq_of_le_of_finrank_eq_hl le_top ?_
    have hle := Submodule.finrank_le (H₁ ⊔ H₂).submodule
    rw [hfull_prod] at hle
    rw [Projectivization.Subspace.submodule.map_top, finrank_top, hfull_prod]
    omega
  have hL_star_rk : Module.finrank K L_star.submodule = n := by
    have hgrass := Projectivization.Subspace.finrank_sup_add_finrank_inf_eq H₁ H₂
    have htop_rk : Module.finrank K (H₁ ⊔ H₂).submodule = n + 2 := by
      rw [hH₁₂_top, Projectivization.Subspace.submodule.map_top, finrank_top, hfull_prod]
    change Module.finrank K (H₁ ⊓ H₂).submodule = n
    omega
  have hW_nL_star : W ∉ L_star := fun h ↦ hW_H₁ h.1
  let L_span := Projectivization.Subspace.span {W} ⊔ L_star
  have hL_span_rk : Module.finrank K L_span.submodule = n + 1 := by
    rw [span_point_sup_finrank_hl hW_nL_star, hL_star_rk]
  have hL_span_top : L_span ⊔ π = ⊤ := by
    have hlt : π < L_span ⊔ π := lt_of_le_of_ne le_sup_right fun h ↦
      hW_pi (h ▸ (le_sup_left : L_span ≤ _) ((le_sup_left : Projectivization.Subspace.span {W} ≤ _)
        (Projectivization.Subspace.subset_span _ rfl)))
    have hdim_lt :=
      Submodule.finrank_lt_finrank_of_lt (Projectivization.Subspace.submodule.strictMono hlt)
    refine subspace_eq_of_le_of_finrank_eq_hl le_top ?_
    have hle := Submodule.finrank_le (L_span ⊔ π).submodule
    rw [hfull_prod] at hle
    rw [Projectivization.Subspace.submodule.map_top, finrank_top, hfull_prod]
    omega
  let H_proj := L_span ⊓ π
  have hH_proj_rk : Module.finrank K H_proj.submodule = n := by
    have hgrass := Projectivization.Subspace.finrank_sup_add_finrank_inf_eq L_span π
    have htop_rk : Module.finrank K (L_span ⊔ π).submodule = n + 2 := by
      rw [hL_span_top, Projectivization.Subspace.submodule.map_top, finrank_top, hfull_prod]
    change Module.finrank K (L_span ⊓ π).submodule = n
    omega
  let H := Projectivization.Subspace.comap inl hinl H_proj
  have hH_map : Projectivization.Subspace.map inl hinl H = H_proj := by
    apply Projectivization.Subspace.submodule.injective
    rw [Projectivization.Subspace.submodule_map, Projectivization.Subspace.submodule_comap,
      Submodule.map_comap_eq]
    have heq : LinearMap.range inl = π.submodule :=
      (Projectivization.Subspace.submodule.apply_symm_apply _).symm
    rw [heq, ← Projectivization.Subspace.submodule_inf]
    have hle_inf : π ⊓ H_proj = H_proj :=
      subspace_inf_of_le_right (subspace_inf_le_right L_span π)
    rw [hle_inf]
  have hH_rk : Module.finrank K H.submodule = n := by
    have hmap_fr :
        Module.finrank K (Submodule.map inl H.submodule) = Module.finrank K H.submodule :=
      (Submodule.equivMapOfInjective inl hinl H.submodule).symm.finrank_eq
    rw [← Projectivization.Subspace.submodule_map inl hinl, hH_map, hH_proj_rk] at hmap_fr
    exact hmap_fr.symm
  have hH_quot : Module.finrank K (V ⧸ H.submodule) = 1 := by
    have hq := H.submodule.finrank_quotient_add_finrank
    rw [hH_rk, hA.finrank_eq] at hq; omega
  have hmeets_star : ∀ i j : Fin (n + 1), i ≠ j →
      ((joinLine (A_star i) (A_star j) : Set (ℙ K (V × K))) ∩
        joinLine (B_star i) (B_star j)).Nonempty := fun i j hij ↦ by
    by_cases hVB : V_pi = B_star i
    · refine ⟨A_star j, mem_joinLine_right _ _, ?_⟩
      have hline : joinLine (B_star j) (A_star j) = joinLine (B_star i) (B_star j) := by
        rw [← hVB]
        refine (joinLine_eq_of_mem_hl (by rw [hVB]; exact hB_star_inj.ne hij)
          (hAB_star_ne j).symm ?_ (mem_joinLine_left _ _)).symm
        rw [joinLine_comm]
        exact hpersp_star.mem_joinLine j
      exact hline ▸ mem_joinLine_right _ _
    · exact veblen_young (hA_star_inj.ne hij) (hpersp_star.mem_joinLine i)
        (hpersp_star.mem_joinLine j) hVB
  have hstar_le_L : ∀ i j : Fin (n + 1), i ≠ j →
      joinLine (A_star i) (A_star j) ⊓ joinLine (B_star i) (B_star j) ≤ L_star := by
    intro i j _
    exact subspace_le_inf
      ((subspace_inf_le_left _ _).trans (joinLine_le_iff.mpr
        ⟨Projectivization.Subspace.subset_span _ ⟨i, rfl⟩,
          Projectivization.Subspace.subset_span _ ⟨j, rfl⟩⟩))
      ((subspace_inf_le_right _ _).trans (joinLine_le_iff.mpr
        ⟨Projectivization.Subspace.subset_span _ ⟨i, rfl⟩,
          Projectivization.Subspace.subset_span _ ⟨j, rfl⟩⟩))
  have hmap_le_pi : ∀ L : Projectivization.Subspace K V,
      Projectivization.Subspace.map inl hinl L ≤ π := fun L ↦ by
    rw [← Projectivization.Subspace.submodule.map_rel_iff,
      Projectivization.Subspace.submodule_map]
    have heq : π.submodule = LinearMap.range inl :=
      Projectivization.Subspace.submodule.apply_symm_apply _
    rw [heq]; rintro _ ⟨z, _, rfl⟩; exact ⟨z, rfl⟩
  have hedge_le_H : ∀ i j : Fin (n + 1), i ≠ j →
      joinLine (A i) (A j) ⊓ joinLine (B i) (B j) ≤ H := by
    intro i j hij
    have hline_ne : joinLine (A i) (A j) ≠ joinLine (B i) (B j) :=
      edge_ne_of_inPerspectiveFromPoint hn hA hB hdisj hpersp hij
    have hinf_lt :
        Module.finrank K (joinLine (A i) (A j) ⊓ joinLine (B i) (B j)).submodule < 2 := by
      by_contra hge
      have h2A : Module.finrank K (joinLine (A i) (A j)).submodule = 2 :=
        finrank_submodule_joinLine_eq_two_iff.mpr (hA.injective.ne hij)
      have h2B : Module.finrank K (joinLine (B i) (B j)).submodule = 2 :=
        finrank_submodule_joinLine_eq_two_iff.mpr (hB.injective.ne hij)
      have heq1 : joinLine (A i) (A j) ⊓ joinLine (B i) (B j) = joinLine (A i) (A j) :=
        subspace_eq_of_le_of_finrank_eq_hl (subspace_inf_le_left _ _)
          (by
            have hle := Submodule.finrank_mono
              (Projectivization.Subspace.submodule.monotone
                (subspace_inf_le_left (joinLine (A i) (A j)) (joinLine (B i) (B j))))
            rw [h2A] at hle ⊢; omega)
      have heq2 : joinLine (A i) (A j) ⊓ joinLine (B i) (B j) = joinLine (B i) (B j) :=
        subspace_eq_of_le_of_finrank_eq_hl (subspace_inf_le_right _ _)
          (by
            have hle := Submodule.finrank_mono
              (Projectivization.Subspace.submodule.monotone
                (subspace_inf_le_right (joinLine (A i) (A j)) (joinLine (B i) (B j))))
            rw [h2B] at hle ⊢; omega)
      exact hline_ne (heq1.symm.trans heq2)
    obtain ⟨P₀, hP0A, hP0B⟩ :=
      hpersp.edge_inter_nonempty hA hB (fun k ↦ hdisj.ne_point k k) hij
    have hinf_rk1 :
        Module.finrank K (joinLine (A i) (A j) ⊓ joinLine (B i) (B j)).submodule = 1 := by
      have h1 : 1 ≤ Module.finrank K (joinLine (A i) (A j) ⊓ joinLine (B i) (B j)).submodule := by
        have hsp1 : Module.finrank K (Projectivization.Subspace.span {P₀}).submodule = 1 := by
          rw [Projectivization.Subspace.submodule_span_singleton, finrank_submodule]
        exact hsp1 ▸ Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone
          (Projectivization.Subspace.span_le_subspace_iff.mpr
            (Set.singleton_subset_iff.mpr ⟨hP0A, hP0B⟩)))
      omega
    obtain ⟨P_star, hPsA, hPsB⟩ := hmeets_star i j hij
    have hPs_L : P_star ∈ L_star := hstar_le_L i j hij ⟨hPsA, hPsB⟩
    have hjoin_A_le : joinLine (A_star i) (A_star j) ≤
        Projectivization.Subspace.span {W} ⊔
          Projectivization.Subspace.map inl hinl (joinLine (A i) (A j)) := by
      refine joinLine_le_iff.mpr ⟨?_, ?_⟩
      · by_cases him : i = m
        · subst him; simp only [A_star, ↓reduceIte]
          have hle_j : joinLine W (A_pi i) ≤
              Projectivization.Subspace.span {W} ⊔
                Projectivization.Subspace.map inl hinl (joinLine (A i) (A j)) :=
            joinLine_le_iff.mpr
              ⟨(le_sup_left : Projectivization.Subspace.span {W} ≤ _)
                  (Projectivization.Subspace.subset_span _ rfl),
               (le_sup_right : _ ≤ Projectivization.Subspace.span {W} ⊔ _)
                  ((Projectivization.Subspace.mem_map_iff _ _ _).mpr
                    ⟨A i, mem_joinLine_left _ _, rfl⟩)⟩
          exact hle_j hAm_jl
        · simp only [A_star, him, ↓reduceIte, A_pi]
          exact (le_sup_right : _ ≤ Projectivization.Subspace.span {W} ⊔ _)
            ((Projectivization.Subspace.mem_map_iff _ _ _).mpr ⟨A i, mem_joinLine_left _ _, rfl⟩)
      · by_cases hjm : j = m
        · subst hjm; simp only [A_star, ↓reduceIte]
          have hle_j : joinLine W (A_pi j) ≤
              Projectivization.Subspace.span {W} ⊔
                Projectivization.Subspace.map inl hinl (joinLine (A i) (A j)) :=
            joinLine_le_iff.mpr
              ⟨(le_sup_left : Projectivization.Subspace.span {W} ≤ _)
                  (Projectivization.Subspace.subset_span _ rfl),
               (le_sup_right : _ ≤ Projectivization.Subspace.span {W} ⊔ _)
                  ((Projectivization.Subspace.mem_map_iff _ _ _).mpr
                    ⟨A j, mem_joinLine_right _ _, rfl⟩)⟩
          exact hle_j hAm_jl
        · simp only [A_star, hjm, ↓reduceIte, A_pi]
          exact (le_sup_right : _ ≤ Projectivization.Subspace.span {W} ⊔ _)
            ((Projectivization.Subspace.mem_map_iff _ _ _).mpr ⟨A j, mem_joinLine_right _ _, rfl⟩)
    have hjoin_B_le : joinLine (B_star i) (B_star j) ≤
        Projectivization.Subspace.span {W} ⊔
          Projectivization.Subspace.map inl hinl (joinLine (B i) (B j)) := by
      refine joinLine_le_iff.mpr ⟨?_, ?_⟩
      · by_cases him : i = m
        · subst him; simp only [B_star, ↓reduceIte]
          have hle_j : joinLine W (B_pi i) ≤
              Projectivization.Subspace.span {W} ⊔
                Projectivization.Subspace.map inl hinl (joinLine (B i) (B j)) :=
            joinLine_le_iff.mpr
              ⟨(le_sup_left : Projectivization.Subspace.span {W} ≤ _)
                  (Projectivization.Subspace.subset_span _ rfl),
               (le_sup_right : _ ≤ Projectivization.Subspace.span {W} ⊔ _)
                  ((Projectivization.Subspace.mem_map_iff _ _ _).mpr
                    ⟨B i, mem_joinLine_left _ _, rfl⟩)⟩
          exact hle_j hBm_jl_W
        · simp only [B_star, him, ↓reduceIte, B_pi]
          exact (le_sup_right : _ ≤ Projectivization.Subspace.span {W} ⊔ _)
            ((Projectivization.Subspace.mem_map_iff _ _ _).mpr ⟨B i, mem_joinLine_left _ _, rfl⟩)
      · by_cases hjm : j = m
        · subst hjm; simp only [B_star, ↓reduceIte]
          have hle_j : joinLine W (B_pi j) ≤
              Projectivization.Subspace.span {W} ⊔
                Projectivization.Subspace.map inl hinl (joinLine (B i) (B j)) :=
            joinLine_le_iff.mpr
              ⟨(le_sup_left : Projectivization.Subspace.span {W} ≤ _)
                  (Projectivization.Subspace.subset_span _ rfl),
               (le_sup_right : _ ≤ Projectivization.Subspace.span {W} ⊔ _)
                  ((Projectivization.Subspace.mem_map_iff _ _ _).mpr
                    ⟨B j, mem_joinLine_right _ _, rfl⟩)⟩
          exact hle_j hBm_jl_W
        · simp only [B_star, hjm, ↓reduceIte, B_pi]
          exact (le_sup_right : _ ≤ Projectivization.Subspace.span {W} ⊔ _)
            ((Projectivization.Subspace.mem_map_iff _ _ _).mpr ⟨B j, mem_joinLine_right _ _, rfl⟩)
    have hP_proj : ∃ P_pi : ℙ K (V × K),
        P_pi ∈ H_proj ∧
        P_pi ∈ Projectivization.Subspace.map inl hinl (joinLine (A i) (A j)) ∧
        P_pi ∈ Projectivization.Subspace.map inl hinl (joinLine (B i) (B j)) := by
      by_cases hPs_pi : P_star ∈ π
      · refine ⟨P_star, ⟨(le_sup_right : L_star ≤ L_span) hPs_L, hPs_pi⟩, ?_, ?_⟩
        · have hmem : P_star ∈ (Projectivization.Subspace.span {W} ⊔
              Projectivization.Subspace.map inl hinl (joinLine (A i) (A j))) ⊓ π :=
            ⟨hjoin_A_le hPsA, hPs_pi⟩
          rwa [span_point_sup_inf_eq_of_not_mem hW_pi (hmap_le_pi _)] at hmem
        · have hmem : P_star ∈ (Projectivization.Subspace.span {W} ⊔
              Projectivization.Subspace.map inl hinl (joinLine (B i) (B j))) ⊓ π :=
            ⟨hjoin_B_le hPsB, hPs_pi⟩
          rwa [span_point_sup_inf_eq_of_not_mem hW_pi (hmap_le_pi _)] at hmem
      · have hW_ne_Ps : W ≠ P_star := fun h ↦ hW_nL_star (h ▸ hPs_L)
        have hπ_sub_quot : Module.finrank K ((V × K) ⧸ (LinearMap.range inl)) = 1 := by
          have heq : π.submodule = LinearMap.range inl :=
            Projectivization.Subspace.submodule.apply_symm_apply _
          have hq := π.submodule.finrank_quotient_add_finrank
          rw [hfull_prod, hπ_rk, heq] at hq; omega
        obtain ⟨P_pi, hPpi_π, hPpi_line⟩ :=
          Projectivization.Subspace.nonempty_inter_projectivization_of_finrank_quotient_eq_one
            (L := joinLine W P_star) hπ_sub_quot (mem_joinLine_left _ _) (mem_joinLine_right _ _)
            hW_ne_Ps
        have hPpi_π' : P_pi ∈ π := hPpi_π
        have hline_H : joinLine W P_star ≤ L_span :=
          joinLine_le_iff.mpr
            ⟨(le_sup_left : Projectivization.Subspace.span {W} ≤ _)
                (Projectivization.Subspace.subset_span _ rfl),
             (le_sup_right : L_star ≤ _ ⊔ _) hPs_L⟩
        have hline_A : joinLine W P_star ≤
            Projectivization.Subspace.span {W} ⊔
              Projectivization.Subspace.map inl hinl (joinLine (A i) (A j)) :=
          joinLine_le_iff.mpr
            ⟨(le_sup_left : Projectivization.Subspace.span {W} ≤ _)
                (Projectivization.Subspace.subset_span _ rfl),
             hjoin_A_le hPsA⟩
        have hline_B : joinLine W P_star ≤
            Projectivization.Subspace.span {W} ⊔
              Projectivization.Subspace.map inl hinl (joinLine (B i) (B j)) :=
          joinLine_le_iff.mpr
            ⟨(le_sup_left : Projectivization.Subspace.span {W} ≤ _)
                (Projectivization.Subspace.subset_span _ rfl),
             hjoin_B_le hPsB⟩
        refine ⟨P_pi, ⟨hline_H hPpi_line, hPpi_π'⟩, ?_, ?_⟩
        · have hmem : P_pi ∈ (Projectivization.Subspace.span {W} ⊔
              Projectivization.Subspace.map inl hinl (joinLine (A i) (A j))) ⊓ π :=
            ⟨hline_A hPpi_line, hPpi_π'⟩
          rwa [span_point_sup_inf_eq_of_not_mem hW_pi (hmap_le_pi _)] at hmem
        · have hmem : P_pi ∈ (Projectivization.Subspace.span {W} ⊔
              Projectivization.Subspace.map inl hinl (joinLine (B i) (B j))) ⊓ π :=
            ⟨hline_B hPpi_line, hPpi_π'⟩
          rwa [span_point_sup_inf_eq_of_not_mem hW_pi (hmap_le_pi _)] at hmem
    obtain ⟨P_pi, hP_H, hP_A, hP_B⟩ := hP_proj
    rw [Projectivization.Subspace.mem_map_iff] at hP_A hP_B
    obtain ⟨Q, hQA, hQeA⟩ := hP_A
    obtain ⟨Q', hQB, hQeB⟩ := hP_B
    have hQQ' : Q' = Q := Projectivization.map_injective inl hinl (hQeB.trans hQeA.symm)
    rw [hQQ'] at hQB
    have hQH : Q ∈ H := by
      rw [Projectivization.Subspace.mem_comap_iff, hQeA]; exact hP_H
    rw [← span_singleton_eq_of_finrank_eq_one_hl hinf_rk1 ⟨hQA, hQB⟩,
      Projectivization.Subspace.span_le_subspace_iff, Set.singleton_subset_iff]
    exact hQH
  exact ⟨m, A_star, B_star, W, V_pi, π, H₁, H₂, L_star, H_proj, H, rfl, rfl, hW_pi,
    by simpa [A_star] using hAm_jl, by simpa [A_star] using hAm_ne_W,
    by simpa [A_star] using hAm_npi,
    ⟨by simpa [A_star, B_star] using hBm_jl_V, by simpa [B_star] using hBm_jl_W⟩,
    by simpa [B_star] using hBm_npi,
    fun i him ↦ ite_eq_right him,
    fun i him ↦ ite_eq_right him,
    hpersp_star, rfl, rfl, hH₁_rk, hH₂_rk, hH₁_ne_H₂, rfl, hL_star_rk, hW_nL_star,
    rfl, hH_proj_rk, rfl, hH_quot, hmeets_star, hstar_le_L, hedge_le_H⟩

/-- **Planar Conway–Ryba Lift and Projection Theorem** (`n = 2`): given two disjoint triangles
`A, B : Fin 3 → ℙ K V` in perspective from `V₀`, lifting one vertex `(A m, B m)` out of
`π = ℙ K (V × {0})` along a ray through `W = [(0, 1)]` produces two non-coplanar lifted triangles
`(A^*, B^*)` spanning distinct planes `H₁, H₂` in `ℙ K (V × K)` whose intersection line
`L^* = H₁ ⊓ H₂` projects from `W` onto a projective line `L` in `ℙ K V` (`finrank L = 2`)
containing all three corresponding edge intersections. -/
theorem conway_ryba_planar_edge_meets_collinear
    {A B : Fin 3 → ℙ K V} (hA : IsSimplex A) (hB : IsSimplex B) (hdisj : DisjointSimplexes A B)
    {V₀ : ℙ K V} (hpersp : InPerspectiveFromPoint A B V₀) :
    ∃ (L : Projectivization.Subspace K V),
      Module.finrank K L.submodule = 2 ∧
      (∀ i j : Fin 3, i ≠ j → joinLine (A i) (A j) ⊓ joinLine (B i) (B j) ≤ L) ∧
      ∃ (m : Fin 3) (A_star B_star : Fin 3 → ℙ K (V × K)) (W V_pi : ℙ K (V × K))
        (H₁ H₂ : Projectivization.Subspace K (V × K)),
        H₁ = Projectivization.Subspace.span (Set.range A_star) ∧
        H₂ = Projectivization.Subspace.span (Set.range B_star) ∧
        H₁ ≠ H₂ ∧
        Module.finrank K (H₁ ⊓ H₂).submodule = 2 ∧
        W ∉ H₁ ⊓ H₂ ∧
        InPerspectiveFromPoint A_star B_star V_pi ∧
        Projectivization.Subspace.map (LinearMap.inl K V K) LinearMap.inl_injective L =
          (Projectivization.Subspace.span {W} ⊔ (H₁ ⊓ H₂)) ⊓
            (LinearMap.range (LinearMap.inl K V K)).projectivization ∧
        (∀ i j : Fin 3, i ≠ j →
          joinLine (A_star i) (A_star j) ⊓ joinLine (B_star i) (B_star j) ≤ H₁ ⊓ H₂) ∧
        A_star m ∈ joinLine W
          (Projectivization.map (LinearMap.inl K V K) LinearMap.inl_injective (A m)) ∧
        A_star m ∉ (LinearMap.range (LinearMap.inl K V K)).projectivization ∧
        B_star m ∈ joinLine W
          (Projectivization.map (LinearMap.inl K V K) LinearMap.inl_injective (B m)) ∧
        B_star m ∉ (LinearMap.range (LinearMap.inl K V K)).projectivization ∧
        (∀ i ≠ m, A_star i =
          Projectivization.map (LinearMap.inl K V K) LinearMap.inl_injective (A i)) ∧
        (∀ i ≠ m, B_star i =
          Projectivization.map (LinearMap.inl K V K) LinearMap.inl_injective (B i)) := by
  obtain ⟨m, A_star, B_star, W, V_pi, π, H₁, H₂, L_star, H_proj, L, _, hπ_eq, _, hAm_line, _,
    hAm_out, hBm_inter, hBm_out, hA_fix, hB_fix, hpersp_star, hH1, hH2, _, _, hH12, hL_eq, hL_rk,
    hW_nL, hHproj_eq, hHproj_rk, hH_eq, _, _, hstar_le, hedge_le⟩ :=
    conway_ryba_lift_core (by decide : 2 ≤ 2) hA hB hdisj hpersp
  have : FiniteDimensional K V := hA.finiteDimensional
  have hL_map : Projectivization.Subspace.map (LinearMap.inl K V K) LinearMap.inl_injective L =
      H_proj := by
    rw [hH_eq]
    apply Projectivization.Subspace.submodule.injective
    rw [Projectivization.Subspace.submodule_map, Projectivization.Subspace.submodule_comap,
      Submodule.map_comap_eq]
    have heq : LinearMap.range (LinearMap.inl K V K) = π.submodule := by
      rw [hπ_eq]; exact (Projectivization.Subspace.submodule.apply_symm_apply _).symm
    rw [heq, ← Projectivization.Subspace.submodule_inf]
    have hle : H_proj ≤ π := by rw [hHproj_eq]; exact subspace_inf_le_right _ _
    have hinf_eq : π ⊓ H_proj = H_proj := subspace_inf_of_le_right hle
    rw [hinf_eq]
  have hL_rk2 : Module.finrank K L.submodule = 2 := by
    have hmap_fr : Module.finrank K (Submodule.map (LinearMap.inl K V K) L.submodule) =
        Module.finrank K L.submodule :=
      (Submodule.equivMapOfInjective (LinearMap.inl K V K) LinearMap.inl_injective
        L.submodule).symm.finrank_eq
    rw [← Projectivization.Subspace.submodule_map (LinearMap.inl K V K) LinearMap.inl_injective,
      hL_map, hHproj_rk] at hmap_fr
    exact hmap_fr.symm
  refine ⟨L, hL_rk2, hedge_le, m, A_star, B_star, W, V_pi, H₁, H₂, hH1, hH2, hH12,
    hL_eq ▸ hL_rk, hL_eq ▸ hW_nL, hpersp_star, ?_, ?_, hAm_line, hπ_eq ▸ hAm_out, hBm_inter.2,
    hπ_eq ▸ hBm_out, hA_fix, hB_fix⟩
  · rw [hL_map, hHproj_eq, ← hL_eq, ← hπ_eq]
  · exact fun i j hij ↦ hL_eq ▸ hstar_le i j hij

/-- **Edge-Meet Hyperplane Theorem**: if two disjoint `n`-simplexes (`2 ≤ n`) are in perspective
from a point `V₀`, then all intersections of corresponding edges lie in a hyperplane `H`, proved
by lifting one vertex `(A m, B m)` to `(n + 1)`-space and projecting `H₁ ⊓ H₂` from `W` onto `π`.
-/
theorem exists_hyperplane_edge_meets_of_inPerspectiveFromPoint {n : ℕ} (hn : 2 ≤ n)
    {A B : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) (hB : IsSimplex B)
    (hdisj : DisjointSimplexes A B) {V₀ : ℙ K V} (hpersp : InPerspectiveFromPoint A B V₀) :
    ∃ H : Projectivization.Subspace K V,
      Module.finrank K (V ⧸ H.submodule) = 1 ∧
        ∀ i j : Fin (n + 1), i ≠ j → joinLine (A i) (A j) ⊓ joinLine (B i) (B j) ≤ H := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, H, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, hH_quot, _, _, hedge_le⟩ := conway_ryba_lift_core hn hA hB hdisj hpersp
  exact ⟨H, hH_quot, hedge_le⟩

end FourthProof

end Papers.arxiv_2302_03243
